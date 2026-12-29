/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R03Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R03.PosX
/-- Packed bitset 0 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask0 : Nat := sunMask% [
  "40f92115f1b111f131f0f1f4f0f1f8aaffea80ff20fffffffcf9e889f9fcfffffff1f178fbf1b1g12/40f5",
  "20fcf1a4ffffff1ff1b944ff64a6fa2f36f62fbff33ff2f32ff2f2ff66f6efafffaff2f6bffafaefa2f23f",
  "fffffff2f23fffffff67ff7fffffff62ff2f22f2ffffffff33f33f66f66f44fc6454f46455f7fffff465f5",
  "f4fcf4f674c4fff4f5f5f5fefcecdffc74fffffff4f4f45ff57545f477ffffff44f464g12/55f57d44f464",
  "0ff82215f82011fb3ff3f820f1f8f841f87f81ff20f3fea6ffffff81f8b0fffffff5fe74fffffff1f873ff",
  "ffff41f928g12/11f93945fd64ffffff37f37f33f37ffbf77ff3f3ff26f26fa2ff6ffafeeffbfbffbff37g",
  "10/37fbbfbff63f67fffffff62f26f22f6efffffff33f3ff66f66fa1fa25f7fa34b5f33ffff22ff1f2fca1",
  "f264b1ff24f1feafffffefa1f234fffffff5f674bbfbbff1ff3ffffffff1ff2ff1f2a4ffffffb9f33fe5f6",
  "6cf8f8215cf02f5dff75f8f0a3faf2f9ffffffc8ff21faffaff9f8e9c9f031fffffff8f231fbf1314bf073",
  "ffffff48f0f1fff0a1ffffff59f3394ef4651bfd319df53f19f731fbf531ffffff19f57199ff35f9f5b5f9",
  "fdfd99f531fffffffdf5311bf73119f533ffffff5df5b319f5bg13/5df57564fc6f54ff2333f333f0f020f",
  "4f6fc11f1f180ff22f0f6a4fffdf982f032fffffff1f0309ff9ff05ff33g12/44f4e4ffffff11f13d44f4f",
  "f33fb7335f9f131f971f5fff5f1f9f939f971b3ff33fffdbdf9f9fff7fd7ffffffff5fd753bf93939ff3ff",
  "fffff73ffb1f1ffb1ffffff3ff93975fd75b2fa22b7fa22f3fb33f2fa22f2fafaa2fa62a2ff62f2fee6fff",
  "fffaafa32fffffff2fa36f3fb3ba3fa33ffffffe2fa22a2fae2ffffffb3fb3be6fee62afff31cfff519fff",
  "1f9fff1fcfffd08fff588fff5fafff5fcfffd99fff1fffffff9fff51bffff09fff3ffffff48fff12afff3f",
  "fffff3bfffb6efff713fb319efba8d7f775f2f220faf3f802f26f82ff2ff3f7b5faffe882f234fffffff2f",
  "f3013f33103f2f3g12/02f2a8ffffff13f33d56fe64ffffff34f1f131f3f1fffffff0f0ff65fcf4a3fff2f",
  "8fcfcf8f8ffa0fff0fffffff0f1f433f1f123f0f3ffffff60f0f020fff0ffffff33f1ff74f4f400f820f7f",
  "1311ff131f1f020f0f8fc80f06090fff0fff6a6f8f8e891f131fffffff0f8f093f93101f033ffffffc8faa",
  "800f2a2ffffff91f13964f464ffffff3ffb6233f333f3f223f3f2fa67f666fffffffbfeaeffffffa3f23g1",
  "3/bbfbbb73f233ffffff63f22223f2a2ffffff33f33b67f766ffffffb7f622fffffff3f222fafefa22f272",
  "a2ff22f2fea6fbfaeaa2f232fffffff2fa3233f73323f633ffffff7ff6f232f2a2g18/09f8225cf0f219f1",
  "b3fcf466f8f2faffffffccff76f8ffa6f8fcea88f032fffffff8f2321bf1f32bf2f3ffffff4cf4fa2af2a2",
  "ffffff19f13b4cf56f22faa236f222fffffffafaaef6f3fa6ff666eaffaffffffffefeeff2f2f2ffffffff",
  "f23233f33323f233g12/3ff3b3fffffff3fb3bffffff00fa2854f66c55ff7df4fa28f0f2f800f26884ff6f",
  "f3f6aefafaeaaaf33afffffff2ff3a57f77d89fabbffffff40f22810f3a8ffffff5df77d46f76c40f82435",
  "f02491f135f8f034f0f0fc22f266a0ff64f8fcacf8f8ecb9f135fffffffff13533f3f701fa37ffffff60f1",
  "2400f0a5ffffff3bf33fccfcef4ffe741ff2209ffbf9fff23ffffaff0ff2f08fff20fff6a4fffeec8ff6g1",
  "1/bbf9ffb310ff2b7ffffffcff2200ff2a0ffffff1ff339fff6648cf8aa9cf8aa9df9bbfcf8aafcfcfeacf",
  "8faffffaafcfcaefdfaea8cfcfefffffffcf8bf9ffdbb8dfdbfffffffdff9bb8cf8aaffffff9ff9bfccfef",
  "fa2fa2334ff2031f131f0f0f0fff0f820f064b3ffb3f1fff5faffeffdf57g10/03133f1332ff833ffffff6",
  "0f22064ffefffffff3ff33b64f474"]

/-- Packed bitset 1 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask1 : Nat := sunMask% [
  "f92115f13111f131f0f1f0f0f1f8aafbea80ff20fffffff8f9e889f9b8fffffff1f130f3f131g12/40f120",
  "f0f1a0ffffff1ff13944ff6422fa2f36f22f3ff33ff2f32ff2f2ff66f66fafffaff2f6bffafaefa2f23fff",
  "fffff2f23fffffff67ff7fffffff62ff2f22f2ffffffff33f33f66f66f44fc6454f46455f7fffff465f5f4",
  "fcf4f674c4fff4f5f5f5fcfcecdff474fffffff4f4745ff57545f477ffffff44f464g12/55f57d44f4640f",
  "f82215f82011fb3ff1f820f1f8f801f87f81ff20f3fea6ffffff81f830fffffff5fe74fffffff1f833ffff",
  "ff41f920g12/11f93945fd64ffffff37f37f33f37ff3f37ff3f3ff22f26fa2ff6ffafeeffbfbffbff37g10",
  "/37fbbfbff23f27fffffff62f26f22f2efffffff33f3ff66f66fa1fa25f5f234b1f33ffff22ff1f2fca1f2",
  "64b1ff24f1f6affbffefa1f234fffffff5f674bbfbbff1ff37fffffff1ff2ff1f2a4ffffffb1f33fe5f664",
  "f8f8215cf02f5dff75f8f023f8f2f9ffffffc8ff21faffaff9f8e9c9f031fffffff8f231fbf13149f033ff",
  "ffff48f0f1fff0a1ffffff59f3394ef46519fd311df53f19f731f9f531ffffff19f57199ff31f9f5b5f9fd",
  "f999f531fffffff9f5311bf73119f533ffffff59f53319f5bg13/5df57544fc6f14ff2333f333f0f020f4f",
  "6fc11f1f180ff22f0f6a4fff9f980f032fffffff1f0309ff9bf01ff33g12/44f4e4ffffff11f13944f4ff3",
  "3fb3335f9f131f931f5ff75f1f9f931f971b3ff33fffdb5f9f9fff5fd7ffffffff5fd7533f93131ff3ffff",
  "fff71ff31f1ffb1ffffff3ff93975fd75b2fa22b7fa22b3fb33f2fa22f2fafaa2fa62a2ff22f2fea6fffff",
  "fa2fa32fffffff2fa32f3fb33a3fa33ffffffe2fa22a2faa2ffffffb3fb3be6fe662afff31cfff119fff1f",
  "9fff1fcfffd08fff188fff1f8fff5fcfffd99fff1fffffff9fff11bffff09fff3ffffff48fff12afff3fff",
  "fff3bfffb6efff713fb319efba857f775f2f220f2f3f802f26f82ff2ff3f7b5faffe882f230fffffff2ff3",
  "013f33103f2f3g12/02f2a0ffffff13f33956f664ffffff34f1f131f3f1fffffff0f0ff65f4f4a3fff2f8f",
  "cfcf8f8ffa0fff0fffffff0f1f033f1f121f0f3ffffff60f0f020fff0ffffff33f1ff74f4f400f820f5f13",
  "11ff131f1f020f0f0f800f06090fff0fff6a6f8f8e891f131fffffff0f0f013f13101f033ffffffc8faa80",
  "0f2a2ffffff11f13944f464ffffff37f32233f333f3f223f3f2fa67f666fffffffbfeaeffffffa3f23g13/",
  "bbfbbb33f233ffffff63f22223f2a2ffffff33f33b67f766ffffff37f222fffffff3f222fafafa22f272a2",
  "ff22f2f6a6fbfaeaa2f232fffffff2f23233f33323f233ffffff7ff2f232f2a2g18/09f8221cf0f219f133",
  "fcf466f8f2faffffffccff76f8ffa6f8f8ea88f032fffffff8f2321bf1f32bf2f3ffffff48f0f22af2a2ff",
  "ffff19f13b4cf56f22fa2236f222fffffffafaaaf2f3fa6ff666aaffaffffffffefeeff2f2f2fffffffff2",
  "3233f33323f233g12/3ff3b3fffffff3f33bffffff00fa2854f66c55ff7df0f228f0f2f800f26880ff2ff3",
  "f6aefafaeaa2f33afffffff2ff3a57f77d89fabbffffff40f22810f3a8ffffff55f77d46f76c00f82415f0",
  "2411f135f0f034f0f0fc22f26680ff24f8fcacf8f8ec91f135fffffffff13533f3f701f237ffffff40f124",
  "00f0a5ffffff33f33fccfcef4ffe741ff2209ffbf9fff23ffff2ff0ff2f08fff20fff6a4fffeec8ff2g11/",
  "bbf1ff3310ff233ffffff4ff2200ff2a0ffffff1ff339fff6648cf8aa9cf8aa9df9bbfcf8aafcfcfe8cf8f",
  "affffaafcfcaefdfaea8cf8bafffffffcf8bf9ff9bb8df9bfffffffddf9bb8cf8aaffffff9ff9bfccfeff2",
  "2fa2334ff2031f131f0f0f0fff0f820f060b3ff33f1fff5faffeff5f57g10/03133f1332ff033ffffff60f",
  "22064ffefffffff3ff33b64f474"]

/-- Packed bitset 2 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask2 : Nat := sunMask% [
  "g12/ddfdfffffffff9f1ffeaffffd8g16/c9f9g11/dfffbf1g14/46fffffcf9ffffffffdffdffcdg16/bff",
  "bfffffffff2f2ff6fffffbffffff3fffffbfaffb7f3g20/6g11/66ffffaafaffffffffbbffffeefeg27/5f",
  "ffff7f7f5d4fffcf5fff5fffffddffcf4fffffffffcfc7ffff76ff4f7ffffff44f5fcg12/ddfdfdcdfffcg",
  "13/5g11/5fffff5fcfff5fff4f7fff7fffffff5fcf5fffffffffefcfffffff5fff7fffffffdfdfcg19/dfd",
  "fdg12/bffbfffffffff3f3ff66f2ffbeg16/bff3g14/bffbffe3f6ffffffff66f7fffafeffffffffbbffff",
  "eg17/bffbg11/ag13/dg12/affafcfffffffffefdbffbg23/afcffffffbfffffeffeg14/ddfff5ffffffff",
  "f3fffffffffbfffbfbfffff9fdf9d9f9f9fffffffffbfdffffff5bf5f3ffffffddf5fdfff9f9ffffffdfff",
  "fdg18/1df7f1g18/ddfff5fffff5fbffff99fdf1fffffffffdff3ff7f3g12/5ff5ff99fdg32/3ff3f3ffff",
  "fffff6ff1ff1ff9ffff3fffff6fffdf9cff4f2g18/0g17/cffcfcfffffffffdg20/3g17/3ffff3fffff3ff",
  "fffdg23/d7fffff3g22/9ffffffbffff9fffffdg25/2faffe2faf2b2fff2f3fff6ffffffaafafaffffffff",
  "fafff3fbfbg13/7fffeaafafaffffffbbfffbeffefeg12/bffff3fffffffcffff4dfff5fcfff5fbfff5fdf",
  "ffd99fff1g11/d9bffff39fff3ffffff5cfffdaafffbffffffbbfffbeeg17/7g13/7ff6ef7g44/77f7g33/",
  "efeg14/bffbfbg12/edfcfdbbfffbf9fffdf9f8ffeffff9g11/dbbf9f9ebfcfbffffffedfdfdb8fff9g15/",
  "cfdg25/0fcffc2fcf4d0fff6fffffefdfcfcd1f5f5fffffffffcfcd7fdff4ff5f7g12/c8fefeffffffd9fd",
  "fdfffcfcg12/77f7f7fffffffffbff77f7f7fffffffbg10/b3fbg14/bbfbfb77f7ffffffff77ffffbffbfb",
  "g48/aaf2f6bafff6fffffffbfaffaff2f6g12/b3f7f7a3f6f7fffffffff7fffafafeg30/ddfffbfffffff9",
  "f3ffffffffddfff7fdfff7f9fdfbddf5f7fffffffffbfbbbf1f3fbf7f3ffffffdff5ffbffbfbffffffd9fd",
  "fbddfdg27/7f3ff6ff6f7fag13/efffaf3f3fffffffffefb37f3ff67f6f7g12/bffbfbfffffffbfffbg18/",
  "55g11/0f3ff09ffffd4fffff3g10/aaf3g14/57f7ff89g10/6ef7ffbafbffffffffddfffffeg16/95f9f5f",
  "ffffff1f9ffa2faf6b2fff6f9fffcfbfafeb9f9f5fffffffff9fd33fbff01fef7ffffff64fdfe99f9fdfff",
  "ffffbffffccfdg29/aff6ff2f6g17/efff7g11/bffbffbf76ffff7fffffffff7feaffafeffffffbfffffff",
  "fefeg12/ddf9fffffffffcfcfffcf8fffffffffdfffffdfaff9cfcg11/dff9ffdg14/dfffff9cf8g14/dcf",
  "eg14/3ffbg11/bfffff9ffbg20/dg11/9ff3ff9ff7ffdg26/bg11/"]

/-- Packed bitset 3 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask3 : Nat := sunMask% [
  "g25/bfbffeafffffbg17/bfbg15/bg17/6fffffefbg14/eg17/bffbfffffffff2faffffffffbffffff3fff",
  "ffbfag38/76ffffbag10/bbffffeffeg27/7g11/7fffff7fff7fffffffffeg20/7ffff7ffffff76fffeg49",
  "/7fffffffefff7fff7f7fff7fffffff7fff7g19/7g15/eg54/e6ffffbg17/bg17/bffffff7g10/7efffffe",
  "g10/bfffffeg17/bg14/ag26/affffeg39/afeg12/effeg19/7g60/7g53/3g28/7fffff7fbffffbbfff3g3",
  "0/7g41/3ffbf3fffffffffeffbffbffbffffbg11/beffef6g18/3g17/effefeg30/7g17/bffff3fffff7g3",
  "6/3g22/bffffffbg36/afaffeafaffb3fff3fffff7ffffffaafafbg13/3fffbg13/7ffffaafafbffffffbf",
  "fffbfffeg254/bffbg35/bffeg17/bg23/bg50/efffafffffbg17/bg41/efefffffffffbfffffffeg14/7f",
  "fff7g13/7fff7g18/bffbg15/bfffb77g16/bffbfbg48/aafaf6bbfff7fffffffbfbfffffaf6g12/b3fff7",
  "bg18/afafeg43/bg23/bfffbg18/bbfffbg18/bffffbfffffffbfffbg31/7fbffeffff7fbg13/efffafbg1",
  "4/37g35/bfffbg18/7g12/2ffffabg11/3g10/aeg16/77ffffbbg11/efffffag39/7fffffff7fbffffffff",
  "f7fff7fffffffffafefffbf7g13/7fffff7fff7fffffffefffefffbg47/bffeffbg19/eg24/7ffff7g11/e",
  "affffeffffffbg10/eg132/3ffbg11/bfffffbffbg35/3fffff7g29/bg11/"]

/-- Packed bitset 4 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask4 : Nat := sunMask% [
  "g15/dg39/dfdg15/bg17/efffffef9g11/dg23/bfffffffffef6ffffffffbg12/bfafffff7g32/6effffbf",
  "faffffffffbfffffeffeg163/6g17/7g35/dg55/ef6ffbeg34/bg18/efffffbfeffffffffbbffffeg17/bf",
  "fbg11/eg13/dg30/bg26/afeffffffbg23/dffffdg75/dfdg12/dffffdg18/bff7f3g23/7fffffffbfffff",
  "ffff7g33/7ffbg35/3g17/9fffffdffffbg11/9cffff6g36/cffffeg30/bg17/bg77/bg36/efeffeafafab",
  "ffff3fffff6ffffffeefffeg36/aafafbffffffbffffbfffefeg17/7fffffffefffffdfff5fcfff5fffff5",
  "fffffdfdfffdg13/bg17/efffdfafffbg11/bg167/bfdfffdfdg27/9g17/dfefffbg48/cffefcg11/efdfe",
  "fcddf5f5g12/dg28/effffffddfdfdfffffeg150/baf2f6bafff6fffffffffafffff7f6g37/afag37/bfff",
  "ffffff7g13/7fffff7fffffbfff5g14/bffffbg15/5ffbffffbfffffffffdfbfffdg134/5g14/7ff8fffff",
  "dg17/eff7g14/5g17/6ff7ffbffbffffffffdg23/9ffffdg19/efffffffffcfffefefdfdf5g12/3g17/eef",
  "fff9g17/cffdg29/effeffeg23/7g14/bg20/7g23/eg134/7g44/dg14/7g47/"]

/-- Packed bitset 5 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask5 : Nat := sunMask% [
  "g12/dffdfffffffffdfdffeaffffdag17/9fdg15/bg16/56fffffeg16/cg20/bfffffffff6g10/bffffff7",
  "fffffbfafffffbg20/7g11/76ffffbefaffffffffbfffffeffeg135/7g11/5fffff5fffff5fff6g13/5fdf",
  "5g19/5fff7fffffffdfffcg49/7fffff6ffffbeg34/bffffff7g10/7efffffbg10/bbffffeg17/bffbg11/",
  "eg26/bffffdg12/bg26/afcg150/bg28/7fffff7fbffffbbfff3g36/bg35/3g17/9fffffdffffbfffff6ff",
  "fff9cffff2g18/1g17/cffffcg30/3g17/bffff3fffff7fffffdg30/3g22/dffffffbffffbg31/6feffe2f",
  "af6fffff2fffff6ffffffeafbfeg13/3fffbg13/7fffeeafafbg11/bfffefeg12/bg12/cffffcdfffffdg1",
  "1/dfffd99fff9g12/9bfffffffffbffffff5cfffdg12/bbfffbg141/bg15/dfffdfbfffffdfffdfdffffff",
  "fffdg13/bfffffbg15/dg23/dg25/dfffffffffcg13/dfefcfdfdf5g21/df7g15/efeg30/7ffff7g13/7ff",
  "f7g19/3fbg14/bbfffbg72/bafaf6bafff6fffffffbffffbffff6g18/bg18/afafeg90/bffffbg18/bffff",
  "bg11/bg31/7ffffeffff7fag13/eg20/37ffff77fff7g12/bffbfbfffffffbfffbg18/5g17/8g23/affbg1",
  "4/5fffff9g20/bffffffffdg23/97fff5fffffff5fdffaffef6befffffdfffcfffefebffdf5g13/7ffff55",
  "fff7ffffff74fdfe9ffffdg12/cffdg35/bf6g47/7g11/efffbfeg17/eg15/9fffffffffcfcfffcfefffff",
  "ffffdfffffdfffffcfdg39/eg19/eg14/7g20/bffbg20/dg14/3fffff7ffdg26/bg11/"]

/-- Packed bitset 6 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask6 : Nat := sunMask% [
  "g27/bfffbfffffbg35/bfbg23/bg32/bffbg11/affffffffbg14/ag38/7fffffaffaffffffffbfffffeffe",
  "g39/efffffffff7fffffffffeg11/eff7ffff7g12/7g70/6g17/7fffffffffefeg78/effeffbg35/bg26/e",
  "ffffffffbfffffeg17/bffbg11/eg26/effefefffffffffefffffbg23/afeffffffbg28/7fffffffffbg15",
  "/bfffffffffbg78/bffffbg23/7fffff7g11/7g12/3ffffbg18/bbg34/3g17/bfffffbffffbg11/beffff6",
  "g36/effffeg48/bffff3g36/7g35/bg41/eafafffafff3fbg10/eefeg11/eg26/aafafbffffffbffffbeff",
  "eg293/bffeg17/bffbg20/beg49/efffffffeg17/efffff7fffffffffefeg27/efeg15/efeg150/aafaf6b",
  "afff6fffffffffbfffffef6g13/bfff7g19/afag92/bbg22/bg173/abfffffefffffbg10/eeg16/7g24/ag",
  "34/bffff7fffffffffbfffffffffefffffffffefffafefffff7fffffffffbfffffbg20/bg17/eg35/effbg",
  "35/bffbg23/ag11/bg143/7g59/7g47/"]

/-- Packed bitset 7 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask7 : Nat := sunMask% [
  "fffbfffffffff7fb7ff1f9g18/ag14/dg11/bff7g23/effffbag11/bff7ff6fbffbg11/3bff3g10/effeff",
  "bfffbffff6fffbffefe7g11/bfebg20/7ffffbffag14/67f7eg134/7ff7ffffdeeg16/67g13/5fff7g10/7",
  "6g23/dg15/d7dg27/77ffffffff7fefffbfffffffeg24/7g22/6ffebfeefffffff33f7fff7f7g14/b7fbbf",
  "fff3bfffffffb7fbf7fbffe7g49/7ffeffbfafeffffffbbffbff7f7fffff9fdffffffdffffdf9f9abg12/d",
  "dffe9g25/bfabbg21/cfdg12/dffffdeffeff3ffff3g10/33fff7fbg16/77fff7g12/7g11/37g21/7ffbg2",
  "3/7g11/3fffbfffffaaffffff9ffff3dffffeffffecfffffdcffff6g10/bg41/bg12/bffffffbffffbg31/",
  "9g58/bfffbfffffffbffbg15/3fb6effffffaffafag10/e6ffffffeffffefffffffffe76g21/e77effefef",
  "fffffbfffbbe7fee6fffff7g11/7fffffbfffffffdfff7f9fff5g11/dfdfff5g37/bfffbg11/bfffff7g13",
  "/7ff7g23/7g11/efffff7g40/eg15/7fe6g18/dg23/bfdfffdfffffffdfffdfffffffdfbfdg23/dfffffbg",
  "18/5ffdf5ffffff7ff575f5f56fffffffcdfcfeg15/eecd5ff75fffffffffcfcg24/effeeeffffffd5f57d",
  "fff766g141/bfeffffffbbfbf3bbff3g10/efefffff6fffffffbfafag18/7ffffffffabg22/9f3g10/bbff",
  "f56eg16/77ffffeefffefeffff7g11/beg21/5fffffebbfffffffffdbbfffdeg121/9ffff9ffffff5fff7d",
  "ffffeaffffff9ffffa9fff6ffff6eefffeeeffff7eg10/bag18/5ff66dffffaeffffff5ff77dfff76f5ffd",
  "f5ffffff97fffdf9fdg15/9fffdfffcfcf9fefffdfff5fffffffffdf5g18/67fff7g12/7bffffefffff7ff",
  "ff7g15/33fffffffeffeg11/7f7fffeeg16/bbg19/eff6f7fffag17/6f79g11/dffffffdffbfffffffbdg1",
  "1/dfffffdffffddg76/7ffdfff9f9ffffffffb1ffffbffffffdfffffbfffffdg13/9g50/"]

/-- Packed bitset 8 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask8 : Nat := sunMask% [
  "g55/dg43/bg35/bg14/efffffbg17/eg44/ag14/6ff7g163/7g17/7g35/dg15/dfdg39/eg59/6fffbfefff",
  "fffffbbg22/bffbg25/7g57/afeffffffbffffffff7g14/dffffdg75/cfdg12/dffffdeffeg19/3g23/7g5",
  "1/7g38/3g17/9ffff3fffffeg11/dcffff6g72/bg95/bg58/effffffeffffeg48/bffffbeffff6g17/7g13",
  "/dfff7fbfff7g11/dfdfff5g37/bfffbg11/bfffff7g117/eg19/dg23/bfdfffdfffffffdg39/dfffffbg3",
  "3/5f5g33/efcddfff5g39/efeffffffddfdfdfff7feg156/bbg61/bg61/7fffffefffffeg39/7fffffffbg",
  "11/bg138/5ffffdg12/9ffffag11/efffefefffffeg30/7ff6fffffffeffffffdffffdg18/9ffffdg19/bf",
  "ffffffffcg11/5g30/eg18/bffffeg35/eg62/7g23/7g14/dg17/bdg11/dg10/ddg76/7ffdg104/"]

/-- Packed bitset 9 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask9 : Nat := sunMask% [
  "g15/bg24/ag14/dg38/efffffag11/bfffffeg16/bbg19/bfffbffffffffbg49/ag253/dg103/bffefffff",
  "ffbbg22/bffbbg77/effbfffefffffffbffbg19/dffffdg18/dffffdg51/efdg12/dffffdfffeg18/bbg11",
  "4/bg23/dffffefffffcfffffddffffeg72/bg95/bfffbg37/bffffag10/eeg11/eg48/bffffbfffffeg31/",
  "dfffffffffdg11/dfdfffdg37/bfffbg70/eg46/eg17/eeg18/dg23/bfdfffdfffffffdfffdg35/dfffffb",
  "g48/dffcfeg15/eecddfffdg39/eeeg174/bg62/bg66/eefffeg47/eg18/eg133/dffffdg18/dffffffffe",
  "eefffeeefffffeg33/eefffffaeffffffdffffdffffeg220/ag17/eg14/dg17/bdg11/dg10/ddg79/dg14/",
  "bdffffbffffffdg11/dg64/"]

/-- Packed bitset 10 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask10 : Nat := sunMask% [
  "g13/bf9fffffffffcf5g27/9g17/bg17/6g19/dg23/bfffffffffeffffe6ffffaffffff6f7fffag40/66ff",
  "fffbfaffffffffbfffff6ff6g135/7g11/dfdfcd5ffffd5fff5g12/d5fff5g19/5fff7ffffff75fffcg12/",
  "dffdfdg18/33g17/6ffffa2fffffeg28/bfffff73g10/6efffffbg10/bbffff6g17/b7fbg11/6fefffffff",
  "5fff5f5g10/b5fff5g12/bbg17/5fffffbfffcffffffb9fbfffff7g134/bbf7f3g18/bbfff7fff7f7fbfff",
  "fbffff7g19/bfff3fffffffff7g38/3ff7g11/6fc9ff7f1cffffafffff4fffff9cffff2g18/1ffff3g15/d",
  "fcffffffdffdff6ff6g14/bff9g14/bffbg11/dg32/bg29/bffdg21/3fff3fffffffffefea3fafaaffff2f",
  "ffff6ffffffebfff2g13/3fffbb3fbf3fffffff7fefefbfafbffffffbffffbfffef6g12/bffff7fffffffc",
  "fffd89fff5ecfff5fffff7fcfffd99fff9g12/1bffff3ffff3ffffff7cfffdfbfffbg12/6ffff7g12/d7g1",
  "1/efffcfffffff3g11/bfffcc2g16/57fffd53fff7g13/bfffdfffffffbfffdfffff6g13/3f3f5fffffffd",
  "f5fffdfffff3fff3fcfdfdfcfffffcfff1g13/3fffff3g13/dfdfffff9fffffffbfffffff7f7g25/dffffc",
  "ffefcg15/efcd5fff5g12/d7fffff5f5f7ffffffeffffffffefeg168/bbf3ffb3fff3f7fff7ffffffb3fff",
  "3g18/b3fff3fffffffff7fffbfbg47/7g13/7g12/bffffbg12/3ffffbg12/7ff7fffffffbg11/bg33/7ffe",
  "ff6f7fag11/efeg26/77f7f7g15/bg11/bfbg18/5ffffdg11/c8ffff8fffffffff7fefffffeaffffag12/5",
  "fffff9ffffbffffff6ff7fefffbfeffffffdffffdg18/97fdf5fffffffcfdfca6fefeacfffdfcfdfcfffff",
  "fbffff5g12/37fff755fff7ffffff64fffefffffdffffffbfffffcffdg29/efffff2f6fffffffff7g31/3f",
  "ff3f7fffffffff7fefffafeg15/6f6g12/dff9fffffffffcfcffbcfefffffffffdfdfffdfaffdcg16/9fff",
  "ffbg20/8g17/eg14/7ff5g11/7ffb5f3ffb7g17/dg16/77ffff3ff9ffffffff77f7g14/bffbffffffff"]

/-- Packed bitset 11 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask11 : Nat := sunMask% [
  "g13/bf9g39/dg17/bg17/6g43/bg20/bffffff7f7fffag40/77fffffffaffffffffbg144/7g17/dffffd5f",
  "ff7g12/d5fff5g19/5fff7fffffff5fffcg15/dg39/6g40/bffffff7g10/7efffffbg10/bbffff6g20/bg3",
  "8/bffffdg12/bg28/cfffffffffbg141/bg22/bbfff7fff7f7ffffffbffff7g33/7g38/7g22/3dffffbfff",
  "ff4fffff9cffff2g18/1ffff3g17/cffffffdfffff6g83/bg29/bg42/3fbfffffff3fffff6ffffffeffffe",
  "g13/3fffbg13/7fffefffeg13/bfffef6g31/dfffffdg11/cfffd9dfff9g12/9bfffffffffbffffff7cfff",
  "dfbfffbg12/7g17/d7g58/57ffff57g53/bfbfdg13/dfffffbfffffdfdfdg11/dg13/bfffffbg15/dg57/e",
  "fcg15/efcddfffdg12/d7fffffff5f7g15/efeg171/3ffb3fff7g12/bffff7g19/7fff7fffffffff7fffbf",
  "bg61/7g30/7g17/7ff7g59/7f7fag11/efeg26/77f7f7g15/bg32/5ffffdg17/8fffffffff7fffffffeaff",
  "ffag12/5fffff9ffffbfffffffff7fffffbfeffffffdg166/eg41/bfff7g11/7fefffafeg15/6feg12/dff",
  "9g15/cfefffffffffdfdfffdffffdcg61/eg14/7ffdg15/5fbffb7g17/dg16/7fffff7ffdffffffff77g16",
  "/bg11/"]

/-- Packed bitset 12 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask12 : Nat := sunMask% [
  "g15/bg39/dg79/bg20/bffffff7f7fffbg41/7fffffffag14/6ff6g153/dffffd5fff5g12/d5fff7g30/7g",
  "17/dffffdg18/b7g23/bg52/6ffffffbg10/bbg22/b7fbg21/5fff5g55/bg11/9fffffff7g139/3g23/7g1",
  "2/bg77/bg22/9dffffefffffcfffff9cffffag48/dg23/bg95/bg44/afag18/effffag31/7fefffffeffff",
  "ffffbg28/7g13/dfff5fdfff5fffff7fffffdfdfffdg35/dfbfffbg30/dg124/dg13/dfffffffffbfdfffd",
  "fffffffdfff9g35/dg297/bffb3g16/bffff7g33/7fffbfbg61/7g48/7ff7g158/5ffffdg17/9fffffffff",
  "7fefffffeaffffag33/7g14/dffffdg171/7g47/7fffffag17/6g14/dg18/dg11/dfffffdffffddg76/7ff",
  "dg15/5ffffb7g17/dg64/"]

/-- Packed bitset 13 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask13 : Nat := sunMask% [
  "g15/bg39/dg17/bg37/dg23/bg15/effffaffffffef7fffag47/bfbg171/dffffd5fff7g12/d5fff5g19/7",
  "fff7ffffff7g22/dg18/73g23/3fffffeg28/bfffff73g10/6ffffffbg10/bbg25/bg21/dfffffdg28/bg2",
  "4/bfffdfffffff9fbfffff7g135/bg22/bbfff7fffff7ffffffbg28/3g71/bcffffafffffcfffff9cffffa",
  "g18/9ffffbg17/dg12/effeg35/bg11/dg62/bffdg21/3g19/bfag18/effff2g13/3fffbfbfbfbfffffff7",
  "fffefffeg13/bg37/9fffdedg15/d9dfff9g13/bfffffffffbffffff7cfffdfbfffbg12/7g17/dg40/eg18",
  "/7fffff5ffff7g49/3f3f5g13/dfffff3fff7fcfffdfffffffcfff5g13/3fffff3g15/dg297/bffb3fff7f",
  "7fff7ffffffbffff7g33/7fffbfbg173/eg44/77f7f7g15/bg32/5ffffdg17/9fffffffff7fffffffeafff",
  "fag18/9ffffbfffffffff7feg17/dg161/efffffffff7g31/bfff3g11/7fefffag17/6g14/dg18/cg11/df",
  "ffffdffffdcg22/bg53/7ff5g15/5fbffb7g17/dg16/77fffffffdffffffff77g16/bffbffffffff"]

/-- Packed bitset 14 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask14 : Nat := sunMask% [
  "g15/bg39/9g35/6g43/bg14/efffffbffffff7f7fffag40/66fffffffag14/6ff6g135/7g17/5fffff5fff",
  "5g13/7fff7g35/cg15/dfdg37/6fffffeg52/6ffffffbg10/bbffff6g17/bffbg25/5g12/bffff7g41/eff",
  "ffffbffffffff7g134/bffff3g18/bffff7fff7ffffffffbg38/7g38/3g17/9ffff3dffffafffff4fffff9",
  "cffff2g41/eg30/bg95/bg41/effafafffff3fffff6ffffffebfffag31/7fffefffeg13/bfffef6g17/7g1",
  "3/dfff5fcfff5fffff7fffffdfdfffdg31/efffdfbfffbg30/d7g41/7g81/dg23/bfdfffdfcfffffffff9g",
  "35/dfffffbg48/cffefcg15/efcd5fff5g39/efeg168/bbfbffbbfff7g12/bffff7g37/bfbg61/7g51/7ff",
  "fffffbg11/bg138/5ffffdg12/8ffff8fffffffff7fefffffeaffffag30/6ff7fffffffeffffffdffffdg1",
  "8/97fffdg19/efffffffdfcffffffbffff5g30/66fffeg18/eg38/efefffffffff7g47/7fefffag17/6f6g",
  "12/dff9g15/cfefffffffffdfdfffffaffddg61/eg14/7ffdg104/"]

/-- Packed bitset 15 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask15 : Nat := sunMask% [
  "726bafffffff73519fffffff71519f60638fe8c98fe4ffcfe8c98ff545df6041ffffffffe9cd9f71519f68",
  "c5af72458f68f98f7373bfefebaf6f418fb55f91ffffffbffb99ffffff2048cf6466c4a0c092e64fd6f040",
  "80355191g12/2064983155f5ff5591304f88284090b9f999b8d8886f44ccb04881ffffffb371bfffffffa1",
  "4f8fbf7391b054fff555d5a04481e440b0a0f080g12/b151f3efc480f444ccaaf2f2b17191b9d9f9ff40a0",
  "754ed4ffffff777fffffffffe54ccf6d6ed4654cc6e54cc4ffffff65ccd5e76fe6fffffff54cd4f55dd56d",
  "cdc4754fccfffee675fdd5ffcccc6fccc43f6faaffffff33ffbbffffff337fbff2efaaa26faae66fee337f",
  "bb367fba226feaffffff226ffa777fff2a6ffa3a6faf6a6faa337fbbbbffbbef6feef9df99ffffffbbd9d9",
  "fffffff8c88fffea88f8c88aeccccda8d888acd898b9d999ffffffb8dc98b9f999aaeeaaffffffa8c888f9",
  "f99de8c889efc898g121/24c86ffffff335593ffffff204fff20668220c482e544e6204482244492aaeeaa",
  "g12/355db3f84482b8cc8a3f4482317593a8ccfa7ffd937fcca0ffffff3f51b1ffffff6fc4ef3f73b16f40",
  "aaef66f62ff0b06f44b02f4fa0ffffff3fd5b13f51f13f5fb13f42a86ff4e43f71b1efcefc6f40a8326bf3",
  "ffffff3351f1ffffffe645ff2263f16667f7ef45f5f245f126f5f533d1f1ffffffeecdff3351f9fffffffa",
  "c9f92af1f13371f1aac9f96f41fd3048f2fffffff359ffffffff2048ff206aff22c8f2effcf431fbf1a448",
  "f028faf2ffffff214cf83159f1f84cff3048f82848f131f9f5afccf87f48f0326fabffffff3773bbffffff",
  "644fdf2062ff64f4cfec44cf204889acd899205089ffffff2266bf39519939c4893f5c892840893f7199a9",
  "c8896f62ab744fd6g18/6f4fdf6c6fd6644ff7f44ff6654fdeffffff6f4fd6ffffff644fd6755ff7ffffff",
  "744fdeecdfde757fd7eccfde7f5fd7f448a4ffffff335195ffffff3f40cfecfedc6142a6e444c4a040c424",
  "40f4e8ca8cffffff20449f3151d7395595f1428cffffff3171f5ffffff6f4084f04c81g18/78448f626e88",
  "f0448affffffe1448464f49060ccf0ffffff644d9f7f5591e8448071759f684c88f17599e9fc88ffffff33",
  "6ea6ffffff3373b3ffffff276aaf2362a22372eaeffeeefbeaaa2762b22f66b2ffffff2366b23377bbab66",
  "a2bbeaaa2f62a3ffffffabeaab6f62a2g12/b3f395ffffffb3f39fffffffa2e2a6e6e6c4aaef8dffffffa2",
  "e284g12/b7f395eae684b2e2fcaaea8cf3f795afea8ceff2f4b9dd9dfffffffbdd9dffffffb9fd9ff9fffb",
  "bfdd9bfdddddf9dd99bddd99f9dd99ffffffb9dd99b9fdf9b9dd9db9ddb9b9fdb9b9fdffb9dd99ffdd9f72",
  "fba2ffffffb3f3b3ffffff23e2af22e2a22ae2f2e7e6e662e2a226efbe22e2a2ffffff26e6ba33f3b32ae7",
  "afffffff2ae2a233f3bfaeeaaa6fe2af3059f0ffffff335f91fffffff051af287381ffffffe475c6625580",
  "24f192215fa0ffffff6455d4b9d999a8df8cf273aafa73a2717191a8f98fefd998bce88ffffffff77191ff",
  "ffff35f19f2662a3246082e464c42e62a62c6090246080ffffff246590757b912c648134608c2c60803571",
  "f1acef886f608070c89fffffff33df91ffffff64f4cf20e3f02ff08fe4c4d420c280f4c1f031d191ffffff",
  "aacc9931d1f528c480ffc088a9c08631ff91fcccccffe0803f48f0ffffff3351f1ffffff20c0aff0668324",
  "4082f555f7285484e44cd63050cfffffff32449fffffff28448f304388a8cf88317f91ffffffeff2c3b07c",
  "88ffffff33d1d9ffffff2f508f2072ff22508af454fc2272abf455fc247ff8ffffff205f987f55dd2f5488",
  "307f886c54ccf175b9a8d888efd898"]

/-- Packed bitset 16 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask16 : Nat := sunMask% [
  "726bafffffff73519fffffff71519f60638fe8c98fe4ffcfe8c98ff5419f6041ffffffffe9cd9f71519f68",
  "458f70418f68f18f7373bfefebaf6f418f315f91ffffffbfd999ffffff20408f6466c4204092e44fd4f040",
  "80355191g12/2044903151f1ff5591304f88284090b9f999a8d8886f44c4b04881ffffffb3519fffffffa1",
  "4f8fbf7391a050fff555d5a04081a44090a0f080g12/b151f1af4480f444ccaaf2f2b17191b9d9f9ff4080",
  "754cd4ffffff777fffffffff654ccf656ed4654cc6e54cc4ffffff654cd5676fe6fffffff54cd4f55dd56d",
  "4dc4754fccfffee6757dd5ffcccc6f4cc43f6faaffffff337fbbffffff337fbff26faa226faae66fee337f",
  "bb267fba226faaffffff226ffa777fff2a6ffa326faf2a6faa337fbbbbffbb6f6feef9df99ffffffbbd999",
  "fffffff8c88fffea88f8c88aeccccda8d888acd898b9d999ffffffa8dc98b9f999aaeeaaffffffa8c888f9",
  "f999a8c889efc898g121/04c82ffffff335593ffffff204fff206682204482e544c6204482244492aaeeaa",
  "g12/315593f84482b8cc8a2f4482317593a8ccfa7ff5933f48a0ffffff3f51b1ffffff6f44ef3f73b12f40",
  "a2ef66f62ff0b02f40b02f4fa0ffffff3f55b13f51f13f5fb13f40a86ff4e43f71b1efccfc6f40a0326bf3",
  "ffffff3351f1ffffff6645ff2263f16667f7ef45f5f241f126f1f13351f1ffffffeecdff3351f1fffffffa",
  "c9f92af1f13371f1aac9f96f41f13048f0ffffff3359ffffffff2048ff206aff2048f2effcf431f9f12448",
  "f020f8f0ffffff214cf03159f1f84cff3048f82848f131f9f1afc8f87f48f0326fabffffff3373bbffffff",
  "644fdf2062ff64f4cfe444cf204089acd899205089ffffff2266bf3151992944893f50892840893f7199a9",
  "c8896f62ab744fd6g18/6f4fdf646fd6644fd7f44fd6654fd6ffffff6f4fd6ffffff644fd6755ff7ffffff",
  "744fdeecdfde757fd7eccfde7f5fd7f04884ffffff335195ffffff2f408fecfedc214086e444c420408424",
  "40f4a8c88cffffff20449f315195395595f1408cffffff3171f5ffffff6f4084704c81g18/60448f606680",
  "604482ffffff61448064f4906044f0ffffff60459f7f559168448071559f684480717591e9fc88ffffff33",
  "6aa2ffffff3373b3ffffff2362af2362a22372a2effeeefbeaaa2762b22f62b2ffffff2366b23373b32b66",
  "a2bbeaaa2f62a3ffffffabeaab6f62a2g12/b3f395ffffffb3f39fffffffa2e2a6e6e6c4aaef8dffffffa2",
  "e284g12/b3f395aae684b2e2fcaaea8cf3f395afea8ceff2f4b9dd99ffffffbbdd99ffffffb9fd9ff9fff9",
  "bfdd9bfdddddf9dd99bddd99f9dd99ffffffb9dd99b9ddf9b9dd99b9dd99b9dd99b9fdffb9dd99ffdd9f32",
  "fba2ffffff33f3b3ffffff23e2af22e2a222e2f2e7e6e622e2a226efb222e2a2ffffff22e6b233f3b32ae7",
  "afffffff2ae2a233f3bfaaeaaa6fe2af3059f0ffffff335f91fffffff0518f207381ffffffe455c4205180",
  "245190215f80ffffff6455d4b9d999a8df88f273aafa73a2317191a8f98fefd998bce88ffffffff77191ff",
  "ffff35f19f2662a3246082e464c42662a2246090246080ffffff2465903571912c64813460882c60803571",
  "f1acef886f608030c89fffffff33df91ffffff64f4cf20e3f02ff08fe4c4d420c080f4c1f031d191ffffff",
  "a8cc9931d1f128c4803fc08829c08031ff91fcccccffc0803f48f0ffffff3351f1ffffff20408ff0628120",
  "4082f555f52050806444d420508fffffff20449fffffff28448f304188a8cf88317f91ffffff6ff0813058",
  "88ffffff335199ffffff2f508f2072ff20508ae454fc2272abf455dc205ff8ffffff205f987f55dd2f5488",
  "305f886c54ccf17199a8d888efd898"]

/-- Packed bitset 17 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask17 : Nat := sunMask% [
  "g38/dfdfffffffffefffffffdfff5g11/cfdfffdfdfffffffffdfdfffffffff7g11/4fffff7ff7g25/7fff",
  "7f7fff7fffffff77ff7g19/7g15/7f7g30/cefdg31/ddg11/eefdfdffffffffddg14/dfffffffdffddffff",
  "ffefffdffddg49/7g17/7g17/7g29/7g18/6ffeg25/eeg40/e7g10/efffeff7ffffe6g17/6feeg14/ddg35",
  "/cffffffdfffdfdfffffffffdedfffffdg15/ccdffffdfffffddfffccg124/6ef6ffffffffdfdg15/eefef",
  "ddfd7fffffffd7df7fe6ffeg33/ddfffffffff7dd7fdddfffffdf7g125/7g44/7ffff7g48/7ff7ffffffff",
  "7g17/ddg15/67efff7dff7g13/44ffcg13/76eg15/55ffdg14/ddffff5df5ff7g28/77ffff7g11/efefffe",
  "ffffff7g10/77g17/7fffff7fffff7g11/7fefff5g29/6fffff7g11/6g25/dg15/dfdfffdfdfff7fffffdf",
  "dfff5ffffffef4g25/efefef7fff7fffffffeecf6ffcffcfddffdfffffffdceg13/df5dffdfffffff5fdf5",
  "ffffffffecefffeff7g25/6effff5ffdffffffffdfffdfcffdefdddfdfffffff6effffffdd5fcfffcfffff",
  "ffcdddffdffddg14/7g28/77ff7f77g16/7ffffff7g11/7g14/7ffffffff7g17/7g19/ddg19/7fff7fffff",
  "ffeeg10/7ffd5g16/d7fffffff7g11/7ffd5fffffffffef5ffddfdffffffffddg24/dffffffffdfdfdffff",
  "ffffddddg17/dffffffffddfdfdfdg16/ddfffffff7g25/6eff7g25/7fff7fffffff6effffffff7feg17/7",
  "g18/7dg12/dg41/dfff7g18/ddfffffdfff7g12/dfffffddg158/6fff6g13/efff6f7fffeg13/effffffff",
  "f7fffff7g28/e6ff6cfdfffffffffdfdg13/66ef7ff7fd7fffffffe7ff5feefdffffddffffffff66edffff",
  "ffffeffdff77fddfeefdff77ff5fffffffffeeg56/5fffff5g19/dfffffffff5fffffffdfff5fdg11/dff"]

/-- Packed bitset 18 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask18 : Nat := sunMask% [
  "g38/dfdfffffffffeg11/5g13/dg27/7g199/ddg33/efffffffdg206/7g23/7g83/dfdg17/dg16/ddg10/d",
  "dg168/7ffffffff7ff7g50/7ff7g187/7g48/7g29/ddg16/7g23/5ffcg50/ddg40/7g16/eg12/7g11/7g29",
  "/7g47/7fffff7g11/6g25/dg21/dfdfffffffffdfdg48/7fffffffefff7fffffcfdg11/dg15/dg15/df5g5",
  "2/dg12/dfffffffffdg17/dd7fffffdfffffffffddfffffdg44/7fff7f7g17/7g33/7g79/eeg32/7g19/7f",
  "ff7g27/dg46/ddfdg31/dfdg55/7g25/7g11/7fffffffff7g19/7g78/7g208/7fff7g17/7f7g33/7g62/7f",
  "ffffffdfffffffff7g12/ddfffffffff7fdg21/efdfff7g70/5fffff5g19/dg21/dfdg14/"]

/-- Packed bitset 19 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask19 : Nat := sunMask% [
  "g14/ddbg15/6fafffffag15/eg18/dbg17/efffffag11/bfff6fag17/bg14/57fffffcfbff6cffffafeaff",
  "f5fbg14/57fbff3g11/55ffff9dg10/8dfbg140/7g23/54fe7f54cf4fffffff5cff5g19/75df7fffffff74",
  "ffcg14/ddfdffddfdg13/3ffbg14/6efaaff6fabfefffeffffbbff7g16/7fffbg13/effeffaffaafffffff",
  "bffffff6feg15/ddfdg19/ddffffcccffffffadfddfbdg15/dbffbffbg14/8fffcfffffff8dcbfffccbcg1",
  "33/b7fbg20/bfff7ff77f7fff7bfffffb7g20/7ff3g16/bbg33/dfbg17/bfffffbfffefefffef9fffffbg2",
  "3/bfffffffffefcfffcfcfffffffffefffffcg34/67f1ff6ff7ff45f5g11/7g15/dffff55g17/dfdffffff",
  "ffddfdffcdfdg13/3g17/2feg11/efefffffbfe6ff6g13/37ffbf37ff3fffffff66ffefefeg16/6ef2g14/",
  "77fbg13/96ffffdffffff77fffcfffdfdfff9g13/b7fffff5ffbffffffff5ffdfafffbg14/67g33/e6ff6f",
  "55ffffcfff6f7g23/57ffff77ff7g14/dg10/ddffeff7ff7g13/3f7f5g13/dfffef3ffa7f4c5f5fffffff4",
  "cff4g13/1fdfff3dg10/5ffecg20/c7a4g133/7f7f7g13/3f6e6f3ffeefffffefbfeabf7efbg14/bffb3g1",
  "4/eeeeffffbg10/efffff7aag13/3f7g21/3eff6f7f7f7fbg31/7f7ffffffffe6fefbfefefffffffffefef",
  "ffefeg133/3f7b3g15/6a3g19/7g20/bbf3f7b3g13/bffbbfffffffffebg21/5fbdg16/a9ffffffff75fff",
  "ff7abfffffag20/ddfbffffffff77eeffffaefffffffffdbfffddb8g155/efffffffff7g13/bg16/bbfff7",
  "g11/7fefffefefffffffffefefff6fag15/5g15/8f6afffcfaffdddfff9ffaffccg16/bfdbg14/ef7eff8d",
  "fag16/eeg14/7d5g15/577fff75fbg11/bff55g16/5ffbfff55fffffffff77g19/bfffffff"]

/-- Packed bitset 20 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask20 : Nat := sunMask% [
  "g116/6g41/effffeeffffeg59/dg281/7ffffff6ffffefffffffffbg19/7fffbg19/bg11/bffffff6g18/d",
  "g28/ecg55/efffffffffdffffecfeg133/bg23/bfff7ff7ff7g35/3g17/bg170/6ff3ffffffff6df5g11/7",
  "g21/dg17/dg11/dffffedfdg33/eg22/6ff6g14/7ffbfffffbg15/eg16/7ff7g17/bg13/b6ffffdffffff7",
  "ffffcfffffdfffbg13/b7ffffffffbg32/6g35/6ff6fd7ffffdfff6f7g23/57ffffffff7g25/dffffff7ff",
  "7g13/bg21/ef3fffff4eff5ffffffffeff4g13/1g42/eff4g151/3fff7fbg11/bfffbf7g17/bfff3g55/bg",
  "23/3eff6f7fff7fbg33/7g13/bfeg17/efeg133/bfffbg17/7g41/bfffff3g13/bg39/dg26/7g14/bg21/d",
  "fbg27/dg163/eg65/eg17/eg15/dg17/effffeffffffdg10/eg60/eg17/dg21/7g17/5g17/5fffffffdg38",
  "/"]

/-- Packed bitset 21 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask21 : Nat := sunMask% [
  "g15/dg40/eg59/eg34/dffffffeffffeeffffag41/dfffffbg179/5fff7f7fff7fffffff5fff5g19/7fff7",
  "g49/3g29/eg47/efffffbg11/bg25/dfdg19/dfffffdfffffffffdfdfffdg37/bfffdfffffff9fdg141/bg",
  "23/bfff7fffff7g35/3g17/bg53/bfffffbfffefefffff9fffffbg23/bg17/dg15/eg40/efffffedg53/dg",
  "11/dffffeg16/3g17/bg24/eff6g13/7fffbf3fff3fffffff7effefffeg37/bg13/9fffffdg11/cfffdfdf",
  "ff9g13/bfffffffffbg11/dg20/eg86/7g49/3f7f5g13/dfffef3fffff4e7f5fffffff4eff4g13/3fffff3",
  "g15/cg20/eg138/7f7g13/7fef6fbfffefffffefffffff7eg20/7g39/7g39/3fff7f7fff7g45/7fffbg155",
  "/7fff7g15/ef7g43/7fff7g53/dg17/9fffffffff7g13/eg23/bfffffffff7feg179/efffffffff7g31/bf",
  "ff7g11/7fefffeg17/6g17/dg15/cfefffffffffdfdfffdfffffceg60/eg17/5g15/5f7fff7g17/dg17/7f",
  "ffffff5fffffffff7g28/"]

/-- Packed bitset 22 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask22 : Nat := sunMask% [
  "g16/bg15/efefffffbg71/bfff6feg17/bg21/cffffeeffffag24/7g34/8ffbg260/bffbg17/eefffffffe",
  "fffffffffbff7g16/7fffbg31/bg25/dg27/cg11/dffbg38/eg11/8fcfffffdfeg133/bg23/bffffff77g3",
  "7/bg17/bg170/efffff6fffff4g35/dg35/cg59/6ffeg14/7ffbfffffbg15/eg37/bg14/6ffffdffffff7f",
  "fffcfffffdfffbg13/b7ffffffffbg32/6g35/6ffef55ffffffffef7g23/5g24/dg10/dfffeff7g16/bg21",
  "/efbffbff4c7fffffffff4cffeg13/1ffffffdg35/cfeeg151/7fffffbg11/bfffbf7ffbg74/bg23/3ffff",
  "f7f7g207/bffbbg15/eg66/bg35/bg27/75g13/bg21/dg18/bg10/dbg162/eg41/bfff7g31/efffffeg15/",
  "dg17/eefffefbffffdg10/eg43/bg16/eeg16/dg17/7fff7ffbg14/dg17/5fffffffdg30/bfffffff"]

/-- Packed bitset 23 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask23 : Nat := sunMask% [
  "g15/dg40/eg59/eg34/dffffffeffffeeffffbg41/dfffff9g11/9g143/7g23/5effff7fff7fffffff5fff",
  "5g19/7g11/7effcg15/dg21/3g24/effffeg47/efffffag11/bffffffeg20/dg26/effffffffdfffffdg41",
  "/cg151/bg23/bfff7fff7f7g11/7g23/3g53/bg23/bfffffefffff9fffffbg23/bg15/cfcg15/cg35/7g11",
  "/5g65/dg21/bg17/2g15/efffffffeeff6g13/3fffbg13/7effefefeg16/eef6g17/bg13/9fffffdg11/df",
  "ffdfdfff9g13/bfffffffffbg11/dg20/eg40/dg35/7fffff7fff7g25/dfffffffff7g13/3f7f7g13/dfff",
  "ef3fff7fcedfdffffffffeff4g13/3fffff3g11/dfffcg20/effcg135/7f7g13/7f7f7fbg17/7g17/bfffb",
  "g39/7g39/3fff7f7fff7g45/7fffbg155/7f7g17/7f7g41/bf7f7f7g17/bg35/dg17/9fffffffff7g13/ag",
  "23/bfffffffff7fffffffeg17/cg155/eg41/bfff7g11/7fefffffeg15/7feg15/dg15/cfefffffffffdfd",
  "fffdfffffceg40/cg19/eg15/7f5g15/5f7fff7g17/dg25/5fffffffff7g28/"]

/-- Packed bitset 24 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask24 : Nat := sunMask% [
  "g16/bg17/bfffdfbfffffffffeg11/4dg12/bg35/bfff6fbg17/bbg13/7fff7ffcffbfffffffa6ffbg19/1",
  "7fbbg11/bg19/cffbeg22/bg42/bfffeeeg17/bfffffafffffffffeg18/bbg133/bffbg14/3ffag14/3fff",
  "bfffffef66feefffffff77ffbfffffffbfffafffffffb7g10/bg24/ddfbg14/eebbffdg10/9fffbfdfffff",
  "dddg12/bbfffdfbfafffafffffffbecfffffffff8fcffffecbag133/bfffbg14/eeeafafff2ffffffff7g3",
  "2/3fefffeffffffffeg20/3g179/7fff7f7g15/dfbg13/eg13/dffff6dg16/ddg16/7eg22/5ff6fffef6g1",
  "1/bfffff3g15/cg11/dffff7df3g17/bg14/6ffffdffeffffffff8fffbfdfffbfc5g10/b7fbfffdffbfbg3",
  "0/6fabg31/e6ff6fe6ff7fffffff76g22/7g24/dg10/efffeff7ff7g13/bfdbg14/efefef36fag14/44ff6",
  "ffcefefffffff17fbfffdg35/6ca6g151/3fff7fbg11/bfffbf7fff3fff7fffffffff3ffb3fffffffbfffb",
  "g22/bfffffbbg13/bg23/2efe6fffffffaeg11/efe6g17/7fbg11/bg13/efffffef6g133/bffbg15/eee7g",
  "25/6eeeg11/bbfffff3fag11/aeebg10/ebg23/bbg41/bff7g18/dg17/7bg10/dbffffffbg136/bg14/7ff",
  "f6g19/7fff7g16/bffffffffdfffeg23/efffff6g15/dg17/6afffefag15/effffff4eg11/bg21/efbg16/",
  "eeg16/dg21/7g17/5fffff5g11/5fffffffdg35/dff"]

/-- Packed bitset 25 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask25 : Nat := sunMask% [
  "g16/bg21/dg11/eg11/5g49/bfffffbg18/bg17/7ffcffbffffffff7ffbg19/dg15/bg19/efffeg89/bfff",
  "ffbfffffffffeg19/bg169/bfffbfffffeg14/7g10/bfffbfffffffb7g10/bg24/ddg22/dg10/dfffffdff",
  "fffddg13/bg22/dfffffffffdfcfffffcbg134/bg23/bfff3ffffffff7g68/3g254/ddg16/7g23/5ffeg23",
  "/3g27/dg40/7fffffffeffffffffeg12/7g11/7g43/ag33/7fffff7g11/6g47/dg34/bfdbg20/b6g16/4cf",
  "feg13/9ffbg40/ea6g151/7fff7fbg17/7fffbg13/bffbffffffffbfffbg22/bffffffbg13/bg35/beg32/",
  "7g33/ef7g155/7g47/7g53/bg44/7g18/dg18/bg10/dbffffffbg136/bg14/7fff7g19/7g20/bg36/effff",
  "f6g15/dg22/efag15/effffffdg12/bg21/efbg16/eeg56/5fffff5g11/5fffffffdg35/dff"]

/-- Packed bitset 26 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask26 : Nat := sunMask% [
  "g16/bg23/bg35/bg35/bfff6fbg17/bg21/cg10/ag23/d7fbg32/effbeg280/eg18/bg19/7fffbg31/bg24",
  "/ddg22/dg16/dg20/bg32/8fcffffecbg134/bg23/bfffbg41/bg35/bg217/eg18/eg59/7ffeg17/bfffff",
  "bg15/eg37/bg14/6ffffdg11/8fffffdfffbg13/b7fffffdffbg32/6g35/6ffeff7g10/7g23/7g24/dg14/",
  "eff7g16/bfdg19/efbffag14/4cffeg13/1ffffffdg35/efaeg151/7fffffbg11/bfffbf7g17/7g38/bfff",
  "ffbbg13/bg97/efffffefeg133/bffbg16/eg42/bbfffffbg16/bg35/bg42/bg21/dg18/bg10/dbffffffb",
  "g155/eg40/bg36/efffffeg15/dg17/6efffefag15/eg19/bg21/efbg16/eeg16/dg21/7g17/5g17/5ffff",
  "fffdg38/"]

/-- Packed bitset 27 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask27 : Nat := sunMask% [
  "g16/bg45/5g49/bfff6fbg17/bbg20/cffbfffffffefffbg19/dffbg32/effbeg295/bfffbfffffeg38/7g",
  "10/bg24/ddg22/dg10/dfffffdfffffddg13/bg32/cfcffffeebg134/bfffbg19/afff2g41/3g14/eg20/3",
  "g217/eg18/eg17/ddg40/7ff6g23/3g27/dg25/bg19/dffeffffffff8fffffdfffbfd7g11/7fbfffdffbg3",
  "2/6fabg37/e6ff7fffffff7g23/7g24/dg10/efffeff7ff7g13/bfdbg20/b6g16/44ff6g13/9ffbfffdg35",
  "/6fa6g157/bg17/7fff3g13/bffbg35/bffffffbg13/bg51/7g17/7g35/7g203/7g14/eeg79/bff7g18/dg",
  "18/bg10/dbffffffbg136/bg59/bg36/efffff6g15/dg22/efag15/effffffdg12/bg21/efbg16/eeg56/5",
  "fffff5g11/5fffffffdg38/"]

/-- Packed bitset 28 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask28 : Nat := sunMask% [
  "g16/bg23/bg35/bg35/bfff6fbg17/bg21/cg10/eg23/dffbg32/dffbg300/bg43/bg11/bg24/ddg22/dg1",
  "6/dg20/bg21/eg10/dfdffffecbg134/bg23/bfff3g77/3g179/7g23/bg32/eg17/ddg17/eg22/7ff6g23/",
  "3g27/dg25/bg14/7fffffffeffffffffafffbfffffbg14/7ffffffffbg32/7febg32/6fffff7g59/dg17/7",
  "g16/bfdbg18/efbg17/4cff6g13/9ffffffdg35/eda6g151/7fff7fbg11/bfffbf7g17/bffbg56/bg23/3e",
  "ff6fffffffbg33/7g33/efeg133/bffbg18/7g40/bffffff3g13/aeebg11/bg88/dg18/bg10/dbffffffbg",
  "155/6g23/7g16/bg42/6g15/dg17/effffefag15/eg19/bg21/efbg16/eeg16/dg39/5g17/5fffffffdg35",
  "/dff"]

/-- Packed bitset 29 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask29 : Nat := sunMask% [
  "g13/bfdffffffff797dff62fffff9g10/e9edfff56dg15/bg10/ecedff766fffe8fdg14/ef6g15/bg11/66",
  "6eff77ffffbfffffe66ffff76eff377g21/37ffffff7fff76ffffaeg10/bfffffef6eg26/e56fffffffffb",
  "17ffff5fff5e36ff9fffff1g18/bffff3efeef5f4effcaefefaffffffb9fffbff6ff4g12/77g10/e5ffff6",
  "deffc757fffe56ff5ffffff75fdf5g19/5fdff6feff675fffcfffffefffffffffdfffffdf5g17/bffffff7",
  "b7ffffeeffabf7ffbffffff7ffffb3ffffbg12/3f7ffb7fffff6e6ffe7e6ffffafffaffffffbbfffbef6ff",
  "eg12/bffdfdffffffffecg14/efeeffeffffcaffcfcg12/bg11/efeffeffffffaffcfcfffffffffdffefec",
  "g134/3b7fffffffff786fffffffff39fff3ff6ef6797dffbe6ef2g32/edfeg12/bffdfbg18/3ffdf9fffff",
  "f6fecff3fffff7ffffbefeefe6ffcf86fecfeg18/3ffffb7ffffd7feffceffffcg30/bffdg10/6dff3feff",
  "1ff7ff7ef6ffdffffffaffdf5g18/3ffdfbg12/affdf9ffffffbffdfbefedg15/bfdffffffff60ecff60fe",
  "ff33fff3effef4ffffffac6ff0g13/37ff9g12/756ffcaafcf9ffffffbffdfbff6ef4g12/bf7ffbffffff6",
  "c7fff296fff7dffffec6fffffffffbdfff9g12/bb7ffffdfffb7deffd7f7ffda8g10/b9fffbff6g27/6fff",
  "ff6eefff7dfffffdefff7g23/7fffff7dg10/7deg16/dg22/b3fff7g12/ecfefcf1fff7e4eef4e3ecfeffe",
  "cf4g12/b3fffff3fdf7fffdf5f5fffcg18/efecf4g25/86cfff26efff17ffbfffffff9effcf5fdf1g13/7f",
  "ffffffdf3fc6ff5fffffff8fefafffffff9fdfbg18/777ff7g12/337ff7f37ffbfffffffbfffb377g15/3b",
  "7ff3ffffffff7fffffffffbffffbffffffbfffffff7g16/3g22/b3fff7f7fff7ebeg27/bfffffeeeef6f7e",
  "fffaafefeg15/efeg13/bfdfffffffffbg23/9fdf9fdfdfdg12/bbfffbf9fdfbfdfdfdfdfdfdbffffbffff",
  "fffbfffbfffdg14/b7fff3ffffff63efff6ffff73bfffbg14/eg15/37ffff33fff3eeefffffffffbbfffbf",
  "fffffbffffbg18/737g10/17dff297fffffffffe77fff63fdff25fdg14/777fffb9fdffedffffff7ffffbg",
  "10/b9fdfffffdg15/7fff5fffffff5fdfffffef7f7fff7fcfefcfffefefffcf4g13/7fffff5fff7fefef7f",
  "4fdfefdfdfdg15/dfcg24/eefffff6fff23ffffff7ffff6ffffaf7fff3g12/bffffb77fff76efff6fffffe",
  "affffeg17/eg13/7fdfffffffff4ecfff46efff57ffff57ffffdfffffcecg15/77g10/d6cffff6ffffcg19",
  "/eg14/37fdffffffff7ffdfff5ffff37g17/5fdg14/3fffff7ffdfffffdff77g25/dff"]

/-- Packed bitset 30 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask30 : Nat := sunMask% [
  "g15/dg14/6g26/dg38/eg17/eg35/77ffffbffffff6g34/7g11/77ffffbeg10/bg48/dfffffdfffdfffffd",
  "fffffdg31/cfffcg13/dfffffffffcg13/7g16/effffff5fffff7fff7fffffff5fdf5g19/5g11/7fffcg15",
  "/dg39/effffbg35/3g17/7efffffag10/bbffffeg22/dg35/dbffffdg12/bg23/affefcg150/7bg22/bbff",
  "f7fffff7ffffffbffff3g72/7ffdf9g12/3g10/bfffffefffff9g24/3g17/effffcg48/3ffff1fffff7fff",
  "ffdg11/5g18/3g22/dffffffbffffbg19/bg16/e2fefffffff3fffff6ffffffeefff6g13/3fffbg13/7fff",
  "eeefeg13/bfffef6g17/bg12/29fffffdg16/bdfff9g12/bbfffffdfffbffffff7ffffdg157/3fff7g13/d",
  "fffdf3fff7fcfffdfbfffffffdf5g13/3fffff3g11/5fffdg21/df5g31/eg17/dfffcfdfdfdg21/df7g13/",
  "cfefeg30/77fff7g12/77fff7f3fffbg13/7g16/bbfffbg18/bg59/b3fff7fffffffbg28/bg18/afefeg15",
  "/efeg72/bffffbg18/bffffbg11/bg19/7fff7g12/6ffff7bbg34/37ffff77fff7g12/bffffbg11/bg18/7",
  "g17/2g23/ag17/7fffffbffdg26/bffdfffffdg157/eg59/efffffeg17/eg15/dg15/cfefffffffffdffff",
  "fdfffffcfdg39/cg19/eg14/77g17/5ffffb7g17/dfdg14/3fffff7ffdffffffff77g25/dff"]

/-- Packed bitset 31 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask31 : Nat := sunMask% [
  "g116/6g34/7g59/7g65/9g15/dfffffbg23/bfffffffceffcg23/dg37/7g17/7fff7g31/7fffeg55/eefff",
  "fffffbg11/bg37/e6ffffafffefffffffbfffbff6g18/dg37/eg45/cg11/dffffecg135/bg23/bfff3g17/",
  "7g239/7g53/bffeg16/bg17/2fffffffff7g13/e6ff6g13/37g16/76ffeg17/bff7ff7g17/bg13/b7g26/b",
  "g13/b7ffffffffbffffffff7g20/bff7g34/eeffffdg71/dg23/bg21/ef3fff7fffffffbfffeffeff4g13/",
  "3g17/5fffcg20/edg33/77ffff37ffbfffffff9fffffdfffbg13/7fffffffdf3g13/9fffbfffffffbfffbg",
  "37/3fff7f3fffbfffffffbfffbf7g17/bg83/3fff7fffffffbg47/efefeg15/efeg101/bg11/bg23/bg17/",
  "7fbfffbg14/eg16/7fffffffff3g13/bg15/bg87/dg10/7g18/dg163/6g23/7g35/efffffeg17/eg15/dg1",
  "5/67fffff7g16/eeg16/77g17/7ffffeg19/eg17/dg39/5g25/dfffffffff7g25/dff"]

/-- Packed bitset 32 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask32 : Nat := sunMask% [
  "ffffffb3f373fffffff3f3b3bff3f3b3f373bbff3333ffb33bf7f3f3ff37ffffbb7bf73b33f333fbffbb33",
  "ff33bbfffbf7fbbf7ff77f3bf333fffbbb66f666a2f22226ffa2fffffffff2a2e2f772aafffa22ffa22af2",
  "f222fff2f2ff22faf32a22f222ffffff33f33773ff7b22f2a2eef66e32f272effeee76f666a2f626g12/ef",
  "ff67a2f66632ff2622ffa633f7f723ff37f3ff376af6ae22ff2622f6663ff73733f77f36f6f66ef66e23f6",
  "f6afffaef6f66ff2f223ffff23f3f3b3fff323fafaeff2ff2bf2ffa3f2f2f3f3ff33f2ff23faf22bf2f223",
  "f2ff33f3f33ffbf37bf2f3a3fef6g11/aab6fff6ffff33f2fff2ffff3bfaff66faff26fafffafffffffaff",
  "6ff2fff3fffff2ffff62f2ff23feff66f3ff33f3fffffaff2af6ffe6f2ff23feffeefe6f6f7b2f22227ff6",
  "2f3f3b3affa33ffffff22ff2af2ffa226f2f222ff32f2ff226af22bffffff23f223g13/2f2b26ef66e2afa",
  "32affaaf6ef666a2f2f2e6ff66f3f3b3aff222a2f2f2ffffff22ffb222f2f2aaffbafaffaa6aff2affffff",
  "22f2ff33f333b3f37b33f3b36ef66e22f23aaffaaa76f6efb2f7f337ffbbf3ffb3bff6a3b6f6e376ffe77a",
  "ffa3ffffff32ffbbf2ffa37af6ab32ffa3f2fea33ff7bf33f7ffbafeabffffff7ffff7fffeabe6fe6eb3fb",
  "37a6ff26fffbb7affaa6b2fa6fa2ff26a2ffafa2faf6a2ff36f6ff66fbfb3fffffffa6fa2fb3fb77ffffff",
  "a2fae6ffffffa2fa36ffffff77ff77a2fa27f6ff62f7ffbbfffb33a2fb62a2ff3266ffe6ffffffaaffbaf2",
  "ffa2ffffff6afa22f2fa3233fb3733fb7bffffffeefe6e22fa36affaaaffffffaff27237ff33f3fbf3ffff",
  "ffaafafaf2fff233ffb222f2f2baffbaf2ff326af23b22f232fafafaffffff33f77f22f2b26ff67e22f632",
  "affabag120/77f777a2f22b26ff27f7f3b3eff623a2f36722ffa33fffb377fff7f2ff33f2ff23faffabfff",
  "fff22f6f3fffffff3f37f22f6a36ef66g10/aabeefeefaefaafaeffaffffbbfffffffaefaefaeffafaeffa",
  "faefaffefffbfffffafeefaafaefaafaefaafbffbbfbffbffaefaaffefeefaefabfbffaaf66f666ffffff2",
  "fff2af3f3b3eff666a2f36222ff22ffffff22f2f6f2ff32ffff226af2fa22f22f2ff262ffffffbbfbfbe6f",
  "6e66ff66faaf232affaaa77f7f7a3f22227ff22f3f3b3aff22fabfeea2bff2223ffaaffffff2bff72f3ff2",
  "26bf22afbfbaa67ff6f73f3333bfb7f27f2a2fffeef67f676g18/37ff37ffffffafff26a2f2e62aff26faf",
  "ffe22f2f772ff36f6ffe67ff22f22f22622f62633f33733ff7f32f2a66ff66ff2f236g19/effaffbf3bfff",
  "f22fbaf26f3aff2f3affff3af2ff3aff3ffaff2f7af2ff3bf33g13/3ff7ff3ff2af7ef6ff7af23fbffaef6",
  "ef666f2f2g11/bbfaff222a2ff6222ff2222ffa222f2f22aff32f6ffe2eafa2a33f33fffffff73f3f3ffff",
  "ff26f2a27ef67e22f23faffaaa66ff6fa3ff2f66ff2ff7ffbfafff2fb2ff6f66ff6fa2ffaf22ffff2eff3f",
  "f3ff6f6bffff22ff2faaffaf33ff3f33ff7ff2ffaf6eff6f22ff7fafffef66f666a2f22236ffa2fff3b3af",
  "f262aff26222ff222affa222f2f222ff32f2fff27bf37f22f22a22f22233f33333f37b33f3b36ef66f22f2",
  "faaffbaa67f76fbbfbbf66ff6ff3f3bfbff33faff36f32ff2f23ffaf26f3ffa2ff3ffaffaffbfbbf22f32f",
  "22ff3fb3f33ff3f37f22ffff6ef76f2af33ffffbag124/e66fffa6e3fff7ffffbffaffa66affa663fff77f",
  "fffff2ffaf67fff76ffff666ffa6e2ffa672ffa663ffb77bg11/6ffe6e2fff76affaee"]

/-- Packed bitset 33 in the quad geo5r03pos x certificate. -/
noncomputable def certificateQuadGeo5R03PosXMask33 : Nat := sunMask% [
  "ffffffb3f373fffffff3f3b3bff3f3b3f37333ff3333ffb333f7f3f3ff37ffffbb7bf73b33f333fbffbb33",
  "ff33bbfffbf7f3bf7ff77f33f333fffbbb66f666a2f22226ff22fffffffff222e2f772aafffa22ffa222f2",
  "f222fff2f2ff22faf32a22f222ffffff33f33773ff7b22f2a26ef66e32f272effeee76f666a2f626g12/ef",
  "ff67a2f66632ff2622ffa633f7f723ff37f3ff376af62e22ff2622f6663ff73733f77f36f6f66ef66e23f6",
  "f6afffaef6f66ff2f223ffff23f3f3b3fff323fafaeff2ff23f2ffa3f2f2f3f3ff33f2ff23faf22bf2f223",
  "f2ff33f3f33ff3f37bf2f3a3fef6g11/aab6fff6ffff33f2fff2ffff3bfaff66faff26fafffafffffff2ff",
  "6ff2fff3fffff2ffff62f2ff23f6ff66f3ff33f3fff7f2ff2af6ff66f2ff23feffeef66f6f7b2f22227ff6",
  "2f3f3b3aff233ffffff22ff22f2ffa226f2f222ff32f2ff226af22bffffff23f223g13/2f2b26ef66e22f2",
  "32affaaf66f666a2f2f266ff66f3f3b3aff222a2f2f2ffffff22ffb222f2f2aaffbafaffaa6aff2affffff",
  "22f2ff33f33333f37b33f3b36ef66e22f232affaaa76f6efb2f7f337ffb3f3ffb3bff6a3b6f6e376ffe772",
  "ffa3ffffff32ffb3f2ffa37af6ab32ffa3f2f6a33ff7bf33f7ffbafeabffffff7ffff7fffeabe6fe66b3fb",
  "37a6ff26fffbb7affa26b2fa6fa2ff26a2ffafa2faf6a2ff36f6ff66fbfb3fffffffa6fa2fb3fb77ffffff",
  "a2fae6ffffffa2fa36ffffff77ff77a2fa27f6ff62f7ffb3fffb33a2fb6222ff3266ffe6ffffffaaffbaf2",
  "ff22ffffff62fa22f2fa3233fb3733fb7bffffff6efe6e22fa36affaaaffffffaff27237ff33f3f3f3ffff",
  "ffaafafaf2fff233ffb222f2f2baffbaf2ff326af23b22f232fafafaffffff33f77f22f2b26ff67e22f632",
  "affabag120/77f777a2f22326ff27f7f3b3eff623a2f36722ff233fffb377fff7f2ff33f2ff23faffabfff",
  "fff22f6f3fffffff3f37f22f6a36ef66g10/aabeefeefaefaafaeffaffffbbfffffffaefaefaeffafaeffa",
  "faefaffefffbfffffafeefaafaefaafaefaafbffbbfbffbffaefaaffefeefaefabfbffaaf66f666ffffff2",
  "fff22f3f3b3eff666a2f36222ff22ffffff22f2f6f2ff32ffff226af2fa22f22f2ff262ffffffbbfbfb66f",
  "6e66ff66f22f232affaaa77f7f7a3f22227ff22f3f3b3aff22fabfeea23ff2223ffa2ffffff23ff72f3ff2",
  "26bf22afbfbaa67ff6f73f33333f37f27f2a2fffeef67f676g18/37ff37ffffffafff26a2f26622ff26faf",
  "ffe22f2f772ff36f6ff667ff22f22f22622f62633f33733ff7f32f2a66ff66ff2f236g19/eff2ffbf3bfff",
  "f22fbaf26f3aff2f3affff3af2ff3aff3ffaff2f7af2ff3bf33g13/3ff7ff3ff2af7ef6ff7af23fbffaef6",
  "6f666f2f2g11/bbfaff222a2ff6222ff2222ffa222f2f222ff32f6ff626af22a33f33fffffff73f3f3ffff",
  "ff26f2a27ef67e22f23faffaaa66ff6fa3ff2f66ff2ff7ffbfafff2fb2ff6f66ff6f22ffaf22ffff26ff3f",
  "f3ff6f6bffff22ff2faaffaf33ff3f33ff7ff2ffaf6eff6f22ff7fafffef66f666a2f22236ff22fff3b3af",
  "f262aff26222ff2222ffa222f2f222ff32f2fff27bf37f22f22222f22233f33333f37b33f3b36ef66f22f2",
  "f2affbaa67f76fbbfbbf66ff6ff3f3bfbff33faff36f32ff2f23ffaf26f3ff22ff3ffaffaffbfbbf22f32f",
  "22ff3f33f33ff3f37f22ffff6ef76f22f33ffffbag124/e66fffa663fff7ffffbffaffa66affa663fff77f",
  "fffff2ffaf67fff76ffff666ffa6e2ffa672ffa663ffb77bg11/6ffe6e2fff76affaee"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g2880/"])
private noncomputable def m2 : Nat := certificateQuadGeo5R03PosXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo5R03PosXMask1
private noncomputable def m3 : Nat := certificateQuadGeo5R03PosXMask2
private noncomputable def m4 : Nat := certificateQuadGeo5R03PosXMask3
private noncomputable def m5 : Nat := certificateQuadGeo5R03PosXMask4
private noncomputable def m6 : Nat := certificateQuadGeo5R03PosXMask5
private noncomputable def m7 : Nat := certificateQuadGeo5R03PosXMask6
private noncomputable def m8 : Nat := certificateQuadGeo5R03PosXMask7
private noncomputable def m9 : Nat := certificateQuadGeo5R03PosXMask8
private noncomputable def m10 : Nat := (sunMask% ["g2880/"])
private noncomputable def m11 : Nat := certificateQuadGeo5R03PosXMask9
private noncomputable def m12 : Nat := (sunMask% ["g2880/"])
private noncomputable def m13 : Nat := certificateQuadGeo5R03PosXMask10
private noncomputable def m14 : Nat := certificateQuadGeo5R03PosXMask11
private noncomputable def m15 : Nat := certificateQuadGeo5R03PosXMask12
private noncomputable def m16 : Nat := certificateQuadGeo5R03PosXMask13
private noncomputable def m17 : Nat := certificateQuadGeo5R03PosXMask14
private noncomputable def m18 : Nat := (sunMask% ["g2880/"])
private noncomputable def m19 : Nat := certificateQuadGeo5R03PosXMask15
private noncomputable def m19c0 : Nat := certificateQuadGeo5R03PosXMask16
private noncomputable def m20 : Nat := certificateQuadGeo5R03PosXMask17
private noncomputable def m21 : Nat := (sunMask% ["g2880/"])
private noncomputable def m22 : Nat := (sunMask% ["g2880/"])
private noncomputable def m23 : Nat := certificateQuadGeo5R03PosXMask18
private noncomputable def m24 : Nat := (sunMask% ["g2880/"])
private noncomputable def m25 : Nat := certificateQuadGeo5R03PosXMask19
private noncomputable def m26 : Nat := certificateQuadGeo5R03PosXMask20
private noncomputable def m27 : Nat := certificateQuadGeo5R03PosXMask21
private noncomputable def m28 : Nat := certificateQuadGeo5R03PosXMask22
private noncomputable def m29 : Nat := certificateQuadGeo5R03PosXMask23
private noncomputable def m30 : Nat := certificateQuadGeo5R03PosXMask24
private noncomputable def m31 : Nat := certificateQuadGeo5R03PosXMask25
private noncomputable def m32 : Nat := certificateQuadGeo5R03PosXMask26
private noncomputable def m33 : Nat := certificateQuadGeo5R03PosXMask27
private noncomputable def m34 : Nat := certificateQuadGeo5R03PosXMask28
private noncomputable def m35 : Nat := certificateQuadGeo5R03PosXMask29
private noncomputable def m36 : Nat := (sunMask% ["g2880/"])
private noncomputable def m37 : Nat := certificateQuadGeo5R03PosXMask30
private noncomputable def m38 : Nat := certificateQuadGeo5R03PosXMask31
private noncomputable def m39 : Nat := (sunMask% ["g2880/"])
private noncomputable def m40 : Nat := certificateQuadGeo5R03PosXMask32
private noncomputable def m40c0 : Nat := certificateQuadGeo5R03PosXMask33
private noncomputable def m41 : Nat := (sunMask% ["g2880/"])
private noncomputable def m42 : Nat := (sunMask% ["g2880/"])
private noncomputable def m43 : Nat := (sunMask% ["g2880/"])
private noncomputable def m44 : Nat := (sunMask% ["g2880/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [7278]
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 20 24 m1 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [47224, 31125, 27160, 53765, 7335, 63882, 131355, 87338, 43554, 85499, 113327, 88760, 85541,
    43608, 190394, 182291, 27251, 96076, 43896, 42374, 192584, 18842, 68863, 24134, 205333, 87378,
    76476, 24174, 78806, 74410, 74029, 45444, 88723, 8095, 87323, 47547, 76834, 466, 176469,
    222374, 7831, 126683, 64265, 109115, 27501, 121834, 78854, 151632, 7927, 64313, 131370, 500,
    71809, 48151, 48162, 111312, 131437, 200188, 109456, 194772, 19440, 100833, 19457, 8705,
    228584, 54480, 113667, 47765, 200293, 85164, 203688, 71782, 118356, 183683, 74959, 8400,
    19074, 961, 160654, 151700, 72117, 8845, 211889, 25024, 19425, 135077, 74162, 48275, 211371,
    31509, 26487, 141870, 151651, 19263, 257364, 107796, 8328, 169492, 190449, 36113, 41584,
    106320, 220017, 43911, 24585, 64953, 26322, 112905, 20247, 180422, 33948, 69033, 19549, 54018,
    164800, 1317, 84727, 223407, 42517, 94758, 9531, 55676, 212546, 230860, 195508, 48637, 10212,
    101402, 46005, 56197, 88971, 20010, 42883, 220296, 101621, 216118, 36581, 268087, 69677,
    121946, 149272, 36877, 72136, 140495, 9925, 238625, 106394, 10068, 19807, 119953, 3194, 36942,
    2396, 2411, 10175, 121984, 2434, 195613, 194212, 9198, 188601, 84011, 106674, 37046, 190765,
    112241, 88607, 79923, 112974, 113407, 89891, 163852, 4072, 77610, 101774, 197666, 21866,
    235552, 200893, 86537, 37515, 80222, 165568, 165241, 231016, 133820, 20382, 46593, 125847,
    45949, 156681, 200657, 135752, 188751, 128790, 2270, 231219, 2272, 140566, 88113, 9497,
    101026, 21413, 195593, 55693, 222188, 9772, 21519, 69382, 184290, 184318, 58604, 89840,
    122241, 197551, 12080, 92722, 79944, 145342, 11030, 125876, 33065, 50165, 206277, 95084,
    120896, 262756, 197567, 194428, 4009, 114605, 127788, 272608, 3424, 12326, 212456, 10335,
    135995, 25361, 195764, 21948, 58341, 122389, 260110, 167978, 140367, 212026, 212256, 96639,
    172777, 66080, 233745, 41820, 58434, 67065, 11661, 110204, 145580, 212701, 58551, 10603,
    25116, 85984, 163764, 66358, 69347, 75306, 55258, 121972, 74048, 192802, 48959, 19958, 101228,
    209998, 128869, 212408, 235578, 113866, 109704, 205393, 177408, 69442, 212443, 122636, 49459,
    71173, 98915, 65784, 190627, 79970, 12915, 197646, 114079, 50225, 189973, 200790, 30873,
    106848, 80046, 114399, 169668, 30629, 3360, 216588, 216206, 235589, 21733, 72538, 50807,
    136484, 37821, 187543, 136826, 42584, 58286, 184443, 180495, 121733, 25573, 155561, 133796,
    12706, 3830, 110912, 28268, 110223, 25094, 190473, 131649, 79663, 206761, 109971, 56781,
    120512, 99798, 252832, 75317, 93903, 152085, 200652, 188654, 49706, 166394, 120678, 86495,
    166409, 77746, 22219, 225416, 170083, 272632, 177508, 240250, 272649, 272666, 215538, 271456,
    13207, 195942, 272679, 272702, 38082, 231234, 225836, 133348, 38225, 262403, 13426, 272719,
    169135, 44893, 67377, 235773, 261220, 122963, 177676, 59309, 150939, 183056, 59361, 136944,
    229560, 162261, 254906, 269159, 250350, 137114, 207377, 137121, 197818, 272721, 239876,
    265675, 222610, 272747, 261328, 166916, 137438, 38627, 137498, 236051, 143138, 14184, 272762,
    14196, 97776, 134384, 272778, 238882, 272791, 137610, 256527, 5113, 115570, 91318, 250502,
    14423, 14500, 198515, 246651, 201910, 185325, 272801, 14661, 239046, 272830, 272837, 222674,
    272853, 272879, 272892, 130388, 253055, 178380, 171917, 217388, 182393, 14956, 272901, 244205,
    272915, 123942, 5605, 5639, 158244, 236165, 255922, 73163, 221156]
private theorem eq2c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (2, -1, -1) (0, 1, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [128333, 196582, 116312, 266342, 272929, 210325, 153294, 218712, 67818, 120257, 116395, 272952,
    138032, 245139, 75848, 221260, 103873, 193008, 229400, 255940, 246206, 202337, 51999, 213451,
    241601, 15700, 246933, 249820, 186114, 104070, 186170, 104107, 260489, 52135, 82228, 272961,
    124493, 256341, 241704, 147571, 270065, 15954, 199712, 168108, 214685, 126800, 272978, 82399,
    39786, 112647, 202600, 121338, 6414, 240447, 257035, 273007, 47168, 190073, 232282, 189337,
    126385, 254349, 30157, 255184, 217598, 133559, 52479, 82649, 257800, 250681, 147836, 208823,
    160281, 186550, 249719, 224915, 237175, 256036, 117245, 117253, 236536, 199440, 167466,
    265573, 255264, 16898, 62458, 273012, 273036, 214745, 139006, 273040, 159137, 186762, 219645,
    273059, 273080, 186821, 171131, 271202, 172392, 159169, 273095, 254152, 221751, 254161,
    273108, 175486, 17237, 171225, 225764, 172435, 186937, 17326, 83190, 205325, 164139, 186980,
    141550, 246067, 117733, 32624, 46420, 87032, 259496, 246488, 264120, 91798, 179593, 93657,
    161093, 87073, 255376, 198136, 40636, 244539, 117971, 167840, 273128, 223278, 83436, 40814,
    260639, 253733, 255425, 141621, 198730, 226685, 241978, 225339, 228524, 43490, 108986, 203510,
    109386, 244033, 264529, 204246, 95943, 203606, 53728, 46992, 267480]
private theorem eq2c450 : m2c0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (2, -1, -1) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (2, -1, -1) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat :=
  [18324, 188521, 23857, 23893, 47324, 111877, 53901, 63991, 35404, 78729, 71496, 33176, 64171,
    30311, 85786, 18734, 41338, 107766, 94592, 30820, 113459, 73545, 70710, 69059, 7539, 64034,
    252660, 77048, 24124, 210839, 71670, 53931, 64051, 199249, 119853, 210536, 7976, 128708,
    134954, 135251, 68993, 110851, 64538, 36072, 94676, 54621, 79210, 871, 84963, 31552, 212325,
    131576, 8440, 94325, 69124, 47884, 26589, 64115, 151743, 64612, 21216, 231454, 41608, 131455,
    206388, 1035, 27848, 169110, 43154, 42822, 88071, 109174, 8593, 1126, 87409, 34141, 71913,
    47939, 78381, 1527, 135387, 55145, 37601, 77219, 2148, 200489, 127549, 10756, 216611, 194252,
    65224, 79274, 31840, 181312, 122083, 163913, 204564, 11318, 37863, 136169, 93999, 141988,
    19514, 8210, 135408, 254383, 45933, 155342, 11861, 183381, 36669, 87574, 20458, 163873, 34164,
    35515, 3230, 49935, 133000, 10798, 76346, 159868, 57771, 49383, 114261, 50072, 119992, 50105,
    49575, 50401, 21692, 31947, 181629, 72547, 114811, 66883, 161899, 135557, 195547, 154837,
    136687, 93146, 134592, 155594, 79231, 114138, 184142, 211347, 199984, 94145, 55448, 36511,
    101331, 36681, 71969, 229786, 44146, 119740, 20515, 101045, 109922, 142613, 94995, 34229,
    69410, 66451, 212429, 219480, 66485, 122134, 133770, 200721, 10980, 76497, 80668, 77618,
    75229, 150771, 236915, 80557, 11509, 10495, 120109, 177228, 102940, 197475, 144522, 13084,
    42957, 126106, 4274, 273142, 190951, 273167, 199636, 227173, 122982, 273183, 255761, 251262,
    244110, 97421, 177745, 38552, 273196, 273208, 273218, 143100, 273239, 146422, 172546, 91243,
    230052, 129908, 14516, 115714, 5493, 271317, 115993, 180871, 273263, 23053, 103685, 215868,
    126759, 6020, 264184, 70334, 257784, 52435, 52457, 186355, 196800, 188008, 253893, 238379,
    231136, 30161, 138651, 16696, 148061, 16709, 62305, 121681, 230546, 256835, 156150, 32470,
    120789, 193933, 273273, 133100, 30775, 82919, 242978, 52827, 121419, 182169, 241856, 203027,
    71480, 96062, 273287, 139151, 266057, 218029, 30233, 245730, 269813, 241954, 203487, 154329,
    23696, 92183, 148940, 100404, 23787, 273307, 255478, 267791, 18260, 41197]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private noncomputable def c4 : List Nat :=
  [32765, 180206, 27177, 111619, 70599, 18557, 35883, 30271, 18596, 19018, 30432, 18865, 27580,
    93, 31387, 78819, 214289, 36100, 54719, 8647, 84633, 94748, 8955, 142364, 92494, 33914, 41216,
    64064, 26456, 106341, 211388, 139806, 214408, 66200, 54699, 78921, 84979, 214311, 8486, 41647,
    151809, 212390, 169647, 98935, 71215, 194295, 58032, 90282, 30061, 86097, 47984, 192631, 1253,
    71721, 96117, 161436, 184203, 24714, 106655, 71059, 161569, 169453, 35649, 48774, 155467,
    161412, 180561, 87689, 89864, 177103, 198766, 2680, 80532, 176936, 225989, 119713, 214489,
    25621, 41579, 111301, 226749, 102613, 215785, 132895, 136974, 136989, 45044, 67523, 146504,
    163996, 258157, 273317, 15870, 186229, 249989, 273333, 121509, 243824, 148229, 171157, 125222,
    199235, 181155, 41022]
private theorem eq4 : m3 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, -1, -1) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [35360, 68766, 107645, 111619, 78699, 70599, 47260, 35933, 181459, 53849, 47277, 94115, 134900,
    35425, 18710, 7616, 85612, 214289, 41216, 200050, 18676, 27580, 203633, 45760, 135302, 113623,
    30537, 150396, 225904, 139989, 30446, 8955, 200202, 144885, 121887, 139979, 200247, 8647,
    74842, 47405, 150245, 34043, 19839, 242250, 187481, 18982, 211388, 139920, 206441, 118517,
    211941, 18784, 199820, 1309, 71721, 8753, 26394, 71950, 254221, 200386, 106228, 190720,
    109641, 195792, 9652, 98935, 12908, 177103, 157060, 80156, 70046, 25588, 80672, 111468, 13088,
    1070, 70892, 48082, 100692, 118429, 8486, 834, 24708, 233703, 101139, 56677, 30833, 35649,
    250171, 108185, 33013, 112234, 169647, 206785, 122675, 207076, 46626, 12316, 28691, 12385,
    80534, 225989, 26905, 83882, 231555, 114530, 226053, 184467, 120128, 140941, 242431, 114894,
    273353, 267461, 173612, 269146, 241211, 45044, 67523, 109279, 255131, 88438, 121370, 156214,
    85393, 62637, 171157, 203062, 163615, 180172]
private theorem eq5 : m3 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, -3, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [107645, 180202, 31137, 70599, 134908, 53834, 35933, 53849, 181459, 18557, 94115, 64064, 27580,
    41216, 68846, 30432, 18676, 93, 232897, 135302, 219020, 65024, 203633, 84633, 78829, 1172,
    99733, 144885, 36100, 121887, 139979, 206441, 74842, 18710, 100777, 19839, 8955, 200245,
    92494, 8541, 94748, 1157, 106294, 262515, 211388, 139920, 119363, 102260, 226053, 1070, 29944,
    100694, 18982, 8753, 71950, 254221, 101100, 56677, 114214, 151809, 212390, 108187, 12908,
    71215, 89430, 189294, 165304, 157060, 21043, 99884, 152361, 226749, 54699, 48082, 24563,
    94667, 192631, 71721, 111205, 252825, 8486, 24714, 172019, 9545, 32888, 49052, 142568, 10845,
    20601, 48774, 112234, 155616, 83861, 248037, 150900, 233713, 122675, 28691, 114614, 87234,
    2680, 93973, 80532, 225989, 26905, 83882, 154823, 66024, 30061, 214493, 25621, 93860, 140941,
    242431, 273353, 267461, 196097, 241211, 273370, 81168, 45044, 67523, 236942, 246775, 70283,
    261523, 237605, 15870, 88438, 144646, 147773, 82627, 156120, 249989, 226412, 121509, 40441,
    156214, 171157, 199235, 273380, 163615, 180172]
private theorem eq6 : m3 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, -1, -3) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [32765, 35360, 68766, 180206, 78699, 27177, 47260, 110, 111619, 47277, 118284, 78364, 45760,
    214289, 54091, 27580, 43187, 200050, 54719, 94115, 27316, 30432, 93, 74842, 31387, 92494,
    8486, 844, 8647, 41216, 135302, 211388, 109641, 24948, 64064, 34047, 144396, 36353, 139920,
    71950, 41647, 9652, 233616, 98935, 12908, 70046, 152361, 78557, 21192, 94671, 100692, 1425,
    1309, 214311, 71721, 161428, 109535, 230993, 161569, 35649, 194033, 189203, 108185, 199861,
    112226, 169647, 73807, 177103, 122675, 122286, 2680, 49673, 80532, 225989, 26905, 214489,
    25621, 13088, 111301, 120128, 102613, 89777, 114894, 122824, 267461, 250996, 136974, 136989,
    146504, 273317, 15870, 117001, 110536, 247316, 237965, 251797, 171157, 213820, 163615, 273401,
    180172]
private theorem eq7 : m3 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, -3, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 20 24 m7 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [188523, 35360, 43504, 18350, 23885, 107645, 47273, 78699, 47260, 47324, 35404, 41202, 53849,
    74842, 71535, 64171, 35970, 78337, 203633, 18784, 33176, 35986, 113469, 107766, 94115, 47405,
    108193, 24124, 7539, 41338, 35425, 106005, 24042, 7616, 30820, 69562, 134900, 69059, 205230,
    18710, 63983, 53931, 154500, 210839, 36085, 252660, 259998, 71670, 64359, 214289, 242250,
    200247, 68993, 47712, 64051, 18676, 1070, 30537, 225904, 121855, 188242, 27580, 194826, 88512,
    71805, 71913, 54301, 127021, 222410, 54617, 26394, 70892, 27848, 71721, 105962, 206441,
    167933, 273422, 34043, 131576, 94671, 135302, 149243, 30555, 194701, 808, 211388, 139807,
    8647, 43822, 47884, 100912, 200202, 107709, 34141, 100692, 1309, 47978, 187481, 215718, 43154,
    54454, 26589, 109017, 71950, 79415, 142568, 122226, 65294, 43852, 41608, 8601, 1286, 1035,
    119853, 8210, 18982, 834, 223124, 211839, 142162, 135667, 163887, 9545, 109535, 36948, 30833,
    108563, 72391, 33256, 200751, 37863, 93146, 106522, 26341, 19562, 183754, 8460, 199820, 88082,
    216133, 222865, 77219, 27910, 55539, 169608, 10736, 106228, 114203, 133000, 114214, 9652,
    9202, 199043, 243203, 32996, 142613, 194033, 56217, 94995, 112234, 169646, 55818, 258980,
    169800, 240080, 21593, 12908, 74501, 80359, 190902, 12958, 3976, 4023, 95128, 46626, 90053,
    187601, 3507, 106917, 58303, 203789, 211941, 37917, 136687, 144522, 44784, 80672, 184467,
    13088, 46982, 140941, 3922, 48082, 100096, 48209, 48341, 252825, 8753, 69124, 181073, 254383,
    248015, 211347, 169548, 46577, 233703, 152187, 190720, 36681, 194252, 119740, 10798, 212713,
    21450, 101575, 256055, 273430, 55760, 216571, 108185, 66451, 33013, 114055, 48814, 223167,
    46949, 75126, 73807, 66485, 122134, 65747, 206785, 88182, 96292, 129033, 109721, 125968, 3314,
    127609, 261063, 88495, 195641, 28691, 50415, 101729, 176917, 136073, 80534, 150771, 114827,
    66883, 225989, 80557, 11535, 70046, 142915, 31765, 43270, 247941, 114530, 177228, 154837,
    25588, 31801, 199631, 12664, 149718, 214493, 58481, 120128, 190877, 200896, 242431, 233776,
    190951, 267461, 90498, 262557, 90639, 80852, 4345, 273447, 97212, 152468, 115193, 4488,
    122955, 234026, 227173, 173612, 250271, 67523, 115683, 173880, 252159, 173896, 137942, 255112,
    255131, 103782, 51862, 213433, 67946, 208515, 52150, 126796, 88438, 237657, 124523, 175770,
    273459, 241742, 269973, 121320, 104333, 189775, 52457, 121370, 82722, 228099, 273487, 273502,
    230546, 156150, 263955, 52827, 265958, 88656, 53031, 171157, 203062, 221709, 30204, 263203,
    87982, 199909, 273519, 83401, 273530, 245730, 179994, 92182, 221904, 163615]
private theorem eq8 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (4, -3, -3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private noncomputable def c9 : List Nat :=
  [18324, 23893, 23857, 70599, 68766, 70628, 85786, 63991, 26358, 29755, 105901, 94592, 34071,
    92494, 150236, 53834, 200050, 88745, 18734, 24653, 110851, 45760, 70710, 7976, 172730, 183381,
    98935, 85612, 54091, 88071, 135387, 118517, 195792, 10845, 109922, 75118, 35649, 189203,
    219480, 86202, 235108, 114811, 13084, 122601, 273353, 109279, 70283, 110392, 258314, 62305,
    133100, 162957]
private theorem eq9 : m8 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, -5, -5) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [7278]
private theorem eq10 : m8 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, -7, -7) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [0, 23893, 70599, 23857, 42348, 193361, 159832, 36008, 88745, 150236, 78829, 106543, 34071,
    119363, 53834, 36018, 131646, 105901, 70710, 100777, 24563, 110851, 64538, 75075, 188271,
    128078, 183381, 102283, 30342, 30271, 85612, 133213, 135109, 73668, 94145, 77336, 248037,
    102241, 44567, 129389, 114811, 273353, 122886, 97301, 38418, 215266, 249450, 23053, 73961,
    138233, 121509, 133100]
private theorem eq11 : m8 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, -5, -7) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [7278]
private theorem eq12 : m8 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, -7, -5) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 24 m12 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [18324, 188521, 23857, 23893, 70599, 31137, 107645, 47273, 47324, 71535, 35933, 41216, 35404,
    63991, 105901, 53849, 181459, 74842, 18557, 64171, 134908, 41338, 150236, 113459, 18710,
    232897, 85612, 30820, 7616, 70710, 18676, 30311, 78829, 53931, 27580, 53834, 150245, 203633,
    64051, 110851, 88789, 69059, 70822, 94635, 30446, 100777, 200247, 1070, 24653, 135302, 121887,
    139979, 7976, 54617, 54699, 893, 19839, 99733, 199820, 64538, 165254, 18784, 8955, 119853,
    18982, 211388, 206441, 128078, 168959, 8601, 187481, 169110, 139920, 168236, 77130, 26589,
    119363, 79274, 211941, 43852, 131455, 133213, 33555, 34141, 94667, 48209, 100694, 71913,
    192631, 43154, 8486, 108266, 71950, 1669, 114203, 112234, 48814, 83861, 109411, 114614,
    154823, 66024, 136687, 70892, 47984, 206384, 24563, 937, 8210, 78381, 252825, 88071, 254221,
    211347, 152187, 183381, 172019, 172675, 194252, 3230, 56677, 49935, 101045, 114214, 10845,
    199043, 108187, 37070, 122083, 56791, 49368, 50072, 50109, 184399, 157044, 195716, 12908,
    122675, 102283, 89430, 50401, 187601, 136073, 114811, 157060, 93973, 226053, 25588, 83925,
    204273, 184494, 93860, 140941, 45719, 48082, 25068, 135387, 55396, 206036, 94145, 83833,
    11861, 122039, 9475, 163777, 32888, 35515, 56102, 142568, 75118, 197466, 88411, 250171, 55760,
    219480, 75126, 66485, 12033, 248037, 49589, 207076, 96473, 28691, 4136, 72603, 50478, 89704,
    225989, 58303, 26905, 110132, 83882, 177228, 149718, 136251, 58481, 106481, 242431, 273353,
    190951, 267461, 262557, 227173, 4619, 184855, 146209, 206118, 146422, 172546, 203908, 45044,
    230052, 14516, 14635, 236942, 176064, 272173, 273536, 271317, 263041, 273263, 70283, 255112,
    23053, 103782, 138060, 61396, 271660, 270414, 124302, 264184, 249507, 213433, 124394, 124403,
    191844, 15810, 162672, 88438, 82527, 6489, 16096, 124626, 6550, 82627, 226412, 232610, 16696,
    209020, 62224, 212127, 68282, 256835, 273562, 75979, 273273, 156214, 52827, 85393, 165863,
    171157, 234795, 198273, 94242, 234938, 236692, 83401, 199235, 83447, 141634, 92182, 163615,
    18260, 180172]
private theorem eq13 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (4, -1, -3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private noncomputable def c14 : List Nat :=
  [42348, 18350, 183197, 18734, 107766, 7539, 159832, 33180, 94115, 871, 211558, 65024, 210839,
    71670, 42845, 64612, 27848, 36100, 111231, 219446, 64115, 135251, 71721, 94676, 262515, 79210,
    219020, 47884, 79415, 102260, 129389, 71660, 19562, 1035, 111205, 199249, 8541, 89268, 71215,
    189294, 136169, 141988, 154837, 99884, 21111, 1126, 106294, 151743, 36072, 36195, 45537,
    200396, 199984, 101100, 229786, 49052, 10798, 94995, 66451, 28509, 233713, 114826, 165537,
    93999, 197695, 25621, 200896, 184651, 196097, 170469, 273370, 260342, 81168, 257562, 246775,
    15486, 237605, 164067, 156120, 249989, 40263, 62305, 121509, 52702, 153948, 198118, 273573,
    154329, 261977, 273307, 255478]
private theorem eq14 : m13 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, -1, -5) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [35360, 42348, 18350, 43504, 23885, 183197, 68818, 108193, 47260, 107766, 83703, 142313, 83724,
    35425, 210839, 107711, 54301, 68993, 159832, 8047, 242250, 150396, 111231, 94115, 27848,
    71670, 225904, 259998, 200342, 79415, 142613, 69579, 1035, 951, 8460, 252660, 151447, 26394,
    8647, 43822, 200751, 129389, 110163, 25621, 46982, 173335, 71632, 41608, 71805, 189859, 19562,
    45489, 193630, 30555, 139807, 219446, 47884, 43111, 134752, 77336, 108486, 109515, 36948,
    133000, 10798, 9652, 94995, 66451, 206785, 102241, 195641, 3507, 70046, 114530, 197695,
    140378, 154837, 44784, 200896, 3922, 273586, 115683, 173880, 258556, 121509, 53031, 245730,
    179994, 261977, 273608]
private theorem eq15 : m13 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, -3, -7) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [42348, 18350, 68818, 183197, 142313, 105815, 83703, 108193, 83724, 211558, 24219, 107711,
    54301, 65024, 42845, 8047, 78972, 111231, 259998, 151447, 33549, 262515, 176329, 219020,
    219446, 200342, 144300, 79415, 69579, 71660, 64612, 76817, 19562, 951, 74699, 676, 79210,
    8541, 45537, 169540, 77336, 229786, 66444, 74480, 71215, 129389, 200861, 114530, 110163,
    140378, 25621, 99884, 80701, 30342, 71632, 1126, 71805, 106294, 189859, 24286, 45489, 36072,
    216537, 226725, 139807, 43111, 75289, 134752, 74201, 184110, 92905, 28509, 102241, 96825,
    142915, 177461, 266409, 93999, 197695, 76614, 78522, 21111, 200896, 170469, 273370, 81168,
    257562, 246775, 210240, 173880, 218765, 40263, 224992, 121509, 125200, 261977, 18117]
private theorem eq16 : m13 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, -1, -7) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [35360, 18350, 43504, 18734, 47260, 35425, 107766, 7539, 94115, 214289, 45760, 33176, 210839,
    94592, 24124, 71670, 68993, 94676, 150396, 106522, 27848, 71721, 69092, 225904, 259998, 8541,
    79415, 41608, 1035, 26394, 79210, 8647, 43822, 47884, 222865, 118517, 87574, 109174, 109515,
    93999, 114530, 154837, 173335, 71805, 131576, 36072, 252660, 139807, 42822, 200386, 101139,
    190720, 30833, 10798, 108563, 9652, 142613, 94995, 66451, 33013, 169646, 206785, 195641,
    46626, 80534, 114827, 70046, 142915, 141988, 93146, 120128, 200896, 4274, 199072, 184651,
    257562, 173880, 110392, 255131, 62305, 273487, 230546, 105131, 53031, 203062, 245730, 203487,
    154327]
private theorem eq17 : m13 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, -3, -5) (0, 1, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 20 24 m17 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [7278]
private theorem eq18 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (4, -3, -1) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [70599, 23893, 188521, 31137, 45744, 32794, 35869, 42384, 18557, 87338, 203633, 63991, 78729,
    41216, 205341, 76476, 74410, 30311, 33180, 30820, 84633, 64115, 64171, 41338, 188537, 92555,
    150245, 78819, 36100, 183786, 106294, 19839, 8955, 84979, 176408, 87344, 192631, 34076, 36177,
    45653, 19074, 626, 135005, 7976, 206248, 500, 176450, 200245, 111231, 85666, 262515, 121887,
    222372, 200161, 19018, 206471, 100777, 8601, 1126, 43957, 180420, 35497, 35618, 189859,
    151743, 94667, 151447, 174869, 212325, 231454, 72117, 169492, 128032, 47786, 74909, 8486,
    160640, 30432, 70777, 65024, 73761, 107802, 33922, 8404, 64538, 19425, 169110, 41369, 206454,
    26487, 182968, 219020, 76213, 149257, 141870, 119908, 31552, 98716, 64612, 118410, 79210,
    88071, 92802, 89136, 24407, 85962, 36491, 55116, 85980, 142399, 55396, 36877, 37601, 78437,
    9031, 212521, 244723, 55145, 269105, 165243, 42519, 155342, 89061, 65521, 71020, 11861,
    101106, 9950, 183381, 249071, 114024, 211964, 2270, 88113, 69369, 55676, 131919, 229786,
    49935, 195591, 49197, 188603, 48774, 258237, 258217, 56747, 37070, 219480, 83963, 163764,
    36511, 46593, 101100, 109608, 127549, 194252, 267276, 181682, 163777, 212546, 49052, 230860,
    195504, 56102, 142568, 10175, 69758, 128869, 75118, 182433, 151809, 88976, 34309, 9742, 20601,
    35565, 250171, 183352, 9772, 212429, 244083, 194268, 50632, 165513, 50072, 181730, 89268,
    109222, 96825, 12326, 3442, 50432, 11318, 206913, 149311, 70091, 37515, 44759, 216789, 65044,
    98887, 101285, 101331, 238625, 9497, 135489, 35515, 113749, 55693, 175365, 200716, 122612,
    161783, 50036, 56824, 83861, 199555, 198889, 145647, 74480, 12915, 145192, 172755, 2519,
    262756, 45553, 120956, 2562, 169668, 93934, 30629, 99018, 12227, 95137, 76575, 110059, 168384,
    180597, 102260, 166037, 20143, 261054, 44592, 184539, 136846, 44616, 166392, 243194, 96864,
    90111, 20890, 26865, 45881, 93066, 37360, 161856, 31732, 34692, 172919, 225989, 273629, 83882,
    36797, 25459, 136161, 96944, 30061, 10517, 22041, 114547, 140850, 214489, 233364, 97057,
    121594, 177375, 114116, 4274, 140941, 72826, 48959, 211263, 122446, 205407, 92831, 25253,
    56791, 56814, 233713, 190646, 50663, 168976, 98969, 50194, 106832, 37680, 50225, 166459,
    92980, 80046, 44480, 93903, 102794, 28221, 66726, 28691, 4127, 165304, 58053, 11338, 90093,
    3589, 136533, 2734, 11398, 96882, 24833, 75366, 89619, 273642, 21948, 44732, 260106, 247722,
    96625, 169903, 67069, 94188, 58814, 25621, 102956, 222530, 12742, 44309, 226749, 10590,
    190869, 28926, 57608, 142445, 102669, 12877, 120825, 122241, 133770, 150900, 33065, 189973,
    92754, 30016, 93917, 4103, 173430, 11359, 181548, 37879, 142702, 149538, 72678, 194945,
    172862, 58303, 10495, 155561, 87732, 101880, 96653, 165568, 240823, 57546, 95363, 156918,
    118490, 170083, 273658, 90458, 260124, 273353, 267366, 218999, 190947, 252236, 273167, 273673,
    145880, 250249, 166530, 168403, 226093, 177574, 13271, 38082, 235652, 173523, 59083, 210714,
    195382, 4409, 59206, 146049, 231244, 234024, 216976, 262403, 234034, 67377, 255841, 59336,
    173348, 173619, 38355, 170410, 44937, 262114, 273685, 257447, 76652, 257479, 269441, 137155,
    273703, 13853, 4854, 212950, 99467, 151262, 175466, 59475, 123241, 173693, 144199, 59602,
    270216, 273218, 223930, 262178, 251353, 273723, 265675, 254968, 206118, 86725, 94026, 137430,
    172546, 137498, 45044, 78592, 22535, 273731]
private theorem eq19c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [222642, 5018, 241277, 152734, 205836, 43451, 5113, 185264, 91318, 70265, 268135, 115645,
    266424, 212283, 115662, 121612, 249181, 181936, 273744, 126742, 273773, 259918, 178304, 32152,
    121115, 173375, 146753, 196385, 203998, 110254, 115830, 170739, 152997, 253024, 167102,
    214595, 231750, 196475, 170774, 244972, 273778, 5425, 272837, 233379, 5493, 246775, 231794,
    130388, 5538, 273798, 202113, 215831, 233032, 271106, 252145, 245005, 171007, 116081, 22879,
    116124, 172361, 256676, 269262, 178577, 124080, 273811, 5916, 273263, 235344, 199138, 210337,
    273826, 208294, 226855, 23053, 245139, 208448, 153572, 226307, 249507, 202373, 208489, 269797,
    241601, 15641, 258157, 104091, 186178, 67961, 15752, 186229, 174185, 174201, 213473, 162718,
    130877, 230318, 182061, 272978, 234520, 273850, 197960, 61847, 52349, 273857, 6489, 273875,
    257261, 273898, 190075, 238457, 6576, 250102, 162878, 196800, 147773, 229628, 16244, 273918,
    147777, 138328, 82627, 232600, 264428, 147850, 62171, 249989, 218765, 231136, 30161, 45239,
    251742, 121681, 68282, 150062, 255264, 121509, 237888, 263955, 193112, 174375, 273921, 159043,
    110665, 273273, 138943, 229144, 210467, 243125, 156214, 121419, 214745, 121424, 248603,
    273939, 91380, 105136, 217868, 150088, 273957, 182169, 162974, 273981, 271202, 88258, 148229,
    260565, 160333, 258392, 171157, 153984, 46371, 105309, 83226, 144792, 32624, 234938, 87032,
    105341, 110775, 187070, 218025, 117780, 91882, 40685, 218861, 23566, 40709, 203334, 68484,
    151397, 163364, 251974, 273999, 125567, 107598, 209469, 274006, 274029, 203387, 161173, 70565,
    111091, 270621, 199235, 40797, 198196, 253733, 40880, 230826, 42265, 255465, 23696, 148940,
    261977, 240703, 187374, 221911, 274041, 216373, 108986, 180102, 263561, 53667, 83627, 70580,
    181175, 193977, 193204, 63728, 144054, 139639, 274050, 274078, 111111, 46992, 105788, 267480]
private theorem eq19c450 : m19c0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (2, 1, -1) (0, 1, 1)
  c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (2, 1, -1) (0, 1, 1) (c19c0
  ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat :=
  [76155, 181187, 63816, 180202, 18350, 42348, 23905, 35883, 110, 74029, 69059, 63882, 134348,
    176197, 47014, 35970, 24930, 23986, 18957, 64030, 77048, 35412, 47412, 23953, 85562, 73545,
    71533, 64051, 183672, 100439, 134908, 18827, 64136, 35986, 47445, 142318, 18734, 7543, 64188,
    183765, 210864, 113469, 110843, 42374, 31249, 187507, 106013, 154499, 26236, 69011, 64328,
    26566, 220214, 8557, 226629, 19050, 113323, 204538, 64754, 76270, 210548, 141850, 66200,
    76817, 45796, 75037, 180312, 42845, 33290, 24988, 107776, 111205, 92494, 252823, 228584,
    34414, 88865, 131576, 99732, 48022, 54018, 54447, 41647, 194960, 220260, 24714, 10677, 36121,
    1145, 8167, 135261, 31396, 73585, 8020, 150354, 76789, 1486, 242822, 119363, 36540, 109039,
    106608, 101316, 20458, 56005, 87653, 132698, 58231, 141988, 68931, 28033, 64392, 24286, 96031,
    181094, 74394, 110861, 78371, 85228, 80272, 163862, 55126, 65127, 125797, 142185, 192812,
    56598, 176754, 9504, 28399, 20622, 156752, 182493, 106735, 173411, 237050, 189294, 108689,
    89676, 41776, 72723, 165537, 181635, 47986, 113701, 100908, 176558, 114138, 94753, 111955,
    19930, 142793, 48941, 140566, 36723, 66445, 86072, 106718, 206006, 69382, 66451, 149459,
    112946, 122134, 49368, 65784, 114284, 177029, 21629, 11120, 56362, 65871, 152039, 181610,
    238561, 165164, 197571, 182571, 21706, 212456, 198766, 72622, 114826, 101793, 31687, 110070,
    140730, 238592, 128172, 109567, 156822, 189305, 33338, 57304, 28824, 210703, 114507, 57374,
    10496, 44713, 43288, 189988, 66024, 126052, 121732, 216802, 238711, 215762, 272025, 173226,
    217037, 272072, 207452, 25752, 274085, 256265, 146422, 162477, 102993, 224112, 130102, 120148,
    237336, 232833, 128651, 274104, 185368, 238513, 60446, 123921, 265701, 274123, 270325, 103501,
    191633, 5709, 124000, 267013, 171073, 149997, 119599, 190017, 221209, 153286, 153893, 198093,
    91554, 107492, 274138, 110818, 274156, 92014, 274171, 167866, 245733, 179899, 40863, 274179,
    197399, 218219]
private theorem eq20 : m19 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (4, 3, -1) (0, 1, 1) c20 =
  m20 := by decide +kernel
private noncomputable def c21 : List Nat := [7278]
private theorem eq21 : m20 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, 7, -1) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [7278]
private theorem eq22 : m20 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, 5, -3) (0, 1, 1) c22 =
  m22 := by decide +kernel
private theorem sp22 : fastSparse 20 24 m22 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [7282, 23857, 68793, 43546, 131355, 43053, 53841, 74664, 183, 87378, 275, 53931, 43833, 26260,
    119057, 68778, 24099, 193249, 109123, 316, 64096, 36061, 8705, 240, 29681, 27438, 119932,
    54291, 24299, 200188, 244719, 47848, 96161, 113880, 113728, 184052, 177335, 69620, 70902,
    1178, 71140, 25068, 29838, 128692, 254383, 268087, 85984, 98748, 176690, 188620, 28478, 92707,
    248037, 167991, 142870, 57247, 25573, 156487, 155926, 178257, 152966, 120181, 15068, 258715,
    141219, 173981, 259609, 183542, 274206]
private theorem eq23 : m20 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, 7, -3) (0, 1, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 20 24 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [7278]
private theorem eq24 : m20 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, 5, -1) (0, 1, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [181187, 53767, 23857, 27160, 18350, 31125, 42348, 7343, 30241, 107647, 68818, 105815, 131355,
    113327, 35404, 192584, 69059, 24174, 68863, 71535, 100470, 47324, 64136, 64051, 134908, 53849,
    83703, 53931, 70710, 24134, 113469, 88731, 370, 36018, 19562, 54204, 76817, 54222, 71782,
    125772, 27369, 36061, 87378, 18982, 226629, 42845, 133213, 48151, 24563, 54291, 119853, 76815,
    257099, 64860, 119057, 33961, 25024, 937, 33948, 74699, 110851, 200188, 216537, 193616,
    175454, 188271, 128078, 219446, 151700, 228584, 204536, 36121, 29944, 54480, 24299, 149178,
    8705, 19514, 25068, 78381, 211388, 132857, 182981, 109017, 114138, 94145, 24714, 172777,
    43852, 131455, 70902, 71809, 24286, 206384, 808, 84727, 45537, 144956, 125847, 200671, 31840,
    184290, 197551, 89891, 13060, 166438, 247738, 161921, 25573, 27308, 34141, 71913, 8210, 85181,
    33246, 132579, 135387, 75289, 55379, 254221, 163862, 216133, 206036, 211347, 112863, 152187,
    9475, 192812, 79415, 189940, 101228, 101045, 87626, 48683, 206006, 235570, 66485, 71215,
    74501, 80359, 190902, 102283, 114614, 189294, 136603, 109766, 238584, 109807, 28773, 266409,
    66024, 85284, 177228, 121732, 8328, 254383, 85984, 44360, 199984, 71961, 122039, 1692, 2240,
    69347, 11887, 222035, 127553, 189529, 9545, 176852, 165390, 37046, 189204, 122083, 49297,
    56781, 225594, 49368, 69442, 28509, 92722, 112974, 34534, 75317, 128110, 216651, 149624,
    66662, 114399, 96421, 49589, 89430, 182571, 50401, 77610, 72538, 37821, 129389, 136073,
    114811, 114826, 145740, 256005, 114478, 106984, 183412, 28791, 89704, 20973, 122389, 12586,
    21001, 212026, 97000, 181374, 114866, 223684, 115080, 274218, 262557, 152468, 122967, 272032,
    184855, 142998, 196125, 172191, 274228, 165624, 77945, 146319, 238833, 243347, 222610, 273370,
    38627, 146422, 201910, 185325, 14635, 257562, 234163, 236942, 5605, 15064, 224360, 257639,
    111801, 107233, 224391, 78129, 23011, 224689, 213433, 237605, 191844, 104107, 234367, 52135,
    15810, 225718, 208538, 67983, 73282, 193857, 174209, 196764, 169356, 226412, 16696, 29313,
    236538, 265573, 221628, 165863, 93596, 17441, 163261, 107459, 117759, 274242, 274259, 274171,
    111084, 179899, 141621, 274277, 92125]
private theorem eq25 : m19 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (4, 1, -3) (0, 1, 1) c25 =
  m25 := by decide +kernel
private noncomputable def c26 : List Nat :=
  [18324, 63835, 68793, 180202, 68778, 23905, 24930, 43833, 18734, 26260, 63882, 77048, 85562,
    23953, 110843, 181459, 34008, 43554, 46505, 183672, 1178, 19549, 73585, 43865, 1486, 141988,
    951, 92494, 195459, 69130, 144300, 113880, 111955, 177029, 108689, 275, 88865, 109123, 106350,
    74394, 54018, 106543, 111205, 150395, 55250, 176764, 181713, 66445, 69808, 34497, 75179,
    72435, 198766, 109567, 58231, 223477, 33338, 220542, 114895, 260352, 274298, 274316, 146699,
    210240, 124394, 116566, 15827, 154329, 169198]
private theorem eq26 : m25 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, 3, -5) (0, 1, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [18324, 26145, 63835, 83724, 63882, 142313, 85612, 150236, 18842, 30342, 181459, 120485, 70822,
    144300, 8047, 100833, 118356, 27251, 18784, 78807, 215464, 48162, 164800, 24585, 139979,
    109456, 165254, 676, 100245, 2272, 108075, 71632, 71805, 1178, 24219, 74394, 48209, 951,
    199820, 200342, 79274, 27940, 260712, 101790, 140378, 69579, 1070, 33555, 47986, 893, 99733,
    45489, 111205, 135077, 71950, 211839, 223407, 69677, 169540, 72149, 77336, 119128, 114203,
    49119, 2397, 2411, 74201, 197466, 169646, 79922, 92905, 75179, 12908, 102241, 21733, 187601,
    184443, 177461, 170469, 244855, 176064, 273536, 210240, 61168, 124394, 138627, 91798, 274321,
    274339, 260639, 242671, 274357, 273380]
private theorem eq27 : m25 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, 1, -7) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [68793, 68778, 18374, 76167, 24930, 23905, 26176, 47412, 77048, 43833, 85562, 43554, 210832,
    150236, 83686, 183672, 108075, 26260, 225946, 46505, 48295, 110843, 23953, 181459, 71632,
    176387, 26566, 275, 193388, 69579, 106350, 8047, 183767, 258963, 92494, 180312, 44011, 144300,
    71660, 1178, 88865, 951, 195459, 100245, 176764, 79274, 27940, 101790, 140378, 78807, 1165,
    24219, 33555, 893, 99732, 74394, 47890, 113880, 111955, 172019, 142497, 114201, 49119, 169553,
    69808, 220303, 79922, 34497, 161662, 95116, 132698, 58231, 223477, 180654, 102939, 66972,
    201338, 170469, 210240, 110357, 124394, 116566, 133536, 175758, 196702, 274372, 198118,
    274321, 105512, 274393, 260639, 274206, 169198]
private theorem eq28 : m25 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, 3, -7) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 20 24 m28 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [18324, 26145, 63835, 63882, 77048, 85612, 18734, 150236, 18842, 181459, 214268, 144300, 43554,
    871, 48209, 88789, 109456, 100833, 19457, 118356, 85499, 42374, 27251, 78806, 1178, 48162,
    24585, 71950, 2272, 21519, 141988, 1070, 24219, 164800, 210536, 92494, 79274, 260712, 74201,
    113407, 21733, 140378, 74394, 54018, 111205, 195459, 223407, 161436, 69677, 10068, 19807,
    114203, 2411, 197466, 20010, 174913, 57763, 58604, 89864, 163913, 216206, 187601, 189899,
    184443, 165537, 220542, 184651, 199636, 196097, 170469, 244855, 143100, 146699, 176064,
    273550, 259937, 15827, 274411, 62734, 198118, 91798, 274339, 260639, 242671, 154329, 273380]
private theorem eq29 : m25 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, 1, -5) (0, 1, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [181187, 23857, 68793, 18350, 63816, 31125, 42348, 7343, 76167, 30241, 68818, 23905, 68778,
    105815, 24930, 131355, 128594, 85562, 113323, 18957, 100439, 71533, 275, 23986, 47412, 240,
    43833, 26260, 77048, 64136, 35412, 134908, 64051, 193388, 53841, 78807, 183672, 64096, 53931,
    204538, 193616, 88865, 183765, 31263, 110843, 193249, 48295, 210548, 121818, 176387, 71547,
    46505, 19562, 8020, 36061, 27619, 1178, 109123, 24563, 76817, 25068, 27369, 119057, 23953,
    113469, 316, 42845, 106350, 74699, 105992, 257099, 69130, 128078, 64860, 96031, 31396, 34053,
    54291, 73585, 106543, 187507, 26566, 85163, 44011, 211861, 8709, 24714, 154499, 36121, 69579,
    8328, 99732, 76815, 24299, 85181, 128692, 31423, 19440, 188271, 94145, 237050, 172777, 70902,
    47986, 78381, 176558, 92494, 180312, 151700, 100245, 41647, 144309, 101045, 2397, 31840,
    58231, 97000, 1165, 74394, 71913, 113701, 214311, 118377, 109017, 161315, 1486, 33246, 113880,
    165392, 254221, 125846, 36540, 113728, 192812, 176764, 128844, 75179, 177029, 74501, 49589,
    216201, 50791, 26813, 136569, 20148, 136638, 195760, 44713, 266409, 11556, 141983, 212026,
    25573, 29944, 24286, 54018, 228584, 135387, 254383, 85984, 55126, 194960, 235455, 111955,
    112863, 36520, 267253, 212370, 48446, 222035, 48941, 79764, 9545, 181701, 160903, 188620,
    206006, 69808, 220303, 21551, 49368, 109045, 12059, 28516, 174958, 75317, 190902, 215140,
    161662, 11242, 66738, 89430, 114614, 129389, 114811, 132698, 142870, 109567, 189305, 223477,
    89704, 20973, 21001, 223548, 274424, 268660, 274437, 133333, 97287, 256151, 78569, 146319,
    248203, 77991, 22486, 218557, 146406, 273370, 146422, 162477, 260352, 133935, 15068, 224360,
    257639, 124000, 224391, 110357, 111820, 133536, 237605, 151271, 162639, 104107, 234367,
    225718, 67983, 265802, 175758, 196702, 274372, 274452, 16696, 121777, 258377, 221618, 91427,
    165863, 156567, 274321, 107492, 209397, 274393, 274277, 154329]
private theorem eq30 : m19 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (4, 3, -3) (0, 1, 1) c30 =
  m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [134348, 43546, 64373, 24356, 18827, 24099, 26176, 119932, 47014, 180202, 19050, 69011, 274477,
    7543, 142318, 274487, 141850, 64030, 391, 71646, 1145, 29838, 200308, 64754, 135261, 71714,
    43869, 144300, 96161, 220260, 223414, 111277, 86072, 49537, 42374, 69059, 26236, 20247, 66200,
    24988, 8202, 36473, 21216, 149178, 135077, 211347, 150266, 197596, 125797, 1692, 114041, 9079,
    129005, 190285, 233617, 71215, 189270, 184522, 37189, 80459, 72622, 140730, 128172, 216802,
    123921, 258715, 235208, 270174, 274496, 179899, 274206]
private theorem eq31 : m30 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, 7, -5) (0, 1, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [53767, 18374, 27160, 26176, 192584, 100470, 107647, 24174, 18827, 119932, 88731, 48849, 70836,
    226629, 210832, 225946, 195459, 84727, 27946, 47324, 24134, 71632, 71660, 211388, 144300,
    181713, 247738, 177228, 43852, 33555, 8210, 149178, 163862, 211347, 150266, 197596, 114201,
    48683, 69442, 197543, 274520, 71215, 149624, 95116, 96421, 256005, 114478, 109807, 140378,
    170469, 4672, 238833, 177918, 38627, 107233, 224689, 213462, 29313, 274206]
private theorem eq32 : m30 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, 5, -7) (0, 1, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [47247, 134348, 27160, 24356, 100470, 119932, 107647, 19050, 18827, 111903, 180202, 48849,
    18784, 71646, 141850, 210832, 64754, 225946, 270975, 274487, 43865, 111277, 181713, 86072,
    49537, 26236, 24134, 71660, 8202, 181094, 211388, 149178, 144300, 197596, 1692, 48455, 9079,
    114201, 129005, 79922, 274520, 189270, 37189, 72622, 256005, 140730, 184443, 216802, 123921,
    258715, 260702, 107233, 213462, 270174, 274532, 214051, 179899, 218217, 274206]
private theorem eq33 : m30 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, 7, -7) (0, 1, 1) c33 =
  m33 := by decide +kernel
private theorem sp33 : fastSparse 20 24 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [53767, 27160, 63882, 26176, 192584, 19050, 100470, 107647, 18827, 47014, 7543, 68863, 71646,
    226629, 64030, 106013, 274487, 141850, 180202, 24134, 64754, 135261, 110861, 211388, 45796,
    149178, 195459, 47757, 43865, 8573, 144300, 181713, 197551, 49537, 102283, 47324, 70710, 8210,
    808, 163862, 211347, 1692, 48455, 114041, 48683, 86072, 112946, 190285, 274520, 71215, 189270,
    149624, 198766, 256005, 140730, 114478, 109807, 177228, 238833, 38627, 107233, 261509, 73282,
    270174, 274532, 259447, 179899, 218219, 274206]
private theorem eq34 : m30 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, 5, -5) (0, 1, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [18324, 53765, 23857, 63835, 180202, 31125, 30241, 35883, 131355, 63882, 181051, 35404, 47324,
    77048, 69059, 74029, 73545, 64051, 18596, 18734, 53931, 68863, 29663, 70710, 68846, 78806,
    113459, 110843, 119853, 210536, 210548, 180415, 109477, 36287, 7543, 64064, 54222, 111205,
    30384, 176439, 200188, 109456, 85181, 71782, 226629, 183672, 54560, 203688, 141850, 41608,
    107776, 871, 76817, 36072, 187507, 64691, 87378, 204536, 135261, 70750, 43865, 87401, 64709,
    31481, 43554, 69207, 54018, 33938, 8210, 92494, 252823, 128078, 118356, 8573, 228584, 66200,
    29944, 54480, 25068, 214311, 211861, 8705, 55126, 144956, 131576, 206388, 25024, 19549, 48275,
    110851, 21216, 19586, 84727, 163744, 24714, 36121, 19514, 111312, 1253, 94333, 114138, 1527,
    268087, 194960, 216133, 156681, 154708, 235155, 31840, 11945, 122083, 114284, 57357, 135557,
    141988, 25573, 110223, 101909, 131455, 70902, 937, 47939, 78381, 135387, 254383, 85984,
    163862, 161436, 73661, 125847, 10677, 101316, 187686, 20458, 109174, 36942, 212390, 182493,
    206006, 106735, 222188, 182867, 174913, 57771, 10942, 197551, 163913, 204564, 71215, 182559,
    95203, 215164, 189294, 37821, 128554, 110070, 109807, 108689, 77692, 70007, 120109, 72763,
    220542, 212256, 21043, 99884, 22219, 84872, 37963, 155594, 2968, 20247, 9925, 122039, 188737,
    109035, 11887, 55250, 87574, 127553, 106394, 1792, 44146, 71059, 188274, 56197, 87626, 48683,
    233608, 109695, 235570, 206761, 112946, 155616, 122134, 190617, 89864, 114261, 50105, 92722,
    34534, 49575, 216588, 194295, 182571, 50401, 175016, 77610, 212456, 75229, 198766, 80532,
    114826, 136603, 46143, 109567, 156822, 189305, 33338, 183412, 20973, 11509, 44713, 165537,
    177228, 161923, 136687, 79559, 134592, 42957, 126106, 58520, 177498, 215762, 199636, 227173,
    136989, 254906, 238833, 115502, 123273, 185026, 123301, 143100, 185040, 252330, 146422, 81168,
    115607, 14500, 14516, 201910, 185325, 128651, 220907, 217331, 272853, 265701, 244205, 115993,
    78129, 185828, 116312, 221209, 153294, 208274, 236378, 227730, 104107, 15827, 225718, 62205,
    226412, 16696, 236538, 199458, 131218, 256835, 32470, 16921, 228223, 82919, 270814, 274544,
    190102, 241856, 273095, 267495, 274411, 267877, 226456, 182286, 274574, 98380, 105507, 274590,
    274606, 179771, 30237, 179899, 141621, 274179, 100404, 274612, 255478, 68696, 125715, 18260]
private theorem eq35 : m19 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (4, 1, -1) (0, 1, 1) c35 =
  m35 := by decide +kernel
private noncomputable def c36 : List Nat := [7278]
private theorem eq36 : m35 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, 3, -1) (0, 1, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [47224, 18350, 27160, 42348, 64136, 134908, 96076, 53834, 93, 24174, 182291, 18842, 74842,
    85541, 211558, 35412, 47547, 192584, 210839, 87323, 54621, 53849, 27251, 24134, 18710, 232897,
    1172, 211388, 19457, 133213, 211889, 18982, 69130, 8541, 94748, 42374, 18676, 1070, 48162,
    144885, 88789, 219446, 36195, 79274, 42845, 8328, 164800, 1035, 24585, 26322, 71950, 44360,
    254221, 69677, 119363, 2272, 189529, 79415, 9545, 2411, 20010, 21519, 226055, 71809, 54699,
    27308, 24563, 45537, 206036, 128790, 9475, 55961, 192812, 71969, 19807, 48637, 189940, 260712,
    225594, 49368, 69442, 49383, 248037, 190627, 89891, 89430, 114614, 31947, 193708, 187601,
    2680, 184443, 122389, 66024, 121733, 133796, 93860, 272649, 38627, 272791, 67523, 23011,
    237605, 52135, 40263, 16860, 156150, 40441, 153948, 269813, 260639, 197399, 274277, 41022]
private theorem eq37 : m35 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, 1, -3) (0, 1, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [181187, 18350, 63816, 27160, 42348, 23905, 64136, 24930, 71533, 85562, 53834, 24174, 176197,
    134908, 35412, 121796, 64030, 47014, 100470, 19050, 275, 192584, 220214, 119057, 53849, 18710,
    64754, 211889, 34008, 23953, 24134, 42845, 28033, 8020, 98668, 69130, 1486, 87653, 26236,
    1178, 48151, 73585, 45796, 193406, 41647, 119363, 181701, 79455, 106714, 177029, 13060, 58231,
    8328, 71809, 88865, 54699, 24286, 24563, 113701, 211388, 45537, 254221, 111955, 55961, 192812,
    114041, 9545, 189940, 48667, 181713, 165390, 66451, 49297, 225598, 49368, 69442, 248037,
    89891, 114614, 206820, 256005, 28775, 136638, 122389, 66024, 97000, 121732, 226055, 223580,
    274228, 146319, 38627, 232833, 124394, 116566, 237605, 191844, 16736, 97930, 274242, 92014,
    225228, 274175, 197399, 274277, 218219]
private theorem eq38 : m35 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, 3, -3) (0, 1, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 20 24 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [7278]
private theorem eq39 : m35 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (8, 1, -1) (0, 1, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40c0 : List Nat :=
  [32765, 47224, 111619, 27177, 110, 24100, 7375, 142, 139757, 111877, 107766, 43187, 47408,
    180225, 71533, 85786, 113327, 45625, 118284, 127062, 200050, 73549, 78364, 18836, 94592,
    27316, 24124, 190394, 41216, 24948, 31387, 550, 109115, 27369, 500, 42431, 78854, 151646,
    54172, 68993, 27580, 200081, 108141, 94617, 188242, 126874, 79210, 210997, 8368, 27448, 7976,
    200147, 113605, 85751, 19772, 131496, 19586, 183683, 26456, 47984, 84963, 108118, 26483,
    205750, 8647, 161338, 21192, 87409, 206388, 32851, 54847, 47886, 73728, 110861, 79188, 160640,
    79040, 8845, 79125, 144120, 144396, 92494, 7688, 164800, 25068, 94671, 43911, 41378, 1102,
    89136, 69207, 25011, 54699, 36353, 21216, 19074, 69287, 64938, 76270, 45809, 70902, 8400,
    189859, 41584, 41608, 8172, 26478, 140055, 937, 94325, 46552, 221991, 48117, 48162, 79231,
    106362, 1527, 1543, 79572, 25116, 166365, 113985, 128977, 65224, 106655, 34164, 66445, 188979,
    20010, 274630, 45933, 211418, 9913, 9416, 94758, 135489, 118442, 11904, 2378, 133000, 9628,
    188765, 88975, 194033, 94995, 156402, 76346, 206761, 189129, 169647, 161412, 122083, 200476,
    25094, 9357, 73661, 149272, 72136, 169509, 77458, 19893, 133820, 211263, 49052, 242435,
    195613, 109922, 28412, 188603, 212408, 273431, 9309, 204707, 118557, 190765, 43233, 69828,
    87689, 50072, 173476, 114329, 189975, 2539, 56374, 194838, 106862, 114092, 86320, 98800,
    31947, 145701, 198752, 100331, 136161, 155356, 21032, 21043, 22091, 33356, 214489, 3830,
    78513, 44330, 173335, 3901, 149758, 78557, 210592, 24798, 168541, 188274, 111287, 142613,
    9747, 66451, 57771, 145285, 152270, 11985, 126889, 49383, 114261, 98935, 163913, 65821,
    190646, 168990, 168576, 80359, 50194, 203855, 80397, 13011, 44500, 145685, 161648, 80414,
    193687, 44518, 118449, 145392, 86342, 177103, 46626, 12316, 12326, 36760, 21692, 21721, 80132,
    80668, 135995, 11318, 136527, 70003, 11509, 57379, 25459, 26956, 102940, 220555, 219081,
    41820, 41831, 67065, 83931, 80222, 13084, 28884, 136280, 184480, 41579, 28275, 132040, 226749,
    145560, 93230, 94987, 136315, 232978, 231615, 161428, 195508, 79827, 129121, 33043, 56296,
    209899, 200725, 89891, 162052, 177293, 154776, 129031, 120896, 89395, 96825, 50415, 34659,
    136492, 144343, 79551, 21982, 141988, 26681, 109854, 95320, 95336, 50506, 193733, 11829,
    25691, 274650, 240925, 166520, 273142, 215785, 273167, 90562, 181792, 133878, 272681, 259066,
    274662, 242745, 75492, 166644, 256434, 97262, 274680, 90763, 269939, 160135, 227169, 72877,
    201362, 41931, 251262, 244122, 97421, 4667, 274702, 177745, 13739, 274708, 274731, 100199,
    220788, 273723, 274739, 81068, 59779, 180740, 274754, 274776, 274791, 274810, 134384, 222642,
    274818, 272791, 73020, 143170, 244623, 274832, 146504, 5091, 137673, 157821, 70265, 168682,
    81304, 78618, 99576, 67609, 163996, 252789, 227765, 260753, 15623, 112582, 186170, 15752,
    153634, 256341, 204060, 260498, 104215, 104229, 104250, 245193, 274848, 182044, 199696,
    164446, 15970, 210411, 274878, 45130, 274891, 274906, 16031, 269973, 121342, 273865, 213598,
    52413, 6489, 52431, 272999, 250645, 189337, 253228, 52443, 186355, 253893, 174270, 217635,
    258323, 165840, 208807, 23181, 219719, 224884, 62205, 160281, 186550, 224915, 40231, 221553,
    273333, 274924, 256036, 258375, 167466, 260914, 16808, 263820, 256835, 42114, 159039, 245374,
    210804, 243824, 193933, 253957, 237969, 213756, 210509, 270814]
private theorem eq40c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (2, -1, 1) (0, 1, 1)
  c40c0 = m40c0 := by decide +kernel
private noncomputable def c40c450 : List Nat :=
  [73997, 186789, 241856, 53031, 125190, 125200, 274411, 83024, 199338, 213820, 274931, 274947,
    192278, 179426, 171225, 274961, 253526, 251862, 171273, 32591, 17310, 117709, 62934, 205325,
    172823, 53257, 245923, 83226, 96062, 234938, 63120, 91867, 221832, 179798, 221856, 167840,
    17758, 35811, 245730, 83436, 255425, 241964, 197363, 274277, 144830, 209642, 274977, 203487,
    242664, 171367, 174826, 23746, 43490, 53524, 244501, 125682, 267175, 23787, 272602, 273307,
    32733, 203540, 248899, 254722, 155427, 105755, 41197, 274993]
private theorem eq40c450 : m40c0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (2, -1, 1) (0, 1, 1)
  c40c450 = m40 := by decide +kernel
private theorem eq40 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (2, -1, 1) (0, 1, 1) (c40c0
  ++ c40c450) = m40 := (fastChain eq40c0 eq40c450)
private noncomputable def c41 : List Nat := [7278]
private theorem eq41 : m40 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (4, -1, 3) (0, 1, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat := [7278]
private theorem eq42 : m40 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (4, -3, 1) (0, 1, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [7278]
private theorem eq43 : m40 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (4, -1, 1) (0, 1, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 20 24 m43 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [7278]
private theorem eq44 : m40 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (4, -3, 3) (0, 1, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 20 24 m44 maskTab R03.flagTab = true := by decide +kernel

private theorem done1 : Certified 19 23 dirs19 dirs23 (1,2,4) (2,1,1) (0,1,1) R03.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq1
    sp1
private theorem done4 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,-1,-1) (0,1,1) R03.union m3 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,-3,-3) (0,1,1) R03.union m3 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,-1,-3) (0,1,1) R03.union m3 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,-3,-1) (0,1,1) R03.union m3 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq7
    sp7
private theorem done3 : Certified 19 23 dirs19 dirs23 (1,2,4) (4,-1,-1) (0,1,1) R03.union m2 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq3 done4 done5 done6
    done7
private theorem done9 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,-5,-5) (0,1,1) R03.union m8 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,-7,-7) (0,1,1) R03.union m8 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,-5,-7) (0,1,1) R03.union m8 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,-7,-5) (0,1,1) R03.union m8 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq12
    sp12
private theorem done8 : Certified 19 23 dirs19 dirs23 (1,2,4) (4,-3,-3) (0,1,1) R03.union m2 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq8 done9 done10
    done11 done12
private theorem done14 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,-1,-5) (0,1,1) R03.union m13 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,-3,-7) (0,1,1) R03.union m13 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,-1,-7) (0,1,1) R03.union m13 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done17 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,-3,-5) (0,1,1) R03.union m13 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq17
    sp17
private theorem done13 : Certified 19 23 dirs19 dirs23 (1,2,4) (4,-1,-3) (0,1,1) R03.union m2 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq13 done14 done15
    done16 done17
private theorem done18 : Certified 19 23 dirs19 dirs23 (1,2,4) (4,-3,-1) (0,1,1) R03.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done2 : Certified 19 23 dirs19 dirs23 (1,2,4) (2,-1,-1) (0,1,1) R03.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done8 done13
    done18
private theorem done21 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,7,-1) (0,1,1) R03.union m20 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done22 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,5,-3) (0,1,1) R03.union m20 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,7,-3) (0,1,1) R03.union m20 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,5,-1) (0,1,1) R03.union m20 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done20 : Certified 19 23 dirs19 dirs23 (1,2,4) (4,3,-1) (0,1,1) R03.union m19 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done26 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,3,-5) (0,1,1) R03.union m25 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,1,-7) (0,1,1) R03.union m25 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,3,-7) (0,1,1) R03.union m25 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,1,-5) (0,1,1) R03.union m25 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done25 : Certified 19 23 dirs19 dirs23 (1,2,4) (4,1,-3) (0,1,1) R03.union m19 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,7,-5) (0,1,1) R03.union m30 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,5,-7) (0,1,1) R03.union m30 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,7,-7) (0,1,1) R03.union m30 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,5,-5) (0,1,1) R03.union m30 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done30 : Certified 19 23 dirs19 dirs23 (1,2,4) (4,3,-3) (0,1,1) R03.union m19 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,3,-1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,1,-3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done38 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,3,-3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 23 dirs19 dirs23 (1,2,4) (8,1,-1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done35 : Certified 19 23 dirs19 dirs23 (1,2,4) (4,1,-1) (0,1,1) R03.union m19 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done19 : Certified 19 23 dirs19 dirs23 (1,2,4) (2,1,-1) (0,1,1) R03.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done25
    done30 done35
private theorem done41 : Certified 19 23 dirs19 dirs23 (1,2,4) (4,-1,3) (0,1,1) R03.union m40 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (1,2,4) (4,-3,1) (0,1,1) R03.union m40 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done43 : Certified 19 23 dirs19 dirs23 (1,2,4) (4,-1,1) (0,1,1) R03.union m40 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 23 dirs19 dirs23 (1,2,4) (4,-3,3) (0,1,1) R03.union m40 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq44
    sp44
private theorem done40 : Certified 19 23 dirs19 dirs23 (1,2,4) (2,-1,1) (0,1,1) R03.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done0 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,0,0) (0,1,1) R03.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done19
    done40

theorem complete : Certified 19 23 dirs19 dirs23 (1,2,4) (1,0,0) (0,1,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo5.R03.PosX
