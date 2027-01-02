/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R06Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R06.NegY
/-- Packed bitset 0 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask0 : Nat := sunMask% [
  "f280f4f65477f200f0f200a0fbaaaaffceecf300a0f21060ff08f0fb88aaff08a8fff9fff64664f22060fa",
  "f8eff200a0f66020f2f2f0d7ddf5111b5fffffff9119f39999d9d9d9fff1d9d1ffffffff5df1d999d91119",
  "5b9ff9f97f5f5dffffff99fbd9fffffff539f5f1fd750ffff688f9eb02f06201f0f388f8eaddfdff21f0e2",
  "16f162ffffff8ff8ea00f86a8ff8fbf6f66622f26208f26f4ff0eaf5f173fffffff2aff6f08ff1f20f00f8",
  "1f80fccfecfdcfccf10f80f20f40ff0ff1f99f99g11/afccfcff00f00faff62g13/4ff64ffffffaa222322",
  "a2223333b3aaaaeaaaeafa2322a2322f62bff3f3bbaaab222a2aaffbfaeeeeee62322622f26fe2a2a22662",
  "2222f22267c7f47113f566475422afa6eccfccafcb8c254384320f442f03f4f99bdd645f4caffbfe755755",
  "200b0420f34460078466270424f36457dff5111911f319111119b199f999bbfbbb31199957dd571f19f19d",
  "9999f57d5d9ffdffffffff91191111f955511f91953f11b1f93ff6c4f44444cd57f5d54645c6ccccccffff",
  "ff67e6e67667664fc4f4edccccf5fc4ccffcfc6e6666445544ffffff44f4c444654464f464g216/8a88fd0",
  "01021034000020081ccdccf8bc888210f80f2f0400ff8f0c98fc8454c4caffaff444644000000f0ff40g12",
  "/20f0a0g108/5ff4fc0f20110ff4101f7f918fba889ff9992f60805f60400f6ff0afaaaa0f380a8ff8fc4f",
  "e6440ff10f0ff8404f20800f2028aff8aa46e4f4ffffff4664f46222f6bbbbff88e8fc2ff2ffffffff0f28",
  "f48da8fc4f28fcffffff4c66f400f8f415fff54120f40c21f43ff1f51380ff1084ff12a00f50809f9888af",
  "98f8ffffffff92804f9f80ff99898f99991fbffaff54d64f3fa22ffffffff088af14a21f38f02f26aff622",
  "2ff3236ffaaaaffaaaaffaaaeffaf32ff3323ff22ffff2abfffa622ffaaffffa66fff632aff226fff2e22f",
  "f2266ff22ffff2ffffff80106102f0f14f00f388f8ff99d9f92141cfffffffaf88f9ffffff002f4b8ffcf9",
  "44464700004100f0c34400f514206930f0610280fc0080250204240040a4f888afccccecf101a4131175ff",
  "ffffabaaaf00083c8ff8fc444664ffffffa0f064f000b48fa8acaff9ac26a7ff06010f17111f06018f8e8b",
  "cfcecf8fffffff56014f0f01ffafabaff71f1f9ff9ff46476fffffff26f36f47158faea98f27f16ff6f8f6",
  "80f0218af020ffffffccfcecf8f8afa1f0a092ffe0cff8f88bffa880f82cffffffc6f66f8affa8c0f06fff",
  "ffffa6f322eff4f4ff91f7ff1111ff3115ff1591ff9999ffd9f9ff1191ff99ddff11f1ff999dfffffffff9",
  "f9ff5755ff1113fff373ff9191ffb999ffffffff80fcff0017ff0210ff0090ff8898ffc898ff80f8ff0450",
  "ff22f2ffaabaff5818fff8f8g15/8d8ffaabfff2010fff030g109/388fdf30853f33841f3fac1ff8ac9fbe",
  "feff708c1fbff51ff49f1fb88c9f30c49fffcf9f74e5ff30841f3f8c1ff08c1f7284df3f8e147c4f4010f0",
  "113200f0100808d88fa89c89f21148013005f2f40f0999999f9f848cffefeffffff0b204003f0616322a20",
  "f21002ff02846c4f48888f90a00f819119f8888888ec8882100f256c4440f80f099999900080c8ff8f8644",
  "74420008440f2484100928ca8c828f220ffffff0f00f13f1111ff00808f88888fca886f44c45f46f42f80f",
  "0af88880f08088ffff84ff644ffffff0ff0444f0080ff28002ff028cacff6ae22a38a8420b9f1b1aefaaa9",
  "9d9b9ed44f49a40e08f0ff0c988a8c8082caffaf8cc4664cc446488f061d931b18f20f2aff0a0g108/a2c0",
  "f420f055fffffff0a084a9f88cbfd9ddfffffff6c4f42f81f4ffffff20885cbffbfd64cf4420f20420f046",
  "f0888426a08420f02f"]

/-- Packed bitset 1 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask1 : Nat := sunMask% [
  "f280f4f64475f200f0f200a0faaaaaffccecf300a0f20060ff00f0fb88a8ff0828fff9fff64664f20020fa",
  "f8eff200a0f62020f2f0f057ddf511195fffffff1119d19999d999d9fff119d1ffffffff19f19999d91119",
  "599ff9f95f5f55ffffff99f9d9fffffff539f1f1f9710ffff688f8eb02f06200f0f388f8eaddfdff21f0e2",
  "12f162ffffff8ff8ea00f86a8ff8fbf6f66622f26200f06f4ff0e2f5f173fffffff2aff6f00ff1f20f00f0",
  "0f80fccfccfccfccf10f80f20f40ff0ff1f99f99g11/afccfcff00f00f2ff62g13/4ff64ffffff22222322",
  "22223333b3aaaaaaaaeafa2322a2322f623ff3f3abaaab222a2aaffbfaeeeeee22222222f26f6222a22622",
  "2222f22266c7f43113f5664754222fa6eccfccafcb8c2103843203442f03f4f99b9d644f4caffbfe755755",
  "20030420f34460038424230420f32457ddf5111911f3191111199199f999bbfbbb311991575d551f19f199",
  "9999f55d5d9ff9ffffffff11191111f951511f91153f1131f93ff6c4f444444557f5554445c4ccccccffff",
  "ff6766e67667664f44f4cdccccf4fc4ccffcfc666666444544ffffff44f4c444654464f464g216/8a88fd0",
  "00001020000000081cccccf88c888210f80f2f0400ff0f0898f88444c4caffaff444644000000f0ff40g12",
  "/20f020g108/4ff4f40f20110ff0101f3f918fa8889ff9992f20801f20400f2ff0afaaaa0f28088ff8f84f",
  "66440ff10f0ff0404f20800f2000aff8a846e4f4ffffff4664f42222f6bbbbff88e8fc2ff2ffffffff0f20",
  "f489a8fc0f28fcffffff4466f400f0f411fff54020f40421f43ff1f51280ff1080ff12800f10809f98888f",
  "98f8ffffffff12804f1f80ff99898f11991fbffaff54c64f3fa22fffffff50808f14a01f30f02f22aff622",
  "2ff3222ff2aaaffaaaaffaaaeffaf32ff3322ff22ffff2abfffa222ffaaffffa66fff6222ff222fff2622f",
  "f2262ff22ffff2ffffff00004102f0f10f00f188f8ff99d9d92101cfffffff8f88f9ffffff000f498ff8f9",
  "44464500004100f0414000f104204120f0610280f40000250200240000a4f888afccccecf101a4131175ff",
  "ffffabaaaf00083c8ff8fc444664ffffff00f064f000b48fa8acaff9ac26a3ff06010f17111f06018f8e89",
  "8f8ecf8fffffff16014f0f01ffafabaff71f1f8ff9ff46474fffffff26f36f46018f8ea98f26f12ff2f0f4",
  "80f02182f020ffffffccfcecf8f8afa1f0a092ff608ff8f889ffa880f828ffffffc4f66f88ffa880f06fff",
  "ffffa6f322eff4f4ff91f5ff1111ff1111ff1191ff9999ffd9f9ff1191ff99d9ff11f1ff9999fffffffff9",
  "f9ff5755ff1111fff373ff1191ffb999ffffffff80f4ff0011ff0010ff0090ff8898ffc898ff00f0ff0050",
  "ff22f2ffaabaff0818fff8f8g15/8d8ffaabfff2010fff030g109/388f5f30851f30841f3f8c1ff88c9fbe",
  "febf308c1f3ff51ff09f1fb88c9f30849fff8f9f74e5ff30841f3f841ff08c1f72841f3f86147c4f4010f0",
  "103000f0100808988f889c89f21008013005f0f00f0999999f1f808cffcfcffffff01000001f0416322a20",
  "f21002ff02046c4f48888f90200f011119f88888888c8882100f05644440f00f09999990008088ff8f8444",
  "74400000000f0404000908ca88820f020ffffff0f00f11f1111ff00808f88888fc8886f44c45f44f40f00f",
  "08f88880f08088ffff84ff644ffffff0ff0404f0080ff20002ff0208a8ff4aa22238a002099f1b1aafaaa9",
  "9d9b9ed44f49a00608f0ff08988a88808288ff8f8cc4664cc446488f061d911b18f20f0aff020g108/2280",
  "f420f015fffffff08084a8f88cbfd99dffffff76c4f42f81f4ffffff20881cbff9fd64cf4420f00420f044",
  "f0808424a00420f02f"]

/-- Packed bitset 2 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask2 : Nat := sunMask% [
  "g221/6fffbfff3fffff3f5g11/dfffff0e2fff9fag15/afag13/3ff7bfff3fffff4g239/bg10/ag11/efcf",
  "fff7dg23/cg11/7fff7f3ffff3ffff7fefff77fffff3eg149/eeffeffeg25/effefff5dfffffffff4fceef",
  "e6feef6ff6eg217/bfffffffbfffffffff2f8g11/ddfffffcg22/ecffffffff6fffffbf9fff2g145/6f2ff",
  "7g17/7fffffeefeg14/befag10/67g14/76eg10/eeffff5f7fffffff7f7f7fff2fefffffffffdg43/7fbfb",
  "fffffffff7f6g11/3g15/6e7g29/ag16/9dg17/bfffffffff7dg10/af6fff7fff7ffffffff6ffafbaffeff",
  "ffffffeffffffffbfbbffbg14/bffag13/3fffbfffffafffffef7eff6fffff2fffffffffbfffffbf3ff23f",
  "ffffffffdfdffff71cg23/dbg11/7fffffff1fffbf474f7f6fa6bf2f263f2fffefffbfff226feg14/dffff",
  "f3ff6fbbbg16/cffeg19/8fffefcdcfeffbbfffffffffeg14/bffeg14/effffffffeg29/effeffffffffeg",
  "11/eg11/6f8f7fffffffff6f7g15/cfffff2f3g21/8fffffffff6g11/0f0g17/efffff3g11/bb7ff37g10/",
  "dfffffb393ff9bg34/533bfff3fbffdfdfffbbbbg11/effffffff23f2ffa1feffffffffcdffffbffafffdg",
  "16/ddg25/bg17/ag122/befffbfeg16/bffffbg19/eg29/effffeffffffeg15/b2faff9f2fffffffffdfed",
  "fffb6g39/b7ffffbf2fffffeefff63fffff62ffff6feffffffff27faff31g10/cccffff4feffccfeg28/6f",
  "fff1bffffbfaff54deffaafafffeeeg125/ef9g11/dg11/bfffag16/eeg19/9g20/ag128/7g23/eg20/dff",
  "ffffff7fffff7fffff6g12/efefffffff"]

/-- Packed bitset 3 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask3 : Nat := sunMask% [
  "g221/6g13/7g25/dg33/7ff7g10/dg322/7ffffff7fffff7g190/5dfffffffff7fffffffffeg307/7g150/",
  "7g71/7g36/eg177/7g11/ef6fffffff7g73/7g21/7fffff7g77/7g25/6fff7fefffeg79/efffeg37/eg23/",
  "eg41/eg23/eg83/efeg17/eg22/77g22/dg35/577ffff7ffffdfdg18/eg15/5g23/dg275/eg21/df6g65/6",
  "g11/7fffff6g23/5g23/dg30/7ffff5g10/75dg206/dg149/7g23/eg64/"]

/-- Packed bitset 4 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask4 : Nat := sunMask% [
  "g221/eg27/dg11/dg47/dg250/eg11/efdg225/eg36/dg502/eg84/efeg129/eg16/ddg28/dg10/efeg22/",
  "effeg65/eg38/eg10/dfdg51/dfffffdfdfffefefffffffffefffeg79/efffeg127/eg61/dfffffffffeg1",
  "1/efeg17/eg34/dg11/dg47/dg336/eg21/dfefffffffffdfedg52/eg17/eg23/dg11/dg11/dg35/dg11/d",
  "dg140/dg11/dg53/dg173/eg64/"]

/-- Packed bitset 5 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask5 : Nat := sunMask% [
  "g221/eg15/dg41/eg29/cg519/efffffffdfffffffffdfffffefffefefffeg237/cg41/eg217/eg63/eg13",
  "1/eg16/ddg28/dg10/efeg195/dfffffcg11/efefffefffeg59/eg19/efffffeg125/efdg59/cfffffffff",
  "eg11/cfcg17/eg46/dg47/dg36/dg23/dg16/dg216/eg29/eg11/eg131/dg22/ddg35/dg10/dddg140/dg6",
  "5/dg173/eg64/"]

/-- Packed bitset 6 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask6 : Nat := sunMask% [
  "g261/dg47/dg486/eefffffeg43/5ffeeff7ffeg241/efeg18/eg32/eg11/6g150/7g24/efeg15/efeg11/",
  "7g14/76eg10/efffff7f7g15/6g69/7f7g11/7g105/ef6fffffff7g73/7g21/7fffff7g39/7g37/7g13/ef",
  "ff7ffff7ffefefffeg36/7ff6g23/eg19/efffffffffeg121/efcg35/ef7g21/efffffffffeg11/4f7g17/",
  "efffff7g16/77g17/7d7ffdg36/77ffff7ffffdfdg34/7g23/dg191/eg41/eg29/eg11/eg23/7g65/7g11/",
  "7fffff7fffff6feg15/5g17/5ffffdcfeg28/6ffff5g10/54defffffffffefeg155/eg37/dg149/7g65/6g",
  "22/"]

/-- Packed bitset 7 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask7 : Nat := sunMask% [
  "g221/efffbfbfafafff9fdfffff9fffdfdfffffafag19/8fafbg13/bfbfbfdfbfffff8g15/aeffefffffbf",
  "abffbf89ffaffcffeffcffffbbffffbffffffcffbg19/cfffffbfffffafffag17/eg128/afffffdfdfffcf",
  "dffffbffffefffff8g11/dg13/dffffbbffffbffff8fbg10/bg112/effeg20/ccdefffffffffefeffeffff",
  "fcefeg21/efffffdg11/cdfffffdg224/bfffffffbbffbfbbffbf8fffffcdffffcfffffffffbfcfffff8ff",
  "fffffffdfefffffffffdfefffffffff9g139/bfbg11/bffbadffffdfffffffbffe8dffffffbffffffffb8g",
  "17/9g10/b8defffefffffafffeeefffffffffeffffffafffffbffffffcg29/cg15/bg11/bg17/b8g16/aaa",
  "ffffa8g15/eaaffff88fffffffff999g27/ecafffefafffafeg19/afbaffaffaffeffeffffbbffbfbbg16/",
  "baffbg17/bfffffaffag14/afffffffffbfbfffbfbff88fbfffffffdfdfffffbg10/99fbfffffff9bffbg1",
  "9/dfffbfca8fffcfafffafafbfaaafefffbfffbbffffcedfeffa8g15/bb9g15/aag22/8f9fffea8fffffbg",
  "117/efffefffbfffffefeg21/afafffffffff8fafffffff9f8fffffffffeg11/8f9g17/efefff9fffffbbb",
  "fffbbfff9dfbff99g10/bbfbff99ffff99g29/9bfffffffff99fffffbbfffffffff9fffffffbfffbfbfff9",
  "fdfffdfdeffdfdffffffeffdfdg15/dg29/bfbfffff9ffffffeg109/bfafffffbfffffag10/beffffeffff",
  "fbffffbg19/eg11/efffffbfffffbffffeeg11/affffcefffffffffbbfbff9fadfffcg11/beg10/eg28/bf",
  "ffffbfbffffeefffffb9ffffebg227/bbfffffff9fdfbfffebefdfdg11/cffffaffag21/efffffffff9fff",
  "ff9fdbg122/aeafffffbfffffffffdb9dffff89g14/efeffff89g11/efffffffffdfffffbfbbff9f9ffffa",
  "89ffffa9fffffff"]

/-- Packed bitset 8 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask8 : Nat := sunMask% [
  "g229/bfffffbfffffffbg35/bfbg17/bfffbfffffbg15/ag11/abffbf8bffeffeffeffcg17/dg22/cfffff",
  "bfffffbg150/afffffffdfffcfdg27/dg13/dfffffbffffbg17/bg137/cdg15/efffffceg29/dg18/dg224",
  "/bg17/bf9ffffffdffffdg11/dg27/dg11/9g174/eg17/bg29/bg16/eg18/ag12/cg45/bg54/e8g17/ag47",
  "/bfffefafffffeg22/effefffffeffeg56/eg33/bffffabg11/dg17/dg13/bg19/dfffbffbbfffcfafffff",
  "ffffag11/bbg11/ecg34/bg22/8g13/bg117/eg13/efeg45/9fffffffffeg11/8f9g17/efffffbg11/bbff",
  "fbfffffdbg16/9bffffdg30/bbfffffffffbbfffffbbg238/eg11/eg77/eg21/9fadfffeg52/bfffffbg13",
  "/bfffffeg237/9g11/dg18/eg34/9ffffffffbg229/"]

/-- Packed bitset 9 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask9 : Nat := sunMask% [
  "g229/afbfffbfffffffbg11/bfag21/bfbg15/bfbfffbg21/aeg10/abffffbfffbffeffefffffffbg15/bg",
  "19/efffffbfffffafffag152/dfdfffcfdg27/dg13/dffffbg23/bg138/dg15/efffffcffeg46/dg224/bg",
  "13/bbffbfbffffffdg44/dg11/9g156/bg17/eg17/bg46/eeg76/bg30/8g23/eg70/eg133/bg23/bg22/bf",
  "fbg19/dfffbfffffffcfbfffffffffabbfffffffffbbg11/bbg34/bg22/8fbg11/bg117/eg15/eg45/bfff",
  "ffffffeg11/8g132/9g11/bg17/dg29/dg168/bg10/bfffffeg48/bfffffbg17/bffffdg16/9ffdfffcg11",
  "/bg40/bg19/b9fffffbg236/9fffbfffffffdg18/effag31/dg238/"]

/-- Packed bitset 10 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask10 : Nat := sunMask% [
  "g229/afafff9fffffffbfffdfffffffefeg19/8fag21/dfbfffffbg15/ag11/afffffaffffffefffffefff",
  "fbg12/eg22/efffffbfffffafffbg146/eg11/cg11/efffffeg11/dg13/dffffbfffffbffffefbg10/bg13",
  "7/edefffffffffeffffeg30/eg24/dg242/bfaffffffdffffeg11/eg17/efffffffffdg11/9g157/adg12/",
  "bffefdg16/ag17/bg11/bg11/afffeg11/eg49/eg15/bg11/bg18/dg17/eeffffeeg22/eefffffffffbg29",
  "/eeffffefeg131/bfffffag17/bg21/bfffbg19/dfffffeebfffcfafffffafbfafafffffffffbg13/ag33/",
  "ag23/8fbfffefffffffbg117/eg15/eg35/efffffffffbfffffffffeg11/8g150/dfffffdfffffdg29/dg1",
  "54/bfag11/ag11/eg35/eg11/efffffbfffffbffffeg12/affffdeg17/affffcg12/eg39/bfffffbfbg11/",
  "bdffffebg236/9g11/dg18/effeg21/efffffffffdfffffbffbg124/bg15/dfbdffffe9g14/efeffffeg22",
  "/dg13/bffffebbffffa9fffffff"]

/-- Packed bitset 11 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask11 : Nat := sunMask% [
  "g221/efffffffbfbfffbfdfffff9fffffdg29/ag15/bfbfbfffbfffffeg250/eg11/cfdg27/dg13/dfffff",
  "bffffbffffeg12/bg136/ccdeg14/eg36/dg11/eg231/bg17/bf8fffffcdffffdg29/efffffffffdg11/9g",
  "174/eg76/effffffeg114/8g17/ag16/ddg28/effffefafffag21/bfbeg11/eg29/effbg17/bfffffbffeg",
  "14/bg15/bfbfffbfffffffffdfdg31/bg19/dfffbfeeefffefafffafafbfafffefffffffbg29/bfbg39/8f",
  "ffffefefffffbg117/efffeg11/eg45/9fffffffffeg11/8f9g154/dffeg32/dg168/eg11/eg15/bg19/eg",
  "28/eeg11/eg23/bffffeg60/bg11/bffffffbg236/9ffffffffbefdg53/9g133/bg17/9fffffcdg14/efeg",
  "17/eg15/bfbbffbfbg11/affffffff"]

/-- Packed bitset 12 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask12 : Nat := sunMask% [
  "fffafefffffffefefafaeffffbeabfffeefffbeafbfffafefffffffbebbaffeafag13/afafbfafffffaeab",
  "afefafffafbfaffffffbfdfdfffffffbbdfffbbg30/dfdfbbdg13/dg31/bffffefffbfbfafafaf9ffff98f",
  "afeddffffedfefedefffeg12/88fafffffffffefefeaafafa88ffffeffafffffbg122/bfebbbffffffbbfb",
  "fffefefeg12/baefffffffffbbfabbaefafaffffffeefefeeafabeaaffffeefffafeeffaaafbfaffdffeff",
  "dbffefcfdeafefffffffffbfdbffeffbfebfcffeffffffffdbdfefdffeg10/dfaffbbeafffffffcf9effef",
  "febffbffffdfff9fdb9bffffffb9dbff99fb9bffffffb9fbfbdfdfffffffffbdfb9bg19/9fbfb99ffffd9d",
  "f9bbffffbbbfbbffedffeffdfffffffdffffffffdcedeffffffffeefefeefffffffffedcefefdfefefffff",
  "feefefefffffeffffffecfedeeeeffeeefefeg222/dffbbfffffffaafaffdcfedf8bfadfa9g16/ddffffcd",
  "fefffffffffcg11/8g135/ebffb9bffffffbfffffbffa9abffbffafeaffffeafaffffffafeefaaffafafff",
  "fffeffedeaffbbfaffffffffa9fafeafaaffafafefefeffffffeeeffeefefffbbffff88ffffbg17/ddeffe",
  "cfeefeffffffccfefebfffffbdffffd9g10/bfffffbbdfffdfcfff9aeafff8caff98eabf98faffffffff9b",
  "dbffffffffbbebbf99dg15/bffabffffffffccfbfbeeafffafbbfbffffebfeffbabeffaebeffffbeffaabe",
  "ffbfbfffbfffffaffffffabfffaebeffaffffffeffffebbffffaffffbebefffafeffaaffffafffffffffbf",
  "bfafafbfffafffffffffdfbfbffebg21/8effbg13/8fbfbfcfffbfceefffeeafbfafafbfafafedfffbf8af",
  "ebefffffffcfeffccfefffbfffebbfbg14/8afffeg18/a8fffff8fabebffbg117/efbfe9ffbbb8bfbfefff",
  "ffffcfffeg12/9afffaffffff8bffbea9fbfeffffffeeffff8affbac8g10/aefbfaeffffeg122/ea9effdf",
  "ffffdedefffaffffeffeffcg11/eabeffdbfeg26/eabffffbfffffffeg109/bfbffffebfbfffbfbfbfbfff",
  "ffbfbffffffffeffffbfffbfffffffbebfbfbfffbg13/bfbfbfbfffbffebffffeffffbfbfbffdffeffffff",
  "9fef9fafffff9fcffa8fcfdfaffffa9fcfffffffff9fdf9bfffffag12/8ffffaaffffbffffffbfffffafff",
  "bag222/bfffbb9effbab9fffffeffbab9fffbeffffe9afffaffffffc9ffbag12/ccfffeccfffe89fffbfbf",
  "fbbbffffag114/bbdbffbffbdffffffffaeaffbbfedfbfdbfffffffffeceg30/dfbbfbbffbfffffbeabfae",
  "eaffeffabf"]

/-- Packed bitset 13 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask13 : Nat := sunMask% [
  "fffafffffffffefefefbfffffffefffffefffffefffffeg17/afbg13/bfbfbfag13/afffafbfag113/efff",
  "bfffbfbfbfbfffffffag11/efeg21/ag13/efbfbfbfffffffffeg131/bbffffffffbfbfffffefeg13/aeg1",
  "8/bfbfffffffefffefbfbbffafffffffffefffffffbfbfafffffffffbg10/eg23/eg31/dfffffbffffffff",
  "fefffffeffffffbg115/eg20/cfdeg11/effeg32/eg17/effeffffffffeg225/bfffffffffbfafffffedff",
  "ffefffdg25/efffffffffdg11/9g139/bg17/abg15/eag17/afbg39/ag15/eeffeffeg42/eg13/eg49/eee",
  "fffffabg16/bg16/dg18/bbg15/eafffaffbg15/effbfbefffffeffbffeffffbfffbg20/effbg13/bg12/e",
  "fffffeffffffffbfffffffffbfffffbfbfffafffffffffdfffffffbg22/effbg19/dfffbfceefffffafffa",
  "fafbfafafefffffffbg17/dfefffbfffefbfbg39/8fffffcfeg123/efbfefffbfffffffeg11/eg43/eg11/",
  "8g21/eg122/eeffffdfffffdefffffeg28/dg29/eeg123/bg41/bg41/bffffffefffffeg11/dg11/efbfff",
  "ffffffcfffffdfdffffffbg41/bfffffbg16/bg234/ef9ffffffffbafdg53/9g133/bfffffbfffffffffbf",
  "bfffffedfffdg10/efeg33/bfbbffbffffffeeffffeaffffffff"]

/-- Packed bitset 14 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask14 : Nat := sunMask% [
  "fffafffffffffefefbfaeg11/eefffffeg45/afffffbfbbffefafffafffbg19/bg41/bg14/dg44/afafaf9",
  "g11/dfffffffefeg19/8fag21/dfffffffbg165/aeg30/efefbffbffafffffefffefeeffffafffafffffff",
  "fdg11/eg11/dg11/cg17/dg13/dffffbg10/efbfffeg125/dg30/efeffeg30/efeg17/effeg244/bfag11/",
  "efffdg25/efffffffffdg11/9g174/eg18/afbg15/bg11/bffffeefffffefffeg11/eg49/eg46/dg16/aee",
  "g22/dg16/9dg28/eefbffeeefffaffbg122/afbfbfffafffffffffdfffffffbg21/bfffbg19/dfffffeeff",
  "ffeeafffafefbfafag33/bfffffbfbg15/ag23/8fffffafbg123/efbg13/eg45/bg21/8g21/eg124/beffd",
  "g20/eg20/dg154/bfbg11/bg27/bg37/bfffbffffffefffffeg11/dg13/bg24/eg41/bfffffbg16/beg235",
  "/9g11/dg45/efdfffff9fffffbffbg122/bfbg39/efeg46/ebbffffbffffffff"]

/-- Packed bitset 15 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask15 : Nat := sunMask% [
  "fffefffffffffefffffag13/efffbfbfbfffafffffffffbfbbbfffafag15/efffafffffffbbffefafffaff",
  "fag10/dfffffffbbg40/bbg14/dg31/bg12/afffff9g11/dffffedg22/8g14/effffffff99ffffeffbffff",
  "fbg122/bfefbbg32/efffffffffbfffbbaffefaffffffeffefeeffebfeg13/effaaffffafffffeffdfffef",
  "ffffag13/dfffffffffbfdg12/bffffdg13/dfaffbfeafffffffffbefffffeffffffffdfffffdfdg26/9fb",
  "ffdfdg12/bbg20/bfbfff9g17/bffffffdffeffdg29/effeffeg11/cg15/effffeg12/effffeefeffeg240",
  "/bbfafffffffffbfadff9g16/ddfffffffefffffffffdg11/9g135/ebffffbffffffbg14/bffefefffffef",
  "ffffffffafeefbaffafaffffffeffefeaffbffaffffffffbffafeafaaffffafefefefffffffeefffffeg10",
  "/9g23/dffffffeefefffffffdfffefffffffdg24/dfffdfcg10/cfeg20/dfdg13/bfdddg18/ebg11/bffee",
  "efffeffbg120/bfafffffffafffffffffdffffffebg21/bfffbg13/cfffbfdffffffeffffeeafbfafffbfa",
  "faffffffbg20/cfefffbffffbbfbg14/8afffeg18/a8fffffffbbg122/efbfedg35/9g11/8fffffabfffef",
  "fffffefffff8afffac8g10/aefbffeffffeg141/afffffffeg16/bffffffeg151/bfbg39/bg11/bfbg23/b",
  "fffbfffffffbg16/dffeffffffbfefffag11/efefffffffffdfcfffffffff9fdfbbfffffag12/affffaag1",
  "1/bfffffbffffag222/bffffbbeffffb9g11/9ffffefffff9ag10/c9ffbbg12/cdffffcdffff89g10/bfff",
  "fbg114/bfdbffbfffdg10/eg10/dg11/ceg46/efbfbffbffefffff"]

/-- Packed bitset 16 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask16 : Nat := sunMask% [
  "g13/efffffeg39/efffffeg19/efffffefffefffffffefffeffffffffdg67/dg44/efffffdfffffffefffd",
  "fffffdfffffeg19/eg15/efeg161/efeg33/efeg11/eg17/efffffefffffeg136/dffffffffdffffffdg10",
  "/dg23/dfffffdg23/effffffdg17/dffeg11/efeg11/dfffeg17/eg17/efffffefefffeg243/efffffedg2",
  "8/eg21/eg169/efffffeg11/efefffefeg41/efefefefffffffeg17/dg23/dfffefffefefffffffdfffeg3",
  "8/dffffefffffefefffffefffdfeg28/dg18/eg17/eg129/efffffffefffffffffdg47/cfffffdfffffeg1",
  "1/efffffeg29/dfffffffffeg23/eg19/cfffffefffeg121/eg27/eg17/eg11/efffffeg13/efffefcg21/",
  "eg134/defffffeg28/dg287/dfffffdfdfffffffffdg298/dg11/dg23/dg17/dg11/dg157/edfffdg11/de",
  "g53/effffffff"]

/-- Packed bitset 17 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask17 : Nat := sunMask% [
  "f7f7f7fefffff6f7f6fff7g12/eefffff6g16/eeffffeefffffff7fff7f6f7f6fefffffefffef6f76ff6f7",
  "f6f7fff5g13/7g11/dffffffdff7g20/5f5fffffffffdf5dg19/77ff7ffff77fffffefeffeg16/eg12/eef",
  "ffffeg15/efffffefffffffefefeeefefefffffeeeg127/effeff6f766f777fffffeeeg13/eg13/eefff7e",
  "eefffffffeffeef7f777f6f6fffffffefffffff7f666g109/7fff5fffffff7fff7f57fffffffddfffffffd",
  "5fdfffdg10/dfffdff7fdg14/7fff5f5fff5f55fd5g19/efffff7fff7ffffffffdfccg10/eefefffeg10/e",
  "cffff5dfffffcfeff66ffff46fffffff5ffe4fe7f66f6ff66g223/efeeffffffff6feffffdeefffdedfffd",
  "fcg21/decffffefff6dfcffffecff6g17/7g127/7f6ff7ffffffeefffffffff7eeffffefeg14/7e6efffef",
  "efffff7g11/7ffffeg10/eeefff7f5fffffff6f7f6f6f6fffffffffdfffcg19/dfffefffefcg11/cf7fefe",
  "fffffff5f7f5fff7f7g13/efefff6f7fff6f6fffffeeffdfeg24/efffdfdffffeffffdf5ffff6eg11/eg10",
  "/77ff7fff7g13/eg21/7g20/7g10/6fffff6fff7fffffffefffff6fff7fffff7fffffffefeeffffff7ff76",
  "fffffffffdfffdff77g22/7f5ffffefdfcffdff6ff65f5fff7fef6f5f7f7fffefeeff6f7fffffffff6f7f6",
  "g20/7ff6g20/7ffefffffff6fff6fffffffefff7fefffeg11/eg109/6fefffffffffeff66fffffffffefcf",
  "ffefffffffffefffeg10/ecffffecfffffff6ff6ffeffecf4f7fffffffff6f76ffffefffff7f7fffffffff",
  "777ff77g10/dffdffd7f5ffdffdg11/dg14/df55fff757fff7f7ffd7dg28/7ffff76ffffdefffffeg23/ef",
  "fff5ffffffeg23/eg123/7fefffffefffffffff7fefffffeg29/efffffeg15/7fefffffefffffefff7ffff",
  "f7fefffffff5ffffefffff6ffff7g10/dfdfffffc5g17/dg27/7f5fffffffff7fffff76ffff6f6ffffffff",
  "f7fefff7ffffdeceffdecefff6f6ffdefeg26/df47fff6c6fff7ffff56d6fffffffff666g113/6ffffefff",
  "fff6g10/eefdfffdfdfff6fffffcg10/ecg11/efdff6dffff64fdfff5g11/6ffffeg110/7g17/7ffffffff",
  "cfffdfdffffffffedg19/5ffffffff7df7fffff6ff6fffffeffefffffeffeffff"]

/-- Packed bitset 18 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask18 : Nat := sunMask% [
  "g64/eg14/efffffefffffeffffffff6ff6g385/efffffefefffffffefffff7f7f7fff6fffffffefffffff7",
  "f6f6g256/eeg16/eeg13/effeg14/5ffeeff7ffef7g229/eeffffffff7feg18/dg32/efffffffecff6g175",
  "/efeg15/efeg28/eg10/efffff7f7g53/eg31/5f7g23/eg48/eg15/dfdffffeg12/eg10/7g81/7g37/eeg7",
  "1/67fffffffefff7f7fffffefefffeg36/7ff6g23/eg19/efffffffffeg121/efeg54/efffffeffffffffe",
  "ffeffffffff4f7g17/eg23/7g17/7f7ffdg36/757fff7ffffffdg33/77g215/eg35/efffffeg17/eg11/eg",
  "11/eg113/6f6g15/7g12/effff6f6ffdefeg26/dfcffff6c6fffffffff7d7fffffffff6f6g343/7g54/dg1",
  "0/6g14/effeffff"]

/-- Packed bitset 19 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask19 : Nat := sunMask% [
  "g13/eg50/eg20/efffffeffffffffeffeg117/effffeg16/eg13/efffffeg15/eg29/eg135/7f7f6f777g3",
  "5/eg15/efffff7f77ff6f6fffffffefffffff7f776g242/dfceg11/eg16/eeg11/efeffefffffdffffffff",
  "5ffeeff7f6ef6ffeeg225/eeffffffff6fefffffeefffffdg38/6g11/6g157/eeg16/efeg15/efeg28/eg1",
  "0/eeffff7f7fffffff6fff6fff6g37/eg31/7f7g23/efff6f7g11/efffdfeg71/7fff7fff7g73/7g17/7ff",
  "f7fffff7fffffffffeeffffff7fff6fffffffffdfffffff7g45/5fff7fefef7f7fffffefeeff6g11/6f7f6",
  "g20/7ff6g23/eg19/efff7fefffeg121/6feg13/6g15/eg24/eeffffeefffffff6ff6ffffffffcg19/efff",
  "ff7g11/7f7ff77g10/dffffff7f7ffdg36/75ffff7f7ffdg30/7ffff77g203/eg11/efffffeg29/efffffe",
  "g23/efffffeg11/eg18/effff7g12/dg52/7g11/7fffff76ffffff7g20/dfffffdfdffffff7ffdg31/77ff",
  "ffdfffffffff5fd7g10/77g118/effffff6g10/eefdg15/eg10/eeg11/efdff6fffff7ffdfff7g11/6g133",
  "/7ffffffffcfffdg40/7g11/6g14/efffffff"]

/-- Packed bitset 20 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask20 : Nat := sunMask% [
  "fffffffefffff6g20/eg29/eg20/efffffeffffffffeff6g338/eg16/eeeg27/eefffffeeg10/eg10/6g16",
  "6/7fffffdg34/7fff5f7fffff7ffd5g19/efffff7g14/eeg11/eg16/eeffffdg11/6g14/5ffeeff7f6ef6f",
  "feeg223/effeffffffff7fffffffeefffdedg38/7g11/6g175/eg18/eeg28/eg11/eefffff7fffffff6fff",
  "6g13/dfffdg19/dfffefffffeg11/df7g11/5f7f5g19/efffff6fffff6fffffffeeffdfeg24/efffdg13/5",
  "ffffeg24/7ff7g60/7g16/7g35/effeffffff7fffefffffffffdfffdg26/7g16/6ff65f5fff7fefef5f7ff",
  "fffeffeff6g11/efffeg20/7ff6g20/7ffefffffff7fff7fffffffefff7fffffeg121/6feg13/6ffffffff",
  "fefeg17/eg10/ecffffeefffffff7ff6ffeffecfcg11/7f76g24/7fff7g10/dffdfff7f5ffdffdg11/dg21",
  "/7d7fff7f7g38/77fffffefffffeg23/effff5g30/eg125/eg17/eg35/eg23/efffffefffffeg19/7ffffe",
  "fffffeg17/dffffffdg17/dg29/5g16/6g18/eg10/eeffffeffffffefffffeg28/67ffffe6g22/66g352/e",
  "fffdg11/dg49/efffffefffffff"]

/-- Packed bitset 21 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask21 : Nat := sunMask% [
  "fffffffeg56/eg20/efffffeffffffff6ff6g345/eg39/effff7ffeg21/6g166/5fdg21/7g16/7ffffffff",
  "fdf7ffd5g19/eg32/eeg16/eeffff7ffffffffeffeg14/5ffeefffffff7ff7g224/efeeffffffff7g18/dg",
  "34/effdffffecff6g147/eg27/eg19/eg28/eg11/eeg17/eg37/dfffeg17/df7feg19/7g13/efefffeg44/",
  "eg22/6g12/eg10/77g20/eg42/7g16/6g11/eg23/efeeg10/eg57/6ff67fffffffefef5f7fffffefeeffeg",
  "11/efffeg20/7ff6g20/7ffefffffffeg11/efffffffffeg121/efefffffffffeffeg41/edffffefffffff",
  "feffeffeffedf4f7g17/eg23/7g16/d7f5ffdffdg33/7d7fff7fffff7dg33/76g35/eg35/eg125/efffffe",
  "g11/eg35/eg23/eg11/eg11/eg127/efff7g17/6g36/effff6e6fff7fffff7g11/666g368/dg63/"]

/-- Packed bitset 22 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask22 : Nat := sunMask% [
  "f88a9fcf8b9aeeaabae88a9affffffecceffc8fabaf88a9fffffffc88b9ag12/cecfdec8cafbc88bfaca8f",
  "bfc88abbfaafbefdfedfd9ffdafffbfabbfadafffffffdfedff9fefaffffffdffadad9fada99faffffffff",
  "ddfede99fafafbfbfadbffdf9ffafbbbfefebf8affffffffaafafab99ffbffffffecfeffeeeefeffffff9f",
  "9afaaaabfa888afffffffffceefeffffff88fbfaca8ffff98afbaabefabaaabffffffffaaabaaababaffff",
  "ffeeeeffaaaabbbbfbbfbffafaeaaabag12/eeeeffabebbeeaabfafbbfbbaaaabbeeaebaf88e9f888f9aaa",
  "afbafd9f9bfffffffdcedffcaeba988e9f9fdeda888e9ae88ffaffffffcccede89cebaa88ffacedfde988e",
  "9baaaebabf8a9f9f8b9aefaabaaf8a9affffffffcedf8fafba9f8a9fdf9ada8f8a9a8f9afaffffffcfcede",
  "8fcaba8f8bfacf8f9a8f8e9bbfaebafccedf888b9affffffa88a9affffffeccedfaaaabab88adfff9eda88",
  "fa9a889afaffffffccdedef8cafaa88bfeceff9a888adbaaaebab88a9f88cb9baaaabag14/dfdff9aefaba",
  "aabf9f9ada898afag12/cccede99dbbb888bffca8f9a888f9fabaebeg108/bffa9f8ffb9aafffbeaffa9af",
  "ffffffffedf8ffaba9ffa9f9ffada8ffa9a8ffafaffffffdffede8ffafaaffbfaffffff8ffa9bfffebabd8",
  "a9fbfbbbfbbaabfb98afffffffffdcedfd9aabf998e9f9f9fdf998a9fffeefffffffffdceffffffff998bf",
  "fffcfdf9f8a9g115/b8cedfc8fbdaffffffb8cafaffffffecefffcceefe988edf9fdadaa98efa8c9afafff",
  "fffcdcede8ccafa88fbfafa8fdaf8cadbaaaefabaaf9fffffffaeafbbefbe9bg10/df8aafbbbaae9f9fbed",
  "b8aaedb8afefbffffffceeedfaaeefbaeafffcbefbb8aafffaaafbbb88e9f898f9ebfbfbfa8ae9eg18/988",
  "e9f9f9edebbbfbf889efeg12/89cebefffffffacf9eeaaebfaaaebeg109/8aa9ff8fb9afaabbaf8fabafff",
  "ffffceeffffaabaf8bbffffbadaf9bb9bfbbffbg13/8efbafdaffafaaffaf8aa9bfafefab8ba9f88bf9aff",
  "ffffacfb9afffffffcfedf8ababb98ba9fdffedea8fe9ac8bbfag12/88fabaf8bbfbcabf9f99ba9baabeba",
  "g109/cdfdfc89b9eaabbbag18/ecfffe999b9f9f9bfa889b9a8ffbfeffffffccdfde88dbbac89ffaeabfba",
  "989b9baabfbag110/9e9fff9f9effbeffff9f9fffffffffdedfffbeffffdf9fffdefeffbfbeffdefeg15/e",
  "beff9fffffffbeffdf9ffffffefccedfccdfdfeeeeffeccedfffffffefcedffceeffdddfdfffdedfccdedf",
  "cg11/cfcedfccceffcccfffffdfdfcccedfeeeeffbbaaffababfaafaafeg12/effeffffffffbbfbffbffaf",
  "abbaefaabaefaffffffefeeffbffbfbababfafbaffaabebfbffaefabc8adfaaabbaaaafbaaeaabag12/89a",
  "afa988a9f9ffada888a9a888afaffffffceceff88cefaffffffca8f9a888b9faaaebag109/ecedfcecfdef",
  "fffffeecefeg12/cefefedecedfffdedeeecedfcedefeffffffcecffeffffffcecffeceffdececefffffff",
  "ff88e9f888f9abbbfbfb9df9bffffffeccedfcfaeba988e9f9f9fda8afe9acf8ffaffffffeeeefe88cfba8",
  "88fffcacfba988e9bfffffffccedfffffffaaaabba8fa9affffffecceffffffffdccedf9ffada8a8b9adfc",
  "efeffffffcfceffafcabac88bfacb8f9a8f9b9baaafbfb9ca9f888b9aaaaabaa88a9ag12/88aafa988f9f9",
  "f9ada89ff9aecfefeffffffcccedeffffffc8cbfaca8f9aa88a9bffffff"]

/-- Packed bitset 23 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask23 : Nat := sunMask% [
  "f88a9fcf8b9aeaaabae88a9affffffecceffc8fabaf88a9fffffffc88b9ag12/cecfdec8cafbc88bfaca8f",
  "bfc88abbfaafbefdfedf99ffdafffbfabbfadafffffffdfedff9fafaffffff9ffada99fada99faffffffff",
  "ddfede99fafafbfbfadbffdf9ffafbbbfefebf8affffffffaafafab99bfbffffffecfeffeeeefeffffff9f",
  "9afaaaabfa888afffffffffceefeffffff88fbfaca8ffff98afbaabefabaaabffffffffaaabaaababaffff",
  "ffeeeeffaaaabbbbfbbfbfbafaaaaabag12/eeeeffabebbeaaabfafbbfbbaaaabbaaaebab88e9f888f9aaa",
  "afbab99f9bfffffffdcedff8aeba988e9f9f9eda888e9aa88ffaffffffcccede89cebaa88ffacedfde988e",
  "9baaaebabf8a9f9f8b9aafaabaaf8a9affffffffcedf8fafba9f8a9f9f9ada8f8a9a8f9afaffffffcfcede",
  "8fcaba8f8bfacf8f9a8f8e9bbfaebafccedf888b9affffffa88a9affffffeccedfaaaabab88adfff9eda88",
  "fa9a889afaffffffccdedef8cafaa88bfecaff9a888adbaaaebab88a9f888b9baaaabag14/dfdff9aafaba",
  "aabf9f9ada898afag12/cccede99dbbb888bffca8f9a888f9fabaebeg108/bffa9f8ffb9aafffbeaffa9af",
  "ffffffffedf8ffaba9ffa9f9ffada8ffa9a8ffafaffffffdffede8ffafaaffbfaffffff8ffa9bfffebab98",
  "a9fbbbbbfbbaabfb98afffffffffdcedf99aabf998e9f9f9fdf998a9fffeefffffffffdceffffffff998bf",
  "fffcfdf9f8a9g115/b88adf88fbdaffffffb88afaffffffecefffcceefe988edf9f9adaa98efa889afafff",
  "fffcdcede88cafa88fbfafa8fdaf88adbaaaefabaaf9fffffffaaafbbafbe9bg10/df8aafbbbaae9f9fbed",
  "b8aaedb8afefbffffffceeedfaaeefbaaafffcbafbb8aafffaaafbbb88e9f898f9ebfbfbfa8ae9eg18/988",
  "e9f9f9edebbbfbf889efeg12/89cebefffffffa8f9eaaaebfaaaebeg109/8aa9ff8fb9afaabbaf8fabafff",
  "ffffceeffffaabaf8bbffffbadaf9bb9bfbbffbg13/8efbaf9affafaaffaf8aa9bfafefab8ba9f88bf9aff",
  "ffffa8bb9afffffffcfedf8ababb98ba9fdffedea8be9a88bbfag12/88fabaf8bbfbcabf9f99ba9baabeba",
  "g109/cdfdf889b9eaabbbag18/ecfffe999b9f9f9bfa889b9a8ffbfeffffffccdfde88dbba889ffaeabfba",
  "989b9baabfbag110/9e9fff9f9effbeffff9f9fffffffffdedfffbeffff9f9fff9efeffbfbeff9efeg15/e",
  "beff9fffffffbeff9f9ffffffefccedfccdfdfeeeeffeccedfffffffefcedffceeffdddfdfffdedfccdedf",
  "cg11/cfcedfccceffcccfffffdfdfcccedfeeeeffbbaaffababfaabaafeg12/effeffffffffbbfbffbfbaf",
  "abbaefaabaefaffffffefeeffbbfbfbababfafbaffaababfbffaefab88adfaaabbaaaafbaaaaabag12/89a",
  "afa988a9f9ffada888a9a888afaffffffceceff88cefaffffffca8f9a888b9faaaebag109/ecedfcecfdef",
  "fffffeecefeg12/cefefedecedfffdedeeecedfcedefeffffffcecffeffffffcecffeceffdececefffffff",
  "fb88e9f888f9abbbfbfb99f9bffffffeccedf8faeba988e9f9f9fda8afe9a8f8ffaffffffeeeefe88cfba8",
  "88fffca8fba988e9bfffffffccedfffffffaaaabba8fa9affffffecceffffffffdccedf9ffada8a8b9adfc",
  "efeffffffcfceffafcaba888bfacb8f9a8f9b9baaafbfb98a9f888b9aaaaabaa88a9ag12/88aafa988f9f9",
  "f9ada89ff9aecfefeffffffcccedeffffff888bfaca8f9aa88a9bffffff"]

/-- Packed bitset 24 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask24 : Nat := sunMask% [
  "g127/bfffag10/dffbfffag10/dafffffffbg17/bfffbfffffeg20/8bfffffffffafbfff9bg10/cfffffef",
  "ffeffffffffdffefffffff8cbg21/dfbfbg19/aafbffffffffaafbefabfbag13/afffbffffbffffffbg19/",
  "efffffbfffffaeffag16/bbg13/bafbaffbfbbg13/efffefeafbffffffbfffffffeeg10/efffefbffbffaf",
  "ffafffffffeffbfffffffff8bbg15/eg11/cfdfffffffffcf9fff9bdfffffffff9bg12/dffffbg18/9ffff",
  "fbg111/abbg33/bfffffabbfff9bdeg27/bbffffbg10/bf9fffffbg112/bbg12/eg23/afffffffffbfag23",
  "/efffbfbfffbg11/bbffffffffdffbg10/bbffbfbg15/bffffffffbfffffdg20/dg11/9g131/eeg16/bg23",
  "/eefdffffbdefffffffebbg17/bg15/eg11/eag11/eg29/ag34/bg30/dg20/eg73/eg119/eeg10/afbfff8",
  "fbfffffffffeffffffbbfbffffffffbbdbfffffffbbffbg19/deffbfffffffcfb9ffffffbf8bbg15/cfbfe",
  "g13/abbg13/efffffffabg22/8fbg10/bbg117/cg11/bfbfag19/efffeg21/bfffffffffeg11/8fffaffff",
  "fffcfbfffffffbg110/9fbg15/9fdfffffffffdg11/dfffffdg11/dg23/dg11/df9fffffffffcg11/effff",
  "fcg23/dfffffdg35/cg22/bfbg11/bfeg27/bfffffffbg27/bffffebfag19/dcbfffffffffbaffeffabfeg",
  "14/bffeffdfdg32/bg18/9bdg117/dg16/ecg16/efffffeffdfffdfdffffffffedg22/ecg11/dg22/bbfff",
  "f9fffbfffffffceg20/affffffffag10/efffefbfffbfeeg22/ccg10/eebfffaffbefffffffccg10/edfdf",
  "fffbdeffffffffdg18/bbg15/9bg10/cbg15/dcffeg13/efffeffffffff9bg21/dg13/bfefffffffc9bfff",
  "fffff"]

/-- Packed bitset 25 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask25 : Nat := sunMask% [
  "g145/bfffag11/afffffffbg27/eg20/8g10/efbg15/dfffffffffeffffffffdffefffffffddbg21/dfbg2",
  "1/aeg10/abfbffbfffbg13/ag41/bfffffafffag158/cfdfffffffffeg17/9bg17/bg24/bg153/efffffff",
  "feg285/bbffbfbg51/dg11/9g174/efdg15/bg46/eeg76/bg30/dg94/eg133/bg15/efffffffbfbg19/bbg",
  "22/dfffbfffffffdfbfffffffffabbg15/dg17/eg15/efffffffbbg22/8fbg11/bg117/eg15/eg45/bffff",
  "fffffeg11/8g132/9g19/dfffffffffdg11/dfffffdg11/dg37/9g116/bfbg11/bg29/bg35/bfffffbg22/",
  "dbg34/bg40/bg19/bdg236/bbffff9g33/affffffffbg155/ebg15/dg30/9bg47/bffffffff"]

/-- Packed bitset 26 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask26 : Nat := sunMask% [
  "g142/dffffffag11/ag29/bg55/cfffffefffeffffffffdffeg31/dfbfbg31/ebfbg20/efffbg43/efffag",
  "16/bbg142/dg11/bg16/bg36/dfffffbg153/abbffffbfeg28/bg17/9fffffbg232/bbg29/bg215/dffffb",
  "g11/bg33/eg54/bg160/eg131/efbg15/effffffbffbg47/bfffffffdfb9g60/effffffffbg24/bg143/bf",
  "ag45/bfffffffffeg11/cfffafffffffffbfffffffbg152/dfffffdg11/dg37/9g51/dfffffdg72/bfeg69",
  "/bfeg35/eg23/eg57/bdg152/efffffeffdg38/eg53/dg21/effffffffbg14/eg43/efbg15/dg14/dffffb",
  "feg28/bg16/bg58/9bg21/dg34/"]

/-- Packed bitset 27 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask27 : Nat := sunMask% [
  "g131/eg10/dffffffag10/dag85/dfffffefffeg11/eg31/dfbg33/ebfbeg19/effffffffbg59/bg18/eg2",
  "3/eg11/bffffffffeg65/eg13/dfffffffffcf9fffbbdfffffffff9bg17/bg18/9fffffbg153/efffffffd",
  "g47/dg156/afffffffffbfag27/bfbfffbg35/bbg29/bg215/dffffbdefffffffffbg17/bg15/eg54/eg86",
  "/eg73/eg133/bg22/bbfbffffffffbbdbg45/bfffffffbg23/eg38/bg24/bg10/bg132/bfbg67/dg11/dfb",
  "fffffffbg128/dfdg21/dg17/dg23/dg11/df9g27/eg23/dg41/dg36/bfeg27/bg35/bfffffbg37/effeff",
  "eg17/eg56/9bdg134/eeg16/efffffeffdfffffdffffffffeg60/bffffdg11/ceg20/affffffffag10/eff",
  "feg43/efbfffefffefffffffdcg10/effdffffbdeg27/bbg15/9bg27/dcffeg13/efffeffffffffbbg45/d",
  "9bffffffff"]

/-- Packed bitset 28 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask28 : Nat := sunMask% [
  "g127/bfffag13/bfffag11/ag67/afbfff9g11/dfffffffffeg11/efffffffcfbg21/dfbg21/eeg10/affb",
  "ffafffag13/bfffbg11/bg19/eg11/afffbg16/bbg128/eg11/cfdfffffffffefffffbg11/9bg12/dffffb",
  "g136/eg41/eg55/dg238/bbffbfbg51/dg11/9g174/efdffffbg10/bbg17/bg27/eag76/bg30/dg94/eg13",
  "1/afbfffffbfffffffffefffffffbfbg20/bffbg19/dg11/cfbfffffffbfabbg57/ebg22/8fbg10/bbg117",
  "/eg15/eg45/bfffffffffeg11/8g132/bg17/9fdfffffffffdg11/dg17/dg35/df9g116/bfbg11/bg29/bg",
  "35/bfffffbg22/cg10/bbffefffffeg17/eg37/bg18/9bdg236/bbffff9fffbfffffffdg21/affffffffag",
  "14/eg140/ebg15/dcffeg26/bbg35/bg10/9bffffffff"]

/-- Packed bitset 29 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask29 : Nat := sunMask% [
  "g129/efefffffffdfeg17/bfafffffffffag15/dfbfbg21/eg33/cfefffefffeffffffffdffeg19/ceg10/",
  "dfbg10/aefffffefbg13/ebfbag19/ebefbffffbg27/eg30/ebbg14/bfbafdffdffffffffdfeffffbefeg1",
  "0/dbfffffffdeg16/dffbffdg11/daebffffeg16/bfbfffcedg10/edg10/a9fff9bdg10/ag17/bfffffbg1",
  "1/efffffebg148/efbffaabffffbdeg27/bbg15/afbfffffbg125/bfffffdg11/dffffffbg10/dag11/bg1",
  "5/bfbfffbg58/bbffffbfbg40/bg10/bg136/eeffefffffffceg10/dffdg50/ceg22/efffbg25/eeg16/ef",
  "efbg41/bg21/efeg73/efefffffeg123/ebbfefefefffffffffeeeffffbffafdffffffbbdg44/daeg31/eg",
  "14/bafbg11/effffffffbg18/bfbfffbg142/bbfbg26/dfdg38/dg11/d9ffffffffbg128/dfdg27/dg11/d",
  "g23/dg11/dfbg20/efffffceedg20/ddfdfffdfdg21/cg10/ddg18/eg17/afeg27/bfffffbg11/eg10/eff",
  "ffffbfffffbg10/effffffeg19/effeffeg17/efdcfdg14/d8bg15/dg17/d8g137/effeg13/efffefefedf",
  "ffffdffffffffefefffffffffeeffeg19/eeeg27/dffdffffffffcefdg17/deffffffffaffbfffffffeeff",
  "efdg41/ebabffefefefffffffdfefffffffffcdfdffffbdg28/bbg15/9g22/efafafdfefeg13/ebafefdaf",
  "ffff9bfafffffffffefffffffffddg22/c8effffffff"]

/-- Packed bitset 30 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask30 : Nat := sunMask% [
  "g161/ag29/bg55/cfffffefffeffffffffdffeg31/dfbg10/bffffffffbg13/efffag19/efffbg80/bffag",
  "23/eg11/bfffffffdg35/dg44/dg10/b9g16/bg203/bdeg28/bg15/bfbg156/bg11/ag11/bg17/bfffbg66",
  "/bg215/dg50/eg54/eg292/ebbg15/effffffbffbg55/dg63/effffffffbg24/bg142/bffbg67/dg11/dff",
  "fffffffbg158/dg11/dg23/dg13/bg51/dfffffdg35/dg36/bfeg69/bg37/eg23/effdfdg50/d9g154/eff",
  "fffeffdfffffdg44/eg41/cg21/effffffffbg10/efffeg43/ebbbg14/dg14/dffffbg30/bg15/9g22/efb",
  "fag55/dg23/c9fffffffff"]

/-- Packed bitset 31 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask31 : Nat := sunMask% [
  "g139/dg21/afffffffffbg15/dfffbg55/cfffffffffeg11/eg71/eg107/eg13/dfffffffffeg11/bfffff",
  "ffdg17/dg18/eg54/b9g16/bg193/bfffffffffbg30/bg15/ag158/bg11/ag11/bg17/bfffbg59/bffffff",
  "bg40/bg159/dg14/dg104/eeg20/bg41/bg229/eg17/effffffbffbg56/ag47/bbfbg20/bg20/bg176/dg5",
  "3/dffffffffbg229/eg32/dfffffdg142/bg10/eg26/eg23/effdfdg15/bbg15/dg18/9g160/effdfffffd",
  "g45/eg40/cffdg17/deg11/bg13/dg41/eg17/dg12/dfdg35/bg15/9g22/efffeg26/eg28/dg24/dffffff",
  "fff"]

/-- Packed bitset 32 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask32 : Nat := sunMask% [
  "g171/ag75/cfffffffffeg31/dg25/eg25/eg20/beg85/eg15/effffbefeg57/eg53/e9g52/effffffbg14",
  "8/efbg40/bg15/ag151/dffffffbg23/bg21/bg59/bffffffbg40/bg171/dffdg51/eg22/eg30/eg18/eg2",
  "98/bffbg56/bg47/bafbg20/bg197/dfdg51/dffffffffbg229/eg29/dffdg106/bg17/eg23/bg10/eg26/",
  "eg23/efdcfdg14/dbbg15/dg18/9g163/dg92/cffdg30/bg13/dg41/efeg15/dfefffffffffcdfdg35/bg1",
  "5/9g22/efefeg23/efdeg18/efffffffffdg24/dfffffffff"]

/-- Packed bitset 33 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask33 : Nat := sunMask% [
  "g161/ag29/bg55/cfffffffffeg11/eg19/dg11/dfbg19/bg14/bfbeg88/bg18/eg23/eg11/bfffffffdeg",
  "19/bffdg38/bg17/dg11/9g16/bg42/bg366/bg11/ag11/bg17/bfffbg58/bbffffffbg40/bg174/dg74/e",
  "g30/eg294/bg22/bffbffffffffbbdg93/bbfbg20/bg20/bg147/bfbg28/dg60/bg260/dg41/dg36/bfeg2",
  "7/bg41/bg37/eg23/effcfdg14/d9bg34/dg163/dfffffdg86/ceg20/effffffffaffbg55/ebbbg14/dg11",
  "/edfdffffbdg29/bg15/dg22/efffeg23/effeffffffbfag44/dfffffffff"]

/-- Packed bitset 34 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask34 : Nat := sunMask% [
  "ffffffdg25/dg10/ddg39/dddfffffffffdg14/effdg14/eg11/eg26/dffaffffffffdfffff9ffafeg12/d",
  "g10/ebfaag26/ecffffffeffeg31/dg10/bdfbg10/eeffbffffbbfeabg11/beg18/afeaffbffbbg31/afff",
  "befffbg14/efffbeffffbfdg10/effffdg10/edfffbebeg18/effffeg12/8ffebebfbfffffffffdffeffaf",
  "bffafffebg11/baffdfdg15/bffaff8e9g15/9efag16/bfffbg11/ceffffbfbaffeeffddg10/eccedfffff",
  "fffcfedfefeefefccedg14/dg17/efefeg12/dfcefffffffefffeg11/efeg21/efffffeg50/efeg120/bbf",
  "bfffffffffbfefffdg10/edfefffbag18/cffafag12/affbfebffbffffffffcffeg10/bbffbfffffbfbbbf",
  "ffdg10/ddfdfffbbbf9d9f9g37/dd9bffffffffdfdg120/efffdg11/ecg10/dffffffeefefd9fdg14/cfaf",
  "efffffffddfdffefbfffdfbg10/ceffffbfffffafbffffffffebfbg27/efbg29/dffefeg16/efffffffbff",
  "fffffddg10/eefeg38/effefeg12/effefeg12/effefffffffeg110/bbfffffffbfffbg22/bbfbg23/bg42",
  "/bfbabfbffffbg10/dg11/dfbfbebbg20/bg19/beg15/effbfbfbag114/dfffffbfbbfbg24/bf9bdg25/df",
  "ffdfdg17/dfdfffffbfbbg130/dg98/efffffcfedg10/effffffffdddfdg13/cg11/dfdfffffffffdddg15",
  "/efffffbfbaffbg23/effeffffffffbffbg14/efeefeg12/bffbffbffbffffffffefefffffbffebfabffff",
  "fffffefffeeeeg15/efeffedccfdg14/c8bfeffffffdfdfff8cg16/dfdg119/eeffdg13/eeg14/effefedf",
  "eedg13/effffeffffffdg23/cfeg11/aebffdffffffffbffdffdffffffffcffdfffeeg22/bffbg13/cffbg",
  "16/eg10/eeg14/ecfedfffffffecfeffffffffdccedg25/dfdfffffffbeff9bffffffffdfdg11/eabffdff",
  "fbfefabaedfedg13/efeafadcef9g13/eefefeg18/dffbg10/dfffffffff"]

/-- Packed bitset 35 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask35 : Nat := sunMask% [
  "ffffffdg25/dg11/dg40/ddg27/dg14/eg11/eg26/dffaffffffffdfffff9ffbfeg23/eg30/ecfffffffff",
  "eg31/dg10/bdfbg10/eeg24/beg28/bg36/eg22/beffffffdg15/dg10/effffbefeg18/eg17/9fffbg16/e",
  "ffeffffeg16/bfffdfdg22/e9g51/eeffffffbg124/eg23/eg56/efeg123/bfffffffffbfffffdg10/efff",
  "ffffag18/dffefbg12/bffbffbffbg26/bfffffbffbbfffdg11/dfffffbbff9d9f9g38/ddbg147/eeg10/d",
  "fffffffefefdbfdg16/ag15/efbg17/eg21/eg30/eg36/eg16/eg15/dg12/efeg77/efffffffeg119/bfff",
  "bg22/bbfbg72/bg29/bfbefbg20/bg20/eg144/bffbfbg24/bfffdg60/bg130/dg98/efffffcfeg20/dddf",
  "dg25/dfdfffffffffdddg15/eg11/bg23/eg11/bffbg14/effeg14/bffbffbffbffffffffefeffffffffeg",
  "17/eefeg15/effffeddcfdg14/d9bg14/8dg142/dg13/eeg14/effefedffedg13/eg11/dg25/eg25/bffdg",
  "11/cg30/bffbg13/cg46/ecfedfffffffedfeffffffffdcdfdg35/bffffbg31/bfefefeedfeg14/effefed",
  "deg15/effeg20/dffbg20/"]

/-- Packed bitset 36 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask36 : Nat := sunMask% [
  "ffffffdg25/dg11/dg39/ddg10/dg32/eg38/dffaffffffffdfffffdg17/dg41/ecg41/dg11/dg13/eg44/",
  "eg41/eg35/dg26/eg62/dffeffeg25/dg17/bffffffeg52/ceg131/eg82/eg135/eg14/effeg23/cffeg14",
  "/eg17/cffeg243/eg23/d9g76/eg30/eg34/eg18/eg15/dg12/efeg38/effeg32/eg157/bg107/bg23/bg1",
  "97/9bg50/dfdg238/efffffcfeg20/ddg28/dg11/ddg16/eg35/eg14/bg14/effeg23/bffffffffefeg22/",
  "efffffeeg21/dccg16/cefffffffffdfffffdcg18/dg159/dg29/dg23/dg30/dg11/cg47/cg46/eefeffff",
  "ffffedfeffffffffdcdg27/dfdg21/dfdg22/efeffedfeg14/effbffddeg18/eg20/dffbg20/"]

/-- Packed bitset 37 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask37 : Nat := sunMask% [
  "ffffffdg25/dg81/dg53/dffbffffffffdfffff9g59/ecffffffeg34/dg36/eag32/afebfffffbg32/afff",
  "fffffbg26/dg104/eg16/dg24/eg64/eeg15/dceg14/efeg22/dg49/eg11/eg218/eg17/eg23/cg270/dg1",
  "1/eg18/efffff9g28/dg30/bfffffag10/eg30/eg69/ddg11/efeg38/effeg14/eg140/bg34/bg72/eg32/",
  "bfbg23/bg41/bg117/dg37/9g33/dg258/efffffcfeg20/dg17/cg11/dg35/bfbbg26/eg11/bffbg14/eg1",
  "7/bfffffbffbg16/bfffffeg10/effffeeeg15/efefffdfcg16/cg10/dfdfffecg178/dg67/bg16/dg11/d",
  "g47/dg30/eeg38/dfcg27/dfdg11/bg24/ag11/effeffeg20/dfeg15/effeg20/dffbg20/"]

/-- Packed bitset 38 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask38 : Nat := sunMask% [
  "ffffffdg25/dg10/ddg40/ddg27/dg53/dffbffffffffdfffff9ffbg26/bfaag27/dffffffeg34/dg10/bd",
  "g25/bg32/bffbfffffbg32/bffffffffbg26/dg26/eg26/eg17/8ffeg20/effffffffeg16/dg23/8eg16/9",
  "eg22/bg23/eeffdg11/ecceg21/cceg15/dg17/efeg41/eg233/eg26/dg26/bg255/ecg17/effffd9g18/a",
  "fffffffffdg11/dfbg22/ag10/eg30/eg36/eg32/dg12/efeg38/eg17/effeg149/bg22/bbg70/bag32/bf",
  "bg23/bg159/dg65/dfffffdg258/efffffcfeg20/dddg15/cg11/dfdg10/ddg15/efffffbfbag26/effeff",
  "ffffffbffbg14/effeg14/bffbffbffbg242/dg35/dg67/aeg15/dg11/cg47/cg30/eeg38/dcceg28/dg11",
  "/9bg22/eag11/affeffeg17/bffdfeg15/effeg20/dffbg20/"]

/-- Packed bitset 39 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask39 : Nat := sunMask% [
  "fffaffdfcffbffeafbg12/efceffc9fafbf9cg40/9dbfbdfcffffbfafbfbg10/dfffdffffffabbg17/bfff",
  "ag18/9g11/dfffdf9bfffag12/bffffbfffffebfaafffffffffafafaf9bg10/dffffeeeffeg18/8ceg10/c",
  "fefeffffff99fbfbdfaffffbaafbfffffffeeg10/affbefag11/eeffffaeffffbffbg26/effffffffbefae",
  "g16/effbeffffffffeg11/bg20/ag18/efeffeg12/affebbefefffffffffbfaebbaffffabffaffff8ffbff",
  "afbaafeag10/ceffafeffabf8e9g13/af9afag10/dfaffbfaafabfbef8f9affaebfbfffbaffdfffdf9f9ff",
  "ffffff99bdg14/bbbfff99bdg26/dffdff9fbfff99bffdfff9ffbbfffffffbfffcfffffdfffeffefeg14/d",
  "ffffffefeffeeg26/effefeg12/effffeefeg227/8affbfbfbfbbeabfbb8ag10/ceffd9aeffbbaebg15/ee",
  "fffffffffdfefffffffff98bffffcfdfbfaag117/affffffffdbfffffffacg10/dffffeceefef88edg13/e",
  "c9afaffffffedfedeecfbfae8fbffff8fdafaeafbeafffafaag10/eefffffbg16/bffffffeeg17/effffff",
  "fffefefffbfffffeeg10/aafffffffffba8fffdf8f9fbfbfffb8aeg20/dccfdg13/9d9g18/eg10/cf9ffaa",
  "ebfbaffbg110/eaefffffffbfafbfafbfafffffffffceeffffaafag23/bg13/8fffafdefffffeffefeaafb",
  "fafffababaffbfbf9bffffffacffdffffffffcfedfbabafbbbbbbg13/eebg16/8ffbaf8bbfbffff9fbfbbf",
  "bg115/effffdfffdfbbfbfbg24/99ff9g13/bffbfffffffffeffff98ffbad8fffbffffbabefbbbbaffbag1",
  "10/beffff9f9fffbeffff9fdfffffffffdefffffeffffdf9g15/dffeg15/ebeff9g13/bffffffefeefffff",
  "ffffeeeefffccedg14/dffffdddfdg13/eg11/dffeffddffffdccfffffdfdfffffffefffffbbbaffbfafff",
  "fffafeg12/eg11/bbfbg14/effefefffffffffeffbffbffababffffeffeabeffffffffefeceffffffffeaf",
  "ffaaeaag14/cdeefed88fdg13/8ceafag12/88fefag12/bfbbffaafffag110/dfffdg13/ceg14/effefedf",
  "fedg13/efdefeffffffcffffeffffffcfcfffdfffdeffeg10/aaeffbfafbbbbbfbfb9g10/ecfeffcfeefbg",
  "18/dg11/eefefe88ffff88afffcfefbabaaefbfffffffeceffffffffaafaffaafaffffffffecceffffffff",
  "dcffdg25/effeffffffbec89bffcf8fdebfbbbfffffffbbcaffbf8f9beeeefeedcedg13/cceefe988g15/e",
  "efefeg18/d9dbfbefafbabbbbbbffffff"]

/-- Packed bitset 40 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask40 : Nat := sunMask% [
  "g17/bg19/bfbfbg45/bg11/bg18/dffffffffbg17/bfffag34/dg30/eg13/afafef9g11/dfffffffffeg19",
  "/cg23/dfbg21/eeg10/afffffag17/bg47/ag42/bg61/bg15/effffffffaffffffffdg11/eg11/cg11/8fd",
  "g15/9bg12/dffffbfffffbffffafffffag119/cfffffdg30/effffeg50/effeg244/bfag11/efff9ffffff",
  "feg17/efffffffffdg11/9g140/dg28/effffefdg15/bafbg15/bfbfffbffffafffffeefffffffafeag10/",
  "eefffffbg42/eg11/efffbg30/8g11/bffffbaeg21/ecfdg45/effffeaeg118/eefffffffffafbfffffaff",
  "fffffffdfffffffbg25/bg19/dffffffeffffeeafffffffbfabag33/bbaffffbbg15/ebg22/8fbg10/bbg1",
  "17/eg11/bfbfbg45/bg21/8g11/efbfffffffeg110/bg17/9fdfffffffffdg11/dfdg15/dg47/eg11/eeff",
  "ffeeg53/eg33/bfbg11/bg29/bg35/bfffffbffffefffffeg11/cg10/bfffaffag16/dfffeff8fdg14/dff",
  "fbg13/bfffbg14/bffffffffeg230/bffff9g11/cg43/efefdfffffcffffffffbag122/dbffffdg10/dceg",
  "65/bffffafbeffbbffffffff"]

/-- Packed bitset 41 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask41 : Nat := sunMask% [
  "g32/dg11/dg40/ddg104/bg23/eg31/dfffffffffeg19/cg11/cg11/dfbg22/eg13/beg28/bg59/beg62/e",
  "g19/bg15/eefffffffefffag12/bfffeeg22/8e9g15/9ag17/bfffffbg10/eeffffffbg148/effffeeg52/",
  "eg227/abg11/bbfffcg11/ceffffbfffffbfbg15/eeg21/ddbg10/eg136/eeg25/dg16/ag17/bfffffbfff",
  "ffffffeeeg10/ag10/eg30/eg28/eg55/eg75/efeg131/bg22/bbfbg65/bffbag34/bafbg20/bg19/bbg14",
  "7/bfbg28/dg60/bg130/dg87/eg12/effffeeg89/ag11/afeg27/bg17/eg17/bfffffbg10/effffffffeff",
  "eg14/effeg20/efdcfdg14/dfbg15/dg156/eg25/dg51/eg23/bfbffdg11/cg41/efffffdg30/eefffffff",
  "ffefafffefefffffffffdcefffffffffcffdg35/bg27/eafffffffffefefefdceg17/efefdag18/eg23/bg",
  "20/"]

/-- Packed bitset 42 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask42 : Nat := sunMask% [
  "ffffffdg25/dg11/dg41/dfffdg23/dg53/9g11/dfffff9g29/bffag27/dg28/8cg22/bdfbg188/efeg15/",
  "affeg20/affffffffeg14/efeeg10/dg11/8eg14/ef9eg14/efffffffbfffefeg21/dg36/ddg45/dg32/eg",
  "28/eeg26/eg253/aaffbffffffffeffffceg10/ceffffbfffbfaeg16/eeg21/d9bffffeg142/ecg10/dfff",
  "fffeffffc8g16/cfafffffffffdfffffefbfffdfbffffbg17/ag10/eg30/eg69/dg12/efeg21/cg17/dg19",
  "/eg136/bg12/bg22/bbg70/bag15/dg11/dffffbfbg23/bg16/dg179/dg35/dg246/eg10/efffffeeeg80/",
  "efffffbfbbg26/eg11/bffbg14/eg17/bffbffbffbffffeg17/eg15/efeg15/efefffddcg16/dg16/adg22",
  "/ag119/dg13/ceg14/effffffffeg14/efdeg22/dg23/aeg15/dg11/cffffffeg40/cfffffdffffffeg17/",
  "eeg26/ecceffffffffdcg28/eg12/d9bffffbg18/bg11/effeffeg22/eg15/effeg20/dffbffefeg15/"]

/-- Packed bitset 43 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask43 : Nat := sunMask% [
  "fffeg11/eg17/efffbfffbg43/bg40/bbg21/eg18/bg46/ebg12/bfbfff9g11/dffffeffffeg18/8cg13/e",
  "feffffff99g190/effffeg12/effebg19/affffafffefffffffbffffffag13/dfffffffffbfdeg16/dbfbg",
  "10/dfaffbfabffffbefff9affffffbffffbffffffdfff9g26/bfbfff9dbg30/dffffbg12/bg54/effeg27/",
  "effefeg248/daffffffbfffffffbbcag10/cefff9eg23/eefffffffffdg11/9g140/dbg26/effeffeg18/a",
  "fafffffffffedefffbfeg10/dg12/ag13/eg61/eg38/dfff9ffffffffcfeg21/cg16/ddg19/eg12/bg11/b",
  "g112/efffffffbfafbfffffafffffffffdffffffebfag23/bg13/cfffafdffffffeg14/afbfaffffff9g20",
  "/dfedffbffffbbfbg14/eg18/dffbeg10/9g134/bg29/9g35/dffbbfbg133/eg29/eg31/eg41/eg109/bfb",
  "g39/bfbg35/bfffbg24/dg10/bffffafeg21/ddcg16/dfffag12/adg22/bffffag114/dg13/ceg14/effff",
  "edffeg16/defeg11/eg16/dg19/bfffbbbfffbfb9g10/ecffffefeffbg30/effeff8cffffddffffefefbbg",
  "14/deg26/eeeeffffffffdcg40/d9ffffffeffeg12/bfdbffbfffdg10/eg22/cg47/efbeg12/"]

/-- Packed bitset 44 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask44 : Nat := sunMask% [
  "ebfeffd97ffff8f0ffffffffc940ffec40ffeb6fffc842ffffffffcb48ffcc4fffcff0g15/951ffc8e1fff",
  "fffffef6fffbb3bffdd7fffd91fffff7fff9d19fffd5dffffffff995dg14/bf3bff9ffbffdf5dffdd19ff9",
  "919g15/bbfffab22fffffffff9f1ffdd55ff8940ffa820ff884fffccf4ffffffff8a09ff8cffffdff6ff8f",
  "00ffffffff9911ffaa23ffffffffbb3fffef22ff993fff9a00ffdd5dffab22ffa800ff8889fff911ffffff",
  "ff8e08ffffffff8ff0ff9919ff8c00ffbb33ff9f31ffffffffef6fffafaeffdf7fffffffffcee4ffffffff",
  "aa3eff9a2dg14/9b3dff8e25ff8ff4ffffffff8f24ffff75g14/ab2fffeff6ffdd7fffffffffccc4ffef66",
  "fffd55ffffffffcc44ffffffffce4cffcc45ffcff4ffcd64ffccc5ffff77ffcd77ffffffffef6ffffb62ff",
  "dd7fffd911ffffffffdb00ffebf2ffd999ffc980ffffffffcf08fffd01ffefffffff02ffcd00ffffffffc9",
  "f1ffffffffeb2fffef66ffddfffffc44ffcc44ffcd44ffec44ffcdffffecf5fffffffffe4cffcc45fffff4",
  "ffef66ffcc44ffdd55ffccf5g16/76ffff7ffffc44fffcfcfffd44fffc46fffcfdfffc45fffffffffe4cff",
  "fe67fffff6ffff66fffc44fffd55fffc65g10/6fffef62ffdd7fffd800ffdddfffd951fff80fffc809ffc8",
  "01ffffffffdb1fffcc0fffcff0ffd900ffffffffd911ffc821ffffffffef6ffffb22ffbb3fff9800ffcc44",
  "ff8900ffa900ffc809ff8810ffffffff8a1fffae2bffbff3ffff02fffffffff911ff8821fffffffffb2g11",
  "2/b22fff93ffff9f1fffd55fff900fff951fffa0dfff80g10/afefffc01fffffffff9f0fffc00fff951fff",
  "825fffffffffb2ffffb22fff9fffffc02fffc44fff901g15/b22fffffffffa08ffff0g10/999fffd00fff9",
  "1ffffc21fffffffffb6ffffbf2ff9bffff9ff0fffcf4ff8ff0ffffffff88f9ffaaf2ffffffffaaf8ff8df1",
  "ff8ff0fff9f0ff8ff0ff99f1ff8cf5ffffffffbbg112/aba2ff9bbfff9af0ffcef6ff8b92ffaa80ff8f89g",
  "14/8a88ff9fd1ff8ff0ffcfc4fffe86ffdfdfff8aa9ffffffffabafffaf2affff7fffbf19ffff4fff8f88f",
  "fef08ffff0dff8f09ffffffff8f08ff8f09ffffffff9f0cff8f0cff9f99ff8f69ffffffffef6ffffb2fff9",
  "93fffb82fffcceffff92fffa82fff8f2fffa82g15/8c2fff8fffffcd6fffbe2fff99bfffa8afffffffffbb",
  "3ffffff7ffd93fffd99fffdd55fff915fff99dffffffffd915ffffffffdf1fffffffffdff5fffb35ffdd15",
  "ffdb9dffdd75fffffffffbbfffff66fffd7ffffc66fffcf6ffffeefffc4ffffe6ffffc46fffffffffe4eff",
  "fc47fffffffffdf6fffcd6fffd57fffd77g10/efffabf6ffffffff9af4ffcef4ff8bf4ffaaf4ff8efdffcb",
  "f4ffffffffdbfdff9ff5g14/8ff4ff9bfdff8af5ffffffffefffffab22ffddffffdc44ffdc44ff890fffa8",
  "00ff89ffff8800fffffffffafeff8c01ffaff0ff8f00ff9d35fffd11ff9931ffffffffaf2fffeb33ffff7f",
  "ffffffffef77ffeb33ffeffbffffffffea73g14/ee33ffeff3fffbbbffef33fffb73ffee33fffffffffbbg",
  "111/ab26fff9bfff988cffffffff89f4ffee44fff80dff8804ffffffff8a0cff8c05ff8ff4ff8b4cff8c04",
  "ffd915ff88f5g20/dfffffdf00ffcf44ffcf00ffff22ffcf09ffcff0g10/08ffcf01ffdff1ffff04ffcf00",
  "ffff11fffff1ffffffffef6fffab2aff9d3fff9800ffcc45ffc912ffa8ffff8809ff8c88ffffffffca0fff",
  "8c01ffaff2ff8b00ff8c41ff9911ffaa23ffffffffabafffef66ffbb3fffffffffdd5dff8d00ffffffff8f",
  "0fff8c00ffffffffaa18ff8ff3ff8ff2ff9911fffe2fff9911ff8821g14/af22ff9f3fff9f00ffcff4ffcf",
  "44ffaf24ff9f19ffaf00g14/8f21ff8ff0ffffffffaff0ff9f51ffaf23g14/"]

/-- Packed bitset 45 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask45 : Nat := sunMask% [
  "ebfeffd97ffff8f0ffffffffc940ffe840ffeb6fffc842ffffffffcb48ffcc4fffcff0g15/951ffc861fff",
  "fffffef6fffbb3bffdd7fff991fffff7fff9919fffd5dffffffff991dg14/bf3bff9ffbffdf5dff9d19ff9",
  "919g15/bbfffab22fffffffff9f1ffdd55ff8900ffa820ff880fffccf4ffffffff8a09ff8cffffdff6ff8f",
  "00ffffffff9911ffaa23ffffffffbb3fffab22ff993fff9a00ffdd55ffab22ffa800ff8889fff911ffffff",
  "ff8a08ffffffff8ff0ff9911ff8c00ffbb33ff9f31ffffffffef6fffabaeffdf7fffffffffce64ffffffff",
  "aa36ff9a2dg14/9b3dff8e25ff8ff4ffffffff8f24ffff75g14/ab2fffeff6ffdd7fffffffffcc44ffef66",
  "fffd55ffffffffcc44ffffffffce4cffcc45ffcff4ffcd64ffcc45ffff77ffcd77ffffffffef6ffffb22ff",
  "dd7fffd911ffffffffdb00ffebf2ffd919ffc900ffffffffcb08fffd01ffefffffff02ffcd00ffffffffc9",
  "f1ffffffffeb2fffef66ffddfffffc44ffcc44ffcd44ffec44ffcdffffecf5fffffffffe4cffcc45fffff4",
  "ffef66ffcc44ffdd55ffccf5g16/76ffff7ffffc44fffcf4fffd44fffc46fffcfdfffc45fffffffffe4cff",
  "fe67fffff6ffff66fffc44fffd55fffc65g10/6fffeb22ffdd7fffd800ffdddfffd911fff80fffc809ffc8",
  "01ffffffffdb1fffcc0fffcff0ffd900ffffffffd911ffc821ffffffffef6ffffb22ffbb3fff9800ffcc44",
  "ff8900ffa900ff8809ff8810ffffffff8a1fffae23ffbff3ffff02fffffffff911ff8821fffffffffb2g11",
  "2/b22fff93ffff9f1fffd55fff900fff911fffa0dfff80g10/afefffc01fffffffff9f0fffc00fff911fff",
  "825fffffffffb2ffffb22fff9fffff802fffc44fff901g15/b22fffffffffa08ffff0g10/999fffd00fff9",
  "1ffff821fffffffffb6ffffbf2ff9bffff9ff0fffcf4ff8ff0ffffffff88f9ffaaf2ffffffffaaf8ff8df1",
  "ff8ff0fff9f0ff8ff0ff99f1ff88f5ffffffffbbg112/aba2ff9bbfff9af0ffcef6ff8b92ffaa80ff8f89g",
  "14/8a88ff9f91ff8ff0ffcfc4fffe86ffdfdfff8aa9ffffffffabafffaf2affff7fffbf19ffff4fff8f88f",
  "faf08ffff0dff8f09ffffffff8f08ff8f09ffffffff9f0cff8f0cff9f99ff8f29ffffffffef6ffffb2fff9",
  "93fffb82fffcceffff92fffa82fff8f2fffa82g15/8c2fff8fffffcd6fffbe2fff993fffa8afffffffffbb",
  "3fffff77ffd93fffd99fffdd55fff915fff99dffffffffd915ffffffffdf1fffffffffdff5fffb35ffdd15",
  "ffdb9dffdd75fffffffffb3fffff66fffd7ffffc66fffcf6ffffeefffc4ffffe6ffffc46fffffffffe4eff",
  "fc47fffffffffdf6fffc56fffd57fffd77g10/efffabf6ffffffff9af4ffcef4ff8bf4ffaaf4ff8afdff8b",
  "f4ffffffff9bfdff9ff5g14/8ff4ff9bfdff8af5ffffffffefffffab22ffddffffdc44ffdc44ff890fffa8",
  "00ff89ffff8800fffffffffafeff8c01ffaff0ff8f00ff9d35fff911ff9931ffffffffaf2fffeb33ffff7f",
  "ffffffffef77ffeb33ffeffbffffffffea33g14/ee33ffeff3fffbbbffef33fffb33ffea33fffffffffb3g",
  "111/ab26fff9bfff988cffffffff89f4ffee44fff80dff8804ffffffff8a0cff8c05ff8ff4ff8b04ff8c04",
  "ff9915ff88f5g20/dfffffdf00ffcf44ffcf00ffff22ffcf09ffcff0g10/08ffcf01ffdff1ffff04ffcf00",
  "ffff11fffff1ffffffffef6fffab22ff993fff9800ffcc45ff8912ffa8ffff8809ff8888ffffffff8a0fff",
  "8c01ffaff2ff8b00ff8c01ff9911ffaa23ffffffffabafffef66ffbb3fffffffffdd55ff8900ffffffff8f",
  "0fff8800ffffffffaa18ff8ff3ff8ff2ff9911fffe2fff9911ff8821g14/af22ff9f3fff9f00ffcff4ffcf",
  "44ffaf24ff9f19ffaf00g14/8f21ff8ff0ffffffffaff0ff9f11ffaf23g14/"]

/-- Packed bitset 46 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask46 : Nat := sunMask% [
  "fffeffdf7ffffffaffffffffdf5fffef52ffef7fffff5affffffffcfdfffff5g23/57fffff3ffffffffeff",
  "ffffbg25/bg32/bffbg17/bg26/bffafffffffff9fbfffdffffabebfffdffffefeffffcfeg14/8cg10/cff",
  "affffffff9dffffaaebg130/7fffffffffeff7g11/effbf6g15/bfffffaf6g15/af66g20/afeffffffeffd",
  "d7fffffffffecc7ffff77fffd57fffffffffc4effffffffeeceffdc47ffffffffddf7ffecc7ffff77ffef7",
  "7ffffffffefeffffbfbffdf7g15/dbfbfffffffffbfbfffbdbg11/bg17/bffdf5bg22/7g21/efefffff7ff",
  "fef6g23/efffff7fffffffffefffffff7g40/cd6fffcfefffdf6fffeg11/cg11/edefffef7g11/6fffed6f",
  "ffddffffef7g125/afffb7fffdcc6ffecc6ffcd46ffe942ffeb6g15/dedfffee6g12/2fffffffffd57ffaa",
  "63g10/6g112/bfefff9fffffdf7ffffdffff9c2fffbf3ffffeffff8cg10/afefffcc3fffffffffdf2fffcc",
  "3fffdd7fffef7fffffffffbeffffbfafff9fffffce7fffceffffb73g16/6ag16/6g10/9fbfffff3fffd7ff",
  "ffe63g10/6fffffffffdfffffdff7fffcf7ffcff7g15/eg10/eeffffcdg11/df7ffeg11/eeg125/bfffffb",
  "fffffbfbfffff7g11/3fffffbg23/3g17/7g29/affff7g11/dg11/5affff7fffff7bffffffffeffeffcf5b",
  "ffffffffdffeffff7fff9fdfffff7g21/99ffffb9fffffdfffff97ffff97fffbffffff97g16/d7ffffffff",
  "fddg10/bdg17/b7g10/dfffff9g11/9f7g15/9g29/bf7g17/7fffffffffbg112/bffeg17/7ffcff6ffeff6",
  "ffeg17/dfffff9ff7g14/8ff6ffbfffffaff7ffffffffeffffffffeffffffffddcfffffceffdd5fffee66f",
  "ffffffffd5g15/dff7ffffffffdff6ffdd77fffd57fffff7ffffffffef6ffffbfbg20/eff3ffeffbffffff",
  "fffbfbg14/eff3fffffffffbfbfffff3fffff7fffff3fffffffffbg226/dfffffffdfffffceffefeeffff7",
  "fffef6ffffffeg10/cfffeg14/eg10/5g21/bbfaffbd7fff9cc2fffcc7ffeb5fffe8ffffeb6bfffccaffff",
  "ffffcacg15/cbf3ff8c43ff9d57ffaf63g17/eg20/8dceg15/cdeffffffffabdag14/dbfbffffffffdddff",
  "fabebg17/effbfffff9fd2fffff6ffcfd6fffff7fffffbffffdbg14/cff7g20/dfdfffag17/"]

/-- Packed bitset 47 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask47 : Nat := sunMask% [
  "fffeg11/eg14/effeffeffffffffaffffffffcg113/bg47/bffbfffffffff9fbfffdg11/dffffeg23/8g14",
  "/affffffff9dffffeg143/eg35/bfffffag17/effeg20/affffffffeg14/eg26/eg14/dg17/eg11/eg11/e",
  "g42/bfbfffbdbg35/bg58/eg23/eg15/eg254/ag26/ebcaffebeg15/dedfffefeg12/bfffffffffdffffef",
  "eg232/bfefffffffffeeffffeg42/eg10/bg46/dffffffcg23/eg10/eeffffddg16/eg144/bfffffbfbg23",
  "/bg23/bg47/ag29/ag11/bg14/cffbg165/9g29/9g29/bg145/eg29/eg47/eg135/bfbg39/bfbg27/bfbff",
  "fffbg278/effffffffeg10/cg18/eg33/bg10/9ceffffcefffffffffe8ffffffeffffceeffffffffcaeg15",
  "/cbffff8cffff9dffffefeg18/eg39/cfeg10/dg15/dffbffffffffdfffffefeg27/9fdbfffffeg17/bfff",
  "fdg15/cg23/dg23/"]

/-- Packed bitset 48 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask48 : Nat := sunMask% [
  "ffffffdg31/7g15/dg116/bg17/bg26/bffag15/dg11/dffffffeg22/eg22/9fffffffeg144/7g32/bg23/",
  "aff6g20/affffffffeffdf7fffffffffefc7g22/4eg10/eeffffdfffffffffdfffffeff7fffff7ffef7fff",
  "ffffffeg11/df7g30/bffffdbg11/bg23/bg22/7g35/6g23/eg64/cf6fffcfefffffffffeg11/cg11/efef",
  "ffef7g17/6g137/affff7fffdcc6fffcc6fffffffffd4effff6g15/deffffffeg23/57ffff6g143/dg12/7",
  "ffffeffffccg12/efffcf3fffffffffdfffffdf3ffffd7g23/efffffffffeeffffeg24/eg17/eg51/dffff",
  "fdff7fffcf7g21/eg34/eg152/bfffff7g11/7fffffbg23/3g47/ag28/7effff7g18/efffffbg28/7g27/b",
  "g59/dg48/dg29/dg175/eg17/7g11/6g47/6g29/effffffffdfcfffffceg21/d5g27/dfffffddf7ffff5g1",
  "5/ef7ffffffbg41/bg17/7g17/3fffff7g242/dg13/deg10/7fffeffffffffeg10/dg29/dg34/dfffffdg1",
  "1/dg11/dg35/dg31/eg39/cfeffffffffefdg27/dfdfffeg20/effffffffdffafffffeg17/bg44/dfffffe",
  "g17/"]

/-- Packed bitset 49 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask49 : Nat := sunMask% [
  "ffffffdffffffff7g16/dfffff7g27/dg19/dfffdg17/bffbffdg20/bg35/bfffffbffdfffffdffbg26/af",
  "aag15/dg10/ecefffefeffffefeffffffffbfbbffffffffdffeffdfbfffffffff9fffffefefffffffffbfb",
  "ffffffbg11/3ffffffffbff3ffffffffbffbfffff3g23/bffffffffbfffffbffbg20/afffffdg11/cff6g3",
  "2/9ffffffff7ffdg11/8ffeg20/affffffffeffff7g11/d7g22/4g11/eeffffcfffdfffffdfffffeffffff",
  "f77g14/ef6fffffeeffff7g24/7g20/efeefffff7ffeg13/efffffffffcg13/6ffffffeg11/effff6eg10/",
  "6fffeg19/eeg20/ef7g30/efffffffffcf7fffcfefffff7fffcg13/7fffffffffefefffefffffffeffffff",
  "fffefffffff7g23/bffff7fffdfdfffffffffdf73ffff5fffff3g23/9ffffffbffff9g29/7g222/efffdff",
  "fffdf7ffff57ffff73ffff77ffffeffffc0g12/efffcf3fffffffffdg12/53ffff3g11/3fffffaefffffff",
  "ffee7fffe7fffff3g17/67g16/bg18/effff7fffff6g11/effffffeffdfffffdff7fffcf6g21/ef7g17/7f",
  "fdg11/effeffffffffdg128/bg11/bfffff7g10/d7ffffbbg23/3fffffbg10/dfffffdg23/aag16/6fffff",
  "bbffff6fffff2g17/eeffffag11/3fffaf6eg10/7fffffffffef6g15/bfffffdg53/dg11/9g29/df7fffdf",
  "dfffffdfffff37ffffdg11/97ffffffffdfbg17/bfffdf5g11/7g11/bg11/7g12/6g16/6fffffceg10/cef",
  "fffd7g16/deffff5fffff7g18/eg14/dff6ffdff7fffff7ffbffffffff6ffffffffdg26/effbfffff9g19/",
  "eeffffffffdccefffec6g21/dd7g26/dfdffffdffffffdfffdg11/efefffefbbffff7g17/37ffeg14/3g15",
  "/efbffeffbffffbfffff7bffff73ffff7g11/bg111/bg11/9g14/7fffff7g20/9ffffffff7g14/dg11/dg2",
  "3/dfffffffdeffff5eg10/7fffef7ffffffeg10/deffffdfffdfffffffdg11/5g23/bbffff3ffffdd3fffd",
  "dfffff3ffffdfffffffbfffd9bg10/9g12/bffff3ffffd5fffff13ffff3g11/bfffefeeg20/bfbg16/ccef",
  "fffffffeedg12/bffdf9fffffffffdfdfff8g17/efeaffffffffdfebffcffeg22/eg18/bffdg17/dffbffe",
  "feg15/"]

/-- Packed bitset 50 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask50 : Nat := sunMask% [
  "ffffffdg25/dg53/dfffdg23/dg56/bffffffffdfffffdffbg26/bfaag27/dffffffeg35/bfffffffff9ff",
  "fffefeg18/bg32/bffbfffffbg32/bfffffbg29/dg14/7g32/9g23/8ffeg20/affffffffeffff7g11/d7g2",
  "2/4g11/eeffffcfffffffffdfffffefffffff77g14/efffffffeeffff7g45/effefffff7g16/efffffffff",
  "eg13/7g18/effffeeg10/6g23/eeg63/cfffffffefffffffffcg23/efefffeg49/bffff7fffdg19/7fffff",
  "bg23/bg41/7g222/eg34/effffe8g12/efffcf3fffffffffdg13/7g16/bfffffag10/efffffeg24/eg36/e",
  "g10/eg21/dfffffdff7fffcf6g21/eg34/effeg149/bfffff7g16/bbg23/3g46/bag28/7fffff3g18/efff",
  "fbg11/3fffff7g11/7fffffffffeg17/bg59/dg362/effffffffdcfefffefeg50/dffffffdg22/efffffff",
  "bbg41/bg17/bg10/bfffff7bfffff7ffff7g11/bg225/dg14/eg10/7fffef7ffffffeg11/eg52/bfffffbf",
  "fffddffffdg11/dg12/9g11/9g17/bffffddfffffdfffffbg11/bfffffeeg39/eceffffffffeedg15/dfdg",
  "11/dfff9g19/eeffffffffdffbfffffeg22/eg39/dfffffefeg15/"]

/-- Packed bitset 51 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask51 : Nat := sunMask% [
  "g32/dg33/dg47/dg56/bfffffbffdg37/bbg27/effffffeg17/bbg11/effffbg29/bffffffbg32/bffbfff",
  "ffbg23/bffffffffbfffffbffbg26/dg11/dg35/9g11/dg11/8g32/eg16/dg23/dg11/eeg14/dg31/effff",
  "feeg53/effffffffeg37/effffffeg11/effffeeg14/eg19/eeg53/eg17/eg35/eg11/eg76/bg23/bfffff",
  "fbg261/dg30/efffff9g28/dg30/bfffffag10/efffffeg24/eg59/effffffeffdg12/efeg44/dg11/eg14",
  "0/bg11/bg22/bbg29/bg41/eg53/eg20/eg41/bfffffdg53/dg41/dg13/dg23/9fffffffffdfbg17/bfffd",
  "g25/bg24/eg34/ceffffdg156/efffffffffefffffefeg50/dg37/bbg26/eg14/bg17/bffefffffffbg12/",
  "bg16/bg240/eg14/effffffffeg11/effffffffdg56/bg40/bg22/dg72/cg10/eg13/bffdf9g36/eg14/cf",
  "feg22/eg21/dg17/dg23/"]

/-- Packed bitset 52 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask52 : Nat := sunMask% [
  "f2fb2700fb0204ff4128fff400f3f664f34008fb0100fbffffffff00fff045f300g12/8ff30088ff8c04fb",
  "00a2f36362ff22f7ff37d55f55115f553b7ff7ffffff715fd5195f17115ff5g10/15377f3fffffff11ff15",
  "ffffff91df95ffffff737f777f7f77227ba6004a00004f413973f500c28260c754cccfccccdafag12/0463",
  "00ffffff2ff22280f20800c60024c20032626f2f6f23g114/2f7a32ffef73ffffff2ff2b2ffffff3f73f3g",
  "12/bfffbbaffbbaffffff6ff676fff2362f663fafefbb2f6f72afefbag114/226a32824f55ffffff02fa82",
  "ffffff1a4bf2024af0ffffff264e00g12/4afa0093fa24024ff0064a48aaefea226ffa267a2f044a04f55f",
  "552f62f445c286644e440c420c2e6bffffffff04460c155315fffffff4f20695f315046f040556042e6f66",
  "2f6f26227a26204a80204f412872f520c282604340395331204ff0ffffff206e1f26f722ffffff20f2f4a0",
  "f604a9ce882042082262f23f7f332f7a26085e000f4f413973f501c382604240ffffff444ef4g12/2c4f0f",
  "ffffff04f62080f283004f02004201ffffff226f32737bf7627a62ffffff3973f704c2e6604240084f68g1",
  "2/104f40044344ffffff20f24884f24140464104c2c0afeaea226fe2ffff260ffff0cfff4dfffff6ffff82",
  "6fff400fff000ffff0ffffff0fff000fff00ffffff0fff008fff008fffcc0ffff83fff632fff22ffffffbf",
  "fbbbffffffbffbffaffaaaefebfeefeeefafeaffffffffafeeaaafebaaffffffeffefeaffaaaafefaaaffb",
  "aaafeaeaafefaa227a2600caf0004f41686af400c2c2e042c0ffffff1f5bf1ffffff004600244312ffffff",
  "00f2f8b7f33f64464400422022627222ef63667f2f444a0f446ffffc72ff4fc28f6442ff5d53ff444affff",
  "ffff44470fdddfbfffffff44f20fe4f20fcfce8f66f22f66726f7f7f3f32fe26396e0430ef45f866f470e6",
  "97706f5639f604706ef4ffffff30661c3667afffffff30f624b0f60530660fb8ee8c32666636ef26ff7f66",
  "f8fa40f24f41ff62f6fcfecff44a40f842f0f04ff0fffffff9ff51f66362fffffff0f240f0ff40f04f40f4",
  "4644f262f2faefea227a2f407a0088ffc9fcfefcffffff607242fa7600337bf3g12/067300ffffff00f200",
  "80f20008770000f20066766eg114/267a2f445e64805f6f2972ff00d2aag12/415af0ffffff025f24267f6",
  "2ffffff22f22288fba808562f035f20a2726a22ff326e7e676e6e675cfff56ef6f54ccec76c46454c4665c",
  "d4ef5ffffffcccecd4c4745ffffff4cf645ecf6c56c46655d57556ee6676e6f6f237a26ffffff006f41286",
  "2f540c282e9fac84cff44004af0ffffff804604044300g12/80f220004e0f80c20f2262626f6f66aafabe8",
  "8ca8888cfd9ffffff88fe8af9dbd9ffffff99dbf9ffffff88ce888ccb88ffffff88fba899fbb9c8ce88f8c",
  "a88eefaeaafefaa227a3f2a4eff226ff13f62f46fc2a2e242e22e5220a2fff0ffffff324620264720fffff",
  "f2af220f2f22022f62422522022e3f2a27f22bfff375f5f111f5f513f7ff51fdfb37f5f519fdf991f5ff1f",
  "fffffff5f115fff11ffffff1fff11bffff13f5f11ffff993f7f733f7f33227ff6aaefaeaaefeb3b7fff22e",
  "fa2626f622a6f2a226ff2ffffff226f2g14/6ff22a2ffa2226fa233ff3faafffa266f22ffffff45ce44555",
  "f556c66f4e6e6ef6446c66e6666444ef6ffffffccfeccfc5745ffffffc4f644f5ff55444645ffffff666e6",
  "6666f66227a27004ec1044f49386af526ffa3685a49f84b03004af1ffffff004e01g12/00fb8980fa11094",
  "e01006a212a6a63226f2fe27a66c04a00g12/c0c282e446f4ff5200c0faf0ffffffcf4600c44300ffffffc",
  "0f200ffffffe2e623c06a40ef7a62f6ff6f7f7fffffffff1f5f513ff2f40fc2827f4350ff53310f4af0fff",
  "fff0f4f006f474g10/2228ff2f20f4f000f46002ff6662f6f62"]

/-- Packed bitset 53 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask53 : Nat := sunMask% [
  "f2fb2700fb0000ff4128fff400f3f260f34008f30100fbffffffff00fff004f300g12/8ff30088ff8800f3",
  "0022f36322ff2233ff37555f55115f553b7ff7ffffff715f55195f15115ff5g10/15377f3fffffff11ff15",
  "ffffff115f15ffffff337f77777f77227b26004a00004f413973f500c282604350cccfcc88caf8g12/0443",
  "00ffffff2ff22280f20000460000420022626f2f6f23g114/2f6a32ff6f73ffffff2fe2b2ffffff3f73f3g",
  "12/bfffbbafebbaffffff6ff676fff2322f663fafefbb2f6f72afefbag114/226a32024f51ffffff02fa82",
  "ffffff0a4bf0024af0ffffff024e00g12/02fa0082fa00024ff0024a00aaefea226ff2267a2f044a04f55f",
  "552f62f404c2866442440c4204266bffffffff044604155315fffffff4f20495f315044f04044204266f66",
  "2f6f26227a26204a00204f412862f520c282604340395311204ff0ffffff20461f26f322ffffff20f2f0a0",
  "f200a8ce882042002262f23f7f332f7a26004a000f4f413973f500c382604240ffffff444ef4g12/044f0f",
  "ffffff00f20080f201004f00004201ffffff226f32337bf7226a62ffffff3973f500c2c2604240084f40g1",
  "2/004f40044340ffffff00f24080f241004641004240afeaea226f62ffff260ffff04fff45fffff4ffff82",
  "6fff400fff000ffff0ffffff0fff000fff00ffffff0fff008fff008fff880ffff02fff632fff22ffffffbf",
  "fbbbffffffbffbffafeaaaefebfaefeeefafeaffffffffafeeaaafebaaffffffeffefeaffaaaafefaaaffb",
  "aaafeaeaafefaa227a26004af0004f412862f400c282604240ffffff1f5bf1ffffff004600044310ffffff",
  "00f2f0b3f33f444644004200226272226f23667f2f444a0f444ffffc62ff4fc28f6442ff5d53ff444affff",
  "ffff44470fdddf9fffffff44f20fc4f20fcfce8f66f22f66726f777f3f32fe26306e04306f45f866f430e6",
  "97706f5438f604306ef4ffffff30661436672fffffff30f604b0f60530660fb8ee8c326666326f26ff7b66",
  "f0fa40f04f41ff62f4fcfecff04240f842f0f04ff0fffffff1ff51f66362fffffff0f240f0ff40f04f40f4",
  "4644f262f2faefea227a2f007a0088ffc9fcfefcffffff607240f87200337bf3g12/047300ffffff00f200",
  "80f20000770000f200667666g114/227a2f445e64005f6f2872ff00d2a2g12/005af0ffffff005f20267f2",
  "2ffffff22f22288fba800562f005f20227262227f326e7e676e6e674cfff56cf6f54cc6c76c46454c46454",
  "c4ef5ffffffcccecd4c4745ffffff4cf645ccf6454c46455d57556e66676e6f6f227a26ffffff004f41286",
  "2f500c282e8fac84cff44004af0ffffff004600044300g12/80f20000460f00420f2262626f6f66aafabe8",
  "8ca8888cfd9ffffff88fa8af9dbd9ffffff99dbf9ffffff88ce888ccb88ffffff88fb8899fb9988ce88f8c",
  "a88aafaeaafefaa227a3f224aff224ff12f62f42fc2a26242602a422022fff0ffffff224620264320fffff",
  "f22f220f2f22022f6202242202263f2227f223f7f371f5f111f5f513f7ff51fdf937f5f519fdf991f5ff1f",
  "fffffff5f111fff11ffffff1fff119ffff11f5f11ffdf993f7f733f7f33227ff6aaefaaaaefeb3b7fff22e",
  "fa2626f622a6f22226ff2ffffff226f2g14/2ff22a2ff22226f2233ff3faafffa226f22ffffff444e44555",
  "f556c66f466e6e76446446e6666444ef4ffffffccfeccf44745ffffff44f644f5ff55444645ffffff66666",
  "6666f66227a27004a01004f41286af522efa3604a41f84b01004af1ffffff004e01g12/00fb0180fa11004",
  "e01004a01226a63226f2fe27a26c04a00g12/c0c282e446f4ff4200c0faf0ffffffcf4600c44300ffffffc",
  "0f200ffffffe26623c04200ef7262f6ff6f7f7fffffffff1f5f512ff2f40fc2826f4350ff53110f4af0fff",
  "fff0f4f004f474g10/2228ff2f00f4f000f42002ff2622f6f22"]

/-- Packed bitset 54 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask54 : Nat := sunMask% [
  "f7ffeffeffff66fff76efffff6f7f667f766g18/effffeefffeg16/7f6ffffefe6ff66efffef66ff66f7ff",
  "77fd5fdfffffff7g11/757ff57f5ff7ffdffdg11/dff7f7g20/dffddfffffff77fffff7f7g14/7ff7ffff7",
  "ffd7f7fff7f77g25/dg18/7f77ffff77ffff77g137/7fffffff7ffefeg30/effffeg15/efefff67feg149/",
  "5fffd7ffffff7f7ffffffffdg30/d7fff5f7fff5d7ffddffffff77ffff7f7f6ffc5ffff7ff756f7ffffddf",
  "c6655f64fd5f4cg12/efffefffff5dg24/c5ff44ffffff6fff76fffe6efcdefff7df45fffffffef6e6ffdf",
  "64ffd7f5fffffeg16/7g14/6f6cffdfecdfffffff7fff7g121/e7effffffff7f7fff5fdeffffdeff7f5g15",
  "/dg23/c6fefff7feff4ffefffffffff77g150/eeffffeffffffffeffefeeffffeg22/efefffefeffeffeff",
  "fee76fef6fefeff66fff5ffffff55f7f7e5fffcg18/ddfffcfffffeg13/7f7fffff7f5ffffff7ffff7g10/",
  "effcdeff46fffffeffff5ff6cff5f6g20/cfffefdfdg15/eff6fffffecfefffef67f67f7fff7f76feefff7",
  "fef7fffeffefeff76fefff77fff7ffeeg16/eff7f7feg14/6feffffffeffefeeff7fffff6ffeffffffffcf",
  "eeff7ff45fffefffffffff57f75ff7g23/7g16/6ff74f5ff45f4fe64f77ff7feffeef77g35/7f77g174/76",
  "7e7fffffffceff6f6d7fff54d6g16/dffdffffffdfffed7f7f6g13/ceffedfff76fffffffe7776ffffff77",
  "e7ff7ffffff5ffff56ef7ff7effe7eddffd7fd775ffdffdg30/eef7c7fff7675df7576ff7676f7f6ffffee",
  "g11/7fff76ff5fdecffffeefffffcfffdg12/eef5f5g15/dff66ffffecfdffecffffeeg116/6fefffefeff",
  "f6fffd7ffeff7fffeeeffeee7fffecfffffdfffffffffeec7fffedg13/6feecf7ffed6fffec67fffff7fff",
  "eg120/efffff7fffff7fffefef7f667fffeg13/eg27/e6ffffe77g11/6f7f66ffffffffde6fffdf5fef76f",
  "ffffeef6f56ef7ffeefffdeffffffffeffeefff5f5g17/5ffff64g10/e6f6f7f6g217/7f7fffffffffdfdf",
  "dfffffff5fffcf7fff7g25/eg27/6fffff6f6fff6fefffff"]

/-- Packed bitset 55 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask55 : Nat := sunMask% [
  "f7fffffeffff7ffff77g45/eg18/6fffffffefffeffffeg45/5g23/7f7g32/77g25/7g43/dg18/7ff7ffff",
  "f7g143/7g48/eg15/efefff67g165/7g39/d7fffffffffdffffddg12/7ffffffeg33/eg49/dfffeg246/7g",
  "19/dg15/dg23/d6fefff7g169/eeffffeg19/eg42/77fff7g11/5g36/ddfffefffffeg13/7f7fffffffdff",
  "ffff7ffff7g13/efeff5efffffeg34/dfffefdfdg18/6fffffecfffffeg14/eg10/7ffffffeg40/7f7g16/",
  "6g11/eg23/efefffffff5fffeg57/6fff7ffff6ffefef5f7g11/7g36/7ff7g186/deff6g30/dffffffdfff",
  "edffffeg13/deffedfff76ffffffff7776fffffff7eg10/5ffff57ef7g16/d775ffdffdg31/ef7c7fff7ff",
  "5ff7df7ff767g26/76g35/eff5fdg24/effdffeg123/7fefffffeg11/eg35/eg21/7feg15/7g136/7g63/e",
  "6ffffef7g341/7g87/6fffffeg13/"]

/-- Packed bitset 56 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask56 : Nat := sunMask% [
  "f7fffffeffff76fff77ffffffff7f6g29/effffeg16/7f7ffffeffefffeffffeff6fff6f7fff7fd5g29/5f",
  "f7g22/7g20/dfffdfffffff77fffffff7g61/dg182/efeg30/effffeg15/efefffeg152/7ffff7ffffffff",
  "7g40/7fff7f7fffff7g16/7ffffffc5ffff7fff7g10/e6g11/eg12/efffeg32/7ff66ffffff6ffff6g223/",
  "eg10/7fffff7ffeffffffff7fdg15/dg30/7g169/efffffeg14/effffeg28/efffffffeffffe77fff7ffff",
  "ff76fff5fffffff7f7g26/ddfffcfffffeg13/7fffffffff5ffffff7ffff7g13/edfff46fffffeffff7ff6",
  "eg25/efffefdfdg15/effefffffecg13/7fff7f76ffffff7fff7ffffffeffff76g34/7f7g16/6g11/effff",
  "f7g17/cffeffffff5fffeg57/6ff75f5ff47fefff7fffffffeffeg39/7ff7g186/ceg11/6f6g19/dffffff",
  "dfffedffffeg13/ceffedffffefffffffe7f76ffffff7g129/7fffffeg29/effff5g24/eg129/7g11/7g65",
  "/7g17/7fffff7g124/efffff7fffff7fffefffffff7g45/e6fffff7g12/6fff6eg14/df5ffffefffffeeg1",
  "5/deg12/efff5f5g22/64g11/6f6fff6g217/7g23/7fffeg31/eg27/6fffff6f6fffefefffff"]

/-- Packed bitset 57 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask57 : Nat := sunMask% [
  "g12/eg41/effffeefffeg29/eeefffeg14/ddfdg27/dg129/dg182/efeg30/effffeg15/efeffffffeg237",
  "/effcdfffffffffefffffffffeefffffffddg15/efffeg31/efffeeg19/dg30/dffdg201/eg10/dg15/dg2",
  "3/cffefffffeffeg240/efefffeg40/dffffcfffffeg46/effedeffcefffffeffffffffeg29/efdfdg15/e",
  "ffefffffeefefffefeffeg199/cffffefffffeg241/ceffefedfffffefeg26/dfffedffffeg23/efffffff",
  "efffeg118/eeg22/eeg59/eg10/eeg156/dg23/dg17/dffffffefffffeg131/eg15/eg25/eg62/eefffdfd",
  "g10/eeg35/dg22/eeg11/eg235/dfdfdg11/eg31/eg27/efffffefeg11/"]

/-- Packed bitset 58 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask58 : Nat := sunMask% [
  "g12/7ffff7g108/7g19/5g25/7g32/77g69/dg27/7g143/7g237/7g46/7g26/7g11/75g19/d5f5dg22/5dg",
  "28/77g16/7g34/7f5g22/7g32/7fff7g132/7f7g17/5g46/7g255/5g69/7ffffffff7ffff7g18/5g47/dfd",
  "g57/7g47/7f7g34/7g27/5g83/7g44/7ff7g186/dffffffd7g66/77ffffffff7777fffffff7ffff7ffffff",
  "5ffff57ff7g16/d775g40/dffff7fffff77g29/7g23/dg21/dg170/dg23/dg23/dg24/7g143/7g71/7g31/",
  "dfffff7g41/5fdg17/dg241/7g13/dg73/7fffff7f7fff7fffffff"]

/-- Packed bitset 59 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask59 : Nat := sunMask% [
  "ffffbffffbf7ffff7f2fffffaffbf66ff77c2ffbf3fffbffffffff8ffffa4ff3f0g15/7f5ffffbdfffbb2b",
  "ffbfb6fff76f7ff37fdffd5ffffffbbg10/75fff53ffff7f1fffdg10/bd37g10/35ff15ffffffb9ff9dfff",
  "fff73g10/bffbbffcfffff8fffff9fbff88fafffdffffedffffccfeg14/8ffbffffffffaffabbddffffaaf",
  "ebfeefbbbfffag124/7b73g12/6ff6f6g24/bfffbbaffbfaffffff6ff676fff676effeffefeffbff6f72ff",
  "fffbg115/b7b73g12/53fbd3ffffff7bdbfb53dbf1ffffffffdf99g12/5bff1fffff77537fffff7ffbfbff",
  "fbf37ffbf6ff7ffc6ffff5ff7fefeffffdcff6e54f76ffeffeeeg11/dcffef57ff7g10/76fdff77ffffffe",
  "ffff6ef6f7eg13/d7ffdf5df5ffdfffff5f7df7f5f5d7d5ffd777g10/dffdf77f7ffffffff77f7fdfdf77f",
  "fdffddg129/bf7fa7bf3ffffff3bf3ff4fceff7042ff294ffag12/ddcffe0543f6ffffff31f3facff6fff0",
  "66f36ee3faafeafa666ff2fffff7fffffbffff7g12/37fff733fffff3ffff3ffffffbfffbf3g15/73ffff7",
  "fbg10/b3ffff3ffff33fffffffffbfbffffffbfffffaffafaffebfeefefffafeaffffffffafeefaafebfaf",
  "fffffeffefeffffffafffbfeffbffafeafaafefba76fef6f8fbf174efff78efffb3f3f3f06ff0ffffff3f7",
  "bf3ffffffddeffc3c63f2ffffff39f2f8fff7ff7467f57f73f33b73f3ffffff76ff3ffeefff44effffcf2f",
  "f4fe2dfecfaffffffff77fbffffffffefffffdddfffffffffe5f21feffe7fdfef9fefffbf67f67f7fff7f3",
  "6fff6f96ff530effff8efff70eff7f26ff6f9fff4786ff4ffffffb9fffc766fffffffff35fff5fcfff5306",
  "ffffaeffeb36ff636efffffff76f8fb71f2fffffff2fffffffff57b51ffebf8f17ff3g13/6f3f2g13/cff7",
  "4f46f57fee7ffffeafafaeffafffa3fffff558fffdg13/7f7a52ff7ff03f7bf3g12/0f7bf0ffffff4ffe5c",
  "effff64fff55effbbag121/7fa7ffcff7580g10/20f2fag12/41fff0ffffff8fffbc26fff6ffffff23f232",
  "ccfffc88ffbfffffffa7f27a66fff6g108/bffabfffffff2fff7ffff7ff6ff6dfeffeffeffffffffbg14/2",
  "g17/eff67f3fff9feff3bf2ff27f6fff7g110/3fbfffbfffff7ffff7ff3ff6ff3f6eff7f66ffbf6e3fff5f",
  "ffffffbfffe67f7f5fffffffbf3f5fff7f463f7ff6ff3f663fff6f3fff6fffff7ff7fd51fdfdf3fffff1fd",
  "ff37f5fdfffffff1f5g11/df997ffff1g18/3f7fb1g12/3f7fbb76fff6fbefffaaefff3bffff23eff2666f",
  "7a2b6ffa226fffffffffabefbg14/7fff3fefff6f26ff3g12/2e6f3ag11/5ffdf5ffff7ffefeeff6f66f66",
  "ffff64ffef6g10/dfff77g11/674ffff754f6655ffffffff6f76ef6f763aff3ffcfff10cff7f38ffff6eff",
  "f768ff7bf9fff308fff9fffffff9ffb9g12/09ffb9ccff7709ff3fffffff2bff73g13/9fbd9g12/d9dbdbf",
  "ddffdffffffddfffdffffffffdf99g13/bfbbbfffffffbffbbfbfbfbfffbfbffffff7g11/1fdf5fbff2ff0",
  "ff6df7ff75fffffffff5ag14/6ff7g20/1f7f1fff7fbf7ff7ff2f7f7f"]

/-- Packed bitset 60 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask60 : Nat := sunMask% [
  "ffffbffffbf7ffff7f2fffffaffbf66ff77c2ffbf3fffbffffffff8ffffa4ff3f0g15/7f5ffffbdfffbb2b",
  "ffbfb6fff76f7ff37fdffd5ffffff3bg10/75fff53ffff7f1fffdg10/bd37g10/35ff15ffffffb9ff9dfff",
  "fff73g10/bffbbffcfffff8fffff9fbff88fafffdffffedffffccfeg14/8ffbffffffffaffabbddffffaaf",
  "ebfeefbbbfffag124/7b73g12/6ff6f6g24/bfffbbaffbfaffffff6ff676fff676effeffefeffbff6f72ff",
  "fffbg115/b7b73g12/53fbd3ffffff7bdbfb53dbf1ffffffffdf99g12/5bff1fffff77537fffff7ffbfbff",
  "fbf37ffbf6ff7ffc6ffff5ff7fefeffffdcff6e54f76ffeffeeeg11/dcffef57ff7g10/76fdff77ffffffe",
  "ffff6ef6f7eg13/d7ffd75df5f7dfffff5f7df7f5f5d7d5ffd777g10/dffdf77f7ffffffff77f7fdfdf77f",
  "fdffddg129/bf7fa7bf3ffffff3bf3ff4fceff7042ff294ffag12/ddcffe0543f6ffffff31f3facff6fff0",
  "66f36ee3faafeafa666ff2fffff7fffffbffff7g12/37fff733fffff3ffff3ffffffbfffbf3g15/73ffff7",
  "fbg10/b3ffff3ffff33fffffffffbfbffffffbfffffaffafaffebfeefefffafeaffffffffafeefaafebfaf",
  "fffffeffefeffffffafffbfeffbffafeafaafefba76fef6f8fbf174efff78efffb3f3f3f06ff0ffffff3f7",
  "bf3ffffffddeffc3c63f2ffffff39f2f8fff7ff7467f57f73f33b73f3ffffff76ff3ffeefff44effffcf2f",
  "f4fe2dfecfaffffffff77fbffffffffefffffdddfffffffffe5f21feffe7fdfef9fefffbf67f67f7fff7f3",
  "6fff6f96ff530effff8efff70eff7f26ff6f9fff4786ff4ffffffb9fffc766fffffffff35fff5fcfff5306",
  "ffffaeffeb36ff636efffffff76f8fb71f2fffffff2fffffffff57b51ffebf8f17ff3g13/6f3f2g13/cff7",
  "4f46f57fee7ffffeafafaeffafffa3fffff558fffdg13/7f7a52ff7ff03f7bf3g12/0f7bf0ffffff4ffe5c",
  "effff64fff55effbbag121/7fa7ffcff7580g10/20f2fag12/41fff0ffffff8fffbc26fff6ffffff23f232",
  "ccfffc88ffbfffffffa7f27a66fff6g108/bffabfffffff2fff7ffff7ff6ff6dfeffeffeffffffffbg14/2",
  "g17/eff67f3fff9feff3bf2ff27f6fff7g109/73fbfffbfffff7ffff7ff3ff6ff3f6eff7f66ffbf6e3fff5",
  "fffffffbfffe67f7f5fffffffbf3f5fff7f463f7ff6ff3f663fff6f3fff6fffff7ff7fd51fdfdf3fffff1f",
  "dff37f5fdfffffff1f5g11/df997ffff1g18/3f7fb1g12/3f7fbb76fff6fbefffaaefff3bffff23eff2666",
  "f7a2b6ffa226fffffffffabefbg14/7fff3fefff6f26ff3g12/2e6f3ag11/5ffdf5f7ff7ffefeeff6f66f6",
  "6ffff64ffef6g10/dfff77g11/674ffff754f6655ffffffff6f76ef6f763aff3ffcfff10cff7f38ffff6ef",
  "ff768ff7bf9fff308fff9fffffff9ffb9g12/09ffb9ccff7709ff3fffffff2bff73g13/9fbd9g12/d9dbdb",
  "fddffdffffffddfffdffffffffdf99g13/bfbbbfffffffbffbbfbfbfbfffbfbffffff7g11/1fdf5fbff2ff",
  "0ff6df7ff75fffffffff5ag14/6ff7g20/1f7f1fff7fbf7ff7ff2f7f7f"]

/-- Packed bitset 61 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask61 : Nat := sunMask% [
  "g29/eg29/efffffeg29/eg11/eg59/dg16/dg12/dg25/cfffffefffffdffffdcfefffdfffffdfffffffeg1",
  "4/cg23/eefeffeg152/efeg30/effffeg15/efeeffeffeg10/eg138/dfffdg15/dg39/dg30/cg17/ddffeg",
  "11/eg13/dfffeg30/effffeg235/eg16/dfdeffffdefffdg16/ddffffcfdg22/cg184/effefeeffffeffff",
  "ffeg11/efffffeg11/effffefefefefffffffeg17/dfffdg18/ddfffcfffffeg23/dg19/efffffeffffcef",
  "ffffeffffdffffffdfeg20/efffffdfdfffffffffefffdfeffeffffffffefffffeffefffffffffeg17/cff",
  "fffcg11/dg41/eg11/eg23/cfffffefffffffefffffffffdffddg43/efffcfcffdffeg11/efffeg12/cg28",
  "/eg18/cffffeffffffcg11/eg10/eg123/effffffffcg12/cfefeg17/cffffffcffffceffffeffffffefff",
  "ffcefffcccg10/eg146/edffffeg54/dg247/dg11/dfdfffffdfdfffffffffdg14/dg29/dg140/dfdg10/e",
  "g17/efeg36/cffeddg11/efffffffefffffeffffdefffffcfffffefffffdfffffdfffffffffdfffffffdff",
  "fdg12/efffffcfffffcdg10/eg147/dg15/dg43/dg13/efffff"]

/-- Packed bitset 62 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask62 : Nat := sunMask% [
  "g36/effbfffffbffffffffcffffffffbg29/bffffffffeg23/bbg40/bg47/bffbfffffffff8fffff9ffff9",
  "8fbfffdffffedfffffcfeg14/8g14/affffffffaaffffeffbg176/bfffffaffbg17/effeg138/bg16/dbfb",
  "fffffffffbfbfffbdbg26/dbg10/dbg17/bg34/efefffffeffffeg12/eg33/eg240/eg10/bbfbffdfcefff",
  "bcaffe9eg15/ddefffefeg10/9fbfffffffff8fffffeebg10/eg222/efffffffffceffffaeffffbfbg27/d",
  "ffffffebfffffffffdfafffffffffcfffffffbg21/effffdcfffffcfaffdffag17/bffffffffefffffddg1",
  "1/dfaffeffeg141/8fffffafffffffafffffffffdffffffebg23/bg15/cfffffcfffffeeg10/efffffffag",
  "29/ag11/bg14/8ffbg20/effffffffbg125/bfffdfffffdg11/dg17/9g10/bfffffbg12/bfbfffffffffbg",
  "133/eg23/efffffeg183/bfbfffbg13/bfffffbg15/bg29/bfbfffffffffbfffffffbg26/9fffffbfffff9",
  "fdg17/dg57/bg127/dg11/eeg17/eg29/effffffffeg30/cffff9cffffb8fffffeffffe8fffffdfffffcg1",
  "1/9g16/c9ffffccffff89g142/bffffffffaffbffeg16/deg62/"]

/-- Packed bitset 63 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask63 : Nat := sunMask% [
  "g30/eg23/eg71/bbg16/bg23/bg23/bg23/bffbg15/9ffffcffffffdfffffdfffffcfeg14/8g11/bffbfff",
  "fffffbbffffeefbg182/bffbg17/eg141/bg16/dbfbfffffffffbfbffffdg81/eg11/eg12/eg46/eg24/dg",
  "11/dg17/dg47/dg137/bg10/bfffffcfdffff9dfffb9dg15/dfffffag24/9ffffeg240/bfffffefffffbff",
  "fffbfbg33/eg11/bfbg44/dffffffcffffeg29/effffffdg11/dffffefffffdfffffeg132/bfffffag19/b",
  "fffffbg21/efbg15/eg11/eg19/bg29/bg26/9ffbg20/dg138/dg17/dg17/dg172/bg11/ag11/efffffeg4",
  "7/efffffbfffffeg128/bg23/bffeg29/eg14/bg14/eg247/dfffffffffeffeg17/eg62/bbfffffdffffcc",
  "ffffbcffffeeffffe9fffff9fffffcg11/bg16/99ffffccffff99g29/bg18/dbg45/bfbfffffffffbfffff",
  "bfbg26/9fdfffbffeff8ffeg17/eg14/eg23/dg23/"]

/-- Packed bitset 64 in the quad geo3r06neg y certificate. -/
noncomputable def certificateQuadGeo3R06NegYMask64 : Nat := sunMask% [
  "fffffffffbg44/afffffeffbfeg28/bebffbg15/dffddffffffbg12/dfffdbg10/dg36/bg23/bffffffeg1",
  "1/dg11/dfffffdffffcffeg14/8g23/affeffeffbbg175/bfffbfbffbfeg15/efeeffeg139/bg12/dffbdb",
  "fffffffffbfbdffffdg10/99g35/bfffffbg13/eg10/eg11/effffeg54/effffeg19/dfffdffdfdffdg12/",
  "dfddfddffdg181/efbffffffffbfffffdfdeffffdaffbddg15/dfffff8fdbg23/effeffbffbffbg231/efb",
  "fffeg13/bg35/bfeg49/effffcefffffcffffdfffdg25/efffffdg17/effeffffffffefffffeffeg15/dg1",
  "1/dg17/dg79/bf9g21/bd9fffbg43/cg15/bfbfffffffffbffffffdf9fffdg16/bdffffffbg18/dg32/bbb",
  "g123/eg21/cfefeg12/effffcg11/dg24/eg11/eg119/bg11/bg15/dg55/bfffffffffbfbg148/eeg11/eg",
  "17/eg22/eefffffeffffeeffffeg16/ddffdfffbfffffbffffbg12/dfdg13/9bg24/bg35/eeffffbfffffb",
  "ffffeg24/ag34/bg32/dfdg10/eg14/dffeg41/eg137/bfbg14/dbfbg28/99g29/bfffbfbfffffbg18/bff",
  "ffffffeffdffedfffffdg25/eg23/bfffffffffbg13/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R06NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R06NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R06NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R06NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R06NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R06NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R06NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R06NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R06NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R06NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R06NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R06NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R06NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R06NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R06NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R06NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R06NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R06NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R06NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R06NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R06NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R06NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R06NegYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R06NegYMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R06NegYMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R06NegYMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R06NegYMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R06NegYMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R06NegYMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R06NegYMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R06NegYMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R06NegYMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R06NegYMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R06NegYMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R06NegYMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R06NegYMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R06NegYMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R06NegYMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R06NegYMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R06NegYMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R06NegYMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R06NegYMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R06NegYMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R06NegYMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R06NegYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R06NegYMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R06NegYMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R06NegYMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R06NegYMask48
private noncomputable def m47 : Nat := (sunMask% ["g3240/"])
private noncomputable def m48 : Nat := (sunMask% ["g3240/"])
private noncomputable def m49 : Nat := certificateQuadGeo3R06NegYMask49
private noncomputable def m50 : Nat := certificateQuadGeo3R06NegYMask50
private noncomputable def m51 : Nat := certificateQuadGeo3R06NegYMask51
private noncomputable def m52 : Nat := (sunMask% ["g3240/"])
private noncomputable def m53 : Nat := (sunMask% ["g3240/"])
private noncomputable def m54 : Nat := (sunMask% ["g3240/"])
private noncomputable def m55 : Nat := (sunMask% ["g3240/"])
private noncomputable def m56 : Nat := certificateQuadGeo3R06NegYMask52
private noncomputable def m56c0 : Nat := certificateQuadGeo3R06NegYMask53
private noncomputable def m57 : Nat := certificateQuadGeo3R06NegYMask54
private noncomputable def m58 : Nat := certificateQuadGeo3R06NegYMask55
private noncomputable def m59 : Nat := certificateQuadGeo3R06NegYMask56
private noncomputable def m60 : Nat := certificateQuadGeo3R06NegYMask57
private noncomputable def m61 : Nat := certificateQuadGeo3R06NegYMask58
private noncomputable def m62 : Nat := certificateQuadGeo3R06NegYMask59
private noncomputable def m62c0 : Nat := certificateQuadGeo3R06NegYMask60
private noncomputable def m63 : Nat := certificateQuadGeo3R06NegYMask61
private noncomputable def m64 : Nat := certificateQuadGeo3R06NegYMask62
private noncomputable def m65 : Nat := certificateQuadGeo3R06NegYMask63
private noncomputable def m66 : Nat := certificateQuadGeo3R06NegYMask64
private noncomputable def m67 : Nat := (sunMask% ["g3240/"])
private noncomputable def m68 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [8146, 35165, 35168, 20221, 71, 8216, 38718, 70032, 45690, 75821, 92320, 20637, 20580, 49932,
    75036, 26307, 92987, 35531, 206544, 184430, 92702, 31667, 20319, 28395, 70116, 59155, 109832,
    95148, 52136, 104148, 26040, 70168, 36547, 108564, 70328, 45751, 82769, 85125, 50753, 185608,
    231899, 60003, 80259, 27405, 45936, 1340, 27733, 36444, 85309, 224080, 36407, 168676, 93311,
    59567, 530, 165438, 174825, 190556, 39358, 261482, 121988, 39744, 45920, 84869, 153985,
    136650, 168693, 192762, 120352, 27580, 35895, 21293, 28892, 190758, 1263, 193263, 257322,
    59670, 660, 77808, 46187, 70926, 46214, 151789, 230398, 21021, 308137, 137783, 193428, 74634,
    10061, 116778, 50914, 234910, 230407, 9446, 35606, 249183, 109967, 21532, 39283, 1040, 9325,
    1494, 70465, 60045, 271065, 120032, 143736, 71038, 20912, 277689, 79278, 181835, 108787,
    107557, 145344, 110200, 21307, 27410, 9573, 21327, 28972, 9907, 131125, 144441, 212500,
    110334, 21175, 39767, 116050, 26390, 198756, 33994, 102597, 47723, 100348, 288241, 30011,
    207974, 212307, 118617, 178976, 21131, 124581, 40463, 198905, 182005, 74927, 181936, 175258,
    110558, 241255, 120055, 1838, 32519, 131329, 23086, 96314, 119006, 23154, 54648, 198869, 3164,
    263712, 137178, 3193, 185718, 175206, 107611, 246046, 86146, 102777, 77960, 156725, 191321,
    204656, 55747, 26500, 116403, 191070, 214081, 142896, 36860, 144496, 94553, 214194, 11196,
    122368, 152124, 47762, 146296, 197014, 279290, 21727, 29164, 83151, 61220, 198828, 4834,
    198965, 40021, 151994, 193442, 236119, 120085, 268748, 11716, 52998, 271454, 86838, 3472,
    123925, 235030, 29021, 29572, 51476, 169550, 3577, 48804, 71904, 110832, 248144, 118300,
    253985, 21920, 121485, 111270, 37324, 100330, 123435, 158217, 272388, 61611, 23400, 95374,
    172099, 263803, 30433, 37043, 155038, 194094, 33874, 48972, 236080, 13376, 147581, 22669,
    23580, 214514, 289056, 119933, 117383, 168520, 199666, 311394, 145889, 167273, 206812, 22908,
    260738, 163485, 107568, 197084, 119848, 248674, 172200, 173828, 10369, 85797, 280457, 95735,
    190590, 74781, 3518, 155241, 152130, 128259, 94561, 194098, 11340, 122549, 71997, 100771,
    22533, 86412, 208493, 72018, 124646, 180948, 105062, 109590, 91631, 91634, 240821, 163905,
    93669, 213593, 91676, 2669, 248718, 48644, 103328, 158391, 41753, 48676, 208568, 189062,
    83736, 254079, 145029, 61664, 112372, 225052, 103455, 117340, 123469, 186076, 102130, 82649,
    185966, 236983, 107724, 112406, 128450, 13534, 172581, 62682, 92782, 283549, 272379, 112594,
    41516, 138457, 49102, 120825, 63982, 55578, 96896, 63678, 2977, 152716, 103068, 3047, 54222,
    117440, 152740, 12982, 55733, 138300, 110657, 240239, 290521, 85990, 219471, 71517, 268348,
    105015, 54789, 144210, 53737, 180992, 169615, 258870, 62179, 41717, 72758, 96471, 32065,
    72806, 48140, 122629, 55201, 117226, 40725, 218012, 168506, 79292, 77709, 63471, 97444, 39036,
    224893, 240948, 248330, 169410, 32558, 244032, 298624, 156522, 48316, 193747, 61839, 158476,
    30610, 169183, 154887, 213653, 36759, 41709, 55044, 182065, 131733, 112631, 145883, 152687,
    97788, 261719, 309132, 296965, 322384, 164113, 158997, 237127, 175932, 73197, 87636, 302286,
    174032, 307864, 231200, 242364, 87775, 244616, 301094, 208911, 30912, 98175, 132339, 242420,
    231556, 166859, 14527, 286604, 306711, 42095, 269520, 242458, 104279, 214790, 51252, 186398,
    237182, 310184, 322418, 322439, 166894, 157035, 321310, 275894]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [248643, 193871, 266839, 326070, 109670, 223163, 144368, 148012, 317507, 84205, 327584, 98528,
    291459, 322477, 32155, 274557, 125381, 280732, 309485, 223182, 223202, 320255, 301957, 250162,
    253275, 246559, 287666, 87934, 148336, 159866, 15065, 225794, 176487, 235248, 139648, 305337,
    200723, 133092, 5955, 225874, 291032, 300667, 310717, 24196, 160198, 172925, 314586, 233298,
    112818, 242645, 66170, 310491, 66258, 135892, 142448, 186718, 139885, 160351, 285461, 137599,
    136383, 56352, 242771, 31102, 88381, 88384, 139966, 284389, 300745, 274727, 92939, 313510,
    181286, 266223, 309566, 322514, 113098, 186886, 215114, 43212, 320515, 43273, 200906, 27058,
    209509, 27079, 217608, 313548, 113241, 284414, 15818, 176969, 209538, 311429, 66793, 280938,
    241080, 126050, 195069, 274158, 209633, 187149, 286784, 164643, 265752, 195120, 264465,
    201269, 135913, 204495, 308831, 286167, 245270, 264499, 126217, 201424, 149018, 117588,
    133815, 198311, 135572, 259991, 113522, 313833, 7057, 317960, 292860, 297168, 267343, 255023,
    126463, 170743, 177416, 321371, 305528, 182704, 31228, 73760, 143410, 326946, 319163, 133956,
    133981, 161180, 113865, 247133, 238707, 84552, 89203, 224008, 114029, 282126, 308897, 16763,
    89351, 249083, 309944, 161450, 57331, 34742, 238824, 300926, 244179, 114276, 218029, 283925,
    220805, 307228, 328092, 261216, 164905, 161626, 201687, 201732, 35387, 39059, 243168, 183044,
    295845, 74014, 241491, 277197, 245002, 268931, 17140, 17167, 177600, 267497, 234081, 251245,
    177629, 177636, 240794, 164919, 114652, 296365, 177692, 38304, 221036, 243249, 149544, 134540,
    320360, 262624, 265189, 263387, 323019, 136632, 68322, 177802, 282234, 121189, 149822, 157326,
    142141, 47890, 308376, 28230, 134711, 177951, 295911, 204028, 216743, 289627, 270494, 165016,
    269189, 251349, 286965, 292388, 316714, 119621, 295206, 317784, 90319, 118458, 202351, 294776,
    178000, 307327, 270607, 262712, 282279, 106722, 58328, 179942, 68776, 319012, 299534, 251444,
    271158, 234366, 251469, 165139, 259454, 58416, 58435, 247465, 325865, 227410, 58493, 309752,
    300191, 192437, 162522, 293817, 44916, 120202, 50673, 239096, 234452, 162549, 69166, 101383,
    265363, 127765, 213323, 123397, 35037, 251591, 320700, 255924, 74278, 135043, 302747, 279024,
    35463, 256255, 128900, 227793, 296721, 205856, 268256, 243787, 202954, 150275, 202988, 156187,
    190423, 309235, 328100, 19592, 243839, 306227, 150495, 302575, 302588, 150529, 193223, 248555,
    107351, 46998, 162919, 162931, 128101, 326829, 256447, 231401, 100095, 69778, 249165, 150754,
    268060, 20058, 268065]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [204287, 81894, 27251, 198457, 8101, 47081, 32249, 20170, 69949, 51566, 25469, 76643, 115777,
    8197, 85093, 79152, 123588, 28304, 20262, 115821, 115931, 28446, 28489, 49457, 51576, 322,
    31888, 8471, 39199, 8564, 58978, 47125, 79174, 20877, 91121, 91164, 81948, 70001, 130960, 423,
    25412, 166037, 32323, 51153, 31759, 29084, 25823, 82746, 76731, 93269, 8454, 198632, 38889,
    184385, 166075, 36517, 100404, 198641, 32792, 94168, 91305, 9724, 51638, 219200, 39495, 22163,
    203288, 95128, 109873, 8749, 33188, 25969, 77156, 194188, 116161, 171806, 712, 28858, 222360,
    224153, 32775, 9402, 138231, 205896, 52232, 123612, 70392, 21359, 96034, 21434, 163298, 28901,
    241332, 118938, 168652, 204558, 121708, 104442, 104603, 168281, 102671, 59579, 48081, 276677,
    91371, 198426, 110283, 27674, 31919, 70768, 253258, 80279, 208141, 146924, 124415, 206131,
    22643, 82915, 92534, 1057, 47354, 92487, 240186, 28614, 277671, 9605, 258725, 144074, 194150,
    224283, 124595, 135980, 182084, 248594, 228323, 241944, 10592, 86033, 141566, 163642, 2561,
    62206, 259591, 93749, 131917, 111604, 229435, 56028, 4155, 62474, 199314, 5025, 281644, 97512,
    83827, 13577, 12698, 74803, 29408, 92403, 163326, 79343, 26323, 163269, 38809, 156656, 26412,
    167154, 258766, 60548, 248267, 36209, 116397, 218546, 119120, 248098, 232060, 30147, 120490,
    79384, 53686, 83565, 216350, 22548, 199543, 53726, 13191, 117077, 263464, 131879, 208556,
    83708, 219476, 13424, 107952, 32540, 50123, 4300, 4304, 147178, 108012, 158789, 245464,
    213621, 184531, 163772, 45823, 198709, 145626, 100604, 204136, 1658, 191006, 52563, 166491,
    206713, 271202, 91402, 3149, 151237, 204705, 39990, 189054, 110565, 21840, 1817, 207380,
    61317, 10417, 222386, 2313, 54417, 28982, 173962, 116467, 54517, 230993, 82290, 104972,
    136774, 34134, 296911, 36993, 175469, 172524, 97225, 29852, 172546, 112329, 29379, 105167,
    54003, 23539, 4329, 86611, 175404, 21631, 169131, 82331, 102174, 152588, 81160, 152603,
    218618, 98009, 168211, 214740, 159204, 125239, 311625, 181121, 263966, 249546, 81359, 197134,
    179438, 313987, 236270, 200371, 261949, 287513, 322901, 238130, 42328, 327770, 225758, 98635,
    252850, 253293, 193292, 226149, 192010, 42794, 300767, 42986, 297089, 211461, 325956, 242903,
    319528, 318619, 192195, 43644, 113877, 117756, 257251, 317684, 281062, 44166, 319192, 47887,
    44291, 142083, 303543, 49259, 46686, 252056, 308407, 287017, 99067, 58341, 106786, 285932,
    247481, 90625, 78876, 322798, 221332, 202744, 287481, 302542, 222142, 324168, 290676, 192505,
    185490, 210860, 203031]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [81880, 58941, 25243, 25277, 228150, 75797, 69902, 47153, 123738, 51769, 39675, 51807, 75891,
    115916, 77368, 95997, 8253, 207908, 193240, 47982, 154522, 217149, 74617, 51661, 181, 109814,
    79667, 154570, 8872, 47338, 9412, 75238, 130346, 147519, 86302, 216438, 12367, 283239, 76782,
    36357, 9206, 1395, 1557, 60231, 28640, 143615, 301031, 77413, 143057, 206738, 33725, 96118,
    123635, 232135, 4066, 158678, 46440, 304972, 133750, 19488]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [81880, 8, 228150, 123738, 58941, 25243, 47153, 74696, 32226, 115916, 8253, 109814, 51807,
    75891, 20805, 444, 59191, 32310, 20419, 277985, 219, 207908, 32283, 21339, 76136, 60227,
    130346, 12367, 70689, 26358, 228242, 301031, 151411, 206738, 102935, 218488, 3927]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [81880, 8, 228150, 69902, 75797, 25243, 123738, 58941, 32226, 95987, 115916, 145480, 51807,
    32310, 207908, 70054, 20905, 219, 143615, 3894, 3927, 74617, 181, 8535, 25848, 80224, 28725,
    1450, 26358, 76991, 60227, 95504, 301031, 269042, 96935, 77290, 166105, 32137, 42145, 191808]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [81880, 58941, 69902, 75797, 20206, 80359, 51661, 59050, 32226, 217039, 95987, 145480, 219,
    115916, 70054, 109814, 20654, 457, 47982, 154522, 77368, 143615, 271507, 3894, 181, 25848,
    8872, 28725, 31806, 77413, 85693, 248253, 242152, 283239, 74617, 33439, 8535, 193240, 198688,
    21259, 76991, 60227, 178969, 35285, 95504, 143057, 206738, 190724, 86302, 232135, 22506,
    135445, 3606, 218488, 21958, 244756, 186100, 158678, 80002, 266757, 109621, 14343, 293104,
    191808, 194961, 84425, 143328, 133750, 285939, 311265, 153769, 19488]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [8, 204287, 81894, 228158, 8101, 25349, 198457, 20170, 32249, 69949, 32226, 25469, 79156,
    123588, 85093, 123726, 20805, 115821, 28304, 51576, 25472, 8253, 51153, 91145, 51807, 8564,
    49457, 91164, 166037, 25412, 20877, 32310, 219, 36517, 219200, 95128, 81948, 32323, 59191,
    70295, 39491, 32357, 48406, 48432, 219228, 171806, 28725, 77156, 194188, 178954, 51674, 8749,
    168134, 36687, 96034, 52485, 103097, 28901, 28489, 31759, 76731, 92351, 121708, 283228, 20905,
    228242, 939, 143459, 218175, 110283, 59751, 22163, 38809, 80279, 29084, 245968, 33188, 82915,
    198632, 80224, 208103, 31919, 25952, 76136, 92487, 48081, 224300, 182084, 118938, 27672,
    70670, 1450, 52731, 85359, 26358, 39797, 28614, 241243, 248267, 11652, 286548, 30097, 213121,
    248594, 228323, 93749, 12367, 105239, 4155, 103017, 281644, 86611, 74803, 224153, 21359,
    121689, 79343, 47338, 168281, 102671, 74853, 203372, 1658, 93542, 95504, 129340, 206007,
    142523, 144074, 22248, 242096, 86809, 39990, 1817, 136073, 2147, 61317, 204167, 54417, 122416,
    80605, 189901, 83565, 112185, 13191, 141566, 29379, 206131, 23490, 23539, 229435, 81057, 4300,
    295607, 222463, 61761, 27628, 13577, 12698, 29408, 104603, 21232, 76947, 122326, 258725,
    301031, 271202, 258766, 91402, 86121, 138393, 151411, 204719, 198945, 110565, 21840, 85714,
    74929, 61341, 296857, 146128, 207406, 269042, 93113, 96935, 104972, 136774, 208436, 11995,
    62098, 143616, 34134, 37377, 13790, 102935, 77290, 163642, 62206, 186048, 37481, 53987, 82314,
    33869, 4015, 249194, 179294, 109458, 4122, 155289, 124510, 237770, 108002, 244782, 242089,
    158789, 12570, 82331, 256958, 124976, 124530, 112618, 213621, 319772, 191529, 97888, 214690,
    269463, 214814, 176177, 14648, 238101, 313987, 261949, 304560, 106095, 322901, 14827, 65343,
    148144, 98635, 174112, 253293, 192010, 42901, 309399, 269771, 264272, 297089, 130067, 274817,
    211461, 325956, 192124, 259865, 176932, 318600, 195000, 192195, 295636, 15950, 187134, 239642,
    43613, 43622, 43644, 262276, 161073, 243080, 209982, 257251, 317684, 138069, 16998, 89750,
    287301, 319192, 134360, 134426, 7631, 179796, 7764, 44430, 17222, 266003, 173223, 291628,
    190251, 149615, 49259, 46686, 210217, 17592, 136537, 227130, 296827, 227171, 17616]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [69922, 25243, 47153, 20097, 207908, 48290, 36343, 154542, 28446, 20262, 109873, 444, 74696,
    75891, 115931, 70239, 32792, 138231, 25800, 28858, 21339, 38889, 203288, 277985, 25719, 70674,
    32691, 204558, 21148, 25969, 123867, 277671, 266645, 82746, 606, 39407, 52395, 59714, 52644,
    49596, 143107, 208141, 203562, 86033, 124415, 22643, 5025, 100961, 51661, 306324, 59656,
    70768, 70797, 26070, 102832, 21434, 191006, 156656, 22232, 199031, 91262, 194150, 10891,
    194413, 207380, 199198, 54517, 63133, 54003, 83708, 147091, 219476, 50123, 193499, 4304,
    244821, 245464, 197134, 200371, 254296, 327770, 81391, 215143, 233597, 43756, 123267, 167619,
    283890, 327376]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [20139, 38696, 25300, 69922, 8162, 20189, 20097, 25541, 20262, 109873, 131073, 98, 25800,
    150901, 207908, 25719, 21339, 145406, 277985, 70810, 59714, 21260, 80538, 277671, 189010,
    266645, 193499, 82746, 70674, 21148, 52644, 102832, 174926, 54517, 100961, 306324, 59648,
    118220, 70797, 26070, 223829, 151324, 38889, 32792, 123783, 199031, 137193, 10885, 135953,
    63133, 103420, 111643, 199314, 4304, 62625, 33964, 199735, 175892, 181216, 192965, 43756,
    299961, 167619, 161272, 212230, 283890, 255139, 213497, 177590, 282192, 237382, 277879,
    327376]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [35109, 38696, 8162, 20189, 20097, 48290, 82762, 109873, 154542, 33516, 74617, 150901, 131073,
    25800, 20721, 46235, 25719, 80538, 277985, 157556, 22148, 21260, 52644, 25969, 60835, 306324,
    59648, 38889, 123783, 217123, 32937, 137242, 83155, 50068, 174926, 123919, 266645, 236144,
    100961, 224904, 174942, 145858, 248409, 198641, 198688, 70797, 1325, 21148, 137193, 83496,
    29187, 203562, 135953, 71323, 216350, 23381, 142292, 216911, 2773, 103420, 81002, 147091,
    179318, 199314, 130580, 184541, 199735, 175892, 214777, 319489, 167448, 314344, 298229, 43756,
    167619, 161272, 217778, 255139, 201707, 280174, 90134]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [35109, 47081, 51566, 8162, 207908, 25243, 20097, 154542, 20262, 8197, 109873, 74617, 115931,
    33516, 8535, 32792, 203288, 58978, 8944, 38889, 95987, 145480, 79174, 59579, 25969, 46235,
    253258, 277671, 322, 82746, 277985, 204558, 48336, 70768, 21434, 80538, 191006, 167154,
    208141, 32937, 224283, 83155, 124415, 22643, 198688, 36209, 207380, 266645, 54517, 216350,
    23381, 36993, 263465, 54003, 199314, 5025, 4304, 130580, 61717, 12456, 224906, 156534, 245464,
    184531, 214777, 249546, 81359, 197134, 200371, 81391, 225758, 295697, 249596, 298229, 240543,
    44166, 201707, 234128]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [8, 38696, 81894, 228158, 35109, 25349, 20170, 47081, 32226, 51566, 79156, 8162, 219200, 70088,
    8564, 77111, 58986, 115931, 74617, 49457, 32310, 322, 20877, 51153, 25412, 423, 51674, 8535,
    165780, 145251, 36188, 219, 108737, 33516, 273884, 304246, 48336, 77156, 80224, 38889, 1615,
    9769, 168134, 178954, 31759, 48432, 82817, 646, 120073, 80538, 939, 28489, 8521, 75831, 33188,
    9172, 110306, 25969, 253258, 21065, 70001, 171806, 8828, 39860, 39797, 76947, 46235, 222165,
    712, 27674, 28725, 74820, 21557, 168394, 25848, 245968, 74803, 104603, 198688, 70670, 85359,
    204136, 145653, 82657, 236937, 166037, 208103, 59579, 76136, 131108, 22163, 156656, 95504,
    39960, 77457, 123919, 229273, 244793, 38809, 198851, 154372, 258725, 46283, 60849, 30097,
    301204, 199198, 211414, 301033, 91402, 131154, 243971, 151411, 204705, 32937, 261138, 204983,
    110565, 83155, 138311, 74929, 80605, 63096, 93113, 216350, 104972, 208183, 23381, 97044,
    53726, 303755, 278142, 276751, 263465, 55142, 93749, 131917, 81050, 56018, 105239, 32541,
    61717, 281644, 91681, 21631, 249841, 124976, 13577, 219535, 116733, 34396, 78259, 112048,
    142673, 131171, 25892, 36209, 261076, 110686, 189316, 189969, 119047, 103120, 214309, 199543,
    163608, 105007, 102935, 83622, 100869, 62206, 63170, 185894, 240161, 263777, 124101, 216911,
    102948, 12227, 29379, 87017, 280481, 23539, 111604, 81002, 4122, 256057, 51220, 143173,
    147178, 4329, 130580, 124506, 244821, 224906, 83276, 154147, 156534, 222985, 96852, 11590,
    29392, 87389, 61844, 85008, 64151, 269399, 125130, 310169, 214777, 285354, 105896, 241705,
    319489, 167448, 263932, 322701, 235181, 238101, 261949, 256448, 322901, 23824, 322685, 14825,
    254327, 256113, 106225, 184665, 174086, 169943, 174112, 101168, 253293, 80052, 164425, 311764,
    259344, 170069, 235305, 139717, 125530, 309399, 257380, 192358, 239642, 16011, 298229, 258190,
    262276, 269911, 250812, 122824, 28087, 293387, 284729, 321412, 277848, 284440, 238651, 216685,
    307119, 16571, 255090, 262427, 161263, 266167, 134087, 240543, 89642, 201707, 265237, 319184,
    283987, 322731, 190251, 276580, 149615, 44515, 234128, 143444, 328127, 161824, 316694, 46711,
    17616, 258447, 177852, 306724, 319312, 303367, 156085, 202240, 210365, 161925, 190290, 134784,
    8037, 17910]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [204287, 8101, 69949, 8197, 25472, 20262, 85093, 115821, 91145, 51807, 70295, 51638, 123588,
    59191, 203288, 95128, 20654, 115892, 193242, 276677, 39491, 95987, 25469, 28304, 51576, 79174,
    70054, 81948, 198632, 32810, 80279, 277671, 82746, 168652, 110283, 198641, 79343, 48081,
    20905, 222695, 72428, 248267, 11652, 86809, 208141, 224283, 157920, 109873, 76731, 26323,
    96034, 92487, 21434, 286548, 26609, 182263, 182084, 248604, 228323, 83565, 37385, 40833, 4300,
    199314, 266757, 27628, 12698, 29084, 224153, 33292, 21359, 31919, 1450, 8952, 26358, 240186,
    28614, 9605, 258766, 41623, 144074, 75213, 21840, 1817, 2147, 61317, 278116, 207406, 218546,
    122416, 146892, 269042, 136774, 128425, 34134, 116997, 163642, 62284, 217180, 54003, 152239,
    62474, 12456, 242089, 83821, 158698, 82331, 256958, 245464, 213621, 184531, 298495, 186174,
    328131, 313987, 317090, 309410, 42328, 290975, 98635, 159752, 226149, 192010, 269771, 236395,
    117758, 317684, 89750, 49259, 46686]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [204287, 27256, 8101, 69949, 20189, 118146, 85093, 115821, 91145, 154542, 51807, 70295, 25800,
    82762, 123775, 59191, 20805, 39491, 27519, 51576, 95128, 219228, 25751, 131073, 198632,
    116336, 28304, 81948, 59142, 118554, 143459, 157556, 79343, 22148, 47338, 59751, 52485, 92487,
    157614, 80279, 33592, 35282, 248267, 2297, 157920, 110283, 77375, 224153, 168843, 1325, 96034,
    26358, 283228, 20905, 28901, 72428, 218698, 129340, 41623, 242096, 86809, 286548, 23099,
    248594, 83565, 236144, 4300, 199314, 145858, 27628, 76731, 9206, 33292, 21359, 93346, 31919,
    102671, 1450, 52731, 1658, 258766, 144074, 21840, 83496, 29187, 3376, 61317, 61341, 204167,
    71323, 240979, 54417, 123894, 266623, 278116, 136598, 213671, 207406, 269046, 136774, 34134,
    277936, 142292, 29852, 103420, 179318, 81057, 242089, 86611, 174942, 124530, 12704, 199735,
    191529, 214814, 327822, 313987, 314344, 98635, 269771, 258155, 149001, 236395, 89960, 49259,
    46686, 245746]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [27256, 20189, 20338, 370, 107447, 76736, 8484, 20458, 51576, 51807, 201, 154540, 443, 82762,
    22148, 33312, 31964, 20497, 59191, 59336, 252453, 115892, 39418, 189030, 279477, 131073,
    198527, 27519, 39303, 25751, 219270, 20654, 59142, 231921, 27699, 9167, 85457, 145493, 33592,
    29084, 196963, 49510, 21648, 157556, 123883, 92487, 32888, 28901, 35282, 2297, 138793, 118938,
    82746, 77375, 33292, 45823, 168843, 1450, 26358, 20905, 258766, 129340, 60811, 86809, 29187,
    156897, 213671, 248604, 173963, 26747, 95543, 143825, 236158, 27628, 9206, 100404, 93346,
    102671, 9605, 203416, 206603, 235699, 198887, 124041, 221710, 94487, 83496, 61289, 205032,
    189201, 244814, 71323, 146105, 54417, 23099, 29596, 269042, 136774, 22519, 53769, 242042,
    142292, 167337, 41395, 166105, 152239, 40833, 97389, 207429, 242089, 266696, 246148, 248573,
    83956, 122051, 97802, 191531, 214814, 205332, 98635, 254416, 200584, 142966, 191967, 193084,
    250610, 316487, 118410, 238545, 187455, 161292, 314974, 117758, 277116, 281097, 270242,
    282165, 327582, 190230, 46686, 171020, 328147, 260974, 177977, 58037, 322201]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [81880, 204287, 69902, 20206, 25472, 154540, 20262, 145576, 95987, 85457, 20654, 8484, 32888,
    70054, 82762, 193242, 27519, 32810, 203148, 20458, 79174, 8772, 118554, 204558, 26412, 51568,
    76736, 168652, 231921, 294989, 76991, 48081, 82746, 20497, 219303, 224503, 31988, 29491,
    109873, 198709, 21259, 9167, 104208, 28614, 80447, 145962, 143615, 258766, 203416, 87185,
    206603, 198887, 248267, 11652, 118587, 21825, 276484, 26747, 62139, 34123, 135445, 53769,
    36993, 242042, 117166, 244756, 199314, 266757, 158698, 266696, 27630, 186174, 191808, 98635,
    88816]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [81880, 204287, 38696, 69902, 20206, 20170, 51566, 47081, 76643, 32226, 115777, 123588, 74617,
    20262, 28489, 51153, 58986, 51568, 79174, 115916, 20877, 8471, 59050, 31759, 70054, 25472,
    115931, 70001, 219, 236040, 82746, 31888, 20654, 120421, 166039, 145576, 322, 95987, 621,
    76731, 423, 145203, 145480, 8671, 76991, 28446, 204558, 102334, 272321, 8535, 108887, 32810,
    231921, 294989, 109873, 121708, 91305, 9172, 48081, 95128, 168652, 198641, 1395, 110306,
    115892, 32773, 184944, 8452, 198688, 198709, 28725, 31919, 38889, 25969, 156656, 253262,
    26412, 277669, 47990, 224503, 271507, 146924, 25848, 47212, 100404, 45823, 26323, 165708,
    21259, 211201, 22163, 21434, 28614, 166491, 178969, 118687, 145962, 214184, 143615, 173509,
    3175, 208141, 156872, 224283, 266272, 26637, 241944, 217272, 120520, 21948, 36993, 266757,
    83827, 9206, 59814, 59579, 47348, 120073, 145653, 218254, 95504, 91402, 87185, 261138, 259539,
    157773, 248253, 38979, 30147, 10592, 53686, 26747, 63096, 246378, 216350, 53726, 135445,
    86033, 12107, 242152, 29852, 278142, 217180, 206135, 41395, 131917, 56018, 235752, 158789,
    175404, 21631, 82331, 12698, 163772, 33292, 25635, 96034, 85355, 100604, 204136, 116242,
    151237, 204705, 75213, 171884, 32937, 39990, 204460, 110565, 38948, 212105, 141387, 168169,
    163393, 190724, 228412, 85931, 63743, 128425, 179267, 256631, 97044, 34123, 157963, 37385,
    116997, 303755, 30335, 2518, 83624, 100869, 2590, 185894, 34283, 72092, 100928, 12222, 80689,
    34307, 12227, 263464, 55142, 131879, 124415, 119908, 203592, 166105, 152239, 280489, 111604,
    244756, 13414, 13424, 62474, 40833, 143173, 32541, 199314, 22729, 179024, 147178, 61717,
    12456, 158678, 130001, 83821, 41463, 48176, 232272, 102174, 249841, 222985, 152588, 152603,
    213621, 298495, 315766, 186174, 23763, 105500, 32137, 109621, 328131, 296511, 75643, 218776,
    169723, 168211, 214746, 14343, 240618, 125239, 14545, 181121, 293104, 191626, 235181, 98225,
    249544, 290975, 191808, 98635, 254408, 65547, 14932, 91905, 184877, 108335, 321574, 317908,
    310728, 253409, 289957, 265656, 226149, 314069, 6137, 264243, 197960, 192358, 254858, 143328,
    276912, 133750, 88816, 306137, 328174, 106654, 287017, 312697, 127431, 238994, 127484, 99264,
    285939, 322798, 190400, 162587, 234526, 202744, 287481, 216080, 324168, 123041, 311333,
    192505, 328184, 153769, 213907, 185490, 19488, 171678, 203031]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [58941, 81894, 27251, 69949, 58957, 51599, 217039, 25469, 35857, 118607, 75797, 39199, 51661,
    80359, 79152, 219200, 154522, 181, 228192, 82271, 224153, 206336, 77156, 33439, 47125, 8749,
    123612, 32792, 183665, 163306, 847, 52180, 45714, 208102, 1665, 9724, 116161, 118938, 20401,
    457, 25412, 193240, 104603, 79343, 92534, 70768, 31806, 93537, 167154, 46013, 39960, 144074,
    3606, 266091, 62206, 283239, 120612, 12627, 165454, 712, 74803, 33188, 39524, 163326, 167286,
    22983, 79384, 230993, 83565, 163608, 296911, 53848, 34202, 97225, 3894, 199304, 214496, 22643,
    4300, 82036, 147650, 80002, 196427, 197134, 200371, 23964, 272546, 308407, 78876, 210860,
    99842]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [81894, 69949, 85093, 123738, 28342, 25469, 39199, 80359, 95831, 51674, 219200, 118607, 198426,
    847, 32323, 95877, 49457, 47125, 8749, 224153, 9724, 116161, 33439, 104442, 32792, 77156,
    91164, 25412, 92534, 27674, 39797, 80279, 193242, 104603, 198632, 70768, 31806, 52510, 38809,
    38727, 52563, 102766, 167154, 258766, 41623, 22248, 147519, 34134, 62206, 97512, 13577,
    118938, 91121, 712, 245968, 74803, 33188, 80224, 1057, 145626, 191006, 91200, 32499, 167286,
    144074, 276057, 79384, 82290, 83565, 104972, 163608, 296911, 77290, 175469, 2561, 97225,
    263777, 102948, 172546, 4122, 22643, 4300, 224906, 169131, 184531, 196427, 285354, 81359,
    200371, 253293, 188637, 327734, 66882, 308407, 99067, 293736, 247481, 90625, 217662, 78876,
    45327, 210860]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [58957, 25469, 217039, 95831, 118607, 173472, 8484, 79156, 76736, 20458, 51740, 20497, 51674,
    20401, 27519, 116161, 47125, 228192, 39463, 92534, 27478, 45714, 8749, 108737, 193242, 104442,
    154573, 206336, 183665, 52180, 203148, 49457, 77111, 712, 8589, 80224, 31806, 1615, 77156,
    217480, 185056, 41634, 33439, 222165, 104603, 208102, 142673, 9167, 1665, 21557, 52822, 52899,
    75138, 39960, 31988, 29491, 10540, 23107, 147519, 123970, 11909, 172390, 266091, 62206, 37062,
    266696, 74803, 33188, 39524, 145636, 244793, 76136, 39797, 191006, 144074, 151411, 94495,
    79384, 228339, 208169, 108919, 62139, 163608, 296911, 77290, 53848, 100882, 229293, 54983,
    263777, 102948, 82036, 224906, 80002, 219535, 139141, 257772, 5440, 253293, 229012, 311000,
    300122, 293736, 289726, 34887, 78876, 45327]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [27251, 58957, 25582, 8120, 109760, 51599, 217039, 35857, 25469, 80359, 118607, 79156, 8484,
    51740, 20497, 71214, 847, 8238, 20401, 224153, 47392, 206336, 163306, 27478, 45714, 49457,
    47125, 228192, 82271, 8749, 123612, 32792, 183665, 52180, 457, 208102, 93537, 10540, 41634,
    203148, 33439, 39524, 92534, 9167, 1669, 52822, 217480, 116161, 75138, 46013, 91225, 144074,
    29491, 34102, 251905, 266091, 147650, 283239, 266696, 33188, 45807, 145636, 70768, 31806,
    91319, 167154, 167286, 22983, 221688, 211327, 237513, 11909, 224477, 108919, 163608, 53848,
    100882, 229293, 97223, 155009, 2714, 117189, 82036, 80002, 121799, 12727, 185982, 164035,
    139141, 35752, 30789, 238284, 289726, 202850]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [8, 79156, 27256, 228158, 81894, 38696, 25349, 8162, 32226, 20189, 35172, 71, 8216, 115821,
    166039, 51576, 79188, 31731, 92702, 51153, 150901, 51807, 25800, 76670, 28487, 32318, 8551,
    59142, 52136, 70088, 36547, 36459, 8565, 118938, 28500, 32283, 48432, 108737, 20771, 129599,
    35604, 82817, 123775, 171806, 157524, 32394, 712, 39303, 8828, 646, 222360, 660, 145217,
    103097, 217575, 80538, 271065, 20905, 283138, 22163, 156831, 28892, 157556, 102671, 116336,
    100419, 35895, 21293, 145493, 107518, 939, 156656, 1379, 9325, 22148, 156847, 95969, 9361,
    46235, 212500, 60418, 168134, 52320, 36679, 222695, 33592, 10045, 120420, 39797, 21557,
    283228, 80279, 207974, 178952, 110283, 245972, 21532, 1450, 25749, 1628, 236061, 28901,
    131073, 80224, 70670, 223829, 26358, 218201, 39744, 27674, 234910, 52731, 59751, 92487, 33188,
    70876, 208103, 174926, 52792, 76136, 91474, 203416, 280371, 182005, 181936, 204719, 242096,
    86809, 30097, 120693, 75391, 213671, 123919, 155223, 80308, 48804, 102599, 248768, 229300,
    129340, 156856, 82477, 185079, 288970, 93099, 21840, 77457, 204656, 155200, 205032, 169242,
    1838, 71425, 83404, 72522, 138393, 21776, 29187, 52989, 50068, 54406, 110832, 121551, 225033,
    26890, 185949, 197115, 63442, 282779, 83276, 253750, 128387, 112474, 145858, 86088, 124976,
    182235, 41516, 63557, 138455, 274267, 34396, 87389, 3011, 141486, 151411, 40021, 259539, 2141,
    154906, 74929, 219596, 269042, 104974, 93618, 95543, 136774, 179252, 23381, 141403, 265402,
    62179, 240161, 86522, 37483, 37567, 41394, 40657, 2773, 23521, 103420, 229433, 108973, 12385,
    259630, 32541, 37626, 143662, 81057, 152405, 111711, 144548, 124775, 224904, 4403, 204348,
    32977, 265597, 40987, 169436, 175736, 311613, 86748, 13577, 216920, 13591, 62866, 122646,
    63982, 180304, 169175, 188422, 154374, 13023, 83496, 119047, 86308, 86328, 214410, 169563,
    172423, 205071, 85990, 219471, 277936, 157977, 189252, 158010, 258870, 172516, 41328, 119208,
    12107, 158053, 41649, 204806, 62206, 63170, 41725, 246101, 249384, 186048, 86583, 206131,
    53987, 86598, 41753, 194094, 179294, 217192, 143638, 107931, 179318, 156976, 62553, 289070,
    103017, 193511, 242089, 124547, 12704, 145932, 279527, 13611, 122212, 4452, 11590, 78259,
    32565, 4623, 62970, 252529, 41830, 4709, 319772, 64151, 158912, 105536, 191529, 103591, 97907,
    218309, 315259, 310169, 322985, 105896, 322831, 286604, 14549, 42095, 182434, 263907, 280589,
    132453, 242474, 256553, 159411, 64803, 249317, 322701, 235181, 289173, 282885, 14650, 313987,
    308557, 166932, 268100, 296110, 256456, 164278, 296529, 282627, 144368, 5596, 148012, 108217,
    84177, 327771, 314344, 322477, 322855, 125383, 264171, 87867, 249643, 225728, 320255, 98635,
    132763, 274580, 155471, 257937, 190067, 186553, 301244, 176432, 233067, 103707, 106363,
    293242, 98797, 80052, 164425, 293002, 174174, 283640, 168551, 132975, 207221, 191903, 160112,
    322888, 184904, 133235, 176701, 323325, 141963, 269705, 295785, 309995, 274727, 309399,
    172978, 43042, 274924, 220405, 274098, 250610, 94059, 235616, 92088, 276919, 250804, 149001,
    177341, 266117, 293385, 118410, 28105, 126400, 247055, 276966, 31183, 7057, 271586, 251992,
    292860, 267348, 275947, 113556, 241472, 144004, 255038, 170743, 161016, 31228, 161073, 133981,
    95016, 230813, 243080, 275225, 7236, 182866, 122874, 296583, 136908, 258971, 289533, 244179,
    255139, 138069, 328092, 183004, 322569, 89642, 281122, 217398, 16998]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [155869, 185244, 319184, 307251, 142083, 264623, 140898, 134426, 7631, 179796, 187655, 245002,
    81625, 17140, 168321, 17167, 114560, 7764, 44430, 155908, 164919, 114652, 284053, 38304,
    17391, 143428, 227030, 149615, 320360, 46672, 17468, 114716, 255604, 280174, 44658, 245746,
    17616, 293675, 258439, 202052, 134660, 90134, 280218, 7884, 319312, 252352, 308376, 127190,
    134711, 149897, 260957, 281515, 289627, 327440, 235524, 258523, 177977, 119621, 58037, 293697,
    227249, 195917, 322201, 317784, 44889]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [204287, 20139, 8101, 20097, 25300, 69949, 212487, 85093, 49457, 75036, 206544, 25412, 25516,
    143019, 59191, 236040, 51985, 81948, 108590, 25918, 277985, 91145, 70295, 76731, 39491,
    118565, 168693, 25719, 70328, 306324, 217466, 45753, 59670, 59648, 109832, 241243, 154619,
    29084, 247955, 31919, 51674, 219, 8521, 121708, 27733, 181835, 141186, 70407, 145626, 38809,
    145344, 20912, 136590, 79278, 189010, 123726, 29408, 1325, 107557, 144998, 70465, 951, 21359,
    82915, 21260, 240186, 21065, 9573, 218534, 84967, 1040, 118220, 79343, 198632, 168281, 70797,
    70810, 21148, 45936, 35936, 120032, 70597, 283450, 86146, 54417, 123894, 10133, 173855, 23099,
    173941, 53564, 4300, 174942, 151135, 104603, 198709, 27405, 47338, 1435, 52746, 52485, 131125,
    151324, 46214, 203400, 258766, 91406, 175206, 10318, 137242, 265544, 146810, 286548, 52998,
    53452, 27794, 77232, 86237, 207422, 84983, 13191, 53781, 117093, 2632, 240286, 12414, 257005,
    147165, 237770, 168520, 295607, 61761, 311394, 48316, 184541, 199735, 192762, 145670, 116778,
    25952, 120073, 212515, 123783, 1977, 205940, 29164, 86121, 61220, 199031, 146727, 25892,
    13024, 61317, 61341, 135953, 165521, 146128, 111376, 141532, 100771, 63750, 116542, 232224,
    13790, 142292, 41673, 124109, 72806, 91660, 213593, 191483, 29379, 167320, 155038, 93749,
    33869, 236080, 138674, 254079, 4155, 186076, 4329, 111136, 169410, 32558, 12570, 49039, 82331,
    27943, 155341, 248409, 33964, 125063, 205184, 175892, 47839, 322907, 148076, 297745, 65661,
    91914, 253293, 192965, 188637, 88384, 42901, 269771, 266223, 258120, 278474, 250660, 262276,
    43756, 126217, 201424, 271614, 319163, 299961, 167619, 161272, 130840, 215466, 226856, 164884,
    161626, 201687, 134347, 314121, 241489, 24650, 177590, 234081, 17222, 282192, 327647, 129769,
    7851, 78771, 49259, 136537, 279895, 263571, 174552]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [32249, 8146, 20170, 26307, 20221, 98, 20357, 92991, 8253, 25541, 74696, 184430, 1658, 95128,
    108564, 136650, 35531, 207908, 219228, 39358, 224153, 145406, 59714, 107497, 228222, 213121,
    248594, 31759, 91164, 1263, 96034, 84869, 27724, 151789, 48081, 137193, 136073, 190588,
    120055, 266645, 272388, 141566, 145889, 12698, 198539, 8749, 48406, 21339, 1512, 93346, 93049,
    26350, 1340, 28614, 198756, 142523, 107611, 10885, 2147, 191070, 207406, 189901, 122549,
    112185, 172503, 55044, 111643, 22669, 147600, 86075, 156551, 269463, 181216, 65443, 301929,
    326005, 88381, 264465, 282732, 213497, 251245, 267533, 266003]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [207109, 92289, 49433, 32249, 20221, 8253, 184430, 92987, 74696, 204291, 219228, 142177, 102650,
    45807, 118226, 145406, 59714, 48081, 109821, 31759, 96034, 9172, 96053, 60087, 189030, 223403,
    136073, 213121, 81084, 147600, 22771, 21339, 1512, 47220, 93049, 145531, 26350, 978, 1340,
    142523, 151924, 222386, 145824, 136598, 266645, 136335, 41775, 4304, 147627, 86075, 143516,
    269463, 139547, 301929, 284867, 316229, 282732, 89524, 318978, 142770, 212403, 211617, 226992]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [207109, 49433, 32262, 32292, 26307, 26026, 20721, 219218, 245084, 25489, 102650, 118226,
    137136, 70285, 60087, 109821, 168730, 1023, 96034, 39687, 96053, 223403, 147452, 213121,
    27808, 2518, 62619, 1512, 1263, 93346, 1145, 93049, 102354, 145531, 52717, 50914, 189030,
    35282, 60835, 107611, 116837, 136598, 136335, 108937, 232164, 96642, 229464, 86075, 104205,
    156551, 284867, 166345, 282732, 89524, 212403, 7790]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [32249, 8146, 20170, 26307, 20221, 20357, 82769, 92987, 184430, 108564, 25848, 193428, 1658,
    20721, 136650, 120315, 38889, 35531, 95128, 219228, 39358, 224153, 145406, 48081, 142666,
    213121, 248594, 145889, 1263, 96034, 84869, 151789, 136073, 120055, 141566, 281644, 59165,
    48406, 93346, 50914, 1340, 198756, 35282, 142523, 60835, 137193, 198905, 107611, 191070,
    71323, 136598, 207406, 169550, 272388, 122549, 55044, 4015, 111643, 22669, 131733, 152524,
    269463, 88381, 258155, 298229, 264465, 224008, 251245, 155987]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [204287, 8103, 207109, 20097, 49433, 25300, 69939, 32292, 85093, 32262, 206544, 25516, 212487,
    39483, 109821, 236040, 79181, 75891, 81948, 277999, 39233, 91145, 102650, 70295, 218099,
    118565, 39491, 245084, 219218, 306324, 219, 143019, 207908, 51674, 59191, 25489, 76731, 70328,
    1325, 39687, 123726, 217466, 29408, 118226, 80512, 60087, 21031, 21260, 145626, 145344, 20912,
    136590, 51460, 145670, 1040, 102354, 96053, 145481, 241243, 185638, 20805, 47338, 1435, 70674,
    70810, 35936, 52746, 206510, 137136, 110228, 189030, 189020, 951, 104603, 1512, 247955, 79343,
    198632, 93049, 70797, 21148, 53126, 47348, 145448, 151324, 25974, 46214, 218534, 91406,
    147452, 25892, 10133, 240286, 4304, 32323, 21339, 151135, 35631, 1145, 145531, 25952, 27689,
    26350, 131125, 203400, 283450, 198758, 223403, 145701, 144072, 53174, 116837, 206738, 53452,
    123894, 145824, 77232, 165521, 136598, 111412, 2632, 41775, 163705, 294578, 81084, 147600,
    62619, 207429, 61761, 104205, 248409, 82923, 47220, 50911, 116778, 21232, 1416, 52717, 26070,
    52485, 212515, 123783, 93542, 258725, 1977, 141463, 86121, 61220, 151399, 151924, 239927,
    21809, 265548, 207380, 77990, 94520, 222386, 54417, 146128, 136335, 224476, 141532, 214218,
    29704, 231500, 129426, 232224, 108937, 169345, 53781, 117093, 131655, 96471, 184016, 53912,
    93749, 191289, 102439, 26803, 261650, 4022, 244756, 40725, 51391, 158637, 51169, 72833,
    147165, 199317, 147627, 4329, 81088, 40335, 182319, 229464, 86075, 166133, 27628, 157008,
    125063, 298679, 175892, 14523, 214852, 273531, 217333, 191693, 322907, 301929, 65661, 284867,
    91914, 258120, 280963, 277529, 166345, 250660, 309323, 43756, 249040, 166369, 229922, 282732,
    126629, 183858, 300340, 167619, 212230, 215464, 318978, 164884, 212403, 211617, 205721, 7790,
    234081, 226992, 296604, 7851]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [20139, 92289, 108590, 49457, 142177, 59670, 74696, 1162, 70285, 121708, 31919, 59714, 1180,
    51663, 204291, 25412, 145406, 181835, 213121, 141186, 214112, 70407, 92344, 8521, 25918,
    168281, 240186, 70465, 120032, 130384, 154619, 173497, 173855, 4300, 29084, 118220, 27405,
    120073, 21065, 70597, 138377, 146727, 175206, 190588, 26546, 207422, 191483, 155038, 33869,
    236080, 55418, 49039, 143516, 27943, 192965, 274673, 276447, 316229, 277764, 319163, 142770,
    294551, 314121, 282192, 180536]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [20139, 92289, 168012, 84757, 35853, 20275, 59003, 59670, 74696, 1162, 193428, 59714, 1180,
    51663, 28321, 204291, 115880, 20366, 443, 25412, 145406, 969, 141186, 70285, 70465, 168730,
    151958, 76711, 214112, 29084, 92344, 9229, 118220, 168281, 109993, 76024, 28761, 198851,
    60835, 146727, 26546, 207422, 217699, 111592, 40716, 290749, 35273, 22718, 208308, 143516,
    290355, 103605, 5489, 5542, 284888, 192965, 191869, 274673, 142770, 294551, 282192]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [92289, 47073, 168012, 39202, 35853, 84757, 76736, 35910, 20275, 59003, 1180, 28321, 115880,
    25412, 8484, 193428, 245622, 52616, 151105, 969, 92344, 20366, 443, 76024, 45981, 143033,
    21065, 181835, 168730, 35282, 290749, 22718, 204291, 26026, 223589, 77375, 9229, 228227,
    142528, 26546, 241904, 81013, 35273, 311394, 27943, 285364, 105956, 179453, 5542, 191869,
    294551]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [20139, 92289, 145121, 84757, 35853, 108590, 26307, 20275, 59670, 35910, 20721, 193428, 121708,
    443, 45753, 59714, 181835, 168730, 969, 27808, 49457, 141186, 70407, 8521, 70168, 25918,
    120032, 175206, 151539, 76711, 9229, 118220, 93346, 50914, 1180, 978, 120073, 144998, 244431,
    154619, 21065, 142528, 60835, 173855, 207422, 33830, 191483, 33869, 168520, 100989, 311394,
    27943, 191869, 161626, 302488, 282192]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [8103, 49433, 47073, 25300, 145121, 84757, 32292, 32262, 28304, 203148, 25516, 51682, 26307,
    35853, 238, 219, 51727, 35910, 212487, 525, 123726, 370, 143019, 32749, 28321, 75891, 25489,
    76711, 102650, 153970, 76736, 8484, 245084, 245622, 74617, 142175, 163134, 443, 219218,
    118226, 201, 306332, 92795, 193428, 1325, 39687, 21144, 21260, 48566, 20805, 26026, 53126,
    96053, 145481, 60087, 21030, 151105, 20966, 145672, 145531, 45981, 143033, 914, 241243,
    244431, 21065, 136590, 142666, 26428, 74646, 71194, 93346, 47722, 47348, 76024, 151324,
    129313, 92438, 198756, 142243, 77232, 27808, 35655, 70168, 151135, 145448, 46214, 123783,
    110228, 189030, 181835, 189020, 168730, 128981, 969, 35282, 102716, 124189, 223403, 147452,
    172256, 131329, 136598, 59191, 77375, 9229, 154785, 116335, 1145, 93049, 102354, 244793,
    52717, 45936, 218176, 198659, 154664, 951, 207166, 61211, 166630, 175206, 183691, 204470,
    77961, 83479, 147481, 286548, 123894, 10526, 29704, 146324, 225003, 4022, 158637, 72833,
    232164, 81088, 104839, 207429, 77332, 22850, 41123, 22909, 21339, 47220, 82424, 143769, 61869,
    145701, 166195, 239927, 21809, 221705, 310450, 116837, 11716, 206738, 135953, 71323, 217517,
    246355, 23326, 136335, 119175, 61600, 108937, 224598, 137341, 131655, 2632, 208292, 102948,
    124397, 53912, 93749, 2762, 244756, 191363, 51391, 263683, 163705, 199090, 266707, 51220,
    12414, 50112, 147627, 229468, 168520, 100989, 131733, 83286, 174942, 311394, 27943, 37115,
    62885, 12813, 51070, 30610, 257188, 87397, 260738, 14037, 37177, 208765, 175892, 242458,
    246455, 108665, 214852, 273531, 105956, 276592, 191693, 132633, 281728, 269090, 179453,
    274514, 225655, 194078, 310695, 181216, 233023, 91914, 191869, 193900, 306833, 98837, 106508,
    28028, 209633, 277529, 166345, 317629, 250660, 256486, 209723, 73664, 166369, 201428, 160789,
    257148, 302095, 56837, 316976, 324982, 67433, 67487, 300340, 167619, 277019, 215455, 325618,
    130200, 328205, 153365, 275388, 268412, 126899, 210120, 7694, 153465, 7790, 226992, 76538,
    177881, 121963, 17823, 258529, 38338, 135761]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [207109, 69939, 58986, 70295, 81948, 206544, 104148, 39491, 76731, 145344, 207133, 219200,
    217466, 70328, 118565, 21021, 51674, 45753, 74803, 47338, 228227, 51460, 224503, 4304, 192762,
    82915, 21232, 1416, 110053, 120032, 20912, 191222, 25892, 53452, 173855, 151539, 104205,
    29408, 1023, 79343, 1180, 35936, 52746, 1615, 185673, 188946, 185638, 258725, 142528, 129696,
    146105, 3456, 23452, 222663, 96471, 143149, 87017, 102439, 48972, 40725, 48162, 147165, 4329,
    225072, 61761, 249855, 206812, 276788, 63009, 236811, 181145, 322907, 148076, 65547, 65661,
    284867, 139622, 269771, 126217, 282732, 170982, 122849, 215466, 164884, 7851]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [20083, 31, 207109, 69939, 47948, 49814, 39202, 20275, 196961, 206544, 39491, 168012, 219200,
    207908, 20366, 118565, 228227, 26109, 51460, 4304, 8360, 8899, 102898, 47338, 110053, 48162,
    118796, 104205, 115880, 467, 223589, 21228, 29408, 82923, 184474, 79343, 21232, 26324, 1180,
    52616, 253530, 206510, 154653, 258725, 146811, 102439, 41775, 40725, 87304, 81013, 294578,
    22718, 61761, 249855, 55488, 62912, 29392, 63009, 285364, 5542, 322907, 65661, 284867, 323168,
    256375, 240964, 252686, 142033, 164884]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [20083, 31, 74551, 49814, 33438, 20275, 39202, 196961, 196921, 168012, 277983, 8360, 197996,
    224041, 115880, 184055, 207908, 20499, 20580, 20366, 467, 102898, 35644, 1335, 82459, 224219,
    237495, 86140, 166646, 8899, 228227, 165780, 100509, 11120, 55293, 23572, 4304, 118796,
    104205, 184474, 26324, 141255, 28733, 1180, 145562, 269125, 1235, 80255, 221672, 146811,
    146105, 287177, 229549, 85913, 102439, 41775, 72158, 242194, 204940, 117422, 54121, 276788,
    41550, 62912, 13689, 112705, 65547, 323168, 256375, 277369, 130448, 238559, 252686, 142033,
    129670]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [20083, 31, 74551, 35857, 49814, 39202, 196963, 206544, 25588, 20499, 20580, 145235, 82459,
    207133, 45753, 131108, 237495, 86140, 467, 26324, 1235, 80255, 173490, 145734, 107611, 55293,
    104205, 74803, 192762, 141255, 28733, 1180, 123883, 52746, 269125, 221672, 146811, 53452,
    146105, 29572, 287177, 229549, 85913, 40275, 87017, 256057, 242194, 33918, 117422, 54121,
    276788, 41550, 13689, 61844, 261949, 65547, 256375, 179740, 326261, 129670]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [8101, 47073, 20221, 58986, 20637, 26307, 219200, 35531, 75036, 49457, 20338, 74617, 206544,
    219, 370, 8484, 109832, 8521, 261482, 136650, 104148, 48407, 25848, 304246, 76736, 35655,
    1325, 185622, 201, 45753, 59191, 51674, 120315, 198688, 70328, 70168, 218176, 102582, 257322,
    252453, 74803, 116335, 93346, 1615, 241243, 36188, 189030, 279477, 142666, 79937, 30023,
    192762, 92438, 181835, 168730, 151539, 71194, 145531, 142673, 45936, 39687, 52746, 76947,
    21021, 21065, 82657, 218534, 173855, 136598, 59165, 145670, 1040, 77808, 157614, 80447,
    154664, 951, 198756, 35282, 224529, 266623, 23099, 10526, 109967, 102354, 9172, 131108,
    198659, 107557, 120032, 198851, 301033, 124189, 3164, 166630, 145701, 175206, 107611, 261138,
    25892, 146105, 240979, 169550, 77332, 77375, 168843, 21648, 47220, 244793, 120073, 258766,
    39960, 29164, 3193, 131154, 77960, 36209, 146810, 52998, 261076, 110686, 71323, 2305, 54417,
    123894, 136335, 29704, 91631, 248718, 146324, 225003, 143825, 108959, 33889, 254079, 163705,
    145029, 96642, 147165, 34346, 107984, 229464, 237771, 168520, 77718, 131733, 219489, 92782,
    27943, 96852, 206812, 276788, 41123, 51070, 230974, 211414, 249183, 61869, 258725, 95504,
    1977, 131171, 239927, 199446, 207380, 11759, 146128, 29572, 173963, 214309, 30278, 180948,
    137341, 117093, 2531, 142292, 131655, 124101, 216911, 55044, 91660, 102948, 278142, 263803,
    124397, 29377, 103328, 93749, 102439, 48972, 214372, 244756, 40725, 26835, 51391, 138701,
    105239, 256057, 51220, 50112, 186076, 147627, 46385, 240948, 143078, 130010, 169410, 32558,
    152524, 311394, 112631, 167273, 93815, 96878, 260738, 63000, 105476, 97745, 11639, 97802,
    87422, 208765, 266799, 242458, 261887, 263932, 219941, 132633, 261949, 98329, 303870, 322907,
    236300, 290925, 310695, 91914, 200622, 253293, 272569, 139695, 304615, 182592, 132919, 27018,
    172837, 269114, 287755, 269771, 76386, 266223, 309566, 177163, 298229, 256486, 262276, 126217,
    166383, 201424, 179740, 117622, 56837, 284729, 325108, 67433, 316427, 183837, 277051, 283406,
    217387, 122849, 182943, 161626, 270230, 326261, 121101, 135724, 7694, 189593, 24654, 7790,
    291211, 177636, 220971, 177692, 267543, 130242, 155969, 155987, 149836, 328147, 258529, 8037,
    295206]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [204287, 8146, 69949, 184430, 108564, 118146, 85093, 25412, 20170, 81948, 154542, 91145, 25516,
    254, 82769, 25719, 29084, 77111, 39491, 168693, 28304, 236040, 70295, 193263, 145352, 27519,
    48336, 39358, 59648, 38809, 20805, 25918, 306324, 193428, 59670, 29408, 27405, 52485, 27733,
    25969, 70465, 165780, 92351, 104603, 79343, 198632, 47338, 1340, 38889, 240186, 230398, 20912,
    185718, 4300, 21359, 120352, 1263, 84869, 110306, 151324, 145626, 46214, 204136, 217123,
    52540, 9573, 79278, 9833, 77412, 218698, 32937, 137242, 3376, 216350, 167320, 4155, 22669,
    174942, 199735, 198709, 116778, 131125, 212515, 123783, 110200, 41623, 41171, 86146, 154887,
    286548, 191070, 61341, 203562, 135953, 120055, 131329, 53564, 84967, 71904, 272388, 122549,
    71997, 141532, 86412, 93151, 29852, 276751, 155038, 236144, 236080, 4177, 120756, 23580,
    199126, 295607, 61761, 48316, 145889, 184541, 295246, 205184, 175892, 319489, 167448, 322439,
    321310, 273530, 65661, 264182, 204495, 236395, 167619, 126696, 224008, 283987, 314121, 241489,
    234081, 251245, 44508, 49259, 305703, 46711, 263571]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [204287, 49433, 25300, 145121, 69939, 118146, 85093, 32262, 35910, 238, 32292, 254, 81948,
    74646, 163134, 79181, 25516, 443, 102650, 39491, 51682, 212487, 70295, 154619, 203148, 118565,
    219218, 306332, 96053, 123726, 240412, 20805, 82769, 193428, 245084, 145481, 145344, 136590,
    25489, 26026, 29408, 247955, 79343, 21148, 21260, 38809, 60087, 20912, 189010, 223403, 25918,
    104603, 47338, 35936, 110306, 145448, 52485, 151324, 145626, 46214, 144998, 244431, 128981,
    185638, 289002, 144072, 243979, 22669, 76711, 143019, 21359, 9229, 198632, 93049, 52717,
    85457, 123783, 52540, 110200, 110228, 143769, 77412, 142528, 147452, 198945, 137242, 286548,
    53452, 77232, 84967, 141532, 214218, 2632, 167320, 2762, 236080, 12414, 232164, 62619, 100989,
    295607, 174942, 30588, 61761, 104205, 249841, 156551, 142333, 175892, 214852, 273531, 257356,
    84137, 181216, 246530, 65661, 284867, 264182, 191869, 277529, 250660, 282732, 167619, 215466,
    234081]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [31, 20083, 49433, 74551, 32262, 238, 32292, 153970, 35910, 254, 74646, 25588, 25516, 123726,
    79181, 196963, 163134, 443, 203148, 51727, 20499, 36723, 82769, 145352, 77111, 32749, 219218,
    92795, 51439, 102389, 80255, 143019, 212487, 20805, 27519, 48566, 110094, 151105, 26026,
    306332, 9229, 21144, 96053, 165780, 26428, 86140, 22909, 193428, 20818, 154785, 123883, 9163,
    914, 27410, 1235, 969, 173713, 173490, 243979, 32937, 182110, 232164, 207429, 41550, 25489,
    76711, 45981, 75163, 85633, 21809, 61916, 279494, 286548, 135953, 77232, 287177, 229549, 2762,
    236144, 129802, 191363, 12414, 23580, 139017, 30588, 156551, 208224, 62885, 2970, 37798,
    257188, 61844, 214852, 191693, 304567, 257208, 125453, 277529, 277563, 286515, 177292, 122824,
    160789, 257148, 238559, 316976, 275388, 7634, 210120]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [74551, 35109, 35165, 51566, 32262, 108564, 107447, 70001, 20499, 196963, 74646, 145261, 33516,
    163134, 150887, 95148, 8900, 219270, 25489, 77111, 76816, 59603, 48566, 25969, 145352, 28304,
    32749, 26040, 51439, 59648, 27699, 38889, 9167, 80255, 31964, 443, 1263, 59579, 1340, 123883,
    165780, 123818, 102389, 110094, 79278, 82769, 27519, 92795, 116778, 230398, 20912, 27410,
    168394, 9573, 60811, 185718, 22908, 322, 76711, 219218, 306332, 39283, 120352, 80259, 9229,
    154785, 76832, 1416, 110306, 204136, 38809, 85457, 110228, 9769, 277689, 1235, 33312, 75163,
    143129, 208138, 85633, 244589, 110872, 191070, 135953, 71904, 216350, 119175, 168506, 22669,
    207429, 41550, 198527, 193428, 28733, 212525, 1494, 144443, 236937, 77849, 243971, 86146,
    91241, 175258, 32937, 204991, 143057, 154887, 11196, 122368, 86378, 272388, 122549, 71997,
    23366, 2762, 236158, 129802, 143173, 23580, 32997, 249841, 48316, 222985, 145889, 158476,
    86762, 208224, 29392, 146615, 2970, 152716, 117440, 83956, 61844, 85008, 319489, 167448,
    322439, 23824, 142966, 6858, 277563, 286515, 122824, 160789, 238559, 312296, 133944, 143410,
    161292, 224008, 238824, 275388, 190221, 17043, 283987, 190228, 294110, 46711, 263571, 28230,
    76602, 17910]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [31, 20083, 74530, 240046, 74551, 47073, 35857, 20189, 35172, 32262, 28304, 166037, 203148,
    32292, 20311, 76736, 201, 28395, 95480, 150790, 26307, 224043, 443, 74646, 25489, 20580,
    51155, 94168, 370, 32749, 20499, 70168, 102650, 50753, 102339, 193978, 154498, 82754, 39463,
    196963, 51439, 76816, 236927, 306332, 27519, 74657, 163134, 39303, 92795, 150887, 120315,
    279984, 10030, 80255, 237495, 252453, 10045, 70497, 39687, 79937, 80238, 22150, 102354, 45936,
    82459, 52501, 48566, 1615, 269125, 138231, 184484, 222695, 1235, 21648, 141255, 21532, 75961,
    21482, 212311, 116335, 93346, 244793, 82416, 59909, 82997, 46187, 1569, 9163, 218176, 165780,
    154785, 47348, 145448, 92487, 240187, 10061, 46201, 48469, 123883, 224219, 33592, 102597,
    52717, 9172, 1494, 21030, 137926, 71194, 21207, 54240, 198777, 94599, 223829, 45981, 156847,
    110283, 124189, 283520, 198887, 138395, 243971, 86140, 77885, 147452, 204705, 239927, 248674,
    53222, 156725, 29187, 276484, 211337, 83155, 80871, 168167, 71323, 53014, 235732, 301204,
    3521, 151559, 155221, 55253, 55270, 32967, 236158, 129802, 55333, 54059, 61664, 242194,
    129396, 242253, 158428, 218130, 147165, 103470, 46385, 104839, 97462, 236979, 4403, 77375,
    204136, 83404, 248768, 151386, 1956, 129340, 206601, 175206, 173743, 86146, 204991, 50047,
    75287, 213480, 1822, 310450, 190590, 146105, 168963, 172000, 276717, 129417, 10512, 246355,
    48644, 146324, 2762, 55293, 143825, 62334, 46329, 208570, 259628, 137276, 121551, 79445,
    22018, 213732, 175702, 147627, 207429, 82036, 168424, 168520, 182329, 104881, 199723, 12704,
    97679, 83873, 78259, 62933, 146631, 152716, 73078, 52476, 207166, 39911, 71754, 74892, 22969,
    173490, 145734, 11654, 86170, 124058, 208138, 261138, 2054, 38950, 135945, 154906, 241255,
    266272, 129722, 205032, 74929, 77997, 144991, 61966, 40494, 287177, 229549, 138240, 29025,
    80308, 147519, 163395, 190724, 285917, 231332, 146950, 116497, 318438, 217294, 128285, 29299,
    36803, 206135, 214476, 146353, 131518, 244756, 117249, 26835, 96555, 145029, 224904, 77718,
    179043, 77332, 13545, 283549, 169436, 30578, 32997, 41471, 175736, 311394, 124990, 108037,
    76328, 269374, 208224, 54121, 206812, 41123, 41550, 292841, 72352, 30610, 174018, 248573,
    13689, 23711, 27001, 211414, 249302, 55702, 71653, 11639, 145954, 261563, 189294, 236117,
    274213, 241370, 80639, 11219, 184545, 123631, 128259, 237521, 33754, 288701, 224556, 54648,
    263683, 130580, 223420, 193267, 143078, 112457, 296868, 263808, 298624, 166125, 246148,
    138845, 61839, 276788, 96878, 4644, 83895, 55693, 97745, 83956, 26297, 5350, 261887, 249317,
    314575, 214865, 64912, 322439, 290893, 289190, 274486, 280632, 209043, 98452, 5638, 5648,
    301904, 191735, 65297, 14907, 182484, 301936, 65547, 233023, 148252, 303698, 65709, 106339,
    103707, 148310, 253275, 143282, 268615, 254571, 87987, 168551, 109724, 302001, 144784, 191968,
    144257, 287755, 269818, 302375, 282700, 31108, 327509, 259851, 254701, 316186, 269832, 141970,
    203805, 24321, 249001, 136389, 249016, 302892, 6618, 50441, 36278, 126010, 43483, 28028,
    80108, 15950, 193395, 6847, 265754, 277563, 88715, 260447, 286167, 88800, 264499, 285568,
    93242, 133784, 78627, 272819, 160789, 28105, 16285, 28158, 302124, 298775, 67289, 197170,
    256793, 286822, 157178, 275211, 239682, 321978, 277149, 210033, 280310, 149210, 323099,
    320209, 323117, 89642, 44223, 275388, 89750, 190221, 270242, 190228, 73959, 268412]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [135724, 187655, 210120, 293604, 308956, 236766, 212403, 114591, 328218, 315593, 197395, 251252,
    210194, 285678, 264722, 153472, 190251, 89960, 308005, 265189, 256427, 121152, 134585, 255590,
    140993, 127125, 243432, 293669, 121189, 153665, 282240, 155985, 47890, 210290, 204018, 134753,
    78824, 177977, 302162, 202240, 270562, 129670, 46832, 248193, 293825, 134988, 263406, 181450,
    245889, 300214, 265015, 265038, 311575, 227619, 79058, 324437, 135043, 241315, 256255, 252447,
    279413]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [38696, 35109, 51566, 25349, 20221, 79156, 8162, 51816, 49457, 123726, 35910, 154540, 141181,
    76711, 31731, 35231, 20637, 20654, 59050, 70088, 189167, 59142, 45753, 36547, 213068, 154573,
    82817, 8828, 145261, 36407, 33516, 25668, 59508, 8671, 102766, 28733, 80538, 31964, 79188,
    79922, 131073, 104500, 213098, 198527, 59191, 8484, 39860, 77147, 123818, 118617, 39418,
    49804, 59579, 212500, 21065, 33312, 28972, 193428, 39744, 8952, 168061, 156656, 168394,
    157556, 21557, 110094, 75036, 115991, 245968, 145531, 142673, 212525, 107611, 9325, 100427,
    85359, 25751, 271065, 154664, 27478, 235699, 72522, 74904, 23086, 182110, 87027, 235076,
    208216, 37626, 51070, 74803, 192762, 76832, 79332, 45920, 212088, 70926, 76136, 131108, 59603,
    26358, 21293, 156829, 198659, 39960, 203416, 3154, 87189, 82477, 102869, 198939, 151411,
    102779, 191325, 61289, 147481, 221672, 266721, 40464, 110686, 30097, 1838, 46294, 189316,
    189969, 123919, 123925, 21908, 48817, 167337, 46341, 111622, 51391, 158654, 224885, 311613,
    112648, 55578, 97699, 109967, 47220, 208103, 198680, 110188, 75163, 154868, 110565, 36209,
    268748, 146847, 216332, 130558, 261076, 75391, 146128, 213671, 80605, 29572, 173963, 10540,
    240997, 10575, 208086, 104674, 121754, 122629, 206539, 225003, 87017, 80972, 254079, 199090,
    63346, 22680, 143173, 112372, 96660, 132084, 40335, 222378, 240455, 240948, 130010, 27943,
    154176, 145932, 103528, 93519, 41516, 71182, 111976, 13611, 55631, 87389, 41830, 41163,
    260738, 5148, 61844, 242458, 196446, 64910, 235181, 223136, 176177, 179413, 254278, 191695,
    308557, 148076, 305172, 225728, 300632, 309507, 209203, 304615, 132919, 15111, 172837, 125453,
    133032, 139717, 209280, 191967, 66004, 176617, 125499, 213023, 140303, 246879, 253304, 170584,
    120983, 166383, 130166, 295114, 293406, 302102, 56837, 84460, 273643, 316427, 270230, 288473,
    243168, 326261, 307251, 263352, 149531, 309687, 276219, 227030, 300972, 161832, 263609, 46711,
    174540, 327035, 57856, 319312, 252352, 149897, 258523, 17910, 44889, 141142, 78876, 213975,
    45132, 99577, 202744, 178328, 313188, 265055]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [8, 27256, 54, 35165, 71, 32226, 52136, 70537, 8565, 76670, 20338, 28379, 8900, 25969, 36687,
    118956, 660, 241243, 9769, 178954, 29491, 219, 142175, 204558, 1450, 75344, 8521, 82769,
    95148, 145235, 9229, 27674, 74820, 22163, 52899, 939, 154846, 83151, 143129, 197030, 138793,
    63982, 189198, 120073, 91474, 28892, 95504, 29164, 151156, 91241, 32937, 211320, 191070,
    235030, 110832, 191268, 23521, 96642, 193511, 242089, 40987, 86088, 295246, 279527, 158476,
    62866, 34396, 146615, 54143, 3011, 54196, 319489, 208982, 14690, 51102, 23824, 314344, 301957,
    317626, 126217, 201424, 287881, 328092, 262526, 282165, 283987, 202052, 28230, 317784]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [27256, 49433, 79181, 197996, 74579, 76670, 219, 8565, 153970, 52136, 184055, 25516, 93269,
    70242, 26390, 115821, 20338, 51769, 142175, 52746, 241243, 9769, 36687, 118956, 85111, 467,
    660, 145493, 939, 25823, 33549, 145235, 1450, 76024, 82282, 154653, 178952, 84757, 203174,
    212487, 9229, 145542, 21144, 22163, 39797, 96053, 100614, 26428, 75344, 53091, 232164, 33188,
    70670, 120073, 91474, 92438, 95504, 10279, 181936, 203534, 48804, 37302, 60643, 54683, 96320,
    53974, 97270, 41394, 86598, 166098, 23521, 256057, 206447, 236186, 96642, 193511, 213613,
    105402, 62866, 34396, 63982, 5082, 152687, 3011, 257188, 159411, 214852, 148012, 314344,
    301957, 186553, 182592, 209723, 43710, 179740, 328092, 17672, 267612, 281319, 19049, 19069,
    35006]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat := [8089]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [8089]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [38696, 49433, 49814, 141159, 74579, 79181, 51816, 123726, 76670, 20419, 197996, 25823, 35910,
    115821, 33549, 20338, 25588, 59142, 25516, 76711, 8275, 31731, 123738, 150901, 143019, 85111,
    467, 59050, 153970, 70088, 79248, 79188, 51727, 189167, 185608, 154573, 118956, 181814,
    120013, 70242, 59970, 84757, 184055, 25479, 8565, 141181, 59508, 142666, 131006, 196921,
    36407, 939, 8671, 26324, 82282, 26428, 59191, 59802, 26390, 203237, 969, 104508, 52232,
    212487, 59237, 193428, 222360, 8832, 184474, 52747, 92438, 178952, 8470, 35227, 20818, 115991,
    39744, 28733, 53126, 35644, 212525, 21065, 21144, 100427, 21557, 154664, 8484, 70876, 52395,
    9229, 47220, 157556, 70926, 145542, 96202, 203372, 76024, 85359, 1891, 26358, 154653, 27478,
    235699, 3183, 72522, 183691, 146811, 184510, 75344, 46294, 232164, 36547, 9325, 76832, 47722,
    118226, 212090, 39852, 52731, 228319, 38871, 82247, 25749, 96053, 156829, 198659, 100614,
    157681, 163484, 71764, 138478, 181975, 284612, 35682, 82485, 79696, 61289, 203534, 146052,
    221672, 75391, 100330, 60643, 53091, 181700, 121490, 248689, 23521, 55327, 87027, 51391,
    199285, 206447, 72833, 112372, 37626, 33918, 83276, 131733, 311613, 158131, 49109, 34396,
    41163, 260738, 61844, 178976, 208103, 70670, 30011, 145531, 1335, 35895, 151326, 1628, 143769,
    75163, 229300, 72453, 175234, 87189, 142243, 141486, 53204, 77961, 21848, 2090, 146030, 27774,
    11046, 212105, 83496, 53290, 52989, 83509, 75298, 173759, 3335, 128415, 280459, 146847, 11120,
    216332, 85861, 204166, 203562, 110686, 48114, 207855, 110727, 189720, 189316, 213671, 123919,
    80605, 173963, 62010, 241934, 26657, 48817, 11232, 10622, 167199, 131591, 37302, 54683, 96320,
    240268, 53974, 117215, 40275, 97270, 53985, 86992, 111552, 86598, 166098, 93749, 111040, 4022,
    111622, 4056, 235076, 199090, 158654, 22680, 26890, 217725, 32541, 289070, 100961, 81131,
    108012, 240948, 204338, 117422, 139017, 40987, 96777, 71182, 37115, 13611, 218563, 4482,
    121825, 12813, 111997, 22077, 146566, 5082, 152687, 3011, 62970, 41830, 112037, 14037, 203671,
    63000, 188422, 4709, 118387, 13771, 55733, 104279, 159411, 219941, 214852, 166911, 236271,
    308557, 109138, 304567, 266839, 198116, 309410, 314344, 186553, 190088, 191903, 246628,
    106508, 82349, 133519, 209633, 203868, 133609, 246879, 209723, 201412, 166369, 275088, 31185,
    294656, 292207, 213421, 126463, 67485, 153365, 288473, 287300, 243168, 264604, 307251, 315565,
    7694, 153465, 7790, 237403, 171097, 327035, 260920, 267612, 288079, 268666, 99475, 304181,
    99577, 202744, 115323, 35006, 296455, 69358, 287495, 135072]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [27256, 79156, 8162, 45753, 25349, 20366, 213068, 80538, 93269, 20805, 52136, 60087, 102766,
    51769, 82817, 145261, 59665, 277484, 110094, 36679, 142175, 8828, 85237, 49804, 39860, 156656,
    107611, 219218, 192762, 28684, 1450, 26094, 39797, 39659, 181936, 110832, 158637, 83304,
    51070, 203174, 145235, 1145, 91474, 110188, 271065, 173713, 203416, 244589, 206738, 135953,
    30097, 21908, 152124, 184451, 225003, 87017, 105239, 179318, 143173, 26867, 225037, 72198,
    81057, 63442, 144548, 185966, 213613, 122212, 62866, 62885, 63982, 87389, 257188, 261949,
    176617, 326261, 253005, 44889, 213975, 45132, 178328, 313188, 19049, 302929]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [8, 25300, 27256, 51576, 384, 20275, 33438, 20366, 80538, 8899, 109784, 47734, 25349, 219,
    277983, 184394, 207908, 52136, 82817, 60087, 20805, 109895, 1325, 71219, 277484, 219218,
    145271, 28684, 228227, 84841, 38802, 241243, 181936, 100509, 135953, 110832, 104205, 238,
    245972, 26057, 1145, 1450, 76136, 131125, 26094, 91474, 271065, 156656, 203416, 61211, 223403,
    204470, 53400, 286548, 206738, 122484, 131329, 85913, 175333, 203592, 41745, 102439, 158637,
    179318, 81057, 63442, 124775, 204940, 83304, 62885, 246184, 191693, 280665, 106160, 207566,
    38083, 252686, 44889]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [8089]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [8089]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [8089]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 30 m54 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [8089]
private theorem eq55 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, -4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [79156, 47073, 38696, 35109, 32226, 20206, 51566, 166039, 58978, 203148, 70001, 322, 224062,
    20580, 28836, 20401, 79190, 95480, 219, 49457, 76736, 20458, 51740, 82746, 75036, 59165,
    20497, 25567, 70088, 8484, 8535, 95831, 49918, 59130, 115892, 108564, 77111, 8521, 48336,
    75831, 49510, 28603, 8772, 28858, 59567, 39418, 8634, 39463, 33516, 20663, 39303, 8828,
    104462, 204558, 74820, 96200, 39860, 9172, 47348, 143752, 204136, 145261, 213068, 154573,
    8882, 28725, 142673, 206988, 102599, 244793, 76136, 131108, 8952, 189198, 120315, 145203,
    76832, 47322, 59579, 48566, 25969, 36495, 1023, 198680, 174733, 93007, 33312, 129093, 31964,
    74803, 10061, 59603, 9167, 52899, 85457, 847, 70489, 70597, 276364, 91305, 21307, 236937,
    102697, 145576, 1093, 121643, 120073, 217571, 144421, 118265, 77834, 80288, 198758, 9605,
    1255, 39687, 211201, 240807, 1665, 1494, 107557, 80538, 196326, 27478, 21188, 144443, 939,
    28972, 28614, 145723, 185763, 166529, 241944, 10575, 45870, 151586, 39797, 61157, 46013,
    39911, 101755, 124189, 39960, 203416, 87185, 156856, 72522, 143129, 173490, 154868, 29491,
    77885, 204705, 157755, 189054, 129703, 276484, 207090, 286397, 205032, 146128, 123919, 173963,
    96314, 26637, 217272, 190607, 21920, 85931, 228339, 96235, 157859, 152173, 217294, 123970,
    54648, 145962, 29164, 198887, 3193, 151156, 74913, 86146, 102777, 175258, 32937, 143057,
    110565, 154887, 94495, 83496, 213480, 204656, 26500, 266721, 11120, 74943, 169523, 274252,
    136319, 116428, 30099, 86237, 213671, 271507, 10540, 120490, 121485, 154742, 208169, 82010,
    290521, 214402, 272388, 63748, 185142, 34123, 245133, 211364, 97166, 266091, 32945, 224624,
    54983, 97234, 124351, 77552, 266696, 97564, 154425, 62897, 169137, 54143, 152716, 146673,
    91241, 25892, 110507, 36209, 129824, 261076, 110686, 224313, 29005, 189901, 246355, 21908,
    10558, 146268, 103120, 128425, 11340, 23366, 62093, 138614, 54856, 188463, 172516, 2653,
    34269, 246101, 163905, 80689, 185923, 278142, 144668, 124356, 37567, 276751, 40266, 41395,
    236080, 26867, 96642, 289056, 179024, 108012, 204338, 263200, 253748, 41463, 154147, 27943,
    104885, 145887, 76320, 145889, 295246, 87091, 122212, 22077, 146615, 55598, 47814, 55631,
    55671, 55693, 249712, 4736, 317844, 21825, 168169, 258778, 219596, 53686, 11909, 224477,
    199797, 62139, 163608, 223684, 135445, 53769, 36993, 184573, 2518, 91468, 249885, 103264,
    48140, 55142, 206539, 206135, 141596, 128432, 152239, 55289, 40657, 48682, 208568, 189062,
    26803, 182204, 131917, 194313, 87027, 81050, 105239, 129389, 199117, 40833, 23572, 122165,
    274238, 138749, 165879, 147178, 61719, 224850, 82641, 224893, 207429, 82036, 143078, 81144,
    112429, 143097, 32977, 47691, 138845, 12672, 55514, 207212, 97689, 49120, 139082, 27001,
    75428, 141397, 53726, 53737, 124646, 12073, 242152, 111524, 72122, 119908, 55167, 97295,
    87017, 245480, 46341, 244756, 131522, 137276, 62485, 143173, 244778, 12514, 61820, 77347,
    23711, 94270, 297729, 237833, 283367, 225105, 139141, 142336, 304327, 319605, 287467, 256648,
    236811, 296048, 269399, 14161, 315782, 254156, 141795, 328131, 105701, 237149, 98009, 87661,
    105753, 30835, 281676, 159136, 293064, 307717, 64528, 323268, 81271, 102468, 200242, 216942,
    222467, 328231, 14545, 249205, 147740, 238037, 196446, 64733, 237182, 322439, 313970, 14608,
    223136, 282885, 109661, 105956, 219980, 14717, 51102, 232851, 296110, 296113, 323284]
private theorem eq56c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [274496, 278291, 296528, 23824, 317527, 106151, 139556, 194078, 191735, 98528, 256113, 205328,
    328246, 125381, 197716, 14891, 174064, 191808, 174086, 179521, 244911, 106335, 317542, 176446,
    103686, 42559, 287685, 101168, 153025, 204235, 108335, 49174, 186582, 284358, 109419, 207223,
    139717, 251966, 209280, 176617, 125499, 207246, 284767, 133192, 216598, 73507, 81450, 229012,
    285438, 254635, 253409, 289957, 265656, 225997, 112851, 73576, 160290, 186718, 15521, 56332,
    136383, 176701, 323325, 194858, 278345, 261181, 278362, 291046, 324393, 265690, 311000,
    267152, 264243, 238284, 137603, 231419, 197960, 274850, 241080, 160509, 280963, 264353,
    166323, 164643, 16011, 195120, 130141, 262276, 245268, 250812, 246904, 313304, 122824, 28087,
    195291, 293387, 238545, 267280, 293406, 267309, 276967, 43926, 318266, 321412, 291493, 209847,
    197375, 309460, 140634, 84481, 143410, 215388, 236500, 262381, 307119, 255090, 185555, 236848,
    277611, 184711, 170967, 226732, 89226, 217379, 314974, 265921, 7295, 292273, 117758, 128646,
    313724, 114254, 126796, 44135, 155855, 328092, 311889, 275388, 265954, 297295, 167650, 57723,
    270324, 316658, 326261, 221079, 255395, 187797, 190267, 227030, 149576, 221091, 234128,
    264815, 308029, 90031, 265189, 263387, 323017, 161832, 140993, 177802, 228737, 46711, 258447,
    149822, 179898, 74083, 44704, 46782, 324576, 121967, 84665, 44756, 44790, 44827, 303367,
    17787, 121230, 218038, 210365, 58017, 119623, 321669, 134784, 17910, 135769, 141142, 202306,
    101207, 312332, 289656, 288483, 310758, 128795, 106654, 243458, 253089, 221131, 328266,
    300122, 58281, 312697, 99092, 262780, 122946, 106739, 243531, 165143, 127366, 227375, 18414,
    247465, 289726, 103922, 31473, 221225, 293806, 58510, 310535, 328277, 300191, 103973, 248494,
    328297, 162526, 183281, 297833, 69056, 255847, 190400, 259046, 117978, 222575, 180038, 265038,
    81787, 309770, 127730, 307638, 178365, 178379, 252376, 178392, 284161, 19074, 323400, 284219,
    227793, 320704, 308477, 19372, 243785, 311333, 202943, 192505, 323422, 227836, 185490, 303628,
    19552, 251703, 99872, 227891, 101549, 174707, 185330, 99962, 104078, 171704, 31626, 279079,
    121394, 216193, 58726, 156297, 198384, 150656, 119772, 239902, 279102, 45591, 19979, 302617,
    20030, 167986, 256344, 268065]
private theorem eq56c450 : m56c0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -2, 1) (1, 0,
  1) c56c450 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -2, 1) (1, 0, 1)
  (c56c0 ++ c56c450) = m56 := (fastChain eq56c0 eq56c450)
private noncomputable def c57 : List Nat :=
  [81880, 31657, 69902, 58957, 20221, 8146, 35168, 35165, 35857, 70032, 217039, 92305, 277661,
    20637, 51814, 51638, 28383, 236040, 74617, 33439, 20262, 184430, 31759, 70054, 115916, 49932,
    36547, 20877, 51922, 70168, 70328, 45714, 214113, 102339, 8471, 228192, 59262, 48011, 8238,
    273885, 20654, 8452, 82769, 8671, 248229, 47392, 104474, 59805, 36589, 193242, 153985, 168652,
    231921, 52375, 100348, 245954, 51972, 294989, 214135, 120352, 46214, 277669, 228277, 231282,
    25848, 275741, 39283, 143736, 26412, 21327, 82817, 36440, 71214, 109967, 206336, 21557, 28878,
    163306, 95921, 9901, 47990, 288241, 213098, 193428, 190758, 45782, 287167, 166491, 72674,
    121708, 59814, 33292, 31806, 91319, 85355, 183665, 151789, 196343, 33625, 146924, 120295,
    9206, 27405, 26323, 35895, 85387, 76752, 52822, 156656, 52180, 266272, 37282, 23107, 240997,
    21359, 46187, 1340, 110306, 29109, 145653, 184944, 218254, 185718, 246046, 31988, 166161,
    38979, 26641, 237521, 109582, 212587, 54605, 38844, 199022, 180457, 86412, 53848, 13833,
    30441, 12227, 158476, 9939, 47212, 60003, 70926, 59687, 21259, 116364, 26381, 75138, 143615,
    266630, 265276, 175206, 190572, 197084, 77102, 174849, 152130, 253985, 41634, 185096, 23255,
    205087, 230273, 12107, 100882, 229293, 34283, 91676, 228995, 248722, 124377, 81002, 78151,
    37062, 117340, 232259, 13534, 244046, 79721, 26961, 283549, 139055, 61788, 213621, 48707,
    163772, 280260, 269375, 167273, 147708, 22103, 96896, 41589, 112690, 5148, 230966, 192754,
    203351, 100604, 104208, 224239, 91225, 151395, 207175, 261138, 53193, 146044, 151994, 223917,
    310450, 248253, 208086, 217152, 146296, 95242, 232382, 138549, 172379, 216350, 71531, 29730,
    108919, 251905, 30335, 144641, 169615, 54869, 258870, 212997, 97223, 63170, 103254, 100928,
    172099, 55100, 2714, 47786, 48158, 117189, 280489, 48972, 111604, 111622, 62404, 61641, 30515,
    32541, 193511, 235752, 97444, 102130, 12456, 158678, 224906, 117397, 240948, 62666, 266746,
    266757, 199666, 111845, 175404, 48176, 232272, 102460, 222985, 83304, 41516, 216924, 141653,
    61839, 141666, 116733, 49102, 4513, 87389, 117440, 79752, 131544, 61844, 103563, 30775,
    164138, 139330, 237942, 87636, 5192, 5203, 139423, 129502, 101152, 306711, 276157, 42110,
    293104, 293127, 314295, 235181, 208974, 98225, 321310, 5440, 147887, 87829, 193879, 309897,
    316570, 233151, 225794, 321574, 236705, 327252, 5863, 305359, 235305, 176579, 122672, 172925,
    176713, 314069, 180509, 328317, 309566, 192358, 279203, 213768, 88816, 295370, 286334, 317960,
    238651, 187274, 106722, 74150, 282309, 192391, 171462, 68864, 178120, 258577, 325869, 245325,
    282351, 196782, 313180, 321995, 328323, 117998, 184311, 287481, 324168, 123041, 202988,
    128944, 273447, 298859, 282507, 302588, 289793, 320229, 267946, 91071, 213336, 45569, 247908,
    298900, 49876, 319702]
private theorem eq57 : m56 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -4, 3) (1, 0, 1) c57
  = m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [8120, 27251, 25259, 217014, 71, 20170, 95128, 109873, 198539, 123588, 203188, 231899, 150844,
    120421, 85125, 1368, 8416, 123612, 174825, 32773, 76643, 28446, 95148, 184919, 271065, 217480,
    217149, 35531, 457, 45807, 80259, 116778, 21293, 27733, 224283, 228412, 213593, 165708, 22163,
    28892, 116801, 70465, 116161, 118687, 259539, 55747, 108616, 34102, 197220, 283239, 76731,
    100404, 39524, 198641, 234910, 39505, 130388, 82657, 167286, 75213, 221688, 237513, 120520,
    246378, 62179, 34187, 240821, 2672, 48644, 155038, 302793, 56018, 199314, 12727, 185982,
    104953, 125172, 296511, 322756, 142958, 160198, 310728, 6079, 245845, 143328, 294776, 313157,
    202850, 279024, 213907, 19477, 249165, 128187]
private theorem eq58 : m57 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -8, 7) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [8120, 8162, 71, 173472, 95128, 109873, 59050, 154540, 51674, 95148, 35531, 85125, 181847,
    120420, 231899, 108737, 32773, 45753, 258819, 80224, 206544, 52136, 49804, 1368, 165780,
    271065, 28446, 82762, 165708, 21293, 27733, 70465, 217480, 224283, 120466, 120520, 213593,
    39744, 116778, 234910, 1468, 22163, 118687, 39767, 219303, 221710, 55747, 147519, 48817,
    172390, 105062, 62179, 102948, 263803, 62682, 102650, 118554, 100404, 123151, 80259, 1615,
    28892, 92417, 80447, 263712, 151411, 75213, 77457, 157773, 228412, 11294, 137315, 230487,
    83632, 313494, 124397, 48644, 155038, 80972, 56018, 50112, 199314, 77718, 130001, 37115,
    174018, 103068, 260738, 64151, 257772, 296511, 322756, 87934, 160198, 66258, 133784, 58080,
    219086, 259454, 68902, 309752, 78876, 50673, 288768, 288942, 279024, 197901, 153769, 213907,
    210979, 127989, 123412, 156346, 47573, 271032, 323723, 249165]
private theorem eq59 : m57 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -8, 5) (1, 0, 1) c59
  = m59 := by decide +kernel
private theorem sp59 : fastSparse 18 30 m59 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat :=
  [6, 8120, 25259, 8162, 173472, 203204, 58992, 54, 154540, 27337, 28300, 120420, 231899, 85125,
    107447, 51866, 35231, 79332, 77155, 188999, 26026, 230399, 82762, 116778, 48454, 70965, 51674,
    171806, 85572, 116801, 1368, 1083, 217480, 1923, 206601, 197030, 221710, 213593, 443, 236927,
    145376, 48469, 128318, 218176, 92417, 80447, 10089, 83024, 77457, 11107, 86378, 103169,
    100857, 83632, 2672, 124397, 131872, 206149, 163716, 22803, 232328, 64151, 87619, 264025,
    132919, 133072, 51518, 133784]
private theorem eq60 : m57 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, -8, 5) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [36316, 8120, 27251, 25259, 25761, 154540, 58992, 123588, 28300, 165454, 150844, 207926, 154516,
    76643, 230853, 28446, 85572, 94442, 184919, 32773, 91199, 118290, 217149, 70506, 39767, 8416,
    188999, 26026, 198030, 79332, 128318, 22163, 70965, 221710, 120520, 48817, 228412, 232328,
    76731, 33542, 218176, 96053, 1368, 39505, 277691, 75973, 221690, 45855, 128285, 246378, 86378,
    111376, 175469, 197220, 213362, 49106, 51086, 182249, 170649, 288768, 202850, 288942, 123553,
    211845, 156276, 128187, 203113]
private theorem eq61 : m57 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, -8, 7) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c62c0 : List Nat :=
  [228158, 20221, 8162, 35165, 70032, 33408, 154540, 28379, 59050, 203204, 150790, 48328, 20637,
    107447, 32318, 35231, 189167, 36547, 74617, 51674, 102650, 31759, 70168, 70054, 423, 26307,
    27438, 51443, 231899, 198527, 443, 85131, 115931, 82769, 20654, 660, 70328, 45753, 59142,
    240079, 271065, 174825, 109967, 208103, 261482, 92417, 120420, 184919, 157503, 165780, 10030,
    60331, 51922, 59487, 49804, 32888, 189030, 75973, 108737, 193242, 82817, 171806, 8900, 39283,
    8671, 36407, 248229, 77808, 82762, 27519, 153985, 154498, 245968, 59814, 21293, 46214, 168061,
    252453, 25848, 76816, 33292, 45823, 120352, 168738, 216866, 91508, 193428, 77375, 145531,
    46187, 110306, 21557, 217480, 308137, 120032, 80447, 212500, 21482, 288241, 47212, 120275,
    93346, 70926, 143736, 9907, 196963, 192762, 157556, 100419, 27699, 35895, 85359, 71038,
    156656, 82657, 60849, 185718, 246046, 75278, 77457, 191070, 154927, 120466, 253977, 48817,
    2970, 4623, 97745, 9939, 123151, 52375, 26323, 1340, 110188, 168394, 75138, 218254, 95504,
    224521, 151395, 197030, 1822, 77102, 239418, 189316, 189969, 75391, 229273, 29596, 3577,
    11219, 23107, 147519, 120029, 136774, 172390, 32856, 97012, 23400, 208493, 71141, 81002,
    147165, 61788, 116733, 121825, 206812, 276788, 175769, 271926, 79752, 211414, 198688, 1615,
    35282, 271202, 206601, 107611, 118587, 52955, 221710, 310450, 55747, 154906, 268748, 274213,
    71323, 146105, 301204, 235030, 23086, 29572, 155221, 51476, 169550, 240997, 253985, 11294,
    38844, 199782, 86378, 216350, 199492, 119175, 11381, 191440, 131499, 180992, 63166, 63785,
    213593, 263803, 30441, 102982, 29379, 166105, 48972, 51391, 32541, 50112, 22018, 193511,
    232259, 97444, 283549, 22803, 138793, 124990, 222985, 108037, 139055, 93519, 41516, 206675,
    167273, 158476, 105452, 41550, 96878, 211981, 174018, 46504, 103068, 5148, 230974, 12982,
    61844, 38889, 301033, 151411, 156725, 53297, 286538, 211341, 237044, 280457, 174849, 72610,
    50952, 61467, 123925, 80605, 217507, 185096, 208086, 172379, 122549, 94591, 172401, 180457,
    23381, 166739, 242042, 169615, 137341, 54883, 258870, 83624, 83632, 12107, 63170, 124101,
    55044, 102948, 228995, 12227, 248722, 124397, 167337, 263465, 122629, 225003, 191268, 80972,
    280489, 111622, 254079, 145029, 122157, 77709, 97389, 222378, 224906, 168512, 240948, 77718,
    30552, 179043, 63934, 244032, 246148, 216924, 37115, 306279, 138457, 208379, 4513, 248573,
    87389, 112700, 63000, 11639, 64151, 315766, 101065, 319345, 30775, 164138, 293104, 147757,
    314295, 319489, 235181, 132677, 225759, 301957, 235989, 172765, 301318, 98803, 272569, 132919,
    286288, 302700, 191967, 269629, 176579, 160198, 250300, 310491, 66251, 56259, 284389, 66446,
    323328, 309566, 51518, 120933, 24452, 239642, 292097, 201424, 133784, 294923, 24555, 325513,
    67289, 284440, 238651, 260453, 133981, 290013, 301192, 262427, 170983, 252228, 277059, 57171,
    226923, 286178, 270242, 262526, 303223, 201707, 265237, 322731, 183044, 190230, 188780,
    267543, 130242, 89960, 312662, 68303, 68322, 316694, 17616, 121189, 157326, 189640, 177951,
    134753, 202240, 58080, 118458, 252591, 316035, 58139, 300082, 171303, 328341, 103854, 106722,
    231681, 171358, 270650, 68776, 300143, 259454, 68864, 162297, 196774, 313180, 78876, 45106,
    118491, 181454, 216080, 212914, 135043, 279024, 241315, 268256, 202954, 190423, 309235,
    127896, 285808, 298859, 150575, 314183, 115624, 320229, 267946, 251808, 247908, 271032,
    315946, 298900, 273863]
private theorem eq62c0 : m56 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -4, 1) (1, 0, 1)
  c62c0 = m62c0 := by decide +kernel
private noncomputable def c62c450 : List Nat := [49876,249143,249165,163113,91117]
private theorem eq62c450 : m62c0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -4, 1) (1, 0,
  1) c62c450 = m62 := by decide +kernel
private theorem eq62 : m56 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -4, 1) (1, 0, 1)
  (c62c0 ++ c62c450) = m62 := (fastChain eq62c0 eq62c450)
private noncomputable def c63 : List Nat :=
  [8, 81880, 69902, 71, 25349, 8146, 70024, 51814, 228192, 273885, 33439, 51638, 79174, 20262,
    52136, 230398, 190758, 236040, 20877, 95148, 222165, 121708, 20784, 181847, 76731, 168652,
    275741, 294989, 51153, 231921, 80224, 131125, 27733, 45782, 204650, 21065, 224264, 219303,
    712, 60003, 9325, 27405, 47723, 183665, 28878, 28892, 76987, 277691, 80569, 143615, 240193,
    82477, 31988, 86412, 175404, 26961, 39744, 116778, 22148, 234910, 1468, 22163, 76947, 151789,
    154374, 198869, 198905, 61289, 116403, 259564, 26747, 163410, 71531, 54789, 313494, 263777,
    93503, 103309, 155038, 236158, 37062, 56018, 62682, 79721, 199666, 158698, 213621, 163772,
    120825, 63982, 29392, 41589, 306711, 264025, 193879, 253293, 176496, 46587, 182620, 125530,
    66258, 92939, 286784, 155715, 126217, 88816, 198311, 261394]
private theorem eq63 : m62 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -8, 3) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [8, 31, 20083, 20189, 74551, 25349, 54, 25489, 8146, 51816, 52136, 71, 76711, 273884, 201,
    115991, 184430, 95148, 92487, 21065, 35168, 74646, 48432, 163134, 82424, 110094, 10045, 370,
    294989, 80224, 27674, 25751, 28892, 277691, 222695, 82477, 29187, 94551, 712, 21648, 22148,
    102354, 45936, 22163, 156847, 80569, 131171, 1838, 248604, 311394, 97699, 1389, 9325, 116778,
    79332, 27405, 94599, 84869, 234910, 1468, 223829, 52501, 145653, 129340, 235699, 198939,
    156897, 95639, 189201, 216332, 131329, 143825, 235076, 242089, 146441, 199666, 269374, 120825,
    62866, 11590, 83873, 63982, 29392, 169183, 117440, 176177, 176232, 253275, 24075, 46587,
    172867, 173541, 125530, 106532, 286784, 277563, 126217, 246927, 160789, 198311, 34765, 282165,
    319184, 44515, 179866, 134585, 202052, 261468, 319312, 308376, 177977, 317784]
private theorem eq64 : m62 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-1, -8, 1) (1, 0, 1) c64
  = m64 := by decide +kernel
private theorem sp64 : fastSparse 18 30 m64 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat :=
  [6, 31, 20083, 69902, 74551, 20189, 25349, 54, 25489, 154047, 32262, 35857, 8393, 25259, 84757,
    51816, 76711, 28466, 118956, 212487, 28304, 27337, 92305, 20802, 201, 188999, 52009, 92487,
    82997, 21065, 35172, 163134, 110094, 370, 168652, 294989, 236927, 96053, 77147, 29187, 223668,
    236040, 143018, 154785, 80238, 22150, 82459, 52501, 25751, 82477, 198063, 30578, 158720,
    12704, 232328, 74646, 145145, 52037, 47392, 21648, 79332, 223829, 82416, 52343, 218176,
    156847, 1083, 10089, 224282, 22328, 129722, 235732, 182084, 121754, 2762, 175702, 132084,
    79721, 32997, 61800, 147390, 55550, 78259, 292841, 23664, 97699, 41143, 176176, 81405, 323168,
    106532, 15959, 277563, 246879, 160637, 126237, 282068, 310811, 46625, 205627, 44515, 127125,
    324856, 319312]
private theorem eq65 : m62 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, -8, 1) (1, 0, 1) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 18 30 m65 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [6, 31657, 49438, 69902, 58957, 54, 25259, 58992, 154047, 27337, 8393, 35172, 92305, 228192,
    273885, 33439, 118956, 76711, 20877, 26026, 77155, 20802, 530, 35531, 135308, 52009, 79332,
    1896, 59805, 236040, 214113, 79846, 59336, 245954, 190758, 92487, 181839, 20262, 163134,
    294989, 174833, 60266, 203289, 51155, 370, 168652, 121708, 236927, 80238, 82459, 28878,
    204654, 110094, 95639, 129722, 143018, 145145, 48469, 203351, 85387, 39791, 52343, 52501,
    218176, 70965, 1083, 26381, 151333, 240193, 1923, 21704, 191198, 124041, 156897, 180648,
    28982, 26609, 86412, 208662, 59262, 74646, 47392, 21648, 22150, 48454, 59687, 82416, 183665,
    96053, 29109, 52822, 151789, 145653, 143615, 198869, 91225, 198939, 10089, 254050, 110426,
    53531, 172000, 276716, 26747, 163410, 71531, 251905, 157963, 116553, 100920, 93503, 40243,
    2714, 48934, 37062, 246267, 22669, 79721, 199666, 111967, 147390, 232328, 257696, 117440,
    103563, 305265, 306711, 264025, 323168, 305359, 302857, 301352, 172867, 197579, 126217,
    126237, 309148, 89139, 233876, 306627, 205627, 8008, 24804]
private theorem eq66 : m62 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, -8, 3) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [8089]
private theorem eq67 : m56 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, -4, 1) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [8089]
private theorem eq68 : m56 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (-3, -4, 3) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R06.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,-8,7) (1,0,1) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,-8,5) (1,0,1) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,-8,5) (1,0,1) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,-8,7) (1,0,1) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-4,3) (1,0,1) R06.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,-8,3) (1,0,1) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,-8,1) (1,0,1) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,-8,1) (1,0,1) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,-8,3) (1,0,1) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-4,1) (1,0,1) R06.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-8,3) (1,0,1) R06.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-8,1) (1,0,1) R06.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-8,1) (1,0,1) R06.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-8,3) (1,0,1) R06.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-4,1) (1,0,1) R06.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-8,7) (1,0,1) R06.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-8,5) (1,0,1) R06.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-8,5) (1,0,1) R06.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-8,7) (1,0,1) R06.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-4,3) (1,0,1) R06.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-2,1) (1,0,1) R06.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,-8,-1) (1,0,1) R06.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,-8,-3) (1,0,1) R06.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,-8,-3) (1,0,1) R06.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,-8,-1) (1,0,1) R06.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-4,-1) (1,0,1) R06.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,-8,-5) (1,0,1) R06.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (3,0,1) (7,-8,-7) (1,0,1) R06.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,-8,-7) (1,0,1) R06.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (3,0,1) (5,-8,-5) (1,0,1) R06.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-4,-3) (1,0,1) R06.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-8,-5) (1,0,1) R06.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-8,-7) (1,0,1) R06.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-8,-7) (1,0,1) R06.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-8,-5) (1,0,1) R06.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-4,-3) (1,0,1) R06.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-8,-1) (1,0,1) R06.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (3,0,1) (3,-8,-3) (1,0,1) R06.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-8,-3) (1,0,1) R06.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-8,-1) (1,0,1) R06.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-4,-1) (1,0,1) R06.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,-2,-1) (1,0,1) R06.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-8,-1) (1,0,1) R06.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-8,-3) (1,0,1) R06.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,-8,-3) (1,0,1) R06.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,-8,-1) (1,0,1) R06.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-4,-1) (1,0,1) R06.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-8,-5) (1,0,1) R06.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-8,-7) (1,0,1) R06.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,-8,-7) (1,0,1) R06.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,-8,-5) (1,0,1) R06.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-4,-3) (1,0,1) R06.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,-4,-3) (1,0,1) R06.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,-4,-1) (1,0,1) R06.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq55
    sp55
private theorem done43 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-2,-1) (1,0,1) R06.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-8,7) (1,0,1) R06.union m57 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq58
    sp58
private theorem done59 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-8,5) (1,0,1) R06.union m57 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq59
    sp59
private theorem done60 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,-8,5) (1,0,1) R06.union m57 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,-8,7) (1,0,1) R06.union m57 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq61
    sp61
private theorem done57 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-4,3) (1,0,1) R06.union m56 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-8,3) (1,0,1) R06.union m62 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq63
    sp63
private theorem done64 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-8,1) (1,0,1) R06.union m62 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq64
    sp64
private theorem done65 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,-8,1) (1,0,1) R06.union m62 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,-8,3) (1,0,1) R06.union m62 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq66
    sp66
private theorem done62 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-4,1) (1,0,1) R06.union m56 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,-4,1) (1,0,1) R06.union m56 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (3,0,1) (-3,-4,3) (1,0,1) R06.union m56 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq68
    sp68
private theorem done56 : Certified 17 29 dirs17 dirs29 (3,0,1) (-1,-2,1) (1,0,1) R06.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 17 29 dirs17 dirs29 (3,0,1) (0,-1,0) (1,0,1) R06.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 17 29 dirs17 dirs29 (3,0,1) (0,-1,0) (1,0,1) R06.union 0 :=
  done0

end Sun273568.Quad.Geo3.R06.NegY
