/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R02Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R02.PosX
/-- Packed bitset 0 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask0 : Nat := sunMask% [
  "f41fa5fffffff4647ffa88a9ffff21f2c0f1f00025f4f0f1f01021f0a0a1ff0029f9a8f9f11139f002aff4",
  "466ffffffff0f821f58021f644e6fffffff6545ffeccccfffffff755f7f6c444g13/6e464ff4444ffdcfcf",
  "7d575f656c4f7f75ffffffffef444f6c44ff80f84fffffff81ffff88g10/cffffffff04fcfff5ff6f44f8f",
  "f64ff4f45f98ffcfffffff84f8cfcg11/aff05fccf44f400a5g13/c88a9f5f021f440f1f40025f4f0f5f40",
  "829fd91f1fff22ffdf8fffd99b9f602b5f44e6g14/49021f4f384fffffff4f11ff8fb88f0f10ff0f1f0f4f",
  "544f4f5f5f0f161f8f120fff100f9f9f8f1f119f0f380f4f74g14/2f100f11195fffffff0001ff9aa88f5f",
  "444f9d9fff44444fff0f1f88f88f08820ff0000fffffcff1f11f08680f4664g10/108f18000f131dffffff",
  "ff1315ffdfdddf1f951f175f1f1f155f5fdf7f13151f1f171ff3151f9b9f9fffffff133dfff775ffffffff",
  "9f1f3f1b151f000c4fffffff4025g10/1f0f041f0f00f44f4fff1f44444f0a060ff1151f99cf8f1f1f1f00",
  "2d0g13/2f263fffffff820f4fffffff040fff8a8fff2f2fff050f0f000fcf4f4f1fffffff0f2f0ff00f0f9",
  "a8f8f511f1f00af4fc46fffffffff8f8f8f480f4f222f6fffffff10f1ff88889f4f000f040f0f0018cf5f0",
  "f1g14/0000fbaafaf11111faaaaag13/1f800f08244f00084fffffff2227ffdccfcfff010fffffff000f4f",
  "5f0f1f20045f08020ff8004fffffff31111f0f280g13/0f080f88888f3f3f6fffffff322fffbaafef3f2f2",
  "fffffffbaafef7f3f3f322f2f3a3f2ffaafafbfafbf3f3f3f332f2f76efffffffff3f3f3f3a2f2fc989cff",
  "fffff5119ffff898fff0b0f440f0f44cf4f4f0f1f44cd5f682bfff00d0fffffff511b1f402f0f546dfffff",
  "fff4f090fffffff222bffffffffb081ffa8f9ffff05fff68g15/a88bff2af3fff801ffb88fff3911ff303d",
  "g14/2f01ff2845g110/0f286fffffffff65ff9fb99f0f200f0f2f2f8f20ff4f2f1f0f200f0f220fff220fd",
  "fafff1f353f0ff81f6f67ffffffff0f200f0f201g109/00184fffffff059fff889fcf8f300f667f6f00504",
  "fcf9f9f88998f4c564ff0108fd89f8f91111f0f380f4c75ffffffff0f100f08104g109/c98fcfffffffc98",
  "fff899fffffffff8d8f8g13/8f8f8fffffffff9f9f998fff999f9f8fafcfcfefffffffff8fcfcf999f9g14",
  "/ee7ffffffff2ff22fffffff33b37f6fafbf22a23ffaa2fffea22fbbafaf33b33fffffffe6e6ffffffff2f",
  "f22f2aa32f40184fffffff5001ffcccccf4f080fc41f0f40204f4f2f1fffffff48030ff00f0fd88f8f5111",
  "1fc0284f4464ffffffff4f048f4c000f0408ffffffff1f11ffc898ff0f00ff0fffff2100ff4f0fff0f80ff",
  "0802ffffffffd88fff5115ff88a8ff64f4g10/08ff0800ffdcdccfffffffccddffecdccf5f546fffffff44",
  "54ff4f5fdf4c54cf4d5f4ff454dfdcffcfdfdfdf447c4f46f4ffffffffef766ffc544"]

/-- Packed bitset 1 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask1 : Nat := sunMask% [
  "f41fa5fffffff4647ffa88a9ffff21f240f1f00025f4f0f1f01021f0a021ff0029f9a8f9f11139f002aff4",
  "466ffffffff0f021f58021f644e6fffffff6545ffeccccfffffff755f7f64444g13/6e464ff4444ffdcfcf",
  "75575f656c4f7f75ffffffff6f444f6c44ff80f84fffffff81ffff88g10/cffffffff04fcfff5ff6f44f8f",
  "f64ff4f45f98ffcfffffff84f8cfcg11/aff05fccf44f400a5g13/c88a9f5f021f440f1f40025f4f0f5f40",
  "029f591f1fff22ffdf8fffd99b9f602b5f4466g14/49021f4f384fffffff4f11ff8fb88f0f10ff0f1f0f4f",
  "544f4f5f5f0f161f0f120fff100f9f9f8f1f119f0f380f4f74g14/2f100f11195fffffff0001ff9aa88f5f",
  "444f9d9fff44444fff0f1f88f88f08020ff0000fffffcff1f11f00680f4664g10/108f18000f131dffffff",
  "ff1315ffdfdddf1f151f175f1f1f155f5f5f7f13151f1f171ff3151f9b9f9fffffff133dfff775ffffffff",
  "1f1f3f1b151f000c4fffffff4025g10/1f0f041f0f00f44f4fff1f44444f0a060ff1151f99cf8f1f1f1f00",
  "2d0g13/2f263fffffff020f4fffffff040fff8a8fff2f2fff050f0f000fcf4f4f1fffffff0f2f0ff00f0f9",
  "a8f8f511f1f002f4f446fffffffff8f8f8f480f4f222f6fffffff10f1ff88889f4f000f040f0f0010cf5f0",
  "f1g14/0000fbaafaf11111faaaaag13/1f000f08244f00084fffffff2227ffdccfcfff010fffffff000f4f",
  "5f0f1f20045f08020ff0004fffffff31111f0f280g13/0f000f88888f3f3f6fffffff322fffbaafef3f2f2",
  "fffffffbaafef7f3f3f322f2f3a3f2ffaafafbfafbf3f3f3f332f2f766fffffffff3f3f3f3a2f2fc989cff",
  "fffff5119ffff898fff0b0f440f0f444f4f4f0f1f444d5f682bfff00d0fffffff511b1f402f0f546dfffff",
  "fff4f090fffffff222bffffffff3001ffa8f9ffff05fff60g15/a88bff2af3fff001ffb88fff3111ff303d",
  "g14/2f01ff2845g110/0f286fffffffff65ff9fb99f0f200f0f2f2f0f20ff4f2f1f0f200f0f220fff220fd",
  "fafff1f353f0ff81f6f67ffffffff0f200f0f201g109/00184fffffff051fff889fcf0f300f667f6f00504",
  "fcf9f9f88998f4c564ff0108fd89f8f11111f0f380f4475ffffffff0f100f08104g109/c98fcfffffffc98",
  "fff899fffffffff8d8f8g13/8f8f8fffffffff9f9f998fff999f9f8fafcfcfefffffffff8fcfcf999f9g14",
  "/6e7ffffffff2ff22fffffff33b37f6fafbf22a23ffaa2fff6a22fbbafaf33b33fffffff66e6ffffffff2f",
  "f22f2aa32f40184fffffff5001ffcccccf4f000f441f0f40204f4f2f1fffffff48030ff00f0fd88f8f5111",
  "1f40284f4464ffffffff4f048f4c000f0408ffffffff1f11ffc898ff0f00ff0fffff2100ff4f0fff0f00ff",
  "0802ffffffffd88fff5115ff88a8ff64f4g10/08ff0800ffdcdccfffffffccddffecdccf5f546fffffff44",
  "54ff4f5fdf4454cf4d5f4ff454dfdcffcfdfdfdf447c4f46f4ffffffff6f766ffc544"]

/-- Packed bitset 2 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask2 : Nat := sunMask% [
  "g21/eg11/dfbfffbg11/dfffffafffff9fffffcfffffffbfffaeffffeeg11/ebffffffffeffeg10/dfffef",
  "feg35/dffeffefffffcg11/dg16/dcffefdg21/eg29/eg11/effffffffeg32/eg24/bfbfffdfffffdfdg15",
  "/df9ffbdf9fffbg11/dfbg26/bff9g15/9dffffbfbfff9dg10/dfdfffdfdfffdfdfffffffff9fffffdffff",
  "fddg30/bg33/dg11/9fdg14/b9fdg11/dg21/dg118/edcdffffffffaag11/9fafffdf9ffeffdfffffffffe",
  "edffa8f9ffb9d9ffbcf8g10/d8g15/eefffffffffedg16/eg14/dfffdfdfffdg13/dffeffdffeg14/dffeg",
  "23/eefeg14/efebfffccefffdffffefdg21/e9ceffeefafffddbg23/ag20/aaffffeefffffeg10/eafffff",
  "bffffeeefffaaffffefeg16/aeg16/eeg12/effffffffafffffaffffffffbg17/bffeg11/ag23/eg14/bff",
  "fffeffffdfffffffffb9dffffbfffffffafffdfffffdfffff9fbfffddffffbg17/dfffffbfeg26/eg47/ed",
  "ffffefffffeddg11/dffffbg17/dffffefdg112/efefffffffffeg11/bfbfffffbfffffffffbfffffeffff",
  "fff9fffffdg17/9fffeg19/9g111/ddg10/dfffffbfffffbdbfffffffffddffff9fbfffffffffdfffff9cb",
  "fffdfbfffddfffffcg16/dcfffffdg114/cfffffffffag17/df9g33/cfffffffbfffafcg15/cfcfffffbg2",
  "8/eg16/bfbg15/beaffbffbg15/eeg11/eeffbffbfffffcffffffffafdfffefefffffdbfffffdffefddfff",
  "ff9g11/9ffaff8ffaff8fffff9g10/eg11/dcg10/cg10/ddfffffefffffcg10/bg11/dcg16/dfffffdffff",
  "fbcg16/dcfffffdffffddg22/dg11/ddffffdfffffddg10/dg44/"]

/-- Packed bitset 3 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask3 : Nat := sunMask% [
  "g33/dg23/bg11/dg138/dfffffdg244/dg17/dfffffdg11/bg11/ddg76/dg16/bg36/dg120/dg28/dg22/b",
  "9ffffbbdfffbdg12/dg64/dg96/dg11/dg35/dg159/bg41/bg49/dg11/dg142/dg12/dg11/dg22/dffffff",
  "dg136/bg191/ddg16/bffffffdg10/ddffffdg11/dfffffbg35/dffffffdg142/dg47/bg17/dg178/bffff",
  "fbg43/dg46/dg23/dfffffbdg16/ddg10/ddg22/dg11/ddg67/"]

/-- Packed bitset 4 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask4 : Nat := sunMask% [
  "g21/eg11/dg23/afffff9fffffcg11/afffffeg12/efffffffffeg17/eg79/dfffefdg244/9dg10/dfffff",
  "dfffffdg11/9fffffdfffffddg64/dg11/9g16/bg36/dg118/efcfffffffffeag11/bfffffdffffeg12/ef",
  "fffeafffff9dffffeg29/eefffffffffedg16/eg24/dg22/eg41/eg19/eg15/eg29/eg161/eg47/bg49/dg",
  "28/dfffffdfffff9fffffdfffffbg17/dfffffbg28/eg48/dg10/eddg16/bg17/dffffefdg112/eg11/eg1",
  "1/bg17/bg41/eg132/dg22/bdg35/cg11/dg23/cfffffdg142/dg35/cg11/eg17/dg71/bg23/eg16/bg17/",
  "afdfffefefffffdfffffffffefdg21/afffffag19/eg23/cg11/dfffffefffffdg52/bg18/dfffffdffffd",
  "dg22/dg12/dg10/dg11/dg44/"]

/-- Packed bitset 5 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask5 : Nat := sunMask% [
  "g33/dfffffbg17/bg150/dfffffdg142/dg17/dffffbdfffffbg11/dg28/bg18/bdg10/ddg22/dg11/bg11",
  "/ddg64/dg11/9g16/bg36/dg130/bbg11/bg28/bbffffbbffffbg78/dg304/bg41/bg49/dfffffffffbbg1",
  "7/dfffffdfffff9fffffdfffffbg17/dfffffbg77/dg12/dg16/bg17/dg143/bg17/bg173/ddg22/bdg10/",
  "ddffffdg11/dfffffbg36/dfffffdg124/bg17/dg47/bg17/dg71/bg58/bfdg11/dg39/bg43/dg34/bg41/",
  "bg18/dfffffdffffddg22/dg11/ddg10/dg56/"]

/-- Packed bitset 6 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask6 : Nat := sunMask% [
  "g21/eg35/ag11/efffffffbfffaeffffeeg11/ebffffffffeffeg17/eg77/eg245/bfffbg298/efeg33/eg",
  "17/eag11/eg29/eefffffffffeg59/efffffeg17/eg43/ebg14/eg29/eg32/ag27/efffffeg10/eag16/ee",
  "ffffefeg16/bg17/eeg36/bg17/bffeg11/eg38/bg35/ag17/bg35/eg86/eg156/efeg21/bfbg53/bfffeg",
  "149/bg42/eg186/bg33/efffffffbfffefeg15/efeg70/efffbg18/eeg24/eg16/effffffbffffffffeg23",
  "/effeffaffffffffbg10/eg12/eg10/eg34/bg41/beg17/eg115/"]

/-- Packed bitset 7 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask7 : Nat := sunMask% [
  "ffbg10/ceeffffaeabfffffdfeebfbfceceffffffffdf9e9ffabfbffa9a9fdecfdffbfbbfcfafffdffefff",
  "fffffefeafffbfb9ffefeg10/cdfffeeeg10/dffffeceg15/efeg10/cg11/eg17/eefffefdffeeg10/ebff",
  "ffeag22/effffffeffefffffeffefffffeg10/efffeg19/eeg22/eefeffffffffeeefffeeeefffffffffeg",
  "13/effffefffffffffeeeffffefeg14/effffffffddfffffffffddfffffbbfff99ffffdfffffdddfffffff",
  "ff9f9fffbbffffb99fff9f9ffffbg29/bbfdffddfffffffcac9fffbeaafdfdddfdf9fffcefccfffffffdaf",
  "f8ffffefffa98ffffffdffbfbbfceefcfdffdg10/baeffaf98fdffdffffffffdfddffffffffdf9ddfdfdff",
  "fdffddfdfffffdb9d9fffbfbffb9f9ffb9f9fffffffdbbffffffdg15/bfd9fdffcffffffffdfeg11/9fffd",
  "f9fffdffcffffffffdfdcfffffeffff9dffffefffffffffdfbg17/eeffffffffcfffcfffffffdfffffefff",
  "ffffbfffcfff8fffffffcfcfdg11/afff9fafdf8f8fffffffefafcfdg11/efag10/affeg15/efbfffbfdff",
  "e8f9ffedecfff8fbg14/ade9ffaafaffbffbg21/aeeffaffcg217/dbfdg22/bbfffe8fffdecfcfcf9f9fde",
  "fddffabg16/bfbbfcaaf8fdeg10/efabefffffffeag47/a9g10/a9fffffbffffbfffffabg15/efafffeeg1",
  "12/cffcefffffffffedg14/cfafffefeeffffffffdfb88fffbaaffffa8fdfafffffffbfcfff9g133/cefcc",
  "fffffffcfffffefffefdfb9dfeeffefceffcfcfffdfdfb99ffefeeffef88fdebf9ffffbbfefbf8fdefdfff",
  "fffffefbaefeef9cg109/efffefffffffcbcfffebg10/ef8fag17/ag11/bfdf8fffffffbg19/efffeg20/e",
  "eg12/bg16/bfbffabbbffabbfffefbaffbbfbffffbbffffffffeg13/beffafbafcffeffffffffdaffffeee",
  "effdfd9ffdfdfffdffdffcfeg12/bffffffffdacffffbfbffeaefffdefcg10/eeffffffffcffcffffffffd",
  "ff9fffffaffdff9ffcfffffefefffcfffffdfbfffffbaffffffffdg11/cfag17/aaffeff9fffffdcffffff",
  "fceddffeeffefdfddffffffffeefdffcfdfdfdeddcffffffffedddffeffcg13/defdffffffffefffeffeff",
  "e"]

/-- Packed bitset 8 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask8 : Nat := sunMask% [
  "g21/eg17/dg11/9fffffbfffff9fffffcfffffffbfffag18/eg27/eeg11/dg22/eg42/effffffdg21/eg29",
  "/effefffffeffeg176/bfff9dg10/dg11/9f9fffffffffbf9fff9f9g64/dffffdffffffdg21/bddfffffff",
  "ffbg31/ddg123/eg11/9fffffdg17/defffffeffff9dffffeg11/bg17/eeg52/dg13/efffffffffefeg11/",
  "eg62/eg29/effeg28/eeg255/dfffffdfffff9f9ffefdfffebg16/bffbfffbfcffeg14/eg56/e9g10/e9ff",
  "fffbg11/bg149/eg37/effffebffffecfffag13/9g159/bg19/dg17/9fffbfbfffffbfffbf9g16/eg130/d",
  "ffffbg12/dfbg33/8fffffffbg81/bfbg11/affbbfbg29/efffffbg14/ag12/ddffffdg34/afffffbfffff",
  "feffffeg12/eeg23/dfffffefffffdg22/bg29/bg41/dg11/dg12/dg10/ddg10/dg44/"]

/-- Packed bitset 9 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask9 : Nat := sunMask% [
  "g14/eeffffbg16/decg22/adfffffcffffbffffffefffdg13/eg46/eg19/eg41/efffffdg54/efffffeffe",
  "g40/eg139/ddffffdfffffdg24/dffff9g51/defdffffffffdfffdfdfbfffcefdffffffffdfff8ffffffff",
  "afcffffffdffbffbffeefcfdffdg11/efffffd8g15/dg11/dfdg21/dfbffffffffbdf9fffdf9ffffffffbg",
  "26/9g13/dfeg11/9fffdf9ffffffdffffffffdfdcfffffeffffddffffeg11/bg17/eeg20/dg49/9fffffcf",
  "8g13/dg11/efag35/bfdffe8ffffedfffffag17/dfdffffffffbg24/aeg255/e8fffffefffff9f9fdffddg",
  "23/bfffffffdg11/efag59/9g17/bg10/abg15/efag132/dg16/bg17/bd9g11/9fffbfffffffbg151/dg11",
  "/dfbfdfffffffcfffffcfffdfdfbf9fffffefffff8fffbf9fffffbfffbf8fdg11/efbfffefffcg121/dbff",
  "fffbg32/ag11/bg11/bg44/eeg35/bfbffffffffeffaffbbfbfffffbffffffffeg20/eg13/dg11/dfddffd",
  "fdfffffffffdg25/cg30/eg44/efffffefffffffbg29/bg17/bg21/dffdffffffffdg11/eefdg11/deg17/",
  "eg16/dffffffffeg10/"]

/-- Packed bitset 10 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask10 : Nat := sunMask% [
  "ffbg10/ceeffffbg12/bfffeecg11/9fffffbffffaffffffcffffbffffffag15/efeffffbfffffefeg28/d",
  "ffffeg19/eg40/eefffeg16/eg36/eg11/eg157/dg10/ddg10/ddffffdfffffddg28/bg42/dg15/bffffff",
  "ddffff9ffffffdfffffffffbg11/bfdfffffffffbg29/bfdg113/eg10/eg11/9fffdfbffffffdffffffffd",
  "fdffffffefffffdffffeg11/bg17/eeg20/dg17/dg13/dg23/eg27/eg12/eg24/bfffff9ffffedfffffbg5",
  "3/eg226/bg24/bfffff9fffffefffcf9g11/bg28/eg12/efffffffffeeg47/e9g17/bg11/bg135/dg55/bg",
  "159/cg23/dfbfffffffffefffffcfffffffbg17/bg11/bg15/eg131/dfdffffbg12/9g35/8g52/eg35/abf",
  "ffffbffffefffffbbg16/eg17/bffffeg12/eg10/dfdfffdfdfffffffffdg24/afffffbg11/eg13/eg44/e",
  "fffffefffffffbfffffbeg22/bg21/effffffffdg33/efdfffffffffeg17/eg35/efff"]

/-- Packed bitset 11 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask11 : Nat := sunMask% [
  "g20/bg11/eg23/bg11/eeffffbfbbfffeffffffeg10/efffffffbg38/eeg16/eg12/eg29/eg22/bg38/eff",
  "fffeffefffffeg169/bffffbbg24/bfffbbg10/bfbg34/bbg14/eebg21/eg14/effffffffefefffffffffb",
  "fbffffefeg16/afffffbg124/eg11/bg24/efffffeg10/eg11/bg17/eeg66/bfffffefffefag68/efffffe",
  "ffffffffbg14/efefffaffaffbffbg22/eg251/bfffefffffeffffffffbffffffffeg19/bbffaffag16/bg",
  "58/bg10/effffffbffffbfffffabg17/eg174/bg10/bfffffffbg165/bbg30/effffeefffbfbffffbbfffb",
  "fbg16/afffffbg123/bfffffbg56/bg58/bg22/bbbg11/effbbfbffffbbg22/bfffffbbg14/eg13/bg29/b",
  "fffffffffaeffffbfffffaeffffefeg10/eg24/bfffffbfffffbg10/eg11/bg29/bg18/bg21/eg23/eg14/",
  "eg17/eg14/eg21/"]

/-- Packed bitset 12 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask12 : Nat := sunMask% [
  "ffbg10/cfeffffbeeffffffffbfdfbfefcg15/cbafbffbbebfffcfffffffbf9fafffefefffffffffefeebf",
  "fbfeffeffeeg13/effccg31/efffeg23/dg13/effeefeffdg14/afffffag21/eg11/efffffeg11/effffff",
  "fbg29/cbafdg13/cbfe9fffffffdfdf9fffefffffffffcbcffffb9f9fffbfffff8fffdfdfffffefffefeeg",
  "14/ebfe9g15/9dffbfffbfbfddg10/ddffffffffbfdfbfffffffffbfbfffbfbfffddg33/bbdfffffffffbf",
  "ffffbfddffffddfbfdffffffddfffdfdfbbffdfffbffffbbdg14/bg26/ddg109/9ffccfffffffffadg10/b",
  "fdf9fdf9fffffcfffffffdfcfefff8f8fffbd9fffcf8fffffffbfbfag13/bfeebfffffffcfefcfffffffdf",
  "ffffefcfffffffffdfffdfffffffffdfdfffffffcfefcfffffffffefefffffffdfffcfefefffffffffefff",
  "efffffffafafefffffff9fffffefeeffdfbfdfffffffefdfcfffbg19/dfffafefdfdfdg19/bfeeefbg115/",
  "bfefffffffbfbfffbbefefffbg17/bfbfffffffffbfaffbbfffffeg17/eg19/efdbbddfffffffdb9g11/bf",
  "ffdfdfffffcfefcf9f9ffffffffbag15/dfdf9fdfafcfffefffffffffefefafffffffffag11/8dg11/dg22",
  "/dg11/bdffffag11/bg24/dg110/afaeefffffffffefffdfffdfdfffdfffffbfefffffcfafffcfefefffaf",
  "9fffffdfffffff9fffff9fff9fefeg15/affeg110/bfbfffffffffefffffafffefbfbg13/efefffffafffa",
  "fefffefffffffffbfbfffffffffbfafeg11/affeeg115/cbafefffffffebafff8bdfffffffff9fdfbg13/a",
  "fefafffffffffbfbfff8fffbfffbg25/bfffbg25/bg23/ebefbfffffffffbfag19/eg11/efffefbbffbfcf",
  "ffeffffffffb9fffdffdffdf9fffdfdfffefefefdfbfffffffffdf9fbffffffffbffafdfffbfffffffefef",
  "ffffffffefefefffffff8fbcffffffff9fbdfffffcff9fbfffdfffffeffdffcfffff9fffffdg12/bffffdf",
  "ffff9fbfffeffeg14/ebfdfffffdg10/dffffffdffffdg11/ddffffdfffffdfffffdg50/"]

/-- Packed bitset 13 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask13 : Nat := sunMask% [
  "g33/dfffffdg17/bg156/dg111/bbg29/dg16/bfffffbg18/dg28/bg19/dg10/ddg22/dg23/ddg33/bbg29",
  "/dg16/bg11/bg180/bg29/bg161/bg35/dg35/dg160/bg41/bg78/dfffffdg17/bg17/dg35/bg12/dg34/d",
  "g12/dg154/bg41/bg598/bg114/bdg99/bfdfffffdg35/dg67/"]

/-- Packed bitset 14 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask14 : Nat := sunMask% [
  "ffbg10/efeg15/bfffffefcg17/bffffbfeg32/efeefffbfeffeffeg92/efffffeg17/eg95/eg29/dfdfff",
  "ffeg33/dfdfffffeffffffeg17/eg16/ddg10/ddg81/bfdg23/dffbfdffffffdfffffffffbffffffbffffb",
  "fdg155/eg10/eg11/bg71/eeg20/dg17/dg13/dg51/eg11/ag11/dg11/dfbfffffffffefdfffffbg27/dfd",
  "g21/bfefffbg222/bg10/dfdg11/bfffdfdfffffefffcf9g11/bg15/dfdfffffeg17/eg23/cdg11/dg188/",
  "affeg10/eg21/efffffcg13/bg15/9g29/ag461/bg77/bbffffcg23/dfdfffdfdfffffffffdg13/dg10/bg",
  "28/efefffffffff8ffdffffffffdffdffffffff9g11/effdffcg29/dg29/effdfffffdg35/dg67/"]

/-- Packed bitset 15 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask15 : Nat := sunMask% [
  "g39/dg15/dfbg267/dbg28/dfdg15/dbfffffbg16/dfdg28/bg19/dffffffffbfddg81/bbdg23/dffbfdg1",
  "5/bbffffffbffffbfdg178/bg93/dg17/dg23/dg53/bfbfffffffffdg13/bg11/dfffffbg27/dfdg27/bg2",
  "33/dg17/dfdg22/bbg15/dfdg35/bg12/dg11/dg35/dg154/bg39/dfffffdfffffffbg15/9g491/bg77/bb",
  "ffffdg23/dfffffdg11/dg11/dg53/9fbdffffffffdg11/9fbg12/dffdfffff9fffffdg17/dg32/dfffffd",
  "g35/dg67/"]

/-- Packed bitset 16 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask16 : Nat := sunMask% [
  "g21/eg13/bfffdg17/afffffbfffffcfffffffbfffafffffeg12/eg11/eeg16/eeg59/dg16/eeffffdg54/",
  "eg17/eg38/bg20/bg32/bbfbfffbfffffbg34/bffbg15/9dffffffbfffddg22/dfbfffffffffbfffffbfbf",
  "ffdg36/dg23/dffffdffffffdg21/bbdg41/ddg112/cg10/ag11/bfffffdg17/cfffff8fffffbdffffeg29",
  "/eeg52/dg67/eg15/eeffffbg11/dfdg23/dfffafefffdfdg21/eeeg224/bfdfffffffffb9g17/dfffffdf",
  "ffff9fbfffffffffbg17/dfffffbfeg52/dg22/dg11/bdffffbg11/bg24/dg113/eefffffffffeg19/bfff",
  "ffffffbfffffefefffffbfffffdg17/9fffeg155/bg41/bfbfffffffffbfbg16/eg130/ag17/dfbg33/8ff",
  "fffffbg29/bg63/bfag35/effbffbfffffeffffffffbg53/bffeg29/eg10/cg11/dfffffeg58/bg24/dfff",
  "ffdg10/dg11/dg12/dg10/dg56/"]

/-- Packed bitset 17 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask17 : Nat := sunMask% [
  "g21/eg29/bbffffag11/effffffbbfffaaffffeeg11/ebffffbg21/eeg16/eeg16/eeg11/eg29/eg28/ag3",
  "8/effefffffag14/eg153/bbbfffbbg22/bfbfffbbbfffffffffbfbg34/bbg14/eabg10/efeffffffffefe",
  "g11/beffffffffeeefffffffffbfbfffffaeg16/aeffffbeg122/eeg11/bg10/efeg10/eefffeaeg10/eg1",
  "1/bg17/eeg21/eaffffaafffffefffffffbfffefffffffbg11/affeefeffeafaffbffbfffafeg17/ag28/e",
  "bfffffbffffffffefeg21/efeeffaffaffbffbg22/eag20/aaffffeefffffebfffffffffeag17/eefffeeg",
  "10/bfbffffaag17/bg21/affffffffefffffaffffffffeffffffffbfffffeffffffffeffffffffbg14/eg1",
  "4/bfffffag22/bfffffbaffffffffeffffffffbffffffffefbfffeg11/bfbbfffffaffeg13/bbg68/effff",
  "feg162/eg11/bfafffffffffbeg17/aafffeeefffag13/bfffeg149/bg34/efffffefefffebffffffbffff",
  "bafffeg13/afffffbg129/bbg13/bg32/bafffffffbfffefeg17/eg34/bag17/bfffaabg10/eeffbffaffb",
  "fbbfffffffffeeg11/eeffffbbg14/aebfffeeeg15/eeeg15/aebfffeeffffafffffbffffffeafffeeeg10",
  "/eefffffbg16/bffffffafffffbg10/eg11/ag17/eg11/bag16/eag115/"]

/-- Packed bitset 18 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask18 : Nat := sunMask% [
  "g21/eg29/bbffffag11/effffffbbfffaaffffeeg11/ebffffbg22/eg16/eeg17/eg41/eg67/eg177/bfff",
  "ffbbg40/bg36/bg16/abg21/eg13/bfffffffffefefffffffffbfbfffffag17/ag130/eg11/bg10/eg17/e",
  "ag11/eg29/eeg137/ebg14/eg23/efeeffeg32/ag27/efffffeg10/eeg17/effffeg13/bffffaag155/bff",
  "fffbag17/bg26/bfbffffffeg86/eg168/eg49/eg21/eg149/bg42/effffbffffffbffffbbg17/bg150/bg",
  "33/afffffffbfffefeg17/eg34/bg18/bg16/eeffbg18/eeg11/eeg22/bfffffeg39/efffffafffffbffff",
  "fffafffffeg34/bffffffag58/bag17/ag115/"]

/-- Packed bitset 19 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask19 : Nat := sunMask% [
  "g21/eg35/eg11/effffffbbfffefffffeeg11/eg27/eeg34/eeg11/eg29/eg67/effefffffeg14/eg153/b",
  "fbfffbbg22/bfbfffbbbfffffffffbg36/bbg14/eabg21/eg14/effffffffeeefffffffffbfbffffffeg16",
  "/beffffbg124/eg11/bg23/eeffffeeg10/eg11/bg17/eeg138/bfffffbffffffffeg23/efefffefffffff",
  "fbg22/eeg26/eefffffeg10/eeg22/eeg10/bfbffffag162/bbffffffffeffffffffbffffffffefffffeg1",
  "1/bfbbfffffag16/bg69/eg168/eg23/bg18/bbffffeefffag17/eg149/bg34/efffffefeffffbg11/bfff",
  "feg13/bfffffbg129/bg56/bg23/eg34/bbg21/aabg10/eeffbfffffffbbfffffffffeeg11/eeg20/eebff",
  "feeeg16/eg17/ebfffeeffffafffffbffffffeffffefeg10/eg23/bffffffbfffffbg10/eg11/bg29/bg17",
  "/ebg115/"]

/-- Packed bitset 20 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask20 : Nat := sunMask% [
  "g21/eg29/bbffffag11/effffffbbfffafffffeeg11/efffffbg21/eeg16/eeg17/eg41/eg28/eg38/effe",
  "g175/bbfffbbg22/bfbg15/bfbg34/bbg16/bg35/bg21/bfbg23/bg130/eg11/bg10/eg12/eefffeag11/e",
  "g29/eeg28/efffffeg31/efffffefffefeg59/bfffffbffffffffeg29/effafffffbg23/eg26/eefffffeg",
  "10/eag17/effffeg13/bffffag18/bg143/bag17/bg26/bfbffffffag86/eg168/eg43/bffffeeg17/bfff",
  "eg192/effffbffffffbffffbg18/afffffbg129/bg14/bg33/afffffffbfffefeg17/eg34/bg22/aabg10/",
  "eeffbffbg15/eeg11/eeffffbbg16/bfffefeg15/eg23/efffffafffffbg13/eg11/eg22/bffffffeg28/b",
  "g29/bg18/ag115/"]

/-- Packed bitset 21 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask21 : Nat := sunMask% [
  "g21/eg30/bffffeg11/effffffbbfffefffffeeg11/eg28/eg35/eg11/eg97/effefffffag14/eg153/bff",
  "fffbbg22/bfffffbbg10/bg36/bg16/ag22/eg23/efefffffffffbfbffffffeg16/beffffbg136/bg23/ef",
  "fffffeg10/eg11/bg18/eg84/bg23/bg28/ebfffffbffffffffeg23/efeeffeg60/efffffebfffffffffee",
  "g17/eeg17/bffffag162/bag17/bg10/bg15/bfbbfffffag86/efffffeg174/bfag34/eeg21/eg149/bg42",
  "/effffbg11/bg18/bfffffbg129/bg56/bfffffeg17/eg34/bag21/abg11/eeffbffffffffbfffffffffee",
  "g11/eeg28/eg39/efffffeg19/eg34/bffffffag16/eg41/bg18/ag115/"]

/-- Packed bitset 22 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask22 : Nat := sunMask% [
  "777fff4464fc4f66fc6666ff5f75fd5775ff4c7cfc4c64fcfdf5fd4464fc46e4fcc464fc6667fefc66fcd5",
  "7dfd4f66fccefcff6766g110/22af3f08a01fcfa8f8ffffff1ff11900a01f44f47cf3a23e19f1190fa0184",
  "6e5dc00f03822a23af8a21f00a8984fe4fccefcdf22b2ba622f7fc8a9d8ffffff44215f5f755d40215f667",
  "77e40215a59f15f40315842e1df482178eaabfff8235840f9584f65fccaffff5137dd322fbf10201fdfa8f",
  "f30201fdffddf54fc5f54747f1f221f19ffff30201f1fa09fffffff3a223ff8221f5f6cff5f64ff9bfd9ff",
  "026ff22ff7f20a05c5fe1f820a05f1fb17900a05f44f47c44f45cfffffff0a05843a4d8fffffffaa2faf8a",
  "65c01acd8cff5fd8af8df00bf583f3fbf173f1b5f3ffb157f1f1f3f1bffffff5f7f7f153f9b1dff1f153f5",
  "b57bfbb157f3b373f3bff3f1bff7f3b5f7fff9fff9f173f1faaafbf88a898cfa8ffc8a89fbfb9d988bf9fc",
  "cfcfcffffff99f999ffffffeeeddcaaaabaefeefef9fbddaaaabadffdfdfff89f88be98333f3ff8f8984ff",
  "0f820601f1f3f19fffffff4747c88a89839f11900241913b1f90020382ff23af8ae9f55fd5dcfe4fc9af89",
  "f0f221827ff3f24a0185f3ff904205fdfb99f04201f44747f66223a1ff11917311906a09805f038a6f23af",
  "c2ff80c2818cfecfccef89ffffffff26f3fa62a3fff2afff23a3fbf3f3fa22f3ff77f7fe6fe7fbbfb3fb33",
  "b3fa2aebfa26a3fa22abffbfb3fa2ff3fef6effaafabfa2aa3f377f3f8de89c4f71fa05701f5f755d8dea9",
  "fcdfcfc05605c1df11905ff181ff19905603827623bff62180568184f64ff8ff89fffffffba3f7faabafa6",
  "fb2fa22327f3f337beebaff67767ef3727a7ff77f32327a22f2fea23f7a66767effffffaafafa6f76feaff",
  "aff22327a22ff3fecedde4f2ffa0f211fffffff00611f64fd7e10211a59f11b0f211bffffff80213ef2f33",
  "aff231aff291a6f67fe8afb9f01231a333f3f11315fffffff51311f1f313913351f5575fd11311d19f1191",
  "331f913b19955757d33337bffffff1139195ff5fdffffff37333bg108/666f7f8cac984f20f88ce89f3f33",
  "3bfffffff67e7e1531191df3bf04201807a09827a33a26223afc22980428184f64fc8ef89f04aa1f636f3f",
  "f9201c4f64fd0f201f1ff3198da89f45747da9ec9899f9990120b8fba89801a038ebaabafb221c0128186f",
  "64ff8bf89f032218333f3f31351d5ff5f9557f5f9fbd99ffffff5f7f7d113519ffffff113f1933f59b3135",
  "39b7373bf97739713d1b5f75fdffffff11371b2a2f7f08ff7a5f2ffa8a2f5f5f3f5b49af5ffcfffe197f7f",
  "3bfffb5fff5e0aafda4f6f7f2b2f7affffff882f5a4f6ffe9bffdf086f5e223f3f0022184f2ff808225f1f",
  "33f9ffffff44767c21221819ff1900221802a3b8313339f3f23affffff002a18ff66fc9afadf44665ce6ff",
  "7ff4e45cefe4fccff45ffff55dc4fc5ffff77fdff55dddf55dc4e65cg12/e7e67efceefcffffffcfe4fcce",
  "fcdfcfe65c322f3fbababf7fa2ffffffff3fb33fffffff7676ff766e7f3bf37fbaaebf32a2bf32a63f3222",
  "3ffa223f322bff7f6fffbafbbf33223f7f6fff5c64ff7f66fc5664ffff75fd5564ff5474fc5f7dfd5ff5fd",
  "546cffffffff5ef4fc7666fefc66fcdf6cfc5f64fcdefcff5466fd"]

/-- Packed bitset 23 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask23 : Nat := sunMask% [
  "777fff4464fc4f66fc6666ff5f75fd5775ff4474fc4464fcfdf5fd4464fc46e4fc4464fc6667fefc66fc55",
  "7dfd4f66fccefcff6766g110/22af3f00a01fcfa8f8ffffff1ff11900a01f44f47cf3a23a19f1190fa0184",
  "6e5dc00b03822a23af8a21f00a8184fe4fccefcdf22b23a622f7fc8a9d8ffffff40215f5f755d40215f667",
  "77e40215a59f15f40315842a1df402178eaabfff8235840f9584f65fccaffff513359322f3f10201fdfa8f",
  "f30201fdffddf54f45f54747f1f221f19ffff30201f1fa09fffffff32223ff8221f5f6cff5f64ff9bf99ff",
  "022ff22ff7f20a0585fa1f820a05f1fb17900a05f44f47c44f45cfffffff0a05803a0d8fffffff2a27af8a",
  "25801a8584ff5fd8af8df00bf583f3f3f173f1b5f3ffb153f1f1f3f1bffffff5f7f7f153f1b1dff1f153f1",
  "b17bfbb153f3b373f3bff3f1bff3f3b5f7fff9fff9f173f1baaafbf88a898cfa8ff88a89fbfb99988bf9fc",
  "cfcfcffffff99f999ffffffeeeddcaaaabaefeefef9bb99aaaabadffdfdfff89f88ba98333f3ff8f8984ff",
  "0f820201f1f3f19fffffff4747c88a89839f11900201913b1f90020382ff23af8aa9f55fd5d4f64fc9af89",
  "f0f221827ff3f2420185f3ff904201f9fb99f04201f44747f26223a1ff11917311906a09805f03826f23af",
  "c2ff8042818cfecfc8ef89ffffffff22f3fa22a3fff2afff23a3fbf3b3fa22f3ff77f7fe6fe7fbbfb3fb33",
  "b3fa2aabfa22a3fa22a3ffbfb3fa2ff3fef6effaafabfa22a3f377f3f8de8984f71fa05701f5f755d8dea9",
  "fcdfcfc0560181df11905ff1817f19905603827623bff62180568184f64ff8ff89fffffff323f7faabafa6",
  "f32fa22327f3f337baabaff67767ef3327a7ff77f32327a22b2fa223f7a66767effffffaafafa6f76feaff",
  "aff22327a22ff3fecedde4f2ffa0f211fffffff00211f64757e10211a19f11b0f211bffffff00213af2f33",
  "aff231aff291a6f67fe8afb9f01231a333f3f11311fffffff11311f1f313913311f5575fd11311919f1191",
  "331f913b19955757d33333bffffff1139195ff5fdffffff33333bg108/666f7f8ca8984f20f88ca89f3f33",
  "3bfffffff6767e1531191df33f04201807a09827233a26223afc22180428184f64fc8ef89f04221f232f3f",
  "f120184f64fd0f201f1ff31989a89f45747da9a89899f999012038fba898012038abaabafb22180128186f",
  "64ff8bf89f032218333f3f3135195ff5f9557f5f9fbd99ffffff5f7f7d113519ffffff113f1933f59b3135",
  "3933373bf93739313d1b5f75fdffffff11371b2a2f7f08ff7a5f2ffa0a2f5f1f3f5b092f5ffcfffe193f7b",
  "3bff7b5fff5e0aafda4f6f7f2b2f7affffff082f5a4f6ffe9bffdf082f5e223f3f0022184f2ff800221f1f",
  "33f9ffffff44767c21221819ff1900221802a3b8313339f3f23affffff002a18ff66fc9afa9f44665ce6ff",
  "7ff4e45cefe4fccff45ffff55dc4f45ff7f77fdff55dddf55dc4e65cg12/e7e67efce6fcffffffcfe4fcce",
  "fcdfcfe65c322f3fbababf7f22ffffffff3f333fffffff7676ff76667f3bf33fbaaabf32a2bf32223f3222",
  "3ffa223f322bff7f6fffbafbbf33223f7f6fff5464ff7f66fc5664ffff75fd5564ff5474fc5f75fd5ff5fd",
  "5464ffffffff56f4fc7666fefc66fc5f6cfc5f64fcdefcff5466fd"]

/-- Packed bitset 24 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask24 : Nat := sunMask% [
  "7f7fff4fffffef6eff7f7fff5f7dff7f7fff6f7cff5f7dg14/6fedffcf6cffff6ffffffeffdf7fffffffff",
  "cffcff7f7g111/6fefff6fffffefaeg14/7fe6g10/a2ff7ff3ffffffff6fe7g10/a6fefff2ff6fbg15/6ff",
  "ffeffffffcfffdcffffffdfffdfdffddddfedfffffffeg18/dfefdfcfedffffefffffeffecfffdcffffffe",
  "fffffdfffdfbfbfbf1g11/3fbd9fdffddf5ffdff5ff57f5ff7ff7g11/5ffbdg15/b3g14/9ffd9fffbfffaf",
  "ffffffffdddfeff8bfbfdf9ffbf9ffffffcffefcg18/cfafdfffffffffaffbffeefe9fbfd9ffffffafffdf",
  "8fbfda3f7fbfffffbbdf3ffbffffff9fff1bffffff5g11/7fff7fffffff5fbffb1f7ffbffffffff3ffbfff",
  "fbbffffff9fff9f1f3f1fafffbf8fffdccffcffffffbfbff9d99fffffcffcg11/bbfffffffeffddcaffafa",
  "fffffffffbffafffbg10/89fffffff3fffffffff984ff4f83fff1f5fff19g10/7cffffff7ff73bffffff5f",
  "f1fb0fe8faffffffffeeff5fff5dffffff9ff89f4fef1a2fffbf6fff5c5f3ff91ff5ffdfbb9f1f20fffffe",
  "ff6f32fb7ff7ffffffff5fe3dg34/8dfffffffff6fbfffff3fff2effff3f3fffffbfff2g12/efffffb3fff",
  "ffffffafffff6fffff2fbffffbg17/abfffaf3g109/bfffffag17/3fbffbffbbff6f7ffeff73fb7g11/6ff",
  "7feffbffaff77ffffffffaffffaffffffeffbff2f3ffa3fffbfffffdfffffff1f3f1fffffff1f71ff7ffd7",
  "f1f2dfb7ff33g13/bffbfffff73bff23fbff3f1bffffff9ffb9f5f6f5g217/ef6fff8fff99cfaff89ffd9f",
  "bf333g13/bf33fbfffbbfffffffcfe9d8bfebfffff63fff22faaffffaffffff8ffa9fcfefdf6g10/c4ff6f",
  "d3ff7ff1ff3f9fffffffff6fdaffefdfffbfbg11/88ffafafffefafff2fe4ffffcffffffaffaff0ffffe3f",
  "3fbf3fffff5ff5f95f7fff9fbd99ffffffff7f7d5f35g14/7ff5dbff7dffff373bff77ff7f3f5bg12/1f3f",
  "1f2fffff1ffffbffaffaffbfff5fbfffdfafffffffff3g10/bg12/4fffffffeffbffffff9g11/dfffff0ff",
  "ffe6f3fbf2fff7a6f2ffa3fbfff3f3bfbffffff6ffeff2f2afb7fff3bffffff6faffa3f3bfbffff3afffff",
  "f2f2f3ag12/7f6f7eg10/5fefffffdff55ffff55ffffdfffff77fdff7g29/e7g19/cffddfdfff5fffffbff",
  "fffbf7fa6ffffffff7fb33fffffffff76ff7f6eff7ff3g14/7ffeffff373fff22g17/bbfffafbfffefff5f",
  "ffff7fe6ff5f75ffff75ff5f6fff5f76fc5f7ffd7ff7g14/5ffcfeff6efeff6effdf6ffcfffffffffeff5f",
  "6fff"]

/-- Packed bitset 25 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask25 : Nat := sunMask% [
  "ffffffefffffefeeffffffff5fffff7f7fffff7cg20/efedffef7effff6ffffffeg14/effeff7g119/efff",
  "ffefeg33/7g11/efeg11/afffffffffeg29/effffeg20/eg33/efefffffefffffeffeeg47/dffddfdffdff",
  "fff57f7ff7g14/dffbdg16/3g18/bg21/eg12/bfbg32/afdfffffffffaffbffeefeffbfdg17/dbg11/bg12",
  "/9g23/7g11/dfbffb3f7ffbffffffff3ffbg12/bfffff5g11/bfffffcffeffffffffbff9f9bg29/effddca",
  "ffafafffffffffbffafffbg10/abg18/9dffcg44/dffdfffffefafffffffffeffdg11/bffeg19/edg11/df",
  "bfffffecg11/eg53/eg253/bfffbffff7ffffff3fbg17/effffffff77g23/bg50/1fffff7g17/bffbfffff",
  "7ffff23fbg12/bffbff5g231/b9g40/bg12/ag34/bfffffdg12/ceg11/1ff3f9g12/affffffffbfbg11/8a",
  "ffbfffffffafff3fedg11/affbg32/bfffbbg35/bg10/bg29/bfffffffbffffbg30/bg10/bg12/eg10/bff",
  "ffffbg29/efffffefefffffffff3f3ffbfffffffffeff6ffeff7fff3bffffffefaffa3f3bfbffff3afffff",
  "fef2f3g13/7fff7g13/eg14/5dffffdfffff77fdff7g29/e7g41/bg17/bfffffffff76ff7fffff7ffbg14/",
  "7ffeffff777fffabg17/bbg21/eg15/5g11/7ffffd7g22/effeffeffefffdg23/"]

/-- Packed bitset 26 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask26 : Nat := sunMask% [
  "g342/dfffffdfffddg30/dfffdg19/efffdeffffffefffffdfffdfffffff9g11/7g14/dfffff7ff7ff7g17",
  "/bg32/bg35/bffffbg30/eg41/bffffbg10/bbdg11/bffffbg30/7g10/bg24/bfffbf1fff7g16/cg13/9ff",
  "fffffffeg11/bg11/dfffffag29/ag18/9ffffcffffff5g28/7g11/5fffffeg18/5g10/abfffff5g12/eff",
  "ffff5ffdffdfffdffff4ffffffff6ff6fffff7ffffffff5ff7dg34/eg18/3g40/bg47/bbfffffbg115/ag1",
  "7/3g20/3g14/6ff7fffffffag24/effbff3g23/dg14/1ffffffffdffdg50/bffbff5g227/8fff99g12/bff",
  "7g32/cffddg11/bfffffffeffffeffffffaffeffdfffdg115/3fffffdffdff5g23/5ff5g14/7ff7g12/7bg",
  "24/9fffbg43/3g34/bffffffdg17/5g16/eeffffeg21/effeffeg14/eg15/7eg28/7g13/efffffdffd5fff",
  "fddffffdfffff77fdff7g30/7g41/bg13/7ff3g11/6ff7ffefffffbg17/eg29/bbg13/5g14/7g17/eg29/e",
  "fefffffeffffffdffffefffffffffeffffffff"]

/-- Packed bitset 27 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask27 : Nat := sunMask% [
  "g348/dfffddg11/eg18/dfffdg19/efffdcg12/dfffdfbg23/dffddffffdfffff57f7ff7g14/dffbdg43/a",
  "g10/ddg11/9ffbfbg30/cfffdg19/9fffd9ffffffefffff8ffffb7g10/bdg11/bg40/bg23/bffffffbffff",
  "f1g16/efffcg11/9f9fffffffffcg11/bg11/dddg33/affffffff3g10/9fffcffffffff7fffd9g23/bffff",
  "fffffdg20/7fff5dffffffbffeffffff5bbg10/cdg11/dfffffdffcg11/eg14/dg38/eg224/bfffffbg17/",
  "3ffffbfffbfffffffefff3fbg27/7g23/bffffffff3g39/7fdffffffff3g23/7g12/5fffffffbffbff5fff",
  "5g228/bg39/bg11/bfbfffffffffeg13/ag132/bg17/bffffbg10/7f7ff7g19/bg10/7bffffff7fff7g13/",
  "bfffff2fffff9ffffbg18/dg11/3g10/bg23/bffffff9g17/1fffff7fffffag17/3ffbfbfffffffffeff2f",
  "fafbg12/effffbg10/7effffff7g17/7fff7g28/5dffffdfffff77fdff7g29/e7g46/eg23/6ff7ffffffff",
  "3g47/bg38/5g10/cg35/effffffdffffcg18/"]

/-- Packed bitset 28 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask28 : Nat := sunMask% [
  "g450/3ffdffdffdff5ffdff7ff7ff7ff7g53/dbg24/bffffffbffffbg30/eg46/bg11/bdffffbffffff9ff",
  "f5bffffff7g11/7fff7fffffff7g10/bg17/bffffff9fffdf5fffdfffffff8ffffdcffeffffffbfbff9fdb",
  "fffffeffeg23/dfffffag14/ag14/8g19/bfff6fag33/7fbfffffffffdfffffcfeg27/cg19/effffffdffd",
  "ffdfffff1ff4fffffeff7ff6g14/5ff7g35/cg18/7g11/7g29/7g46/eg122/ag17/3ffffbffffff6ffffff",
  "ff3ff7g11/6ff7g20/affffaffffffeffbg26/1g14/1ffffffff5fffff7g28/bg18/bffbff5g231/b9ffff",
  "fffffddfffff7g22/bg17/bg19/bfffffffffbffffffdg12/cdff7fdbff7ff1ff7f9g12/affefffffffbg1",
  "5/efafffffag11/effffffafffff7g11/3fffff5ff7fb5g23/5ff7g14/7ff7fffffdg18/dg13/dfffbg18/",
  "bg24/3g34/bffffffbg17/7g15/7feffffeg24/effeffffff7g23/7eg40/7feffffffffd5ffff55ffffdff",
  "fff77fdff7g30/7g25/dg15/bf7ff7ffffffff7fff7g10/6ff7ffefffffbg17/eg29/bbg13/5fffff7ff6f",
  "f5ff5ffffffff5ffffffff6ffdfffff7ff7g17/cfefffffeffffffdffffeg18/"]

/-- Packed bitset 29 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask29 : Nat := sunMask% [
  "g342/dffffffffdddg11/edff9g14/cfffdg19/efffdeffffffcg26/dff7g20/7ff7ff7g17/dg32/dffdg1",
  "4/33fb7fffffff7fff7ffffbfbg12/eff6g14/e3f6g20/6ffffeffffffeafafffaff7bffffff5fff9bdg15",
  "/7bg31/7fffffffffbg24/9g21/d8fffcg13/9fbfffffefefffffffffbfffbfffffffefdfffbfbg29/8fff",
  "bffbg10/89ffffcffffff5fffff5g11/7g20/3f5fff7f5g15/7ffdffffffffafafffff2g12/bbg21/ebfff",
  "ffffeffeg14/7ff7fffffffbg12/eg14/eg15/efafffffeg12/7ffaffbfffff7ffefeg15/afffffbg20/7f",
  "fffffffafafffeff3fffffffaffa9cg10/dfffff5dfffffffffefeg11/bffffff7ffbdff7fbfbe7fffbfff",
  "fff67ff5effffffaffag14/affbffeffffeg23/efff3g14/6ff7fffffffbeffffeg11/effffffeffbfffff",
  "3g11/dg12/dg19/dff5g23/dg18/dg16/7ffffffff3ffbg17/3fbfbf7bffff7ff3bfffffbfffbfffffffbf",
  "bfffff7g14/7g20/bbbg330/33ff7fdffdff5g23/1bf7g14/73f5fff7f5fffffffbffffff77ff7g14/bffb",
  "g23/5fffffdbfbg10/3bfffffffffbffffff4effdg11/7bffffffdfffdg14/eg11/6fa9efffffcffffffff",
  "f3fdfffffffef67efff2g15/efbfffffffff7ff3efffffff7ffdg14/6f67ffffffff6ff7eeffcfdfffffff",
  "ffdddf6fedffff77fdff7g26/e7g31/67ffffffffafabffffeg11/3g11/eff7ffefffbg10/7ff7fffbf7g1",
  "4/7g12/afbfffbf2ffffffff5efdg23/7fffefffedg26/5g14/dffffefffffffefffffef7ff"]

/-- Packed bitset 30 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask30 : Nat := sunMask% [
  "g342/dffffffffdddg12/dff9g14/dfffdg19/efffdeffffffeg29/7g20/7ff7ff7g17/dg104/eg38/bg14",
  "/5fffbfdg15/7g67/bg22/efffeg13/dg33/dg35/affffffbg11/9ffffdffffff5fffff5g11/7g22/5g24/",
  "dg10/ag41/ebg25/7ff7g20/eg14/eg42/bg64/bffffffbg61/7g23/eg29/eg38/3g14/6ff7g13/eg11/ef",
  "fffffeffbg30/dg19/dffdg42/dg457/7fffffdffdff5g23/5ff7g14/7ff5g42/bg43/3g75/defffffcfff",
  "ffffffbfdfffffffffefffffag30/3eg10/dg17/7g13/effcg18/dffff77fdff7g72/bffffeg11/3g11/ef",
  "f7ffeg38/7g14/bg14/5g35/dg41/dffffeg18/"]

/-- Packed bitset 31 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask31 : Nat := sunMask% [
  "g342/dg26/bg14/dg35/eg29/7g23/7ff7g17/dg86/effeg51/bfbfffag10/7fffffdg83/bg128/ag75/7g",
  "13/bfffffag44/effeg14/7ff7g20/eg30/efbg33/eg53/bfbfffeg43/eg20/7g12/7g10/67g10/eg161/d",
  "g62/7ffffffff7g32/7g404/dfffffdg23/5g17/7g42/bg35/bg10/3bg187/cg15/6fffffff7ffdff7g27/",
  "7g31/6g41/eff7ffeg17/7g20/7g14/bfffff6fffffffffeg29/eg65/effff"]

/-- Packed bitset 32 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask32 : Nat := sunMask% [
  "g342/dg22/eg18/dg23/effffeg36/7g23/7ff7g17/dg158/7fffffdg48/7g34/bg22/efffcg15/bfffffe",
  "g11/bg11/efdg35/afffbg13/ag75/7g13/ag68/7ff7g20/eg14/eg107/bg47/efeg18/7ffbffffffffe7g",
  "10/67g172/dff7g500/7fffffdfffff5g23/dg17/73f7g20/77g17/bg46/3bg16/5g162/6fffffffdg15/e",
  "fffffff7fffff7g27/7g43/afffffeg23/eff7ffeg17/7g35/bg14/7eg25/7fffefffeg42/dffffeffffff",
  "fefffffeffff"]

/-- Packed bitset 33 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask33 : Nat := sunMask% [
  "g342/dg23/dg17/cfffdg23/dfffffffcg29/7g20/7ff7ff7g17/dg32/dffdg92/effffeg24/5fffdfdg83",
  "/dg128/eg12/7g17/7g28/7g35/7g47/eg14/7ff7g53/efffffeg98/effffeg48/7g23/effffeffffffeg1",
  "61/dg509/dffdffdg23/5g17/7g89/7g33/7fffffffdfffdg28/edeg27/67ffff6g30/7eg27/7g17/cg18/",
  "dffff77fdff7g59/7g41/eff7ffeg23/7g35/7g91/eg18/"]

/-- Packed bitset 34 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask34 : Nat := sunMask% [
  "g223/afffffffcfcg13/ef4fffffffffbf6fefbf7fbffffff76f5ffffffff76f7faffffff77ffff7ff5fcf",
  "efefffafffbg24/dfffddfffffffefffeg18/deffdfffffffeeg10/efffdcdffdfdffffffdfffddffffff9",
  "fff9g13/dffddffffd5ffff77f3ff3bg16/99g25/7ff5ffbg17/23ff7eg12/3ffbfbfef27g25/63f7fffff",
  "ffffefffeffffff77g10/eefeff22ff7bg10/bbdg11/bfffbg11/7f1fffbbg12/77ffbg23/7fffffffbfff",
  "ff1g12/afffefffcg13/9fafffffeg11/bfbfbfffffffefddg34/afffbffbffffffffaff9deffcfcffffff",
  "7fff99g11/ebafa99fbf3fbffffff3ff5g20/77ff5dfffdffbafaffafff19g10/18dffffdffffffdffddff",
  "ff41ffeffff7ff73bfff7ffffffff17f5dfffffffa6ff3affffffefffdfdffdfcfffeg140/7g14/efeg18/",
  "3ffbbfffffff27fffbffffffeg29/aaffffeffffeffffffbg12/7f77efbf3fafff7ffffffff22f3fffffff",
  "f66f77eg12/7ff7ffeffbff22ff7bffffffeeffdfeg18/af91ffeff7f9bf11bfbf3g21/ef7g12/5f7ff7ff",
  "aefbff0bff5g223/8eff98cffcfcffffffbff3g23/3ffffffff87f99ffffffff6f7bfffffffc7fffcdff5f",
  "cffffff86ff5g115/3fffffdffdffffffff9ffdbbg12/dffdbg13/33fdffffffffb7f7bbffffff77ff7f5f",
  "f5ffffffff9bffbfffffff0bfffbfffffeffffffdffffbg12/3bfffffffffbffffff4g11/3ffffbffffffe",
  "ffffefffffeffffff0bg11/6ffdeg12/dg12/6fefeeffe5eg12/c6g11/7ff7effffffd7ffdffffffefffff",
  "fc6ff7ffffffff6fffcfffdfcfffffffff5ddfefcdffff77fdff55g26/7ff7g13/dff5fcfefffffffffdg1",
  "0/bffffeffffffff7ff3bg10/eff7ffefffff3g11/3bg34/bff7g11/5g20/7fdfff7fffefffeg31/efffef",
  "fffffdffffcdff7fcfefefff6fffd"]

/-- Packed bitset 35 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask35 : Nat := sunMask% [
  "g365/eg18/dg11/eg11/effffcg12/dffffdffffffbg17/dffdfffffdfffff7ff3ff3g17/bg32/bg17/bg1",
  "7/bffbg56/7g17/7g16/bg12/bg35/7g35/bfffff5g16/efffcg13/9g21/bg11/dg35/ag20/effcfcg11/9",
  "g21/7g11/5g20/7ffffdffffffbffefffffff9g11/cg12/dffdfffffcg26/dg23/eg14/eg230/bg10/efff",
  "fffbg16/efff3g14/7ff7g11/7g23/bfffffffbg33/bffffffffdff5fffff3g23/7g20/bffbff5g227/aff",
  "ffbeffffeffffffbffbg23/bg11/bg20/effffeg12/eg119/bg53/7g11/bff7fbffffff7g29/affffbffff",
  "feg24/3g29/bffffbg24/4g44/effeffeg31/effffffdg17/cg16/efffffefffffffff5fffffcfffff7fff",
  "ff7g77/eg11/3g11/eff7ffefffff3g47/bg49/eg35/effffffdffffcg17/d"]

/-- Packed bitset 36 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask36 : Nat := sunMask% [
  "g353/dfffffffefffeg18/deg22/effffeg24/dg20/dg14/7g20/dg164/dg83/bg22/efffcg13/dfafffff",
  "eg11/bfbfffffffffefdg35/afffbg53/bfbg33/7g11/afag50/7ffffffff7g20/affffeffffffeg14/eg1",
  "55/efeg30/a7g10/eg29/efffffeffffeg21/7fefffffffff7g11/bffffffffeff7feg18/effbg338/ceff",
  "fccffcfcfffffffff7g32/dffdfffffffff6f7ffffffffe7fffeg132/7fffffdg29/dg18/bg10/bff7ffff",
  "ffff77g17/bg10/4bfffffffffeg24/3bg16/dg162/6fffcfffdfcg13/efefffff7g83/eg23/eff7ffffff",
  "ff3g11/bg35/bg14/5g22/dfffffffefffeg42/dffffcfffffffefffffeffff"]

/-- Packed bitset 37 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask37 : Nat := sunMask% [
  "g247/eg15/efbg23/6fffefffffff7fffffffffdfffffffbg41/efffeg18/deg22/effffefffffdg36/dff",
  "dg14/7g50/7g146/bg71/bfffff7g20/cg13/dfffffffeg13/bfffffffffefdg35/eg176/bg11/aeg10/eg",
  "10/efffeg155/efeg30/eg72/7f7fefffffffff7ffffffffbbfbffffffff76f7g17/7fffffbfff3g340/eg",
  "60/6g10/e7g17/7g173/bg10/b7f7ffffffff77fffffff7fffffffffbg28/dg17/3g17/dg23/effffeffff",
  "feffffff7g140/7fffefffffff7g53/7fcg27/eg23/eff7ffffffff3g11/bg35/bg37/dfffffffefffeg42",
  "/dffffcfffffcfffffff7ffff"]

/-- Packed bitset 38 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask38 : Nat := sunMask% [
  "g348/dfffddg11/eg18/dfffdg19/efffdcg24/dg17/dffdg11/7ff7ff7g17/dg68/bffbfbg30/eg35/eff",
  "effaffffbg10/bbdg11/bg71/bfffff3g16/efffcg13/9g21/bfbfffffffffdg35/affffffbg11/9ffffcg",
  "12/dg22/7g11/5g24/5g10/affffff3g12/eg21/ebg49/eg14/eg140/7g14/efeg18/7g23/eg29/afffffe",
  "ffffeg23/efff3fffff7ffffffff6ff3g11/7feg18/effbffaffffbg10/dg22/bffffffffdffdfffff3g23",
  "/7g12/dg10/bff7g227/cfffddcffffcfffffffff7g32/cffddg10/7ffffffffeffffeg12/eg119/3fffff",
  "dffdg26/dg17/7ffdg11/7fbffffff7fff7g13/bfffbfffffff1ffffbg30/3g34/bg24/6g15/deg27/efff",
  "ffeg30/7eg10/dg17/7g16/dg11/ddffffedffff77fdff7g30/7g41/bffffeffffffff7ff3g11/eff7ffef",
  "ffff3g47/bff7g38/7fffffffeg42/dffffcg18/"]

/-- Packed bitset 39 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask39 : Nat := sunMask% [
  "g330/cffbdcffffffdffffffffdddffffffefffffdff9g14/cfffdffffdfdg12/cff9deffffffcfffffdff",
  "fdfffffff1g11/7g11/5fffff7ff7ff1ff3g17/dg32/9ffdg29/ag62/effffeg12/bg11/3fff1fdg15/5ff",
  "fffff7g11/3fff7fffffff7g27/bfffffff9fff9g13/8ffaddfffeffdff89ffff9ddbfff9feffeffffffff",
  "bffbffffffffeffdfffffag14/affbg11/9df9fff9g10/a9efffefeffff1g16/e7g10/37g10/dfffffcfff",
  "fff3efffffffffddg11/dffff7g11/efeffffffdff8fffff9df1ff2dfffffff7ff2ff7ff7ffffffff5ff7d",
  "ffffafdg12/bff95g10/9dg16/abg10/abg11/bg10/efffffbg24/bg11/bg10/bbffffbbfffffffcffffc4",
  "ffffe5g10/dffffffeg11/7g11/5g10/dg12/cffffeffffffcg17/affafeffffffbffag11/eff6ffefffff",
  "3ff7g11/7ff7g13/effffffeffbfeffffffeffbffbffbg13/effffff5ff7g11/7ff7fffff5ffdff7g53/5f",
  "f7g224/9fff9dffffff9fffdfffff7g11/7fffffffbg11/dfffdg11/bfffffffbg11/9fffffdfffdg12/cd",
  "ffffd3ff6fffff7g14/affeffbg28/effffffbffffeffffff8ffffffff7ffffffff3fffff5ffdffdfffdg1",
  "9/1ff7g14/7ff7fffffdfdffff7g11/9g13/9fffbg23/7fffff5f7g11/3fffffbg27/7fffffffbfff5g13/",
  "7fffdg10/e5ceffffcdff6fffffffdffffffeff67feff6ffffff7fffffffeff7g12/7effffffcfffdeg10/",
  "dfdff7dg11/7feffcfffffd5fffffffdffedffff77fdff7fffff7g24/7g28/7dg11/bf7g14/3g11/eff7ff",
  "efffffbg17/eg17/bg11/bbg16/efffffefdfffdg11/efffffeg29/cfdfffffefffffffffdfeg18/"]

/-- Packed bitset 40 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask40 : Nat := sunMask% [
  "g438/5g11/7g17/7ff7ff7ff7g53/dg29/eg62/effffeg12/bg15/7g17/5g23/7g47/dg13/8fffddfffeff",
  "ffffbffff9ddffffffeffeg23/dfffffag14/ag14/ddg17/dffffeffffff5g16/e7g10/37g10/dfffffcff",
  "ffff7g11/dg11/dg25/dffcfffffbdffff6ffffffff7ff2ff7ff7ffffffff5ff7dffffag29/ddg17/bg10/",
  "ebg28/bg24/bg11/bg133/ag26/eff6ffefffff3ff7g11/7ff7g20/eg41/5g14/7ffffffff5fffff7g53/d",
  "g227/dfffddffffff9fffdg25/bg11/dfffdg19/bg17/dfffdg19/3ffefffff7g14/affeffbg28/eg11/eg",
  "24/3fffff5g29/1ff7g14/7ff7fffffdg18/dg13/9fffbg43/bfffffbg69/5ceffffedffefffffffdfffff",
  "ffff7ffeff6ffffff7g23/7effffffdg15/dg17/7ffffcg23/77fdff7fffff7g54/dg11/bf7g26/eff7ffe",
  "fffffbg17/eg53/efdfffdg17/eg29/cfffffffeg11/eg18/"]

/-- Packed bitset 41 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask41 : Nat := sunMask% [
  "g342/dg23/dffdg14/cfffdg19/dfffdg17/dg19/7g20/7ff7ff7g17/dg35/dg92/effffeg244/dffffeff",
  "ffff5g17/7g22/dfffffdg18/dg16/7g44/7ff6g14/7ff7g158/cffffeffffff5g41/5g23/effffeg24/eg",
  "56/7g20/eg65/5ffdg463/eg11/eg24/7fffff5ffdffdg23/5ff7g14/7ff7g66/7g19/7g33/7g11/dg17/d",
  "g11/defffffcg21/7fffff6g30/7eg27/7dg16/cg18/dffff77fdff7g59/7dg40/eff7ffeg139/eg11/eg1",
  "8/"]

/-- Packed bitset 42 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask42 : Nat := sunMask% [
  "g342/dffffffffdddg12/dffdg14/dfffdg19/cfffdeffffffefffffdfffdfffffffdg11/7g20/7ff7ff7g",
  "17/dg32/dffdg110/bg15/bfdg15/7g31/7g35/9fff9g17/ddfffeg13/dfffffffffeg11/bg11/dfffffbg",
  "29/9dg17/9ffffeffffff5g17/7g10/7g11/dfffffdg18/dg11/dg40/6ffffffff7ff6fffff7ffffffff7f",
  "f7g54/bg40/bg24/bg22/bbfffffbfffffffeffffeg48/7g23/effffeffffffeg17/ag38/3g17/7g13/eg1",
  "1/effffffeffbffbg38/7ffffffff5ffdg56/dg356/7g14/effeg31/eg11/effffffag17/3fffffdffdffd",
  "g23/5ff7g14/7ff7fffffdg32/9fffbg43/3g75/defffffcg11/dfffffffff6fffff6g30/7eg10/dg11/dg",
  "17/7ffffcfffffd5g16/77fdff7fffff7g24/7g29/dg11/bg16/3g11/eff7ffefffffbg47/bbg22/eg23/e",
  "g37/eg11/eg18/"]

/-- Packed bitset 43 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask43 : Nat := sunMask% [
  "g330/cfffdeffffffdg17/efffffdg17/efffdg19/cfffdg25/5g11/7g17/7ff7ff7ff7g53/dg92/effffe",
  "g28/7g89/dg16/edffffefffffdg17/eg23/dg35/ddfffffdg10/edffffeg24/7g11/7g10/dfffffdg18/d",
  "g11/dg25/dg23/7ff6ff7g11/7ff7dffffffdg16/dg11/dg16/eg212/effeg23/eff6ffeffffffff7g11/7",
  "ff7g20/eg41/5g23/5ffdff7g56/7g224/dfffdg29/7g61/dfffdg19/7g26/eg68/7fffff7fffffdg23/5f",
  "f7g14/7ff7g38/dg93/dg28/e5eeffffedg21/7feff6g30/7effffffcg15/dg22/eg23/77fdg62/7dg40/e",
  "fffffeg79/dg53/dg36/"]

/-- Packed bitset 44 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask44 : Nat := sunMask% [
  "6f3048c9ffc966666f4020e85171dd6a236bf46c4f72f26af171f9f0f048ebaaeaef3848ef226a4020cac0",
  "2848f9f1f9e2f26f40224832236a99ffd974fcef1020489fbbdd54644cfcecccfffffff120f832f26b98a8",
  "c83f2868d0206ad8acca10fa4af131f9b2f26f10224820afdfa8ffd8eceffff5bf5f3fbfff64ffddf5ef5c",
  "61ff5af5aff8a2ff58e8afd8ffffffa0af7af1ffd920bf59f1bff9e6ff7f22af584c754cccffccffffff44",
  "6f4cf57fdd44654cf6676efffffff565ff55ff5ddeedcc6f6dcdcce56f4c65cc44ed4cf575fdffffff4de7",
  "4c1f315b9bffdf77755f13395bfffddff7755fff755f13f35ffb31fbf3f15fdbb9db3f3bfbg13/3395bf33",
  "1fbb3f37fffffff00284888ffcc646f4f0028481139dd482848f46cfcfffffff12ff820f858cfa8cffffff",
  "f802cea4c6ccc113959ff39f9a6fa7f002a4835f1f9fdfff9f575ff15f3f91531fdf577fdff75fd55f1f9f",
  "d39f995f1f99db9f93f39f9ffffffb531ff1579f9f531f9b7f3fff733f9aefaee8cffc8ecfcdfaefbea9df",
  "9fd9dfbd9fcfccefffffffdf8faffffff8cf8c8aff8c88cf8ea8cf9caccf8c8fdfff9aefeef8cfef83bb77",
  "b88ffcf65e44ff0e44819b7df04a448ffffff00f449f1aff8f0f4488faccfffac48ffffff02b4c840ac48f",
  "9bdf9a2fe6fffa648aaaafeaeffdcfdfddf8ca8dcd9b9ddcfa8ddfcecdcbbfafef9a8fe88f8dc99b9ddfff",
  "fff88b8ff8aafdc88a8dcf9b9fdfafaffaaaag110/44f45cccffcc64644fc464fc5575fd44744cf464ccc4",
  "f54cffffff45f44cccecdcffffffc4646e5575dddcecccf575ffffffff44664c18204ad8ffcff4644fd464",
  "4c11f1dd99a8c8f7f66e10f048f56ffc10f0589aa8cf3f2ff890206a5020cffffffff333fbb3f26f302248",
  "2f226fccffcc6c644f0061481f31dd22226af46f4cfffffff120ff08f049f8a8cf2ffb6ac464fe0020c8f0",
  "2848f331fba6f26f55775f72326bdcffcd74644f502f4f7333ff503059f5755d72fa6bf1a4fd50f04dd8e8",
  "c9ff2849f4646f5020c9fffffff1f1f9f2f26f5022499afac88fffc9eefecfcefeccdfffdd9bfbdffeffcc",
  "8affc8fffaf88ffacc8afae8effecf8afbea8afac98afacafbfbf9aafaef8affcg109/1131f9ddfffd7f75",
  "ff1131f93133fd3131f9f575fdd5f5fdf139f999f9f999bdf93f39f99131fb1331f9d9f9f9f139f9b3f3ff",
  "5777fd23267a89ffd865f45f01245c99bddd01a458f5755d01f458ffffff11f458abfefa2f2c5881f47b21",
  "24d8457d7cf135f9a3ffff01265f20f04a88ffca64644ff0204a1131dfcfb8caf4644f00f04af322faffff",
  "ff88a8ca2ff84a91357b0020cf88a8eef131fbb3f37f00226a08305a88ffdfffffff0f205a1131df11315f",
  "f464de00f05af524fb08f05aafa8fa2f395ac1217affffff002f5ef375ffa2f27f40237a04f0488cffe864",
  "ffff0cf04815f1ddf4f848f7f77f15f35ff7f2fa0cf048acf8c82ff848f4f06affffff0ff9f8f5f1f9e6f7",
  "6ff5f3f922226aaaffea66666fffffff3333fffffffffe667e22ff6ef3f2fa23f26afbbbfb6f7e7fbb377b",
  "aaaaea222b6ef777fffff26faaaaead4ef4cfcffec74ff4f54ef5cf5ffdd54ef6cf4ef4cfffffff5effc54",
  "ff4ddcefccffef4cd5efee54efcdd4ff4cf5fffdf6ff6fffefcd"]

/-- Packed bitset 45 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask45 : Nat := sunMask% [
  "4f3048c9ffc966666f4020685131dd62236bf4644f72f26af131f9f0f048ebaaea6f3848ef226a4020ca40",
  "2848f1f1f9e2f26f40224832236a99ffd974f46f1020489fbbdd54644cfcecccfffffff120f832f26b98a8",
  "c83f286890206a98a8ca10fa4af131f9b2f26f10224820af5fa8ffd8eceffff1bf5f3fbfff64ff5df5ef5c",
  "21ff5af1aff820ff58a8afd8ffffffa0af7af1ffd920bf59f1bff9e6ff7f20af5844754cccffccffffff44",
  "6f4cf57fdd44654cf6676efffffff565ff55ff5ddcedcc6f6d4dc4656f4465cc446d4cf575fdffffff4567",
  "4c1f315b9bffdf77755f13315bdffddff7755ff7755f13f35ff331fbf3f15f9bb9db3f3bfbg13/3395bf33",
  "1fbb3f37fffffff00284888ffc8646f4f0028481139dd002848f46cfcfffffff12ff800f8588fa8cffffff",
  "f80286a446ccc113959ff39f9a2fa7f002a4815f1f9fdfff97575ff15f3f91531fdf577fdff75fd15f1f9f",
  "531f915f1f99db9f93f39f9ffffff1531ff1539f9f531f9b7f3fff533f9aefaea8cffc8ecfcdfaefbea9df",
  "9fd9dfbd9fcfccefffffffdf8faffffff8cf8c8aff8c88cf8ea8cf9ca8cf8c8fdfff9aefaef8cfaf833b77",
  "b88ffcf65e44ff0a44811b7df00a448ffffff00f449f1aff8f0f4488faccfffac48ffffff00b4c800ac48f",
  "9bdf9a2f66fffa648aaaafe88ffdcfdfddf88a8dc99b9dd8fa8ddfcecdcbbfafef9a8fe88f8dc99b9ddfff",
  "fff88b8ff88afdc88a8dcf9b9fdfafaffaaaag110/44f45cccffcc64644f4464fc5575fd44744cf4644c44",
  "f54cffffff45f44cccecdcffffffc4646e5575dddcecccf575ffffffff44664c10204a98ffcf74644f5464",
  "4c11f1dd99a8c8f7f66e10f048f56ffc10f05898a8cf3f2ff890206a1020cffffffff333fbb3f26f102248",
  "2f226fccffcc64644f0021481f31dd22226af46f4cfffffff120ff00f049f8a8cf2ffb6ac464fe0020c8f0",
  "2848f131fba2f26f55775f72326bdcffcd74644f502f4f7333ff503059f5755d72f26bf120f950f049d8a8",
  "c97f2849d4646f5020c9fffffff1f1f9f2f26f5022499afac88fffc9eefecfcefeccdfffdd9bfbdffeffcc",
  "8affc8fffaf88ffac88afae8effecf8afbea8afac98afacafbfbf9aafaef8affcg109/1131f9ddfffd7f75",
  "ff1131f91133fd1131f9f575fd55f5fdf131f999f9f999b9f93f39f99131fb1131f999b9f9f131f9b3f3ff",
  "5777fd23267a89ffd865f45f01245899bddd012458f5755d01f458ffffff11f458abfefa2f2c5881f47b01",
  "24d8457d7cf135f9a3ffff01265f00f04a88ffca64644ff0204a1131df8fb8caf4644f00f04af322faffff",
  "ff88a8ca2ff84a91317b0020cb88a8eaf131fbb3f37f00226a00305a88ffdfffffff0f205a1131df11315f",
  "f4645e00f05af120fb00f05a8fa8fa2f395a81217affffff002f5af131ffa2f27f00237a04f0488cffe864",
  "ffff04f04815f1ddf4f048f7f77f15f35ff7f2fa04f0488cf8c82ff848f4f06affffff0ff9f8f5f1f9e6f7",
  "6ff5f3f922226aaaffea66666fffffff3333fffffffff6667e22ff6af3f2fa23f26afbbbfb6f7e7fb3337b",
  "aaaaea222b6af777fffff26faaaaea54ef4cfcffec74ff4f54ef5cf5ffdd54ef6cf4ef4cfffffff5effc54",
  "ff4ddcefcc7fef4cd5ef6e54efcd54ff4cf5fffdf6ff6fffef4d"]

/-- Packed bitset 46 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask46 : Nat := sunMask% [
  "ff3g10/eg17/afbfffffdfffffffff77ffffcf9ffffbg24/dfffffffff2fffffebffff67f6ffffffffeg14",
  "/dg11/dg14/6ff7fffffeffffffff7ff7ffffffff7ff7ffffffff6fffffeg17/eg17/cffffffff5ffdg14/",
  "dfffffdg20/dff7g14/eff5ffcg29/4fdg15/5f7fff7ff7fffffdffffffffdfdffff77fff6ffeg17/6ffff",
  "fdg10/dg11/ddff7fdfffffffff7fb7ffbf3fffff75fffffdg22/d7g21/3b5g11/dffffffffbf9dffbf9ff",
  "ff7g10/b3ffff7f9ffffbfdffffffffbfdfffffffff7fd7g11/7ff3bf7ffffbg23/bg17/bffff7bfffff7f",
  "fffbg17/73g22/b7ffffffeg10/eg11/bfffdfbfffffcfffffffffdg31/bg17/eeffffeffffbg10/dg11/d",
  "fffff5f7g11/dfffffffff5fdg27/5fdg21/abafffffffffdg11/9fbfffffcg11/bfffffffffefaffffbg1",
  "0/dfdfffffffffefefffffffffbfefffbbeg220/bbfffffffffdfdg15/df8fffff67ff4f87ffffffff7f2g",
  "15/5fd7fff7ag17/67ffef65fffba6g10/cdg10/bdg21/bbffffff4fffbfcg10/7fffff3fffffdg12/7fff",
  "f77ff33g10/dg11/bg12/7g10/1bffff5g17/5ffffff7g16/3fffff3bffffffaeg10/eg17/bg12/eg10/ae",
  "fffffeg22/eeg10/eefffffeg218/33e7g20/bfffff7f6ffff777g14/7g17/3ff7fff77fff7ff7ffffffff",
  "3fffff3b67g166/ag27/eg17/bbffff4g23/dfdfff4fcfffffffff5g11/dg19/7g21/6f7fffffffff27a7f",
  "fffffffefefffffffffbfbg10/767ffeff6ffffbfff7f26g14/bf7fffffafff6ff6g10/67ffafefffcff4f",
  "fffffffcffdffffffffdg14/5ffffffff7g23/dg23/6ff6fffffef"]

/-- Packed bitset 47 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask47 : Nat := sunMask% [
  "g33/bg21/dg53/7ff7g23/dg56/7ff7g125/7ffdg29/5fdg15/dfffff7g17/dfdfffffffff7g49/ddff7g1",
  "9/bg35/d7g21/bb5g23/dffbf9g15/bbffff7ffffffbfdg35/7ff3g54/7g29/7g54/bfffffbg87/dg17/5f",
  "7g21/5g31/dg21/bfbfffffffffdg11/9fbg17/bg27/dfdg27/bg233/dg17/df9g21/7g17/dfd7fff7g19/",
  "7fffff7ffffb7g11/dg11/dg22/bg23/7fffff7g18/7fffff7g112/bg321/3bf7g20/bfffff7g23/7g17/b",
  "ff7g26/3ff7g212/bbffff5g23/dfdfffdfdg21/dg43/7g11/b7g22/bg23/bfffff7g17/7g12/7g10/77g1",
  "1/dg95/7fffffff"]

/-- Packed bitset 48 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask48 : Nat := sunMask% [
  "g31/bfbfffffdg22/bg34/affffffbg142/cg77/cg29/5fdg15/7f7fff7g17/dfdfffff7fff6ffeg23/dg1",
  "0/dg11/ddff7fdg17/3fffff75fffffdg23/7g21/bf7g22/9fffff9ffff7g11/3g11/bfdg35/7fffff7g28",
  "/bg23/bg10/bg41/bfffffffeg10/eg11/bfffdfbfffffcg59/eeg38/5f7g11/dg39/7g23/ag31/cg28/bg",
  "12/dfffffffffeg11/bfeffffbg234/dg15/df9g11/9g27/dfdg36/6g10/dg12/dg22/bffffff5g16/7fff",
  "ff7g18/7fffff7ffbbg70/dg23/bfffffbbfffffffeg10/eg48/eg23/eg10/eeg254/7f7ffff777g14/7g1",
  "7/7ff7ffffffff7ff7ffffffffbfffff3bf7g194/eg23/7g25/dfffdfdg21/dg19/7g21/7f7g10/7f7g10/",
  "eg11/bg10/7g12/bg23/7fffffeg17/67g11/eg35/dffffffff7g23/dg23/6ff6fffffff"]

/-- Packed bitset 49 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask49 : Nat := sunMask% [
  "g62/bg41/bg142/dg26/dfffffdg23/7g17/7ffdg29/5fdg15/5f7fff7g17/dfdg59/ddff7fdg12/7ffff3",
  "g35/d7g21/bf7g22/dfffff9g16/3g11/bfdg22/d7g81/bg41/bg30/bfffdfbg105/5f7g75/bg73/dg27/b",
  "g251/df9g39/dfdg36/7g23/dg22/bffffff5g16/7fffff7fffffdg18/7ff3bg52/5g17/5g29/bbg358/7f",
  "7g21/7g17/3ff7g11/7g14/7ff7g212/bbg30/dfffdfdg21/dg19/7g23/7g224/"]

/-- Packed bitset 50 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask50 : Nat := sunMask% [
  "g13/eg17/afbfffffdg15/cfbffffbg41/bffff77f7ffffffffeg41/6ff7g14/7ff7ffffffff7ff7g14/eg",
  "17/eg17/eg77/cg29/4fdg15/5g23/dfdfffff7fff6ffeg17/7fffffdg10/dg11/ddff7fdg17/3g36/7g21",
  "/3f5g11/dg10/dfffbf9ffff7g10/bbffff7fbffffbfdg35/7ff7g31/bg22/7bfffff7ffffbg18/3g22/bf",
  "ffffffeg10/eg11/bfffdfbg15/dg31/bg39/dg17/5g13/dfffffffff5g29/7g23/ag11/dg11/9fbfffffc",
  "g11/bg27/dfdg27/bg233/dfdg15/df8fffffe7ffff9fffffffff7f3g15/5fd7ffffag17/77g11/7g10/cd",
  "g10/bdg22/bffffff5fffffdg10/7fffff3g18/7fffff7g113/eg10/eg41/befffffeg41/eg490/bg27/eg",
  "17/bbffff5g23/dfdfffdfdg21/dg43/7fffffffff27f7g20/bfbg10/767g10/bffffffeg16/7fffffag17",
  "/77ffaffffffffdg11/dg23/5g59/7fffffff"]

/-- Packed bitset 51 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask51 : Nat := sunMask% [
  "g108/b22f6g10/cg21/efcfffffffff333ffffffff9ffdefffffffd2f66fffffff92ff5ff735ffffffffd3",
  "3fffe0eg11/eg15/ecfffff7eg11/bg10/ceg10/1g10/e0ffffffbg10/bbffffcg29/7f7eff6e7efffffff",
  "f7f7ffffffffdeedefffffffccf7ffffffffe6ffeff5f5ffffffffddffdf9f3g24/ddff7f55fff757fbff3",
  "7fff37ffffffffdfffdg21/7ffff735ffbg11/9fbf7g19/9fbbfffbbb5ff7g22/dfbfdfffffff93g10/93f",
  "fdfffbfffffffffd7ff7ff5g22/bfbg11/7dfffffdg14/bfbg21/9f7ffff73dffbffbfff73fffffffeg10/",
  "cg11/bfffdfbfffdfceg10/bg23/ceffffffffdg13/effffffffbbff7fffffffeffcffffffffbfffdfe6e4",
  "4fffffffaff64ffbg10/bffdg20/e0ff5ffdfdffbafeffffff5faag13/dffffffffdfbddfefacfffeg11/b",
  "bfffffffff99bddfffffff88fcffffffff88efdffdfdfffbfeg226/2f4g10/dffffffffbffffffdedcff7f",
  "77ffff14ff77fffffffff9aafcfffffffd4f57g14/737fffffbfffbff7faf7f6fffffffefecg10/bfffae6",
  "a6ffd6f6ffffffffb33g21/cf5fffffffffa6f4ffff7ffaefaffdd7f5g27/bbfffffffffdg22/d8eg10/cf",
  "eeg26/bg352/bfbg10/77f7g19/bbg10/b7ff7ffffffff77f7ff777fffffffffb3f7fag11/efedg14/efb9",
  "ffffffffbff1ffff33ffffffff9dadffffffff9df5ffffffffafeffffd35ffbffbffddffffc8bfdg32/cee",
  "ffbff8dg13/bfbfffffffffc9fdffffffff88efdfffffffbbfbffddfffff6ff6g22/ddffcfceff7f77ffff",
  "75g28/66g14/df5fffeg10/afbfffffffffefeeffffffffbg13/6fffaffffffff3g20/bff77fffffffefff",
  "eg10/ag10/efeg23/dff4efeffeffeffffffff7g22/ddffeffffffff4g11/effffffffdf"]

/-- Packed bitset 52 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask52 : Nat := sunMask% [
  "g109/37f7g34/dfffffffff33g12/dfffffffff3f77ffffffffbg17/bbffff4eg28/cg30/eg22/9g23/cg2",
  "9/7g17/7f7g10/edfffffffffdf7fffffffffeffeg14/dffdg28/ddff7fdfffff77ffffb7ffff7g12/dg45",
  "/bf7g22/bfffffbg28/bfdg23/dg17/7g27/bg18/dg57/73fffffffeg10/cg11/bfffdfbfffdfcg11/bg33",
  "/dg13/eg12/7g10/cg15/7f7g11/eg17/dg21/dg13/effffff7ffag13/dg10/bffffffcg15/bbg11/bdfff",
  "ffffff9fcfffffffffaeg10/bfeg226/bg42/beg52/bfffbffffffff6g10/dg24/7g10/3g23/5g12/cg10/",
  "affffff5g27/bbfffffffffdg35/dg29/bg354/bg10/77f7g32/7ff7g26/b3f7g146/eeeg33/bg11/aeg10",
  "/bfbfffffffff7g25/dfffdfdfff7f7g35/7g34/bg11/eeg22/6g12/3g23/7g12/eg10/ag10/efeg32/eg1",
  "1/7g35/cg11/eg10/"]

/-- Packed bitset 53 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask53 : Nat := sunMask% [
  "g157/bg10/9g23/dg17/dbg35/cfffff7g35/7g11/dffffffbg10/bbg63/defdffffffffeg11/effffffff",
  "dffffffffddg31/dg11/dffbg49/3dg146/bfbg11/7g45/dfffffff3g10/73g18/cg11/bfffdg19/bg23/e",
  "g23/eg131/dffffffffdfbdg32/9dfdffffffffeefeffffffffcffffffffdfffffeg284/bag11/eg18/bff",
  "ffffbfffbg138/bbg33/bg394/bfbg45/b7g18/7g10/bbg15/eg19/bfffffffffbg17/9fbg21/efffffff7",
  "fffffffffdg144/dfffff7f7g53/dg29/effffffffbg13/7g12/3g20/bff7g23/bg45/eg47/dg11/eg10/"]

/-- Packed bitset 54 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask54 : Nat := sunMask% [
  "g108/b33g36/dfffffffff333ffffffff9ffdfffffffff7f7g26/dbbfffe1g28/ecg18/bg22/7g35/dg29/",
  "7g17/7g11/efdffffffffeg11/eg17/ddffff9f3g24/dg14/bffbffff37g165/5g22/bfbg11/7g45/bg11/",
  "bffffff73g18/cg11/bfffdg19/bg23/eg23/eg117/bg13/dg10/bdg21/bbg10/bbdg11/eg21/bfeg239/d",
  "g15/dg29/abg36/bfffbg16/effeg80/affaffdg31/bbg32/dag41/bg352/bfbg11/7g33/b7g29/bbg220/",
  "7g29/dfffffff7g35/7g34/bfffffffffeffeffffffffbg13/7fffaffffffff3g20/bff7ffffffffeg14/a",
  "g57/7g47/eg10/"]

/-- Packed bitset 55 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask55 : Nat := sunMask% [
  "g109/aeg12/eg21/efefffffffffbbg24/efffffffffbg17/bbffffaeg28/cg18/bg10/eeg22/1g23/eg59",
  "/eedfffffffffdg29/dffffffbg24/dfffffdfffff5fffff3ffffbg84/bfffbfbg28/bg22/3g17/7g30/bg",
  "35/bg23/7g16/73g18/cg11/bfffdfbfffffcg11/bg47/eg23/cg15/7f5g11/eg17/dg21/5g11/efefffff",
  "ffffeg24/bffffffcfffeg12/bg12/dfffffffffdfdg10/eg12/eg226/3g34/7f7fffff3g27/7g25/bfffb",
  "g19/dg22/6g10/b33g23/5g10/6g10/efbfffd7g461/bg34/bg11/7g11/77g16/b3g112/eg35/efeg45/dg",
  "17/dfffffeg25/dfffcfcfff7f7fffff7g29/eg21/eg12/bg12/eg22/6g12/3g23/7g23/ag10/eg34/eg35",
  "/dg11/5g11/eg10/"]

/-- Packed bitset 56 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask56 : Nat := sunMask% [
  "g230/eg15/ecffffffef7feg15/5fffefdfffffffb1ff7fffffffbg18/7ff7fccffdg25/e4fdg15/7f7fff",
  "5ffffffefffffffffcdf5ffdff5ffefffeg13/ddffdf9fbfdg22/ddff7fdffff777f9ffb7ffb73ffffffff",
  "dbg25/9dg19/9fba6g19/bfb9dffff8ffff7cg10/3fffffffffdfbfcfffffffbffeffffffff9ff9dg13/df",
  "ff7fb5f7g20/bfbffff7g13/dg35/5ffbffdffffffffbffffff7bfffaffaefffffffeg14/bfffdfbfffffc",
  "g11/bg21/dfdffeffdffeff8ffffffffaffefffdfffffff7g27/7f5g24/7g22/7fffffdg18/7ffafeg22/b",
  "ffffffcg15/bbg10/bbg10/9fdffffeffffffcfffffffffbfeffffbg112/cfeffffffffefeg12/dffecfff",
  "fffecffeffdeg25/effefffffdffffeeeg14/dffffffefeg26/bfbg11/beg26/dfdffffeg18/bfffbfffff",
  "ff26g23/dg11/5g10/3ffffff5g13/cff5ffdff5fffff8ffffffffaffaffdfff7ffa3a6fffffffffeg11/b",
  "bg10/7f5g17/7fdbeg10/dfe7fdfeeg15/afaffd9bf5fbffag24/dfbffbffffffdfafffeffffbg20/affff",
  "fefffffbfffcfffffffaffaffffffdg243/bffff7f6ffff777g14/7g17/3ff7g20/3fffffbbf7g109/ccfe",
  "dg26/bf9ffffeeg15/dffdg13/cbf9ffffffffafefdfffffffabfafff9bg30/dfffdfdg17/7fffdg19/7g2",
  "1/7f7g10/2f7fffffffefefffffffffbffbg10/6fffeffffffff3g20/bff7ffeffeffefffeg10/2fffffff",
  "ff5ef6g33/efdffffffff7g22/dfffffffeg16/6g10/"]

/-- Packed bitset 57 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask57 : Nat := sunMask% [
  "g247/dg32/dg38/7ff7g32/5g17/7f7fff7g17/dg61/ddff7fdg12/7ffff3g35/dg22/bb7g22/9dffff9g2",
  "8/bfdg22/dg124/bg30/bfffdfbg47/dfffffdg51/7g433/bg39/dfdg35/bg24/dg29/dg22/dfffffdg21/",
  "bbg70/dg23/bfffffbbffffffbg47/bg303/7g23/7g17/3ff7g20/3ffffffff7g212/bbg30/dfffdfdg21/",
  "dg19/7g21/7f7g117/5ff7g44/7g47/7g10/"]

/-- Packed bitset 58 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask58 : Nat := sunMask% [
  "g246/ecg41/5g35/dg29/7g17/7fffff5g16/cdfdffffffffeg17/ddffff9g26/dfffffdffffffffbfffff",
  "fff7ffffffffdg155/bdg22/bfbg18/dg38/bg11/bffffff7bffffffag23/bfffdfbg17/bg23/dg23/eg39",
  "/7fdg471/dfdg23/bfffbfffffffag95/affdg31/bbg32/dbg11/dfeg26/d9g103/eg250/bg28/7g17/7g2",
  "9/bbg250/dfdg21/dg19/7g34/bfffffffffeg11/bg17/effffffff3g20/bff7ffffffffeg14/affffffff",
  "fdg47/7g22/dg24/eg10/"]

/-- Packed bitset 59 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask59 : Nat := sunMask% [
  "g246/ecg10/eg96/5g17/7fffff7g17/dg10/eg50/dfff7fdffffffff9ffffffff3ffffffffdg26/9g128/",
  "bg23/bg59/bg50/bfffdfbg41/dg11/9g11/efffdg35/7g55/dg237/dg25/dg111/bfbg39/dfdg27/bffff",
  "fffag83/ag11/effdg32/bg32/dg12/dg23/bffffd9ffffbffeg26/bg53/bg11/effeg257/eg21/7g17/7g",
  "23/bg149/bfbg50/ag11/effeg39/dfdg21/dg19/7g141/dg47/7g47/eg10/"]

/-- Packed bitset 60 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask60 : Nat := sunMask% [
  "g247/cg77/dg29/5fdg15/7f7fff5g17/df5g12/eg46/ddff7fdg12/7ffbf3g58/bf7g22/bfffffaffff7e",
  "g10/3g11/bfcg23/dg17/7ff5g29/7g71/7bfffffffeg22/bfffdfbfffffcg11/bg47/efffdg35/7f7g24/",
  "7g47/7ffbg31/cg28/bg10/9fdg21/bfeffffbg264/beg26/dfdg23/bfffbffffffff6g23/dg11/5g10/7f",
  "fffff5g16/5g23/affffff7g74/dg29/bg50/eg41/eg10/eg255/7f6ffff777g14/7g17/7ff7g20/bfffff",
  "bbf7g182/bg25/eg35/dfffdfdg21/dg19/7g34/bg35/7g12/bg23/7g12/eg10/afffffffff5ffeg35/dff",
  "ffffff7g47/eg10/"]

/-- Packed bitset 61 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask61 : Nat := sunMask% [
  "ff3ffff9ffffffeeg10/79fffa7bfff46cfffffffff179fffcfdffffabffffb8ffff2ffff2aafff0bg10/a",
  "fafff13ffff26f6ffbfff9fffeeg14/eecfcfefcccfffffff32ffaf6f76ffff9cfffa8f8f3267bfefefbf3",
  "ff7bfffffff2fa6ffaaffff4effff8ffffffeg16/cfffff5fffef7fffaffaffafffffeffeffbg13/1fffff",
  "0bg10/7fffff6fffffcfffffcffecg14/7fddf5f5fcf6676efffffff565fff5fffdffedccfffdfdfde57ff",
  "ff7fdf4ff4cg13/def5cffff5g22/ddff7fdfffff55ffff7fffbfffff7f55ffffbdg20/7ff5ffffffff3f7",
  "7ffffffff8afdff9ffecfdefcffffffff9fbfff8eaf8fceefcfffffff9aff8fcfffeffafcffffffff9affa",
  "fceefcfdbfd9g13/8afc8f5fffffffffbfdfdfffffffff539fdf57ffdfff5fdf5fff9fdf9fbf5f5fdffbbf",
  "9fffbf9fffffff5b3fff5fff9fffffffffbfff73ff9ffffefffffeffdfcg11/9fdfdfbf9fdfccefffffffd",
  "f9fafffffffffdccfff8f8fffffffdfbffffffeafffffffffeeg11/7ffcffeffdfccffffffffdf7dff4e7f",
  "8fffffff4f4fdfffffff4ff4cffedcfffecf8fffffffefefff5ff59fffffff6fe6fffef4cfafffffefffff",
  "dg11/9bffdffecfdfceffefffefeg15/dfdfffffff9bdffffaffef8affcfffffffbfefffaag220/93f5ff8",
  "ffeffdfdg11/bfff9e8fcf7fe6ef4f0f8f56ffcf4f5g15/5fc7bg21/27fffffffff2f6ffcfffffdedcffff",
  "fffff3fdffffffff56f4ffffffff121fffcff4g10/bfbf5e4fff0a2fbf1af4bfffffff6f26ff57f5g113/c",
  "fffffe9fffecg16/bffffffeffffff8fffbf8ffffccffffe8fffefffffffafffff9ffffcafffffffffaeg1",
  "16/1fffffdfffdg13/9f3fdf5f7fdf5f7fdfdfffdfbfbf9fdfffdfffff9fffbfff9f7fbf3f3f9fdfffdfff",
  "ffff3f3fff7fffdf33f7g21/bg10/7777ff7f7fbfffffff7ff7ffffffbffbffbf7ff7bf3f7fbf7ff7fffff",
  "fffbfffff33f7ff9fffff9fffbfdfcg17/8fafffffffdf9fbfbfbfaffffffffb9fafff8fff9fdfbfffffff",
  "9bg16/9fffeff7f7ffag17/33bfffffffff66efffffffff72ffbfeff7effeffaffbbfbf3ff7afffffff2af",
  "7efffffffaff7ff66f7ef4fffffeffeefdg11/5f5dff5fdfff7f77ff5f7fffffffffcf76efffffffffcfef",
  "5fe7g12/efffffff6f76ffffffff23f7ffaffeffffeeffffffff3f3fffffffffe667ff6fffff3f3ffffffe",
  "g10/efffb377ffaaag17/26ffaffefffefeffcffedfdffdffffffff5g11/6ef4ffffffff7effcg14/effcf",
  "5effef4effdf4ff4cfffffff6ff6fffefef"]

/-- Packed bitset 62 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask62 : Nat := sunMask% [
  "ff3g11/eg16/afbfff46dfffffffff77dfffefdffffag17/abfffdg11/affffffbfffff6feg10/eg24/dg1",
  "6/77g22/effffff7g10/effffeg34/cg18/eg11/eg22/dg17/efffffcg29/5fdg15/5edfff5g17/dfdffff",
  "f7fff7ffeg17/7fffffdg22/ddff7fdfffff55ffff7fffbfffffff75fffffdg20/7g26/dg11/dg14/bfbg1",
  "5/bbg11/bfdg44/5g11/dfdg11/9fff7g11/5fffffdf9fff5f5ffffbg17/b3g21/7bfffffffeg10/eg11/9",
  "fffdfbfffdffdffffffffdfdg29/bg17/eeg20/dg17/5g13/4fffffffff4ffffffeg22/5g11/efefffffff",
  "ffag11/dg11/9fffffffcfffceg34/9fdg21/bfefffaag221/bg24/bfffdf9fff7fffff4f1fffffffff7f7",
  "g15/5fdg23/3g10/eg11/edg34/a9g23/7ffffb3g17/3g120/dg11/dg41/dg40/bg477/eeg11/eg22/bg12",
  "/eg46/dfdfffdfdfff7f7fff5f7fffffffffcf7g41/7effffffff27g22/bfbfffffffffe76fffefffff3fb",
  "ffffffeg16/7fffffag17/2fffaffffffeg10/dffdffffffffdg11/6ef5ffffffff7eg22/dffffffeffff5",
  "ff7ffffffff6ff7fffefff"]

/-- Packed bitset 63 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask63 : Nat := sunMask% [
  "g110/eg12/eg47/bg10/eeg28/affff6effff8ffffffeg16/cg11/7g18/eg22/4g17/6fffffeg26/dffdfd",
  "fffeeg23/efdfffffffffeg10/eg17/dffdg28/ddff7fdfffff57ffff7g17/bdg44/afffffdg19/bfff8ea",
  "fffceeg22/bfdffffffffbeg10/dffdg14/dg30/3g16/5g18/bg40/73g18/cg11/9fffdg19/bg47/eg15/c",
  "fffffffcg12/dff7g31/dg21/5ff5ffffffffefeffffff5ffefffffeg18/bfffffecfffceffffffeg17/dg",
  "35/eg226/3ffffeg25/bfff7fffff7f3fff7g23/7g25/bg10/6ffffcffffffeg22/d6f7g10/3g23/7g10/e",
  "f5ffffffffefbfffd7f5g459/bg10/77f7g32/7ff7ffffffff7ff7g14/b3f7g111/7ffffag29/6eeffffff",
  "fff7g23/3ff7ffffffff2eg10/bfffff66f7ffffffffeg19/5dffdfdfff7f77ffff7g27/7fe7g33/bg12/e",
  "g11/3g10/66g11/3g22/777g22/ag10/effffdg29/eg11/7g24/eg10/4g11/effffffefff"]

/-- Packed bitset 64 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask64 : Nat := sunMask% [
  "g109/26f6g32/efdg24/effffffff3f77ffffffff7ff7ffffffffafbfffbbg34/cg30/eg22/5g17/7fffff",
  "cg29/5f5g15/7f7fff5ffffffefdffffffffdfdfffffffff6ffeg46/ddff7fdfffff77ffff7fffbfffff7f",
  "75fffffdg45/bg24/bfffbfbg15/bbg11/bfdffffffffbg14/dg20/5g25/bg29/dffffbg17/bbg17/bfff7",
  "bfffffffeg10/eg11/9fffdfbfffdfcg41/bg17/eeg38/7f7g11/4fffffffff7g29/5g11/efefffffffffa",
  "g31/cfffcg35/9fdffffaffffcg11/bfeg226/bg12/dg15/9f9fff7ff7ffff1fffffffff5f7g15/5fd7g22",
  "/bg12/6g10/dg35/3ffffff5g16/5fffffbffffff5g10/aefffff5g113/cg10/eg72/eg10/eeg260/77f7g",
  "14/7g17/7ff7ffffffff7ff7ffffffffbfffffbbf7g146/eeg34/bg11/eeg22/6g25/dfffdfdg11/7fffff",
  "ffffdg19/eg21/eg25/eg11/bg10/6g12/3g23/7fffffag17/ag10/efeg32/eeg10/7g23/dffffffeffff4",
  "ffdffffffffeffefffffff"]

/-- Packed bitset 65 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask65 : Nat := sunMask% [
  "ff3g11/eeg15/afffff46cfffffffffbg12/afffffbcffff2ffffafeg15/afefff7ffffff6feg11/eg57/a",
  "g13/7g11/effffffffeeg11/eg16/eg30/eg16/bg23/eg41/eefeg23/efffffffffeg13/eg46/ddff7fdff",
  "fff57ffff7fffbg13/bdg44/bg11/defcg10/bfff9fbfffceffcfffffffbfffbffffffffafcffffffffbaf",
  "fafceefcfdffdg14/bffc8g13/dg17/d7g10/5fffffffffbffffffffbffbfffffbffffffffbg22/7ffffff",
  "ffeffffffffdfeg11/9fdfdffffffffeg22/dddfffefafffffffdfbg17/eeg20/dg17/4g31/dffffecf8ff",
  "fffffefefff5g11/efeg37/dffecffffeffffffeg17/dfdffffffffbg24/eg226/bg30/bfff7fffefff3fb",
  "f7g49/bg10/6g46/7f3g17/bfff7f7ffffabg15/efbfff7g329/bg25/3fdfffffff5fffffdfffdfbfbfbg1",
  "1/9fffbfffbf7fbfbfbfdfdg11/bfbfffffffffbbg44/bg17/bffbffbfffffffbfffbg19/bfffffbg11/dg",
  "35/bfffbg11/afffffffbfffbg25/bg42/eeg13/bffffffffeffaffbbfbffff7affffffffef7g17/7eg27/",
  "5dffdfdfff7f77ff7f7g23/cfff7fe7g23/effffffffeg35/e66fffefffff3fbg17/efffb377ffaaag17/a",
  "effaffefffeg10/dg23/6g30/effcf7effefceffdf5g11/eg10/"]

/-- Packed bitset 66 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask66 : Nat := sunMask% [
  "ffffff0f14202f26621f15930f15003f66ff2f0c0f9f9df90ff6f52f36f26f44440f0c2fff24007f26f20f",
  "1402ffffff0f040f1ffd53g114/3f32f62f22g26/2f22f73ff2f62ff6f66f66f62f3affff66ff6ff2f66f6",
  "6f6ffffff2f33ff3ffbg116/1f1420ffffff1f00c21f18001f48ff1f002f3f04f15ff0403f33335f44443f",
  "1820ff00f07f22f21f0003ffffff1f201f1ff911g12/8fca88fffa8acfdecc9feaff8f8f8g10/bdbffffff",
  "cfceccffffffff8a8befaafe8f8acaffffff8f8f8fbffb99ffffff7f37331f35131f15f71ff5111f75ff5f",
  "951fffffff3ff773bf37337f77ff1f1d31ff75117f3ff3ff1513ffffffbf9d9f1fff19ffffff0ff0210ff2",
  "0f0ff0828ff0041ff0ff0ff00f0fffff4ff44f3ff6225ff4542ffa22ffffff7ff2f20ff002fffffffff02f",
  "9fff11ffffff8ff8e8aff2e28fffcag15/05ffff2f9eff240afff62cff446cffc70fff042eff2f28ff152f",
  "fffff8ff04g13/3f32661f53719ff8e21f13f11f40ffff00ef1f00f15ff464ff226f5f44e41f08f0ff0070",
  "g18/1f006f5ff971ffffff0f982f0f080f0f088f2ff80f1f48ff0f080f0f88fffff95f6f6e6f4fcc5f0f4f",
  "2fff088f7ffaff0f480fffffff0f080f9ff9dg115/8f98f8g12/0f34205f40ff1f000f0f00f14fff402f62",
  "224f4444afaaaaff0000efaafa0f1812ffffff4f020g13/2f10f8ffffff0f08ff0f30f01f41ff8ff8ff0f0",
  "0f50ff0f12ff2fa5f44f40f1af0ff00f06f22fa1f10f2ffffff2f22ff3ff9f1ffffffcf9cffcf88f8cf8cf",
  "aefbafadfccffcf88ffffffffcff8f8efbafacfccffcf88fcffaafaefeaffcf88faffffffcfccffdffbf9f",
  "fffff0f10208f50100f00820f10f05f40ffff004fffffff8ff8d87f33f3cf44440f082fff1002ffffff2f2",
  "222ffffff0f002g13/9f91b1ffffff9f119b9f1113g12/dfd5f59ff155bf3333df55d79f1935ff1111ff33",
  "f79ff113ffffffbf111fdffd5fffffff1f5fa40f40840f40aa0f50801f40ffff4f8f8f40f31ff1d9af62a2",
  "4f64c40ff8a0ff60806f62fa5f4082ffffff0f428f1ff991ffffff1f50a01f62807f44f61f50801f50ff5f",
  "408f1f40f1ffffff3f62a27f66e69f58e0fff88f7ff2ff1f4086g12/1ffb91ffffff2f1f20ff1f192f1f9f",
  "ff1f0f3f5fffffffff3fffff2ffff42ffff2ffffff2f3f21ff5f116f3ff23f1f13ffffffaf5f0f3g11/4f5",
  "4642f2f220f02821f1111ff40ff5f111f6ff6f70ff0406f2a2aff4f440f0922ff0000ff3fff4f0002fffff",
  "fff240f1ff919ffffff1f1c2f0f449f2f048f1f151f1f55ff0ff40f0f04ff1ff44f2f2e2f4f644f0f0c2ff",
  "f040f6f26ff8f040g13/1ffd1fffffff0f10301f11110f009a0f1f101f4fffff04ff0f04f11ff850ffffff",
  "4f44ff0f0870ff44546f23f6g12/8fc89g13/4ff47c4f445c4f44df4f545f5fd7ff4f465f4f45fd4ff45c7",
  "f777fffffff4ffc7cff445c6f66fe4f445effffff6fc4fffffd5d"]

/-- Packed bitset 67 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask67 : Nat := sunMask% [
  "ffffff0f14202f26621f15930f15003f66ff2f040f9f9df90ff6f52f36f26f44440f0c2fff24007f26f20f",
  "1402ffffff0f040f1ffd53g114/3f32f62f22f7g24/2f22f73ff2f62ff6f66f66f62f3affff66ff6ff2f66",
  "f66f6ffffff2f33ff3ffbg116/1f1420ffffff1f00c21f10001f40ff1f002f3f04f15ff0403f33335f4444",
  "3f1820ff00f07f22f21f0003ffffff1f201f1ff911g12/8fca88fffa8acfdecc9feaff8f8f8g10/bdbffff",
  "ffcfceccffffffff8a8befaafe8f8acaffffff8f8f8fbffb99ffffff7f37331f35131f15f71ff5111f75ff",
  "5f151fffffff3ff7733f37337f77ff1f1d31ff75117f3ff3ff1513ffffffbf9d9f1fff19ffffff0ff0210f",
  "f20f0ff0820ff0041ff0ff0ff00f0fffff4ff44f3ff6225ff4542ffa22ffffff7ff2f20ff002fffffffff0",
  "2f1fff11ffffff8ff8e8aff2628fffc2g15/05ffff2f9eff240afff62cff446cffc70fff042eff2f28ff15",
  "2ffffff8ff04g13/3f32661f53711ff0e21f13711f40ffff006f1f00f15ff464ff226f5f44641f08f0ff00",
  "70g18/1f006f5ff971ffffff0f182f0f080f0f088f2ff80f1f48ff0f080f0f08fffff95f6f6e6f4f4c5f0f",
  "4f2fff080f7ffaff0f480fffffff0f080f9ff9dg115/8f98f8g12/0f34205f40ff1f000f0f00f14fff402f",
  "62224f4444afaaaaff0000efaafa0f1012ffffff4f020g13/2f10f0ffffff0f00ff0f30f01f41ff8ff8ff0",
  "f00f50ff0f12ff2fa5f44f40f1af0ff00f06f22fa1f10f2ffffff2f22ff3ff9f1ffffffcf9cffcf88f8cf8",
  "cfaefbafadfccffcf88ffffffffcff8f8efbafacfccffcf88fcffaafaefeaffcf88faffffffcfccffdffbf",
  "9ffffff0f10200f50100f00820f10f05f40ffff004fffffff8ff8d87f33f34f44440f082fff1002ffffff2",
  "f2222ffffff0f002g13/9f1131ffffff9f11939f1113g12/df55f59ff155bf3333df55579f1935ff1111ff",
  "33f79ff113ffffffbf111fdffd5fffffff1f5fa40f40840f40a20f50801f40ffff4f8f0f40f31ff1d92f62",
  "a24f64c40ff8a0ff60806f62fa5f4082ffffff0f428f1ff991ffffff1f50a01f62807f44f61f50801f50ff",
  "5f408f1f40f1ffffff3f62a27f66e61f58e0fff08f7ff2ff1f4086g12/1ffb91ffffff2f1f20ff1f112f1f",
  "9fff1f0f3f5fffffffff3fffff2ffff42ffff2ffffff2f3f21ff5f116f3ff23f1f13ffffff2f5f0f3g11/4",
  "f54642f2f220f02821f1111ff40ff5f111f6ff6f70ff0406f222aff4f440f0922ff0000ff3fff4f0002fff",
  "fffff240f1ff919ffffff1f142f0f441f2f048f1f151f1f55ff0ff40f0f04ff1ff44f2f262f4f644f0f0c2",
  "fff040f6f26ff0f040g13/1ffd1fffffff0f10301f11110f009a0f1f101f4fffff04ff0f04f11ff050ffff",
  "ff4f44ff0f0870ff44546f23f6g12/8fc89g13/4ff47c4f445c4f44df4f545f5f57ff4f465f4f45fd4ff45",
  "c7f777fffffff4ffc7cff445c6f66fe4f445effffff6f44fffffd5d"]

/-- Packed bitset 68 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask68 : Nat := sunMask% [
  "g23/bg33/effffffeffffeafffffbbfffefbffffeg11/affffffbg152/eg12/efeffefffffbbg11/afeg14",
  "/bg138/beafffbbbg21/beafffbbbfffffefffbaffffbfbfffffaffffeg10/bbffffbbbg14/eaag15/efff",
  "ffafeg21/efeeffffffffbfbfffaffeffefefffffffffbfbffffbbg124/ag11/bg12/eg10/effffffag10/",
  "eag10/bg17/bag84/bfffffbg46/ebfffffbffefffffafeg17/efffefeeffaffffffffbg20/efeffffffbg",
  "20/afaffffebfffffffffaeg11/bg16/efffffbbbffffag23/bg138/bbffffffffeg17/efbfffeffefffff",
  "fffbfbbffaffag14/afbg27/affffffbffffeffffffbffffeffffffafbfffafaffeffeffbaffffbbfbffaa",
  "fbg14/ag23/bg14/bffefffffag14/affbg20/bffefffffag11/effffffffbg21/bbffffafbfffffffffbe",
  "g10/afafffbfbffffeefffaaffffbfbg22/eg28/bfbfffbfbg27/bfbg21/bg17/bg23/eeffffag35/bffff",
  "efeffffaag10/bffffffefffffffffefbffffbbg129/bg38/affffffffbffffffffbfffffag38/bfeg11/b",
  "bffffffffbbg11/aebg10/eeffbfaffffbbbffffffffbfefffffffffbfag21/eeffffeeeg16/eeg15/eeeg",
  "21/eeffffefeg34/bbffffabbffffbbfffffffffeg11/bfbg15/eg11/bg17/bbg115/"]

/-- Packed bitset 69 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask69 : Nat := sunMask% [
  "g57/eg11/effffffbffffeffffffeg11/eg174/effefffffbg29/bg175/bg18/bfffffbg22/bg16/aeg21/",
  "afeg21/eg11/bfbffffffeg14/bfbffffbbg136/bg23/effffffag10/eg30/ag84/bfffffbg46/efffffff",
  "ffefffffafeg21/efeeffag77/aeg34/bfbg28/bg139/bffffffffeg17/efbg15/bfbbfffffbg86/eg35/e",
  "g138/bbffffbfbfffffffffbeg16/bffffffeffffag59/bg35/bg23/bg42/effffbg35/bffffefeffffbg1",
  "1/bg18/bffffbbg129/bg47/bffffffffbfffffag53/bg21/ag12/eeffbfffffffbbg10/efffffffffbfeg",
  "22/efffffeeg16/eeg16/eg23/effffffeg34/bffffffbg16/eg29/eg11/bg18/bg115/"]

/-- Packed bitset 70 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask70 : Nat := sunMask% [
  "g64/effffeffffffbffffeffffffeg11/ag159/eg14/effefffffbbg11/ag16/bg146/bg22/efffffbbfff",
  "ffeg11/bfffffag16/bfffffbg15/eaag23/eg33/bfbfffeffeffefefffffffffbfbffffbbg124/eg35/ef",
  "fffffbg10/eg30/ag84/bg62/efffffafeg23/eeffag59/eg30/bg16/efffffbfbg28/bg139/bffffffffe",
  "g17/efffffeg17/affbg14/bg29/bg18/bg17/bg16/bfffffbbg155/bfffffafbfffffffffbg17/bfbffff",
  "effffafffffffbg22/eg28/bfffffbfbg27/bfbg39/bg23/eeffffag35/bffffefeffffag11/bffffffeg1",
  "1/bffffbbg129/bg38/bg17/bg46/eg35/eg11/eeg34/eg21/eeg23/eeg15/efeg21/eeffffefeg34/bbff",
  "ffafbfffffbfffffffffeg11/bg29/bg17/bbg115/"]

/-- Packed bitset 71 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask71 : Nat := sunMask% [
  "g23/bg33/eg11/effffffbbfffeffffffeg11/effffffbg167/effeg35/bg138/beffffbg23/bebfffbbbf",
  "ffffefffbfffffbfbfffffag15/bffffffbbg14/eaag21/efeg21/efefffffffffbfbffffffeg14/bfbfff",
  "fbbg124/eg11/bg12/eg10/effffffeg10/eg29/beg84/bg53/bfffffbffefffffefeg21/efeeffaffffff",
  "ffbg22/eg27/efeffffeg23/bg22/bfbffffag23/bg139/bffffffffeg17/efffffeg13/bbfffffbg14/bf",
  "bg250/bfbfffffffffbg17/bfbffffeefffafffffbfbg51/bfbg33/bfbg21/bg17/bg29/bg35/bffffefef",
  "fffbg11/bg18/bffffbbg129/bg47/bffffffffbfffffbg38/bg14/bg21/aebg10/eeffbffffffbbbg10/e",
  "fffffffffbfeg21/eeffffeeeg16/eeg15/eeg23/effffefeg34/bbffffbbg16/eg11/bg17/eg11/bg17/b",
  "bg115/"]

/-- Packed bitset 72 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask72 : Nat := sunMask% [
  "g57/effffffeffffeefffffbffffeg18/eg159/eg17/efffffbbg11/ag16/bg169/efffffbffffffeffffa",
  "ffffffbfffffag22/bg33/efffffffeg33/bfbffffffeg14/bfbffffbbg160/effffffag10/eag29/ag84/",
  "bg62/efffffafeg17/efffffeeffbg90/bg22/bg30/bg139/bg26/efbg15/bfbbfffffbg14/ag246/bffff",
  "fbfbfffffffffbg17/bffffffeffffaaffffffbg51/bfffffbfbg27/bg41/bg23/eeffffag35/bffffefef",
  "fffaag10/bffffffefffffffffefbffffbbg129/bg103/eg12/bg21/aeg11/eeffffafffffbbg22/ag46/e",
  "eg16/eg23/effffffeg40/afbfffffbfffffffffeg11/bg29/bg17/bbg115/"]

/-- Packed bitset 73 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask73 : Nat := sunMask% [
  "ffffffeffeffafafffbfbfffffbfffbfffffeffeffffffffbfffffafbg11/aeg10/eeg14/afbfbfbg119/3",
  "fbafeafabg26/6fe7ffbffafe2ff7feefeg11/eefffff2ffefeg135/3fbfffffffff7fe6ffbfbbff7ffeff",
  "7ff6ff7ff7fffff6fe7fff7f7feg17/affeg12/bfbbffbffbg14/bfebfeg18/eg37/aeffffffffefeffeff",
  "ffffbfbfffbg15/7ffff7fffff7fffff77ffff7fffff7g11/7ffffff7g55/2ffe3f6fffff7fffffbfff7f3",
  "fffff6ffeff7fffff6ffe7fffff3f7fffff6ffeg13/ebfff7eg12/bfffbg10/afffff7g24/7g10/27g16/e",
  "fffffe7ffffaffffff7g25/7f7e7efffffffffafeffb3ff3f66fffffeff7ff7ff7ff6feffffff7f67ff7f3",
  "ag26/bfabfffffbffffffffafbabf3fbbffff6affbfffff3ffaff7f7fffffeffffffbff7f7fff6fffff6f6",
  "fffff7fffffffffafffbg13/bffbg116/afbag14/bf37fffffeff7f7effffffff6fffffbffbbf7f77g10/7",
  "fffffbaffeg11/efbbbg13/3f3bffffffff3f3bg10/77ffffffff7f7fff7fffffbff3ffffffff7f3g11/bb",
  "g14/bfbfffbffbg10/beg10/aeg10/eefffffeffffffffeffeffefbbfeg15/efefffbffffbg18/bg116/bf",
  "bfbfffffffbfbg33/bf3f3fffffffff7g15/bfff7fffffffbfbfbg18/effffff3feafebff3g14/efe7ff3f",
  "fbfffffbbeffefff6ffaffffeebefff3ffffffbeffffffbfebbfbffbffffffff3f7afe3ff3feff66fefffb",
  "g14/7f67ffffffff3f6fbe7ff7fffffbfffffefffff2ffbf6fbeg12/bffbbg15/bfffffbfffffbg21/afff",
  "ffag11/eg13/bg36/e7eef7ffefffeffff7f7fff77ffff7f7feff7fffffffeff7f7effffffeffffffffe7e",
  "ffffffff7f7g31/efe7g11/77fffffffeff77g10/67fefeffffff77fffffffffeeffffeeg32/6f3f3f7fb3",
  "ffff22ffff3g11/7eff6f67fffffa7g13/efaeffff6e7fff23g14/efebbg115/"]

/-- Packed bitset 74 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask74 : Nat := sunMask% [
  "g39/eg28/eeg10/eeg18/bg159/e7fffffag10/eg18/2ffffeg137/bg44/eg26/bffeg14/bg83/aeg10/ef",
  "feffffffffbg19/7ffff7g12/7g10/7g11/7g66/3g41/7fffffbg10/eg18/7g34/7g24/7g28/efffffe7ff",
  "ffeffffff7g29/7efffffffffefffff7ffffe6g11/7fffff6fefffffffff7ffffbeg46/bfbfffbbffffeg1",
  "2/eg10/effffffbg16/6fffff7g30/bg118/bg17/77g11/eg17/bbfff77g10/7fffffbag16/bbbg40/7g29",
  "8/bfbg45/bfbfffffffff7g19/7fffffffffbfbg28/afffff7g16/eg12/bffffeffffffafffffefffff3g1",
  "8/bffffbg13/effffffffeefeg32/eg18/efffffeffffeffeg32/bg65/bg37/7g17/7g11/7ffff7g29/e7e",
  "ffffffff7f7g33/e7g23/77g10/67fffeffffff7g11/effffeeg36/3ffff3fffff2g17/efffff7fffffag2",
  "3/e7ffffbg17/bbg115/"]

/-- Packed bitset 75 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask75 : Nat := sunMask% [
  "g438/7g11/7g11/7fffff7fffff7g101/eg47/effffeg28/7g17/7g85/6ffe7f6fffff7fffffffff7f7fff",
  "ff6ffeffffffff7g11/7g27/7g28/eg30/7g11/7g23/7g52/efeg18/7ff7ff7g11/7ff7g53/eff7fffffff",
  "feffffffff7g29/6g161/effeg17/7fffffefffffeffffffff7g11/7ff7g20/eg41/7g23/7fffff7g401/7",
  "ffefffff7g86/7ffffe7ffffefffffeg18/7ff7g14/7ff7g25/eg135/e7eeffffefffeg18/7feff7g30/7e",
  "g66/eff77g11/7g94/eg176/"]

/-- Packed bitset 76 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask76 : Nat := sunMask% [
  "g438/3g14/7ffffffff7fffff7ff7ff7ff7g37/eg12/bffbg44/eg47/effffeg28/7g17/7g85/2fff7g13/",
  "bfff7f3fffff6g11/7fff7fffffff7g23/bfff7g59/7g10/37g66/efffffffffefffffbff3ff6fffffeff7",
  "ff7ff7ff7ffffffff7ff7fffffbg29/bg14/afffbg10/effbfffff3g20/bffffffff6g23/ag137/ag17/bf",
  "f7fffffeff7ffeffffffff7g11/7ff7g20/eg11/effbg41/7ffffffff7fffff7g47/bg233/bfffbg73/bg1",
  "1/bg22/efffffffffeffbff3g14/efffffbffbg24/beg10/beffffffbffbbg13/bg20/bg14/7ff7g14/7ff",
  "7fffffbg18/bg17/bg49/bg69/7efffffefffeffffff7g11/7feff7g30/7eg69/77g10/77g65/bg28/eg11",
  "/bg47/bbg115/"]

/-- Packed bitset 77 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask77 : Nat := sunMask% [
  "g629/eg28/7g17/7g88/e7g77/7eg27/efffff7g36/7g23/7g52/efffff7g17/7g17/7g53/eg23/eg191/e",
  "g17/7g35/7g211/eg17/eg226/7g40/efffff7g17/7g71/efefffffefffffeg21/7g17/7g25/eg135/efef",
  "ffffeg27/7g31/eg45/7g23/77g11/7g10/77g64/eg17/eg176/"]

/-- Packed bitset 78 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask78 : Nat := sunMask% [
  "ffffff3f3f3b7f6e6fffbfbb3f3ffb3f7fff7f7e6fbfbffb3fffffbfbfffffefefbf2effff2f2b7f6efbbf",
  "3f6bffffffbfbeaf7fff7bg114/bfbfffffag27/bfa2ff3ff3febffffeffeg11/efff7ff2g14/bfbg123/3",
  "fffbg11/ef7fff7f3ffbff7ff76f7ff7ff7ffffabffbbbffffeebffbfaffffff7ff3fag15/bbf7fff3bg14",
  "/eeeafffeeaffffffffeeffffffeg10/bfbffffffffefefffffffffafebffeefeffafeaffffffffbfeffff",
  "ffbffffffff3f7f7f377bffffffbfff7b3f77ff7ff77fffffff3ff77bbfbffbg14/777bff3ffbffbffbfff",
  "fffbfbfff7fff7bffffff3fff3f7ffefffffeafbffbff3fffff7fff6f3fffff7fff6fffffafffffff3ffaf",
  "fffffff7fffffbfff6g10/aag13/bffffafff6fag47/efffefafff6fafffeffbffffbffffffbffag14/7ff",
  "f7e7f7f7bfffefa7f33fb3f66fffffeeffff2fbg14/efee3f2afag24/bfbaef7ffffbffffff3fbf3f7f2e2",
  "fffaeafbffbbg13/3ffafffffb7fffffffffefff3f6fffff2faf7ffag142/bffag14/37bbffe2ffff7efff",
  "f62fbffffffffebffffeffeffffffff67baffaafaff3ffaffffffffbabg13/3f3g11/afffffffff3f73fff",
  "ffeff3f2fff7fffffbg11/bf3affffa6ff7f22g14/bffaff7g231/bbg10/bbfff3bbg15/7fffff37ffffbb",
  "bfffffffffbg11/3ffffff7bfffffffffbbg18/e7f66bfffeefa3ff3bbffffffff7fffbfeefb3ffbfbffeb",
  "aaffefee3ffaffff66aa7f73fbff6feeffffffbffbaf7fffbg18/bffffffbffbbbg12/bffbfbffffffbfff",
  "bbffffffbffbfbffffbffffbffbg21/bbffffffbffffbffbffbffbfffffffffbg17/bffffebffffaffffff",
  "bfbffffffffbfffffbbffffbg24/7f7f7f7f2ffaffffbf3f3f3bffffff7f777f7ff6ff3ff36affabaeffef",
  "ee3f3bfbfff62aff7fffff2f6affffffffbeaf7fff7fffffffff7f7fff66fffffeefff777g10/66ffff7ff",
  "fff77fffefefffffefffffffff6e6fff66ffffefeg25/7fff3f7ff73fffffbf7fff3g10/6ff7ff6ff7ffbg",
  "14/7ffefffff67ffffbg17/bbg13/7fff7f7f667effeeff7f7f7f7fffff7f767f7ff7ff7ff77g13/7ffefe",
  "ff66feff66feff6f7eg16/7f"]

/-- Packed bitset 79 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask79 : Nat := sunMask% [
  "g20/bg18/eeg21/efefffeeffffbfbfffeeffffffeg11/ag168/efffffeffeg175/eg17/eg12/bg11/efff",
  "bfafffffffffbfag15/bffffffbbg14/eeeg23/eg21/efefffffffffbfffffeefeffefeg11/eg21/bg14/b",
  "g23/bg26/bg26/bg15/eg11/bg12/eg11/efffffeg10/eg30/eg22/eg49/efffefafffffbfffeg17/bg31/",
  "bfffffbffefffffffeffffffbg14/efefffaffag28/eg29/eg39/eg18/eg163/bffeg14/bg14/effeg10/b",
  "bffaffag16/bg27/eg53/bfffffabg265/bfffbfbg51/bg17/bg31/eg23/bg11/effefeefffbg11/bfbffe",
  "g12/bffffffbg123/bfffffbg32/eg23/bfffffbg38/bg14/bg21/bebg10/eeffbbffffffbbg10/eg11/ag",
  "21/effffffeeg16/eeg17/eg21/eeffffefeg35/bfffffbg16/eg11/bg17/eg11/bg17/bbg115/"]

/-- Packed bitset 80 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask80 : Nat := sunMask% [
  "ffffff3ffffffffeffffffffbfffff3fffff7ffeg29/eg11/eg14/bg164/6ff7ff7fffffffeg21/2g140/b",
  "g23/7fffff7ff7ff7ff7fffffffbg11/eg17/ag16/bffffffbg15/efafffeg31/bg23/bfffefefffffeg17",
  "/bg10/7ffffffbg10/7bg53/bfffffbg33/efffffebfbfffffbg38/eg14/bg29/bffffbfff6fbg51/eg11/",
  "eg37/efffffffffefffffbff3ff6fffffefffff6g53/bfffffffbffffff7g14/eg205/bg15/7fbfffeffff",
  "fefffff6g53/bg41/7ffffffff7fffff7g32/bg14/bg237/bbg10/bffffffbg15/7g43/bfffffffffbbg18",
  "/efff6fffffeffbff3fbg15/eff3ffbfbfffffefffffefffafffffffafff3fffffffeffffffbffbg133/bg",
  "30/bg28/bg40/7ffffffeg10/7g10/77ffff6g13/efffffeg10/7eg10/7eg28/7g16/77g10/77ffff7ffff",
  "f77g28/eg36/bf7ff7ffffffbfffff7g10/6ff7ffefffffbg17/effffff7ffffbg17/bbg115/"]

/-- Packed bitset 81 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask81 : Nat := sunMask% [
  "g12/7f6effffbfff3fffff3f7fff7f7effffffff7g13/efffff2effff2fffff6effbf3fffffffffbffeff7",
  "g127/ag33/7ffffefffffeffeg11/eg171/7fffff7ff77f7ff7ff7g32/3g18/bg21/eeg35/bfbffffffffe",
  "g11/affbffeefeffbg20/bg14/bf7fffffffbfff7bffffff7g11/7fff7g27/bg15/bfffffffff7g16/efff",
  "fffffbfffffbg38/eg29/eg23/6g53/efafffffffffeg14/bffag20/7f7f7g10/bffff66g11/2fbg14/eg3",
  "3/bffaff7g19/6e7g28/effffff7fffffffffeg11/6ffffffeg161/7fbfffaffff7efffff2fbg17/efffff",
  "fff77g23/abg55/7g26/6ffff23g14/bffaff7g243/bffffffbg58/7g11/bg31/7ff3fbg21/bfbfffffeff",
  "fffefffbfffff7fafff3g17/bff7g127/bfffffbg56/bffffffbg35/7f2fffffffff3fff7bffffff7f7fff",
  "7ffeff7fff7bffffffffeffeff3bfbffff3aff7fffff2f7g11/bf7fff7g28/7g11/77ffff7g30/7ffff6g3",
  "8/7ff73fffffbfffff7g10/6ff7ff6ff7ffbg17/efffff77ffffbg17/bbg21/e7g22/77g11/7g19/eff67f",
  "eff67ffff6g21/"]

/-- Packed bitset 82 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask82 : Nat := sunMask% [
  "g32/7ffffffeg22/efffff6effff6fffffeeg18/bg159/e7fffff7fffffffeffeg18/2g173/77ffff7ffff",
  "fffag11/efffbg13/ag15/bbffffffbg14/eeg58/afffffeefeffeg11/bg24/77g11/7g10/7g11/7g23/7g",
  "47/eg24/7g11/7fffffbg10/eg53/6fbg51/efffff6fbfffeg42/7bfffefbfff7ffff66g11/7g16/effeff",
  "3eg28/bffffffffbg14/bfffffefbg28/bg16/6fffff3fbffffag163/bg50/bffbg14/bfbg27/bg12/7g34",
  "/bg11/bbg265/bg21/7g11/bfbg28/7g10/bg23/6fffffefffff7g29/bffffeffffffafffff6fffff3g18/",
  "bg129/bffbffbg38/bg17/bg58/7g11/7ffff7g19/efffffffff77effffffff7f7g33/66g11/7g11/67g15",
  "/eg17/6effff66g41/7bfffffbg16/6fffff7fffffbg17/efffff67ffffbg17/bbg115/"]

/-- Packed bitset 83 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask83 : Nat := sunMask% [
  "fffffffff77g10/7fffff77fffe6ffffee7g10/7fffffefffff77fffff3fffe63fffe7ffffff7g10/73g12",
  "3/3g35/67fffffag10/efffff3ag11/3ffffeg11/33g124/3g11/6fffff7f7bff6fffffef7fff7fffffff7",
  "affffbbff6g11/2ffaff2ffag14/3f7fffffbg33/eeffffffbg33/aebfffeffeffeffeffffffffbfbffffb",
  "bg10/77ffff77g10/77ffff7fffff7g35/7g42/3ffff73g10/eg12/3g10/77fffffbffff7fffffe3g10/7f",
  "fffff7g10/73g18/bfff7fbfffffbg40/7ffffefffff77bg10/7bfffffffff7g18/7ffff77ffffefffff7f",
  "fffe6ffffaffffff7fffff67efffefffff7ffffbeg46/bbfffffbffff6g12/effffeeffffeffffffbg16/6",
  "fffff7g11/6g18/bg118/bbfbg16/7bffffffffb33ffff7g10/efbbffe77fffffffffb63bffabfbg14/ag1",
  "8/7fbffffffff7fffff77fffff7g10/7g14/bffffffff7fffff7ffbfffffbg23/bffffffffbffffffffbg1",
  "4/efffffeg14/afffffag17/affffffffbg11/effffffffbg15/bbbfffafafffafbfffefffffbg11/afaff",
  "fbfbfffffffffabfffffbbg21/bbg15/bffbffffffff7g31/7fffbffbffffffff7fffffbffbff3fffffff7",
  "bffffffff3f7g22/7fffffafffffeg16/e7g11/bffffeffffffabffff6fffff3g16/efbffffbbg15/67fff",
  "f67feg15/7ffff77g10/eeffffe7g11/eg10/6ffeg35/bg41/bg17/bffbffffffffbg50/76g11/7g16/7g1",
  "1/76feg21/7g22/77g10/77ffff77fffff67g10/67fffeefffff77g10/6fffff7ffffeg29/773bff7bbfff",
  "62faff7ffbffffffffa6ffff67fffffafag14/2f7fff667eff23feg15/bbg115/"]

/-- Packed bitset 84 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask84 : Nat := sunMask% [
  "g57/eg18/bg183/eg17/efffffbbg11/bg16/bbg124/bg20/bffffffffeg19/bfffeg11/bffbfffffag14/",
  "bfffffffbg77/bffffffeg21/bbg119/bg16/eg41/ebg29/bg84/bg62/efffffag29/bg47/bbg28/eeg28/",
  "eg36/bg139/bg26/efbg24/bg14/ag20/bg65/bfffffbg23/bg17/bg14/efffffeg38/bg20/eg30/bfbfff",
  "afbfffffffffbg17/bg11/effffffbbg21/bbg15/bffbg44/bg41/bg30/ag35/bffffeffffffabg10/bg16",
  "/efbffffbbg364/eg16/eg61/bbfffffffffafbfffffbg51/bg17/bbg115/"]

/-- Packed bitset 85 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask85 : Nat := sunMask% [
  "fffffffff77g10/7fffff77ffff7fffffe7g34/eg12/7g11/7g160/7fffffeg17/eg29/7g156/7g11/7eg2",
  "9/eg99/eg41/77ffff7g11/77g10/7g78/7g16/eg41/eg18/7g11/7g22/7g53/effffff7g22/7g18/7ffff",
  "7fffffefffff7fffff6g11/7fffffefefffffffff7fffffeg71/efffffeg311/7g139/eg17/eg226/7g11/",
  "7g28/efffffeg17/7g77/7fffff7feg21/7g17/7g11/eg13/eg159/6g11/7g31/eg21/7g23/7g23/77g10/",
  "e7g10/77g10/eg53/efeg15/eg11/efeg21/efefffffeg132/"]

/-- Packed bitset 86 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask86 : Nat := sunMask% [
  "g10/7g28/e7g23/7g11/3g11/7g11/3g160/7g23/bg11/3g17/7g144/7bg10/7g11/7affffbbg17/afffff",
  "ag22/bg76/eg13/eg15/bg11/77ffff7g12/7g10/7g35/7g42/3g29/7g11/7fffffbg10/eg18/7g11/7g18",
  "/bfff7g53/efffff77bg10/7bfffffffff7g18/7ffff7fffffefffff7fffff6g11/7g17/7fffffeg47/bg2",
  "3/efffffeg11/bg53/bg121/bg17/bg28/bg24/bg33/7fbg21/7g25/bg23/bg77/bg23/eg149/bg47/bg28",
  "/7bg10/7g28/ag23/7g11/bg11/afffff6fffff3g18/bffffbg251/6g11/7g31/eg21/7g23/7g11/7fffff",
  "7fffff67g22/77g10/6fffff7g36/3bfffbfffffafbfffffbfffffffffefffff7fffffafbg21/67ffffbg1",
  "7/bbg115/"]

/-- Packed bitset 87 in the quad geo2r02pos x certificate. -/
noncomputable def certificateQuadGeo2R02PosXMask87 : Nat := sunMask% [
  "fffffffff77g10/7fffff77ffff7ffffff7g16/eg17/eg12/7g10/7g161/7g23/eg29/7g193/efffffeg14",
  "1/77g16/77g10/7g78/7ffff7g47/7fffffe7g28/77g22/7g48/7g11/7g11/7g10/7g18/7g41/7g94/eg20",
  "4/7g11/7g23/7g70/7g139/eg17/eg226/7g11/7g28/eg23/7g35/7g275/7g43/eg21/7g23/7g17/7fffff",
  "7g23/77g10/eg42/7g10/6feg21/7g24/7ffffe7efff7feg132/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R02PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R02PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R02PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R02PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R02PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R02PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R02PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R02PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R02PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R02PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R02PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R02PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R02PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R02PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R02PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R02PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R02PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R02PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R02PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R02PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R02PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R02PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R02PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo2R02PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo2R02PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo2R02PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo2R02PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo2R02PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo2R02PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo2R02PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo2R02PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo2R02PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo2R02PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo2R02PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo2R02PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo2R02PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo2R02PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo2R02PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo2R02PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo2R02PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo2R02PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo2R02PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo2R02PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo2R02PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo2R02PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo2R02PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo2R02PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo2R02PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo2R02PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo2R02PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo2R02PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo2R02PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo2R02PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo2R02PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo2R02PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo2R02PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo2R02PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo2R02PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo2R02PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo2R02PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo2R02PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo2R02PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo2R02PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo2R02PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo2R02PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo2R02PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo2R02PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo2R02PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo2R02PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo2R02PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo2R02PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo2R02PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo2R02PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo2R02PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo2R02PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo2R02PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo2R02PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo2R02PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo2R02PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo2R02PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo2R02PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo2R02PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo2R02PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo2R02PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo2R02PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo2R02PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo2R02PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo2R02PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [167723, 22266, 16821, 44125, 33547, 63795, 72378, 126877, 33557, 163982, 89672, 59209, 227,
    6979, 22440, 445, 16958, 149, 43924, 59262, 42326, 126797, 167214, 392, 188726, 27945, 50433,
    29471, 33998, 22743, 344, 467, 81325, 118303, 51479, 40313, 136724, 22944, 29399, 22545,
    81374, 197514, 179180, 72722, 77932, 149226, 107179, 50656, 135910, 50763, 189715, 24299,
    18336, 91831, 189749, 63966, 86177, 125105, 1239, 1276, 1170, 194027, 159569, 50961, 189817,
    108847, 124930, 8041, 51006, 72939, 128763, 42378, 120860, 73014, 136074, 24140, 8056, 194705,
    65148, 24179, 40451, 31333, 200867, 25378, 45246, 44982, 18916, 17828, 188751, 172795, 96033,
    66279, 44910, 1324, 1225, 65174, 134171, 189836, 44884, 41373, 45056, 184227, 136748, 29527,
    17620, 86473, 121789, 71145, 198342, 78921, 189939, 18583, 2304, 78784, 184741, 221021,
    137473, 115294, 135979, 164383, 77158, 51517, 194465, 73750, 9089, 190044, 26457, 142088,
    2913, 98006, 79950, 142272, 138361, 34678, 45950, 121895, 163112, 195511, 66395, 190067,
    174682, 34833, 89834, 187932, 51878, 138157, 61112, 98311, 35405, 30067, 114331, 10201,
    109383, 35837, 73986, 29275, 130209, 53034, 23527, 44012, 53054, 102891, 28590, 99685, 164855,
    228150, 11621, 82498, 152097, 25748, 125217, 92048, 187836, 24634, 102394, 19183, 51753,
    195345, 167337, 175764, 8938, 134693, 9366, 19946, 60565, 19985, 71469, 134377, 190168,
    113229, 82220, 80949, 77309, 3113, 86734, 228167, 134576, 77392, 138220, 81938, 52834, 66990,
    128968, 74009, 20292, 113448, 11410, 42751, 61900, 85041, 53072, 82425, 113934, 19441, 217415,
    190272, 40796, 90135, 30226, 102955, 198846, 99712, 197557, 190022, 141887, 145491, 189856,
    228184, 174642, 189957, 26141, 109235, 73831, 78990, 190188, 185024, 41414, 3207, 129654,
    35476, 213049, 3254, 53792, 197617, 3471, 30130, 61829, 3499, 118748, 85086, 31056, 136362,
    228194, 121589, 26914, 46898, 66937, 35045, 54021, 117926, 54605, 30269, 190337, 187992,
    190352, 147336, 12282, 228212, 228238, 228242, 228265, 205824, 160493, 118561, 150092, 103350,
    130535, 88452, 190474, 103455, 122407, 224027, 213457, 177133, 198603, 190563, 190585, 227583,
    228276, 169160, 152444, 55219, 224104, 119451, 119706, 190597, 199141, 215004, 69793, 152492,
    190623, 215061, 130819, 163627, 190666, 228292, 228315, 199162, 209212, 74732, 126050, 228328,
    222750, 217649, 190719, 190748, 190767, 141230, 138893, 64693, 202260, 190773, 148298, 200346,
    190895, 27300, 221659, 226349, 228350, 145916, 199269, 228359, 190959, 131255, 55845, 64759,
    228379, 190976, 119279, 143495, 56024, 228388, 48264, 143585, 178756, 110738, 228414, 215283,
    191045, 191066, 32865, 113746, 215311, 93896, 56279, 43071, 43077, 191077, 228427, 191103,
    110910, 56316, 207953, 228438, 136459, 228449, 14191, 228464, 228491, 228510, 94047, 204708,
    123138, 111007, 176036, 191171, 186275, 64800, 171644, 186358, 144201, 80334, 191276, 94248,
    178817, 220443, 148478, 228516, 228531, 228547, 186418, 228567, 191306, 228587, 177757,
    191322, 228607, 5813, 150755, 191331, 226011, 228618, 29071, 228625, 14991, 154924, 222248,
    15105, 228649, 49108, 191398, 37517, 111504, 100283, 63188, 228663, 191503, 199644, 221841,
    191525, 194989, 186620, 128366, 156086, 161692, 126441, 208427, 228684, 94905, 191578, 75996,
    15465, 228698, 100664, 112822, 226093, 191754, 191772, 184026, 213938, 63444, 63467, 191785,
    228719, 95188, 88959, 63476, 83650, 111772, 228733]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [154366, 191852, 226167, 133414, 228747, 191881, 137521, 208503, 172408, 90528, 16162, 159721,
    95424, 191888, 198294, 97414, 191920, 203809, 133578, 112086, 58320, 58359, 206188, 173584,
    16385, 228766, 191999, 87264, 228769, 192032, 76484, 228792, 192070, 63646, 58641, 206830,
    228811, 228817, 228847, 173617, 223473, 192121, 16648, 105733]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 35, 59133, 72352, 29131, 65827, 28173, 22309, 22800, 59297, 22683, 187320, 28447, 220,
    70573, 72644, 298, 50339, 146652, 78725, 22406, 59455, 7087, 43434, 150478, 33637, 86241,
    44796, 91742, 17816, 65876, 34526, 179848, 115114, 33707, 141760, 140322, 597, 34490, 168417,
    66074, 59228, 17509, 164038, 34221, 180195, 65314, 50781, 108793, 120586, 193573, 197527,
    179220, 120722, 113627, 1014, 17790, 34034, 65972, 17535, 193219, 59856, 69110, 26391, 25439,
    134429, 96013, 7807, 136257, 45100, 45172, 25270, 193557, 1026, 193590, 51104, 72441, 60264,
    45211, 50876, 118425, 91723, 24538, 17749, 70979, 28570, 95957, 66269, 129336, 45218, 1364,
    1144, 18414, 72899, 120358, 89748, 64186, 18984, 60375, 180113, 47277, 99376, 51985, 192488,
    127562, 212129, 73155, 8804, 159778, 136616, 64404, 138325, 53499, 192349, 176440, 170433,
    125598, 121308, 23359, 96155, 93178, 80024, 146529, 100448, 9424, 52648, 102766, 142307,
    215970, 81893, 164974, 11325, 182440, 3391, 130308, 163420, 86590, 68189, 40136, 60217, 46390,
    17983, 25893, 112368, 979, 128628, 65386, 40636, 29786, 51928, 18946, 193600, 81709, 86316,
    60825, 193632, 134648, 71161, 60406, 195456, 1559, 99398, 66085, 192304, 134467, 68363,
    198857, 174302, 38928, 45793, 151870, 127202, 138343, 19158, 214376, 121015, 127850, 121292,
    51807, 73346, 1772, 140377, 118468, 66844, 10930, 19956, 85719, 211258, 96539, 206870, 89910,
    193706, 52254, 3186, 92694, 82331, 136652, 2408, 11881, 169512, 33850, 96781, 162357, 96814,
    11332, 3868, 150008, 3433, 195173, 31032, 3966, 183375, 134614, 129699, 185357, 114622,
    130382, 217544, 74562, 185550, 214854, 54962, 77628, 228851, 228878, 228884, 142681, 55234,
    171096, 91106, 36297, 69823, 176524, 110433, 228900, 174737, 156829, 219649, 5137, 228924,
    228939, 193360, 143438, 193859, 5297, 27416, 191011, 228944, 216128, 93829, 168535, 110802,
    201195, 27476, 188688, 202530, 219748, 80417, 216632, 228971, 131937, 228985, 193416, 147189,
    228999, 166296, 176358, 98574, 174181, 137252, 167624, 123898, 107008]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [31744, 16, 135899, 70949, 17011, 371, 170017, 39882, 193203, 60239, 78272, 114915, 185287,
    92861, 124856, 51341, 79719, 167320, 38635, 45189, 175855, 76912, 189766, 121182, 2011,
    107210, 121210, 52451, 121874, 173035, 125557, 65240, 140432, 64511, 99631, 179541, 11310,
    46282, 173101, 71583, 98422, 110513, 145974, 93669, 215256, 175388, 207842, 212572, 173855,
    229016, 144439]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [16, 39815, 63833, 745, 193203, 41997, 78272, 65996, 33764, 8137, 194037, 106392, 98918, 76912,
    44582, 184271, 114319, 179541, 229032, 135846, 118268, 7980, 164257, 173984, 188651, 45189,
    1120, 45159, 60782, 136293, 121810, 156749, 173035, 1745, 129894, 193233, 98046, 52716, 74247,
    71583, 91001, 187881, 109678, 192707, 229041, 215256, 42958, 156868, 5343, 43178, 49072,
    229016, 229069, 228065]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [31744, 16, 50415, 39815, 70949, 31221, 72873, 44582, 106392, 78272, 65996, 41997, 167261,
    86059, 7471, 45189, 1120, 41240, 175855, 160021, 2011, 121210, 52451, 151915, 121874, 173035,
    45829, 1745, 193233, 52716, 64511, 179541, 68173, 194182, 93669, 186090, 215256, 221693,
    194192, 108378, 111481, 136488, 144439, 228065]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [30843, 63778, 30914, 17011, 170017, 63833, 7688, 80689, 39882, 158452, 168894, 31270, 135899,
    193203, 29192, 184271, 114319, 72402, 164257, 44636, 194037, 98918, 120899, 1473, 1542,
    125557, 124856, 118268, 173984, 189734, 18379, 7847, 41353, 8998, 206278, 61386, 65240,
    225296, 164724, 121491, 92861, 173101, 91001, 229032, 229079, 12444, 229041, 229101, 43178,
    229016]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 41980, 59135, 39815, 25035, 114171, 22309, 50299, 117529, 135846, 31308, 65831, 25122,
    41997, 50339, 184572, 80689, 24029, 163995, 22406, 487, 155297, 33637, 17141, 150478, 63817,
    29574, 65012, 201947, 50751, 164038, 34038, 170091, 81406, 44582, 192245, 255, 34051, 7270,
    81140, 7707, 65314, 167293, 28043, 31456, 118429, 179939, 66039, 78349, 198270, 25439, 45000,
    1022, 17599, 45159, 65996, 745, 187683, 7755, 60217, 24320, 81652, 33764, 8137, 96092, 106392,
    113627, 164257, 1334, 175277, 45172, 119551, 47293, 120510, 95957, 96013, 7463, 42070, 138343,
    52197, 96539, 77389, 10067, 96814, 66015, 50876, 97551, 9049, 64186, 51980, 192474, 134648,
    71161, 60406, 47277, 156749, 8820, 102210, 71168, 204013, 46466, 1745, 127850, 23359, 106759,
    140495, 194255, 109286, 74247, 164780, 53864, 53912, 164974, 162357, 160096, 150008, 20305,
    31032, 40136, 91001, 187881, 185357, 38623, 45218, 113180, 98991, 126902, 77139, 184940,
    18495, 214775, 192278, 218596, 193646, 198790, 28762, 51985, 61486, 1686, 164920, 73335,
    19759, 152128, 9878, 192522, 136794, 198886, 192531, 9956, 134531, 107069, 185132, 47482,
    192431, 192607, 52783, 99031, 11881, 147939, 96762, 164612, 46269, 67011, 30115, 127670, 3391,
    10243, 117890, 3433, 9521, 18657, 195169, 54032, 217396, 88161, 42389, 90121, 114207, 229117,
    156627, 24752, 71216, 12032, 127149, 88253, 114614, 229127, 109618, 229149, 192707, 195714,
    194313, 36154, 229166, 192773, 69823, 195855, 83261, 192805, 194938, 192847, 229183, 189658,
    75161, 36846, 143548, 222970, 186207, 156868, 108378, 32854, 110982, 229195, 131641, 191152,
    200416, 192933, 140823, 229213, 178865, 199541, 100023, 49076, 111481, 201212, 229218, 57170,
    43278, 194014, 6438, 15371]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [35, 72352, 169377, 29131, 28173, 63833, 193203, 59297, 43434, 70573, 220, 168894, 176249, 298,
    141760, 17816, 59882, 7087, 34221, 179848, 120722, 91742, 44868, 168417, 180195, 51309, 66074,
    60264, 24538, 193219, 69110, 34490, 65876, 26391, 114256, 7980, 129336, 17790, 1120, 76912,
    65972, 17535, 34435, 197527, 70979, 114319, 162953, 193481, 19158, 224446, 82360, 44024,
    78219, 41130, 174480, 25893, 7807, 45100, 1294, 128628, 1144, 65386, 120358, 151888, 51928,
    18946, 81709, 18988, 86316, 121810, 162295, 121182, 212129, 9165, 159778, 112863, 151870,
    176440, 140377, 179877, 66844, 19956, 85719, 101115, 211262, 164724, 98046, 52254, 3186,
    92694, 82331, 136652, 120088, 163420, 103069, 165114, 109678, 210142, 109719, 12471, 229233,
    4429, 82944, 91106, 113970, 110433, 228900, 193360, 143438, 80219, 215256, 42958, 93829,
    200817, 202530, 228971, 193416, 229259, 166296, 137252, 191477, 107008]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [169377, 72352, 106, 40246, 63833, 114, 71004, 168894, 59331, 176249, 22716, 134049, 78722,
    98124, 17272, 120322, 22732, 187740, 76859, 68840, 25074, 41114, 7087, 70704, 18236, 72810,
    78666, 68791, 96414, 29555, 86130, 81431, 34211, 168417, 17883, 59882, 229269, 68809, 34490,
    207086, 24506, 184581, 1120, 44925, 180105, 65082, 24286, 70979, 114319, 115330, 9165, 113336,
    28135, 10915, 53586, 198822, 3828, 61205, 129732, 64010, 78219, 22922, 32076, 61290, 87673,
    51928, 178319, 8789, 140361, 217373, 151945, 92165, 227101, 140439, 217022, 170541, 86590,
    61809, 190318, 103069, 62013, 229294, 159161, 176490, 185434, 114630, 219346, 4458, 130790,
    229309, 201617, 229319, 138820, 74787, 141504, 143438, 229341, 101281, 215256, 99893, 165899,
    32907, 229354, 229363, 229259, 166285, 15179, 15291, 229383, 107008]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [30, 72352, 29131, 106, 70573, 40248, 28173, 6971, 63833, 134049, 71004, 120322, 86145, 86130,
    179848, 51387, 78272, 25074, 7087, 7288, 113299, 197527, 26391, 137400, 78666, 68791, 68840,
    220, 22922, 18236, 34211, 108793, 34490, 65082, 120769, 72899, 25301, 34435, 125090, 151888,
    115340, 162953, 10905, 106653, 82360, 44024, 3828, 10238, 86602, 106026, 32076, 81431, 45100,
    1120, 70979, 65386, 189885, 120358, 150292, 86276, 18946, 114319, 204018, 121810, 162295,
    64391, 212129, 121190, 8789, 9165, 113336, 9737, 121882, 24618, 19154, 140439, 134546, 224446,
    3186, 82331, 142307, 120088, 87909, 61809, 2487, 103069, 229294, 11534, 90789, 183590, 134829,
    109678, 200287, 219346, 229233, 193289, 229396, 159215, 201617, 20672, 74787, 229409, 80219,
    215256, 207842, 175400, 200825, 116905, 67445, 32907, 229437]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [30843, 35, 63778, 169377, 106, 158441, 28501, 63833, 71004, 135899, 22716, 193203, 76859,
    98124, 7087, 22732, 34221, 179848, 176249, 64010, 168894, 141760, 120722, 129336, 60264,
    66074, 229269, 193481, 19158, 17790, 1294, 1144, 65972, 69110, 81709, 86316, 219150, 11115,
    78219, 24506, 45119, 184581, 66024, 180105, 145631, 18946, 178319, 18984, 162295, 227101,
    53586, 74197, 85719, 193242, 193706, 66904, 136652, 3828, 190318, 114630, 109825, 229233,
    109869, 4458, 229396, 229309, 85297, 194879, 229447, 104355, 104469, 229354, 229363, 166296,
    94730, 137252, 33101, 107008]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [3, 59135, 59117, 39815, 72352, 29131, 50386, 117529, 220, 50299, 65827, 28173, 70573, 50339,
    59297, 24029, 22406, 25074, 78725, 41997, 78320, 150478, 78272, 40893, 129378, 60081, 91742,
    192245, 42006, 70949, 179848, 141760, 44582, 51387, 298, 86145, 34211, 34034, 179939, 33707,
    168417, 65986, 66074, 59228, 50905, 7268, 113299, 151800, 34490, 59882, 197527, 45189, 108793,
    78341, 96092, 34435, 106392, 7087, 25439, 65314, 50876, 118429, 175277, 7288, 26391, 17141,
    113627, 45000, 1026, 120769, 188651, 45159, 72899, 22922, 1014, 7471, 164257, 1120, 24538,
    160021, 114256, 95957, 23155, 96013, 38609, 193590, 45100, 45218, 8137, 70979, 189885, 120358,
    61324, 129491, 60843, 134648, 8789, 151915, 2173, 53497, 92085, 173035, 138343, 82360, 119193,
    167261, 46390, 7980, 979, 18414, 59856, 65386, 29786, 64186, 193600, 114319, 115340, 192488,
    192304, 212129, 155365, 60445, 71168, 174302, 162953, 115227, 112863, 43537, 151870, 183058,
    127202, 176440, 174639, 19154, 1745, 127850, 192383, 23359, 1772, 108623, 102733, 130190,
    77978, 114391, 117834, 9424, 96539, 142307, 33850, 130308, 117890, 150008, 71583, 195079,
    86602, 90789, 71216, 127149, 87477, 17983, 25893, 1334, 128628, 151888, 149950, 51928, 18946,
    136293, 204018, 162295, 60406, 47277, 66085, 134467, 138009, 9165, 159778, 42586, 214784,
    38928, 2203, 45793, 10915, 140377, 66844, 19956, 52197, 88073, 193233, 224446, 98046, 65497,
    52716, 52254, 92694, 82331, 64511, 164772, 189261, 99599, 120088, 169512, 113419, 164974,
    162357, 47600, 86590, 3433, 195169, 40136, 39121, 54032, 194780, 11534, 113242, 53189, 194800,
    202049, 35630, 18790, 93417, 229466, 183590, 100555, 79519, 114622, 229480, 229125, 165114,
    103292, 106833, 109678, 210142, 138733, 229498, 229233, 125937, 228851, 229512, 194313,
    193289, 82944, 147071, 135073, 203880, 207736, 13186, 74787, 229521, 83261, 194938, 229540,
    13716, 110433, 189286, 209415, 143299, 55803, 193340, 80153, 100215, 229409, 131383, 146892,
    80219, 186090, 215256, 5297, 207842, 191011, 186207, 192881, 192910, 108378, 5343, 93829,
    229565, 32854, 126225, 123217, 229437, 161221, 27476, 202530, 80417, 228985, 193408, 219883,
    49076, 111481, 211848, 136488, 228065, 107892, 229582, 229592, 104898, 195011, 181905, 195030,
    229602]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [31744, 35, 16, 137400, 31221, 6971, 22309, 22800, 50415, 68791, 118307, 43434, 34526, 30859,
    72644, 86168, 72873, 95801, 87414, 175855, 66998, 187740, 136257, 72441, 45211, 52451, 8804,
    164920, 138070, 125598, 96155, 163420, 194182, 193859, 93669, 175652, 196026, 166296, 137252,
    123898]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [30, 77895, 30859, 95801, 137400, 31221, 25122, 40248, 78193, 50415, 6971, 255, 155297, 201947,
    68791, 31308, 81406, 118307, 25035, 34051, 17358, 167293, 41160, 86130, 45119, 41240, 175855,
    10905, 136932, 66015, 86059, 81431, 24328, 61290, 81652, 25301, 64391, 113336, 102210, 140361,
    121882, 138325, 164920, 125281, 105932, 140439, 87840, 134546, 79812, 66998, 3391, 160096,
    155891, 200250, 200287, 195100, 229628, 20672, 194182, 79254]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [31744, 30, 77895, 137400, 67953, 40248, 30859, 50415, 6971, 95801, 22800, 68791, 25035, 118307,
    86168, 876, 87414, 17358, 72873, 41160, 45119, 175855, 66998, 31428, 72441, 96409, 24328,
    61290, 81652, 113336, 102210, 140361, 121882, 60915, 125281, 11079, 134546, 11152, 136932,
    113881, 200250, 182346, 190211, 99530, 194182, 93669, 15180, 195269, 57422]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [35, 80689, 25035, 25122, 22309, 22800, 163995, 28447, 17816, 43434, 179220, 65876, 51309,
    45172, 17509, 86241, 140322, 72441, 17790, 17535, 64310, 33637, 134429, 7807, 24320, 175855,
    7847, 50781, 164038, 193219, 66015, 136257, 60264, 45211, 1144, 65972, 59597, 91544, 81140,
    81709, 86316, 156749, 68363, 121210, 8804, 102210, 121292, 96155, 73346, 100448, 85719,
    136652, 11881, 3391, 163420, 114207, 4429, 195714, 228878, 228900, 156829, 156868, 219748,
    228971, 147189, 166296, 137252, 167624, 123898, 191477, 107008]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [30843, 3, 35, 169377, 63833, 63778, 59297, 65827, 168894, 70573, 124856, 298, 72644, 135899,
    28501, 184572, 72402, 50339, 193203, 22716, 59455, 80689, 43434, 150478, 28043, 33637, 164038,
    179848, 1294, 184271, 65972, 39882, 141760, 120586, 176249, 72679, 66074, 63817, 193590,
    173984, 69110, 193573, 187683, 167293, 25439, 129336, 51104, 17790, 178319, 174480, 1022,
    120722, 198270, 98918, 174615, 125557, 47293, 23359, 7755, 164257, 60268, 19584, 1364, 33764,
    76912, 23249, 60782, 81709, 1473, 18984, 86316, 138343, 65240, 93176, 102766, 193248, 194255,
    77389, 136652, 24681, 46269, 3391, 229032, 187881, 95957, 66015, 46390, 25893, 17599, 45211,
    118425, 112368, 128628, 45172, 120806, 1144, 65386, 120358, 86510, 29784, 184940, 18946,
    60375, 206278, 121810, 193646, 162295, 164920, 1742, 45840, 129894, 164546, 121015, 127850,
    227101, 1772, 45441, 152128, 140377, 19956, 80024, 192522, 85719, 20046, 106759, 96539,
    164724, 193706, 2361, 66904, 109286, 35819, 42685, 82360, 162357, 11332, 91001, 53119, 134614,
    114614, 190382, 130382, 204141, 116123, 62304, 192707, 229233, 4429, 109869, 130681, 228878,
    82945, 39383, 4707, 145855, 69815, 201195, 104355, 193416, 229643, 229656, 186466, 100927,
    14948, 197661, 43178, 166296, 229016, 229669, 174181, 229069, 229218, 229693, 137252, 194014,
    107008]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [193036, 25035, 220, 22800, 59224, 170017, 30914, 72441, 34221, 7087, 7688, 34490, 193557,
    81652, 34034, 151870, 7734, 66269, 134429, 45100, 98132, 25908, 194037, 26391, 70979, 214376,
    52648, 33850, 40136, 146652, 113627, 61271, 24506, 64278, 25270, 29192, 44636, 51928, 214784,
    138070, 51807, 125598, 46106, 118468, 66844, 225296, 192578, 187451, 44024, 121491, 11325,
    3868, 66562, 66254, 195173, 31032, 3966, 31055, 165114, 185550, 229079, 214854, 12444, 202530,
    219748, 147189, 15167, 167624]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [193036, 25035, 220, 41997, 30914, 34221, 22732, 25908, 78290, 17141, 81140, 229269, 7734,
    81652, 66024, 180105, 26391, 86388, 229703, 115351, 40136, 158441, 98124, 113627, 61271,
    24506, 98132, 175277, 18495, 119365, 155817, 219150, 51807, 193242, 192431, 10067, 211268,
    99031, 164612, 195173, 145506, 31032, 31055, 170810, 109618, 229079, 229722, 229736, 229309,
    104469, 194560, 201212, 15167, 198457, 57170, 33101]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [28173, 25035, 220, 41997, 22800, 59224, 170017, 7087, 34221, 34490, 193557, 487, 81652, 34034,
    81140, 44582, 114319, 151870, 45100, 25908, 26391, 70979, 194665, 52648, 33850, 40136, 113627,
    134421, 1120, 45159, 175277, 51928, 64186, 115227, 138070, 51807, 9878, 99031, 44024, 11325,
    150008, 86590, 66254, 195173, 31032, 3966, 165114, 214854, 171096, 91106, 219748, 214423,
    147189]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [193036, 25035, 41997, 22800, 168395, 30914, 170017, 34221, 22732, 7688, 193557, 97969, 28901,
    41329, 128748, 34034, 44636, 229269, 98124, 487, 17141, 7734, 134421, 64278, 98132, 25908,
    29192, 26391, 86388, 115351, 33850, 136128, 158441, 61271, 24506, 167320, 175277, 66024,
    34350, 42028, 102676, 155817, 156763, 219150, 138070, 46106, 192384, 225310, 149384, 192578,
    193242, 147760, 187451, 11325, 66562, 168733, 66254, 195173, 145506, 69339, 69344, 40138,
    3966, 31055, 229079, 229722, 229756, 104469, 194437, 15167, 198457]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [44143, 68771, 187300, 59135, 16839, 6881, 24029, 184556, 117529, 114171, 167134, 77907, 42322,
    168395, 7051, 40855, 163653, 22602, 6920, 108760, 59262, 134063, 120536, 22682, 22732, 172724,
    16932, 22497, 76859, 98120, 64010, 25122, 17183, 7144, 22716, 17272, 6979, 22590, 140242,
    78666, 50433, 59455, 45600, 18891, 25889, 81431, 129301, 207060, 59552, 34075, 22527, 229767,
    172748, 45010, 1324, 73136, 44925, 66024, 140284, 7820, 129270, 179180, 45042, 45218, 8241,
    24358, 50965, 158490, 44568, 229789, 43513, 40620, 34548, 102161, 8275, 18297, 65911, 33669,
    193582, 193554, 7908, 72971, 192237, 51213, 184678, 169975, 17608, 61290, 78808, 97551, 18378,
    72939, 96092, 119794, 73124, 8195, 154594, 184639, 59911, 68809, 7177, 17736, 25536, 1170,
    173700, 86037, 7463, 51291, 45000, 68840, 184581, 38898, 18051, 183037, 184691, 217373,
    174314, 113391, 19686, 92165, 189858, 66191, 60782, 1828, 64186, 136573, 51948, 115330,
    182235, 184886, 8789, 121847, 99429, 66357, 184902, 154687, 8566, 127848, 60497, 184741,
    91446, 8938, 19261, 174682, 98954, 147585, 79959, 141901, 184793, 184805, 96466, 229805,
    86542, 92356, 151735, 18431, 114346, 184940, 136293, 229703, 167879, 66693, 119551, 201141,
    193632, 108531, 212340, 18543, 156749, 9165, 184947, 141360, 130263, 188328, 31708, 155343,
    98004, 9771, 140439, 65447, 146703, 92324, 73372, 125641, 41494, 198754, 30203, 127722, 35630,
    99696, 12032, 67086, 170641, 127519, 142337, 120898, 120935, 64399, 71161, 157416, 60447,
    42586, 121303, 1768, 106720, 64457, 134507, 221021, 208796, 170389, 9847, 53586, 74197, 71465,
    185302, 52673, 26662, 102797, 136894, 96320, 115540, 47047, 88097, 125697, 3828, 190102,
    71565, 3884, 147002, 29275, 53977, 2476, 18657, 11390, 64520, 10347, 185183, 129699, 102897,
    11496, 185200, 185219, 121037, 151580, 24745, 211232, 10522, 114238, 65283, 3543, 82545,
    99744, 32351, 128646, 157502, 209304, 20461, 32750, 74184, 119937, 61324, 225668, 73484,
    45653, 189268, 173783, 88058, 77260, 130190, 61602, 23484, 117828, 73418, 20121, 115005,
    81845, 98798, 96578, 92656, 201768, 179533, 20203, 185388, 173082, 23110, 141938, 157328,
    119904, 23525, 190318, 66591, 39123, 61935, 88157, 61952, 90080, 92982, 114207, 201786,
    185397, 31056, 221410, 67046, 61211, 185049, 185061, 212424, 88253, 97954, 44077, 142062,
    65612, 147841, 32381, 84799, 60565, 46822, 46852, 109286, 203489, 42714, 20278, 109419, 34894,
    109030, 3511, 87963, 117917, 93310, 185353, 53172, 127923, 213083, 185434, 71740, 229822,
    229826, 229851, 114630, 142478, 229868, 109825, 229883, 213419, 229888, 136408, 130681,
    207558, 194838, 135073, 154839, 106876, 27150, 159201, 91109, 136009, 90815, 229908, 150623,
    148207, 156379, 12954, 185749, 138820, 74732, 150134, 215124, 13165, 229934, 185795, 160152,
    185820, 206557, 74778, 206573, 74791, 83261, 229942, 167480, 152717, 185868, 130950, 219552,
    90462, 74956, 131077, 83562, 229959, 67310, 103752, 108238, 131125, 188094, 186029, 186032,
    80176, 131278, 186074, 131300, 218847, 229969, 101281, 195967, 216094, 168374, 186170, 186181,
    186207, 143648, 228414, 156880, 32854, 229995, 123065, 110980, 139296, 123128, 131641, 223062,
    204749, 161178, 216513, 106192, 186275, 64801, 111056, 161198, 162839, 186309, 14449, 14478,
    37326, 136476, 230010, 120252, 186323, 144144, 194424, 198687, 198415, 230019, 120269, 230045,
    224843, 230061, 14550, 113265, 206152, 14564, 140844]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [144222, 117086, 14661, 113114, 120273, 186409, 230072, 62932, 230086, 220699, 62949, 186454,
    163330, 180186, 201458, 186473, 118148, 132142, 183191, 189154, 14926, 63096, 230109, 148641,
    15039, 230115, 230136, 230151, 101434, 94529, 229354, 15105, 219883, 75727, 229259, 111495,
    39498, 219890, 224947, 229668, 15210, 155708, 57106, 108481, 230161, 196341, 15291, 57170,
    94753, 186505, 37628, 218462, 99161, 37633, 216206, 63251, 37654, 107008, 230183, 230205,
    202630, 75866, 172087, 106274, 186698, 186713, 154020, 113704, 230215, 139813, 197465, 94978,
    6625, 132907, 186777, 166491, 198473, 212717, 230236, 6754, 140060, 159346, 230251, 57863,
    15875, 57905, 186868, 150964, 230260, 186908, 30693, 30728, 220591, 202785, 186986, 159057,
    67819, 16188, 203659, 230280, 111974, 230295, 196696, 16301, 230313, 21842, 16368, 230321,
    85989, 40202, 197424, 21921, 166862, 187040, 146350, 58629, 41895, 187110, 230350, 63663,
    85562, 187146, 172638, 187173, 223806, 230356, 58792, 156688, 133900, 89518, 187232, 124621,
    50063, 38403, 91478, 80647, 38419, 158395, 146782, 70268, 90649]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [35, 6815, 25035, 22266, 63795, 282, 22481, 6951, 106, 310, 59211, 65831, 255, 167142, 120322,
    22406, 59313, 7083, 41997, 149, 27945, 31308, 237, 59331, 68824, 50339, 17141, 467, 28043,
    31335, 184572, 18236, 96414, 150478, 44582, 28082, 189701, 77932, 147512, 170091, 17800,
    51071, 98765, 68628, 80781, 51479, 34038, 79707, 164100, 745, 17883, 59962, 32076, 7807,
    125159, 45172, 33764, 81374, 108849, 31514, 38623, 60766, 91652, 175277, 117655, 8056, 42359,
    230370, 24179, 59731, 1014, 86177, 42378, 113172, 95869, 44527, 65875, 136748, 187740, 66015,
    45119, 24328, 50876, 1056, 87673, 1686, 197444, 65174, 29784, 9049, 197773, 129861, 19118,
    45734, 141933, 195477, 174642, 107756, 70766, 64469, 52197, 147754, 150952, 54427, 168065,
    230395, 160096, 31391, 121505, 187862, 31034, 130081, 10810, 115801, 40451, 8259, 1026,
    108768, 42070, 126902, 77139, 162961, 8520, 73750, 134467, 102210, 28135, 52078, 51781, 23390,
    97951, 206464, 187932, 19307, 170744, 201154, 90764, 77286, 174537, 115524, 11198, 99031,
    217022, 29850, 163415, 74013, 10243, 9521, 20307, 69372, 187881, 42389, 71322, 122162, 74141,
    11790, 85124, 141286, 26362, 22922, 60018, 8993, 192474, 203759, 43636, 140361, 151848,
    187836, 2203, 46474, 164920, 26514, 46617, 160258, 155241, 61048, 138399, 172834, 19273,
    26072, 46781, 10955, 102742, 230409, 65254, 52659, 77389, 102830, 200912, 52834, 96762, 67011,
    68153, 117890, 3425, 208823, 85086, 188879, 194273, 54324, 187971, 180028, 230431, 195600,
    188005, 12282, 178498, 82751, 197747, 188349, 219346, 188051, 55286, 230440, 160578, 217579,
    230456, 13323, 4825, 83457, 198585, 230466, 122811, 159225, 230491, 192847, 114014, 13894,
    193897, 222970, 228388, 178756, 156868, 188124, 108378, 223103, 14401, 230498, 108451, 117038,
    230525, 114929, 186358, 227989, 111268, 230543, 188128, 112666, 33037, 163210, 132221, 6001,
    98503, 198442, 230559, 49076, 129144, 230565, 21582, 229218, 195144, 104763, 229383, 230587,
    94826, 230606, 230617, 15371, 206384, 196378, 180687, 191687, 212730, 205938, 155065, 105280,
    214082, 187622, 223387, 37918, 16098, 124291, 145009, 197373, 16222, 198290, 146258, 200581,
    230625, 200615, 215732, 196784, 124694, 162244, 162880, 230653, 230663]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [77895, 169377, 39815, 50299, 64995, 158441, 89672, 163995, 22440, 188726, 167189, 188287,
    124842, 105812, 22789, 33998, 392, 168894, 29574, 59280, 17308, 68791, 42038, 41114, 176249,
    107661, 50322, 33971, 65814, 1334, 159569, 137400, 129418, 97852, 189779, 207355, 128602,
    167214, 102115, 113627, 44902, 118429, 44847, 135910, 25502, 68446, 189836, 97974, 141824,
    219150, 487, 25525, 95957, 96033, 8433, 7765, 18336, 98991, 91706, 65192, 106392, 190022,
    28124, 164701, 138035, 79950, 167337, 9387, 109255, 196892, 109383, 3391, 138260, 53411,
    115664, 344, 78219, 118303, 79611, 24299, 45056, 86494, 81494, 59882, 187683, 2708, 114305,
    160332, 176718, 151945, 193673, 28968, 53608, 198822, 53669, 86734, 164974, 30102, 195546,
    141961, 182447, 162357, 197617, 73986, 20292, 44012, 170766, 52322, 32646, 54219, 11689,
    77435, 26962, 77485, 84779, 12351, 109869, 130790, 201617, 177289, 77693, 185936, 205845,
    185969, 191066, 230680, 191205, 48621, 216547, 230699, 188469, 230715, 80436, 80528, 154056,
    118661, 16162, 124652, 160289, 124754]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [44102, 95793, 169377, 25053, 97475, 24997, 50299, 44201, 167692, 63869, 188240, 40228, 29574,
    167189, 167164, 126874, 28424, 22789, 44270, 158441, 67971, 16897, 50469, 7649, 8123, 137400,
    176249, 197579, 72978, 44455, 100414, 25502, 207355, 50322, 73109, 25931, 28482, 33583,
    102048, 34501, 184245, 51424, 189929, 68422, 926, 44861, 45056, 178341, 141798, 187328, 9009,
    92001, 141867, 176718, 164701, 201896, 125677, 53636, 114506, 10125, 196892, 92854, 138260,
    79074, 78219, 79611, 102177, 119691, 44847, 68446, 28683, 89877, 190022, 1912, 1601, 173012,
    125486, 60885, 101050, 210726, 154666, 100773, 151945, 125264, 47300, 51770, 195519, 180818,
    183777, 92568, 96494, 188844, 79648, 217441, 114567, 86734, 35476, 121980, 159125, 182447,
    90990, 26778, 173101, 28264, 140390, 141119, 102657, 189559, 230722, 223709, 21004, 230738,
    114808, 155569, 230680, 104281, 137490, 104385, 153511, 188262, 75590, 150745, 221764, 135662,
    182820, 230753, 155078, 16162, 201704, 76476, 126746, 39758, 38472, 151095]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [44102, 95793, 72352, 67953, 77895, 97475, 25053, 24997, 50299, 89672, 105812, 167189, 188287,
    50469, 17308, 33971, 22789, 39815, 16897, 68791, 97848, 65814, 1334, 79684, 41114, 118303,
    51405, 207355, 26371, 100414, 225613, 59569, 25502, 78272, 69018, 926, 45159, 119691, 90703,
    65192, 22818, 68422, 45056, 91706, 18006, 64288, 106392, 97974, 25637, 9009, 60885, 47306,
    201896, 109255, 114506, 3391, 138260, 216323, 60733, 24299, 128628, 59882, 1533, 173012,
    125486, 101050, 164701, 100773, 38983, 151945, 2323, 188844, 198822, 52716, 86734, 52850,
    164974, 30102, 141961, 182447, 26778, 28264, 11689, 26962, 84779, 12351, 207762, 77693,
    185969, 79262, 155569, 62806, 62825, 230774, 27502, 80436, 104702, 154056, 6713, 135662,
    230753, 155664, 39758]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [44102, 169377, 25053, 24997, 63833, 97475, 167692, 44201, 33998, 105812, 188240, 40228, 29574,
    44270, 102048, 158441, 8123, 17224, 67971, 7649, 44455, 102115, 189779, 25293, 188751, 207355,
    176249, 79611, 178341, 97848, 51438, 8378, 63778, 135865, 25931, 91706, 141798, 197579,
    106392, 84416, 96930, 118303, 68422, 7765, 44902, 22944, 926, 44861, 44847, 73109, 28482,
    68446, 65192, 9009, 121789, 86289, 85686, 1601, 28124, 192331, 217122, 125264, 125677, 53636,
    79648, 196892, 195546, 3391, 26230, 138260, 11689, 79074, 78219, 95957, 96033, 28683, 89877,
    190022, 204042, 1912, 79909, 19013, 173012, 176718, 108948, 79950, 47300, 51770, 201896,
    182395, 28968, 188844, 109255, 93213, 114567, 86734, 216907, 121980, 30102, 112513, 90990,
    61252, 3662, 77445, 195450, 212808, 141119, 12349, 189557, 192735, 177289, 136440, 21004,
    230792, 186011, 188585, 188441, 56112, 230804, 191066, 226708, 191205, 48617, 196229, 201059,
    137490, 230817, 188262, 230840, 150745, 216814, 194560, 226952, 197292, 135662, 95413, 16162,
    201704, 76476, 159977, 126746, 124770, 149783, 87331]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [44100, 6815, 97475, 95793, 33536, 25053, 79450, 169377, 22266, 24997, 126874, 225591, 167692,
    28424, 22481, 67971, 167164, 106, 188240, 59211, 6951, 413, 167189, 59381, 124851, 127126,
    63869, 16897, 81, 27945, 17207, 22789, 167183, 44455, 127333, 44270, 44443, 25099, 65012,
    40228, 137400, 184, 255, 136249, 102048, 33583, 25578, 25255, 68824, 100414, 86222, 69202,
    50469, 902, 25931, 164100, 28482, 154580, 169341, 80728, 65875, 172795, 197579, 96031, 17800,
    189816, 126820, 118443, 207355, 28735, 31953, 40275, 119691, 91652, 225613, 194016, 189798,
    174427, 134121, 7125, 79611, 31514, 1302, 96414, 201947, 34023, 201856, 184245, 51424, 7929,
    86176, 1196, 60766, 1230, 7208, 125159, 141798, 28683, 187372, 187350, 8520, 28074, 17963,
    68412, 68422, 71119, 45145, 44861, 59661, 22890, 17769, 2787, 108604, 201896, 46298, 8259,
    38609, 1341, 164215, 7649, 44527, 108849, 149983, 121106, 8993, 114305, 73750, 141867, 19118,
    141933, 125264, 60969, 109070, 129474, 89760, 149262, 180818, 92568, 125677, 174537, 115524,
    78999, 82300, 170686, 130277, 11176, 204079, 47024, 109352, 115733, 168065, 92854, 35654,
    71658, 10655, 122393, 79074, 69387, 125410, 200868, 45119, 1093, 45242, 102177, 9009, 29784,
    2724, 1912, 125486, 101050, 92001, 2897, 210726, 134241, 209322, 26514, 195479, 51770, 24640,
    23390, 137912, 23084, 73550, 26072, 26106, 222175, 47331, 53636, 77286, 20136, 217441, 93213,
    114547, 114567, 86734, 96646, 35476, 99031, 54427, 101223, 29850, 221402, 109338, 68153,
    74013, 10243, 173101, 117894, 159036, 52933, 54150, 192625, 52357, 24752, 106792, 19481,
    209579, 230852, 90135, 74077, 26315, 54230, 122162, 141286, 26356, 77990, 185422, 102657,
    88391, 219437, 230872, 13213, 165488, 223709, 36641, 230890, 110637, 114808, 72004, 21047,
    178756, 56112, 210358, 155583, 117038, 104281, 230911, 229643, 15017, 98503, 230559, 221764,
    230925, 196378, 226952, 139954, 230928, 135662, 49680, 230959, 230975, 150229, 106327, 214082,
    155078, 187622, 230989, 76383, 145009, 37959, 198290, 76418, 230992, 231019, 187663, 231039,
    90622, 126746, 39758, 33504, 226289, 16766, 149783]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [35, 16873, 282, 65831, 63795, 67953, 59313, 81325, 467, 50299, 176249, 17420, 76937, 167142,
    184572, 7807, 84459, 141258, 34501, 24179, 72644, 42378, 24328, 33764, 89877, 9049, 204018,
    221344, 164701, 18601, 43924, 119193, 84636, 34038, 187328, 127790, 218676, 125543, 28135,
    188825, 9359, 114506, 102830, 10125, 150952, 96762, 230395, 202043, 90990, 36143, 230466,
    6001, 180687, 16222]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [16805, 39780, 67953, 74, 22386, 23980, 68980, 16949, 16873, 101927, 59313, 40977, 17420,
    128748, 50299, 176249, 102080, 7807, 86342, 84459, 81494, 34501, 59503, 167142, 68784, 50698,
    179184, 17694, 91410, 73088, 89877, 9049, 180781, 18601, 52919, 129006, 93398, 52378, 71352,
    89673, 175844, 98974, 65082, 87750, 127790, 218676, 28135, 60915, 172825, 9359, 202043, 80800,
    195595, 54608, 150603, 210223, 129026, 210294, 219724, 208382, 180687, 16222, 231053, 187275]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [16805, 118208, 39780, 67953, 63795, 74, 16873, 65831, 24108, 23980, 101927, 40977, 50299,
    84459, 119193, 34501, 212463, 59503, 184572, 50692, 179184, 65082, 17694, 204018, 18625,
    129006, 61190, 52378, 31308, 24299, 69018, 175844, 98974, 141258, 73088, 127790, 218676,
    28135, 170349, 102710, 9359, 109388, 202043, 195046, 80800, 147071, 219724, 219919, 208382,
    180687]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [70276, 35, 23980, 74, 22386, 59313, 59503, 63795, 81325, 68784, 128748, 158441, 176249, 102080,
    7807, 89673, 173946, 68446, 91410, 167142, 64062, 29574, 72644, 42378, 24328, 179184, 25293,
    65192, 180781, 87750, 64243, 184572, 59790, 71016, 7302, 89877, 127790, 129849, 134467, 1601,
    28135, 61135, 112517, 202043, 52919, 71352, 231070, 150603, 210294, 133459, 95413, 16222,
    187275]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [44102, 6815, 67953, 77895, 95793, 24997, 63795, 169377, 25053, 79450, 39815, 126874, 282,
    22481, 50299, 167154, 188240, 167189, 44199, 6951, 43924, 65831, 16897, 22789, 44270, 137400,
    255, 28037, 40977, 78272, 31308, 25255, 102048, 50469, 608, 467, 926, 210799, 70923, 25099,
    38609, 902, 225613, 24328, 65170, 201947, 150478, 25502, 22890, 51071, 118243, 17407, 51405,
    86177, 50876, 119691, 100414, 34038, 184245, 207355, 108849, 24179, 8115, 80777, 22818, 45119,
    1056, 113172, 65875, 187372, 44656, 17769, 50339, 119193, 68422, 69018, 84459, 201856, 65082,
    64288, 187328, 134121, 204018, 1230, 128628, 193048, 73050, 230370, 100773, 201896, 188827,
    78784, 18625, 197444, 183777, 79074, 102657, 115801, 24299, 60033, 188649, 149983, 8993, 9009,
    9049, 114305, 91929, 125486, 60885, 28135, 164701, 2203, 151945, 209322, 52160, 109070,
    180818, 102710, 101019, 26106, 46773, 170744, 174537, 115524, 114506, 147752, 170686, 130277,
    10125, 150952, 92854, 61190, 93416, 52378, 138260, 169079, 88256, 151541, 35670, 141119,
    76997, 64265, 45242, 102177, 121106, 189210, 79877, 119350, 1912, 164331, 218676, 173012,
    101050, 2897, 137561, 195479, 51770, 51777, 179153, 170349, 101726, 97951, 217356, 51622,
    26072, 114374, 96494, 9359, 19307, 222175, 47331, 10955, 88073, 77286, 20136, 102830, 86734,
    79024, 52834, 109352, 159125, 182447, 168065, 163415, 26778, 11513, 106792, 35654, 74077,
    195046, 28264, 122162, 47635, 80800, 26356, 77990, 180028, 184533, 197747, 12351, 219346,
    195767, 36143, 231086, 230722, 147071, 126050, 145870, 192805, 158951, 55582, 152674, 223709,
    128668, 230466, 194377, 47790, 116595, 231102, 80241, 48442, 155569, 117038, 230911, 131971,
    188128, 104385, 80436, 56800, 112670, 229643, 231104, 228587, 153511, 75627, 181682, 80528,
    27528, 98503, 221764, 231134, 208382, 57432, 196378, 180687, 191683, 220954, 135662, 218147,
    230753, 223357, 77849, 231143, 155078, 187622, 196642, 16098, 231164, 124291, 37959, 97414,
    76418, 89467, 201574, 187664, 231039, 65763, 38372, 39758, 162252, 151095]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [35, 16805, 22266, 97475, 25035, 79684, 28175, 188287, 44455, 102115, 17308, 90703, 17800,
    65814, 31514, 117655, 129378, 68791, 7807, 96414, 60766, 127429, 187756, 25596, 25637, 42378,
    91652, 45056, 7649, 50692, 528, 80728, 97974, 29784, 47306, 212463, 45159, 69059, 59882,
    17936, 198857, 115221, 26514, 70766, 65254, 89890, 20151, 109255, 147916, 67011, 160096,
    31391, 216323, 141121, 230431, 178498, 188349, 119613, 193897, 222970, 178764, 56543, 198290,
    231179, 85643, 90622]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [16805, 22266, 97475, 118208, 22349, 39780, 16873, 225591, 33971, 413, 221322, 127333, 59503,
    59381, 17800, 141258, 40234, 136249, 31414, 167183, 68791, 65012, 60766, 50692, 80728, 17694,
    63869, 68412, 1093, 96414, 98974, 34023, 29784, 221344, 3384, 137934, 71658, 10655, 44455,
    212463, 79611, 24125, 175844, 73088, 2787, 91890, 210726, 194075, 192625, 231194, 230491,
    230498, 197373, 231214, 230992, 201632]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [16805, 16821, 22329, 22349, 118208, 39780, 33971, 16873, 393, 79684, 188287, 59381, 221322,
    158434, 59136, 136249, 31414, 258, 7499, 102115, 90703, 25637, 17420, 167183, 173678, 17308,
    29370, 68791, 158899, 78597, 41152, 109529, 189642, 17042, 68412, 24115, 1093, 50692, 72799,
    221344, 3384, 212463, 78208, 45035, 87414, 45145, 175844, 7649, 59661, 528, 25596, 78030,
    91900, 210726, 160096, 31391, 200250, 53450, 141121, 159845, 230431, 220869, 190678, 24878,
    119613, 222970, 199543, 231179]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [35, 22266, 97475, 136249, 59211, 59381, 31414, 167142, 63869, 59313, 17308, 40234, 167183,
    44455, 17207, 184572, 7649, 184, 17420, 51424, 7929, 7125, 31514, 42378, 7807, 60766, 81494,
    34023, 197579, 17800, 96414, 91652, 44861, 45056, 28683, 47306, 107756, 61751, 31391, 84779,
    68412, 71119, 59661, 164100, 154580, 194016, 29784, 210726, 1686, 160258, 23390, 92568,
    114547, 114567, 54230, 122393, 178498, 188349, 159225, 230491, 230738, 178756, 56112, 230498,
    137490, 150745, 129144, 197373, 16222, 198290, 231179]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [35, 44102, 6815, 97475, 16873, 22266, 63795, 24997, 25053, 169377, 167692, 22481, 67971,
    188240, 72644, 59211, 413, 158441, 63778, 167142, 124833, 27945, 102048, 59313, 6951, 120322,
    124851, 40228, 81325, 44201, 44455, 44270, 102080, 29574, 135865, 68824, 188780, 176249,
    128748, 189701, 7302, 25293, 81355, 189779, 8378, 44746, 8123, 40936, 141798, 745, 17420,
    184572, 34038, 197579, 170091, 147512, 68446, 76937, 95869, 34023, 28482, 7430, 169341,
    189816, 65192, 51424, 7125, 78219, 28074, 25931, 81494, 187683, 80781, 79611, 19584, 45145,
    30967, 45172, 33764, 154580, 51309, 108849, 10243, 7807, 96414, 60766, 87673, 91652, 164215,
    7649, 178341, 28683, 117655, 149983, 99371, 147754, 187855, 150952, 53351, 74149, 4120, 17963,
    96033, 8259, 31514, 86176, 45119, 28611, 42378, 926, 24328, 102177, 44861, 44847, 73109,
    86289, 85686, 1601, 125543, 28135, 176718, 45734, 154666, 108948, 195477, 107756, 201896,
    52152, 73550, 125677, 79648, 11176, 99031, 54427, 29850, 163415, 173101, 117894, 52919, 79074,
    3662, 96930, 141119, 68422, 31496, 1026, 89877, 29784, 87750, 114263, 190022, 204042, 1912,
    158514, 73750, 19013, 173012, 92001, 192331, 108604, 210726, 217122, 125264, 38776, 51770,
    23390, 81531, 19307, 188844, 2341, 93213, 114547, 114567, 101223, 217022, 106052, 121980,
    109352, 196892, 68153, 197617, 90990, 159036, 88117, 28265, 188879, 194273, 35702, 68682,
    141286, 212808, 26356, 231227, 231242, 189559, 194318, 165273, 177289, 28828, 36641, 180621,
    231252, 225886, 21004, 114014, 188585, 110637, 181533, 114808, 21047, 211412, 193897, 178756,
    56112, 227704, 75347, 161264, 230498, 48442, 56543, 48621, 114929, 94207, 189002, 188262,
    230840, 150745, 216814, 98503, 136216, 114971, 196378, 226952, 197272, 197292, 135662, 182820,
    49694, 231277, 205938, 150229, 214082, 95413, 145009, 16162, 159721, 16222, 37959, 198290,
    39602, 201704, 76476, 159977, 124694, 187275, 149783, 87331, 162880]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [63833, 25035, 120489, 282, 167164, 68373, 65831, 255, 467, 237, 16880, 44582, 51479, 31335,
    7208, 44527, 25578, 87439, 179231, 95851, 19118, 28501, 167214, 7732, 175277, 120705, 9009,
    121789, 79950, 174642, 3035, 188850, 3391, 184, 118289, 7765, 1056, 29474, 84636, 203132,
    84416, 192474, 180471, 156789, 151848, 52078, 182395, 61135, 102830, 11198, 96762, 196947,
    30102, 112513, 230395, 3606, 61252, 136440, 210294, 108382, 230804, 191205, 111175, 229656,
    163210, 215805, 231288, 230959]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [70276, 22386, 23980, 33536, 59381, 16880, 167189, 68784, 17207, 106, 282, 225591, 16897,
    167164, 100414, 44527, 81, 50386, 25099, 44443, 63869, 64062, 68373, 7208, 33583, 25578,
    87439, 77990, 255, 168804, 71016, 65875, 180781, 69387, 125410, 184, 25525, 59790, 38609,
    1186, 7198, 1341, 23196, 84636, 9009, 121781, 129849, 151848, 24640, 129474, 198211, 137912,
    174537, 20136, 188850, 61135, 168065, 202043, 155433, 47257, 231070, 210294, 204788, 191205,
    189168, 230959, 144933, 133459, 155078, 187622]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [33536, 59381, 126874, 282, 50469, 28424, 43924, 16897, 167189, 106, 65831, 467, 17207, 167164,
    81, 100414, 207355, 50386, 167183, 237, 22789, 255, 63869, 44527, 33583, 25578, 51479, 38609,
    203124, 65875, 184245, 193048, 9049, 19118, 92854, 69387, 115801, 31308, 1186, 23196, 84636,
    51071, 84416, 9009, 192474, 43636, 125486, 101050, 151848, 1745, 109070, 129474, 174537,
    20136, 188850, 115524, 102830, 86734, 112513, 168065, 230395, 155433, 77990, 223709, 230466,
    210294, 230890, 116595, 129144, 180687, 155078, 187622, 16766, 151095]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [70276, 25035, 23980, 424, 16880, 68784, 106, 50469, 167164, 68373, 71016, 167214, 81387, 237,
    251, 7732, 112844, 164061, 25578, 17816, 87439, 179231, 59297, 25143, 64062, 371, 51341,
    98974, 120705, 84636, 72866, 200676, 121789, 129849, 184, 38609, 1186, 18247, 1341, 7208,
    86342, 203132, 192474, 195456, 156789, 77043, 151848, 101001, 129474, 52541, 19242, 198211,
    182395, 46767, 26124, 61135, 196947, 112517, 168064, 61252, 67090, 103003, 210294, 97061,
    191205, 189168, 230959, 162675, 203040, 203791]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [33547, 39815, 59135, 72352, 16839, 39829, 117529, 50299, 24029, 137400, 33971, 65814, 28451,
    59258, 50339, 134063, 25074, 16897, 42326, 17420, 31308, 22466, 17308, 40855, 392, 78272,
    59136, 167189, 6979, 86130, 22444, 282, 68791, 89672, 7148, 187740, 76859, 310, 120322, 41114,
    22743, 17141, 17716, 26371, 50965, 38623, 119809, 528, 129284, 50751, 44568, 179939, 203943,
    22922, 120860, 86473, 24328, 17620, 91544, 80728, 25502, 147512, 61290, 18378, 24286, 192245,
    25889, 72722, 172748, 81419, 25301, 59856, 229789, 60081, 108847, 18297, 41160, 51213, 8137,
    210078, 43513, 17407, 96092, 59882, 97974, 194707, 211152, 45042, 45218, 50876, 45159, 206411,
    25319, 90703, 120746, 195331, 17936, 129418, 17608, 65165, 96013, 17738, 128628, 1180, 44656,
    45119, 22833, 59731, 86177, 18236, 32076, 69018, 188651, 119193, 24299, 125090, 9049, 147630,
    162961, 2730, 1431, 64391, 60337, 114305, 115340, 207102, 231303, 78030, 1601, 113205, 138009,
    112399, 8789, 129874, 198857, 102210, 3682, 19118, 92047, 43654, 92048, 78921, 121882, 106653,
    45713, 214784, 1686, 46474, 151945, 127850, 34979, 71256, 70766, 138399, 147585, 61324, 51928,
    164383, 119551, 43603, 147447, 193632, 1559, 9165, 113336, 141360, 69442, 38983, 134241,
    164920, 98004, 1745, 46591, 51777, 140439, 23359, 24640, 188827, 167337, 45511, 179519, 92324,
    125641, 69483, 120110, 198758, 53189, 113943, 87477, 216323, 67082, 39972, 54324, 141286,
    39298, 18988, 109215, 81732, 157437, 134467, 24577, 51560, 140361, 24618, 192383, 52125,
    66183, 51836, 170466, 173783, 26072, 102733, 140455, 90931, 117820, 198822, 52197, 10955,
    115524, 147916, 107061, 224446, 120073, 11152, 10102, 164772, 99599, 88101, 125701, 67011,
    52850, 128968, 164974, 141961, 160096, 3471, 136845, 195169, 31034, 53054, 42389, 217415,
    99685, 69668, 198927, 35164, 61190, 53214, 195046, 93417, 198844, 113061, 28264, 125833,
    151547, 11746, 53421, 108068, 62070, 185083, 192304, 60447, 38928, 188328, 216888, 179153,
    9366, 19985, 117828, 88073, 9956, 106759, 53659, 73831, 109255, 187806, 114506, 11062, 52716,
    26164, 164792, 43673, 53779, 66996, 136932, 26778, 117890, 86590, 42712, 114594, 109030,
    103069, 52322, 43754, 90080, 163784, 19441, 90121, 195077, 212424, 85753, 99510, 106026,
    53319, 138249, 138260, 134833, 122162, 62042, 162371, 60733, 65612, 141121, 47694, 115801,
    114374, 10915, 115486, 77250, 130190, 198886, 192531, 230409, 109599, 120013, 102400, 33829,
    86734, 9521, 229294, 122083, 80800, 84779, 185434, 103128, 187971, 170810, 190337, 74445,
    220869, 103157, 188005, 231326, 229851, 198950, 228212, 184533, 229149, 231336, 198982,
    109657, 199007, 229725, 158608, 190438, 199029, 152329, 199052, 231350, 178575, 77610, 231367,
    4341, 219346, 213419, 229740, 209903, 228851, 188051, 199071, 142613, 195714, 198603, 82944,
    36154, 145810, 199135, 69762, 130790, 231382, 230440, 55309, 31116, 160578, 199141, 201617,
    231393, 4787, 103550, 39424, 12954, 215074, 215102, 199162, 195100, 20672, 231409, 13165,
    190703, 203880, 199177, 190717, 74787, 83261, 83283, 192805, 194938, 138906, 24878, 230466,
    231426, 23690, 4959, 85357, 112890, 212173, 199225, 229540, 211361, 199237, 231444, 189286,
    116548, 193509, 174754, 199286, 116595, 116623, 47978, 231464, 222907, 80176, 55845, 135265,
    110672, 183600, 215256, 55980, 96999, 160917, 207842, 178764, 186207, 175400, 216771, 228414,
    56156, 36979, 199349, 229995]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [123065, 129095, 211556, 68726, 110982, 37139, 229195, 14303, 56478, 231480, 166029, 32961,
    111111, 30502, 48466, 204814, 56543, 5654, 162594, 222129, 48646, 206152, 212644, 226384,
    221756, 148456, 62806, 227989, 178817, 229447, 199456, 75479, 231495, 231517, 201458, 94395,
    230115, 199541, 199555, 123644, 211774, 215902, 211789, 49076, 199583, 123717, 161606, 111528,
    57106, 98890, 231528, 57254, 43278, 63251, 231134, 231544, 104898, 231553, 220472, 195030,
    212036, 186735, 231582, 40824, 63360, 111617, 191596, 15515, 231593, 226984, 197465, 221280,
    106310, 139886, 120316, 132911, 6713, 154162, 198473, 139945, 159337, 135670, 186868, 186884,
    144933, 199861, 57991, 172354, 231600, 83831, 39558, 105390, 31166, 231620, 76388, 111974,
    230295, 146258, 231633, 191964, 199958, 199974, 199990, 231649, 128529, 124447, 200005,
    129222, 21992, 200022, 231673, 200041, 133819, 209123, 200057, 231687, 150903, 89467, 89476,
    192156, 162098, 16648, 133872, 133900, 105733, 105758, 124621, 38403, 112269, 124652, 203092,
    146768, 41941, 89636, 231707, 23940, 196825, 16766, 192181, 162882, 159990]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [167723, 30, 77895, 30859, 59117, 22266, 25035, 67953, 95801, 16821, 40248, 22789, 6971, 80676,
    25184, 227, 76873, 126877, 72378, 16958, 78725, 41997, 64964, 149, 188287, 78666, 193035,
    78320, 329, 28173, 167743, 42006, 70708, 33998, 126797, 127420, 151800, 445, 108793, 179848,
    22545, 127390, 182995, 157202, 770, 51387, 128763, 102108, 63966, 98765, 108760, 344, 34211,
    34051, 179180, 7270, 150478, 34445, 149226, 17358, 50905, 175263, 227385, 167292, 65148,
    149236, 84401, 41122, 200867, 51006, 72899, 134171, 8041, 189715, 22944, 18336, 175855, 59661,
    1364, 140288, 78341, 207017, 114331, 66279, 120769, 1120, 31359, 118429, 91717, 44982, 1334,
    231719, 70979, 64159, 129491, 134546, 3207, 189260, 220815, 150588, 93377, 113627, 95957,
    23155, 86059, 1026, 184580, 7471, 65314, 125105, 91831, 43497, 1324, 38726, 160021, 151888,
    41378, 115294, 125217, 134648, 10876, 91900, 34646, 10905, 60990, 19733, 184741, 23423, 97951,
    51878, 79812, 192431, 150380, 142307, 81938, 53881, 173086, 182447, 71583, 200250, 86602,
    183590, 79519, 42378, 7980, 86078, 65386, 149950, 184924, 86276, 204018, 60406, 73155, 187836,
    43537, 151870, 200911, 105932, 19154, 79950, 164465, 218382, 137866, 78784, 190067, 151525,
    184824, 193233, 65497, 82331, 26735, 96672, 3254, 41295, 120088, 96716, 109366, 162357,
    170541, 150008, 169528, 130209, 155891, 174088, 164855, 151581, 40796, 53234, 35630, 228192,
    180926, 11621, 103292, 109678, 138733, 193126, 200287, 162796, 55219, 138844, 229628, 126050,
    207736, 194182, 79262, 192848, 36778, 153045, 186090, 195129, 177445, 5297, 48264, 5324,
    192910, 193946, 108378, 5343, 143725, 191066, 111007, 56499, 161172, 32907, 229437, 37294,
    213837, 215798, 217267, 201266, 221855, 194989, 229592, 201097, 181893, 210877, 137356,
    162857, 175113, 83855, 188544, 111901, 58124, 196688, 105460, 58320, 178184, 38134, 38198,
    231730, 63594, 231748, 58555, 41895, 201557, 231767, 201677, 76658]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [31744, 63795, 22216, 59228, 31428, 17172, 114, 40977, 29368, 86145, 31804, 22406, 118307,
    59209, 65827, 174480, 79458, 72873, 40440, 197527, 26391, 876, 50415, 28501, 34006, 167787,
    107673, 45189, 87414, 86168, 164058, 17696, 138361, 96429, 220, 18314, 17983, 81429, 45100,
    96409, 18414, 7288, 1965, 28922, 151915, 159778, 145491, 162953, 174642, 45476, 137473, 68491,
    187932, 11079, 113419, 87909, 130308, 26824, 3447, 190272, 53251, 182346, 217236, 100215,
    80219, 93764, 93831, 57422, 58641, 223473]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [68772, 31889, 158434, 25122, 40977, 33964, 44224, 22497, 163653, 114, 255, 28043, 17039, 29368,
    29349, 18006, 65875, 24087, 196874, 59209, 22481, 65831, 59353, 163671, 79458, 17559, 66015,
    81429, 7280, 207355, 170177, 29596, 217373, 91446, 11310, 134803, 88253, 6920, 18314, 72920,
    86168, 44884, 42359, 201141, 25990, 28922, 115221, 174642, 201328, 180818, 102710, 187932,
    109286, 96646, 30115, 87909, 130309, 137644, 231789, 185200, 41546, 26909, 54542, 148172,
    158951, 231806, 77726, 223070, 231823, 189369, 75866, 57422, 230251, 231826]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [31744, 100714, 22216, 68772, 31889, 31428, 22497, 17172, 17039, 114, 25122, 149855, 29368,
    163653, 18006, 17559, 29349, 196874, 25091, 17011, 34006, 59353, 86145, 45100, 163671, 79458,
    26391, 54542, 65831, 98160, 31804, 207355, 72489, 134803, 42106, 220, 1782, 8433, 18314,
    81429, 72920, 96409, 189734, 86168, 212340, 28922, 172876, 151915, 115221, 138353, 96429,
    187932, 11079, 68163, 130309, 137644, 231789, 41546, 26909, 128861, 217236, 100215, 101281,
    231806, 77726, 93723, 183462, 57422, 140128, 223473]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [44125, 63795, 31261, 25122, 29368, 86145, 65831, 255, 28043, 59209, 31428, 81406, 66015,
    118303, 45100, 79458, 17559, 184227, 197527, 26391, 91446, 59297, 22406, 174480, 40313, 45189,
    192474, 190022, 8739, 115221, 138361, 109383, 41546, 220, 31333, 164257, 24538, 18916, 86168,
    7288, 44884, 126902, 145491, 174639, 174642, 137473, 187932, 11079, 129654, 96646, 113419,
    52834, 30115, 87909, 96814, 11534, 190272, 156450, 150092, 194313, 231852, 100215, 186620,
    57422, 95424, 198294, 228847, 223473]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [30, 77895, 24997, 6815, 25045, 67953, 25035, 16821, 95801, 197474, 44143, 158434, 25122, 22789,
    77907, 29370, 80676, 22497, 28175, 188287, 44224, 255, 163653, 22481, 42006, 184556, 65831,
    465, 50469, 172724, 6920, 212463, 64964, 40977, 124884, 28043, 38726, 34183, 72819, 25091,
    81429, 115182, 97913, 45242, 1324, 34038, 129270, 102115, 34098, 42359, 51323, 169975, 134125,
    184581, 78808, 69059, 18006, 150478, 65875, 78341, 17883, 51387, 8045, 170177, 43450, 7471,
    45056, 18916, 8029, 207355, 201848, 173700, 168395, 183037, 86078, 38898, 69395, 50692, 51405,
    32004, 230370, 231860, 51770, 25536, 91862, 156594, 65082, 29596, 8993, 108531, 91900, 173012,
    60885, 77221, 71168, 200250, 88253, 93029, 184691, 76997, 18061, 231719, 77139, 29922, 136573,
    25990, 218676, 125486, 2099, 101050, 217373, 115221, 100773, 66357, 170349, 97951, 18625,
    102710, 19273, 134556, 96578, 46918, 195521, 105961, 189260, 11310, 3425, 224162, 28156,
    231789, 185200, 185217, 224404, 185247, 31056, 84766, 79511, 157502, 20460, 31586, 59981,
    60033, 160021, 65170, 170253, 66693, 204018, 125231, 91929, 45653, 129574, 114456, 28135,
    61486, 79934, 100833, 179858, 92074, 105932, 2323, 52160, 78784, 219189, 180818, 109286,
    96646, 96716, 96762, 174068, 141938, 182447, 130309, 163415, 231873, 155891, 26247, 218630,
    34894, 2476, 115627, 208823, 137644, 88157, 170766, 129699, 201786, 102571, 151580, 53172,
    54542, 228192, 35213, 109529, 32750, 176926, 141324, 210127, 202099, 118579, 214868, 148042,
    231891, 88476, 142516, 200287, 200304, 4679, 88624, 83093, 190644, 142827, 20646, 231908,
    126050, 231931, 158951, 130950, 13468, 150406, 79262, 231938, 145961, 5211, 231957, 36831,
    55949, 231806, 36842, 77726, 48200, 48219, 222970, 231102, 186218, 5343, 231968, 203115,
    200424, 201830, 231823, 186323, 117038, 161399, 56644, 101434, 214346, 97735, 208230, 75751,
    215823, 231992, 37633, 132663, 15371, 189369, 75866, 57368, 70109, 196378, 180687, 6625,
    193190, 212730, 29334, 230251, 97414, 166806, 232005, 231730, 187077, 201574]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [167723, 22258, 30859, 149837, 227, 31889, 206, 16958, 59353, 149, 120536, 78322, 24087, 167743,
    17039, 344, 91717, 108760, 220, 189853, 149236, 84401, 1026, 66279, 65314, 44982, 51006,
    34211, 24236, 175263, 1120, 43497, 113172, 1334, 70979, 164402, 134648, 101215, 168007,
    127923, 1111, 64120, 45145, 150480, 140288, 29556, 60782, 149950, 60406, 28762, 127820,
    187836, 82331, 26735, 129006, 41325, 138733, 148172, 190666, 192902, 108378, 200825, 232019,
    94826, 216217, 154013, 148874, 196688, 105460, 95491, 63594]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [16805, 169377, 22349, 22329, 39780, 118208, 114171, 59117, 22733, 17056, 31889, 6951, 258,
    126874, 16932, 149837, 206, 221322, 193219, 201947, 168897, 59911, 24087, 108760, 127126,
    120536, 167154, 17183, 29419, 7361, 40612, 74077, 59410, 120522, 33745, 64120, 45035, 201856,
    50839, 47316, 109388, 25255, 200868, 24115, 45145, 91717, 98974, 30960, 59661, 113304, 207060,
    149950, 184902, 201896, 3828, 168007, 60594, 185061, 79074, 109839, 232019, 6273, 94753,
    229383, 202630, 139790, 16098, 21913]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [16805, 22258, 30859, 39780, 22329, 118208, 59117, 149855, 114171, 76873, 258, 29201, 97623,
    31889, 24236, 134178, 78322, 149837, 24087, 206, 17183, 59280, 44982, 140284, 201856, 97510,
    59353, 33745, 64120, 87414, 1334, 175263, 187836, 47316, 109388, 125846, 99079, 82146, 167743,
    25255, 189715, 45033, 30960, 24164, 149950, 40003, 64443, 201898, 43861, 232038, 200825,
    23732, 104180, 211810, 95491, 63594]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [167723, 16801, 22258, 30859, 63795, 17056, 44199, 6951, 167743, 201947, 120536, 59911, 24236,
    167134, 65314, 64159, 59962, 17183, 66279, 44982, 1334, 180728, 113304, 127393, 168897, 1026,
    1120, 91717, 113172, 140284, 201856, 207060, 193582, 164402, 187836, 25255, 119691, 97551,
    193554, 73124, 9009, 1850, 184886, 19261, 3828, 168007, 29275, 209887, 201914, 85086, 11496,
    114207, 30203, 185061, 108378, 232019, 232054, 163635, 229383, 94826, 216217, 16098, 111901,
    196696, 21913, 41895]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [16, 77895, 30859, 25045, 68772, 95801, 197474, 16821, 22258, 67953, 158434, 149855, 40248,
    33964, 22789, 6971, 29368, 114, 80676, 227, 188287, 76873, 22497, 193035, 31889, 173678,
    59353, 163653, 29349, 41997, 17039, 22481, 24087, 167743, 29201, 17011, 42006, 25091, 78320,
    59280, 184556, 220, 65831, 149837, 64964, 163671, 79458, 127420, 212463, 18006, 162938,
    189798, 40977, 115182, 72899, 150480, 149226, 140288, 50905, 140284, 51267, 207355, 34211,
    24236, 141783, 65875, 17863, 216245, 167292, 8400, 170195, 135883, 1120, 69059, 97913, 117571,
    51405, 29556, 86222, 84401, 189715, 1086, 65314, 1334, 50692, 102115, 175263, 189853, 149236,
    170177, 18312, 184580, 34543, 45100, 91862, 44982, 63966, 17854, 70979, 201848, 19772, 23155,
    41122, 1111, 86078, 64120, 45145, 43497, 59661, 34098, 8029, 91900, 64443, 184824, 10274,
    113627, 81429, 31359, 96409, 91717, 17559, 78341, 231719, 86276, 118777, 81693, 25990, 140340,
    28922, 127820, 51526, 101050, 10905, 100773, 92074, 66357, 218382, 91446, 155795, 183167,
    46918, 157304, 150380, 195521, 195415, 200964, 96716, 11310, 208849, 130309, 231789, 185200,
    41325, 200250, 134803, 42106, 176926, 99079, 82146, 78208, 7471, 33745, 160021, 65170, 149950,
    1850, 29922, 136293, 204018, 125231, 60406, 212340, 42456, 34646, 172876, 115221, 187836,
    189856, 105932, 219189, 180818, 151525, 102710, 65497, 26181, 147760, 192431, 109286, 102830,
    82331, 26735, 142307, 41295, 81938, 66482, 96722, 53881, 173086, 114331, 46265, 170541,
    169528, 113873, 224162, 2476, 105984, 115627, 208823, 137644, 170766, 201786, 129006, 35630,
    35894, 54542, 228192, 93029, 47182, 2564, 130129, 43861, 109529, 81295, 93088, 43885, 190243,
    141324, 88307, 118579, 200287, 232077, 122407, 200304, 4679, 218749, 229628, 126050, 200346,
    232089, 194180, 79262, 47988, 100215, 36778, 116671, 153041, 232103, 231806, 77726, 160905,
    56055, 177445, 186218, 108378, 5343, 232054, 223062, 111007, 219701, 62692, 201830, 224722,
    48419, 23732, 97095, 161399, 200489, 195263, 189369, 181893, 49212, 218548, 141609, 137356,
    175113, 220528, 83855, 196688, 105460, 16254, 231826, 232007, 201574]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [31744, 167723, 22216, 24002, 100714, 149, 97623, 25035, 329, 17172, 179848, 126877, 445, 70708,
    66279, 22717, 146642, 7270, 28714, 16958, 33998, 34006, 25184, 1026, 1324, 108793, 72836,
    65148, 72489, 151870, 89931, 344, 1782, 127390, 31804, 43537, 8870, 134507, 96429, 184741,
    97951, 11079, 68163, 87905, 71583, 121644, 93723, 5297, 192910, 56499, 104627, 183462, 57422]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [16801, 39780, 118208, 24997, 25035, 24002, 59117, 255, 17096, 22216, 91503, 50469, 77907,
    69395, 183037, 18145, 25255, 97623, 344, 201856, 72836, 230370, 97510, 60885, 51770, 54230,
    157502, 31586, 6920, 184691, 87414, 38898, 30960, 134178, 24164, 91929, 125486, 8870, 52160,
    97951, 68163, 3384, 26247, 53172, 32750, 109991, 158951, 150406, 97735, 63704]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [16801, 118208, 24997, 100714, 24002, 22216, 38528, 167137, 59117, 91503, 149, 50469, 108760,
    179848, 77907, 445, 70708, 66279, 51006, 69395, 18414, 18145, 97623, 16958, 17172, 201858,
    72836, 24164, 28714, 97510, 91885, 217373, 72489, 43537, 71583, 121644, 54230, 2654, 31586,
    22717, 87414, 30960, 230370, 184843, 225213, 151870, 8870, 52160, 97951, 68163, 26247, 53172,
    74083, 158951, 150406, 192902, 199369, 56499, 104627, 181732, 57422, 37770, 232119, 63704]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [167723, 59117, 25122, 255, 25035, 24997, 149, 329, 28043, 77907, 445, 108760, 34445, 16958,
    344, 66279, 69395, 134178, 17883, 18145, 25184, 1026, 22944, 1324, 91885, 217373, 43537,
    51770, 47316, 19273, 44224, 183037, 86168, 150478, 231860, 108541, 8870, 52160, 23423, 97951,
    96578, 96646, 105961, 189260, 52834, 30115, 68163, 109366, 26247, 62341, 158951, 192902,
    75751, 75866]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [167723, 77895, 63795, 22266, 25035, 25122, 22789, 188287, 114, 22590, 227, 255, 65831, 16958,
    78666, 167214, 149, 59331, 27945, 59313, 41997, 6920, 59209, 7083, 127420, 168395, 50433, 467,
    28043, 118303, 344, 68840, 1334, 34038, 81406, 72810, 97852, 179180, 22545, 34051, 24236,
    189184, 745, 8045, 42359, 66015, 150480, 150478, 50707, 129378, 24179, 98765, 45000, 66279,
    34543, 22944, 18336, 135910, 78341, 81431, 65314, 40313, 1120, 44982, 51071, 189836, 65082,
    51291, 17883, 64159, 1026, 44910, 184581, 45056, 227385, 17559, 106392, 207355, 17272, 51479,
    7471, 118429, 1324, 78808, 18916, 60782, 71168, 45246, 115294, 118777, 192474, 125217, 134648,
    184886, 217373, 187836, 51753, 91446, 170353, 134693, 53586, 29262, 53669, 134546, 142307,
    189260, 3828, 168007, 30115, 130309, 18657, 61809, 82498, 88253, 113627, 7755, 42378, 81652,
    86494, 126902, 66693, 60406, 8820, 28135, 151848, 2203, 52078, 92165, 19772, 218382, 134507,
    97951, 8938, 60565, 9387, 138157, 190168, 32274, 52673, 192431, 129654, 3254, 81938, 114331,
    46265, 182447, 155891, 40122, 28156, 231789, 2536, 170766, 185200, 201786, 18713, 35630,
    228194, 99712, 99734, 45010, 91706, 77139, 29784, 184940, 1850, 64186, 1533, 28762, 190044,
    100445, 2090, 121847, 164701, 100773, 73335, 174642, 201328, 221021, 187932, 46773, 222175,
    65254, 96646, 11881, 52834, 96762, 164612, 173082, 170541, 29275, 3433, 2476, 85086, 102891,
    117917, 28590, 129699, 164855, 99696, 11621, 114614, 227452, 230431, 227459, 12282, 232134,
    178498, 12291, 109645, 197747, 156450, 190409, 211033, 82882, 200287, 62341, 122407, 229892,
    181169, 148172, 159201, 229166, 201360, 190644, 229319, 20642, 126050, 122596, 231935, 158951,
    152674, 232159, 141504, 232165, 185969, 36778, 181492, 229341, 186090, 231806, 177445, 48219,
    201395, 201414, 222970, 186170, 192902, 108378, 200825, 204708, 161172, 116905, 200416, 37294,
    211599, 140844, 80334, 113114, 104307, 132044, 101434, 229259, 108481, 229218, 15291, 63188,
    229383, 231992, 228663, 94826, 15371, 216217, 132717, 210531, 94869, 75866, 153885, 184131,
    154013, 100142, 16098, 155664, 111901, 198290, 196688, 232184, 191920, 95491, 58359, 38198,
    63594, 201541, 58567, 228811, 201557, 201574, 192121]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [30, 16821, 95801, 67953, 44125, 30859, 40248, 28173, 29574, 31456, 80676, 78320, 33998, 42006,
    64964, 126877, 51387, 71004, 6971, 91717, 167743, 201947, 128763, 108793, 66039, 65875, 445,
    189715, 120769, 77932, 157202, 149238, 72378, 126797, 60018, 72899, 34211, 63966, 44884,
    136748, 86602, 31335, 1022, 86078, 164257, 125105, 91831, 43497, 38726, 33764, 149226, 7270,
    65148, 65386, 86276, 10905, 115221, 60990, 19733, 138361, 184741, 61528, 190067, 79812,
    109383, 10238, 73986, 150008, 105984, 229117, 31056, 200250, 95957, 96033, 200867, 70979,
    151888, 204018, 164400, 190022, 91900, 145491, 43537, 105932, 19154, 79950, 164465, 195345,
    78784, 51878, 65497, 109286, 26735, 147939, 120088, 109366, 87909, 96814, 174088, 44012,
    114207, 190272, 40796, 30226, 19521, 183590, 79519, 103292, 109678, 138733, 88452, 193126,
    119451, 215061, 190666, 229628, 207736, 79262, 5297, 48264, 5324, 191066, 111007, 37194,
    32907, 224722, 229437, 100023, 221841, 132665, 194989, 186620, 228733, 163043, 210877, 16162,
    95424, 105460, 178184, 38188, 146384, 228817, 201677, 223473]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [30, 25045, 187300, 24997, 6815, 30859, 95801, 67953, 77907, 22716, 31456, 22497, 6951, 40977,
    120536, 114171, 22481, 44143, 163653, 17183, 77932, 167134, 96414, 17056, 140242, 31335,
    65875, 134125, 18891, 18006, 129270, 97913, 597, 172724, 38898, 38726, 69059, 97551, 65148,
    59911, 43450, 86078, 113172, 100414, 60018, 193582, 168897, 32004, 136748, 164402, 91900,
    115221, 18625, 96578, 109383, 114207, 30203, 31056, 185049, 184691, 25536, 193554, 18431,
    8993, 136573, 164331, 46617, 78784, 180818, 102710, 19273, 201768, 109286, 141938, 96814,
    190102, 163415, 71565, 147002, 11390, 174088, 229117, 151580, 176490, 127923, 168742, 159901,
    27150, 171150, 88624, 232198, 209212, 206573, 79262, 231957, 228388, 201830, 132663, 202650,
    201609, 135654, 200581, 232005]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [30, 25045, 16821, 95801, 30859, 67953, 77907, 28173, 40248, 59353, 80676, 78320, 33998, 29368,
    22497, 158434, 33964, 22481, 42006, 126877, 6971, 163653, 40977, 91717, 51387, 184556, 445,
    34211, 43818, 167743, 18006, 129270, 65875, 22570, 125105, 72899, 149226, 163671, 64964,
    18145, 149236, 170177, 149869, 86078, 120769, 43497, 113172, 38726, 63966, 231860, 91900,
    10905, 115221, 155795, 151525, 19273, 51878, 96578, 105961, 11310, 150008, 105984, 31056,
    200250, 189715, 200867, 91831, 69059, 160021, 7270, 70979, 8993, 41378, 149950, 86276, 136573,
    204018, 164400, 141879, 127820, 77221, 101050, 43537, 105932, 79950, 78784, 184741, 18629,
    180818, 102710, 79812, 26181, 147760, 109286, 26735, 120088, 53881, 109366, 141938, 163415,
    231873, 218630, 174088, 151580, 86782, 93029, 79519, 109678, 185550, 210127, 138733, 200304,
    218749, 83093, 190666, 79262, 192848, 231957, 77726, 48264, 5324, 191066, 232220, 201830,
    224722, 231823, 214346, 221855, 189369, 148874, 137356, 178184, 232005, 187196]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [6815, 16821, 44143, 77907, 163995, 126877, 22716, 64995, 98124, 168894, 22497, 6951, 78722,
    31456, 22481, 29574, 22732, 188726, 33998, 65012, 120536, 17183, 120510, 140242, 445, 63817,
    114171, 167134, 22570, 96414, 229269, 184556, 119794, 77932, 65875, 124930, 128763, 22406,
    201947, 8259, 1022, 91831, 87673, 81374, 129270, 7270, 17828, 193582, 8056, 77158, 29471,
    25525, 95957, 96033, 8433, 164257, 29527, 45172, 60018, 65148, 136748, 135979, 190022, 156749,
    79950, 61528, 19273, 109383, 3391, 150008, 20307, 114207, 31056, 24747, 129732, 184572,
    184691, 189715, 31335, 200867, 113172, 51006, 42070, 134171, 193554, 136573, 51517, 66357,
    24400, 228184, 51878, 152128, 28968, 9950, 73418, 77286, 109286, 195546, 162357, 96814,
    190102, 197617, 163415, 71565, 73986, 11390, 118748, 44012, 130081, 229117, 156627, 12003,
    159161, 176490, 127923, 142516, 69793, 88624, 130819, 209212, 85905, 191066, 123128, 169802,
    30437, 144222, 14661, 228649, 132663, 194989, 201609, 200788, 16162, 200581, 228769, 23931,
    201673, 223473, 187196, 232227]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [35, 22258, 169377, 25035, 63833, 68771, 158441, 22289, 135846, 63778, 76859, 176249, 98124,
    59211, 237, 22716, 167142, 44224, 59313, 135865, 59262, 42326, 22406, 22732, 168894, 41997,
    487, 17141, 29574, 184572, 59455, 28043, 329, 66015, 31335, 175277, 33764, 76912, 91599,
    189701, 158490, 97848, 135910, 25410, 147512, 81374, 195315, 167796, 173955, 28482, 79611,
    184691, 44847, 45172, 141798, 72737, 184581, 129336, 17738, 17599, 73109, 29555, 229269,
    25893, 167293, 65911, 80781, 128602, 81494, 189779, 195331, 1026, 66024, 189836, 65192, 72965,
    17883, 198270, 65368, 73058, 78219, 7755, 118289, 24506, 60766, 1056, 65174, 66039, 51267,
    141824, 95957, 1022, 7807, 91869, 24328, 45246, 180105, 8056, 187683, 84416, 113172, 106392,
    95851, 73136, 98991, 44925, 86388, 178319, 108923, 1601, 173012, 156789, 140361, 47293,
    138361, 145646, 229805, 192278, 151150, 51980, 31695, 121789, 71124, 190022, 193646, 141887,
    206435, 174578, 66325, 3682, 192331, 176718, 151848, 45734, 138035, 125557, 219150, 193673,
    65447, 77077, 218382, 174461, 61048, 18613, 51596, 28968, 19999, 107298, 102742, 52659,
    185302, 2361, 35819, 67011, 10201, 195546, 35837, 3391, 10243, 88117, 31055, 4012, 187881,
    188879, 82545, 29029, 194273, 10810, 42782, 29784, 197773, 60375, 206274, 121810, 79909,
    61392, 156749, 102210, 195376, 195477, 92356, 152128, 101674, 86615, 9900, 232246, 232269,
    71476, 80949, 129992, 81845, 101181, 47492, 194255, 98328, 211268, 109286, 98366, 29850,
    96762, 46269, 3884, 121505, 23525, 9521, 136841, 190318, 145506, 91001, 85041, 10376, 195437,
    69372, 62013, 32351, 61252, 74163, 85124, 74182, 81295, 195450, 212808, 2724, 1473, 160332,
    192474, 2209, 79950, 195519, 182395, 9855, 80003, 53608, 192522, 173057, 65254, 35336, 183268,
    3182, 147760, 11198, 187855, 147677, 120436, 217022, 162357, 195577, 66591, 10363, 107350,
    138260, 108162, 211313, 4090, 26362, 66865, 47482, 93261, 89985, 170788, 195600, 195635,
    157544, 232279, 82751, 189557, 74610, 232297, 202099, 62299, 91079, 116123, 116129, 12471,
    192693, 145779, 232311, 232322, 190492, 232344, 109869, 142613, 195753, 195776, 85294, 55256,
    55286, 229309, 229166, 142736, 232363, 188070, 67219, 160620, 91109, 232370, 194879, 4762,
    209339, 177289, 202305, 138957, 4878, 217720, 232390, 136440, 232413, 138968, 165597, 232418,
    194355, 227640, 232444, 202350, 83586, 190878, 27302, 232453, 13716, 231252, 75016, 192847,
    228900, 205845, 232468, 190919, 195926, 188441, 143438, 119279, 203384, 75199, 210325, 221693,
    157955, 143548, 207858, 99893, 231102, 156868, 215268, 108382, 21124, 230804, 143725, 191066,
    177506, 196089, 232493, 196112, 43051, 232504, 98466, 118122, 196151, 196160, 232520, 232538,
    196192, 163575, 97061, 5542, 196220, 123294, 139392, 21478, 108451, 120252, 191205, 230525,
    48629, 196229, 111175, 113265, 201059, 101368, 188469, 120273, 14673, 75458, 137490, 146064,
    104355, 230715, 230817, 75512, 232551, 163330, 14819, 229656, 104469, 196281, 232574, 168607,
    111399, 194560, 132306, 230559, 232581, 229363, 201212, 168216, 211831, 117309, 232592,
    224947, 15179, 23753, 33084, 114971, 57033, 118985, 210046, 100092, 229218, 201476, 188540,
    196341, 137252, 33101, 147210, 194006, 107008, 196364, 196378, 154056, 40824, 196406, 216737,
    196425, 139842, 232609, 192992, 155623, 6662, 111704, 163269, 186775, 139954, 63436, 57674,
    139991, 67729, 146743, 172207, 147253, 144803, 111751, 232638, 196467]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [67766, 76167, 175089, 196517, 154344, 140020, 57905, 87167, 232647, 226167, 15940, 205955,
    196639, 87199, 196668, 155664, 232657, 232683, 16162, 111974, 196688, 166762, 232693, 76476,
    148965, 37991, 228752, 192006, 178201, 201512, 196723, 105583, 232705, 205719, 159478, 149155,
    196784, 192170, 232728, 41940, 231707, 50219, 149783, 87344]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [3, 30843, 167723, 16821, 44125, 72378, 28501, 251, 188726, 126889, 193036, 30914, 25184,
    193203, 59297, 344, 43434, 168395, 135899, 89672, 22743, 33637, 72402, 34038, 467, 80689,
    128748, 670, 193590, 78290, 65972, 162738, 72679, 141760, 445, 184271, 120722, 107661, 1294,
    25908, 134171, 189817, 173694, 97969, 61271, 60276, 1276, 120806, 18583, 7732, 44910, 136062,
    73014, 66074, 141855, 229703, 71145, 194465, 40451, 7765, 136724, 22944, 19584, 1364, 1148,
    145631, 86316, 1686, 147861, 155817, 65240, 1772, 189957, 175148, 138157, 41428, 66904,
    228167, 11881, 42685, 109383, 74009, 197788, 159142, 51479, 96033, 50961, 1054, 17790, 60268,
    18336, 25536, 87677, 90707, 1239, 98132, 184940, 119365, 18984, 115330, 9663, 192297, 64362,
    8510, 102676, 146438, 187836, 19126, 136830, 217122, 164920, 134266, 129439, 98006, 24634,
    102398, 19183, 85719, 20046, 77309, 35405, 3186, 30067, 86734, 136652, 147804, 24681, 136128,
    197617, 168733, 20292, 30130, 90044, 69344, 180000, 61935, 121523, 53119, 134614, 232745,
    12282, 228212, 228238, 205824, 229079, 229722, 150092, 118579, 64665, 109744, 165234, 90225,
    232761, 82945, 194332, 209660, 88611, 229756, 163627, 232783, 232791, 198155, 150755, 80564,
    224921, 15045, 21531, 211789, 228649, 15167, 229669, 209766, 21582, 198457, 232806, 192950]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [124856, 63795, 27945, 72660, 50339, 298, 28901, 197577, 392, 44636, 193573, 59873, 170017,
    134421, 7688, 179848, 150474, 159569, 22440, 50433, 29471, 41329, 174494, 173984, 112368,
    34350, 42028, 87439, 138095, 2304, 168050, 11332, 126877, 25439, 84508, 25378, 120860, 40313,
    64278, 29192, 81709, 1502, 77158, 180547, 45840, 46106, 140377, 74193, 19946, 19956, 73555,
    114486, 98311, 194598, 192578, 2338, 174563, 35476, 197993, 81988, 66562, 106086, 40138,
    122028, 204141, 118561, 198561, 39383, 193416, 186466, 100927]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [44201, 63795, 184, 27945, 72660, 428, 28901, 59335, 197577, 59873, 146802, 29471, 108768,
    81406, 90672, 150474, 87750, 66359, 173984, 7208, 28683, 87439, 19709, 192588, 168050, 88140,
    41329, 8259, 40313, 91652, 97551, 9011, 157223, 1502, 46466, 31708, 53596, 74197, 114486,
    194598, 192431, 9468, 23110, 196892, 197993, 82014, 148063, 232817, 204272, 153436, 178826,
    112990, 232834]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [124856, 63795, 184, 27945, 298, 197577, 392, 173984, 120586, 50433, 90672, 159569, 174494,
    120860, 108768, 87439, 41373, 138095, 23359, 2304, 192588, 126877, 22440, 25439, 8259, 25378,
    40313, 112368, 81709, 157223, 77158, 92151, 45441, 53596, 74197, 19946, 98311, 2338, 192431,
    99031, 136667, 77392, 200912, 170810, 204141, 228265, 118561, 88452, 39383, 169160, 144201,
    186466, 100927, 230140, 94730, 57170]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [124856, 63795, 184, 72660, 428, 28901, 298, 77133, 197577, 59335, 44636, 59873, 146802, 108768,
    150474, 87750, 41337, 18905, 174494, 173984, 112368, 7208, 28683, 87439, 155777, 76956,
    192588, 168050, 88140, 173944, 25439, 8259, 25378, 34350, 7688, 42028, 17550, 1828, 157223,
    120918, 1502, 31708, 46106, 53596, 74197, 114486, 98311, 194598, 174563, 9468, 71528, 197993,
    26795, 196960, 66562, 190328, 106084, 40138, 207036, 232817, 39383, 90330, 204272, 112990,
    75590, 100927, 232856, 232834]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [30843, 16839, 16873, 44143, 187300, 6835, 196874, 24029, 184, 77907, 251, 44201, 126889,
    168395, 28501, 117529, 167214, 22602, 124833, 27945, 40228, 34038, 172724, 7593, 33669,
    146790, 59962, 8241, 44270, 128748, 81406, 65972, 197537, 8123, 30914, 68373, 627, 34075,
    197579, 150474, 184730, 187765, 120722, 424, 188780, 169341, 68432, 25595, 179231, 193554,
    146802, 120705, 25293, 108849, 136748, 76939, 17608, 59335, 61271, 31514, 40313, 78808, 87673,
    203132, 87439, 50433, 8259, 32076, 42378, 97551, 18051, 178341, 25931, 7765, 45119, 44910,
    45010, 102177, 91652, 29474, 200900, 17963, 96033, 7177, 81429, 61290, 7208, 1294, 28683,
    192237, 25965, 145631, 43587, 169041, 188328, 136830, 99465, 99371, 107756, 185091, 109225,
    198211, 147585, 147804, 183037, 31496, 1054, 84601, 81483, 86342, 34548, 89877, 184455, 9011,
    201130, 81756, 184874, 87750, 229703, 18988, 115330, 120935, 201141, 180471, 204042, 147575,
    187826, 217122, 46466, 66359, 66772, 127848, 84677, 189268, 80892, 52541, 127606, 197444,
    51857, 173785, 54427, 168050, 173082, 196892, 168064, 52919, 53977, 85010, 11407, 109030,
    121523, 34900, 90082, 3641, 232868, 112433, 96930, 147855, 142337, 50965, 18247, 25536, 96414,
    225668, 77139, 1828, 77013, 210726, 108948, 134241, 31708, 134266, 129439, 51770, 232889,
    23390, 134507, 81537, 170466, 19242, 125641, 141901, 46781, 74197, 232904, 137620, 53653,
    192588, 11046, 26662, 2341, 81238, 201768, 93213, 96320, 92695, 114547, 64510, 150953, 47047,
    121980, 86572, 196947, 128804, 23110, 190102, 197617, 168733, 109419, 18657, 190328, 69344,
    88157, 3606, 86114, 170641, 66610, 3662, 20461, 35246, 134852, 141286, 24821, 141119, 92547,
    77493, 228851, 222701, 229888, 88524, 221532, 55264, 23621, 90330, 229748, 197837, 194518,
    126160, 28828, 90462, 30314, 232923, 195877, 83562, 188262, 182693, 230840, 150745, 197190,
    232930, 15045, 219883, 6165, 123717, 97735, 232957, 215805, 229668, 208268, 21582, 232961,
    197212, 232834, 94978, 132907, 198473, 198693, 197292, 230236, 128474, 230959, 172317, 205304,
    155032, 133391, 186908, 205938, 162675, 199877, 186986, 95413, 114121, 31166, 16222, 37959,
    203777, 198290, 230295, 187013, 232987, 16368, 173584, 201531, 192031, 166862, 209109, 179411,
    90597, 90629, 159977, 59025]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [167723, 33637, 63795, 282, 59185, 72660, 64995, 22647, 876, 72402, 207344, 197520, 207017,
    18336, 59521, 41061, 8074, 77133, 120806, 200631, 209182, 80689, 41337, 66279, 1316, 30967,
    84479, 7499, 670, 197497, 51479, 60268, 90707, 59829, 1148, 90672, 141760, 7820, 42185,
    170259, 78410, 115464, 155817, 65240, 167337, 8938, 92306, 179440, 101075, 109255, 66904,
    77389, 182440, 109383, 11364, 53119, 232994, 207036, 228212, 205809, 205824, 232817, 209660,
    204259, 204272, 224921, 229354, 209766, 191920, 173913, 192032]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [70276, 44102, 6815, 184556, 24997, 167692, 97475, 25143, 67971, 25053, 72660, 17183, 63795,
    81387, 84636, 17816, 98974, 164061, 7430, 40620, 7463, 30967, 119918, 16880, 45218, 108768,
    1324, 1341, 77133, 184843, 223829, 221021, 8938, 73372, 96474, 61135, 147754, 115540, 157328,
    52941, 79074, 67090, 18859, 109186, 190568, 130993, 210294, 49694, 233009]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [44102, 6815, 97475, 25053, 184556, 16913, 282, 167692, 137413, 25143, 67971, 65831, 59157,
    102115, 17183, 6920, 81387, 44582, 63795, 170091, 7430, 189817, 40620, 64010, 7463, 30967,
    7676, 125677, 157328, 51479, 38623, 28611, 45218, 108768, 1324, 102161, 184940, 119551,
    223829, 1912, 66191, 221021, 8938, 73372, 136753, 96474, 19307, 79648, 147754, 54404, 3828,
    109383, 119918, 79074, 98503, 154020, 226952, 113704, 135662, 49694]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [70276, 167723, 44100, 184556, 16913, 67971, 59185, 72660, 25143, 17183, 81387, 72402, 156566,
    97475, 25184, 84636, 164061, 25053, 98974, 30967, 119918, 17272, 90707, 59829, 77133, 184940,
    170259, 120918, 1502, 80907, 179440, 182440, 232994, 205824, 209660, 49694, 233009, 233035,
    105442, 83904]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [30843, 179080, 16839, 44143, 63795, 33971, 59185, 77907, 24029, 163982, 6920, 255, 282, 27945,
    168395, 344, 33637, 117529, 64995, 167214, 29471, 59157, 50433, 80689, 34038, 33998, 107661,
    59280, 102115, 229767, 34051, 670, 150478, 81406, 44582, 8241, 65831, 189091, 90672, 170091,
    68446, 31514, 189817, 467, 105812, 87673, 34075, 73014, 188751, 108857, 61271, 44902, 32076,
    1239, 97551, 134171, 184728, 98765, 40451, 59997, 22944, 108768, 1316, 192237, 136748, 17608,
    8259, 7765, 40313, 18336, 96414, 71145, 140439, 42038, 96033, 45119, 7177, 86494, 145631,
    136667, 11881, 30102, 18657, 121523, 51479, 45159, 78808, 64186, 229703, 115330, 201141,
    217373, 46466, 174642, 163112, 52125, 107756, 232889, 23390, 167337, 8938, 197444, 206464,
    198329, 53596, 9381, 138157, 77309, 192588, 120009, 96328, 86734, 52783, 228167, 109308,
    196892, 3828, 190102, 197617, 150572, 193719, 61935, 81431, 29527, 61290, 45064, 60782,
    184940, 29239, 203759, 2203, 52078, 73199, 92151, 164920, 98006, 106032, 45950, 96286, 160258,
    60517, 51622, 46781, 74197, 60565, 52197, 137620, 77312, 115005, 109255, 9445, 52673, 165016,
    46898, 192431, 77389, 74247, 99031, 11207, 216907, 200912, 52834, 173082, 114331, 109383,
    230395, 35070, 74013, 29275, 82014, 20292, 30130, 87963, 61952, 93310, 19426, 102905, 218395,
    54219, 11689, 2564, 3641, 39972, 232868, 115801, 170810, 12282, 114630, 219262, 228230,
    197747, 148085, 109825, 192735, 222701, 229892, 169160, 181257, 186358, 62903, 232775, 139473,
    21531, 229354, 219890, 215805, 21582, 232975, 94730, 99161, 94978, 6625, 198473, 178109,
    196646, 172408, 16098, 31166, 198290, 230295, 191920, 58359, 38098, 58423, 112269, 38419,
    146782, 198543, 84273, 162244, 84308]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [3, 167723, 72378, 16821, 114, 126877, 59297, 44125, 17224, 193203, 89672, 135899, 6979, 22440,
    59335, 392, 128748, 197577, 188726, 86130, 445, 65972, 66074, 1276, 1148, 159569, 120722,
    127773, 204046, 193590, 60268, 120806, 141760, 173694, 77158, 155817, 65240, 61683, 200867,
    86177, 25378, 7463, 120860, 41373, 192297, 134266, 138343, 129439, 18583, 1772, 9366, 2338,
    3186, 66904, 136652, 160096, 195169, 31034, 53119, 109618, 228212, 228265, 205824, 118561,
    224027, 195714, 209660, 150623, 163627, 144201, 104325, 228567, 15045, 199541, 221170, 228649,
    155200, 43278]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [44102, 187300, 6835, 114, 126889, 167692, 44201, 67971, 44125, 40853, 17224, 78666, 68373,
    64010, 128748, 8123, 172724, 22602, 59335, 203132, 25595, 87439, 179231, 184556, 120322,
    17183, 18236, 184, 68840, 45010, 197579, 25293, 146802, 230370, 178341, 25931, 102161, 76939,
    108948, 174314, 127848, 52541, 184793, 125677, 9468, 147804, 26230, 160096, 97954, 96930,
    45000, 38623, 91652, 7208, 28683, 120898, 119551, 204042, 68464, 136830, 217122, 99465, 66359,
    134266, 125264, 129439, 24634, 51770, 66191, 84677, 23406, 147585, 73372, 125641, 96466,
    151757, 196943, 64469, 46822, 20121, 26662, 147754, 193706, 114547, 54427, 121980, 112513,
    3606, 3662, 112433, 91369, 227991, 14661, 188262, 98503, 15045, 101434, 155200, 232957,
    154020, 132907, 186908, 162675, 199877, 186986, 197373, 16188, 159977, 87331, 202977, 230653]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [16821, 187300, 114, 167694, 44125, 106, 17224, 188726, 7083, 89672, 445, 40853, 124842, 22440,
    17272, 78666, 392, 187740, 6979, 18236, 22602, 59335, 140242, 102084, 68840, 28082, 120322,
    17183, 1334, 194027, 64010, 38623, 197579, 159569, 193554, 24179, 187765, 65165, 146802,
    60134, 86177, 25378, 86473, 91652, 28683, 41373, 230370, 24358, 66359, 127850, 97951, 73372,
    125641, 160096, 109419, 11390, 31034, 115664, 162369, 86130, 200867, 45000, 45010, 45218,
    118429, 9049, 162961, 136573, 119551, 192297, 31708, 18583, 221021, 147585, 9366, 64469,
    134377, 46822, 20121, 3254, 23110, 68153, 26962, 77485, 187971, 230431, 228212, 224027,
    198665, 188051, 195714, 190563, 144201, 144222, 14661, 230543, 101434, 221170, 57106, 43278,
    63360, 132907, 186908, 144933, 155065, 133414, 203809, 215732, 22067, 87331]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [167723, 187300, 16821, 6835, 44201, 44125, 135899, 28501, 72402, 126889, 184, 188726, 445,
    30914, 65972, 193554, 876, 59335, 128748, 197577, 66074, 33712, 146790, 120722, 207017, 60171,
    187765, 29474, 1148, 7499, 87439, 173694, 207344, 146802, 200900, 31496, 136724, 91652, 1276,
    120806, 141760, 200631, 28683, 179231, 76939, 127773, 204046, 66359, 52541, 26662, 9468,
    147804, 7732, 28066, 200867, 50965, 66279, 193590, 60268, 25536, 7208, 184455, 81756, 87750,
    108948, 136830, 217122, 155817, 31708, 134266, 129439, 24634, 65240, 1772, 84677, 146710,
    19242, 125641, 20121, 11046, 193706, 81238, 66904, 114547, 64510, 121980, 182440, 92913,
    168733, 190328, 69344, 180000, 53119, 187894, 26867, 228212, 205809, 205824, 188051, 209660,
    204259, 90330, 229756, 178826, 188262, 197190, 233055, 14991, 224921, 15045, 229668, 232834,
    186908, 162675, 133414, 87172, 197365, 203777, 133542, 101594, 192032, 209109]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [30843, 167723, 16841, 187300, 6835, 251, 44201, 59185, 72660, 28501, 22467, 25116, 22647, 184,
    126889, 25184, 30914, 168395, 173944, 124833, 167214, 72402, 59335, 22743, 34038, 80689,
    41061, 146790, 40968, 207344, 876, 156566, 128748, 43410, 65972, 627, 8074, 59569, 120722,
    146802, 187765, 428, 670, 197577, 59525, 60171, 31514, 78290, 197497, 25293, 179231, 97969,
    66074, 197520, 8259, 44910, 120806, 7499, 150474, 141760, 200631, 87439, 34548, 173694, 61271,
    41337, 66279, 7177, 18336, 7208, 59829, 17550, 59873, 42378, 78808, 87677, 90707, 7651, 29474,
    60276, 1294, 77133, 1148, 96049, 28683, 18905, 95890, 96033, 60268, 19584, 61290, 1276, 86342,
    25931, 25955, 18965, 81756, 19657, 170259, 229703, 109208, 120918, 136830, 46466, 203968,
    150549, 19183, 1772, 220596, 232889, 84677, 81531, 60517, 183538, 80892, 154652, 19242,
    179440, 179232, 136753, 192588, 54427, 86737, 97674, 23110, 182440, 168064, 109383, 190102,
    163420, 197993, 96841, 180133, 11364, 197778, 90044, 159142, 88140, 34900, 50965, 59997,
    18247, 1054, 25536, 81483, 98132, 225668, 145631, 201130, 77013, 87750, 78410, 18988, 115330,
    115464, 9663, 157223, 76956, 204046, 213224, 187826, 217122, 155817, 66772, 31708, 134266,
    98004, 180941, 65240, 52125, 107756, 146703, 23390, 45476, 134507, 81537, 91358, 189268,
    127606, 19261, 101075, 46781, 53596, 74197, 10955, 20046, 233063, 194598, 120009, 193706,
    81238, 189246, 3186, 66904, 77389, 61164, 114555, 64510, 168050, 121961, 86572, 136128, 71528,
    196892, 30102, 197617, 196960, 168733, 190328, 69344, 18682, 169918, 121523, 53119, 187890,
    232994, 207036, 228212, 205824, 36079, 232817, 90225, 193830, 233086, 209660, 4612, 88611,
    55264, 204259, 23621, 136156, 90330, 204272, 229756, 197837, 130837, 153436, 111258, 178826,
    232783, 151661, 112990, 75590, 194458, 100008, 219883, 123696, 209766, 114957, 21574, 232806,
    132620, 209050, 77800, 233093, 76227, 233035, 133414, 87172, 147276, 95413, 203777, 233108,
    232987, 105476, 58170, 233135, 233144, 206805, 173913, 192032, 209109, 16501]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [3, 72378, 298, 28901, 44443, 44125, 44636, 33637, 162738, 150448, 188726, 135899, 193203,
    97838, 72679, 42028, 66359, 43434, 7765, 7688, 136062, 155777, 194465, 24619, 189957, 71214,
    193036, 95880, 45043, 7198, 25908, 45277, 84479, 86316, 100782, 102398, 151202, 175148, 77309,
    53881, 11305, 26795, 106084, 180000, 165234, 194332, 225865, 132069, 100927, 232856]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [70276, 44100, 25143, 44143, 197537, 16913, 81406, 164061, 136748, 172724, 184728, 27945, 84601,
    45119, 28611, 102177, 91652, 30967, 7676, 120705, 43587, 69153, 201141, 203763, 198211, 80907,
    92306, 96474, 2341, 201768, 92695, 113425, 202041, 206527, 77493, 222701, 88524, 49694,
    186908, 205938, 233009, 191881, 126580, 198290]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [44100, 44143, 44125, 98765, 135899, 27945, 172724, 184728, 22944, 136062, 155777, 192237,
    136748, 136724, 81406, 72679, 66359, 175148, 113425, 163982, 95880, 7765, 31496, 91652, 97551,
    120705, 18051, 25908, 43587, 201141, 8510, 1686, 134241, 24634, 167337, 138157, 77309, 11046,
    2341, 201768, 52783, 52919, 77493, 229892, 165234, 232761, 194332, 132069, 188262, 21531,
    186908, 37959, 133542, 191920]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [70276, 44100, 193203, 197537, 44443, 167787, 28901, 162738, 135899, 233159, 172724, 146923,
    164607, 11305, 193036, 107673, 84508, 44959, 136724, 30967, 129315, 120705, 196910, 43587,
    119540, 86316, 194465, 146710, 78034, 203763, 80907, 92306, 96474, 92695, 113425, 24695,
    53881, 29714, 92854, 52919, 206527, 12663, 194332, 233173, 83726, 186908, 233009, 174894,
    186986, 180504, 173896]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,7,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,5,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,7,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,5,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (1,0,3) (4,3,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,3,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,1,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,3,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,1,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (1,0,3) (4,1,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,7,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,5,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,7,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,5,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (1,0,3) (4,3,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,3,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,1,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,3,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,1,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (1,0,3) (4,1,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (1,0,3) (2,1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-1,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-3,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-1,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-3,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (1,0,3) (4,-1,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-5,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-7,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-5,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-7,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (1,0,3) (4,-3,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-1,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-3,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-1,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-3,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (1,0,3) (4,-1,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-5,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-7,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-5,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-7,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (1,0,3) (4,-3,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (1,0,3) (2,-1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,7,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,5,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,7,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,5,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (1,0,3) (4,3,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,3,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,1,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,3,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,1,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (1,0,3) (4,1,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,7,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,5,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,7,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,5,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (1,0,3) (4,3,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,3,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,1,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,3,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,1,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (1,0,3) (4,1,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (1,0,3) (2,1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-1,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-3,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-1,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-3,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (1,0,3) (4,-1,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-5,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-7,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-5,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-7,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (1,0,3) (4,-3,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-1,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-3,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-1,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-3,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (1,0,3) (4,-1,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-5,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-7,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-5,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (1,0,3) (8,-7,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (1,0,3) (4,-3,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (1,0,3) (2,-1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,0,0) (0,1,1) R02.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (1,0,3) (1,0,0) (0,1,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo2.R02.PosX
