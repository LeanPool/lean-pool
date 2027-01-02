/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R02Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R02.NegZ
/-- Packed bitset 0 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask0 : Nat := sunMask% [
  "ffffff06f4ff0419fff690ff5f54ffffffff9f14ffffffff2410ffccdfffffffff8dfaff8c98ff8f9aff0c",
  "10ff2610ff1d11ff26f2ff3513ff267g10/511ff4456ff44g10/8adcff88d9ff99fbffdfdcffffffff99dc",
  "ff8cd8ffb8d8g14/9fd8ff9fd9ffffdaff88f8ffa8dffff9d9ffaafaffd9dfff8fdg10/dd9ff8cdbg14/47",
  "d4ffe5ddff45f4ff5fdfffffffffd5d5ff45dcff65d4ffddddg11/cffcddcffeffeff6fffff6dd4ff57d5f",
  "fffffff55ffffcddg10/5d5ff45d6ff45dfffffffffa234ff201bffffffff3ff8fffffffff55cff3519ff3",
  "113ffa899ffffffffaa98ffa898ffffffffb999ff2090ff3111ff22f6ff3113ff301g10/7f3ff2f12ffaf9",
  "fffffffff223fff223fff23ffff3f3g15/263fff623fffafbfffffffffaaffffaaffffafbfff6a3fff323f",
  "ffffffffe6ffff333fff23bg10/73fff373fff2f3fffffffff4fbfff5f19ff4f90ffdf98ffffffffdf14ff",
  "4f18ff7f11g14/cf9affcf98ffcffeff4f54ff6f90ffdf99ff6ff2ff5f13ff4f1g11/11ff4f16g15/21cff",
  "0019fff090ff1f92g14/445cfff4dg15/c998ff8898ff8f9afff850fff010ffffffff2ff2ff999bff001g1",
  "5/061fff081g21/0090ff1f12ffffffff9914ff8f1fff2ff1ff8898ffffffff889affffffffdf9bff0810f",
  "ff898ff9d99ffaafaff1313ff001g10/519ff0452ff805fffffffff7f36ff723fff72bfff7f32fffffffff",
  "377ffffffff7676fffabafffffffffabffffbbaffffbafffa3ffff232ff77f7ff72fafffffffffa3g10/73",
  "3fffebg15/421ffff51fff409fff5f1g15/445fff601fffc8g10/ccffffea9fffcf9fff591fff623ffff99",
  "fff6ffffff99fff401g10/51fff651fff401fffffffffe336ff6bffff7ff3fffffafffffffff777ff673af",
  "f733ffffbbag17/efffffbffffffff7f33ff733fff63f2ff7f33ff633g10/7b3ff6732ff73g10/227efff0",
  "19ff23baff1ff8ffffffffdf5cffc418ff201aff8898ffffffff8898ff8898ffffffffac98ff2038ff9119",
  "ff22faffffffff001g10/519ff041aff801g10/e54ff6e7fff4cf4g14/ddf4ff4c5cff6cf4ffccfcg14/dc",
  "dcffefffff4c5cfffc5fff5df5ffeef6ff5d57ff6c5g10/d55ff6e76ff4g11/8f9cff0019ff199fff9f10f",
  "ffffffff114ff0418fff232ff88bfffffffff9898ffccdcff9f9affa8bfff647fff5111ffeafbff111fff2",
  "2g11/511ff0416ffa23fffffffffaf36ff4019fff194ff1f1g10/555ff0418ff2a10ffccdfffffffff8998",
  "ff8f9aff8f9aff18f0fff010ff1111ff22f2ff1113ff941g10/733ff0612ff001fffffffff677fff447dff",
  "44f4ff5ff4g14/44ffff6474ffdcfcffffffffccfcffccfcfffffeffccfcff6474ff5575ff77ffff7577ff",
  "ccg11/775ff467fffccg10/0214ff0019ff10b0ff9f50ffffffff9114ff2f3aff2012ff9898ffffffff889",
  "fff8998ffaffaff4c74ff2030ff1111ff22f2ffffffff223g10/51fff441fff00g10/8afcff8efbfffffff",
  "f9ff9fffffffffbfcff9efffffaf8ff8ag10/8af8ffffffff8ffaffdaf8ffaaf8ff9bfdffaafaffdfffff8",
  "g14/9ffcefaff8bg10/2f14ff223bff809fff1f10g14/455cff3011ff889fffffffff889aff8898ffefdef",
  "f0810ff2010ff9911ff22f2ffffffff103g10/551ff0412ff001fffffffff42bcffafbbff0fd8ff1f98fff",
  "fffff919cffffdcff2098fff898ffffffff9999ff8898ff8ffaff18b8ff289fff11b9ff22faffffffff029",
  "g10/599ff54deff1f9fffffffffa754ffa119ffb1b0ffff3fffffffffb194ffe519ffa150ffa99cfffffff",
  "feddcffaf98ffaf9affedf0ffa110ffb131ffa3ffffb99bffa9bg10/511fff5f6ffa11fffffffff8614ff9",
  "f99ff0492g14/9134ff445cff2210ff9998ffffffffccfcfff998ff8f9aff0914ff2892ff11f9ff2af2ff1",
  "113ff88dg15/2c1aff0f1fffffffff6f37fff63bffc2d2ffff12g10/76ff461aff6a12ffcabfffffffffdb",
  "9bffca9affcf9aff5a92ff6232fff777ffeafaff5313ff623g11/1bff4f12fff29fffffffff2636fffffff",
  "f22b2ff7f32ffffffffb336ff6e3afff232g14/eabaffaafaffafbafffb33ff2f32ff3f33ff22f3ff3333f",
  "f223g11/33ff2632ff667fffffffff8a9cff8a9dffffffff9f98ffffffff99fcff8c98ffa898ff8c98ffff",
  "ffff8898ff88d8fffffeff8898ffa89affd99dffffffffd99bff88g12/99ffcc9aff88g10/1334ff003dff",
  "ffffff5f74ffffffff9f34ff04fcff2336ff88bcffffffff88bcff8cbcff8fbeffffffff203fff1135ff22",
  "f6ff1537ff803g10/737ffffffff803g10/6f4ff8499ffa6b2ffdf90ffffffffd594ff8498ffa590ff8c98",
  "ffffffff8e98ff9f99ff8f9aff8c91ffa49ffff791ffaff2ffd5dffff49g10/595ffffffff859fffffffff",
  "cf16ffffffff4f98ff7f50ffffffffdf14ff5f19ff7ff4ffefbfffffffffefbaffcf98ffcf9affdf99ff6f",
  "14ff5f11ffeffeff5f13ff4f1g11/1fff4ff6g14/025fff025fff44dfff1f5fffffffff915fff045fff205",
  "fff88dg15/8cdfff8fdfffffffff205fff11dfffaaffff315ffff8dg10/77fff1f5fff88dfffffffff3f3e",
  "ff76ffff33b2ff3f3fffffffffbb36ff36faff7676fffefeffffffffbabfffffffffbfbaff3f32ffbabaff",
  "3333ff32f2ff3333ff323g10/73bff7636ff333fff"]

/-- Packed bitset 1 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask1 : Nat := sunMask% [
  "ffffff06f4ff0419fff490ff5f54ffffffff9f14ffffffff2410ffccdfffffffff8cf8ff8c98ff8f9aff0c",
  "10ff2410ff1511ff26f2ff1513ff263g10/511ff4456ff04g10/8adcff88d9ff99d9ffdfdcffffffff99dc",
  "ff8cd8ffa8d8g14/8fd8ff9fd9ffffdaff88d8ffa8dffff9d9ffaafaff99dbff8fdg10/dd9ff8cdbg14/47",
  "d4ff45ddff45d4ff5fdfffffffffd5d4ff45dcff65d4ffddddg10/dcffcddcffeffeff6fffff65d4ff55d5",
  "ffffffff55ffffcddg10/5d5ff45d6ff45dfffffffff2214ff2019ffffffff3ff0fffffffff554ff3519ff",
  "3111ffa899ffffffffa898ffa898ffffffffb999ff2010ff3111ff22f2ff3113ff201g10/7f3ff2f12ffaf",
  "9fffffffff223fff223fff22bfff3f3g15/263fff223fffafbfffffffffaabfffaabfffafbfff2a3fff223",
  "fffffffff66ffff333fff223g10/73fff373fff2f3fffffffff4f1fff5f19ff4f90ffdf98ffffffffdf14f",
  "f4f18ff7f11g14/cf98ffcf98ffcfdeff4f54ff6f10ffdf99ff6ff2ff5f13ff4f1g11/11ff4f12g15/214f",
  "f0019fff090ff1f10g14/445cfff45g15/8898ff8898ff8f9afff810fff010ffffffff2ff2ff999bff001g",
  "15/041fff001g21/0090ff1f10ffffffff9114ff0f1fff2ff1ff8898ffffffff8898ffffffff9f9bff0810",
  "fff898ff9999ffaafaff1113ff001g10/511ff0412ff001fffffffff7f36ff723bff72bfff7f32ffffffff",
  "f337ffffffff7676fffabafffffffffabffffabaffffbaff7a3ffff232ff7777ff72f2fffffffff23g10/7",
  "33fffebg15/421ffff11fff409fff5f1g15/445fff601fffc8g10/ccdfffc89fffcf9fff591fff623fffd9",
  "9fff6ffffff99fff401g10/51fff441fff401fffffffff6336ff63fbff7ff3fffffafffffffff777ff673a",
  "ff633fffebbag17/effffbbffffffff7f33ff733fff63f2ff7f33ff633g10/733ff6732ff73g10/223efff",
  "019ff22baff1ff8ffffffffdf5cff0418ff2018ff8898ffffffff8898ff8898ffffffff8898ff2018ff111",
  "9ff22faffffffff001g10/519ff041aff001g10/e54ff6e7fff4cd4g14/ddf4ff4c5cff6cf4ffccdcg14/c",
  "cdcffefffff4c54fffc5fff5df5ff6ef6ff5d57ff4c5g10/d55ff6e76ff4g11/8f9cff0019ff119fff1f10",
  "fffffffff114ff0418fff232ff889fffffffff8898ffccdcff8f9aff889fff645fff1111ffaafbff111fff",
  "22g11/511ff0412ff223fffffffff2f36ff0019fff090ff1f1g10/555ff0418ff2010ffccdfffffffff889",
  "8ff8f98ff8f9aff08f0fff010ff1111ff22f2ff1113ff001g10/733ff0412ff001fffffffff667fff447df",
  "f44f4ff5ff4g14/447fff6474ffccfcffffffffccfcffccfcfffffeff4c74ff6474ff5575ff77ffff5577f",
  "fccg11/575ff447fffccg10/0214ff0019ff0090ff1f10ffffffff9114ff2f3aff2010ff8898ffffffff88",
  "9fff8898ff8ffaff4c54ff2010ff1111ff22f2ffffffff223g10/51fff041fff00g10/8afcff8af9ffffff",
  "ff9ff9fffffffffbfcff8efffffaf8ff8ag10/8af8ffffffff8ffaff8af8ffaaf8ff9bf9ffaafaffdfffff",
  "8g14/9ff8efaff8ag10/0f14ff223bff009fff1f10g14/445cff2011ff889fffffffff8898ff8898ffcfde",
  "ff0810ff2010ff1111ff22f2ffffffff001g10/511ff0412ff001fffffffff029cffafbbff0f98ff1f98ff",
  "ffffff919cffffdcff2098fff898ffffffff9999ff8898ff8ffaff0898ff209fff1199ff22faffffffff00",
  "9g10/599ff44deff1f9fffffffffa314ffa119ffa190ffff1fffffffffb114ffa519ffa110ffa998ffffff",
  "ffeddcffaf98ffaf9affa9f0ffa110ffb111ffa3ffffb99bffa99g10/511fff5f6ffa11fffffffff0214ff",
  "8f99ff0090g14/9114ff445cff2010ff8898ffffffffccfcfff898ff8f9aff0810ff2010ff11f1ff22f2ff",
  "1113ff889g15/0412ff0f1fffffffff6f36fff23bff4292ff5f12fffffffff776ff461aff6212ffca9ffff",
  "fffffca9bffca9affcf9aff4a12ff6232fff757ffeafaff5313ff623g11/13ff4f12fff21fffffffff2236",
  "ffffffff22b2ff3f32ffffffffb336ff263afff232g14/aabaffaafaffafbafffb33ff2f32ff3f33ff22f3",
  "ff3333ff223g11/33ff2632ff667fffffffff8a9cff8899ffffffff9f98ffffffff99fcff8c98ffa898ff8",
  "898ffffffff8898ff8898fffffaff8898ffa898ff9999ffffffff999bff88g12/99ff8c9aff88g10/0234f",
  "f003dffffffff1f34ffffffff9f34ff04fcff2236ff88bcffffffff88bcff88bcff8fbeffffffff203fff1",
  "135ff22f6ff1137ff003g10/737ffffffff003g10/6f4ff8499ffa6b2ff9f90ffffffff9594ff8498ffa49",
  "0ff8c98ffffffff8c98ff8f99ff8f9aff8c91ffa49ffff591ffaff2ffd5dffff49g10/591ffffffff849ff",
  "fffffff4f14ffffffff4f90ff5f10ffffffffdf14ff5f19ff6ff4ffefbfffffffffefbaffcf98ffcf9affc",
  "f99ff6f10ff5f11ffeffaff5f13ff4f1g11/1fff4ff6g14/025fff005fff44dfff1f5fffffffff915fff04",
  "5fff205fff88dg15/88dfff8fdfffffffff205fff115fffaaffff115ffff8dg10/77fff0f5fff88dffffff",
  "fff3f36ff76ffff32b2ff3f3fffffffffb336ff36faff7676fffefeffffffffbabfffffffffbfbaff3a32f",
  "fbabaff3333ff32f2ff3333ff323g10/733ff3632ff333fff"]

/-- Packed bitset 2 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask2 : Nat := sunMask% [
  "g156/cg14/cffffffffbffffffff9ffffddg14/9fd9ff9fd9ffffffffdff9ffag44/bg27/7g23/dfcg29/d",
  "g14/eg65/eg25/dfffffbfffff5g17/dfffef9g11/9fffeg17/bf3g23/3g21/e2fffff7ffffff7g22/7g22",
  "/eeg11/a3g23/3g16/7ffffff3g29/ddfffffeg10/d5ffffbfffff55g16/9g12/effff54fffff5g16/3g18",
  "/7g26/93fffff4dfffffbg22/5g17/ddffff99fff9ffffff95g21/bg23/bg32/dffff32ffffffffbfdffff",
  "fbg21/dfdfffffffffdffbffffd0fffffcg14/bf37g17/dffef77g21/3fffff7ffffff3g10/7f7g27/bfff",
  "ffbfffffffefffb3ffffffag124/dg240/8ffffffffdg35/8ff9g11/cffeff8g38/bg29/cg65/dfdg42/7f",
  "fff76g35/4g11/dfffffbfffff7g29/bg47/5fffff6g170/cdfdfffff4g15/dfffffdfdg14/ddffffcffff",
  "ffffeffdefdg22/7g18/5fffffffffeg17/3g13/2g17/afff777g20/effbffeffaffff76fffff3g40/7g21",
  "/eeg52/bffbffffffffbffafffffaffbffbg41/bg20/e6ffffe6ffffff3g45/aaffffeffffffa3g45/ef3g",
  "27/efdfffffbcg38/d99dffffffffcffefff8bcg41/dfffffeg27/5g17/5dffffdfffff55g21/eg12/dfff",
  "feg36/5g11/7g16/dfffffdfdg16/7fdfffefeffff77g14/dffdffffddffcfffffff54ffeff6g15/777g20",
  "/eg29/eefffffff6g11/7fffefag20/dbffffcafbffeffaffdaf2ffeff2g17/7g50/e7ffffff7g10/7g11/",
  "77g21/efffffefffffff7g22/77g334/6ffffe6fffffff0ffffffffd7f5fffffffff7f5g14/9ff9ff9ff9f",
  "f9ffaffffffffeg18/7g17/7fdg32/efdg23/b9fffff5g20/efffffeffeffff99ffeff4g16/37g23/6g26/",
  "eddfffff7fffffffffbddg10/d5g21/ecdg59/7g28/7g16/bfb7fffffffff7f7g26/bfffffff37g20/b737",
  "g15/7g11/7ffff"]

/-- Packed bitset 3 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask3 : Nat := sunMask% [
  "g156/cg23/bg13/ddg14/dfddffffd9ffffffffdffbffeg98/eg136/dg11/dg17/dfffff9g11/9g23/3g46",
  "/ag12/7g46/eg12/bg23/3g53/dg29/dg30/effffd7g22/bg18/7g26/93fffff6ffffffbg40/ddffffd9g9",
  "6/3ffffffffbg29/dg11/dffbfffff3fffffdg35/dg40/7g191/dg240/dffffffffdg38/dg14/effcg68/c",
  "g65/dg44/7g41/5g101/5g176/effffffff5g38/dg14/eg28/7g18/5fffffffffeg17/7g64/efffffff7g6",
  "9/eg56/bg11/bfffffbg69/6fffff6ffffff3g58/b3g75/efdfffffbg51/cffffff9bg76/5g23/dfffffdd",
  "g34/dffffeg36/5g11/7g16/dfffffdg18/7fffffffeg29/dffcfffffffd7ffeffeg17/7g50/eeg46/dbff",
  "fffag10/dbffffeg71/e7ffffff7g10/7g40/efffffff7g22/77g390/dg94/dg65/9bfffffcg16/77g50/e",
  "ddfffff7g11/dg10/dg23/cdg213/"]

/-- Packed bitset 4 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask4 : Nat := sunMask% [
  "g156/eg23/bffffffff9g22/ddffffd9ffffffffdffbg131/dg106/dg29/dfffff9g11/9g23/3g45/e2fff",
  "ff7g53/eg12/bg23/3g16/7g36/ddg46/dg17/d6g22/3g18/7g26/b3fffff4dfffffbg40/ddffff99g10/9",
  "5g78/dfffffbffffffffbfdg29/dfffffffffdffbffffd7g41/dg53/7g46/bg131/dg240/dffffffffdg38",
  "/dg11/eg74/cg65/dfdg84/5g101/5g176/effffffff5g39/dg13/efffeg24/7g18/5fffffffffeg17/7g1",
  "3/3g17/ag29/bffeffaffff76g137/bg224/efdfffffbdg50/cffefff8beg41/dg33/dg23/dg83/dg11/7g",
  "22/dg18/7g40/dfffffff5g22/77g51/eeg23/eg29/ag10/dag76/efffffff7g10/7g40/efffffff7g22/7",
  "7g334/6g23/7f7g29/dg11/bg45/7g34/eg59/efffffffbbg22/77g50/edg16/bddg34/cdg213/"]

/-- Packed bitset 5 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask5 : Nat := sunMask% [
  "g156/cg37/ddg14/9fd9ffffd9ffffffffdffbffag72/7g23/dg46/eg91/dg11/dg17/dfffff9g11/9g23/",
  "3g46/eg12/7g46/eg11/bbg23/3g53/dffffffeg22/dg35/d7fffff7g16/bg52/eg29/dg23/ddg96/2ffff",
  "ffffbg29/dg20/3fffffdg35/dg40/3g59/7ffffffag365/9ffffffffdg35/8ff9g14/eff8g68/cg65/dg4",
  "4/7g41/4g101/5g176/cdfffffff4g21/dfdg14/dfffffcg56/5fffffffffeg76/eg13/7g69/eg53/bffbg",
  "17/bffbffbg69/6ffffffbg46/ag11/bbg75/efdfffffbg39/d99g16/9bg76/dg17/7dffffdfffffddg34/",
  "dg41/5g28/dfffffdfdg16/7fffffeg31/dg10/d7ffeff6g17/7g50/eeg23/eg22/dbffffcafbffffffffd",
  "bf3ffeg79/7g10/7g34/eg13/7g22/77g339/effffffffcffffffffdg14/dg14/dffdffdffdg14/eg38/dg",
  "34/dg23/bffffffdg34/9bfffff5g16/77g70/dg10/dg22/ecdg88/7g16/bfbg47/b7g21/7bg33/"]

/-- Packed bitset 6 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask6 : Nat := sunMask% [
  "g156/cg14/cg38/9fd9ffffd9g11/9g131/dg80/eg25/dfffffbg23/dfffef9g11/9g23/7g45/eag59/eg1",
  "2/3g23/3g60/eg10/ddg46/54fffff5g16/3g18/7g26/9bfffffcffffffbg40/dfffff99g96/affffffffb",
  "fdg27/dfdg17/d0fffffcg16/77g17/dg40/3g12/7g46/3g372/9ffffffffdg35/8ff9g11/cfffffcg68/c",
  "g67/dg84/5g101/5g176/effffffff4g38/dfffffcg12/eg24/7g18/5fffffffffeg17/bg58/eg13/7g69/",
  "eeg52/bffbg17/eg218/efdfffffbg58/8bg76/dg23/dg28/eg54/dg28/dfffffdg18/7fdfffeg31/dg10/",
  "54fffff6g15/777g50/eefffffff6g11/7fffeg22/dbffffcafbfffffffffbf3fffff6g68/e7ffffff7g10",
  "/7g34/eg13/7g22/77g348/3g11/7g35/9g53/dg58/bg41/b9fffffdg16/77g68/bddg33/ecdg88/7g16/b",
  "ff7g46/37g21/737g32/"]

/-- Packed bitset 7 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask7 : Nat := sunMask% [
  "g150/dffcff9fddffffffffdfdcffffffffbg29/bfd8ff9fd9ffffffffdffag10/d9g14/9fdg12/bg20/57",
  "f5fffffdg38/ddg13/cffeffdffffffff7g12/7f5g38/5g11/efffff2f9g23/5fffffdfffffffffbf9g11/",
  "9fffaf9g11/9fffffffffbf7fffffffff3f7fff3f1g15/3f7g21/22ffff67ffff3g18/eg10/efbg15/eeg1",
  "0/7f3g21/bf3fff2g12/7ffffbf3g23/9dffffddffff9eg10/9dfffffcg22/9g17/56g10/9g11/3fffff5g",
  "12/7ffff3g21/8afffffcffff9f9g16/edg22/dfffff99g10/9dg21/bfbfff8fbg15/bg32/dff9fdag16/d",
  "g21/affag14/5fd6ffffffff9fdfffffffff3f77ff0f5g12/9ff3f73g14/7ff7ff733ffff7ffff7f37ffff",
  "fffff777g15/bg11/bfffffbbg10/b3g12/7g16/3g33/cg11/5fdfffdfdg17/dfffffffffcg19/dg23/dg3",
  "9/5g11/e7f6ffebg41/bfeg39/77g11/37ff7g12/7f3ff7f3ag14/67fefff33fffffffff3g13/7g33/ebbb",
  "g11/ag10/7g15/7f7g10/7fbff3f3bg17/4ff6f7fff4ffdg32/cffcg26/5f5eg11/dg14/6f5g17/76g14/d",
  "ffcff3f3fff5fdfff9f51g10/17g14/ag13/dfffcfddg10/bfffffffffdf9fffffffffbfbfff2g14/1ff7f",
  "77g21/9fdfffffdg23/9g21/9fbfffffbg21/9f9fffffffffbg40/67g10/67fffffff4g15/dg10/ddfdfff",
  "fffffecffffcg11/dcg11/77fffffffff777fffcg14/5fffffffffeg10/77f7ff777ffff7ffffff72g17/a",
  "g11/efffffffffbffffeffbffffffff7f76fffffffff37bg14/6f7g15/7f7g16/efeffceg10/dffbg26/cb",
  "g10/eafag14/defeffffffffdbg16/cg20/ag158/cefcffffffffdfddff9f98g27/a9g28/abeffffffffdf",
  "b9g14/9g14/9fffffeffffdg15/afbffffdg23/ddfffffffffaf9fffffffffefffffef9g33/bfbfffafbg1",
  "0/dg11/7g16/9fddffd7g16/9775g14/db9fffffffffeffcg14/db16ffffffff97f9ffffffffb337ff8fdg",
  "15/bffaffdfdfffffffff6g12/eg23/eg10/dbg11/bffffcag10/dbg22/7fffff6g17/7g17/e6g10/effff",
  "fff7g10/77ffffeg22/eeffffeg13/7g22/77fffff7g178/7f6ffaabg12/6g10/37fffeg22/afbfffbfbg2",
  "2/777fffffffff737g15/7f7g23/5fff6ddfffefffffff7fffffffff7d7fffffdfffffffffeddg10/ddfff",
  "fddg22/d7fffffffff7g17/7g12/dfffffffffcff6ffffffff4ffdff7f70g17/9g10/bfffffffffeffeffc",
  "g11/dfbbg10/b1ffffffff7f37ffcg20/6g14/6eg10/ecffffbg11/bddg15/bbg16/ecdg21/b9dg33/7f7g",
  "33/bg71/bfbfffffffffbfbfffbfbg27/"]

/-- Packed bitset 8 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask8 : Nat := sunMask% [
  "g294/d7fdg45/dg13/dfffffdg82/dg23/5g17/9g17/dg11/9g21/bf7fffbf3g15/bg23/e2fffff7g53/eg",
  "53/7g30/bfffffddg46/dg17/56g22/3g18/7g27/bfffffcffff9fbg40/dfffff99g10/9dg21/bfffff9fb",
  "g48/dfffffbg58/d6g20/bf77ffff5g12/dffff73g17/7fff3bffff7g17/77g16/bg17/bbg10/bbg29/3g3",
  "3/dg11/dg307/7g48/eg28/7g36/7ffffffffcg65/dfdg29/dg17/76g14/dffdg14/dff5g10/7g47/bg23/",
  "bg18/5ffff7g180/5g27/dfdfffffffffdg17/eg24/7g18/5fffffffffeg11/7f7fff7g12/73g17/ag11/e",
  "g17/bg10/76g46/7g21/eg42/bg58/dg179/dffdg11/dffdfbdg27/e9g28/abeg41/dfffffeg20/efbffff",
  "dg23/dg12/9g57/bfbg10/dg30/dfffdg17/d7g18/dg27/df5g22/77fffdfdg46/eg52/dag10/dbg76/eg1",
  "8/77g47/7g22/77g184/7f7g17/7g10/7ffffeg65/777g15/7f7g23/7fff6fffffeg17/7g17/eg53/7g17/",
  "7g25/7ffffffffeffffffffbg17/9g10/bg29/bbg22/77g23/6g26/ecffffbg11/bddg16/bg17/cdg59/7g",
  "153/"]

/-- Packed bitset 9 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask9 : Nat := sunMask% [
  "g295/7fdg44/ddg28/7g53/5g59/bg17/bg35/7fffff7g17/bg24/2g10/7g29/eg29/7g29/eg12/7g37/dg",
  "23/cg41/eg41/7g27/bfffffeffffbg18/eg23/dfffffbg40/8g53/9ffbg38/affeg17/7g20/7ff7g17/9f",
  "f3ff3g17/7fff3g23/7g17/bg17/bg11/bg64/dg11/dfffffdg29/cg83/5g155/77g16/7g62/eg26/7g12/",
  "7g25/6ffffffffcg38/eg26/7g29/6g20/6g14/dg17/dff5g101/1g59/9g63/bg41/7g19/5g27/dfdfffff",
  "ffffdg41/7g19/5g41/bg17/ag29/bg38/eg53/dffbg26/dbg13/bg44/dg179/defcffffffffdffdff9ffd",
  "g27/eg29/afeg26/bg14/dg33/dg23/dg10/ag11/eg41/bfffffbg12/dg34/dg17/d7g16/dg54/7g40/7g1",
  "2/eg35/bg17/ag11/bg22/7fffff6g17/7g18/6g10/eg18/7fffffeg22/eeg41/7g185/7f7g17/7g38/aff",
  "fffbg36/7f7g15/7f7g27/efffffeg133/6g11/dfffff9g17/9g23/eg17/bg23/7g23/6g14/7eg10/ecfff",
  "fbg29/bbg17/eg94/bg83/bfffffbg29/"]

/-- Packed bitset 10 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask10 : Nat := sunMask% [
  "g156/dg14/cffffffffbg29/bfd8ff9ff9g11/ag125/cfffffdg80/eg25/dg29/dfffef9g11/9g23/7ffff",
  "f7g15/bf7g21/e2fffff7g53/eg12/3g23/3g16/7ffffff3g29/ddffffbeg10/ddg46/56g22/3g18/7g26/",
  "8afffffcffffffbg40/dfffff99g10/9g22/bfffffdfbg15/bg32/dfffffag38/effeg16/d6g20/bf77ffd",
  "f5g12/dffff77g21/3fffff7ffffff3g10/7f7g27/bfffffbbg10/b3g29/3g387/eg14/eg44/bffbg26/cg",
  "67/dg29/5g18/6g35/1g11/7g46/bg23/bg18/5ffff77g171/7fffffff4g39/dffffcg12/eg23/77fffdg1",
  "4/5fffffffffeg17/7g13/6g17/eg26/eg13/76g46/7g21/ceg52/eafag15/efeg26/dg199/bg58/abg27/",
  "dg48/dg23/dg22/efffffeg35/bfbg16/dg28/dfffffdg17/d7f5g29/dg16/57g21/777ffdfdg46/eg47/b",
  "ffffcag11/bg76/efffffff7g10/7g28/eeffffeg13/7g22/77g204/7g38/eg42/777g15/7g29/efffffeg",
  "55/dg94/72g17/9g23/eg16/bbg22/77g23/6g26/ecg16/bddg33/ecdg59/7g117/bfbfffffbg27/"]

/-- Packed bitset 11 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask11 : Nat := sunMask% [
  "g153/cg14/dffcffffffffbg29/bff8ffbffbg11/ag11/9g14/9g14/bg20/dffdg62/eg26/dg50/eg65/ag",
  "23/bg11/7fffff7g17/3g24/2fffff7ffff7g18/eg40/7g23/bfffff2g12/7ffffbg32/dfffffeg17/dg41",
  "/eg41/7g27/afffffcffffdg18/eg23/dfffffbg11/9g28/ag17/bg32/dffdffeg38/bffbg17/7ffffffff",
  "9g11/3ff7g17/9ff7ff7g17/7fff3fffff7g17/7g29/bfffffbg76/cg17/dg113/7g12/7f7fffbg83/7g13",
  "/7ff7g12/7f3fffffeg15/7g64/ebg13/ag39/7ffffbg20/6ffffffffeffdg62/7ffeg11/dg14/6g20/6g1",
  "4/dffcffffffff5fffffdff5g68/dg32/1ff7g162/7g11/7fffffff4g15/dg23/dg17/cg11/7g11/7g19/5",
  "g41/eg17/bg26/effbg21/bfbg14/eg36/efefffeg53/afag26/dbg16/cg179/dffdg11/dffdffdg57/ag1",
  "0/dffdg14/bg14/dg33/dg23/dg22/efffffeg35/bg18/dg34/d7g16/d7g31/dg15/bg10/d7f9fffffffff",
  "3g25/bg14/6g12/eg47/bffffeag11/bg22/7g23/7g17/eeg10/eg18/7fffffeg22/eeffffeg36/7g185/7",
  "f6fffeg13/6g38/afffffbg24/7f7g11/7g15/7g25/dfffefffffeg25/dg107/6g17/7g17/9g23/eg17/bg",
  "11/9g11/7g23/6g14/6eg10/ecg52/eeg22/b9g34/7g119/bfffffbg29/"]

/-- Packed bitset 12 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask12 : Nat := sunMask% [
  "g19/6g16/9f95fffffffffddg15/8fffffdd99g10/91ffb6f3ffbfbbfffffffff7g17/595fffffffff6g16",
  "/cffdffddfffffffdfffffffffbg11/dddg14/9fd9ffffd9ffffffffdff9ffa8dg16/bg46/edfdffd5g16/",
  "d5d5fffffffffdg19/dffdffdg14/efdfffdfd5g38/eg17/eg14/bg10/ddffbfbfffffdg15/afddffef9g1",
  "1/99ffaff3ffbf15ffffffffbff3g44/bg53/bg19/3fffbg17/bf3g17/bfffffffffbfbg18/dg10/bg12/5",
  "g10/ddg34/55ffffd7ffffbg11/3g17/15g27/afbfff8bfffffbg22/dg17/9f9fff8dg12/bfff89bg15/bf",
  "bg27/ebg22/2fffffff3ffffffffd9f5ffeg23/dcg16/dff1fffaffff9df9fffffffff3g17/5fdg34/bfff",
  "ff3g12/7g46/3fffff33g34/77g40/7g15/ef7fffffdg21/efbg23/dg41/bg16/bg23/7f7g52/33fffb3g1",
  "1/3g16/7f7g29/9g11/9g14/eg23/8ff9ff8ff9g11/dffeffbffdg41/ag17/eeffffccg31/dg20/dcg10/d",
  "ffdffffffffdffdg27/d5dffffffffeg24/9fffffff1fffffffff9fdg26/bafbg21/cffffd9g10/bbg19/5",
  "ffffffffbag166/c5fffffff5g14/e7fffffdfdg20/cffdg14/efffffddf5fffffffff7g19/5ffffffffee",
  "g17/bfffff2g22/af7g27/abg12/7fffbf7fffbbg58/eeg28/bg23/aafbg17/bffbbfbffbbg66/9g47/9ff",
  "fffdg11/9fffff9fffffbg41/bg21/efdfffffbg39/d99fffc89fffffffffdfbfffffbfffdfbg29/dg34/d",
  "g17/5d5fff77ffffdddg22/ddg16/77fffd75g27/5f5g26/dffbffdf9g17/b7ffe67g28/99bg10/57ffeab",
  "3ffddg11/b73g26/efbg18/bffe2fffffffbg14/eeg22/dbfbffdbfbffffffffdff3ffe2f3fffff7g70/3g",
  "10/3bfffee3g21/eeffffag13/3fffffffffbg11/b33g17/bg186/dffffffffdffdg26/cefffffeg16/ecf",
  "fffddfdg59/9ffeffffffff1ffffffffdfddg10/ddg14/cfdfffdfddg10/d5ffefdfffffdg29/ddfffffff",
  "fag25/dg17/bfffff3g23/bbg16/99ffff17ffff99g56/dg23/99dfffef7ffffdg22/ccdg21/99dg58/eff",
  "fff3ffffffbfffffffffbbb7ffb7g22/bg19/33ffbafbffbf33fffffffff737g16/3g15/"]

/-- Packed bitset 13 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask13 : Nat := sunMask% [
  "g19/eg119/eg16/cg37/ddg14/9fddffffd9g14/ag102/dg40/eg47/eg43/dfffffbfffffdg15/bfdfffff",
  "9g179/3g340/bfffffff3fffffffffbg28/dg42/bg17/dg42/3g66/bg76/7g288/bg44/affbg14/effbg44",
  "/eg23/cg152/5g101/5g176/cdfffffff5g21/dfdg20/cg56/5ffffffffeeg76/eg83/eg53/bffbg20/bff",
  "bg212/efdfffffbg39/df9fffcf9g88/dg18/dg10/ddg23/dg52/dg28/dfffffdfdg22/eg46/eff7g17/7g",
  "26/eg23/eafffffffbg38/dbfbffdbfbg94/7g16/eg28/eg37/7g339/effffffffdffffffffdg14/dg14/d",
  "fffffdffdg14/eg38/dffffffffeg25/dg47/bbg23/7g62/dg23/9bdg10/dg22/ecdg88/bg16/bfbg71/b7",
  "g32/"]

/-- Packed bitset 14 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask14 : Nat := sunMask% [
  "g19/7g46/dg60/5g11/6g16/cg14/dg38/9fd9ffffd9ffffffffdff9g131/dg62/eg17/eg25/dfffffbg23",
  "/dfffef9g11/9g21/bg47/bg73/3g21/bf3g59/bg12/5g46/55fffff7g16/3g18/7g27/efffffcg47/dfff",
  "ffddg96/bffffffffdff5g26/dg17/dff1g41/dg40/3g12/7g46/3ffffffbg365/9g44/8ff9g11/dfffffb",
  "g44/eg23/cg65/dg44/dg41/5g11/dg68/bg20/5g176/d5fffffff5g44/dg36/7g19/5g27/bfffff6g52/e",
  "bg12/7g69/eeg52/bbfbg23/bg136/bg75/efffffffbg45/ca9g11/bg76/dg17/5dg88/5g28/dfffffdfdg",
  "18/7fffeg30/dg11/57fffff7g16/77g50/eeg23/eg22/dbffffdbg10/dg85/7g16/eg28/eg13/7g23/7g3",
  "39/effffffff1ffffffffdffdg26/dfffffdffdg53/dffffffffeg49/bg23/bbg16/b9fffff7g86/99dg33",
  "/ccdg88/7g16/bbg71/737g32/"]

/-- Packed bitset 15 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask15 : Nat := sunMask% [
  "g156/dg24/bg28/9g23/bg18/bg49/dg20/dfdg53/dg45/eg43/dg11/dg17/dfffffdg81/bg77/bg19/3g1",
  "7/bfffffffffbg31/bg23/dg77/bg186/3fffffffffbffffeg23/dg42/bg60/3g65/bbg92/eg97/bg216/b",
  "ffaffbg17/bg44/ag133/7fffffffffeg32/5g38/bffbg59/5ffffffffbg176/5g23/dg20/dffdg53/5g56",
  "/eg29/eg83/eg29/bg23/bffbg20/bffbg124/dg95/bg39/dfdfffcf9g53/dg53/dg12/dg22/dg54/5g26/",
  "dg29/eg68/7g26/eg71/dbffffdbg198/bg318/dg11/dg10/dg11/ddg14/dfdfffdfddg16/dg45/ag74/bg",
  "22/9g63/dg23/9fdg35/dg95/bg11/bg51/bffbg16/b7g32/"]

/-- Packed bitset 16 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask16 : Nat := sunMask% [
  "g36/bg29/bg23/bg65/cg24/bg28/9g23/bg18/bg49/dg20/dfd5g29/dffdffdg16/dfffffd5g38/eg43/d",
  "g29/dfffffdg11/dg11/5g57/bg53/bg19/3g21/bf3g17/bfffffffffbg20/dg10/bg12/dg46/7dg10/bg2",
  "9/bg186/bffffffffdff5g26/dg17/dg11/dff9g70/3g12/7g46/3fffffbbg34/7g41/7g71/dg41/bg16/b",
  "g25/7g52/3ffffb3g11/3g18/7g29/9g11/9g38/9ff9ff8ff9g11/dfffffbg44/ag89/dg11/dffdg29/dg4",
  "1/1g38/bg29/dg32/5ffffffffbg176/5g44/dg23/dff5g29/5g86/eg13/7fffff7g63/eg53/abfbg20/bf",
  "fbfffbg114/9g17/9fffff9fffffbg71/bg39/dfdfffcf9fffffffffdfbfffffffffdg31/dg53/dg35/dg1",
  "7/7g63/dg61/dg11/57fffff7ffdg13/77g98/dbffffdbg10/dg103/bg21/efffffag13/bg22/bg18/bg18",
  "6/dg11/dg26/cg29/dffdg59/9g11/9g10/ddg26/cfdfffdfddg16/dfffffdg39/ag73/bbg16/bbffff37f",
  "fffbbg56/dg23/9fdg33/dfdg21/dbdg71/bg10/bg49/bg10/b3g10/b7g32/"]

/-- Packed bitset 17 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask17 : Nat := sunMask% [
  "ffffffc6f7ff8619ffffddg14/dfd6g26/8ffaff8e98fffffffffe10ffffffffbff3g14/e67g10/715ffff",
  "ffffeg12/efcffdeddffdffffffffcfffffffffbdeg26/9fd8ff9fd9ffffffffbaf8fffffffffbf9ffffff",
  "fffbg40/c7f4ffe7ddg20/d7d5g29/cffcffcffffffffeg14/5fffffffff7ffffdfdg12/dfff7ffffeg12/",
  "7ffffe75g22/7dfffff9g21/afdfffab9fffffffffbb9fffffffffbbg17/33g10/7ffffff3g21/afffffeg",
  "25/bg21/ag19/3g21/bf3fffeg13/3fffbf3fffeg19/9dffffdcffffbag10/94g46/54g11/9g10/33g16/3",
  "7fffff7g15/efcfffaf9fffefcffffbg16/edcg23/cfffadg10/af8g21/bbbfffa9g16/eg28/cfdcfffffa",
  "g16/dg21/9ffbg14/afd0ffffffff9g11/bf73ffcf5g11/5dffff76g17/7fff33g11/33fffffffff3f7g27",
  "/bfffffbbg11/3g28/b3g10/737ffffbg15/cg19/bg16/edg21/eeffffeeg35/bbfffda1g17/bfffeebg10",
  "/7f7ffebg13/afffffffff7f7ffffbag29/eg21/bg12/33ffe33g10/7b7fff73efff7g11/6ffffff59ffef",
  "fefffff9g10/defffe9ag20/9bd9ff8a98ffffffffae9cffffffffdffdg14/cf5g10/71dffbf3fffefbg12",
  "/4ffefffffcffcg14/dff4g44/effcg11/dg11/7ffeg20/6g14/cffcffffffffdfdffffff0fffffffff3be",
  "g26/babg15/aebfffffffffdbg10/bf3fffeag11/715fff676ffeebg153/e7fffffefffffffdfffff4g44/",
  "ceg10/eeg13/7fffffffff77fffceg11/775ffffffffeeg10/c6f4fff2bdffdefcfffff4g16/bg27/cbbef",
  "fffffffee74ffffffffdbfdg14/e2bg10/71ffff63ffff6g10/cefcffcefbg23/dfffeg22/8af8g15/efcf",
  "fffffff9bfdg14/cg14/dfffffbg158/c6ffffafffffeg25/dg27/8adfffffffffbag10/dg17/d2dg10/7d",
  "ffff6g17/7g18/3fffffffffbf9fffffdg21/efffffefdfffffffffeg11/bbg10/bbbg22/7ffffffbfffff",
  "ffffd7f7ffdf9bffcfdeg14/dfbeffffdeg20/effefffb9affffffffeb9effffffffdbfbfffffffffb73ff",
  "cbdg18/ag14/effffffe7fffeeffffff3g17/9g21/db9fffdb9g10/bg24/3g17/9fffff3ffffebffffffff",
  "feefeffffffffeeffffff32g11/6fffebag20/eeffffaffafffffffffb33g11/7fffffffffb33ffeag18/3",
  "bfffeg155/7f4ff8ffdg10/74g10/b4fffffdg20/8ebfff8fbcg20/9bf5ffffffffbf37fffabg10/73g22/",
  "efcffcefdffeffefffffcffffffffdfdcffffddg20/cedeffdfddg23/dg15/eg13/dffffffffeg14/6g16/",
  "70g11/4ffffb9g22/bafffffcg10/bbg11/9g10/7fffff7g18/6g14/e6g10/cedg15/9bdffffedg27/cedg",
  "21/9bg10/b3g17/77fffff7fffeeg30/bfffffffffbbf7fffffbg38/bffbffffffffbff3fffffffff333ff",
  "f33g10/73ffff777fff7bfff"]

/-- Packed bitset 18 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask18 : Nat := sunMask% [
  "g12/de5ffffffdg44/cffeffcedcfffffffffe54g28/7g10/7f5g26/dfdfffdffffffffcg38/9fd8ff9fd9",
  "g11/8g11/9g56/efdg54/cffdffcg23/5g38/eg17/ef5g23/dfffffbg23/dfffef9g11/9fffffffffbg19/",
  "3g39/afffffeg67/3g21/bf3g47/9ffffffdffffbeg11/5g46/54g22/3g18/7g27/afffffeffffffbg46/b",
  "dg10/bg30/bg48/dfffffag38/dg19/d0ffffffffbg11/bf77ffdf5g12/dg40/37g11/7g34/bg11/3g29/7",
  "g184/bg30/bg65/3g16/7g43/9g44/cff8g11/cffffffffdg17/dg14/dffffffffeg17/efffffcffdg65/c",
  "g11/dg71/1g68/dg11/bg20/5ffffffffeg176/4g44/cg12/eg13/7fffffffff7ffffdg14/5fffffffffeg",
  "17/bfffffeg52/eg12/e7g10/bg58/ceg52/aafag15/efeffffffff9bg16/dg191/eg66/ag10/dg17/dg67",
  "/dg27/efffffefdg81/dfdfffdfdg15/dfbg27/effeg15/b9effffffffdg12/b77ffdfdg41/7ffffefffff",
  "f3g17/bg21/dbffffdbg11/bg24/3g51/efffffff7g16/eg22/eeffffeg13/7g23/7g204/6g10/b7g26/ae",
  "bfffbfbeg23/7g10/37g15/7g34/effffffffcffffffffdg29/cffeffdffdg23/dg38/eg31/72g16/bg23/",
  "bag16/bbg11/bg10/7g69/9bdg33/cedg21/9bg83/bf7g56/bff7fffffffff737ffff3g22/7ffff"]

/-- Packed bitset 19 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask19 : Nat := sunMask% [
  "ffffffcff7ffc65ffffffdg44/effag15/ef2g11/3g16/7g10/715ffffffffeg12/efcffdfdg12/cffffff",
  "fffbg28/bfd8g15/afafffffffffbf9g50/dffdffeg86/dg14/dg23/eg17/ef5g23/dfffff9g23/dg17/9g",
  "29/7g17/7g21/afffffeg25/bg21/eg19/3g21/bf3fffeg13/bfffbf3g23/9fffffddffffbag10/9g47/5e",
  "g11/bg10/33g16/37g27/afffffeffffffbg16/edg40/bg23/bbfffffbg48/dfffffag16/dg41/d7ffffff",
  "ffbg11/bf73ffdf5g17/77g17/7fff77g11/77fffffffff3g29/bg18/7g29/7g33/cg37/dg21/eg71/eg12",
  "/7f7ffebg30/bg65/33g15/7b7ffffbg16/7ffffff7g12/bg38/bbfbg17/eg28/7g15/bf3fffeg14/6ffef",
  "ffffcffdg65/eg11/dg11/7ffeg20/6g14/cffcg10/dffffff5g10/bg27/bfbg27/dg31/55ffff76g159/7",
  "g19/4g57/eg13/7fffffffff77g17/75fffffffffeg10/cefcfffabffffefdfffffcg16/bg51/dffdg14/e",
  "fbg11/9fffffbg15/cefeffceg29/eg22/aafag15/efeffffffff9bg196/c6g77/ag10/dg17/dg13/dg59/",
  "dg21/eg41/bfbg45/dfdfffcg17/dfbfffffdeg20/effeg15/bbefffffffffbfbfffffffffb73g23/ag14/",
  "efffffff7ffffeffffff3g17/9g22/bg17/bg24/3g23/3ffffeg10/effeffffffffefffffff7g18/eg20/e",
  "g19/7g23/7g184/7f6g17/6g38/aebg27/dff7g10/bg16/7g25/dffceffffeg17/dfdg27/efdg69/eg14/6",
  "g16/75g16/b9g22/beg16/bbg11/9g10/7g24/6g14/eeg10/eeg16/bbfffffeg52/bbg10/bbg18/7fffff7",
  "g46/bg58/bff7fffffffff337ffff3g17/77fff7ffff"]

/-- Packed bitset 20 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask20 : Nat := sunMask% [
  "g12/dfdg21/dg29/9fffffdf99g11/9g11/bg29/dg26/dg24/bg28/9g42/bg46/efdg21/d7d5g29/dffdff",
  "dg23/5fffffffff7g23/7ffffeg17/ef5g23/dg29/dfffefdg11/dg47/7g21/bg53/bg19/3g21/bf3g17/b",
  "fffff3g23/9g11/bbg11/dg46/7dg11/bg11/bg16/3g28/ag12/bg42/dfffadg12/9g21/bbbg21/eg37/bg",
  "38/dg19/ddffffffff9g11/bf77g17/dffff77g34/73g11/7g34/bg11/3g41/77g86/eg61/bfffffbg16/b",
  "g23/7f7ffffbg52/bg12/3g16/7f7fff73g36/9g38/9bf9ff8bf9g11/dg68/eg26/dg59/dg35/7g35/1g38",
  "/beg28/dg32/5fff6f7g179/5g44/dg26/7fffffffff7g19/5g27/abg29/bg27/cbg22/dg31/dffffebg21",
  "/ceg25/dg26/aafbg17/dffffffff9bfdg29/dfffffbg224/8fdg21/dg31/dg53/dg27/efffffffdg58/7g",
  "22/df9g23/bg27/effffffb9bg10/bfffffffffdg12/b73g23/bg22/7g11/3g39/dbbfffdbbg53/bfffff7",
  "ffffebg29/3g16/ebg21/eeffffag13/bg22/bg24/3g180/dg11/dg26/8ebfff9fbdg20/dffdg71/dg10/d",
  "dg26/cfdfffdfddg23/dg38/eg32/bg16/bg23/bbg16/bbg11/9g35/7g44/9bdffffeg28/dedg21/9bg30/",
  "7g41/bfffffffffbbf7g47/bffffffffbff3fffffffff7b7g16/bffffff7ffffffff"]

/-- Packed bitset 21 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask21 : Nat := sunMask% [
  "g12/de5ffffffdg44/9g18/ef9g11/bg15/77g10/77dg26/deffffdg18/bg28/9g18/ag23/bg46/efdg69/",
  "eg14/dg16/dg21/eg17/ef5g23/dg47/dg29/7g10/7ffffff7g21/afffffeg25/bg21/ag19/3g21/bf3g17",
  "/3fffbf3g23/9ffffffdffffbbg58/7dg11/9g11/3g16/37g27/afffffeffffffbg16/eg41/ag23/bbffff",
  "b9g48/dfffffbg88/5g12/dg28/7g11/77fffffffffbg29/bg18/7g29/7g10/77g81/eeg41/bbffffb5g22",
  "/ebg15/ebg13/bg16/bg52/bg12/bg16/7f7ffff3g36/bg38/bffbg14/eeg46/bg173/dfdffffff1ffffff",
  "fffbbg27/bag28/dg13/7ffffbg12/35ffff77g179/5g71/7g27/7f5g27/abffffeg24/bg51/dg18/bbg11",
  "/dfffffbg21/deg29/eg22/aafbg15/efdffffffff9ffdg29/dfffffbg164/ag72/ag10/dg18/3g11/7dg5",
  "1/bf9g27/eg17/eg12/bg10/bbbg29/bg15/dfdfffcfdg17/bg27/eg18/bbg22/bfffffbdg18/bg21/e7ff",
  "feeffffff3g17/bg21/dbg17/bg24/3g17/9fffff3ffffebg21/eeffffff3g17/bg21/eeg17/bbbg21/bfb",
  "fffbg18/3bfffeg160/8g13/75g38/8eg28/9bf5g10/bffffbg11/73g28/eg13/dg10/dg27/ceg31/dg38/",
  "eg32/9g16/bg41/bbg11/9g35/7g44/9bdffffeg52/9bg10/b3g17/77fffffffffeeg30/bfffffffffbbg4",
  "9/bffffffffbff3fffffffff7b7fff3g12/bffffff7fff7bfff"]

/-- Packed bitset 22 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask22 : Nat := sunMask% [
  "aafaff6ff6f7f2fff767fff77ff6f7g12/32fef7fffaf7f6f6f72afff722f2ffffffff2ef2f7f6f2f7ffff",
  "ffa2f3f7ffffff66feff22f6f7fffffff7f3f732f2f766f3f798f8ff74f4f498fffd5cfcf45ff4f4ffffff",
  "11ffff11f9f5f2faf632f2f698f0f430f0f433fff718f0f472faffffffff90f1ffffffff9ff0f610f6f4ff",
  "fffff5f1f5fffffff6f1f48dfaffddfdffaffffcffffffdffcfcg12/bffffefffafeeffafe8ff8fcaffffc",
  "affafe9df9fdaffffefffffffdf9fcffffff8dfffe8dfffcfffffffdf8fcffffffcffdfdf9ffff6ffff601",
  "fff46ffff65ffff4ffffff01fff459fff4f3fff6abfff689fffc65fff423ffff09fff433g10/81fff4ffff",
  "ff01fff65ffff4fffffff5fff411fff5fffffff8f8ffffffff00fff466fef6g12/20fff490fff4f2faf622",
  "f2f60ff0f42ff0f5ffffff1ffff763f2f6ffffff8ff3f4ffffff0ff0f600f6f4fffffff4f8f611f3f5ffff",
  "ffaafaff76f6f600fff4c4fcf45ff6f4ffffff02fff510f8f5f7fef6ffffff2ff2f620f0f422f2f6f8f4ff",
  "22faf6g18/00f0f6g13/4f8f4f2fff466f1f49bg10/c8fffeccfffcdffffcfffffff8fffcdcfffcfafffea",
  "affff8cfffca9fffcfafffe89fffcaag10/88fffcffffffc8ffff88fffcfffffffcfffc98fffcfffffff9f",
  "8fff7f6f6f1fff4f5fcf4fff4f4g13/1f9f4f3fbfff3f2f6f9f0f6f1f1f5fffffffdf4f4f3faf6fffffff1",
  "fffefffffff1f0f6f5f6f4fffffff7f2f6f1f2f4f7f1f4ffffffd5f5f773fff755ffff5ff5f7ffffff51ff",
  "f751f9f7fbfbff73f3f779f1f7f9ffff77f7f759f1f7fff3ffffffffd1f1f7ffffff51f1ff5bf7f7ffffff",
  "f5fff751f3f757f5f788f9ff4cf4f40cfff44cfcf4dffcfffffffffafff6f8f8f4ffffff2af2f608f0f66e",
  "f6f62af6f64cfcf4aaf2f6ffffff8af1fcg12/08fef4fffffffcf2ff5cf6f45ff3f588f8ff44f4f488fffc",
  "ffffff5ffff4ffffff00ffff11fff4fafaff62f2f608f0fc31f1fd26f2f608f8f422fff6ffffff80f1f4ff",
  "ffff04f0fe00f6f4fffffff6f0f5f8fafc46f1f4aafaffe6f7fff2fffff7fffffff6ffffffffe2ffffb3fa",
  "fff2faffffffffaaf2ffa7f2ffa2ffffaff2ffa2f2ffffffffa2f3g14/b2fefffffffff6f6ffb6ffffeff3",
  "ff88f8ff44f4f416fff444fcf4dffcfcffffff00fff490f8f4f2faf6f2faf60ff0f424f0ff33fff7a8f0f4",
  "62f2f6fffffffaf9fcffffff4ff1f601f6f4fffffff4fff410f2f45ff5f5ddffff55f5fd33ffff5dfdfddf",
  "f5fdffffff33ffff91fffdfffbff33f3ff19f1fd33f3ff37f3ff19f1fd33f3ffffffffd9fffdffffff11f1",
  "ff11f7fdfffffff5f1ff11g10/bbf9ff75f5ff39fff575fdf57ff5f5fffffff1ffffb9f9fdfbffff37f3f7",
  "3ffff531f3f533f3ff39f1g14/bff1f5ffffff31f1ffb9fffdg12/31f3f577f1ffabfeff45f4f488ffff44",
  "fff45ff4f4ffffff8afffc10f9f4f6faf633f3f719fffd2afffe22fffe8ff8fc26f2f6fffffff2f3f6ffff",
  "ff64fff600f6f4fffffff6f0f410f2f44ff1f4c9f8ffcdfffcc9fffcfdfcfcdffcfeffffffcdffffd9f8fc",
  "fffefffffbfffdfcfcffffffeffafecdfffcg12/cbf9fcfffffffdfcffe9g13/affd9fafcdffdfd88faff4",
  "6f6f400fff4ffffff5ff6f4ffffff02fff410faf4ffffff22f2f608f2fc3af2f622f2f608faf422f2f6fff",
  "fff88fbfdffffffc8fafe0ff6f4fffffff4f2ff13f2f4f7f3f5ffffff67f7f622ffff67fef6fff6f6fffff",
  "f22ffff33faf6fffbff22f2f72afaf622f2f632f2f62af2f622f2f6ffffffa2f3f6g12/a2f7f6fffffff6f",
  "2f632f2f666f3ff88f9ff44f5fc02fffc54fdfcdffdfcffffff02fffcfffffff2fbfe32f3fe08fffcfffff",
  "f22f3fec8f9fc22f3feffffffc4f1fcg12/00f7fcfffffff5f1fd10f3fff6f1fcabfaffdffdfd89fffcc5f",
  "cf4fffef4ffffff8ffff6f1f8f4f3faf6a3faf689f8fca5f8f6a3fffea9f8f4e7fef6fffffff9fdfcfffff",
  "f83f8f79ffefcfffffffff8f491faf4fff9fd88fcfffcfcfc88fffcccfcfcfffcfcffffff99fffd98f8fcf",
  "afafeaafafff8f8fceffcfcffffff8ff8fcabfafeffffff98f9fcffffff88f8feg13/df8fcb9fafccef9fc",
  "caffff4ef4fc6afffe6efef65ff4f4ffffff4afff45ff9fffafaf6faf2f64af0f47bf0ff6af3f64af0f57b",
  "f3f7ffffffdaf1f5ffffff4ef0fe4af6f4g11/c5bf6f44ef1f6a8f8ff44f6ff22fff744fcf4g13/0fff438",
  "faf4f2faf66ff2f628f8f660f1f466f2f688f0f433f3ffffffff92f1f4ffffff10f8f6f6f6f6g12/11f3f5",
  "46f1fc88f8ff66f4f404fffcffffff5ff4f5ffffff00fff410f8f4fbfbf722f2f608f0f420f0f422fff60c",
  "f4f422faf6fffffff8f1f4ffffff02fff688fefcfffffff4f0f451f3f5ffffff88faff44f6fe80fff6ffff",
  "ff5ff6f6fffffff4fff615fbf7f2faff22f2f628fff624f2fe2ff2f608f2f666f6f6ffffff81f3feffffff",
  "f0f2f7fafefefffffff4f2f6fff3f746f3f68cf8ffccfcfc8cfffcccfcfcdffefcffffffccfffc9df9fcfe",
  "fafeffffffaefafefcf8fcbffbff9df9fdaefffefffffffcfbfcffffffccf8fe9dg11/cfffc9cfaffeef9f",
  "cfbfbfff5f4f4f1fff4f5fcf4fffff4g13/1f9fff3faf6f3f2f6f9f1f4f7f6f6fbfffefdf1fffbfafeffff",
  "fff3f9f4fffffff1f2f6g13/df0f5f5f6f4f7f1f4aaffff44fff72ffff74cfff5dffffdffffff22fff7f4f",
  "ff5f2fff732fff708fff5ffffff22fff708fff5g12/80fff5ffffff11fff780fff5fffffff4fff510fff54",
  "6fff5faf8ffdff4f61ffff657fff75ff5f6ffffff52fff6fffffff2faf6f6f6f61afff632f4f632f2f65af",
  "0f6b2f2f6ffffff9ff1ffffffff9af8fe12f6f6fffffff7f0f612f2f657f1f6"]

/-- Packed bitset 23 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask23 : Nat := sunMask% [
  "aafaff6ff6f7f2fff766fef77ff6f7g12/32faf7fffaf7f6f6f72afff722f2f7ffffff2af2f7f2f2f7ffff",
  "ffa2f3f7ffffff66f6f722f6f7fffffff7f3f732f2f766f3f798f8ff54f4f498fffc54fcf45ff4f4ffffff",
  "10ffff11f9f5f2faf632f2f618f0f430f0f433fff718f0f432f2ffffffff90f1ffffffff1ff0f610f6f4ff",
  "fffff5f1f5fffffff6f1f48df8ffddfdfd8ffffcffffffdffcfcg12/bffffefffafeaffafe8ff8fcadfffc",
  "affafe9df9fdaffffefffffffdf9fcffffff8dfffe8dfefcfffffffdf8fcffffffcff9fdf9ffff67fff601",
  "fff46ffff65ffff4ffffff01fff411fff4f3fff623fff689fffc65fff423ffff09fff433fff7ffffff81ff",
  "f4ffffff01fff64ffff4fffffff5fff411fff5fffffff8f8ffffffff00fff466fef6g12/00fff410fff4f2",
  "faf622f2f60ff0f42ff0f5ffffff1ffff522f2f6ffffff8ff1f4ffffff0ff0f600f6f4fffffff4f0f411f3",
  "f5ffffffaafaff66f6f600fff444fcf45ff4f4ffffff00fff410f8f4f6fef6ffffff2ff2f620f0f422f2f6",
  "f8f0ff22f2f6g18/00f0f6g13/4f0f4f0fff446f1f499g10/88fffcccfffcdffffcfffffff8fffcdcfffcf",
  "afffeaaffff88fffca8fffcfafffe88fffcaag10/88fffcffffff88ffff88fffcfffffffcfffc98fffcfff",
  "ffff9f8fff7f6f6f1fff4f5fcf4fff4f4g13/1f8f4f3fbf7f3f2f6f9f0f4f1f1f5fffffffdf4f4f3f2f6ff",
  "fffff1fff4fffffff1f0f6f5f6f4fffffff7f2f6f1f2f4f7f1f4ffffff55f5f773fff755ffff5ff5f7ffff",
  "ff51fff751f9f7fbfbff73f3f759f1f7f9ffff77f7f759f1f7fff3f7ffffffd1f1f7ffffff51f1f751f7f7",
  "fffffff5fff751f3f757f1f788f8ff4cf4f408fff44cfcf4dffcfffffffffafff6f8f8f4ffffff2af2f608",
  "f0f46ef6f62af2f64cf4f42af2f6ffffff88f1f4g12/08f6f4fffffffcf0ff5cf6f45ff1f588f8ff44f4f4",
  "88fffcffffff5ffff4ffffff00ffff10fff4f2faff22f2f608f0f431f1f522f2f608f0f422fff6ffffff80",
  "f1f4ffffff00f0f600f6f4fffffff4f0f5f8fafc46f1f4aafaffe6f6fff2fffff7fffffff6ffffffffa2ff",
  "ffb2fafff2faffffffffaaf2ffa2f2ffa2ffffaff2ffa2f2ffffffffa2f3g14/a2f6fffffffff6f6ffb2ff",
  "ffeff3ff88f8ff44f4f400fff444fcf4dffcfcffffff00fff410f8f4f2faf6f2f2f60ff0f420f0ff33fff7",
  "08f0f422f2f6fffffff8f9fcffffff0ff0f600f6f4fffffff4fff410f2f45ff1f5ddffff55f5fd33ffff55",
  "fdfd5ff5fdffffff33ffff11fffdfffbff33f3ff19f1fd31f1fd33f3ff19f1fd33f3ffffffff99fffdffff",
  "ff11f1ff11f7fdfffffff5f1ff11fffdffffffb9f9ff75f5ff31fff575fdf57ff5f5fffffff1ffffb9f9fd",
  "fbffff33f3f73ffff531f1f533f3f739f1g14/bff1f5ffffff31f1f7b9fffdg12/31f3f577f1ffaafaff44",
  "f4f488ffff44fff45ff4f4ffffff88fffc10f8f4f2faf633f3f719fff522fff622fff68ff8fc22f2f6ffff",
  "fff2f3f6ffffff44fff600f6f4fffffff4f0f410f2f44ff1f4c9f8ffcdfffcc9fffcfdfcfcdffcfcffffff",
  "cdffffd9f8fcfffefefffbfffdfcfcffffffebfafec9fffcg12/c9f9fcfffffffdfcffc9feg11/affd9faf",
  "cdff9fd88faff44f6f400fff4ffffff5ff6f4ffffff00fff410faf4ffffff22f2f608f2f422f2f622f2f60",
  "8f2f422f2f6ffffff88fbfdffffff88fafe0ff6f4fffffff4f2ff10f2f4f7f3f5ffffff66f6f622ffff66f",
  "ef6fff6f6ffffff22ffff32faf6fffaff22f2f72af2f622f2f622f2f62af2f622f2f6ffffffa2f3f6g12/2",
  "2f6f6fffffff6f2f632f2f666f3ff88f9ff44f5fc00fffc44fdfcdffdfcffffff00fffcfffffff2fbfe22f",
  "3fe08fffcffffff22f3fe88f9fc22f3feffffff80f1fcg12/00f7fcfffffff4f1fd10f3fff6f1fcabfaffd",
  "ffdf589fffcc5fcf4fffcf4ffffff8ffff4f1f8f4f3faf6a3faf689f8fca1f8f4a3fff689f8f4a3faf6fff",
  "ffff9f9fcffffff81f8f78ffefcfffffff5f8f491faf4dff9fd88f8fffcfcfc88fffcccfcfcfffcfcfffff",
  "f99fffd98f8fcfafafeaafafff8f8fceffcfcffffff8ff8fcaafafeffffff88f9fcffffff88f8feg13/cf8",
  "fc98fafccef9fccaffff4ef4f46afff66efef65ff4f4ffffff4afff45ff9fffafaf6faf2f64af0f46af0ff",
  "6af2f64af0f57bf3f7ffffffcaf1f5ffffff4af0f64af6f4g11/45af2f44ef1f488f8ff44f4ff22fff644f",
  "cf4g13/0fff410f8f4f2faf62ff2f608f0f420f0f422f2f608f0f433f3ffffffff80f1f4ffffff00f0f6f2",
  "f6f6g12/11f3f546f1f488f8ff44f4f400fff4ffffff5ff4f4ffffff00fff410f8f4f3fbf722f2f608f0f4",
  "20f0f422fff608f0f422f2f6fffffff0f1f4ffffff00fff688fefcfffffff4f0f411f3f5ffffff88faff44",
  "f6f600fff6ffffff5ff6f6fffffff4fff611fbf7f2faff22f2f608fff620f2f62ff2f608f2f666f6f6ffff",
  "ff80f3f6fffffff0f2f7fafefefffffff4f2f6fff3f746f3f68cf8ffccfcfc8cfffcccfcfcdffcfcffffff",
  "ccfffc9cf8fcfefafeffffffaefafeacf8fcbffbff9df9fdaefffefffffffcf9fcffffff8cf8fe9dg11/cf",
  "ffc9cfaffcef9fcfbfafff5f4f4f1fff4f5fcf4fffff4g13/1f9fff3faf6f3f2f6f9f0f4f3f2f6fbfffef9",
  "f1fffbfafefffffff1f1f4fffffff1f0f6g13/5f0f5f5f6f4f7f1f4aaffff44fff52ffff744fff5dffffdf",
  "fffff22fff7f0fff5f2fff722fff708fff5ffffff22fff708fff5g12/80fff5ffffff11fff700fff5fffff",
  "ff4fff510fff546fff5faf8ff5ff4f61ffff657fff75ff4f6ffffff12fff6fffffff2faf6f2f2f61afff63",
  "2f0f632f2f61af0f632f2f6ffffff9ff1ffffffff9af8fe12f6f6fffffff6f0f612f2f656f1f6"]

/-- Packed bitset 24 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask24 : Nat := sunMask% [
  "fffffffff6f7f6fff7fffffffffeg27/6f6f7fffffff7fag15/ef2f7fffffff7f3g15/6f7f7fffffff7f3f",
  "7fffffffeg157/dfffffffcg36/effffeffffffeffffceg11/eg12/dfdffffffffdfffffcdfffcfffffffd",
  "fdfcffffffdffdfdg11/7g25/5g21/7g13/3g23/3g11/5fff7g13/7fff7fffff7g19/2fffefefffeg19/eg",
  "10/6ffff6ffffff6ffff7g12/7g23/3fffffa2g11/6fff6bffff7g13/6fff7f0fff5fcfdfdfff6g15/cfcf",
  "dg19/5f9f7g13/afag23/7g15/6faf7fffff7g19/8fffffefffcdg18/efffcffffffbbg11/dfffcfbfffeg",
  "30/d9ffff88g11/cffffbg22/6fffff5fffffcfffdg19/cg21/9f5g17/6g21/7f7fff7f6fffffffffbf6ff",
  "f3fffff7f6ffffffdff5g27/5g17/bf7fffffffffdffff77g13/3ffffffffd5f5g17/7g33/efffdfcfff4f",
  "cfffdg19/cfffdfffffffafff6g11/6fefff6g11/6fffffffbg17/8fff6g17/7fffff5ffffffcffefdf9ff",
  "fdg25/dfffdfffffffbfefffffffffdf9fdfffbffffffffeg11/ddfdffffffffdfffffddfffdfffffffff8",
  "fdfffag14/e7fffff3g31/ag20/b7fbffe3g10/abfaffffffffbffbg14/b3g11/7feg20/6ff6ffffffffeg",
  "38/eg26/6ffeg23/7ff6ff7g17/6g14/dffffdf3ffffddfffdfff5ffffffffbg18/3g10/37ffff77f7ffff",
  "ffff3bg10/d9g10/d9g19/1ff7g20/7fff9fff5g27/9fdg19/5fbf5f3f3g23/1fffffffff1f7fff9fffdg3",
  "1/7fff6f8fffffefffefff4g15/dfdfdfffffff3f7f7g11/efag15/7fffffff7f3fffffffff5fff7fcfffc",
  "fffffff6f4f5fffffffffdf4ffffffdffffdfdfffffffdfcdffcg15/dfafcg24/effbg20/dbf9g14/ebg39",
  "/dfdfffdffffffdffeg15/cfefcffffffebfefefffffffffag26/d9fbg14/cffffcfffffffcg15/dg150/d",
  "ffdfdffffffdffdfcdffdg27/efffeg25/afffeffffffdff9g14/aafffefffffffff9ffbffffffffdfcg13",
  "/9fffffdg23/dg10/a3g10/e7ffffe7g10/eg12/9g10/bg23/bg28/ddffffdg31/bg15/dg12/bbg10/9bg1",
  "1/bg21/dbfffffdffffdg13/afffefefffe7g11/dg18/bfff6g13/afff6fffffffbg22/7ffffffafffeg12",
  "/7ffff7g12/d6f6fff2fff7cefdfcg13/7fff7fefag20/e7f9f4e7fff6fffffffbf3g20/d7fffff6f7f7g1",
  "8/d6f5fdg151/7f6fef6g13/6g13/7fffbg20/affbfeaffff6g18/b3f3fffffffff7f7f7g13/6f2f6g19/e",
  "fffefefffefefffeg103/eg25/4fef3fffffdfdfcg21/9fffffffff3g11/7fefefffffefffffffbfbfffff",
  "ffff3f9fffffffff1f7g15/df0fdfff6g14/6efff7g31/dfffdffffff3bfff7g12/eeg22/b9g10/3bg17/e",
  "g10/7efff7fffffffffdf7ffffffdfffffdg16/7g15/7f7g12/bff7f7fffffffff7f7fffffffff5fffffff",
  "fbfffff9ff7f7fffffffffdfffff7ffdffdf7"]

/-- Packed bitset 25 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask25 : Nat := sunMask% [
  "g342/eg11/efffffeg26/dg14/cg23/dg42/5g35/3g23/7g11/7g17/7g29/2g40/eg29/7g23/bfffffeg12",
  "/effffbg30/dfdfffff6g15/cfcg23/dg15/afbg39/6feg27/bg10/dg42/dfffffbg40/8g12/dg43/dg41/",
  "bg41/7g23/3g45/5g29/dffff77g22/dff7g57/dfffffdg23/eg11/eg17/eg83/bg43/eg71/efffffag21/",
  "7g58/e7g13/eg39/7feg32/eg116/6g26/dffffffff5g44/7ff7ffffffff7g11/dg32/5g27/9g31/9g21/d",
  "fffffffbg23/9fffffffff3g61/4g69/7g29/7f5g171/dg10/dg44/bg26/ddg29/dg178/dffdffdffdg27/",
  "eg29/ag10/dffdg29/dg27/9fffffdg23/dg10/ag11/efffffeg24/dg10/bg53/dg65/bbg10/9g12/bg22/",
  "bfffffdg18/efffffeffff7g48/ag11/bg22/7g23/7g29/dg54/7g35/7g28/d7g161/eg13/7g38/affbffb",
  "g23/b7f3fffffffff7f7g15/6f7g27/efffffeg107/eg37/dg23/9g23/eg17/bg11/9g11/7g17/6fffff6g",
  "62/bg17/eeg22/bdg10/3bg17/eg124/bfffffbg29/"]

/-- Packed bitset 26 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask26 : Nat := sunMask% [
  "g305/cg36/effffeffffffeffffeeg26/dffffffffdfffffcffffeg18/dffffdg97/7g11/7g47/6fffefeg",
  "34/6ffff6ffffff6ffff7g12/7g23/3fffffeg12/6fffeg29/5fefdfdfff7g17/cfdg21/9f7g39/7g17/eg",
  "38/dg29/bg53/dfffff8bg51/cfffdg41/9f5g17/7g21/7f7fffffeg81/7g14/7g14/7ffffffffd7f7g57/",
  "efffcfefffdg19/eg15/7g11/6fffff6g41/7g23/5g47/dfffffffffeg11/9fdfffbg20/dffdg14/dg14/c",
  "fdfffag21/7g58/eg42/bg195/dfff5ffffffffbg29/bfffff7ff7ffffffff7g44/5g31/7g27/9fdg19/7f",
  "ff7g27/dfffffffff3g57/efff5g19/dg23/eg25/7f7g27/7f5g13/dg161/dg51/bg73/dg162/dffdfddff",
  "dg68/dffdg29/dffbg10/dg54/a7g10/e7g40/bg53/dffffdg47/dg37/bg28/dffffdg13/efffeffffff7g",
  "52/6g30/7ffffffbfffeg12/7g24/7fff7dffffdg43/7fff5fffff7g31/7fffffffff7g18/d7g175/7g17/",
  "bg20/affbfebffff6g19/7f7g11/7g15/7f7feg177/dfdg21/9g23/efefffffeg21/dfffffffffbg19/eff",
  "fff6g55/dffffff3ffff7g12/eg35/3bg17/eg10/7efff7g18/dfffffdg47/bg26/dffffffffbfffff9g23",
  "/dfffff"]

/-- Packed bitset 27 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask27 : Nat := sunMask% [
  "fffffffff6fff6g13/eg27/efeg11/ag15/ef2g11/3g27/7f3fffffffffeg202/eg29/eg14/dffffffffdf",
  "ffffcg23/dg42/dg59/3g29/7g29/ag29/eg10/eg11/6g17/7g23/3fffffag12/7ffffbg18/6g11/cfdfff",
  "ff6g15/dfdg23/dg15/efeg23/7g15/7fbg27/8fffffeffffdg18/eg23/dg40/dfffff8g12/dffffbg38/d",
  "g41/bg41/7g17/bfffff7g17/7g45/bg41/7f7g51/efffffdfffffdg23/cg11/ag41/bg52/effefffbg41/",
  "bfeg71/bfffffeg14/e7fffff3g70/affaffffffffbffbg14/bg179/dg11/dffffffff5g38/3g17/7g11/d",
  "g11/dg20/1ff7g20/7fff9g31/9g21/dfbg29/9fffffffffbf7g39/7g19/4g15/dg53/7f3fffffffff5g17",
  "/7f5g20/dffffffdfffffffdffdffcg17/bg50/dffdg14/eg53/dg18/eg10/ebg13/ag26/dg197/dffdg11",
  "/dffdg30/eg29/ag10/dff9g14/bg14/9g33/dg23/dg10/abg10/eg17/eg12/9g10/bg53/dg36/bg28/bbg",
  "10/bbg11/bg22/bfffffdg24/effff7g30/bg29/bg22/7g23/7g17/d7f6ffffffffcg26/eg20/eg20/7g20",
  "/d7g28/d7g155/7f7fffeg13/7g38/ag30/7f7g11/7g15/7f7g27/efffffeg133/6g11/dg23/9g23/eg17/",
  "bg11/9g29/dfffff6g14/6eg35/dg10/bbg40/b9g10/3bg133/7ffffffffbfffffbg20/7ffffffff"]

/-- Packed bitset 28 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask28 : Nat := sunMask% [
  "g55/6f6g11/ag15/ef2f7g25/7g13/3fffffffffeg165/cg36/effffeffffffeffffcg12/eg23/dfffffcg",
  "16/cffffffdffdg159/7fffefeg23/eg10/6ffff6ffffff6g17/7g23/3fffffa2g15/eg25/7fff5fefdfdf",
  "ff7g17/dfdg21/9f7g13/bfbg23/7g17/ag37/cdg22/cffffffbg16/cg36/dfffff8bg51/cfffdg41/9f5g",
  "39/7f7g15/bfefffffffff7f7g57/7g29/3g73/dfffffdg19/efffdfffffffbfff6g11/6g17/7g25/bg27/",
  "7g47/dfffffffbg13/9fdg42/dg14/9fffffbg21/7g52/bffbg14/abfag26/b3g185/7ffffdffffdfff5ff",
  "ffffffbg18/3g10/bg17/7g23/dg20/1g31/5g27/9g25/7g37/3g57/efff5g17/dfdg23/eg57/4g11/dg18",
  "9/efefffffffffbg13/bg236/dffdfddg60/bg43/dg68/a3g10/eg17/eg23/bg53/dffffdg31/bg15/dg12",
  "/bbg23/bg21/dffffffdg24/efffe7g30/bg29/bg22/7g23/7g24/7fff7dffdfdg45/df5g15/7g21/7ffff",
  "f7g22/d7f5g159/7g52/affffeg59/eg29/efefffeg141/dfdg21/9g23/efeg15/bg41/8fdfff6g55/dfff",
  "fff3bfff7g48/3bg28/7efff7g57/7g50/bfffffbg29/"]

/-- Packed bitset 29 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask29 : Nat := sunMask% [
  "g45/efffffffff6f6f7fafffff7f6g11/7f7f6f6f7g25/3g13/3fffff6fffeg199/bffeffffffffaffefff",
  "fcg12/eg23/dfffffcg16/cffffffdffdg61/7g103/eg23/efffff6ffff6ffff6ffffff6ffff5ffffff5ff",
  "fff7ffff7g18/1ffff7c6g15/eg31/efdfcfff7g15/bfdfdf7feg11/3fffff0f7g13/7fff7g21/7g17/8fc",
  "fffffefefff7g23/cdg22/cffffffbbg10/affffcffffffdg29/dfffff8bg15/dg35/cfffdg23/bg11/5ff",
  "fff1f5fffffffff5f5fffff6g21/7f7g15/bfffffffefff5f7g57/7fffbg46/dg23/7ff3g27/efffcg23/c",
  "fffffffbfff6fbfffffffff6g11/5fffff7g25/bg21/efffff7g47/dfbfafffbfefffffcfffff9fdffffff",
  "dffdfdg30/cg14/8fffffag53/efffefafffffffffefefffffag15/efeg26/bbg195/dfff5ffffffffbg14",
  "/bfff3g10/b7f7ffffffff7ff7ff77g22/73f7g17/1ff7g38/dg17/9fdg19/7fff7g37/3g61/5g17/9ffff",
  "feg29/dg47/1fffffefffff7g189/eg11/2f6fffbf2fffff3g59/2fffffffff7g313/dg27/bfaffa3fefff",
  "bf8ffa7f8g14/e7g22/bbg19/9ffbffafffffdg20/dffffdg25/bfffffbg15/dffffffdffffdg24/dbg21/",
  "dffffffdg29/5g11/dg18/bfffffbffff7g11/5ffff5g24/5g23/7fffff5ffff7g18/dffdfdg19/bfffff3",
  "fffffff7f7fbf9fffff1f5fffffffffdfdf7f7g21/7fff7f7g16/bffbffdff7g45/bfffcfbffffaag10/af",
  "fffcg36/9bffff9bg15/cg39/7g17/bfff3fbg14/2ff3feg12/67f7f6g19/bfff7g15/3feg30/defdfcdg1",
  "1/dg12/eg19/dfcffffffdffdg26/dg30/efdfeg21/dfcg21/9fffbfbfffbfffffbf1fffff6f6fffffffff",
  "5g27/bfff7g21/6feg53/dffffff3bfff7g18/7ffff5g24/7bfff7g17/dffffff7efff7g18/dfffffdff7g",
  "21/6fafff6f6fffbg16/dff5fff6f6g20/9bffff9g14/0ffffffffd7f5ff"]

/-- Packed bitset 30 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask30 : Nat := sunMask% [
  "g57/6f7fffffff7feg17/7f7g25/bg19/6fffeg219/eg69/dg61/7g138/6ffff6ffffff6ffff5g12/7ffff",
  "7g18/1ffff7ceg15/eg39/7g21/7feg17/df7g17/7g21/7g17/efffffffffefff7g23/cdg29/bg16/eg36/",
  "dfffff8bg51/cfffdg41/9f7g17/7g21/7f7g87/7g109/cg35/6g11/6g17/7g53/7g49/bfafffffeg11/9f",
  "dg42/dg14/cfffffag59/eg259/dfff5ffffffffbg14/bg14/bg17/7g24/bg19/5g81/7fff7g37/3g61/5g",
  "101/5g215/7g11/bg59/7fffffffff7g346/ag11/a7g40/bbg22/bg29/dffffdg25/bg21/dg37/bg21/dff",
  "ffffdg29/7g11/dg71/7g23/7g29/dffffdg25/7g21/5g37/7g28/dg176/7g21/3fbg14/2ffbfeg37/bfff",
  "7g15/7feg177/dfdg25/bg19/efeg37/bg88/3ffff7g48/7bg28/7efff7g24/dg26/eg35/7g26/9g23/dff",
  "dff"]

/-- Packed bitset 31 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask31 : Nat := sunMask% [
  "g57/6f7fbfffff7feg11/7f7f7f7f7g25/3g23/eg279/dg71/7g138/7ffff6g24/7ffff7g18/9fffffc6g1",
  "5/eg39/7g21/7feg11/7fffffcg15/7g43/cfffffffffeg27/cg30/bg16/eg42/ag16/dg35/efffdg23/bg",
  "17/df7g11/7g29/7g165/bg31/cg35/6g11/6g11/7fffff7g53/7g49/bg21/dg42/dg80/eg17/eg17/eg27",
  "/bg195/dfff5ffffffffbg14/bg33/7g23/bg19/5g41/dg39/7g41/3g61/5g101/5g215/7fffbf3g65/7ff",
  "fffffff7g346/affffffbffffe7g16/e7g22/bbg52/dffffdg25/bg21/dg36/dbg21/dffffffdg29/5g11/",
  "dg24/bffff7g11/7ffff7g24/5g23/7g32/dg27/3fffffff7fffbfbfffffdf7g37/7fffff7g19/bffdg71/",
  "effffcg36/9fffff9g16/cg61/3g16/6ffffeg37/bfff7g17/eg177/dfdg39/3fffffef6g41/7g84/3ffff",
  "7g18/7g29/7bfff7g17/dg11/7g87/7g56/"]

/-- Packed bitset 32 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask32 : Nat := sunMask% [
  "g57/6f7fffffffff6g15/6f6f7g25/3g13/3g229/cg59/cfffffffffdg200/6ffff6g24/7g23/3fffffe6g",
  "15/eg33/dfdfff7g35/3fffff0f7g13/7fff7g39/afffffffffefff7g23/cg30/bg16/cg42/abg51/cfffd",
  "g35/5fffff1f5g57/bg11/7f7g57/7g109/dg31/bfff6g11/6g17/7g25/bg21/efffff7g55/bg15/dg42/e",
  "g98/bg15/efeg26/bbg195/dfff5ffffffffbg18/3g10/bg18/7g23/bg19/1g85/7g37/3g61/5g101/5g21",
  "3/2f6fffff3fffff3g59/6fffffffff7g346/a3fefffff9ffeffcg14/e7g22/bbg19/9ffbffffffffdg20/",
  "dffffdg31/bg15/dg36/dbg21/dffffffdg29/7g30/bg52/7g23/7g29/dffdfdg33/7fffff9fffff1f5g37",
  "/7fffff7g16/bfffffdff7g212/2ffffeg37/bfff7g17/eg30/dffdfcg45/dfcg36/dg30/efdg23/dfdg39",
  "/7fffff6feg65/eg60/3bfff7g78/7efff7g27/7g29/6g71/cg11/dff"]

/-- Packed bitset 33 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask33 : Nat := sunMask% [
  "g57/6f7fafffff7feg11/7f7f6f6f7g25/3g235/afffffffdg59/cg210/7ffff7g18/7g29/bg62/7g35/7f",
  "ffffcg15/7g43/8fffffffffeg27/cg30/bg11/effffeg42/bg16/dg35/eg39/dfffffdf7g11/7g29/7g15",
  "/bg75/bg46/dg23/7g34/cg35/6g11/6g11/7fffff7g53/7g55/bg15/dg133/efefffffeg15/efeg27/bg1",
  "99/5ffffffffbg18/3g22/7ff7fff7g22/73g19/1g41/dg39/7g41/3g61/5g101/1g213/2f6fffbf2g65/6",
  "fffffffff7g346/a3fefffbffffe7fcg14/e7g22/bbg22/bg29/dffffdg31/bg15/dg59/dffffffdg29/5g",
  "41/7g11/7ffff7g24/7g23/7fffffdffff7g21/dg35/7fffbf9fffffdf7g37/7fff7f7g16/bfffffdg59/a",
  "g11/effffeg36/9g22/eg78/6ffffeg12/67fff6g19/bfff7g17/eg30/dffffeg45/dfeg36/dg30/efffeg",
  "21/dfdg39/5fffffef6fffffffff7g31/7g23/eg60/3bfff7g18/7g64/7g27/7g27/7f7fffbg19/7fff7f7",
  "g21/bg19/3fffffffff7ffff"]

/-- Packed bitset 34 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask34 : Nat := sunMask% [
  "ffffffeff6ffffffffeg36/6f6f7ffffffaef2g15/6f2f7ffffffbff3fffffffff7ffffb7f7f7fffffffff",
  "3ffffffffeffbf7fffffffefcff9bfffdffffffdff5f4fffffffbg16/b2f2f6ffffffbff0f4g13/2faffff",
  "ffff93fdg11/7f792f6f4g19/7f9f7g12/effffcffffffdffdfcg17/effffffeffffeg11/cg12/eg14/dg1",
  "4/cffffcfffffffffcfcffffffcffdg14/a7fff4effffeg12/bbfffefffffeffffffbbg28/bbg11/3g33/e",
  "bffff7g18/affff6effefeg18/bg11/affff7ffffffaff2g17/3ffffffffbff3ffffffffbff3ffaff6g13/",
  "ebff3f7g13/6fffff3fff5fefcfdfff7f5g15/9fdg19/af0f7g13/6feg21/3f3f7g15/afffffff7g19/bff",
  "fffefffcfffffcfffffffbfffffefffcg23/cg13/ag23/bfffffag21/eg15/6g11/cfcfffdfcg15/dg23/1",
  "f5g39/3f7fff7f6fffffffffafefffffffff1f6fffffffff5fff7fff7dffffffff7fffffffffbffffdg12/",
  "3f3fffffffffbg19/3ffffffffd3f1g14/dbf7f7g18/d7f5f7ffffffeeffffcffffcffffffdg22/cffffff",
  "eafff6ffffffeefff6g13/afff7ffffffdg17/dbfff5g17/6dffff7ffffffe7f7ff8bfffeffffffdffff4f",
  "fffff9fffff9ffffcffffffe3fbfeffffffbbf1fdg24/93f1ffffffffb7f3ff8ff7fefffffffff1fffffff",
  "eg12/e6f7fff3g13/7g17/eg20/bff3g14/a2f2ffffffffb3f3g14/b3feg14/bffffffff7g155/dffb3fff",
  "fdffffddff5fdffffffbbg16/b3g10/bbg28/dbg13/7ffbg14/1g23/7fffbfffffffdg23/9g21/bf3g29/1",
  "fffffffff3f3fffbg23/7f1ffffffffe7ffffabfffffefffcdff5f4ffffffbbfffe9ff9fdg18/bafffeg12",
  "/aefffefffffff3f3fffffffff7fff7g15/0ffffffffcffbfeffffffefffffcbfffcfffcfcdffdfeffffff",
  "dfffffdffbfcfffffffffbg38/dffdg14/ebg13/afffffafedffdfffffffff7f7fff3fff5ffffffdff7f4f",
  "ffffffbfffefefffcffffffa2f2f6ffffffbaf3f6g12/e6f6f7ffffff9g12/bfbfffff6f5fffffffff6ffb",
  "ffaf6fffbf7g150/e6f5ffaffffefefdfcdffffcg25/2f3feg24/b2fffeffffffdff1g15/2f7g11/1fdfff",
  "7fffff1feg23/cfffff6ffffffbffffefffffcffffffe7fff6ffffffeg17/e7fff6fffffffbg10/bbffffb",
  "ffffdg11/cfffff6g15/dffabffffeffcfcg12/bffffffffefcfffffffafaffffffffeffcfcg12/bbg10/b",
  "bfbffffffffbbg19/8fcbffafefff9ffffffffeeg10/eefffeg17/edg12/bfff7fffffffbg17/bg10/dg34",
  "/cfffff7fefff6ffffffe7feffe3fff7effcfdg21/affffffffeffaf6ffffffebfbf6g13/bfbffffffffd7",
  "fdfffffffff3fbf7f7fef6g15/bf7f7fbfeg151/7ffff87fff7ffffffdffff7g12/9g11/a2fff7ffffffae",
  "g28/93g11/bfffffag21/7g13/efcffcffffccffcfcdffffcffffffdffffedffdfdg19/efeg61/efffeffe",
  "efdg11/6fffffffdfffffdg21/9g11/3g11/efeg15/afefffffffff9g29/0fdfff6fefff1ffffffffe6g10",
  "/ceffffdffffdffffffbbfffffffffdffffffb3fff7g36/9bg10/b3fff7g18/bffff7e6fff7fffffffff7f",
  "fbg14/7fffffffffbg17/7f7f7g24/b3fbf7ffffffbff3fffffffffbfbffb3f7g11/3fffff7f7f7f3f7"]

/-- Packed bitset 35 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask35 : Nat := sunMask% [
  "ffffffeff6g56/affag15/ef2f7ffffffbff3g15/7fff7fffffffff3ffffffffeg14/cfffffffdffffffdf",
  "f5f4fffffffbg28/bff8g15/bfafffffffff3fdg11/7ff93fff5g41/dg53/dg12/eg14/dg14/dffffdffff",
  "fffffdfdffffffcg42/bg47/bg11/3g39/7g23/eeffffeg42/eg41/bfffffag16/ebffff7g13/efffff7ff",
  "f5fefcfdg21/dfdg21/df7g39/7g17/afffffff7g19/bfffffefffcfffffeg13/efffcg23/cg13/bg23/bf",
  "ffffag21/eg15/eg11/cfcfffdfcg39/bf5g39/7f7fffff6fffffffffafeg11/6fffffffff7fff7g23/bg5",
  "9/7f7g15/bg45/dg29/dg23/6g17/7g25/bfff5g17/6fffff7fffffff7f7fffbfffeg11/6g17/eg48/b3f3",
  "ffffffffbff7ffaffffefffffffff3fffffffeg12/e6g58/bffbg14/aafaffffffffb3fbg14/b3g16/bg16",
  "4/dffffffffdffffdfff5fdffffffbg29/bg29/dg32/1g23/7fffbfffffffdg23/9g23/bg29/9fffffffff",
  "3f7fffbg35/7g19/5f5g15/9fdg37/efffefffffff3f3g13/7g15/5g13/eg21/cfcdffdfeg17/eg48/dffd",
  "g14/ebg21/eg23/dg19/bfffffefffcg21/bg14/eefeffffffffdg22/dfffffffffeg165/7fdg13/edg59/",
  "bafffeffffffdff9g29/9g37/cg12/bg10/cg18/eg17/eg12/bg10/bg10/dg11/cfffff6g29/dg47/dg13/",
  "bg11/bfbfffffffffbg21/dfffbg27/efffeg61/bg51/7g12/effeffffffffeffcfdg21/ag20/effbfeg13",
  "/bfbg21/3fffff7fff7g15/bf7f7fffeg151/7fffff7g15/7g36/ag29/93g53/efdfffffffccffdfcg12/d",
  "ffffffffdfdg90/eg14/6g13/dg21/9g23/efeg15/bfefffffffff9g29/5fdfff6feg12/eeg10/eeffffff",
  "fffdg17/dg48/bbg10/bbg22/bfffffeeg41/bg47/bfff7fffffffff7fffffffffbffffb3g23/7fff7"]

/-- Packed bitset 36 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask36 : Nat := sunMask% [
  "fffffffff6g45/6f6f7fffffffff2g15/6f2f7g19/7fffff7fff7fffffffff3g31/dffffffdff5g26/b3f3",
  "f7ffffffbff1f5g13/3fbg23/7ffb7fff5g41/dg41/eg11/cg57/dfcfffffffffdg163/eg36/effff7ffff",
  "ffeg41/bfffffag16/eg19/efffff7fff5fefdfdfff7g41/0f7g13/7g25/7g17/ag33/efffcg47/cg37/bf",
  "ffffag51/cfffdg41/1f5g39/7fffffff6fffffffffbfefffffffff5g11/5g27/bg17/7f3g29/3g27/bfff",
  "7g31/efffffffffcg37/bfff6g11/6g17/7g25/bfff5g17/efffff7ffffffeg48/bg10/bffffdg36/bffff",
  "feg35/e6fffff7g52/bffbg14/aafag26/b3g181/dfff7ffffdffffffff5ffffffffbg18/3g10/bg62/1g2",
  "3/7g59/3g39/3f7fffbg35/7g11/efffffff5fffffffffbg91/4g37/cdg89/eg22/eg13/7fffff7g13/7ff",
  "fffffffbg17/3f2g11/3g59/6g167/dg11/dfcdg30/efbfeg24/bafffeg39/9g11/dfeg23/cg30/e7g10/e",
  "g17/e7g22/bg10/dg11/cfffffeg29/dg31/bg15/dg12/bbg23/bg21/dbg66/bfff7g25/bg57/7fffffff7",
  "fffff7fff7effdfdg42/effbf6g13/bfbg21/7fff7f7fff7g19/7fffeg151/7fffff7g52/ag42/bg41/efd",
  "fffffffcdffdfcg12/dg101/effdg11/eg13/dg45/efeg15/afeg39/8fdfffffeg12/e6g46/b3fff7g78/e",
  "6fff7fffffffff7g27/bg17/7f7g27/3fbg21/bg19/3fffffffff7ffff"]

/-- Packed bitset 37 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask37 : Nat := sunMask% [
  "g18/eg47/ag18/6g23/7ffffb7g22/eg14/effdffffdffffffdff7fdg36/bff6g15/6g25/7ffb7fff5g41/",
  "dffffffdffffdg41/dg12/eg34/dfffffffffdfdffffffeg17/effff5effffeg12/bffffeg42/bbg70/eff",
  "ff6effffeg42/ag41/bfffffag16/ebg28/5fffffffff7g83/7g17/eg33/efffcfffffcg13/efffcg23/cg",
  "13/ag23/bfffffag21/eg15/6g11/cfffffdfcg39/7fdg39/7fffffff6fffffffffefeg21/7fffffff7g19",
  "/bg29/bg47/bfff7g41/dffffffdg22/dg23/7g43/bfff5g23/7fffffff7ffffeffffeg11/7g17/eg60/bf",
  "ffffaffffeg17/eg13/6f7g17/7g17/eg20/bff7g14/aafeg26/b7g16/bg164/dg14/dff5g101/5g165/7f",
  "fffeg10/dfff5fcg15/dfdg36/aeg23/7fff7g15/4ffffffffeffffeffffffeg16/edffdg19/cg66/ebg13",
  "/efffffffeg49/eg22/bbg17/efeg41/eg164/e6f5ffeg10/edffffcg54/b2g29/2g13/5fdg35/cfffff6f",
  "fffffbffffefffffcg18/eg17/e7g22/bbffffbffffdg11/cfffffeg18/efffffeffeg14/bffffffffefcg",
  "18/effefeg12/bbg22/bbg21/cfffffeg12/eg11/eefffeg17/eg25/bg17/bg53/efff6g12/effff7eg26/",
  "eg20/effffeg13/bg23/3fff7f7fff7g23/eg151/7ffffcg11/dffff7g36/ag48/ag35/efcffcfffffdffd",
  "fefffffeffffffdffffefffdg23/eg61/effffffeeg13/6g35/dg23/efeg57/6fffffffeg12/e6g10/ceff",
  "ffdffffdffffffbbg94/bfffffe6fff7fffffffff7g27/bg46/b3g28/bg14/7g13/7"]

/-- Packed bitset 38 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask38 : Nat := sunMask% [
  "g18/eg66/6g29/7g22/eg14/eg17/7g27/7f6f6fffffffff6g15/6g29/7fff7g19/7g31/dfdg29/eg11/cg",
  "57/cfdfffffffffdg43/efffffefffffffbg106/effefeg18/bg11/affff7fffffffff6g17/7g26/ag16/e",
  "g19/6g11/efdfdfff7g17/dfdg21/7f7g13/7g43/eg33/efffcfffffeg17/cg23/cg13/eg29/eg37/eg11/",
  "efffffffcg39/7fdg47/6fffffffffefefffffffff7g11/5ffffffffdg18/bffffdg12/7f7g29/7g27/bff",
  "f7g18/d7f5f7g47/dfffffffbfff7g11/7g17/7g25/bfff5g23/7fffffff7g21/7g12/bffffeffffffe3g5",
  "8/affffeg17/eg12/e6f7g17/7g17/eg23/7g14/aafeg26/b3g25/7g155/dffffffffdffffffff5g27/7g7",
  "3/5g23/7g35/dg69/bg25/7fffffffff7g19/5g14/9ffdg38/beg43/4g20/eg16/cdffdg14/dffffcg66/e",
  "g22/edffdg56/e2f6g11/7g14/e6f6g41/6g165/7f7g45/6f7feg24/b2fffeg39/7g11/7g31/effffffbff",
  "ffefffffdffffffe7fffeg24/e7fffeg29/dg11/cg30/eg28/cfffffffag15/eg12/bbg45/cbffffeg48/d",
  "g16/7g25/bg57/7fffffff7g10/effcfdg21/effffffffeffef6g11/eg13/bg29/7fff6g23/eg151/7g21/",
  "7g25/2fff7g91/efcffffffffdffdfefffffeg15/dg23/eg61/effffffeefdg11/6g35/dg23/efeg15/efe",
  "g39/efffffffeg12/e6g21/dg24/b7fff7g72/bfffffe6fff7fffffffff7g27/bg17/7f7f7g25/3fff7g39",
  "/7g11/7f7"]

/-- Packed bitset 39 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask39 : Nat := sunMask% [
  "g18/eg38/6f72afff7f7f6ffffffff7ff7f7f6f6f7g18/77fffff3f7g11/7ffffffffeg12/efefeffffffd",
  "fffff5ff5f6ffffff9g17/77f6f69efcfffff4f6ffffff7ffff7f2g22/9g30/6f5f6g27/dfdg33/cfcffff",
  "fcg41/eg17/cfffffffffdg13/7g29/eg13/bfffeg23/7g47/dfbfffdg24/effeg14/bffffeg12/2ffff72",
  "ffef6fffeffffffff7fffff6ff6g20/2ffffeaffeg13/eg18/76f6ffffffffcfffff5ff7g32/affffff7f4",
  "g14/37g22/8g20/cfffbffff67f5g21/efffcfffffefffffffefffeg19/efffffffffcg13/eg29/eg39/eg",
  "11/cfff5f4g33/df7fff5f5fffffffff7f7g33/7g13/efffffffff5fffffffff7f5f7g25/bg17/7f7fffbf",
  "ff7g12/7ffffffff7g20/57ffff7bf7g20/57f5f7fffffffef5f4fffffffefcg33/bfff6fafcfffff6f6g1",
  "1/7faf7f7g25/bg13/efffefffefff7f7ffffffeeg46/eafffffefffdfffffdg36/8fffffeg18/afffdg12",
  "/eeg52/eefefffffeg14/aafeg26/bbg17/eg160/77f5ffffffffdffffffff5ffffffffbbg17/3f7fffbg1",
  "6/7ff7g26/53g19/5ffdbg17/7f7g14/7ff7f5fffffffbg16/37g11/7f7g11/7g26/33ffffbbg34/67g10/",
  "eefffffff5ffffffffaeg22/3g23/aefeg20/6g20/4ffffffff6ff7ffffffffeffffcg11/cdffdg35/cfcg",
  "48/eg23/dffdfffffffff7g29/ag17/2f6fffbfefffff7g15/2f6g29/6g11/6fffbg160/77f7g44/bfffff",
  "3bg22/b3g43/7fffffffff7f7g11/dg44/e7feff8bfcfff7fcg14/e7feg20/8bfffffffeg11/effbbg17/e",
  "g10/cefffcfffffeg25/ag15/cg12/bbg45/cbbfffccffffeffffff7ff5fdg12/5ff5g29/7f7fffdfdg12/",
  "7ff7f7g24/7g23/dffffd5ff5f7ffffff77g10/effcfdg13/bfffeg12/6ffef6abfcfefffdf5g37/7fff6f",
  "7feg14/9bfffdfffdfeg11/eg29/eg17/7fffff6fffff6g17/6g23/6g37/7fffeg17/7g24/23fff6fffffe",
  "f7fffeg12/67fff6g19/bfff7g17/eg19/efcfcffffffdffdfcfffffcg30/aefefffffcfcg13/eg22/cfff",
  "ffbg16/edeffffeefdfefffffffff6f6g51/df4fff6f6g15/efeg23/7g23/cfffffeffffff66fff7g42/33",
  "fff7g18/7g36/7g17/bfffd66fff7g11/7g15/7f7fffffffag17/7f7f7fbfff7fff5f7fffffffff7f7f3ff",
  "f7g19/bfffffff6g11/4fffffffff7f7f7"]

/-- Packed bitset 40 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask40 : Nat := sunMask% [
  "g57/6f7fffffff7f6g15/6f6f7g25/3g13/7g38/5g11/9g48/7g22/dg98/efffffffcg59/cfffffffffdg2",
  "00/7ffff7g24/7g23/3fffffbg56/7g39/7f4g15/7g43/efffffffff7f5g21/efffcg47/cg43/eg51/cfff",
  "dg35/dfffff5f5g59/efffffffff5g39/bg19/7g105/eg35/bfff6g11/6g17/7g25/bg21/efffff7g54/eb",
  "g15/dg36/9fffffeg92/eg20/eefeg26/bbg190/dffffffff5g27/7g52/57g19/5g41/7g39/7g41/3g53/e",
  "fffffff5g101/5g11/7g183/bg17/2f6fffffefffff7g59/6g356/e7g11/7g16/e7g22/bbg22/bg34/dg31",
  "/bg15/dg59/dbg35/5g83/7g29/5ffff7g21/dfdg35/7fffdfffffdf5g37/7fff7f7g16/bffffffffdg73/",
  "eg126/a3fff6g11/eg37/bg21/eg30/dffdfcg84/dg29/eeg67/dfffff6feg15/efeg47/eg60/33fff7g78",
  "/66fff7g27/7fffffffffbg17/7f7g27/7g23/bg19/4fffffffff7f7ff"]

/-- Packed bitset 41 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask41 : Nat := sunMask% [
  "g57/6f7fag19/7f7f6f7f7g25/3g64/bg71/bg98/eg67/cg143/dg174/efffff7g60/7g22/eg20/cffffff",
  "ffeg28/cg301/bg23/bg16/7g124/6g23/7fefff7g47/efffff7g55/bg149/efeg21/efeg27/bg199/5fff",
  "fffffbbg17/3g22/7ff7g26/73g19/5g123/3g61/5g101/5g195/bg17/afefffbfeg65/eg356/e7feg26/e",
  "7feg20/abg19/eg37/dg31/bg75/dbg35/7g34/7g18/7ffff7g24/7g34/7g21/dg15/bg23/bfdg45/7fff7",
  "f7g16/bg210/3fff6g25/7fff6g19/bfff7g17/eg33/dfeg84/eg30/efffeg63/dg23/efeg23/7g84/3bff",
  "f7g18/7g36/7g22/e6fff7g27/7fffffffffbg17/7f7fffbg19/7fff7g23/bg19/7fffffffff7ffff"]

/-- Packed bitset 42 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask42 : Nat := sunMask% [
  "g18/eg42/eg23/6g29/3g22/eg66/eg23/eg53/eg33/dg33/efefffffcg59/cfffffffffdg13/7g29/eg89",
  "/dg163/7f6g57/7g17/7g43/efffffffff7f5g21/efffcfffffefffffffeg33/cg13/eg29/eg39/eg17/eg",
  "39/7fdg45/7g13/efffffffff7g11/5f7g25/bg17/7f7fffffff7g21/7g29/7g21/7f5f7g11/5g47/7g11/",
  "7g17/7g53/7g55/bfffffffffdfffffdg78/eg54/efeg20/eafeg27/bg179/7f5g17/5g27/7g73/5g21/7f",
  "7g17/7g39/7g83/7g19/5fffffffffeg47/eg43/4g20/effffcg11/cfffdg37/cg48/eg26/dg39/ag17/2f",
  "6fffffefffff7g15/6f6g29/6g11/6g165/7f7g75/3g43/7g11/7g56/e7g11/7g16/e7g76/eg10/eg25/ag",
  "15/eg13/bg51/eg65/7fffffdg77/7fffffff7g13/dfdg35/7fffdfffffdf5g43/7g39/eg53/6fffff6g17",
  "/6g61/7g21/7g25/3fff6fffffff7fffeg13/7fff7g41/eg21/cfefffffffffdfeg45/eg61/effffffeg14",
  "/efeg51/dfcfffefeg15/efeg60/e7fff7g43/7fff7g55/7g23/6fff7g11/7g25/ag17/7f7f7fffff7g19/",
  "3fff7g27/6g11/6g11/7f7"]

/-- Packed bitset 43 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask43 : Nat := sunMask% [
  "g18/eg42/eg23/6g29/7g22/eg212/efeg65/cg53/eg91/bg172/eg66/7g43/cfffbffffeg28/cfffffeff",
  "fffffeg23/eg53/eg57/eg53/7g47/eg49/bg27/7g51/7g21/7fff7g59/7g23/7fffff7g53/7g55/bg77/b",
  "g71/efeg21/efeg27/bg17/eg181/5g27/7f7g23/7g47/5g43/dfffffffbg133/5fffffffffeg47/efeg41",
  "/5g195/ag17/afefffffeg23/eg398/e7g28/e7g87/eg141/5g31/7g21/7g61/7g21/dg15/bg77/7g17/bg",
  "69/7g113/7g25/3fff6g25/7fff7g41/eg33/dfeg37/efeg67/eg11/eg65/6g21/eg115/7g55/7g23/6fff",
  "7g37/ag17/7f7f7fffff7g15/7f7f7fff7g27/7g11/7g13/7"]

/-- Packed bitset 44 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask44 : Nat := sunMask% [
  "f889e8ffffffaeabea8889c8g12/8f89c8aaeffa8899cfffffff9999dd8f8dc9a889c8affbc8f889dd9ff9",
  "dfebabeacfedcccccfccffffffd9f9d989bdf8fffffffaabeab4ff40ffffff80ff4890ff50f0ff50ffffff",
  "f8ffc8eeff7f88ff5g13/8fff419cffc8bfff4880ff5491ff5f9dffd980ff4080ff40ffffffd5ff55a3ff6",
  "2b2ff6fffffffd54546ffffff800140c00160f02150ffffff80814ffafbfa98094fffffffb3b3f79041f58",
  "ff9c8aff358a041549f115f8b0140b2a36280f140ffffffd1f151ffffff900160a22362fcfffcffffffe44",
  "f44e44f44f46f54ffffffe4cf44f77f77fd5f5ffffffff55f55f44f45eeefeeefff4ffddfddf75f5ffd4f4",
  "4e4ef44e6ffe6fffffff5ff75e55f44f44f44ffffffbf3366ffffffbfabeeaf2366fff376ffffffbfb377a",
  "f6b76af2b6fffffffbf3377af23f7bfebeeaff36eaf237ebfbbffbf337fafabeeaf2766fffffffff377af3",
  "7f6bf2366ef6766ff4160ffffffdfc544fff151ff315fffffffdff140ffffffdf094g19/df89d8fff74ddf",
  "215cffffffdf2140ffffffdff1g16/1540fff3f3ff2362ba8bc9ffffffa889c8a889c8faafd8fffffffddd",
  "ddaaeffeg13/99fffedfdcda8c9caaffbcaa8a9dcf999dfff8fc8a8a9c8a889f8fffffff9f9ffabbfeab8c",
  "fc8aaabea940144ffffff80054480016cf0a154ffffffc08144efeffe89094fffffff91155590014dff8ff",
  "cefffccc44d5491f15f990144882144a00544ffffffd9f9dd81f544d44554a2636f9889c8ffffff8001588",
  "00150f02f50ffffff93d159a2637388894fffffff93115788f1c1888fcaaff34880095493115fab2f62802",
  "16080f14fffffffd9f9d9811540980150fffffff22f63fffffff41f5191ff71f06f51fffffff0ff41e66f7",
  "7880f4fffffffb11f55a22f67888fcfefff4d911f55ffffff8f8fc18f2f41800ff1ffffffd1ff5181ff41d",
  "f4fc5a22fe3900f60ffffff880168ffffffff2170ffffffc4c566a263f2g12/911177a2236fccfdedaff36",
  "88889fc911f7fe90f60ecefec800f61ffffffd1f171c75564901160a2676ab2fb62ffffff810940814940f",
  "22951fffffff09b48e66f76880f4fffffff9119558149618889c8ffffff8409549999ffffffff88afcg13/",
  "dff951a33f629f0b40f26fe2d02144ffffffc22144c4294g13/caa9dcff7377c8a94ffffffff1315fd2214",
  "5faabeeeff3fcc02f5fffffffcff94cc02145c03154ffffffd1f355f13d45d8f144eaabee944944ffffffe",
  "4454f844140f4f150ffffff95df51eeeffefc494fffffff957355944141ffffffbfff5984415495715f8dc",
  "1c0846140864540ffffffd5f151957551944154ae6f62b22f62ffffff888fc8a00f40fffff4fffffff4cf4",
  "4a36f7288ff4fffffff959f5dc88fc9888fc8afff48911f5f911f5fb91f51802f60g12/d1ff51811f60900",
  "ff0a22f6a919371ffffffb5917191b171f1f171g12/b3f373999f7fffffff9195ffffffff9d99f9bff3799",
  "999fd91917f9991fff1b1f1f1b179ffffffd1f17f919571b3b373b3b373b04f60fffffff00f44800f42f02",
  "f50ffffff888f40aa6f7f88ffdfffffff913fd5ffffff888fc8afff6fc00f54d55f5f898fc8c0af40g12/d",
  "1ff55d55f44d00f42a62f6292ff40ffffff8af9cffaf140fff158ffffff8ff143a2f3f2fbff5fffffffb3f",
  "3f782f1418afdc8fff348ffffff93f15f8bf14182f14382f140ffffffd7f15183f5f092f140aff362ff8fc",
  "8ffffffffafefff8fc8g14/9fdg11/cfffffffff9fddff9fc9ffcfc8ffffccff8ffcff9fdfff9fc8ffafc8",
  "ff8fc9g10/ddffffcfff8fc8ffafea900f42ffffff888fc8af2f66f02f50ffffffc28f40g18/911ff5c44f",
  "45888fecffff6a822ff5d15f5f890f4080af41800f44fffffff1ff75a11f40904f50a26f72902141ffffff",
  "a32ff2800140f2a152ffffff809141a263728ff94fffffff9111f5a22363888fe9efffccc4475491115f89",
  "214080af4f800350ffffffdbf9d981f544900550a62363f66766ffffff8f03418f0340f02358ffffffafab",
  "eae667768a0b5ffffffff11f55a22367888bccaff3c8800354d3135f890350ffffffaa2362ffffffd1f351",
  "811740d003c0aa6363f22f7affffff821f40822f43f22f50fffffff6ef66aa6f738a0f4fffffff931f758a",
  "0f458a8ff8ffffff92ff54931f5f8b0f41faafc88f1f70ffffffd3ffd98f9fdfd64f44a22f62bf236affff",
  "ffaa2363ee6767fa2372ffffffeee766ea63f2aaabefffffffbb3377ee6767aabbeaaff36afaabfebbbbff",
  "efe7f6ffffffaaf362g13/b3762ba3363aa2362g144/b40144ffffff8f054f8001c4f8a154ffffff9ff144",
  "a2637689096fffffffb151d5840f4d8c89ccbff3fd80915493115f991155c46544808344ffffffd1f55585",
  "f544d44544a32b67g12/cfa9efefabeaffa9f8ffffffff89e8bffbfbff89efffffff9f99fd8f8be9cfcdec",
  "affbe88f89fc9f99ffff89e8ffffffcff9e8ffffffdff9ffbfbfeaffffffafabeb908169fffffff22b6a80",
  "f1faf8a9f8ffffff808568a2637a88096fffffffb1117d8f0169f889e8eff76c81017cbf117f8b1168c021",
  "f8g12/d1f179ffffff90156cffffff9d0144ffffff881150fffffff8f9d8ffffff888140ee6776888dffff",
  "ffff9911d5cc6f45dccfccefff4889015c99355f9911518821408c0140fffffff9f9d9ab376298f148aaaf",
  "fbg12/9191f1b3b3fbf1b1f9ffffff9191f1bff3f3ddddffffffffb3b3f791f1f1f99ff9fff3f99199f591",
  "d1ff9f91f191b1ff9195f1fffffff9fbf993bff59195f1b3b3f3"]

/-- Packed bitset 45 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask45 : Nat := sunMask% [
  "9889c8ffffffaaabea8889c8g12/8f89c8aaebfa8889cfffffff9999dd8f89c98889c8affbc8f889dc99f9",
  "dfababeacfedcccccdccffffffd9f9d9899df8ffffffaaabea90ff40ffffff80ff4080ff40f0ff50ffffff",
  "f8ffc8e6ff7f88ff4g13/8fff4188ffc8afff4880ff5491ff5f99ffd980ff4080ff40ffffffd5ff55a3ff6",
  "2b2ff6fffffffd44544ffffff800140800140f02150ffffff80814faaebfa88094fffffffb333778001f18",
  "ff9c8aff3488001549f115f890140a2236280f140ffffffd1f151ffffff900140a22362fcfffcffffffe44",
  "f44e44f44f46f54ffffffe4cf44f77f77fd5f5ffffffff55f55e44f45eeefeeefff4ffddfddf55f5fed4f4",
  "4e46f44e6ff66fffffff5ff55e55f44f44f44ffffffbf2366ffffffafabeeaf2366fff376ffffffbfb377a",
  "f6376af2b6fffffffbf3377af23f7afabeeaff36eaf2376bfbbffbf3377afabeeaf2366fffffffff377af3",
  "7f6bf2366ef6766df0140ffffffdf4544dff151ff215fffffffdff140ffffffdf094g19/df89c8fff74cdf",
  "0154ffffffdf0140ffffffdff1g14/df1540fff373ff2362b889c8ffffffa889c8a889c8f8afd8fffffffd",
  "ddddaaebfag12/b99fddecfdcda889c8affbc8a889dcb999dfa98fc8a8a9c8a889f8fffffff9f9dfabbfea",
  "b88fc8aaabea900144ffffff800144800144f02154ffffff808144eeeffe88094fffffff911155800145ff",
  "8ffceff74cc4455491f15f890144802144800144ffffffd9f9dd81f544d44544a2236f9889c8ffffff8001",
  "40800140f02f50ffffff919151a2637288094fffffff91115580f141888fc8aff34880015491115fab2f62",
  "80214080f14fffffffd9f9d9811540900140ffffffb22f63fffffff00f4191ff51f02f51fffffff0ff41e6",
  "6f77880f4fffffff911f55a22f63888fcfefff4d911f55ffffff8f0f418f2f41800ff1ffffffd1ff5181ff",
  "41df4f45a22f63900f60ffffff800160ffffffff2170ffffffc4c564a26372g12/911175a2236fccfdecaf",
  "f3688889fc911f7f890f60ccedec800f60ffffffd1f171c55564900160a22362b2fb62ffffff8009408009",
  "40f02950fffffff08940e66f76880f4fffffff9119558009418889c8ffffff8009549999dfffffff88afcg",
  "13/dff951a33f629f0940a22b62d02144ffffffc02144c0214g13/c8a9ccf37377c8294fffffffd1315fc0",
  "2145eaabeeeff3fcc02f5fffffffcff144c02144c02144ffffffd1f155c13544d0f144eaabee944140ffff",
  "ffc4454f844140f4f150ffffff95df51eeeffefc494fffffff955155844141ffffffbfff5984415495515f",
  "8d4140846140844140ffffffd5f151955551944140a66f62b22f62ffffff888fc8800f40fffff0ffffffc4",
  "cf44a26f7288ff4fffffff911f55888fc9888fc8afff48911f5f911f5f991f51802f40g12/d1ff51811f40",
  "900ff0a22f62919171ffffff919171919171f1b171g12/b3f373999f7fffffff91917fffffff9999f9bff3",
  "799999fd91917f99917f91b171919171ffffffd1f17f919571b3b373b3b373900f40fffffff00f40800f40",
  "f02f50ffffff808f40a26f7f88ff4fffffff911f55ffffff888fc8afff4f800f54d55f5f898fc8802f40g1",
  "2/d1ff51c55f44900f40a22f6292ff40ffffff8af9cff2f140fff150ffffff8ff140a2f3729bff5fffffff",
  "b3f37782f1418af9c8aff348ffffff93f15f8bf14082f14082f140ffffffd3f15183f5f092f140aff362ff",
  "8fc8ffffffffafefff8fc8g14/9fdg11/cfffffffff9fddff8fc9ff8fc8ffffc8ff8fdcff9fdfff8fc8ffa",
  "fc8ff8fc8g10/d9ffffcfff8fc8ffafea900f40ffffff888fc8af2f62f02f50ffffff808f40g18/911ff5c",
  "44f45888fc8afff6a800ff4911f5f890f40802f40800f40ffffffd1ff51811f40900f40a22f62900140fff",
  "fffa22ff2800140f02150ffffff808140a263728ff94fffffff9111f5a22363888fc8efffccc4455491115",
  "f890140802f4f800140ffffffd9f9d981f540900140a22362f66766ffffff8f03408f0340f02350ffffffa",
  "aabeae66776880b4fffffff911f55a22363888bc8aff34880035491135f890340ffffffa22362ffffffd1f",
  "351811740900340a22362b22f62ffffff820f40820f40f22f50ffffffe6ef66a26f728a0f4fffffff931f5",
  "5820f418a8ff8ffffff82ff54931f5f8b0f40faafc88f0f40ffffffd3ff518b9fcfd64f44a22f62ba2362f",
  "fffffaa2362ee6766fa2372ffffffeee766aa6372aaabefffffffbb3377ee6767aaabeaaff36aaaabfebbb",
  "bffef67f6ffffffaaf362g12/ab3762ba2362aa2362g144/900144ffffff8f014f800144f02154ffffff8f",
  "f144a2637688094fffffff911155800f458889ccbff3fd80015491115f991155c46544800144ffffffd1f1",
  "5581f544d44544a22366g12/8f89efafabeaffa9f8ffffffff89e8bffbfbff89efffffff9f99fd8f89e9cf",
  "cdecaffbe88f89fc9f99ffff89e8ffffff8ff9e8ffffffdff9ffafbfeaffffffafabea900168ffffffa223",
  "6a80f1f8f8a9f8ffffff808168a2637a88096fffffff91117d8f0169f889e8eff76c80017c9f117f890168",
  "8021f8g12/d1f179ffffff900168ffffff980140ffffff880140fffffff8f9d8ffffff888140ee67768809",
  "ffffffff991155cc4f45cccdccafff4888015499115f991151882140880140ffffffd9f9d9ab376298f140",
  "aaabeag12/9191f1b3b3f3f1b1f1ffffff9191f1b3f3f3ddddffffffffb3b3f791f1f1999ff9bff3f99191",
  "f59191ff9f91f191b1ff9191f1ffffffd9f9f9919ff19191f1b3b3f3"]

/-- Packed bitset 46 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask46 : Nat := sunMask% [
  "f889e8ffffffaeabea8889c8g12/8f89c8aaeffa8899cfffffff9999dd8f8dc9a889c8affbc8f889dd9ff9",
  "dfebabeacfedcccccfccffffffd9f9d989bdf8fffffffaabeab4ff40ffffff80ff4890ff50f0ff50ffffff",
  "f8ffc8eeff7f88ff5g13/8fff419cffc8bfff4880ff5491ff5f9dffd980ff4080ff40ffffffd5ff55a3ff6",
  "2b2ff6fffffffd54546ffffff800140c00160f02150ffffff80814ffafbfa98094fffffffb3b3f79041f58",
  "ff9c8aff358a041549f115f8b0140b2a36280f140ffffffd1f151ffffff900160a22362fcfffcffffffe44",
  "f44e44f44f46f54ffffffe4cf44f77f77fd5f5ffffffff55f55f44f45eeefeeefff4ffddfddf75f5ffd4f4",
  "4e4ef44e6ffe6fffffff5ff75e55f44f44f44ffffffbf3366ffffffbfabeeaf2366fff376ffffffbfb377a",
  "f6b76af2b6fffffffbf3377af23f7bfebeeaff36eaf237ebfbbffbf337fafabeeaf2766fffffffff377af3",
  "7f6bf2366ef6766ff4160ffffffdfc544fff151ff315fffffffdff140ffffffdf094g19/df89d8fff74ddf",
  "215cffffffdf2140ffffffdff1g16/1540fff3f3ff2362ba8bc9ffffffa889c8a889c8faafd8fffffffddd",
  "ddaaeffeg13/99fffedfdcda8c9caaffbcaa8a9dcf999dfff8fc8a8a9c8a889f8fffffff9f9ffabbfeab8c",
  "fc8aaabea940144ffffff80054480016cf0a154ffffffc08144efeffe89094fffffff91155590014dff8ff",
  "cefffccc44d5491f15f990144882144a00544ffffffd9f9dd81f544d44554a2636f9889c8ffffff8001588",
  "00150f02f50ffffff93d159a2637388894fffffff93115788f1c1888fcaaff34880095493115fab2f62802",
  "16080f14fffffffd9f9d9811540980150fffffff22f63fffffff41f5191ff71f06f51fffffff0ff41e66f7",
  "7880f4fffffffb11f55a22f67888fcfefff4d911f55ffffff8f8fc18f2f41800ff1ffffffd1ff5181ff41d",
  "f4fc5a22fe3900f60ffffff800168ffffffff2170ffffffc4c566a263f2g12/911177a2236fccfdedaff36",
  "88889fc911f7fe90f60ecefec800f61ffffffd1f171c75564901160a2676ab2fb62ffffff810940814940f",
  "22951fffffff09b48e66f76880f4fffffff9119558149618889c8ffffff8409549999ffffffff88afcg13/",
  "dff951a33f629f0b40f26fe2d02144ffffffc22144c4294g13/caa9dcff7377c8a94ffffffff1315fd2214",
  "5faabeeeff3fcc02f5fffffffcff94cc02145c03154ffffffd1f355f13d45d8f144eaabee944944ffffffe",
  "4454f844140f4f150ffffff95df51eeeffefc494fffffff957355944141ffffffbfff5984415495715f8dc",
  "1c0846140864540ffffffd5f151957551944154ae6f62b22f62ffffff888fc8a00f40fffff4fffffff4cf4",
  "4a36f7288ff4fffffff959f5dc88fc9888fc8afff48911f5f911f5fb91f51802f60g12/d1ff51811f60900",
  "ff0a22f6a919371ffffffb5917191b171f1f171g12/b3f373999f7fffffff9195ffffffff9d99f9bff3799",
  "999fd91917f9991fff1b1f1f1b179ffffffd1f17f919571b3b373b3b373b04f60fffffff00f44800f42f02",
  "f50ffffff808f40aa6f7f88ffdfffffff913fd5ffffff888fc8afff6fc00f54d55f5f898fc8c0af40g12/d",
  "1ff55d55f44d00f42a62f6292ff40ffffff8af9cff2f140fff158ffffff8ff143a2f3f2fbff5fffffffb3f",
  "3f782f1418afdc8fff348ffffff93f15f8bf14182f14382f140ffffffd7f15183f5f092f140aff362ff8fc",
  "8ffffffffafefff8fc8g14/9fdg11/cfffffffff9fddff9fc9ffcfc8ffffccff8ffcff9fdfff9fc8ffafc8",
  "ff8fc9g10/ddffffcfff8fc8ffafea900f42ffffff888fc8af2f66f02f50ffffffc28f40g18/911ff5c44f",
  "45888fecffff6a822ff5d15f5f890f4080af41800f44fffffff1ff75a11f40904f50a26f72902141ffffff",
  "a32ff2800140f2a152ffffff809141a263728ff94fffffff9111f5a22363888fe9efffccc4475491115f89",
  "214080af4f800350ffffffdbf9d981f544900550a62363f66766ffffff8f03418f0340f02358ffffffafab",
  "eae667768a0b5ffffffff11f55a22367888bccaff3c8800354d3135f890350ffffffaa2362ffffffd1f351",
  "811740d003c0aa6363f22f7affffff821f40822f43f22f50fffffff6ef66aa6f738a0f4fffffff931f758a",
  "0f458a8ff8ffffff92ff54931f5f8b0f41faafc88f1f70ffffffd3ffd98f9fdfd64f44a22f62bf236affff",
  "ffaa2363ee6767fa2372ffffffeee766ea63f2aaabefffffffbb3377ee6767aabbeaaff36afaabfebbbbff",
  "efe7f6ffffffaaf362g13/b3762ba3363aa2362g144/b40144ffffff8f054f8001c4f0a154ffffff9ff144",
  "a2637689096fffffffb151d5840f4d8c89ccbff3fd80915493115f991155c46544808344ffffffd1f55585",
  "f544d44544a32b67g12/cfa9efefabeaffa9f8ffffffff89e8bffbfbff89efffffff9f99fd8f8be9cfcdec",
  "affbe88f89fc9f99ffff89e8ffffffcff9e8ffffffdff9ffbfbfeaffffffafabeb908169fffffff22b6a80",
  "f1faf8a9f8ffffff808568a2637a88096fffffffb1117d8f0169f889e8eff76c81017cbf117f8b1168c021",
  "f8g12/d1f179ffffff90156cffffff9d0144ffffff881150fffffff8f9d8ffffff888140ee6776888dffff",
  "ffff9911d5cc6f45dccfccefff4889015c99355f9911518821408c0140fffffff9f9d9ab376298f148aaaf",
  "fbg12/9191f1b3b3fbf1b1f9ffffff9191f1bff3f3ddddffffffffb3b3f791f1f1f99ff9fff3f99199f591",
  "d1ff9f91f191b1ff9195f1fffffff9fbf993bff59195f1b3b3f3"]

/-- Packed bitset 47 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask47 : Nat := sunMask% [
  "g145/dg10/dg12/dg11/bg10/edg16/8g23/bdg11/9fffffbg17/bfffffbg10/ddd5fffffffffdddffffff",
  "fffdf5ffffffffcfddfffffffffdfdg17/dffdffdg16/dfffcfddfffff7ffeg25/dfffeg19/5g23/dfffff",
  "7ffffddg17/dg17/dg10/d5ffffdg24/7ffffdg22/bg14/7ffffffffbfbfffffffffbfbg15/bfbg17/37ff",
  "bfffffff3fffffffffbfbg17/bfffffbg11/5g11/dg11/bg23/dg23/9g11/7g11/bg29/9g159/bff3g21/d",
  "g10/cbf9ffefffffaff9g14/ddg16/cfffffbdffffddf9fffff9fffbg17/dfffffdffffabffffbbfbfffff",
  "fffabg12/bg10/bfbffffffffabfbg14/bbfbffabg10/af3fffbf33ffff7g28/bbg17/3g11/5g11/7g15/e",
  "f7fffef9g21/efbfffffffffdf1fffffffffef9g11/bg23/dg11/3g10/b7g71/bfffffbfffff3g11/bg17/",
  "77fffffffffbg149/b33g32/cbb9ffff7ffffbb9g17/bfffbg10/cg11/cff9fffbf3ffeffbg16/3dfffbf9",
  "ffefffff9df9g21/df1g21/df9g14/bffbg14/8fffffbdffffcdfdfffdfdg21/df5ffffffffag149/dfdg1",
  "0/dfdfffffffffdf5g21/ddg21/ddddg16/dfffddddg29/5g14/bd5g10/d5g10/dg10/8f9fffaf7fffag23",
  "/8dg10/ef7fffff5fffcg30/d5ffffd9g21/eg23/affbffaffffffbg16/abfbfffbg16/bffbfffffffffbg",
  "23/bfffffbfbffafffffffbg65/9fffffdg11/9fffff9fffffbg11/bg33/df9fffffffffcfdg11/bffffff",
  "fffdg29/cfdfffcf9fffffffffdf3fffff5fffcg11/efbg17/1fffffdfffffffffdd75g34/ddg11/dg20/d",
  "ddg16/d77ffdd7dfffdg23/df5fffdddg10/77ffffffffdffbg22/bbffef7fffeb9bg14/efffffc99bffff",
  "ffffef77ffff33ffcdg10/ebfbg22/9bffeffffffbg11/bg35/bg16/cbffffdbg10/dg11/cffffffbg53/b",
  "7g29/7g29/bg11/bg22/bg18/3ffffbbffffbg151/5ffffffffeg14/5ffffffffdffdg26/cg26/7ffddfdf",
  "ffff5g50/cff9g11/9g10/d9ffbfffffffd9g14/cfdfffdfddffffffffdfdfffffdg15/eg29/affffff9f1",
  "g65/9ffffddg16/17ffff19fffdf5g27/dfdffffffffdd5fffffffffdf5g12/bffffffff8fddffef7fffa9",
  "ddg20/dddfffffffffcfdfffbdffffd959fff9f9g21/b77fffdfdffag17/99f9fffffffffdbg10/bbbffbf",
  "fffffdddg14/bg17/9f9bffbddbffdf9bfffdf7ffffbg22/dddffffffff"]

/-- Packed bitset 48 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask48 : Nat := sunMask% [
  "g156/dg35/eg17/9g23/bg12/bfffffbg17/bg43/7g23/dg40/dfffdfdg39/eg55/dg17/dg29/5g57/bg53",
  "/bg23/bg17/bfbg17/bg65/dg47/bg29/9g207/effdg44/dffffffffbfffbg28/ag31/bg42/bg22/bbffff",
  "7g29/bg59/7fffffdg21/efbg23/dg58/bg78/bfffff3g11/bg18/7g202/7g51/dg31/7g42/1g23/dg14/b",
  "ffbg26/dg32/5ffffffffbg176/5g44/dffdg16/dfffdfdg30/5g56/bfffffeg23/eg55/dg27/eg29/bg23",
  "/bffbg20/bg121/9fffffdg17/9fffffbg11/bg59/bg41/dfffef9g17/dg102/dg22/dg23/7g30/5g26/df",
  "fbg32/eg23/cb9bg16/bbffdg12/bfbg26/eg71/dbffffdbg22/dffffffbg84/7g64/bg18/bg318/9g11/b",
  "g22/ddg14/dfdfffdfddg62/ag74/bg22/9fffff9g57/dg31/7fffeffdg22/dg21/dfdg71/bg15/bg23/bg",
  "23/bffbg16/bg33/"]

/-- Packed bitset 49 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask49 : Nat := sunMask% [
  "g156/dg24/bg28/9g23/bg12/bfffffbg17/bg31/dg20/dfddg29/dffdffdg16/dg45/eg43/dg29/dg17/d",
  "g41/7g27/bg53/bg19/3fffbg17/bfbg17/bg41/bg47/9g53/bg195/dbfdg44/dg11/dff9fffffffffbg28",
  "/bbg30/bg59/3g41/bg41/7g130/bg78/bg17/bg18/7g194/dffdg44/cg11/dffdfffff7g65/1g38/bg29/",
  "dg32/5ffffffffbg176/5g44/dffdg20/dffdg29/5g50/9f9g33/8g11/ef7fffff7fffdg31/dg27/eg53/a",
  "bfbg20/bffbfffffffffbg23/bg10/bg73/9fffffdg11/9fffff9g17/bg59/bg39/dfdfffcf9fffffffffd",
  "f3fffff5fffdg85/dg35/dg17/7g63/dffbg22/bg34/b9bg16/b3ffdg12/bfbg26/eg71/dbffffdbg10/dg",
  "18/bg126/bg22/bg18/3g186/dffffffffdffdg26/cg29/dffdg59/9g11/9g10/ddg26/cfdfffdfddg10/d",
  "fffffdg45/ag74/9g22/37fffff9fffff7g50/dg14/bffffffff9ffdg32/dg17/bfffffdbf9g38/ag31/bg",
  "10/bg28/bg17/bffbffbffbfffffbg10/bg33/"]

/-- Packed bitset 50 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask50 : Nat := sunMask% [
  "g169/dg22/edg16/9g24/dg11/9g23/bg19/7g23/7g110/eg55/dg17/dg29/dg29/7g27/bg35/bg19/bg39",
  "/bfbg17/bg17/5g47/dg47/bg29/9g162/7g87/dfffffdfffffff9fffbg17/dg28/ag13/bg21/bg17/bfff",
  "ffbg19/bfffff7g29/bg59/7fffefdg23/bg21/ef9g47/3g89/bfffff3g11/bg17/77fffffffffbg244/cg",
  "41/efffff9df9g21/df1g38/bg24/dffffddfdg27/df5ffffffffbg149/dfdg24/5g21/dg22/ddfdg16/df",
  "ffddddg29/5g56/bfffffag23/eg55/dg27/eg29/bg103/bg65/9g23/9fffffbg11/bg59/bg45/efbg21/e",
  "g13/bg33/df7dg68/dg23/df7dg29/dg17/7g11/bg57/9bbg16/bbfffdg11/bfbg98/dfffffdbg22/cffff",
  "ffbg53/bg30/7g64/bg18/3g186/5g38/dg29/ddfffffffdg88/dg15/dfffffdffdg32/eg29/affffffbf7",
  "g88/9g10/dg40/df7g45/eg47/df7g39/eg17/bbfbfffffffffdbg15/bg23/bg24/ddbffdfdbg10/bg33/"]

/-- Packed bitset 51 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask51 : Nat := sunMask% [
  "g192/eg17/dg104/5ffffffffcfddg29/dg22/dg12/7g28/dfffeg43/dg29/dg59/7g53/bg11/bg17/bg29",
  "/7g11/bg17/bfffffbg137/bg198/dg65/9g50/eg35/eg18/bfbfffbg10/eg13/7g28/bbg41/7g17/7ffff",
  "fbg23/bg21/efdg11/bg23/dg22/bg78/bfffff7g11/bg17/77fffffffffbg184/dbf9fffffffffbg23/bg",
  "22/cffdffffffffeffbg21/bf9g35/5g68/dffdg29/5g185/5g44/dffdg16/dfffdfddg29/5g50/cf9ffff",
  "fffffeg23/eg19/7fffcg31/5fffff9g21/eg23/eg36/bg29/bg29/bfbffeg73/9g23/9g17/bg45/eg53/d",
  "fffffcfbg21/cg11/efbg71/dg33/dg23/df7dg29/dfffffdg23/bg22/bbffff7ffffbbg22/bbbg16/33g1",
  "5/bfbg98/dbffffdbg22/cffffffbg53/bg30/7g29/bg34/bg18/3ffffbbffffbg160/eg14/5ffffffffdf",
  "fdg26/dg29/dffdfffff5g76/d9g26/dfffffdffdg32/eg29/eg80/dg16/b7fffffdfffff5g29/dg44/dff",
  "dffffffffeg47/dffdg28/77fffffdffeg18/bfbg21/bfbg53/bg16/bg33/"]

/-- Packed bitset 52 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask52 : Nat := sunMask% [
  "ff9dfbfffffffeafebfe8dfbg14/adeffffffbfebfeg15/8dfffe8fcbfffffffffdffffffdfffafefffedf",
  "ffeffeg16/dfbg10/ebbffffaffffff9ffffa9ffffeffff57g10/efffffffbg17/9fff7f9fffebg12/bfff",
  "5fffffff9ffff2ffff7ag10/57g10/6fffffffd7c5feffffffeecd66cecffefee576ffffffd6c5fffefffe",
  "g20/c5f7cffdefffffffefefffffd77fffc566f6f7f6e6ff67fffffff7ff77fffffff6cf6eeeef67fefffe",
  "ffffffee4fd7eecffef66f5fffffffefcf7ef77f77g20/cf77g14/dfffffdf5fff4f56e6eff6g19/75f5ff",
  "fff5effffffbf3ffeffffffbfafeeaffffefffffeffffffbfb777ff6f76afafeg13/afa7f7ffefefffffff",
  "bf77ffbfbfffbf377fefefffaf3f66g10/7fbf3ffeff377fffef6fff5dfbffffffffdd77fffdfbffbg12/5",
  "66ffffffffafeg21/9dfbffffffff65g11/56g10/7g16/376afffffbffafeafa8g10/affeafafdcefaafda",
  "g13/eeffeg21/dfffacdebfffffffffdfffb9fdfff9fdffaadfefaaffag13/bbffffacfcbfaafeag18/9ac",
  "deefaedfefffffffac5e6ffeffebbg16/9ac7ffffdg11/4dffffffff9bcdee9feg21/97fdeef647feb2efe",
  "f9aedffffffffae2f7a9aadffff6fd2fffffff3f57bffffffeeefeg13/8afffbabafefffffffag11/ab2f6",
  "6822df2a2f7eg11/df93354afa277ag19/eff5bfffffff27f53g12/e77f77fabfeg13/eabf77eabfcfffff",
  "ffff5fffffffffdf9fdfcfbffff23ff3fffffff7ff57d3ff4bffdfcff2bff3f33ffafffffffa3f6ag10/73",
  "fffffff6f766f6f7f2g25/effeg14/7bf7ffb3f6efefffeff3f63fffffff7ff77f7776ff23f6af2ff6ag14",
  "5/2f7ffffffffeeff66eeffeg13/cafdfefff7f7faffeg16/777faffefffffffeg11/cffdeecafdffe2f7f",
  "6fffffff7ff77f3ff6ffaf56effffff9ecdfeg12/eefffaf6f5f2ffffffd7df73eeeffeffefeg13/beef73",
  "g18/b7ff7f8fcfe6ceedfeff6f67fffffff7ffffb7757ff6457fbffffbg144/d7dg11/ddf7fffdfffff5g1",
  "5/7f7f7g24/dfddg10/dffff7dfffdfd5fff7f7f7g13/7ffffd7d5fff7f7ffffffffbe4ffafffffffeafcf",
  "8eafcaf7ff53ffffff8e8f62aeefffaeg22/8fafcbffffffef6ffff77f5f8fffcfd7bff3g17/7d75f4efe8",
  "ffab6fff2b6fffaffffffeeffefffffeeg12/aff773b6fff2g18/aaf773feffeg13/b3f77fabffefaaffff",
  "f6f766g10/77b3f7fff3ff7fafff63ff8ffaffffffffafefff9fdg29/eg21/cfcbffffffffdfffff9fffff",
  "bfceffffffffafeg11/dfffffcfff8fcbffefef9ffffaffffffafafeaafafeeff2fd2g36/cfcff78f8feff",
  "fffffbf6fffff5fdf8f2fc6cfeff7af2ff6g12/bf1fcfff4ffebfffffb22ffbg12/aa8fcef2ff7affffff8",
  "f9ffbe66f7aafffeg13/aeeffb8a8febffffffefffffb3ff5f9b2f4e82afffa22f7ag12/93ff4ef64f5eff",
  "af6bf667feffffff8f0f438f8fdag12/afafeae66776eaag15/afff779b9fdfffffffbffffff3375fcf475",
  "6ffffffaa6762fffffff7ff57fffffffb8ffabfff73f22ffafffffffa1f63eaafebf22f7fffffffffef66g",
  "24/db9f7fdb9ffbg13/37f7fcbafeffaaffaef3f7g13/df9ffff64feff2af7ag12/ea2f63eeefeffa2ff2f",
  "ffffffeef67ef6ff2faafeg13/eeef7faabfebg18/efeff6fffffffaff62g19/b3f7baaafeag144/b607ff",
  "ffffff8f1f4ffa8ffffaf557ffffff9ff567ffffffafafeg13/8e8f7f8e9defffffffbfd5ffb31f5f9b355",
  "7c6e5fffeafeffffffff7ff5797fd4g25/cfedffefeffefffdfeffffffffcdfeffffffffeg15/cfcfffdfd",
  "dg10/cdffffdfffffcdfeffffffeffffeg17/effffffefefffffa5fbffffffff2feaffffffffedfaffffff",
  "fff5eaff77ffffefeg15/adfbfffdefffffffff6fffffb7ffffbdeeff25fag27/5feffffff9fadffffffff",
  "8abd5g11/dfffffff8ea56ffe677fabag21/deefcg13/bb37df9bbd5f9bbdffae276g14/b376ffaf54faaa",
  "g15/bbbff3bbffffffbffbffffffb3f7f3bg23/bff7f3g12/bfffffbbffffbfb7f7fffffff7b7g14/bfbff",
  "ff7f7ffb7bff3"]

/-- Packed bitset 53 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask53 : Nat := sunMask% [
  "ff9dfbfffffffeafebfe8dfbg14/adeffffffbfebfeg15/8dfbfe8fcbfffffffffdffffffdfffafefffedf",
  "ffeffeg15/bdfbg10/ebbffffaffffff9ffffa9ffffaffff57g10/efffffffbg17/9fff7f9fffebg12/bff",
  "f5fffffff9ffff2bfff72g10/57g10/6fffffffd7c5feffffffcecd66cecffef6e576ffffffd6c5fffefff",
  "eg20/c5f7cffdefffffffefefffffd77fffc566f6f7f6e6ff67fffffff7ff77fffffff6c76ee6ef67fefff",
  "effffffee4f57eecffef66f5fffffffefcf76f77f77g20/cf77g14/dffff75f5fff4f56e6eff6g19/75f5f",
  "ffff5effffffbf3ffeffffffbfafeeaffffefffffeffffffbfb777ff6f76afafeg13/afa7f7ffefeffffff",
  "fbf77ffbfbfffbf377fefefffaf3766g10/77bf3ffeff377fffef6fff55fbffffffffdd77fffdfbffbg12/",
  "562ffffffffafeg21/9dfbffffffff65g11/56g10/7g16/376afffffbffafeafa8g10/affeafafdcafaafd",
  "ag13/eeffeg21/dfffacdebfffffffffdfffb9fdfff9fdffaadfafaaffag13/bbffffacfcbfaafeag18/9a",
  "cdeefaedfefffffff2c5e6ffeffebbg16/9ac7ffffdg11/4dffffffff9bcdee9feg21/93f5eef647feb2ef",
  "ef9aadffffffffaa2f7a9aadffff2f52fffffff3f57bffffffeeefeg13/8afff3abafebffffffag11/ab2f",
  "668225f2a2f76g11/df93354afa277ag19/eff53fffffff27f53g12/e77f77fabfeg13/eabf77eabfcffff",
  "fffff5fffffffffdf9fdfcf3ffff23ff3fffffff7ff57d3ff4bff5fcff2bff3f33ffafffffffa3f6afffff",
  "ffff773fffffff6f766f677f2g25/effeg14/33f7ffb3f66fefffeff3f63fffffff7ff77f7776ff23f6af2",
  "ff6ag145/2f7ffffffffeeff66ceffeg13/cafdfefff7f7faffeg16/777faffefffffffeg11/cffd6ecafd",
  "ffe2f776fffffff7ff77f3ff6ffaf56effffff9ecdfeg12/aefffaf6f5f2ffffff97df73eeeffeffefeg13",
  "/beef73g18/b7ff7f8fcfe6ceedfeff6f67fffffff7ffffb7757ff6457fbffffbg144/d7dg11/ddf7fffdf",
  "ff7f5f7g13/7f7f7g24/dfddg10/dffff7d7ffdfd5fff7f7f7g13/7ffffd7d5fff7f7ffffffffb64ffafff",
  "ffffe2f4f8eafcaf7ff53ffffff8e8f62aeefffaeg22/8fafcbffffffef6ffff77f5f8fffcfd7bff3g17/7",
  "d75f4efe8ffab6fff2b2fffaffffffaaffefffffeag12/aff773b6fff2g18/aaf773feffeg13/b3f77fabf",
  "fefaafffff6f766g10/77b3f7fff3f77bafff63ff8ffaffffffffafefff9fdbg28/eg21/cfcbffffffffdf",
  "ffff9fffffbfceffffffffafeg11/dfffffcfff8fcbffefef9ffffaffffffafafeaafafeeff2fd2g36/cfc",
  "ff78f8fefffffffbf6fffff5fdf8f2fc6cfeff7af2ff6g12/bf1fcfff4ffebfffffb22ffbg12/8a8fcaf2f",
  "f7affffff8f9ffba66f7aafffeg13/aaaffb8a8febffffffefffffb3ff5f9b2f4e82afffa22f7ag12/93ff",
  "4ef64f5effaf6bf667feffffff8f0f438f8fdag12/afafeae66776aaag15/aff7779b9fdfffffffbffffff",
  "3375fcf4756ffffffaa2762fffffff7ff57fffffffb8ffabfff73f22ffaffffffda1f63eaafebf22f7ffff",
  "fffffef66g24/db9f7fdb9ffbg13/33f7fcbafeffaaffaef3f7g13/df9ffff64f6ff2af72g12/aa2f63eee",
  "feffa2f72fffffffeef67ef6ff2faafeg13/eeef77aabfebg18/efeff6fffffffaff62g19/b3f7baaafeag",
  "144/b607ffffffff8f1f4ffa8ffffaf557ffffff9ff567ffffffafafeg13/8e8f7f8e9defffffffbfd5ffb",
  "31f5f9b3557c665fffaafeffffffff7ff5797f54g25/cfedffefeffefffdfeffffffffcdfeffffffffeg15",
  "/cfcfffdfddg10/cdffffdfffffcdfeffffffeffffeg17/effffffefefffffa5fbffffffff2feaffffffff",
  "adfafffffffff5eaff77ffffefeg15/a5fbfffdefffffffff6fffff37ffffbdeeff25fag27/5feffffff9f",
  "adffffffff8a3d5g11/dfffffff8aa56ffe677fabag21/deefcg13/bb375f9b355f9bbdffae276g14/b376",
  "ffaf54faaag15/bbbff3bbbfffffbffbffffffb3f7f3bff7g20/bff7f3g12/bfffffbbffffbfb7f7ffffff",
  "f3b7g14/bfbffff7f7ffb3bff3"]

/-- Packed bitset 54 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask54 : Nat := sunMask% [
  "g156/dg53/9g23/bg11/9g56/dg20/dfddg29/dffcffdg16/dffffff7g38/eg17/ef5g23/dg29/dg17/dg4",
  "1/7g27/bfbg51/bg19/77g20/bf3g17/bfffff37g22/ddg10/bg12/dg34/9dg10/7dg11/dg28/3g197/ddg",
  "26/dfdg17/5fffffffff9fffff9g31/77ffbg17/aeg12/7g10/bg28/baffffabbfffffffffag17/bag24/b",
  "g41/7g59/5g15/dfffffffbg29/bg16/bg78/bffffbg12/3g18/7ffff3g189/dffdg44/eg11/dffdffdeff",
  "fffff7g21/ef7g35/5g15/eg22/beg28/dfffffdefdg23/5fffef7ffbg164/dg11/5g44/dffdg20/dffdg2",
  "9/5g27/ebg21/dg35/cg19/7fffdfffffdg25/5fffffbffffeg16/eeg29/eg22/eefffffeg16/bbffffbbf",
  "fffbag34/bg19/bg59/dg11/dfffff9g17/bg45/ag53/dfdfff8fdfffffffffbf7fffff7fff9fffffdg31/",
  "7fffbg43/dffffeg22/eeffffefdfffffffffeg18/eg29/eg22/dg25/bg27/efffffdb9g16/bb7ffdff7ff",
  "fffffffbf7g22/bg22/e9g11/bg39/db9fffdb9g28/ag24/9g10/ebg29/bg39/efffffafbg34/bg24/3fff",
  "eeg160/eg14/5ffffffffdffdg26/cedg23/dfffdff5ffdef5g53/dg11/dg10/ddg26/cfdfffdfddg16/df",
  "fffffdg38/eg32/dg41/dfffffdg16/b7fffffdfffff5g29/7g20/dg23/9ffffffeg28/deg22/9bffff9bf",
  "fffff7g17/7fffffffffag31/bg10/bg46/bfffffbbffffbff7g10/b7g23/7ffffffff"]

/-- Packed bitset 55 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask55 : Nat := sunMask% [
  "g210/9g35/9g68/5g15/eg40/eg14/5fff7f7fff7g28/eg43/dg47/dg41/7g81/ag19/77g14/efffffbf3g",
  "17/3fffff37g34/bg59/7dg11/dg11/7g16/37g10/bg29/bg16/eg25/dg17/dg17/dfffbbg28/ebg41/dg9",
  "0/dg51/bg28/bbg35/7g24/37fffbbg95/5fffffffffdfffffdffffffbbg28/7bg100/bg12/bg18/7fff33",
  "ffff7g319/5g39/eg28/dg13/7g17/75fff677g179/5g75/7g25/5g50/dfffffeg53/dfffffdg25/dffffe",
  "bg52/eg23/eg28/bbffffaffffff7f7g17/7fff3g180/7g39/cg17/bf7fffffffff9fffffdfffffff7g17/",
  "5fffff7g45/9fffffeg23/eg17/eg11/9bffff8ffffffbg23/7ffffffbg41/bfffeg23/eg42/bg23/bg36/",
  "3g39/dbg42/3g17/9ffff77ffff6g30/3g15/eg23/eeg41/bg23/b3ffffeg184/9g29/8eg28/9bffffc7g6",
  "7/dg10/dg27/cg32/dg38/eg74/dg29/dfffff5g29/7g44/bffffffeg52/9bg12/7g17/7g10/eg30/bffff",
  "fffffbbffffbg41/bg11/bff7fffffffff7b7g16/bffffff7ffffbfff"]

/-- Packed bitset 56 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask56 : Nat := sunMask% [
  "g315/5g10/ddg29/dg22/d7fffff7fffff7g32/eg17/eg12/eg12/dfffff7g23/dg17/dg11/7g29/7g53/b",
  "g11/bg17/bg29/77g10/bg17/bfffff37g58/bg274/afdfffffffffbg17/eg88/eeg34/eg18/affffebg10",
  "/eg13/7g28/bbg41/7g17/7fffffbg23/bg11/dg11/dg11/bg15/dfffffffdg22/ag84/7ffffeffffffbg1",
  "8/7fffffffffbg184/dafdfffffffffag23/ag22/cffdfffaffffeag17/bfffffaf5g33/ef5ffffffffdfd",
  "ffffeg23/eg28/cfdg29/75fffe5g180/5g46/ddg16/dfffdfddfffff7g20/dff5g27/eg22/cf9ffffffff",
  "feeg22/cg19/7fffcfffffdg23/df5fffff9g21/eeg22/effffffeg23/efffffeg29/ag23/bfffffbg84/d",
  "g11/dfffffdg17/bg23/dg21/eg53/cfffffcfbg21/cfffffdfffffefbg58/eg10/dg29/eeffffcedfffff",
  "ffffeg11/df7fffdfffffeeg23/eg48/bfffff7ffffabg22/b9g17/77fffff7fffffffffag47/bg11/ag40",
  "/db9fffdb9g21/cffffffag24/9ffffedffffeg17/ag11/ag11/effffff7ffffag24/bg34/ag23/b3ffffa",
  "g160/eg14/5ffffffffdffdg26/ceg19/5ffffffffdff5ffdef5g50/eg25/ddg26/cfdfffdfddg10/dffff",
  "fdg15/eg29/eg32/dg11/dg35/dg17/7fffffdfffff5g29/5g44/cfbdffffffffefbg21/dg23/dffdfffff",
  "fffeg19/37fffffdffeg18/bg23/bg61/7g10/bg24/7ffffffff"]

/-- Packed bitset 57 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask57 : Nat := sunMask% [
  "g288/dfc7g23/5f7g17/eg21/7g14/efeg16/ef7f6g30/effff7g26/7fffffffffefcfffff7ff7g23/7g14",
  "/dg41/5g17/3ffeg23/effffffffbfffff6ff7g18/eff7g17/7g14/efefffefbg17/3ffeff3g11/5ffbg20",
  "/bg12/dg47/dg55/bg182/cdg29/7g34/eg24/dfeffffffffefffdeedg62/cafffbg30/df7df7ebg16/dfb",
  "dfaff3g34/b7ff7g14/7ff7g19/bfff7g14/dg22/bbg23/dffffbfffbff7ffeg23/7g13/efffag55/efffe",
  "ffbffbg14/7ffffafffffafffag288/dffdfeg19/ef5f6ffffffdfdfffeeeffeg19/efff7g38/eg17/75ff",
  "fe45g152/dfdg24/5g17/7f7g38/dg18/7g20/dfd5fffff7g44/cfafffeeeg57/dfbg23/dffefe8g10/eff",
  "fag30/effffbfefff2g19/eg34/eeg29/bffffeffff3g289/eag22/afffeffffffeffffbg24/eeg16/eg17",
  "/efafffeaeffag17/efeeffffffffbg36/efaffbefeffeg61/bfffbg20/affffffffbfafffag19/abg11/e",
  "g27/dbg35/efffag18/df9g10/aeg29/3g10/eefffff6ffag19/eg41/afffbg19/b3ffffaeffag326/cdg2",
  "6/cg41/eg29/efefffffa5fbg39/7g89/5g44/efeffffff7g62/efag17/37fffff5ffffeg29/bg10/bfffb",
  "g27/7f3g38/bg24/7fffffffb"]

/-- Packed bitset 58 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask58 : Nat := sunMask% [
  "g290/77g23/7f7ffffffffeg11/6g14/7g20/efffff77ffff77f7fff7f7g26/effffffff7g25/dfffeg17/",
  "7fdg15/5g37/dfff4fffffeg13/dfff5fdg48/bbfffffff7ff3g12/3f7ffbbg17/bg10/33g10/bg17/37f7",
  "ffbbg10/5ffbg44/8g26/bg20/2ffag189/7g35/dfffffffff9g19/bfffffffcg13/dfffffdfff6fff9fcg",
  "19/dfff5fdg11/bfdfdfffffffffbfaffffffffeff2g14/effbfbg17/bf9f9fbg18/33ffff6fffff7df5fb",
  "fbg15/bbdf9g29/bffffffff7g17/7ff7ff1g14/5ffffffffbg23/9g11/9g20/7ffdffffffffbfb3ffbfff",
  "ffffbfbfbg43/bf3f7g21/bffffbffffffffbfffffffbbg17/77f7fffffffbfffbg145/bfbg33/bf9fffff",
  "ff7fbg19/9fdfbfbfeg21/9fefffffffbf9g19/5fbf9fffbfffefdfdfdg19/df5fcffffffffdg11/6g12/7",
  "fffdg23/d77fffdfdfeffffffffcdfeg13/d75g13/efbfffbfffffffbfffag11/dg14/effbfbg11/dfffdf",
  "9dff9ffeff8g13/dfffffddffff9fff9g25/dcffffffffafffffdg19/df5fdg17/7fddg12/5fffffffffdf",
  "dg15/dd7g11/7f7fdfdg17/5f5g29/effffffff6ffeffffffff8g35/affeffffffffefffff7ffffffffeff",
  "bff7g20/5fffff9ffffffff6g27/7g15/bfffbg13/bf3fffffffffbfffag15/7fffffffffbfffbg21/7fbf",
  "bfbfffffffaffbffbg32/dg26/dff9fffffeff8g14/9fffffbg11/8g23/dffffffffeg145/b35g25/affff",
  "fffb9bg21/bf1fffffbfbf9aff9ffffffffeffffdf3fff961faf9bg22/9f5fdf98dfffffffbff77g11/bff",
  "fffffffd77g10/abffff6ffffb8g10/dfffffbfbfff9abg10/e3ffff33fffd57fffffffffbebg27/bfffff",
  "bbffbfffffffbg15/affffffffeg22/bfffffb9ffffbbffbg14/dffffbaffbg26/9fffffcg22/bg24/efff",
  "fb6ffffbg24/bffag20/eff6fffffffbg17/b3ff3fbbffffbfff2g171/dfdfffffffffdg23/5f5g21/7fff",
  "ff7fffdf5f7fdf5fffdg21/7g41/affffffff8dfffffffbffcg20/dfffdfdffffffffefffffbffffffffaf",
  "ffffffffdfeg14/bg16/bf7fffffffffbg24/edfffbfffffb4g10/bf5ffffdffff9adg16/17fffffffffdf",
  "5g27/bfdg10/7g35/adg10/bg12/5g10/eg11/efffffbfffff33g10/b9g16/37fffff9g21/bfbfbfffffff",
  "ffdfbfffffffbfbg23/3fffffffbfbg18/dbffff91f3ffffffffbdg23/dffffffff"]

/-- Packed bitset 59 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask59 : Nat := sunMask% [
  "g291/7g23/7g70/7g35/eg58/dg53/dg23/dg66/bg47/3bg10/bg17/bfffffbbg10/5g47/8g47/2g192/7g",
  "87/dg13/9g21/dg42/eg22/bg17/bfffffbg18/bfffff6g28/bbg59/7fffff9g23/bg23/9g35/dg11/7g89",
  "/bg17/bg17/77fffffffffbg149/bg47/bg23/bg65/bfffffffdg23/5g71/dg29/5g185/5g21/dg23/dfdg",
  "16/dg16/dfdg17/5g142/dfffff9g144/bg10/bg65/9fffffeg17/9fffffbg11/8g179/7dg70/eg16/dfff",
  "fff6dfffdg23/dfdffffcdg11/7g11/bg28/effffb8g22/9abg16/bbffffdg10/bebg27/bfffffbg11/bg5",
  "9/bg83/bg29/b7g29/bg23/eg10/bg18/3fffffbffffbg253/dfffdg84/cg24/dg35/dg33/bf7fffffffff",
  "bg29/bfffffbg24/eg17/9g10/dg42/7g71/eg23/7g29/77fffffdg23/bg76/dbffffdbg10/bdg23/dffff",
  "ffff"]

/-- Packed bitset 60 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask60 : Nat := sunMask% [
  "g291/7g23/7f7ffffffffeg11/eg35/efffff77ffff77f7fffff7g35/7g29/eg97/dfffffdg57/7ffbg17/",
  "bg29/77g10/bg17/bfffffbg11/5ffbg44/bg26/bg20/7g192/7g35/dfffffffffbg47/dfff6fffdfeg19/",
  "dfffffdg11/bfdg13/bg49/bfdfbfbg24/6ffffffdg21/bbdfbg29/bg26/7ff7ffbg23/bg35/bg23/dffff",
  "ffffbff7ffbfffffffbfffbg92/bg17/77fffffffffbfffbg145/bg35/bfdfffffff7fbg19/dfffbg25/df",
  "efffffffbg25/dfffbfffefdfdg21/df5g10/dg11/eg40/d7ffffdfdg10/eg16/d75g185/5g19/7g25/dfd",
  "g16/dg14/7g21/5g31/eg20/8g53/7ffffffffefffff7g20/5fffff9ffffffff6g43/bfffbg55/bg27/bg1",
  "1/affbffbg32/dg29/9fffffeffbg14/dg17/ag32/eg173/eg44/eg23/effeg32/eg47/afffff6ffffbag1",
  "6/bfffff9ag22/d57fffffffffbeg28/bfffffbfffbfffffffbg59/bfffbg79/bg24/effffb6ffffbg24/b",
  "ffbg20/eff6fffffffbg17/bbffbfbbffffbfffag171/dg11/dg47/7fffff7fffdfff7fdfdg76/cdffffff",
  "fbffeg24/dg10/eg14/eg11/eg31/bf7fffffffffbg25/dfffbfffffbg23/dfdg17/7g41/dg46/edg34/eg",
  "11/eg11/7g29/77fffffdg21/bfffbfffffffffdfbfffffffbg33/bfbg18/dfffffd7f7ffffffffbg24/df",
  "fffffff"]

/-- Packed bitset 61 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask61 : Nat := sunMask% [
  "g291/7g23/7g64/77ffff7g239/bg12/3g34/33g10/bg17/37g64/bg47/3g192/7g101/bg21/dg89/bg18/",
  "7fffff6g10/bg17/bbg59/7fffffbg23/bg23/bg46/b7g58/bf7g45/bbg17/77g159/bg35/bg71/bg37/dg",
  "23/5g10/dg11/eg41/77g16/cg17/75g15/bg11/bg30/eg58/bg67/5g35/5g11/dg16/d7g17/dg17/5g40/",
  "eg11/ag35/ag53/dg78/3g29/7g35/7g305/7g59/7g10/eg18/7fffff7g29/7g29/bfffffffffdf7g10/ab",
  "ffffeg28/9abg22/d7fffffffffbebg33/bg11/bg59/bg23/bg59/bg24/effffb7g29/bg34/bg17/bbg198",
  "/dg23/5g29/7fffffffffdfdg76/8dg10/eg60/dg35/7fffffffffbg24/effffbg17/bffffffdffff9bg18",
  "/7g88/edg23/5g34/73g11/9g16/77g29/bg11/dg11/bg52/dfffffd3g10/bdg32/"]

/-- Packed bitset 62 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask62 : Nat := sunMask% [
  "g317/7g20/eg47/7ff7g71/eg17/7g17/7g125/7ffbg12/7f7g32/77g10/bg17/3g65/bg26/bg20/7g192/",
  "7g45/bg51/6g25/dg19/dg13/bg55/bg24/6fffff7dfffbg17/bbdfbg29/bg26/7ff7ffbg14/7ffffffffb",
  "g35/9g32/bfbfffbg103/bbg28/bfffbg145/bg35/bfdfffffffffbg51/efffffffbg29/bfffffdfdg21/d",
  "f5feffffffffdg11/eg40/d77g16/cffeg13/d75g15/bg11/bfffeg26/effffbg53/bg67/5g19/7g15/5g1",
  "1/dg16/d7g17/dg17/5g31/effffffff7g11/ag35/ag17/7ffffffffeffbg23/5g14/7g43/bfffbg15/7g2",
  "9/7fffffffffbg25/7fbg11/bffbffbg32/dg35/effbg14/dg196/bbg26/efffffffbg35/beffbg23/effb",
  "g22/bg15/bg38/afffff6ffffbag22/9ag23/77fffffffffbeg28/bffffffbffbg68/bffbg14/dfffffeg2",
  "9/9g28/bg24/effffb6ffffbg24/bffbg20/eff6fffffffbg17/bbffbfffffffbfffbg183/dg23/5f7g27/",
  "7fffffff7fdfdfffdg72/8dfffffffbffeg24/dg25/efffffffffdg16/bg28/bg25/dfffbfffffbeg22/df",
  "dg17/7g88/adg10/bg12/5g34/77g10/bdg16/37g27/bfffbfffffffffdfffffffffbg25/7g28/dffffff7",
  "f7ffffffffbdg32/"]

/-- Packed bitset 63 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask63 : Nat := sunMask% [
  "g290/57g21/b75f1fffffffa8dfffbfffbfe8g41/55ffff77f7fee7f2fffdfcg19/b77fffefff7g26/7g11",
  "/efffff7ff7g44/5g35/5ffdg14/37feg11/eg11/eg14/6ff7ffbg12/7f7ffffffffeg23/77ffffeffeffa",
  "ffeg14/3ffeff3ffffffffeff5ffag11/effffffff7g14/bffffffff9g26/bg20/7g44/2g157/bg24/cdfd",
  "fffffffb9g12/7f7ffffffff8ffdg20/dff7feadfcg21/dfcg13/a9dfffffffffefffag20/dffdffffffff",
  "8g12/7f7fffffffb8g23/7ff7ff7df5fbg18/bdf8fa07g25/bfffffffb7ff1g14/7ff7fbg15/5fffffffbb",
  "g34/b9ffdg17/dffdffffbfffbfb5ff8fffffffafffaffffffff7ff1ffffffffcffffaeffbg44/dg10/eef",
  "feff8ffdg14/7ffcfafffffafffag145/af7fefffffffafffeg19/afdfdfff7f7fag13/dfffffffffbg25/",
  "dfffffdfdfafdfdg17/dfff5fffafffefffdfeg19/ef5f6ffffffffdffffeeffffeeg14/7g26/7fffffddf",
  "7ffffffffcdfeg14/75fffecdfffefff6fa7g10/ag30/6ffffag24/cg23/7fffff3g28/e4g11/dffdg11/b",
  "fffffffff5fdg13/bf7f3ff9g12/5g10/9df9g14/d7g11/7f3fbbdfdg15/5fdfbfffffffff7fffffbfffff",
  "ffefffeffffffff7ffbffffffff8ffbfeeffffeg24/affbg14/7g11/bff3g20/5ffefe8ffffffff3feg11/",
  "eg27/bfaf7f3g15/7f7g27/7fffff7f7feg25/7fag11/3ff9ff8g32/9g26/dffffffffcff9g14/dg17/8g2",
  "3/9g154/bbg14/afffffffafffafffffffafffbg31/baffbg26/affffaeffeg17/efaaffffefffbg17/bg2",
  "0/affbff67fffa8g22/b8g23/57fffffffffaaffeg25/bfffbfebffag19/eg11/eeg35/9ffbg14/dfffffd",
  "g29/9ffffecffffeg17/bfffbffffffff6g11/effffb6ffffbg23/bbffbg23/7fffffffbg23/b3ffffbfff",
  "ag171/dfcfffffffffdfdffffffffeg12/5f5g26/75fffff5fffe65f4fefffdg15/dfcfe67g46/cdg10/cg",
  "23/ddg17/dg17/dfeg43/afffaffffffffedf8fffffffffdf9fb77fbfaag12/5g11/dfdg14/75fffffdg33",
  "/e75g25/afffffffffdf8ffffffffadf9fff7ffffag12/dfdffffffffeffdg14/77ffff7dg10/adfcg14/3",
  "7fffff5fffffffbg13/bfffbfffffffffdfbfffffffbfdfbfffff3g15/7fffffffffbg18/ddffffd7f7fff",
  "ffffbbdg23/5fffffffb"]

/-- Packed bitset 64 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask64 : Nat := sunMask% [
  "g290/77g22/77f7g19/eeg41/77ffff77f7fef7f6g26/7ffffefff7g47/7g113/eg11/eg17/7ffbg12/7f7",
  "ffffffffeg23/77fffffffeffbg17/bfffff3g11/5ffbg44/bg26/bg20/7g44/ag183/dfffffffffbg51/7",
  "fffdfeg21/dg15/bfdfffffffffefffag32/ag22/beg23/7ff7fffdf7fbg18/bdfbg29/bffffffff7ff7g1",
  "4/7ff7g17/7ffffffffbg35/bg23/dffffffffbfb7ffbfffffffafffbg85/effffffbg17/7g10/afffbg14",
  "5/bf7g33/afdfffffff7fag23/bg25/dfffffffffag25/5g11/dg21/ef5feffffffffdffffeeffffeeg41/",
  "7ffffffdg10/eg17/75g15/bg11/ag35/bg83/eg12/dg24/5g19/7g26/ddg16/dg12/7f7g21/5g19/bffff",
  "fffefffeg20/8ffffefffffeg24/affbg14/7g14/3g20/5fffff9ffffffff3g13/eg29/efffbg15/7g29/7",
  "fffffffffeg25/7fbg11/bffbffbg32/dg35/cffbg14/dg17/ag23/dg154/bbg22/afffeg43/baffbg55/e",
  "effffffffbg38/afffff6ffffaag22/b8g23/57fffffffffaeg35/bffbg19/eg12/eg35/9ffbg14/dg35/9",
  "ffffecffffeg17/bg12/eg11/efffff6ffffbg24/bffbg23/7fffffffbg23/b3ffffbfffag326/cdg10/eg",
  "23/ddg37/eg43/afffaffffffffedfefffffffffdfffffffffaag24/dg17/7fffffdg33/ef5g46/ag11/bg",
  "12/dg10/eg23/7g11/ag17/37fffffdg21/bfffbg19/bg25/7fffffffffbg25/7f7ffffffffbg24/7fffff",
  "fff"]

/-- Packed bitset 65 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask65 : Nat := sunMask% [
  "g290/57g22/75f7g62/dg12/7f6g26/77fffffff7g47/7g98/3ffeg23/eg17/7g15/7f7g38/effeg20/3ff",
  "eff3g11/7ffbg20/7g14/bg101/3g182/cg65/effeg21/dfeg14/9dg34/dg24/7f7g39/df7g20/bdfaff07",
  "g34/7ff7g17/7g17/7g68/dffffffffbfffffeg23/7g17/bg59/eg23/eg11/ag149/eg141/dfeg21/5feff",
  "ffffffdg26/7g62/75ffffcdfffffff7ff7g101/7g29/7g36/5g17/7f3g44/dg12/7g23/5g13/7fffffbg3",
  "2/affbg62/bff7g20/5ffeff8ffffffff3g41/bfffff3g17/7g65/ag11/7ffbffbg128/bg182/eg11/bg62",
  "/ag26/eg11/bg38/ag110/ag32/eg89/bg41/6g11/eg95/3ffffffffag326/eg131/edfeg15/7g47/7g41/",
  "5g35/dg10/effffff7g17/dg28/77g34/37fffff5g49/bg21/7g71/7fffffffb"]

/-- Packed bitset 66 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask66 : Nat := sunMask% [
  "g290/77g22/77f7g75/7f6fffffeg29/7g47/7g143/7g15/7f7g44/bg17/bfffffbg404/eg38/bdg13/bg8",
  "7/df7g20/bdfbg29/bffffffff7g17/7ff7g17/7g44/9g23/dffffffffbg110/bg32/bg183/dg95/dfffff",
  "ffefffdg23/5feffffffffdfffffeg47/7g17/cdfeg15/5g13/eff7g41/6g89/eg36/5g19/7g15/5g28/d7",
  "g11/7fffffdg17/5g13/7fffffbg11/effffffff7g11/ag65/bff7g20/dfffff9ffffffff7g47/3g15/7f7",
  "g27/7g35/7fbg11/7ffbffbg86/dg212/bg11/eg74/bg29/affffffffbg38/afffffeg65/ag35/bffbg32/",
  "eg53/dg35/9g53/efffffeg89/bffffffffag326/edg71/dg58/edg11/dg23/5g29/7g41/dg35/dg10/edg",
  "23/dg28/77g16/bdg16/b7fffffdg25/bg21/dg23/7g28/dg17/bdg23/dffffffff"]

/-- Packed bitset 67 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask67 : Nat := sunMask% [
  "g290/77g22/77g19/bg57/7feg26/77g55/7g83/dg14/bg60/7g64/3fffff3g11/7ffag20/7g116/3g182/",
  "cg65/bffcg23/dg14/bdg13/bg47/7g39/df5g21/dfdff37g25/bffffffff7ffdg35/5g65/dffdffffffff",
  "bffdg128/dg11/bg149/eg137/efffdfeg21/5feffffffffdg26/7g62/75g13/6ff7g101/bg29/7g36/5fd",
  "g17/3g44/dg12/7g23/5g13/7fffffbg20/7g11/ag65/bff7g20/5g62/7g17/7g65/bg11/7ffbffbg299/b",
  "g11/eg74/bg38/bg17/bg20/ag104/bfffffag32/eg89/bg41/6g11/eg95/3ffffffffag326/eg54/dg76/",
  "edg35/5g29/5g40/75g25/bfffffffffdfcffffffffeg24/dfdg26/77g34/37fffffdfffffffbg17/bg45/",
  "7g71/7fffffffb"]

/-- Packed bitset 68 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask68 : Nat := sunMask% [
  "20f1f766f7fffffff020f1fca8f9f575f5fffffff8eff9ffe2f1f362f3f46ff5f021f5fffffff22ff5ff24",
  "f1g13/1e0f1f060f5f022f1fffffff0f0f5fbbffdf2f2f3ff3373bebaebaffffff333f336227fe67667faf",
  "aebafffffffa2e3f2a2632f6f67f2f7672ffffff22f636f26732667676ffffff2f26b2222632baaebag12/",
  "aaaffbf22632020498ea8f98ffffff02f41f42051467667fffffff260450fa2c1f22af32c6f454021650ff",
  "ffff22f61222443fc6d454ffffff262632020450022450ffffff0f0f588accd9c66457f24f18f24f32ffff",
  "ff024ff0424f1f474f5f8acfb8f75f31fb7f1f22ff32ffffff465f54ffffff22ff108adf984e5f54ffffff",
  "8fcf98464fdf1f4f54ffffff0f4f599bdfd90f4f1f2a263aff2f32ffffff2a26f2eaafbe6ff6ffaaaeba2e",
  "2f33faae3f2aa6336ff6762a367ag12/7b773f6ffff6ffffffae6e322a26322a2632ffffffaf2f7aaabffb",
  "7f7777221418661410ffffff0a151042151f67767f8afc99171551fb3f3fff3ff246f45f131751ffffff62",
  "f610067410465554ffffff161410023490021510ffffff0f145afbbffb031412fabebafefcdcfffffffa9d",
  "98fa9dfcffdcdffb9d99fe9c98fabc9ffebebbfefefefabcd8fffffffafe98fadcf8fedcdcfffffffe9c9c",
  "fa9c98febebaffffffff9cdffa9ed9fedcdefffffff70418fffffff7f4ffff0514ffffffff8c98ffccffff",
  "7d1ff72672fffffff73458fffffff7f610g20/0491ff445ff71513fffffffff45cfffffff7041f8e8c9ae2",
  "0410ffffff02041fffffff47445f8a8c98060490fa2c5ff2263ff6f4540a1451ffffff26f6100654f1cedc",
  "feffffff579511030490020410ffffff0f0458afaeff02f4121b1f1b7f1f11ffffff9b9fbf5b1f155f5fdf",
  "ffffff1f1f11fbff1fbbbfbbdfff557f7f77ffffff7fff551f5f115f5f55ffffff3f3fff1b1f111b1f11ff",
  "ffff1f1f59dfdfdd1b1f13030f1a622f32g12/571f15475f5f9a8f98078f10faff9f222f3257ff55031f50",
  "ffffff22ff7fffffff465f7cffffff0e0f91028f100f1f10ffffff0f0f58aaffd9220f1282c41fe2441fff",
  "ffff82041fc205ffd7445ffa8c9f86041fff2c1fa2273fc6f45g13/efff5f82441fcedcffffffff860f1fa",
  "f041fa2f63fffffffff245f8a8cfff2c41f020f986e4f54g12/420f94474f5f8aaf98060ff0fa2f1f222f3",
  "246ff5446ff54ffffff22ff1f236f32567f56ffffff8e8f980a0f10222f32ffffffff1fffca8fd91f1f134",
  "f44fe66f4f6ffffff4f64de4645d647f4dfceccdececcdefe6cdf7666f646f4d66676f6ffffff66ffd6fff",
  "fff46f5f6ffffff464cd64644de5e44d6ffffff4f44dfceccdfffffff035418f3361fffffff03145c4f571",
  "c475c5fabbeba27141ffb3cffafbebaffffff03ff58ffffff23f61a8754184ff45cffffff07141813f6188",
  "31418g14/dcdda3367a120419720433ffffff92051156455d57445fba8f99161451fe6f5fffffff56f45d1",
  "21451ffffff3ff611164411565c5dffffff1616111204111bf511ffffff1f045fbbbffb564f573b3fbb6b0",
  "f90ffffff024f90d315954744df8aad99060494fa2c9f3377bf46ffd42236f2g12/8afc9846d4d4ffffff0",
  "60f90ffffff222490ffffffff04d88a8cf913959322ff3ag18/ca8f9cf7465f8f8fb9f60e10ffffff22263",
  "266f6f6121650ffffff22ff10424691465654ffffff8e8e9f420611420610ffffff8f46589b9fd90f2e16g",
  "144/131519665454ffffff021c1252151f47555fcade98171511fe7cff323632c6f454021456ffffff62f6",
  "90127f104e5475ffffff1e1410021430f2f510ffffff2f145a8a9cd9f6141faf2f3ae24f10fffffff20fd4",
  "f2ff76c76f7f8a8f98971f11ffffffa22ff2c6ff54861f5fffffffa2ff10a25f10c65fd4ffffff8fafd882",
  "cf18820f14ffffff8f0f58aacfd99f9f9bfffffffb9dfbffffffaa8c9fef8d9cffffffaa8c98aecc9cfaac",
  "9faaaebeeefefeafbefaffffffaafebabbdd99eedcdcfffffffeac98bbdd99aacc98ffffffaf8cd8ab8cf9",
  "bb9d9b02ff1a620418ffffff020c5042151fe7667f9acc98060550fb3f3f226fb246f454131d51fffffff2",
  "f61f8acc984654f4ffffff064418020410ca8ff8ffffff8f845a8a8cd9024416ffffff620c50ffffffaa8c",
  "98420d14474c5faacc99070c30fa2c3f223e32c7fc54021c50ffffffa2fe508adc984f5f54ffffff9f9d99",
  "f20c10f24c10ffffff0f2c589b9dd9faaebaff2f3aff2f36ffffffff6f32ffff3fff7f7fffafbaff2f32ff",
  "3f3fff2f33ffff76ff3ff2g10/3fff6f36ff7f76ffffffff2f32ff2f32ffffbag22/76024f1a620f10ffff",
  "ff021f104a0f144f5fdf8a8fd9060f51ffaf9f223fb247ff55825ff8g12/135f11465ff4ffffff068f10fa",
  "9f98222f32ffffff0f0f58ffffff830f1246f4fef644f6ffffff4645f6c65ffe6f6effceccfe4645f6ff6c",
  "ff6f6ff646f4f74656f6ffffff77f7f74644ffcedcfeg12/ceecfe4644f6ffffff4f64fefeccff4644f603",
  "24f8e22494g18/4764dfffffff063594fb3d9f2f26b2fef4d44234d0ffffff22f690f264904e74d4ffffff",
  "06649202a4ff8fae98ffffff2f26fa8aacd9022592220418664454ffffff320410ea8d9c6f667faaeffa26",
  "241ffb2f1f373f3366f55c623450ffffff22f7f2335f19665474ffffff761410ffffff220454ffffff2f26",
  "7fbb9dd9220412ffffffff26b2fffffff326bffeafbef7f6fffaeebafffffffa2ebff337b3f6f6f6f236f2",
  "fffffffff6b2f26eb2f676f6g13/baebaf3f6baffffffff26fafeeeffff26b2"]

/-- Packed bitset 69 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask69 : Nat := sunMask% [
  "20f1f666f7fffffff020f1fca8f9f575f5fffffff8eff9ffa2f1f222f3f46ff5f021f5fffffff22ff1ff24",
  "f1g13/060f1f020f1f020f1fffffff0f0f5f9bffdf2f2f3f33373beaaebaffffff3337336227f667667faa",
  "aebafffffffa2e3f22263266f67f2f3672ffffff22f632f26632667676ffffff2f2632222632aaaebag12/",
  "aaaefbf22632020418ea8f98ffffff02f41f42051467667fffffff060410fa2c1f222f3246f454021450ff",
  "ffff22f61002441f465454ffffff262632020410020410ffffff0f0f588a8cd9464456f24f18624f10ffff",
  "ff024ff0424f1f474f5f8acf98f75f11fb7f1f22ff32ffffff465f54ffffff22ff108acf98465f54ffffff",
  "8ecf98464f5f0f4f10ffffff0f4f589bdfd90f4f1f2a263a6a2f32ffffff2a26f2eaafbe6ff67faaaeba2e",
  "2f32fa2e3f2a26326ef6762a3672g12/3b773f6e7f76ffffff2e26322a26322a2632ffffff2f2f7aaaaefb",
  "7f7777021418621410ffffff02141042151f67767f8afc98171511fb3d1fff3ff246f45f131551ffffff22",
  "f610025410465454ffffff061410021410021410ffffff0f1458bbbffb021412fabebafedcdcfffffffa9c",
  "98fa9dfcffdcdffb9d99fe9c98fabc9ffabebafefefefa9cd8fffffffafe98fadcf8fedcdcfffffffe9c98",
  "fa9c98fabebaffffffff9cdffa9cd9fedcdefffffff70410fffffff7f4fff70514ffffffff8c98ffccdfff",
  "3d1ff72632fffffff71450fffffff7f610g19/70410f7445ff71511fffffffff458fffffff7041f8a8c986",
  "20410ffffff02041fffffff47445f8a8c98060410fa2c1ff2263ff6f454021450ffffff22f6100244f0ced",
  "cdcffffff171511020410020410ffffff0f0458afaefb02f4121b1f197b1f11ffffff9b9f9f5b1f155f5f5",
  "fffffff1f1f11fbff1fbbbfbb5fff557f7f77ffffff7fff551b5f115f5f55ffffff3f3fff1b1f111b1f11f",
  "fffff1f1f59dfdfdd1b1f13020f18622f32g12/531f15474f5f8a8f98060f10faff1f222f3257ff55021f5",
  "0ffffff22ff1fffffff465f54ffffff060f10020f100f0f10ffffff0f0f588affd9020f1282041fe2041ff",
  "fffff82041fc205ffc7445ffa8c9f86041ffa2c1fa2263fc6f45g13/e6ff5f82441fcedcdfffffff860f1f",
  "8f041fa2f63fffffffff045f8a8cdff2041f020f18664f54g12/420f14474f5f8a8f98060ff0fa2f1f222f",
  "3246ff5446ff54ffffff22ff1f226f32465f54ffffff8e8f98020f10222f32ffffffff0fff8a8fd91f1f13",
  "4644de66f4d6ffffff4644d64645d647f4dfceccdececcdefe6cdf6666f646f4d66676f6ffffff66ffd6ff",
  "ffff46f4d6ffffff4644d64644d64644d6ffffff4f44dececcdfffffff03141863141fffffff0314184315",
  "1c47545fabbeba07141ffb3cffabbebaffffff03ff58ffffff23f61803541847f45cffffff07141803f418",
  "031418g12/cfdcdd23363a120419720411ffffff12041156455557445f9a8f99160411fe6f5fffffff56f4",
  "55121451ffffff3ff611124411565455ffffff16041112041113f511ffffff1f045fbbbffb564f573337bb",
  "620f90ffffff020f905315954744df8a8c98060490fa2c9f3337bf46ffd42236f2g12/8afc984654d4ffff",
  "ff060f90ffffff020490ffffffff04d88a8cd913159322ff3ag18/ca8f9cf7465f8a8e98f60610ffffff22",
  "263266f676021650ffffff22ff10024610465654ffffff8e8e9f020610020610ffffff0f06589b9fd90f06",
  "12g144/131519665454ffffff02141042151f47545f8a9c98171511fe7cff22363246f454021450ffffff2",
  "2f610025f10465454ffffff061410021410f2f410ffffff0f14588a9cd9f2141faf2f3ae20f10fffffff20",
  "f10e2ff36c74f5f8a8f98971f11ffffffa22ff2c6ff54821f5fffffffa2ff10824f10c65f54ffffff8e8f9",
  "8820f10820f10ffffff8f0f588a8fd99b9f9bfffffffb9df9ffffffaa8c9fea8d9cffffffaa8c98ae8c98f",
  "aac9faaaebaeefefeaabefaffffffaafebabbdd99eedcdcffffffae8c98bb9d99aa8c98ffffffaf8cd8aa8",
  "cd9bb9d9b02ff18620410ffffff02041042051f67667f8a8c98060410fb3f3f222f3246f454131551fffff",
  "ff2f61f8acc984654f4ffffff0604100204108a8ff8ffffff0f04588a8cd9020412ffffff620c10ffffff8",
  "a8c98420d14474c5f8a8c98060c10fa2c1f222e3246fc54021c50ffffff22fe108acc98465f54ffffff9f9",
  "d99f20c10f20c10ffffff0f0c589b9dd9aaaebaff2f3aff2f32ffffffff2f32ffff3fff6f7fffafbaff2f3",
  "2ff2f3fff2f32ffff76ff3f72g10/3fff6f32ff7f76ffffffff2f32ff2f32ffffbag22/76020f18620f10f",
  "fffff020f10420f14474f5f8a8f98060f10faaf9f222f3246ff54021ff0g12/135f11465ff4ffffff060f1",
  "0fa8f98222f32ffffff0f0f58ffffff020f1246f4fe6644f6ffffff4644f6464ff66766ffceccfe4644f6f",
  "e6cff666ff646f4f64654f6ffffff77f7f74644ffcedcfeg12/ceccfe4644f6ffffff4f44fececcff4644f",
  "60224f8622490g18/4764dfffffff062490fb3d9f2f26b2f6f4d40234d0ffffff22f690f264904674d4fff",
  "fff0624900224ff8fac98ffffff2f26fa8aacd9022492220418664454ffffff220410ea8d9c67667faaaeb",
  "a26041ffa2f1f33373366f454221450ffffff22f6f0335f11665454ffffff260410ffffff220410ffffff2",
  "f267fbb9dd9220412ffffffff26b2fffffff226bffaafbef7f6fffaaebafffffffa2ebff337b3f6f6f6f23",
  "6f2fffffffff6b2f266b2f676f6g13/aaebaf2f6b2ffffffff26fafeeeffff26b2"]

/-- Packed bitset 70 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask70 : Nat := sunMask% [
  "20f1f766f7fffffff020f1fca8f9f575f5fffffff8eff9ffe2f1f362f3f46ff5f021f5fffffff22ff5ff24",
  "f1g13/1e0f1f060f5f022f1fffffff0f0f5fbbffdf2f2f3ff3373bebaebaffffff333f336227fe67667faf",
  "aebafffffffa2e3f2a2632f6f67f2f7672ffffff22f636f26732667676ffffff2f26b2222632baaebag12/",
  "aaaffbf22632020498ea8f98ffffff02f41f42051467667fffffff260450fa2c1f22af32c6f454021650ff",
  "ffff22f61222443fc6d454ffffff262632020450022450ffffff0f0f588accd9c66457f24f18f24f32ffff",
  "ff024ff0424f1f474f5f8acfb8f75f31fb7f1f22ff32ffffff465f54ffffff22ff108adf984e5f54ffffff",
  "8fcf98464fdf1f4f54ffffff0f4f599bdfd90f4f1f2a263aff2f32ffffff2a26f2eaafbe6ff6ffaaaeba2e",
  "2f33faae3f2aa6336ff6762a367ag12/7b773f6ffff6ffffffae6e322a26322a2632ffffffaf2f7aaabffb",
  "7f7777221418661410ffffff0a151042151f67767f8afc99171551fb3f3fff3ff246f45f131751ffffff62",
  "f610067410465554ffffff161410023490021510ffffff0f145afbbffb031412fabebafefcdcfffffffa9d",
  "98fa9dfcffdcdffb9d99fe9c98fabc9ffebebbfefefefabcd8fffffffafe98fadcf8fedcdcfffffffe9c9c",
  "fa9c98febebaffffffff9cdffa9ed9fedcdefffffff70418fffffff7f4ffff0514ffffffff8c98ffccffff",
  "7d1ff72672fffffff73458fffffff7f610g20/0491ff445ff71513fffffffff45cfffffff7041f8e8c9a62",
  "0410ffffff02041fffffff47445f8a8c98060490fa2c5ff2263ff6f4540a1451ffffff26f6100654f1cedc",
  "feffffff579511030490020410ffffff0f0458afaeff02f4121b1f1b7f1f11ffffff9b9fbf5b1f155f5fdf",
  "ffffff1f1f11fbff1fbbbfbbdfff557f7f77ffffff7fff551f5f115f5f55ffffff3f3fff1b1f111b1f11ff",
  "ffff1f1f59dfdfdd1b1f13030f1a622f32g12/571f15475f5f9a8f98078f10faff9f222f3257ff55031f50",
  "ffffff22ff7fffffff465f7cffffff0e0f91028f100f1f10ffffff0f0f58aaffd9220f1282c41fe2441fff",
  "ffff82041fc205ffd7445ffa8c9f86041fff2c1fa2273fc6f45g13/efff5f82441fcedcffffffff860f1fa",
  "f041fa2f63fffffffff245f8a8cfff2c41f020f986e4f54g12/420f94474f5f8aaf98060ff0fa2f1f222f3",
  "246ff5446ff54ffffff22ff1f236f32567f56ffffff8e8f980a0f10222f32ffffffff1fffca8fd91f1f134",
  "f44fe66f4f6ffffff4f64de4645d647f4dfceccdececcdefe6cdf7666f646f4d66676f6ffffff66ffd6fff",
  "fff46f5f6ffffff464cd64644de5e44d6ffffff4f44dfceccdfffffff035418f3361fffffff03145c4f571",
  "c475c5fabbeba27141ffb3cffafbebaffffff03ff58ffffff23f61a8754184ff45cffffff07141813f6188",
  "31418g14/dcdda3367a120419720433ffffff12051156455d57445fba8f99161451fe6f5fffffff56f45d1",
  "21451ffffff3ff611164411565c5dffffff1616111204111bf511ffffff1f045fbbbffb564f573b3fbb6b0",
  "f90ffffff024f905315954744df8aad99060494fa2c9f3377bf46ffd42236f2g12/8afc9846d4d4ffffff0",
  "60f90ffffff222490ffffffff04d88a8cf913959322ff3ag18/ca8f9cf7465f8f8fb9f60e10ffffff22263",
  "266f6f6121650ffffff22ff10424691465654ffffff8e8e9f420611420610ffffff8f46589b9fd90f2e16g",
  "144/131519665454ffffff021c1252151f47555fcade98171511fe7cff323632c6f454021456ffffff62f6",
  "90127f104e5475ffffff1e1410021430f2f510ffffff2f145a8a9cd9f6141faf2f3ae24f10fffffff20fd4",
  "f2ff76c76f7f8a8f98971f11ffffffa22ff2c6ff54861f5fffffffa2ff10a25f10c65fd4ffffff8fafd882",
  "cf18820f14ffffff8f0f58aacfd99f9f9bfffffffb9dfbffffffaa8c9fef8d9cffffffaa8c98aecc9cfaac",
  "9faaaebeeefefeafbefaffffffaafebabbdd99eedcdcfffffffeac98bbdd99aacc98ffffffaf8cd8ab8cf9",
  "bb9d9b02ff1a620418ffffff020c5042151fe7667f9acc98060550fb3f3f226fb246f454131d51fffffff2",
  "f61f8acc984654f4ffffff064418020410ca8ff8ffffff8f845a8a8cd9024416ffffff620c50ffffffaa8c",
  "98420d14474c5faacc99070c30fa2c3f223e32c7fc54021c50ffffffa2fe508adc984f5f54ffffff9f9d99",
  "f20c10f24c10ffffff0f2c589b9dd9faaebaff2f3aff2f36ffffffff6f32ffff3fff7f7fffafbaff2f32ff",
  "3f3fff2f33ffff76ff3ff2g10/3fff6f36ff7f76ffffffff2f32ff2f32ffffbag22/76024f1a620f10ffff",
  "ff021f104a0f144f5fdf8a8fd9060f51ffaf9f223fb247ff55825ff8g12/135f11465ff4ffffff068f10fa",
  "9f98222f32ffffff0f0f58ffffff830f1246f4fef644f6ffffff4645f6c65ffe6f6effceccfe4645f6ff6c",
  "ff6f6ff646f4f74656f6ffffff77f7f74644ffcedcfeg12/ceecfe4644f6ffffff4f64fefeccff4644f603",
  "24f8622494g18/4764dfffffff063594fb3d9f2f26b2fef4d44234d0ffffff22f690f264904e74d4ffffff",
  "06649202a4ff8fae98ffffff2f26fa8aacd9022592220418664454ffffff320410ea8d9c6f667faaeffa26",
  "241ffb2f1f373f3366f55c623450ffffff22f7f2335f19665474ffffff761410ffffff220454ffffff2f26",
  "7fbb9dd9220412ffffffff26b2fffffff326bffeafbef7f6fffaeebafffffffa2ebff337b3f6f6f6f236f2",
  "fffffffff6b2f26eb2f676f6g13/baebaf3f6baffffffff26fafeeeffff26b2"]

/-- Packed bitset 71 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask71 : Nat := sunMask% [
  "f68g17/afdfffffffffdf5g11/9ffffffff6efbffeff5g14/efffff6ffdg14/eaffff6bffff6ag11/df5g1",
  "1/bffff7fbffffbaffffffbfffbfffe7g10/efbg13/bfef32ffff7ffff7ffffffffbfffbefff7f2g14/e7f",
  "6bfe7f2bfefbag14/effffff7ba8287f8ea9f98ffffff8afdbfc6a51cffff7fffffffafadd8ffffffeaffb",
  "afffffffag10/bbffbba2eg15/a6f7fba6f7fabaafd8ffffffff8f79ffffffcfe5dff3fffef7ff76ffffff",
  "8fcffcc7ef1fdfdf5f8fcffeffff37ffffffabff3eg11/5ffffffafffbeabdfdeg24/bfef5fffffff8fcf5",
  "ddbdfddffffffafb7faffff76ffffffafaffaeffffeffffffafafbaafef33ffffffafe7b3efff76fff7g17",
  "/7g14/affff2afb73fafafbfffffffafaf7abfbffbfffffff6fffbe6b7b3g12/d6b7bfffffff8effbb9fbd",
  "f1g11/7fffffffff7f1ffffffeeffffa6fdf3g18/a6b7b3g12/afb7fbffbffbaf95b3fbfffbfefddcfffff",
  "ffa9f9cfebffcffffdfffff9bfffddcg10/bbfefffefefdfdfffffffaffbafaddfag13/ebffcfabffffebf",
  "baffffffffbfffff9fd9fedddefffffffff59g10/dffffad9cffffffffafbaffeg11/e7f6fffffffff5f9g",
  "10/bag20/e7f5ffe7ffffd7d7g11/effffffff959f9f9dffff9593ffffff9bdf9fffffffdfdfdfbbdf9b9f",
  "bf93fffffff3f7bffffdd7fbfffbg14/d5f3g12/d7b5f3b3bff3bb9793ffffffbf95dbbfbfff97f5f39b9f",
  "fbff9f51g12/dfff55g14/bf5g17/57fffff7g14/dfd3g12/bfbfffbbbff3bbdf71ffffff9fff59dfdfddf",
  "bbfd3d7cffef2ff3g13/d7bf15ffdfff9e8fffbfaff2fffffff2ef3adfff5dfbfff9ffffffbag22/beaff1",
  "b2af3abfff3affffffdfcf5fbafffbb28f92aaffffeaffbfffffff9f9d9fcefdffffdfdffacf9fcfffdfff",
  "ffffbfffbfcefddg19/aacddg13/9eafffffbfbfbbffbg13/9e8ffffacddg145/dfddfff7f5f7g12/d7f5f",
  "7dg11/dffdfffffffff7f7f7dffff7fffff7g30/d7fff7fff7ffffd7f7fffffffff5ffdfddffffffffa3f7",
  "fff3b7bfffffff8b9dffcfff9fdfdfdfffffffafb59fffffffafffbffffffffbg10/afffbfffdddg13/8ff",
  "dffbbffbfbb9f9g15/ddffa3b7ffb3b7fbf29fb3ffffffffdf99def5dddffffffeefff9ff5d1g12/deffdg",
  "17/bbbecfdbg12/b6b7f3bbag15/9f85ffbbbffbd7cfd7bfbfffefbf9cffffffffcf9cdffd9ddfdfdf8faf",
  "9f8faf9cffffffbfffbfdfffdeg36/cfaffcffffffafaf9cffffffffcfdf9f8dff9f9d9g289/93f5fbe6d5",
  "5cffffffbfffbad6f71fdfdf5g19/b2f7b6ceff54fef5f7fffffffaffbab2ffd2g12/9efdf0affff2f2ff1",
  "4ffffffafd55ffffffff6d59fafaffae3ffbafffffffbffdcf7fff6ffffff8fafda9fffb1ffffffe7eff6c",
  "fffddg18/e7ffd6g12/8faff8abefbaafcf94ffffff8fffd8ffffffff9f9bfffffffb9ffbffffffaf8f9g1",
  "3/aaafbaefefdcffffffaaefbeg18/afffbabbffdbg18/bbffbbabcf98ffffffaf8ff8fb8ff9bfdf9b82ff",
  "fae6bf18ffffff8aafd8c6bf1fffffffffef9a9fbf51ffffffa2efb2ceff5ffbg11/affbfbaeffbg12/8ee",
  "ff8aabf32g12/8fafdf9bafd9f2eff6fffffff39d51ffffffaa8d99ffffffdfdf5ffecfdfefaff2ffffffe",
  "6ff76cffd5cfeg10/abfffafadfdg13/9fbdf9f2af72f2cf10g12/9b9dd9faafbaffffffffbf3eg10/baff",
  "ff3fffff7fffffbbffef32ffffffffef33fffff6fffff7g10/bg21/aff2ffff76ffffbag25/3dffbf29f38",
  "fffffffa9ff8feff34fffffffeffffffbff1fffffff2ffb2ffff75fefff9g13/3dff3g13/6affffabfbafa",
  "afbaffffffff8f78g19/eddfeffffffdffdfefefffeffffffdecffedffdg14/eefffffeg17/ecdg20/eeff",
  "ffeecffeffffffffeffefeffffcecdffffa5f8ffb7beg32/b5g11/7bffffdfefffff9g10/bbffe7fag14/e",
  "5faffffffffafb8ffffffffa7fbfffdfdffa5bfe6f7fee6f75effffffbafd98effd9cffffffaafffaaff51",
  "fffffffb7ff3beefd7cg12/eafffag19/6f7faffffffa2f75eg10/7fbffdd9b2f59affffffffb7f3ffffff",
  "fbbfffffbg10/bfffbg13/7f7f7fffff7fff7f3g11/bf3fff3g19/bbffbf3f7fbffffffffb7g10/b7f3"]

/-- Packed bitset 72 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask72 : Nat := sunMask% [
  "f68g17/af9fffffffffdf5g11/9ffffffff6ef3ffeff5g14/efffff6ffdg14/eaffff6bf7ff6ag11/9f5g1",
  "1/bffff7fbffffbaffffffbfffbbffe7g10/efbg13/bfe732ffff7ffff7ffffffffbfffbefff7f2g14/e7f",
  "6bfe7f2bfefbag14/effffff7b28287f8ea9f98ffffff8afdbfc6a51cffff7fffffffafa558ffffffaaffb",
  "afffffffag10/bbffbba2eg15/a6f7fba2f77abaafd8ffffffff8f79ffffffcfe5dff3fffef7ff76ffffff",
  "8fcffcc7ef1fdfdf5f8fcfbeffff37ffffffa3ff36g11/5ffffffafffbeabdfdeg24/bfef5fffffff8fcf5",
  "d9bdfddffffffafb7faffff76ffffffafaffaefffbeffffffafafbaafaf33ffffffafe733efff76fff7g17",
  "/7g14/affff2afb73fafa73fffffffafaf7abfbffbfffffff6b7fbe6b7b3g12/d6b7bfffffff8effbb9fb5",
  "f1g11/7fffffffff7f1ffffffeeffffa6f5f3g18/a6b7b3g12/afb7fbffbffbaf95b3fbbffbfefddcfffff",
  "ffa9f98febffcffffdffbff9bfffddcg10/bbfefffefefdfdfffffffaffbafaddfag13/ebffcfabffffebf",
  "baffffffffbfffff9fd9fedddefffffffff59g10/dffffad9cffffffffafbaffeg11/e7f6fffffffff5f9g",
  "10/bag20/e7f5ffe7ffffd7d7fffffffff7feffffffff959f9f9dffff9593ffffff9b9f9fffffffdfdfdfb",
  "b9f9b9fb793fffffff3f7bffffdd7fbfffbg12/bfd5f3g12/d7b5f3b3b7b3b39793ffffffbf95dbbfbfff9",
  "3f5f39b9ffbff9f51g12/dfbf55g14/bf5g17/57fffff7g14/dfd3g12/bfbfffbbbff3bb9f71ffffff9fff",
  "59dfdfddfbbfd3d7cffef2bf3g13/d7bf15ffdfff9a8fffbfaff2ffffffb2ef32dfff55fbfff9ffffffbag",
  "22/beaff1b2af32bfff32ffffffdfcf5fbafffbb28f92aaffffeaffbfffffff9b9d9fcefdffffdfdffa8f9",
  "fcfffdfffffffbfffbfcefddg19/aacddg13/9eafffffbfbfbbffbg13/9a8ffffacd9g145/dfddfff7f5f7",
  "g12/d7f5f7dg11/dffdfffffffff7f7f7dffff7fffff7g30/d7fff7fff7ffffd7f7fffffffff5ffdfddfff",
  "fffffa3f7fff3b7bfffffff8b9dffcfff9fdfdfdfffffffafb59fffffffafffbffffffffbg10/abffbfffd",
  "ddg13/8fbdffb3ffbfbb9f9g15/ddffa3b7ffb3b7fbf29fb3ffffffff9f99d6f5dddffffffeefff9ff5d1g",
  "12/deffdg17/bbbecfdbg12/b6b7f3bbafbg13/9f85ffbbbffbd7cfd7bfbfffefbf9cffffffffcf9cdffd9",
  "ddfdfdf8faf9f8faf9cffffffbfffbfdfffdeg36/8faffcffffffafaf9cffffffffcfdf9f8dff9f9d9g289",
  "/93f5fbe6d554ffffffbfffbad6f71fdfdf5g19/b2f736ceff54fef5f7fffffffaffbab2ffd2g12/9ef5f0",
  "aff7f2f2ff14ffffffafd55ffffffff6d59fafaffae3ffb2fffffffbffdcf7fff6ffffff8faf9a9fbfb1ff",
  "ffffe7eff6cfffd5g18/e7ffd6g12/8faff8abefbaa38f94ffffff8fffd8ffffffff9f9bfffffffb9ffbff",
  "ffffaf8f9g13/aaafbaefefdcffffffaaefbeg18/afffbabbffdbg18/bbffbbabcf98ffffffaf8ff8bb8ff",
  "9bf9f9b82fffae2bf18ffffff8aafd8c6bf1fffffffffef9a9fbf51ffffffa2efb2ceff5ffbg11/affbfba",
  "effbg12/8eeff8a2bf32g12/8fafdf9bafd9f2eff6fffffff39d51ffffffaa8d99ffffffdfdf5ffecfdfaf",
  "aff2ffffffe6ff76cffd54fefff7ffffffabfffafadfdg13/9fbdf9f2af32f2cf10g12/9b9dd9faafbafff",
  "fffffbf36g10/baffff3fffff7fffbfbbffaf32ffffffffef33fffff6fffff7g10/bg21/aff2ffff76ffff",
  "bag25/3dffbf29f30fffffffa9ff8feff34fffffffeffffffbff1fffffff2ffb2ffff75fafff9g13/3dff3",
  "g13/6affffabfbafaafbaffffffff8f78g19/eddfeffffffdffdfefefffeffffffdecffedffdg14/eeffff",
  "feg17/ecdg20/eeffffeecffeffffffffeffefeffffcecdffffa5f8ffb7beg32/b5bg10/7bffffdfefffff",
  "9g10/bbffe7fag14/e5faffffffffafb8ffffffffa7fbfffdfdffa5bfe6f7fee6f75effffffbafd98effd9",
  "cffffffaafffaaff51fffffffb7ff3beefd7cg12/aafffag19/6f7faffffffa2f75efffffffff77fbbfdd9",
  "b2f59affffffffb7f3fffffffbbfffffbg10/bfffbg13/7f7f7fffff7fbf7f3g11/bf3fff3g19/bbffbf3f",
  "7fbffffffffb7g10/b7f3"]

/-- Packed bitset 73 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask73 : Nat := sunMask% [
  "f6g83/6g202/dg26/dfcg12/effffeg36/eeg52/effffff7fffff7g10/effffeg12/dffffeg29/5g75/7g1",
  "4/effffeg12/bffffeg27/7g17/7g43/ebg38/7g115/7fbg17/efffcfffffcg15/dfcg21/dfdg13/ag67/7",
  "g11/dfffffdfcg11/eg27/7fdg59/eg12/dffdfffff5ffffffffdg18/bg29/bg61/5ffbg40/dg41/7g71/7",
  "f7fffff7g21/7g12/bffffeg85/bfffff7fffffaffffeeg10/dffdfffffdg14/cg41/bg47/bg155/dg26/5",
  "g101/5g165/7g15/dfff5fdg12/9ffdfdg36/bg44/5g20/eg16/efffdffffffffdfffffcffffcg384/d3ff",
  "ffe6g76/b2g53/6g27/cfffff6ffffff9fffffdffffdg36/e7g45/cg30/eg17/bfffffeffffcg36/bbg45/",
  "cfbg11/2ffffe6g10/eg22/edg24/bg17/bg47/bfffff6g22/eg23/eg42/bg47/bfffffffffeg145/7ffff",
  "f6g15/dfffff5g17/dg19/efffdg13/3g45/dg19/efdffffffffdffdfefffffeg11/efffdg21/eg63/efef",
  "fffeefffffff5fffff7g35/dg41/7g62/e6g15/dfffffdffffffbg95/bffffffeg13/7g27/bg47/3g43/7g",
  "13/7"]

/-- Packed bitset 74 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask74 : Nat := sunMask% [
  "f6g59/eg23/6g29/7g172/aeg27/eg24/eafffefffffffag16/aeg28/bag15/dffffffeffffff7g21/eg17",
  "/eg29/5g59/dg157/6fffff6g29/efffffffdfdg23/5g13/7fff7g51/7f7g19/efffcfffffeg15/dfcg21/",
  "dfdg13/eg29/efffeg33/7g19/cg27/7f6fffffffff7fdg45/7f7g11/efffffffff7g11/dg27/bg17/3f7f",
  "ffffff7g21/7g29/7g21/7f7f7g29/dg41/7g17/7g25/bfff5g23/7f7fffff7g21/5ffffffbg10/effffff",
  "f3fffffffffdg48/bffffeg19/7ffffaeffffeeg29/eg16/bfffffeeg22/bbg28/bbg16/bg162/7f7g17/5",
  "g27/7f7g59/7g11/5g14/b7fffff7f7g11/dg20/bffdg21/bg71/7f7ffb7f7fff7g19/5fffffffffeffffb",
  "ffdg38/beg43/5ffbg17/eg16/cfffdg19/cg17/eg48/eg317/b7f5fff7f5g55/7g18/b3fff7g25/bg13/5",
  "fffffffff7f7ffag28/6ffffffbffffeg12/e7fff6g24/e7fff6g24/bffff6g11/eg30/eg17/bbffffffff",
  "fcfffffffafffeg25/bg45/eg12/bg41/bg12/bfff7fffffffbg16/bbg46/bg10/7fffffff7fdffffffffe",
  "ffdg25/effffffe7fff6effdfeg19/bg29/7g27/eg23/eg35/7fffff6fffff7g47/eg25/7fffff6g29/eff",
  "fffffffdfffffff2fff7fffffdfefffdg13/7fff7g25/ag35/efdg11/dfeg21/dg14/eefffffeg63/effff",
  "ffeffffffff5fffff7g35/dg11/7fffffdfeg21/7g41/7g14/e6ffffe6g15/dfffffdfffffffag16/b7g59",
  "/7g16/bffffff6g13/7g27/bg17/7f7f7fffff7g19/3fff7g27/7g11/7g11/7f7"]

/-- Packed bitset 75 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask75 : Nat := sunMask% [
  "g289/7d7fdg12/ebfffff7a7feg17/cg36/a3eg15/b7f7fbg54/effffeg12/efeffffffff7g23/7g12/efd",
  "g39/efdffdffdffdg155/bg20/b7g13/bg45/dg53/7f3fbfffbg13/bfffeffbffcg17/cg21/dg15/bfdg16",
  "/bffcg20/bfffffdff9fffffeg38/eg30/7g34/eff5g23/efffffffff7ffbf9dg33/bdg28/bfffbg15/dg1",
  "5/7fdf3g20/d5ffffbg38/5g41/7g14/dg44/dffdffdfbfff3f7fffeg20/bff7g12/bffff2g84/bbfffbf3",
  "fffabbg35/bcfffeg41/bg17/bfag27/bf8ffffbeg150/dg21/7f5f7g15/dg25/7g31/7fff7g21/5ffffdd",
  "g175/bfff5fdg12/bff5f1g36/bfdg16/7b7g20/bf95ffbbbffbf7fff7bfbg17/effefffffdffffffafaff",
  "fag61/bffdg20/dfffbfag441/bfag22/7fff6ffffffaffffbg42/e7g16/afag21/affffeg11/bg18/afeg",
  "15/afaffbeffffcg36/bg46/cffaff9bffffbfbfffag12/abaffbffbg11/efffbffffbg19/bg16/bbg16/b",
  "ffffag18/afbg10/beg21/efeg17/effffffffag85/bbffbfbeffag311/eg14/effffffdg40/cdg43/efff",
  "fffefeg48/5g58/e5fag27/dg27/bfffafffdfcg11/bfff5g89/dfffbfffbg19/bg17/bfffbg43/3g55/7f",
  "3"]

/-- Packed bitset 76 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask76 : Nat := sunMask% [
  "g299/dg12/effffeg24/ebg11/bg11/bffffag29/bbg39/7g11/ef7g21/7g11/eg11/7g11/eg47/dfffffd",
  "g228/efffffbg53/aff7g11/dfdg11/efffffeg15/dfcg35/efffffeg53/eg83/eg63/dfffffdg27/bg25/",
  "df7g21/7g41/5g11/7f7g11/dg17/dg41/7g17/7g25/bg10/bg10/dfffff7f7fffff3g17/7fff5g17/6fff",
  "ffff3fffffffffdg12/bbg34/bg24/3fff6ag23/eg17/eg11/bg29/bg29/bbg16/bffffffbg151/dfff7f7",
  "f7g13/7f5g29/7f7fffff7g63/5g14/affffff3f7ffffffffabffffeg17/aff5ffffffffag23/ag59/a7f7",
  "fffffffff3fff7g15/5fdg12/bffff5g36/bg41/bff5ffbffffff7fff7bg10/dg11/efffdffffffffeg77/",
  "ag317/b7f5fff7f5g59/5g14/b3g29/bg13/5fffffffff7f7ffaffffff3g21/6ffffffbfffffbffff7ffff",
  "ffe7fff6g24/e7fff6g24/eg11/ag35/ag17/afffffeffffcg11/eg18/ag35/ag11/ag10/dbffffff7ffff",
  "f7fffdffffffbbg22/bg11/b3fff7fffffffbg16/bbg40/bg12/7g13/dffffffffag35/effff6fffdfdg12",
  "/affffeg53/dfffffeg23/eg23/7g11/7fffff7fffff7g73/7fffff3g11/bfffeg31/3fffeg25/3g29/bg3",
  "7/dg13/eg21/dg68/eg23/effffffff5fffff7g35/5g11/7fffffdg65/7g11/7fffffffff7f7fffffffffb",
  "fffffffdfcfffffffbfffffff7fffffffff7g23/bfffeg55/3f7feg19/bg17/bg17/7f7f7fffff7fffff7g",
  "13/3fff7g25/bg25/7f7"]

/-- Packed bitset 77 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask77 : Nat := sunMask% [
  "6g17/efffffeg17/eg17/7eg16/7bfffff2g16/7g12/7g10/7g11/eg160/dg12/effffeg24/eafffffefcf",
  "cfafffcffffffeafeffeefeg14/eefeffffffffeag15/effffffeffefffffffffbfff6g11/eg23/7ffffff",
  "fbfffefffffff7fff4fffffffbfff6g23/cg11/5g11/dfbfffdg153/6ff77f6ffffffffefffff7g11/eaff",
  "ff7g17/7efffff3g11/af6ff77g17/efcg20/7ffffffbffffe3f6g13/cfffffffefffefffffeg17/eg13/e",
  "fffffffdfcfffffffefffefefffeg25/eg13/dfffffffffefffeg11/eg17/6g29/6g11/dg11/7g23/5g11/",
  "7g11/eg15/dfff3f7f7fffffffbg17/bfffffffff7fffffff7f7fffffff7g12/7ff7fffff7g14/77f5f7ff",
  "ffff7ff7f7ffffff7ff5fffffffff3f7f77fffff7ffff5g17/dg12/7g28/7ffffff7ffff7fffff7g29/5g1",
  "7/dfffff7fffffff3g16/7ffff5g12/7ffff6ffffff72fffffffff5fbfffdfffffffag22/7efff5ffffff7",
  "ffff5ffffff7ffffffafffdf2fff6eg23/eg12/affffeffeffffffffeffffffefeg14/efffffeafeg27/bg",
  "17/afffffafeg152/77f7f7g15/5g26/77f7f7fffff7g12/7ffff7g19/7fff7ffffff7ff7ffffffff7ff5g",
  "14/effcfff3f6fffffffffbfefffff7fcfffffffbffffeff6ffffffffeg12/3g10/eff6fefffeg14/effcf",
  "cg29/de3f6fe7ff7ff73f7g14/7ff5fffffffffag22/7efffff2g10/7ff6fffefeg14/76f6g20/7ff4g25/",
  "cg11/efffdfdffffffeg28/efffffeg35/cffffffeffffdg315/5ff77f7g53/dg21/3g19/5fffffffffbg1",
  "3/5fffffffff7f7ffeffffff3g46/e7g11/7g10/efffffe3g16/eg11/eg47/eg10/cffffffefffffeffffe",
  "g11/eg11/eg42/effffdg17/dffffff7fffff77f7fdg12/7ff5g14/7ff7f7ffffff77fff77ffdfdg15/7g2",
  "0/77f5fdg33/7f7ffffff73g10/ebfeg15/bfffffffef6ffffff63fef6fffcfcfbfdfdffffffebfef6fbg1",
  "9/dfdfffffff7feg15/bfffdfffefeg11/eg11/eg35/7fffff6fffff6g17/6g17/eg43/3g11/bfffefffff",
  "4g17/7fffffff3fff6fffff5f7fffcg13/3fff7g13/7fff6fffffff3fff7g11/efffffff7ffff7ffdfff7f",
  "ef6g11/eg18/7ff7f7g12/7efef7f6fef6ffffff7ff7f7feg28/66f6ffffffff7ffffefeffffeffefe7ff5",
  "fffff6f4g30/7ff7g11/7f7fffdf4g21/6g14/6ff4g38/6ff6ff67f6f5g12/effdfdfffffffaffff7ff7ff",
  "ffffff77fff77efffff3fff7ffffff6af7f7g18/77fff5fffffff7fff5fffffffffefffbfffdf2f7f7g19/",
  "bg17/ag17/7f7f7fffff7f7fff7fffffffff6f7f3fff7g25/3f6g11/6fffefffffff6f7"]

/-- Packed bitset 78 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask78 : Nat := sunMask% [
  "eg17/efffffeg36/eg23/6g29/7g22/eg178/eg41/cg59/eg143/dg163/7f6ffffffffeg17/eeg29/7g70/",
  "e7f7g21/efffefffffeg31/efffffffffcg13/eg29/eg57/eg29/6g71/eg49/bg17/7f7fffffff7g21/7g2",
  "9/7g21/7f7f7g29/dg41/7g17/7g53/7fffffff7g21/7g25/2fffffffffdfbfffdg67/6fff6eg23/eg12/e",
  "g23/efeg20/eafeg27/bg179/7f7g17/5g27/7f7g71/5g17/dfff7f7g57/3g71/7f7fffffffff7g19/5fff",
  "ffffffeg47/eg43/4g37/efffdg37/eg48/eg324/7f7g75/3g43/7fffffffff7f7ffeg53/e7g11/7g16/e7",
  "g76/eg10/cg41/eg131/7fffffdg77/7fffffff7g10/effeg15/bg16/effef6fffcfeg49/7feg25/eg23/e",
  "g35/7fffff6fffff6g17/6g61/7g47/3fff6fffff5f7fffcg13/7fff7g41/eg21/eg13/eg37/efefffefeg",
  "15/eg45/effffffeffffffffdfffff6g53/dfcg21/6g62/e7f6g27/ag17/7fffffeg53/7g13/efffffffff",
  "6f7g39/ag17/7f7f7fffff7fffff7g13/3fff7g27/6g11/6g11/7f7"]

/-- Packed bitset 79 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask79 : Nat := sunMask% [
  "eg17/efffffeg36/eg17/bfffff6g29/7g183/dg17/eg33/efeg21/eg43/eg23/7g43/bfffeg23/7g53/dg",
  "153/efff7g10/eg18/ag41/bf7g81/efffefffffeg31/eg23/eg29/eg39/eg17/6g53/7g67/7fff7g25/bg",
  "27/7g15/7g47/dg25/5g71/7fffff7g83/7g25/bg23/bg53/eg71/eg23/efeg27/bg17/eg161/7fff7g15/",
  "5g27/7f7fffffff7g63/5g21/7g21/dg107/dg13/7g19/5fffffffffeg43/7fffefeg41/4g25/cg11/efff",
  "dg37/eg48/eg461/effffff7g46/e7g28/e7g76/eg10/eg107/dg17/dg15/5g31/7g21/7g69/7g10/effeg",
  "15/bg16/e3fef6fffefeg13/bg35/7feg37/eg11/eg35/7fffff6g23/6g109/bfff6fffff7g23/7g41/eg3",
  "5/eg37/efeg21/eg45/efeg21/6g53/6g21/eg63/7fff7g47/7g19/bf7g33/7g21/dg43/ag17/7f7f7g21/",
  "7f7f7fff7g27/6g11/eg14/"]

/-- Packed bitset 80 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask80 : Nat := sunMask% [
  "g79/bfffff7g213/dg12/effffeg24/eg12/bg11/bffffeffeg27/bg35/bfff7g11/eg23/7g11/eg23/eg4",
  "7/dfffffdg153/6g137/7g13/dg11/efffffeg17/eg35/efffffeg53/eg29/eg117/dg33/bfffffffff7g1",
  "7/7g21/7g41/5fffffffff3f7f7g29/dg59/7g53/7fffffff3g21/5g17/6fffffffbfffffffffdg13/bg59",
  "/3fff6eg36/bffffeffeffffffffeg60/bg23/bg155/7f7f7g15/5g27/7f7fffffff7g63/5g21/3f7fffff",
  "ffffbfeg20/eff6ffffffffeg23/eg59/e7f6fffffffff7f7g17/5g101/5g25/dg11/efffdfdffffffeg28",
  "/eg48/eg320/5fff7f7g75/7g29/bg13/5fffffffff7f7ffeffffff3g46/e7g28/e7g76/eg10/cffffffef",
  "ffffeffffeg11/eg54/eg22/dg13/7f7fdg15/7g17/7fffffffff7g87/7g18/effeg32/effefefffcfcg12",
  "/effffeg33/eg19/dfffefeg23/eg41/6g23/6g61/3g11/bfffeg31/3fffeg25/7g29/bg51/eg39/eg50/e",
  "ffeg20/effefffff5fffff7g35/7g11/7fffffdfeg85/7f7g17/dfdfffffffbfffffff7g33/bg59/7f7g21",
  "/bg17/bg17/7f7g27/7g55/6f7"]

/-- Packed bitset 81 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask81 : Nat := sunMask% [
  "6g23/eg35/7g17/7bfffff6g40/7g172/dg17/eg25/efffffffffeg13/efffffeg29/ag15/eg19/bfff6g4",
  "7/eg19/bfff7g53/dg153/6ff7g11/efffff7g35/7g44/dg57/efffefffffeg49/efffffffffeg25/eg39/",
  "eg17/6g53/7g23/5g73/bg67/dg23/dg25/7g17/dg53/7fffff7g83/7g25/bg23/ag53/eg125/bg17/eg16",
  "0/77f7f7g15/5g26/77f7fffffff7g12/7g24/7fff7g21/5g21/3g29/bg112/77f7g14/7ff5fffffffffeg",
  "22/7g24/eg16/76f6g20/7ff4g25/cg11/efffdfdffffffeg28/eg41/cg327/7ff77g77/7g43/5g14/efff",
  "fff3g46/e7g29/7g76/eg10/cg84/eg22/dg13/7f7fdg15/7g27/7g47/7f7fdg42/7g11/effeg32/6ffefe",
  "fffefeg39/dg11/eg37/eg11/eg41/6g23/6g17/eg43/bg15/eg31/bfffeg71/eg19/7fef7g11/eg36/7ff",
  "ef7g19/eg28/eefeffffffff7ffffefeg10/7g64/6g36/effdg45/7fffdg25/bg41/bg23/7fffdg55/bg17",
  "/ag17/7f7g25/7f7g58/"]

/-- Packed bitset 82 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask82 : Nat := sunMask% [
  "g290/57fdffdffdffffffefffffff27feg12/affdf0ffffffeffff2g23/2ffffffffddffffffffaff7f6ff",
  "ffffbfag23/7ff7g18/ef7ff6ff7fffffffffefeffffffff7ffffffeffffeg18/eg13/5g23/efffffffffe",
  "f4ffdffdffdg150/bf37faffdff7g14/37g28/7ff2g18/effff6ffffffffddg20/eg25/77f3ffbffbfffdf",
  "dffffffffbffaffbffcffffffffbffffffffcg11/bg23/effffffffddg10/bdfcffffffffbg11/bfffffdf",
  "f9g17/dg26/8g17/eg26/6g20/aff5ffffffffbg14/dffffffffefffbf8dfbffddfdffffffff37g14/bfdf",
  "ffeffdfdg15/5f5g12/bffff2g21/df5g18/ef45fdefefffaff7f2g26/7ff5g35/5g65/dffdffdfffffbff",
  "cffeg20/bff5ffffffffcfffbffff2ffffffffeffafffffdg12/bg25/efffffffffbfbg11/effdbffffbff",
  "eff2bfffffffddg16/adg10/cg24/dg28/ddffffffffbg11/bg17/afcdffffeffffffffcfffffdg30/bfff",
  "f1g11/3g18/ag23/affffdffffffag22/9ffffffffcdg14/ef77feff75g10/dfffeg13/67f6fffdf7g17/6",
  "fffffffff5g10/7ff7ffffffffeg11/75ffefcdg10/77fffff7ffffffffaf77ffff7fffffffffafbffffff",
  "5ffffffffeg23/ag14/7ffffffffafbdffffffffafbg17/ddffaf77g10/d7f7ffffffffb7f3fff5fdfffff",
  "fbf9fffbff7f3g17/dg12/bffffbffffffffdg11/b7g20/bf95ffbffffbfffff7bfbffbg14/7ff2ff3ffdf",
  "fffffafafffag22/7g36/ef2ff5ffffffafag11/4ffdafeffbfffff3g288/bf15f9fff5ffffffffbf7ffff",
  "f37g14/bffdf9g15/5fdg17/bffffffff55g34/37g10/77g13/7g17/6ffffffbfffffbffff3ffffffffeff",
  "6fffff7g36/bfaffeg18/bg11/bffffbffffffffdfffffffffeg17/efafffeffffcffffffefeffeg18/eg3",
  "5/efeg14/9effff9fffffbfffffag12/afbffbffbfffffffffbfefffaffffaffffffefeffag42/effffeff",
  "ffffffafffffffffafafffffffffafeg12/df5ffffffafbffag12/efeg15/effff2g18/affff2g32/eg18/",
  "df9ffeffag23/2g23/6ffffffff6ff3fffff7g26/7g11/2ff6g35/6g152/ddf7ffffffeff7feg14/efffff",
  "f5ffffffffeffffffff7f7g27/dg20/efeg11/e7ffffcfffefe7g11/7g32/bff5fdffffffff77fffff5fdg",
  "12/affffafffffffff5g20/afag11/27fbefedfdff67g11/7fdffffffff37fafffdfcffffffffeffffff5g",
  "10/7ffbfffdfdg17/affffffff77g22/ag11/27fffffdffff67fag20/b7g35/7f7fff7g19/3g57/7f3"]

/-- Packed bitset 83 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask83 : Nat := sunMask% [
  "g290/d7g22/a7feg15/df0g44/ddg11/7f6g35/7g38/effffffff7g44/dg35/dffdffdg155/bffbg20/b7g",
  "115/3ffbffbg20/bffcg17/cg44/ddg10/bffcg20/bfffffdg47/cg65/effdg23/dffffffffefffff9dg34",
  "/dffffffdfdg17/7g39/df5g20/d5fdg146/dg11/dffeg20/bff5ffffffffcffffffff2g56/eg35/effag2",
  "6/ag11/dg53/dg41/cfffffeffffffffdg41/dg59/dg39/dg23/5g10/dg26/7g63/5ffffcdg112/bg66/5f",
  "dffffffffdffffff7f3g44/dg11/b7g22/b5g13/7ffbg23/bg11/ag65/bg23/dfffffeg470/eg74/ag38/b",
  "g38/affffffffcg83/9g11/bfffffag20/bg11/eg89/bg11/eg146/ag47/eg56/effeg218/effffffdg47/",
  "dg46/eg48/5g17/dg64/b7fbfffdg35/dfcg15/5g17/dfdg27/7g35/7fffffdfffffffbg143/b"]

/-- Packed bitset 84 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask84 : Nat := sunMask% [
  "g290/d7ffffdffdffffffefffffffe7feg24/effffbg23/ag18/eff7ffffffffbfag50/eg14/effffffff7",
  "g11/eg32/dg23/eg11/dffdffdffdg152/b7ffffdg18/7g50/eg62/7ffffbffffffdfdg11/efffffeg17/c",
  "g11/bg23/effffffffddg22/bg11/bfffffdg20/dg26/ag17/eg26/eg20/eff5g36/bf9dffffddfdg24/bf",
  "dffffffffdg15/dfdg12/bffffbg21/dfdg20/ddfdg146/dg11/cg26/5ffffffffcffffffff6ffffffffef",
  "fafffffdg12/bg25/efffffffffbfbg15/bg10/2bg25/edg10/eg24/dg29/dg20/bg17/bfeg51/bg35/eg2",
  "3/eg11/ag31/ddg23/5g29/7f7fffff7g41/7g21/5ffffdg18/7ffffffffag26/5ffffffffeg23/ag23/ef",
  "fdg28/dfffaff7g11/7g13/bfff5fdg35/dg12/bffffbg21/7g20/bfb5ffbffffbfffff7bg22/efffffdff",
  "ffffafeg63/efeffdffffffafeg488/6ffffffbfffffbffff3ffffffffeff6fffff7g38/effeg18/bg16/b",
  "ffffffffdfffffffffeg17/efafffeffffcffffffffeffeg18/eg35/eg16/bfffff9fffffbg38/efffbfff",
  "fbffffffefeffag42/effffeg18/afbg24/df5ffffffaffffbg30/effff2g18/affffag53/9fffffag23/a",
  "g23/7ffffffffeff3fffff7g38/effeg35/7g152/ddg13/eg21/dffffffffeg38/dg20/efeg21/eg14/7g3",
  "2/bff5g11/7fffffdg14/affffag30/afag11/b7fbfffffffff7g13/dg11/afffdfcg15/7g13/bg23/efff",
  "ffffff7g49/ag20/bg36/7f7g23/bg57/7f3"]

/-- Packed bitset 85 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask85 : Nat := sunMask% [
  "g290/57g22/77g17/dfcg44/dg12/7feffffffffeg53/7g11/effffffff7g44/5g23/eg11/7ffdg158/3ff",
  "eg20/7g116/3g29/cg17/cg45/dg13/eg74/cg65/affdg23/dg14/bdg41/dfdg57/dfdg21/dfdffeg35/7g",
  "107/dg11/dffeg23/5g74/eg26/dg11/ag26/eg11/dg53/dg41/dg14/eg41/dg59/dg39/dg23/5g10/dg26",
  "/7g62/75ffffcg47/bg65/bg66/5fdffffffff9g53/dg11/b7g22/b5g13/7g26/7g11/eg68/7g497/eg74/",
  "ag38/bg38/affffffffcg83/9g11/bfffffeg32/eg77/eg11/bg53/eg77/eg26/ag104/effeg218/efffff",
  "fdg47/dg22/eg72/5fdg15/5g29/5g35/7fbg39/dfcffffffffeffffff7g17/dfdg26/77g22/eg11/37g13",
  "/bg63/7g79/b"]

/-- Packed bitset 86 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask86 : Nat := sunMask% [
  "g290/d7g22/e7feg75/7feffffffffeg50/6g14/effffffff7g44/dg23/eg14/dffdffdg152/bg164/efff",
  "ffeg17/eg44/ddg40/dg155/9dg16/bg17/dg66/dfdg20/ddfdg146/dg11/dffeg23/7ffffffffdfffffff",
  "f6g56/eg11/bg14/dg11/ag26/edg10/dg24/dg28/ddg40/cg56/bg59/dg29/9fffffffffdg17/7fffff5g",
  "10/dg24/df7g27/5g35/5ffffdg47/bffffff7g95/7g22/b7f3fff5g10/bg26/dg39/7g22/b5fffffffbff",
  "fff7g23/eg14/eg566/6g35/7g38/effeg35/bg38/affffffffeg89/bfffffbfffffeg32/effffffffag68",
  "/eg11/bg38/ag113/bfffffag65/7g38/effeg201/7feg21/7g19/7g27/dg22/eg24/7g47/7g17/dg29/5g",
  "35/7fbfffffffff7g23/7fefffdfeg15/7g17/dfdg27/7g35/7g11/7fbg21/7g119/7fb"]

/-- Packed bitset 87 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask87 : Nat := sunMask% [
  "g290/57fdfffff9ffffffeffeffef67feg24/effffffffcfcg12/efffffef66g14/ef77g10/aeg10/8ffbf",
  "feffbg17/6g11/6ffdg11/effffffff7g11/eg23/4ffffffff5g23/eg14/dffdffdg152/36ff7f9g15/7f5",
  "g15/7g13/3fff7g17/6ffffffffeg17/dg35/7g11/cfcg11/effddfcg15/efeg21/eg13/cfffefeffdcg40",
  "/dffffffefeffffffffaff8g44/eg26/2g20/eff5g38/ddffffddfdg26/dffffffffbg15/dfdfffffbg11/",
  "9ffffffffdg12/dfdg20/ddg13/b7f1g17/bfff7f5g15/7g35/7g13/5g33/7fbfffffdg11/dffeffbg20/5",
  "ffffffff9ffffffff6ffffffffbffafffffdfffffbg44/bg11/bff9g11/2efeg23/edg10/afffeffefffff",
  "fffefaffffffdg26/effcg35/dffefefffffffff6f6fff7ffff7g26/afff7ffff3ffffffff2ffb7g17/eff",
  "fff6f6ff77f7fffffffffefefffffffffefag11/7fffffeffbffffffffddg14/7ff7ffff55g26/7ff7ff7f",
  "fdf7g12/7ffff7fffffffff5g10/7g21/7f75ffffdg17/b6ffffffffeff6ffff5fffffffffefbfffeff6ff",
  "ffffffefbeg20/efffffff76g14/effeg28/dfffeff6ffffffff7fb7g10/b7f37ff5fdffffffffbg21/7ff",
  "dfdg17/97ffffffffdffffffff7f77g20/7f35g13/7ffffffffefffffffffeffffeffddfdffffffefeg26/",
  "efffeg20/efdcffffffffefeffcffffffefeeg314/7ff5ff7fd5ffffffff7fffffffdg36/dfffffdg22/55",
  "g34/77g11/7ffffffffefeffag17/6g17/3ffffffefeffefffff7g18/effff6eg11/efeffeffffffeg13/a",
  "g14/bffffffff9ffbffffffefffffefcffcffffffef8fffeffffeffffffffaffeg18/eg35/eg17/effff9f",
  "ffffb6ffffe6fa4f9g12/6f75g10/efff6ff7f2ffffff6f6ffa7ffcfffffffbg14/eeffeff4ffffffffeff",
  "5fcg20/afffffffffeffef6ffffff7ffdf5ffffffeffefbg12/eg17/6ffefafffcfcfffcfbffffffeffff2",
  "effeff7g14/dfdfffffffffeffffffff7ffdfdfffff9fffefag11/eg11/2g14/bffffffff7ffffffff2ffb",
  "fffff6g23/6ff7g11/effeg35/7g152/c4f6fffffffff7feg21/7ffffffffeffffffffef7g20/effffffcg",
  "20/efeeg10/e7ffffffffeffeff7ff5g38/eff7ffffffff6ff7fafffdf4g12/effff1fffff7eff5fffffff",
  "feffdffffffffeg17/effffffff7fbfffffffffcfcfffffffff6fefffdfcg15/6g13/bfffffefffffbg11/",
  "efffffffff5g13/dg33/7faffffffffag11/b7fffffffeg26/77fffffffefffffbg11/3ff7g41/afffffef",
  "fffff7f2"]

/-- Packed bitset 88 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask88 : Nat := sunMask% [
  "g291/7fffffff9g12/efe7feg24/eg29/efe7g14/eff7g10/eg50/eg14/effffffff7g11/eg23/eg32/eg1",
  "7/dffdg152/b7ff7f9g15/7g17/7g35/eg26/dg35/7g11/dfdg11/efffffeg17/eg35/efffffeg44/dg20/",
  "dg44/eg26/eg20/eff5g38/dfffffddfdg26/dg24/dfdfffffbg11/bg21/dg22/ddg13/bg24/7g17/7g85/",
  "bg17/dfffffbg20/5ffffffff9ffffffff6g17/dg50/bg26/2eg25/eg11/ag93/efeg155/dg24/5g26/7ff",
  "7fffffff7g63/5ffffdg17/b7ffffffffeg17/efbffffff7ffffffffeg23/effffffff7g14/eg31/dfffef",
  "f7ffffffff7ff7g13/b7ff5fdg30/7ffffdg17/bg18/7ff7g20/7ff5g13/7g23/efffdfdffffffefeg65/e",
  "ffdffffffefeg315/7ff7ff7fdg54/dfffffdg59/7g11/7g56/efeg45/efefffffffffeg37/9ffbffffffe",
  "fffffefeffeffffffefafffeffffeffffffffeffeg18/eg35/eg17/effff9fffffbffffffffbffbg35/bg1",
  "1/bg68/bg21/7ffdf5ffffffeffffbg12/eg17/6ffffag18/effffaeg52/9fffffag23/ag14/bg17/effbf",
  "ffff7g23/6g14/effeg35/7g152/ddf7g11/eg21/7ffffffffeg10/7g20/eg27/efeg11/e7ffffffffeg50",
  "/7ffffffff7ff7fffffdg14/eg23/effdffffffffeg17/effffffff7g13/dg15/dfdg15/7g13/bg11/bg69",
  "/7fbffffffffbg11/bg36/7g13/bg11/bg50/effffff7f3"]

/-- Packed bitset 89 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask89 : Nat := sunMask% [
  "g299/9g12/effffeg24/eg10/eg12/efffffeg46/bg23/6g35/7g11/eg23/6g53/dg153/6g20/7g35/7g44",
  "/dg47/efcg11/efffffeg15/efeg35/eg71/8g71/2g23/5g47/dg35/bg57/dg23/dg14/7g23/7g53/7g94/",
  "7g17/6g141/eg260/7ff7fffff5g26/7ff7fffffff7g12/7g50/5g50/eg17/eg23/eg23/eg50/7g17/5g77",
  "/7g23/5g37/efffdfdffffffeg28/eg41/dg327/7g14/7g179/eg47/eg11/eg40/bffffffeg10/cffffffe",
  "g10/eg11/eg54/eg17/effffdffffff7ffffffff7f9g12/7ff7g17/7f3g11/b7g44/7fdg47/7ffffffeffe",
  "fbg12/eg17/6ffefafffefeg12/effff2g21/dg11/eg19/bg17/eg11/2g35/bfffff6g23/6g17/eg189/ef",
  "7fffffffff7feg21/7g17/ef7g51/eg26/7g58/bfffff6g12/eg23/effdffffffffeg17/eg22/dg15/dfdg",
  "15/7g13/bg47/dg57/7g35/7g25/3g60/"]

/-- Packed bitset 90 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask90 : Nat := sunMask% [
  "g291/7fdfffff9ffffffefffffefe7feg24/eg50/7g10/eg50/6g14/eg20/eg23/effffffffdg23/eg17/d",
  "ffdg158/9g15/7g53/eg26/dg47/dfdg11/efffffcg53/effffffffddg40/dg20/dg44/eg26/eg68/dffdg",
  "71/bg44/dg107/dg35/bfffffdg14/effbg20/5ffffffffdg20/afffffdg50/bg14/dg11/aeg25/edg10/e",
  "g24/dg29/dg38/efefffffffffeg77/eg23/eg11/efbg20/bg27/7fffff5g29/7fffffdf7g27/5g35/5fff",
  "fdg17/bfffffffffeg17/eg41/eg23/eg35/eff7g22/bff37ff5fdg30/7ffdfdg17/bg18/7ff7g20/7fb5g",
  "13/7g18/effffeg12/efeg63/efeg327/7ff7ffffdfffffffff7g44/dg28/d5g47/7g13/bg17/6g26/effe",
  "fffff7g38/effeg44/9ffbffffffefffffefeffeffffffefeg17/effeg18/eg35/eg17/effff9fffffbfff",
  "ffeffbg15/eg13/eg15/efeffbg42/effffeg20/bfffffffffeg14/dfdffffffeffffbg12/eg17/6ffffag",
  "18/effffag53/9fffffag56/effbfffff7g38/effeg35/7g152/ddg11/7feg41/7g27/dg20/efeg12/7fff",
  "fffffeg59/7ff7fffffdg14/effffbg30/eg17/effffffff7g11/dfdfffffffff7fefffdfcg53/efffffff",
  "ff5g47/7faffffffffbg12/7fffffffeg27/7g25/bg50/effffff7f2"]

/-- Packed bitset 91 in the quad geo8r02neg z certificate. -/
noncomputable def certificateQuadGeo8R02NegZMask91 : Nat := sunMask% [
  "g299/9ffffffefffffeffffeg24/eg10/dg89/eg47/eg23/eg53/dg153/eg20/7g80/dg47/cfcg11/efffd",
  "fcg53/efffffffffcg61/cg71/eg71/dg51/dfdg39/dg23/dg187/7g29/ag71/bg11/ag27/dg35/dg29/cg",
  "50/eg101/eg11/eg22/bg27/7fffff5g29/7fffffdf7g27/5g35/5g32/eg83/eg35/eg28/3fff5fdg33/df",
  "dg17/bg21/7g23/5g13/7g18/effffefffdfdg60/effdffffffffeffffdg324/7ff7g59/dg29/5g47/7fff",
  "fffffeg47/eg47/eg11/eg47/efffffeffffeg29/eg54/eg17/effffdfffffbfffffffffdg17/dg31/bfff",
  "dg29/dg11/dg47/df7ffffffeffefbg30/6ffefag57/effffffff7ffdfffffffbfffefag297/cf7fffffff",
  "ff7feg41/7g51/eg11/7g11/eg56/6ffffefffdg25/7eg14/dffffffffeg17/eg10/bfffffffffcfdfffff",
  "ffff6fffffdfdg63/5g47/7fbg21/7g61/bg57/7f2"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R02NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R02NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R02NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R02NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R02NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R02NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R02NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R02NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R02NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R02NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R02NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R02NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R02NegZMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R02NegZMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R02NegZMask14
private noncomputable def m15 : Nat := certificateQuadGeo8R02NegZMask15
private noncomputable def m16 : Nat := certificateQuadGeo8R02NegZMask16
private noncomputable def m17 : Nat := certificateQuadGeo8R02NegZMask17
private noncomputable def m18 : Nat := certificateQuadGeo8R02NegZMask18
private noncomputable def m19 : Nat := certificateQuadGeo8R02NegZMask19
private noncomputable def m20 : Nat := certificateQuadGeo8R02NegZMask20
private noncomputable def m21 : Nat := certificateQuadGeo8R02NegZMask21
private noncomputable def m22 : Nat := certificateQuadGeo8R02NegZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo8R02NegZMask23
private noncomputable def m23 : Nat := certificateQuadGeo8R02NegZMask24
private noncomputable def m24 : Nat := certificateQuadGeo8R02NegZMask25
private noncomputable def m25 : Nat := certificateQuadGeo8R02NegZMask26
private noncomputable def m26 : Nat := certificateQuadGeo8R02NegZMask27
private noncomputable def m27 : Nat := certificateQuadGeo8R02NegZMask28
private noncomputable def m28 : Nat := certificateQuadGeo8R02NegZMask29
private noncomputable def m29 : Nat := certificateQuadGeo8R02NegZMask30
private noncomputable def m30 : Nat := certificateQuadGeo8R02NegZMask31
private noncomputable def m31 : Nat := certificateQuadGeo8R02NegZMask32
private noncomputable def m32 : Nat := certificateQuadGeo8R02NegZMask33
private noncomputable def m33 : Nat := certificateQuadGeo8R02NegZMask34
private noncomputable def m34 : Nat := certificateQuadGeo8R02NegZMask35
private noncomputable def m35 : Nat := certificateQuadGeo8R02NegZMask36
private noncomputable def m36 : Nat := certificateQuadGeo8R02NegZMask37
private noncomputable def m37 : Nat := certificateQuadGeo8R02NegZMask38
private noncomputable def m38 : Nat := certificateQuadGeo8R02NegZMask39
private noncomputable def m39 : Nat := certificateQuadGeo8R02NegZMask40
private noncomputable def m40 : Nat := certificateQuadGeo8R02NegZMask41
private noncomputable def m41 : Nat := certificateQuadGeo8R02NegZMask42
private noncomputable def m42 : Nat := certificateQuadGeo8R02NegZMask43
private noncomputable def m43 : Nat := certificateQuadGeo8R02NegZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo8R02NegZMask45
private noncomputable def m43c450 : Nat := certificateQuadGeo8R02NegZMask46
private noncomputable def m44 : Nat := certificateQuadGeo8R02NegZMask47
private noncomputable def m45 : Nat := certificateQuadGeo8R02NegZMask48
private noncomputable def m46 : Nat := certificateQuadGeo8R02NegZMask49
private noncomputable def m47 : Nat := certificateQuadGeo8R02NegZMask50
private noncomputable def m48 : Nat := certificateQuadGeo8R02NegZMask51
private noncomputable def m49 : Nat := certificateQuadGeo8R02NegZMask52
private noncomputable def m49c0 : Nat := certificateQuadGeo8R02NegZMask53
private noncomputable def m50 : Nat := certificateQuadGeo8R02NegZMask54
private noncomputable def m51 : Nat := certificateQuadGeo8R02NegZMask55
private noncomputable def m52 : Nat := certificateQuadGeo8R02NegZMask56
private noncomputable def m53 : Nat := certificateQuadGeo8R02NegZMask57
private noncomputable def m54 : Nat := certificateQuadGeo8R02NegZMask58
private noncomputable def m55 : Nat := certificateQuadGeo8R02NegZMask59
private noncomputable def m56 : Nat := certificateQuadGeo8R02NegZMask60
private noncomputable def m57 : Nat := certificateQuadGeo8R02NegZMask61
private noncomputable def m58 : Nat := certificateQuadGeo8R02NegZMask62
private noncomputable def m59 : Nat := certificateQuadGeo8R02NegZMask63
private noncomputable def m60 : Nat := certificateQuadGeo8R02NegZMask64
private noncomputable def m61 : Nat := certificateQuadGeo8R02NegZMask65
private noncomputable def m62 : Nat := certificateQuadGeo8R02NegZMask66
private noncomputable def m63 : Nat := certificateQuadGeo8R02NegZMask67
private noncomputable def m64 : Nat := certificateQuadGeo8R02NegZMask68
private noncomputable def m64c0 : Nat := certificateQuadGeo8R02NegZMask69
private noncomputable def m64c450 : Nat := certificateQuadGeo8R02NegZMask70
private noncomputable def m65 : Nat := certificateQuadGeo8R02NegZMask71
private noncomputable def m65c0 : Nat := certificateQuadGeo8R02NegZMask72
private noncomputable def m66 : Nat := certificateQuadGeo8R02NegZMask73
private noncomputable def m67 : Nat := certificateQuadGeo8R02NegZMask74
private noncomputable def m68 : Nat := certificateQuadGeo8R02NegZMask75
private noncomputable def m69 : Nat := certificateQuadGeo8R02NegZMask76
private noncomputable def m70 : Nat := certificateQuadGeo8R02NegZMask77
private noncomputable def m71 : Nat := certificateQuadGeo8R02NegZMask78
private noncomputable def m72 : Nat := certificateQuadGeo8R02NegZMask79
private noncomputable def m73 : Nat := certificateQuadGeo8R02NegZMask80
private noncomputable def m74 : Nat := certificateQuadGeo8R02NegZMask81
private noncomputable def m75 : Nat := certificateQuadGeo8R02NegZMask82
private noncomputable def m76 : Nat := certificateQuadGeo8R02NegZMask83
private noncomputable def m77 : Nat := certificateQuadGeo8R02NegZMask84
private noncomputable def m78 : Nat := certificateQuadGeo8R02NegZMask85
private noncomputable def m79 : Nat := certificateQuadGeo8R02NegZMask86
private noncomputable def m80 : Nat := certificateQuadGeo8R02NegZMask87
private noncomputable def m81 : Nat := certificateQuadGeo8R02NegZMask88
private noncomputable def m82 : Nat := certificateQuadGeo8R02NegZMask89
private noncomputable def m83 : Nat := certificateQuadGeo8R02NegZMask90
private noncomputable def m84 : Nat := certificateQuadGeo8R02NegZMask91

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [16, 26577, 93917, 63060, 63079, 195200, 38773, 78818, 160727, 49505, 279246, 27272, 108743,
    34685, 38919, 340031, 10024, 220082, 125122, 49220, 45198, 157786, 42571, 68984, 150241,
    10172, 101045, 34912, 10451, 412, 49293, 37644, 37603, 94368, 37559, 10267, 293781, 94479,
    27632, 115531, 210869, 69349, 322200, 222513, 259226, 79437, 175758, 312131, 64552, 139870,
    45844, 266437, 293850, 48189, 104284, 27662, 37812, 11485, 11214, 258407, 109401, 310164,
    247838, 315599, 63217, 312822, 220752, 49537, 27441, 150561, 80327, 220117, 241197, 35430,
    80020, 334910, 103146, 226487, 27823, 79908, 189264, 271484, 107870, 319333, 39472, 101237,
    299957, 70610, 37982, 124623, 286171, 39852, 163823, 158930, 104235, 160711, 104430, 61745,
    268253, 40537, 288039, 28385, 115915, 28261, 299129, 44039, 150899, 105258, 80546, 150836,
    158427, 35185, 43681, 12322, 303711, 151050, 80344, 79714, 195344, 123192, 52883, 48899, 1647,
    158401, 53756, 125780, 42868, 272092, 53968, 104739, 199234, 34857, 80366, 28359, 293906,
    61791, 272418, 200123, 13778, 340932, 2739, 178937, 186389, 217769, 229446, 14007, 255647,
    95797, 277947, 14044, 200251, 55671, 229464, 81404, 223623, 151529, 73044, 136739, 142969,
    304302, 304812, 3218, 261639, 171172, 167507, 85696, 319409, 309217, 123786, 171239, 206815,
    212102, 228307, 152059, 30603, 17751, 3664, 206214, 165890, 322700, 316104, 116097, 250164,
    149068, 294050, 28780, 228174, 233600, 229412, 312050, 123300, 252775, 293503, 101299, 243979,
    13749, 45484, 261543, 54340, 218214, 66433, 167068, 169636, 82015, 299412, 299427, 45503,
    169722, 359972, 311519, 36312, 242321, 101818, 84397, 113078, 82980, 194075, 242150, 194086,
    229340, 209549, 201194, 327310, 107372, 136492, 350467, 299216, 272193, 125809, 71454, 159137,
    66496, 221184, 142984, 84763, 317806, 301923, 147760, 229519, 67230, 357816, 139477, 49832,
    130940, 273163, 125950, 357834, 72595, 200425, 63387, 16997, 200465, 212744, 164651, 4622,
    17027, 241148, 17070, 280427, 108071, 244336, 48933, 55227, 67540, 158801, 36612, 132273,
    30263, 365480, 313121, 144277, 369550, 178370, 218128, 282133, 153454, 233941, 240775, 31718,
    229863, 294691, 331711, 103821, 317723, 123874, 206131, 38498, 278225, 201427, 126372, 193634,
    259292, 250607, 105829, 117315, 131421, 84197, 149387, 364119, 309251, 325326, 74219, 112894,
    267686, 205915, 148720, 294121, 81685, 48327, 136547, 2470, 269639, 325011, 271500, 250202,
    198178, 310183, 299367, 158466, 69026, 168884, 35546, 247160, 209499, 167080, 127536, 337847,
    226805, 64183, 116391, 294495, 54894, 101855, 108025, 40122, 169747, 40687, 279900, 29844,
    239638, 105016, 56391, 107519, 381022, 68457, 212560, 150109, 30140, 15468, 161979, 65581,
    4535, 268437, 147803, 144086, 262141, 193783, 30179, 189370, 31537, 218086, 309143, 46996,
    63445, 148788, 82740, 56444, 288237, 68759, 85040, 271637, 4906, 113449, 374450, 30331, 29124,
    48660, 109905, 15898, 187527, 149321, 253994, 317628, 226525, 131323, 98307, 144463, 271667,
    252955, 209720, 139197, 126388, 357840, 84172, 152040, 113549, 36842, 101515, 141076, 74102,
    31949, 1850, 136625, 66429, 236479, 193551, 189715, 348501, 292399, 209099, 321280, 290872,
    288181, 223326, 117780, 247128, 140433, 46962, 319488, 212371, 170080, 315050, 85097, 163255,
    14565, 187128, 116529, 85188, 279412, 3560, 117293, 152960, 16197, 46225, 63507, 355344,
    357930, 18953, 5978, 240811, 19014, 19038, 395117, 244678, 317909, 86662, 309436, 243230,
    395129, 209813]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [323069, 244804, 138018, 65909, 344671, 369751, 334489, 202282, 141312, 327640, 357541, 358063,
    358074, 202347, 395138, 357552, 148255, 352393, 207054, 242035, 263309, 395156, 209974,
    102492, 356937, 98827, 374223, 202647, 358102, 219050, 313457, 316288, 352448, 349103, 395178,
    358115, 115262, 213963, 302708, 354979, 118887, 395195, 357385, 373985, 313492, 20376, 358128,
    305936, 358156, 214041, 172045, 6864, 354879, 374318, 32557, 167843, 154310, 245414, 395208,
    172556, 21176, 7428, 395218, 309843, 231267, 154380, 296603, 312498, 346669, 395232, 58303,
    321518, 357001, 395261, 395277, 7678, 214497, 58468, 358448, 270318, 21605, 395289, 192088,
    338740, 367770, 395307, 386196, 363028, 374960, 179707, 21797, 255267, 347024, 88927, 88941,
    345261, 33028, 68958, 231533, 254858, 224828, 384641, 334000, 119713, 395319, 22002, 347104,
    319763, 22070, 395334, 358550, 173065, 165118, 384674, 395358, 176428, 203217, 395361, 306679,
    347162, 120108, 99241, 306698, 347936, 278461, 199042, 395387, 159943, 340196, 356214, 225139,
    395396, 358563, 353125, 358660, 358677, 358703, 278566, 368529, 395422, 393229, 203436,
    355087, 220963, 345449, 373092, 358758, 395438, 203585, 59921, 99653, 374423, 358774, 203645,
    23640, 370199, 184508, 215823, 90824, 386452, 356392, 106620, 271917, 336694, 281873, 9462,
    165366, 358815, 90980, 358832, 176544, 318735, 339414, 246317, 165419, 279464, 166676, 184739,
    384750, 204163, 193202, 321843, 346620, 348060, 156456, 278698, 392770, 395449, 9526, 91384,
    121514, 115351, 91447, 349829, 372368, 121587, 165511, 225598, 267575, 195188, 366450, 222341,
    372110, 77295, 395470, 297791, 349864, 355116, 355258, 347802, 374374, 395487, 141599, 60803,
    314571, 25321, 271946, 301428, 318987, 386266, 381576, 269804, 395501, 141639, 359081, 317493,
    350366, 100253, 135317, 371063, 359132, 359139, 319058, 359161, 345977, 162947, 395511,
    357110, 350872, 359237, 204717, 226102, 246896, 354181, 357411, 252651, 395527, 204736,
    135694, 359279, 359292, 122693, 242766, 217210, 350800, 343085, 93553, 350249, 61372, 359306,
    350265, 93654, 334578, 64436, 359324, 26334, 258322, 350828, 239433, 314840, 395537, 359581,
    355182, 241941, 160629, 100596, 395561, 357427, 337156, 247068, 331323, 175672]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [315666, 108708, 52555, 48123, 37522, 157737, 157770, 260653, 48806, 34368, 208652, 44732, 188,
    310123, 34473, 300220, 61552, 79093, 280, 217457, 66902, 111811, 301759, 66783, 64503, 160763,
    27263, 64641, 126931, 103100, 150283, 100722, 43713, 94201, 277818, 10212, 34604, 26724,
    10423, 49308, 198424, 34779, 68361, 248, 69903, 79035, 79045, 94234, 129139, 293640, 39095,
    281612, 369533, 148655, 547, 104115, 157851, 346688, 266428, 160774, 300228, 310439, 312803,
    211434, 193495, 199436, 115903, 49137, 79933, 70594, 299012, 103207, 205662, 823, 125171,
    169227, 188393, 267665, 150912, 259163, 235421, 107919, 108796, 11806, 80541, 49915, 124600,
    49644, 317541, 124502, 80161, 80177, 150665, 912, 268075, 11455, 199679, 127429, 260685,
    27881, 260914, 53829, 107958, 150831, 300278, 61796, 112573, 150633, 79539, 64116, 168494,
    69457, 250295, 72968, 140812, 50181, 325044, 233977, 74145, 139033, 28475, 267659, 268232,
    11689, 104444, 1398, 70966, 1443, 35988, 112532, 123528, 158277, 163898, 1784, 112330, 35457,
    44828, 290805, 54757, 3868, 127725, 180578, 46335, 123580, 13771, 186365, 95764, 199879,
    198567, 112719, 242166, 136679, 222259, 109864, 111651, 84774, 55133, 200498, 83628, 17099,
    5579, 132302, 319510, 361428, 143620, 123434, 209385, 124908, 354845, 79683, 95468, 260845,
    12230, 68510, 29279, 150892, 193461, 104618, 80432, 205841, 11532, 311100, 82800, 311440,
    130351, 266887, 292431, 109655, 197561, 142214, 241205, 36171, 206303, 261102, 80746, 29532,
    158316, 2712, 294300, 113052, 54322, 167037, 212175, 82901, 237073, 272481, 187687, 200193,
    17760, 175880, 223585, 2903, 2951, 107349, 268316, 109712, 35625, 14068, 128829, 300610,
    160916, 226863, 130251, 16879, 273444, 111594, 30120, 83587, 105044, 181470, 31436, 255948,
    190221, 167573, 313023, 304902, 338279, 294907, 31597, 110280, 395577, 360539, 97000, 229841,
    47054, 281706, 303221, 144405, 152929, 179104, 136891, 239932, 16117, 266843, 17556, 41299,
    348155, 132721, 206160, 38067, 50370, 74204, 255047, 372611, 149564, 234053, 317939, 255434,
    373640, 296005, 202483, 20135, 305845, 221723, 20237, 41504, 57654, 224221, 148365, 335238,
    352479, 310841, 41559, 224288, 373844, 7419, 336100, 256843, 194813, 165053, 306453, 231619,
    224958, 290496, 161666, 75832, 395592, 372976, 89557, 374357, 385682, 173987, 347529, 47633,
    370050, 343616, 347647, 395614, 373790, 291977, 90852, 360119, 321893, 234505, 215858, 195146,
    343819, 333147, 99782, 177234, 247566, 174588, 386237, 372177, 234598, 221895, 146618, 395631,
    322156, 359071, 345994, 160436, 370496, 386415, 239149, 387061, 277476]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 3, -4) (1, 1, 0) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat :=
  [166778, 123053, 94048, 93932, 157875, 180168, 42632, 78803, 34690, 10700, 26900, 94103, 66328,
    103036, 71091, 35242, 908, 34706, 37652, 26853, 107179, 208116, 44554, 43658, 10736, 66984,
    39421, 303718, 266354, 125189, 27889, 28368, 150962, 158124, 68517, 64921, 70857, 189120,
    139939, 250271, 104879, 46339, 199892, 117026, 85503, 199442, 140003, 125570, 52858, 1112,
    129940, 293034, 161337, 272342, 293875, 1675, 70738, 28714, 841, 37931, 112163, 166002, 3803,
    136536, 62184, 365083, 261351, 291531, 82112, 97598, 373563, 272914, 180716, 16940, 312200,
    159481, 304565, 320126, 211148, 98267, 235504, 115175, 220941, 374207, 370484, 373321, 322185,
    291466]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, 7, -8) (1, 1, 0) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [34329, 69647, 166778, 94048, 93932, 43566, 157875, 27164, 78803, 27175, 10701, 303830, 66328,
    124478, 26853, 103036, 52858, 70080, 71095, 66984, 1675, 70857, 104879, 104183, 37652, 10736,
    129940, 103385, 79973, 317053, 250271, 109768, 117026, 211148, 85503, 266354, 199442, 266632,
    261044, 291505, 101068, 272342, 293875, 70738, 28714, 841, 39421, 272561, 62184, 320473,
    107995, 261351, 14885, 101912, 259256, 244024, 272914, 355328, 180716, 159481, 152022, 3511,
    320126, 235504, 21344, 373163, 121453, 370484, 373319, 322185, 258251, 175392]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, 5, -8) (1, 1, 0) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [34365, 166778, 123053, 180168, 64479, 26900, 34690, 10700, 69808, 42632, 94103, 66328, 107179,
    44554, 210880, 34787, 228, 208116, 10736, 35242, 266554, 908, 31314, 125570, 150962, 158124,
    5306, 70738, 39619, 111338, 37931, 189120, 161350, 139939, 63721, 303718, 46339, 201479,
    140003, 70767, 282190, 52858, 293034, 272342, 161533, 40574, 112163, 166002, 235144, 209003,
    288063, 50439, 261351, 82114, 14908, 169737, 326894, 373563, 101914, 143120, 244024, 159481,
    334351, 304565, 85068, 83833, 85171, 98267, 16055, 235504, 123494, 247360, 220941, 346467,
    347696, 99965, 157005, 373321, 322185, 291466, 343109]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, 7, -8) (1, 1, 0) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [34329, 34365, 166778, 43566, 64479, 26808, 42632, 94103, 66328, 107179, 103036, 71095, 27369,
    27889, 10736, 35242, 43658, 210880, 66984, 266554, 150499, 208116, 158124, 317053, 303718,
    29379, 12855, 104879, 109768, 201479, 266354, 64543, 70767, 282190, 272342, 161533, 28714,
    841, 209003, 35487, 320473, 250271, 97530, 261351, 317597, 360300, 136500, 101912, 244024,
    355328, 147503, 159481, 334351, 83771, 152024, 320126, 85805, 206719, 83833, 85171, 98267,
    16215, 123494, 19157, 247360, 381203, 21344, 245443, 380641, 215612, 360086, 370235, 258251]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, 5, -8) (1, 1, 0) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [69647, 34329, 157737, 43566, 260653, 48806, 34365, 79093, 199386, 44732, 300220, 94290, 66898,
    301759, 217457, 103100, 69371, 64501, 160763, 277818, 69863, 115361, 150283, 27263, 100845,
    49308, 69737, 64641, 34779, 157875, 26724, 555, 107016, 43713, 208154, 79035, 68361, 69903,
    64052, 293640, 136208, 148655, 94234, 104115, 128617, 64543, 103036, 369533, 260685, 39095,
    10701, 310, 303830, 163350, 310439, 199436, 115482, 160774, 211434, 95556, 208786, 266354,
    79933, 312803, 35248, 150912, 80313, 317053, 103207, 259163, 107919, 823, 258485, 27881,
    71095, 199771, 12079, 317541, 48271, 331595, 254484, 49644, 79631, 70976, 28714, 43967, 80179,
    205662, 150499, 39421, 125171, 124600, 196107, 44090, 188393, 66984, 299012, 841, 11455,
    28145, 80541, 53829, 150979, 293875, 64923, 205880, 320053, 235421, 94869, 111345, 206489,
    26872, 260914, 268232, 11689, 193495, 320587, 112532, 107956, 158277, 193461, 1784, 112330,
    11532, 147138, 302518, 69457, 104879, 28886, 2117, 223585, 123658, 109768, 252886, 147521,
    233977, 354837, 79683, 66468, 139033, 260845, 64769, 70892, 267659, 129962, 266585, 150831,
    293893, 104618, 272170, 112423, 3868, 201598, 142866, 123580, 340638, 250271, 97530, 151105,
    179454, 255707, 294461, 72950, 317597, 17760, 199879, 198567, 38329, 261383, 235542, 136500,
    101912, 226863, 13385, 244302, 111651, 84774, 272918, 355328, 288307, 30120, 181466, 365511,
    300541, 175956, 84894, 126019, 98069, 15593, 152585, 152022, 132340, 261737, 361428, 211140,
    143620, 190299, 181715, 123434, 209385, 109952, 201443, 5116, 38067, 313151, 267214, 30674,
    67628, 95468, 136321, 64760, 28475, 12273, 35410, 45230, 150800, 12230, 1175, 150892, 11696,
    12061, 193933, 29379, 292431, 80673, 209025, 236741, 268521, 142214, 272561, 36171, 197583,
    261102, 80746, 46775, 266901, 158316, 71571, 221125, 320473, 103618, 294296, 54322, 167037,
    212175, 82901, 101780, 14885, 200207, 223293, 43107, 371560, 103730, 259193, 259256, 244024,
    229111, 81585, 273444, 111594, 130917, 147503, 83587, 105044, 211008, 73831, 55209, 149077,
    178304, 17099, 206045, 51042, 51059, 294858, 259756, 320083, 334351, 107541, 132269, 321418,
    179610, 83771, 320106, 3511, 320126, 31597, 85805, 110280, 201390, 395577, 319354, 97000,
    229841, 47054, 252916, 17370, 62407, 303201, 303221, 294665, 132524, 56149, 179104, 294707,
    17495, 105801, 261854, 67577, 137611, 54707, 72660, 16117, 266843, 17556, 16174, 18135,
    102327, 294391, 116581, 144507, 41299, 132721, 206160, 5148, 5157, 201536, 262294, 74204,
    262777, 368611, 255047, 69491, 19157, 247360, 141306, 373640, 299605, 360344, 224035, 202483,
    20135, 372709, 57577, 274676, 6764, 371888, 32495, 38609, 68871, 68885, 373844, 21087, 75445,
    390338, 21344, 245443, 194813, 346973, 183415, 359604, 210151, 224958, 173075, 318400, 290496,
    183773, 372976, 338985, 342180, 280635, 76973, 373145, 297295, 336630, 360086, 370178, 371000,
    90852, 360131, 234505, 234513, 215858, 395642, 60257, 121453, 314332, 372177, 374076, 184923,
    174626, 315628, 395655, 148508, 326298, 135330, 160436, 52345, 335079, 258251, 359558, 395675,
    279079, 100441, 351734, 372156, 240956, 93816, 157621]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 1, -4) (1, 1, 0) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat :=
  [52555, 315666, 34505, 142, 45169, 66783, 61552, 27164, 68209, 252741, 10212, 148687, 37652,
    157770, 27175, 78803, 157815, 488, 346692, 93932, 111811, 26911, 26853, 370642, 28168, 150665,
    107810, 280349, 49137, 34604, 70080, 266428, 266632, 103385, 115903, 11806, 199679, 248,
    70775, 69441, 35988, 1675, 80432, 54016, 108796, 180578, 272100, 316710, 200498, 5579, 159494,
    363940, 322827, 123244, 115818, 272342, 163898, 70857, 205841, 260851, 311100, 139364, 912,
    285650, 266887, 294164, 197561, 62184, 286829, 180482, 72939, 113052, 178127, 261351, 14050,
    109726, 14068, 301808, 14136, 72042, 272978, 294799, 196233, 291704, 294880, 255956, 319407,
    209343, 369272, 136891, 239932, 3583, 348155, 84179, 326501, 32842, 165053, 231509, 231619,
    374357, 347647, 315410, 320383, 227520, 298304, 175184, 345994, 370484, 373349]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, 3, -8) (1, 1, 0) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [69604, 52555, 26786, 34505, 66783, 208116, 107810, 124464, 103041, 27175, 148687, 10103, 37652,
    78803, 208502, 199404, 10212, 208467, 199578, 252741, 293871, 26911, 11806, 49137, 363940,
    249, 104486, 115903, 104183, 38094, 35924, 124523, 103385, 912, 73798, 18017, 237217, 31799,
    262414, 357503, 52803, 158039, 70836, 30725, 95263, 115818, 272342, 1709, 66788, 285650,
    266887, 101655, 189676, 81072, 180578, 108898, 286829, 123593, 113052, 178127, 177047, 294246,
    372199, 294479, 14050, 301808, 14136, 272100, 144031, 316710, 151826, 171032, 136891, 212693,
    267170, 123444, 85506, 326501, 395688, 395704, 67722, 173112, 366055, 386574, 227520, 216174,
    333320, 371348, 298820, 391387]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, 1, -8) (1, 1, 0) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [52555, 108708, 37522, 315666, 280, 100722, 66783, 68209, 157770, 10212, 107106, 157815, 107179,
    27369, 346688, 300228, 111811, 208467, 208116, 249, 281612, 104183, 79045, 34604, 266428,
    35988, 80161, 280349, 49122, 49137, 10915, 254340, 150633, 54016, 79537, 11806, 357483, 95772,
    72968, 316710, 200498, 5579, 317469, 150869, 158124, 70594, 272342, 163898, 80432, 205841,
    311100, 115903, 266887, 81072, 197561, 322489, 180482, 261554, 113052, 67160, 177047, 261351,
    372199, 116707, 107349, 14068, 128829, 325044, 261663, 63414, 196233, 250530, 344171, 294907,
    255956, 319407, 83833, 206092, 136891, 239932, 16215, 395723, 41559, 224288, 381203, 306453,
    380641, 231619, 374357, 347529, 184306, 347647, 320383, 234598, 33832, 92707, 333431, 345994]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [69604, 37522, 26786, 157770, 266335, 208116, 103045, 107810, 199404, 208467, 78888, 26911,
    27369, 104183, 249, 303891, 61625, 128581, 363940, 111811, 35924, 158373, 266632, 30725,
    124523, 103385, 150633, 912, 104164, 30771, 12369, 80771, 95764, 316710, 73798, 212693,
    316177, 326501, 52803, 158039, 150869, 115818, 80432, 12651, 357483, 81072, 101136, 29468,
    286829, 311542, 13911, 177047, 61901, 372199, 301808, 143066, 272978, 294799, 109868, 179537,
    105629, 261663, 319529, 230002, 62067, 300888, 395704, 395732, 133964, 191530, 381203, 32842,
    395747, 374357, 354509, 241708, 370289, 216174, 42043, 33832, 185238, 333320, 371841, 298820,
    353793, 391387]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [26594, 315666, 48123, 108708, 166778, 37522, 157770, 157737, 48806, 34365, 78847, 188, 123053,
    280, 63963, 111811, 301759, 228, 310123, 129139, 103100, 100722, 34604, 79009, 10423, 34690,
    49308, 26724, 34779, 157815, 79045, 44548, 126931, 157807, 94103, 10332, 69903, 66328, 107179,
    39095, 157851, 70008, 555, 266428, 64543, 64479, 346688, 293814, 300228, 10784, 268075, 42632,
    180212, 312803, 208116, 210880, 104444, 260850, 107919, 211434, 70976, 37911, 104134, 205662,
    266554, 111338, 37931, 303891, 108798, 63721, 229287, 129760, 260845, 80541, 11979, 35988,
    123213, 39619, 54016, 150912, 70767, 79683, 53829, 1261, 282190, 1092, 35211, 124600, 150962,
    150875, 112330, 267665, 150633, 235144, 200972, 69457, 139033, 103491, 64752, 44018, 321879,
    107958, 293874, 193461, 64921, 1784, 125171, 82860, 115003, 123580, 13771, 351840, 72968,
    128829, 170417, 252886, 170981, 229974, 259725, 36780, 343460, 14632, 226698, 239932, 74145,
    64144, 70882, 11689, 150892, 158124, 80386, 70594, 95653, 161533, 95529, 79539, 124502,
    147262, 44828, 29405, 375286, 127725, 80746, 114969, 81208, 167269, 46335, 340054, 206489,
    303141, 14908, 272772, 112719, 35625, 14068, 243777, 107155, 159344, 359344, 118090, 187190,
    325044, 250513, 168661, 29072, 55950, 193800, 334351, 101482, 338279, 85068, 152024, 206719,
    17368, 312225, 281706, 143622, 293685, 327341, 72660, 201479, 354845, 70686, 12230, 163898,
    104618, 198637, 80432, 272170, 11532, 205558, 290805, 3868, 36171, 206303, 261102, 29532,
    50439, 186365, 71687, 294300, 325730, 12973, 50057, 50493, 13031, 159108, 201058, 161907,
    300610, 286874, 256049, 322009, 140263, 206581, 291349, 101914, 73107, 244024, 273444, 111594,
    43233, 179537, 4440, 50181, 73767, 105044, 241364, 68729, 158777, 159412, 198750, 82699,
    167573, 164671, 304565, 313023, 304902, 158820, 294907, 83833, 85171, 309061, 47054, 47067,
    15920, 30357, 205764, 123434, 179118, 123862, 65264, 132694, 69262, 30491, 382988, 5043,
    16215, 150119, 67333, 50374, 5173, 123494, 20022, 133778, 20135, 57654, 395774, 274676, 41559,
    395780, 75445, 359876, 381203, 197312, 256843, 194813, 318324, 154402, 172723, 387505, 192064,
    7697, 220941, 260578, 395793, 207391, 319757, 359818, 22053, 183641, 234373, 214814, 290496,
    161666, 395809, 374357, 275894, 59739, 395832, 173987, 347529, 215612, 342271, 241749, 364901,
    90659, 99680, 347647, 395841, 33545, 381428, 291977, 358790, 307375, 360119, 215858, 168813,
    260418, 395863, 361079, 343811, 48391, 174588, 386237, 234598, 216206, 99965, 340367, 384208,
    350657, 166753, 221895, 185187, 232849, 25389, 326290, 92700, 185325, 61102, 135233, 359638,
    175200, 345994, 360278, 239149, 277476, 359558, 291466]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [52555, 100648, 100621, 93962, 26900, 34473, 208652, 300220, 79093, 61552, 311023, 10212, 66898,
    27263, 248, 64503, 280290, 277818, 66783, 150283, 148655, 34368, 69360, 160763, 79129, 293640,
    125570, 80161, 49137, 34787, 198424, 168461, 112163, 111559, 140003, 10736, 12254, 293034,
    49644, 299012, 115903, 189120, 823, 205626, 250295, 237073, 223585, 199436, 208467, 64769,
    49915, 1112, 112532, 150831, 115821, 188393, 70738, 205841, 311100, 272181, 103207, 908,
    161350, 139939, 158496, 331651, 54322, 200193, 109712, 84796, 83587, 159481, 65639, 132302,
    304587, 309185, 164677, 46651, 209385, 132721, 74205, 7419, 386447, 125059, 293365, 343616,
    234505, 258031, 146618]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 7, -8) (1, 1, 0) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [52555, 208652, 34329, 34473, 26808, 300220, 69808, 79093, 61552, 64501, 111559, 10212, 79035,
    66783, 27263, 150283, 66898, 248, 157875, 277818, 160763, 157831, 148655, 299012, 34368,
    44732, 71091, 94041, 198424, 49644, 80161, 293640, 28714, 280290, 193495, 70540, 317053,
    235421, 205518, 223585, 51059, 199436, 43713, 64769, 268232, 45236, 112532, 150831, 188393,
    151036, 95556, 311100, 103207, 320053, 823, 11455, 136449, 158316, 249720, 317597, 200193,
    96573, 226863, 109768, 161599, 83587, 65639, 83771, 395577, 209385, 41299, 132721, 5116,
    38067, 152126, 74204, 373640, 57519, 7419, 306453, 372976, 343616, 234505, 353563, 135119]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 5, -8) (1, 1, 0) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [52555, 100648, 100638, 260646, 34310, 126922, 100621, 26900, 93962, 34706, 10212, 112236,
    78921, 64503, 10296, 66783, 61552, 69360, 157875, 63986, 49248, 79064, 128575, 27991, 34368,
    94041, 823, 34787, 272227, 150281, 79129, 163357, 10736, 123180, 12254, 1398, 293034, 115838,
    908, 112163, 258439, 290149, 151500, 248648, 65639, 208467, 140003, 95195, 150831, 115821,
    112573, 188393, 311101, 27545, 161350, 139939, 158316, 223173, 331651, 206478, 322705, 200193,
    160911, 326894, 84796, 126264, 4684, 163247, 159481, 140932, 132302, 256099, 46651, 142440,
    132721, 5116, 62053, 74205, 352485, 224248, 395883, 7419, 125059, 343616, 264618, 386464,
    62723, 210466, 77248, 121741]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 7, -8) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [100638, 126922, 34310, 100621, 93962, 34329, 78921, 79093, 311023, 10212, 112236, 157875,
    160763, 10296, 64501, 150283, 199524, 157831, 63986, 27991, 38809, 27732, 205626, 161350,
    34787, 79064, 193495, 317053, 112163, 142368, 94041, 266458, 79129, 79027, 12254, 115838, 823,
    258439, 158316, 237073, 290149, 96573, 137403, 248648, 208467, 64783, 269890, 95195, 279572,
    112532, 150831, 311101, 236328, 136449, 255865, 206478, 317597, 200207, 160911, 326894,
    235542, 39775, 31060, 109768, 84796, 161599, 83587, 365511, 67293, 84967, 143503, 51059,
    190221, 304587, 83771, 17218, 142440, 17576, 249752, 55536, 132721, 62053, 5157, 74205,
    352485, 231215, 318288, 316431, 296917, 264612, 195118, 121741, 258031, 353561, 135119]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 5, -8) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [69647, 34329, 126922, 315666, 37522, 157737, 157770, 43566, 34365, 48806, 44732, 79093, 94290,
    178918, 64501, 10103, 217457, 160763, 150283, 301759, 111811, 100722, 208154, 107179, 157875,
    107016, 64060, 10332, 79035, 107106, 300228, 10784, 555, 70008, 346688, 208467, 27369, 248817,
    188212, 199436, 64529, 266458, 208116, 266428, 260850, 211434, 266354, 1784, 53736, 148655,
    95556, 104134, 150499, 150869, 79537, 317053, 158373, 45236, 35988, 293875, 199771, 303891,
    205518, 11457, 217731, 300365, 107958, 123213, 161533, 64923, 70976, 344030, 49122, 66468,
    193495, 124600, 71095, 158124, 95529, 150633, 28714, 147138, 267659, 129962, 129522, 150800,
    112532, 150831, 823, 11455, 255865, 322489, 242026, 13771, 206493, 272772, 198567, 290149,
    14068, 128829, 252886, 359344, 250513, 170981, 317469, 147521, 267719, 237219, 212693, 64760,
    44018, 254340, 193461, 80432, 317754, 35457, 29405, 30771, 268521, 81072, 80771, 158316,
    302518, 200972, 250271, 107993, 294296, 249720, 179454, 95772, 67160, 261351, 279602, 317597,
    303141, 116707, 200207, 128810, 239591, 223293, 153092, 31060, 109768, 140299, 109868, 84774,
    355328, 288307, 147503, 83587, 241366, 365511, 159412, 261663, 98069, 5579, 196233, 51059,
    151903, 255958, 152024, 132340, 261737, 201390, 178174, 186597, 17316, 281706, 190544, 201443,
    38551, 16215, 5157, 123494, 199989, 3690, 205884, 136449, 180384, 270059, 29379, 35487,
    308904, 142214, 266901, 71571, 12855, 123580, 223556, 107323, 167037, 212175, 13940, 201058,
    240970, 130015, 103740, 101912, 226863, 130251, 272978, 15303, 273444, 179537, 105044, 294847,
    190201, 178304, 17099, 63439, 31531, 51042, 131050, 250530, 167573, 320083, 334351, 83771,
    17218, 294907, 85805, 83833, 319354, 97000, 47067, 17368, 290035, 230002, 303201, 132524,
    226698, 65264, 239932, 103831, 229618, 139156, 137611, 72660, 316177, 30491, 17576, 116581,
    144507, 5173, 350928, 327074, 223531, 62067, 218795, 300888, 352313, 247360, 234126, 395704,
    110486, 148198, 213639, 271771, 213783, 325164, 57519, 245029, 372711, 251450, 197896, 191530,
    373844, 318288, 376534, 381203, 395899, 256843, 338666, 313756, 194803, 21392, 21454, 289094,
    168992, 379130, 380641, 338790, 367784, 241708, 347529, 264579, 110995, 264612, 337569, 99682,
    358790, 174247, 90852, 360119, 162767, 301184, 301215, 395911, 23991, 365207, 207723, 174511,
    247566, 314328, 347827, 238864, 395655, 33836, 185238, 148508, 326298, 353563, 359067, 138408,
    333431, 160436, 239141, 395935, 269568, 52345, 258251, 353599, 371841, 291466]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [108708, 166778, 300220, 199386, 78847, 249, 69903, 68209, 79045, 280290, 94234, 42632, 129139,
    43713, 39095, 69737, 277818, 27263, 64479, 10423, 66328, 312803, 34604, 34779, 293640, 369533,
    310439, 49308, 27881, 196107, 299012, 43967, 254484, 49644, 266554, 107919, 66898, 103100,
    210880, 53829, 112330, 151036, 80161, 94099, 79683, 260845, 266585, 272170, 54016, 11532,
    196030, 235421, 205662, 2117, 340054, 72968, 123658, 30120, 187190, 152585, 85068, 301847,
    5116, 38067, 354845, 74145, 64144, 139033, 70892, 136321, 70686, 268232, 80541, 11689, 12230,
    150892, 163898, 104618, 150912, 235144, 292431, 3868, 36171, 261102, 80746, 222597, 294176,
    69457, 261554, 104879, 13021, 72950, 223585, 256049, 272918, 369138, 107155, 111594, 43233,
    206045, 15593, 167547, 295068, 338279, 320106, 31597, 206719, 229974, 85171, 360539, 229841,
    47054, 303221, 143622, 123434, 179104, 54707, 132694, 69262, 18135, 132721, 5148, 113923,
    19157, 373640, 202483, 274676, 41559, 38609, 118928, 231215, 75445, 21344, 183415, 207391,
    275894, 373145, 336630, 347647, 234505, 215858, 395642, 343811, 184923, 234598, 277476,
    359558]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 3, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [74, 26911, 199386, 69371, 43713, 27263, 103045, 249, 64641, 39095, 277818, 369533, 10701,
    303830, 312803, 66898, 78888, 34779, 107143, 353851, 49308, 107810, 254484, 80243, 43967,
    235421, 27758, 35844, 268232, 52803, 66984, 54016, 12079, 841, 142778, 80305, 208786, 259163,
    11823, 125171, 193822, 79683, 70690, 158039, 70594, 151036, 104618, 11532, 142866, 71548,
    61901, 2117, 72968, 166325, 282444, 73798, 84967, 365458, 152585, 295068, 132656, 105185,
    354837, 260845, 64664, 70892, 136321, 28475, 80541, 70930, 35924, 12230, 35225, 158277,
    112330, 299012, 272170, 1312, 150912, 71053, 142998, 193933, 12651, 292431, 80691, 29468,
    36171, 261102, 179306, 222603, 72888, 69457, 104879, 311542, 299206, 177047, 222843, 72950,
    14885, 2903, 2228, 14050, 128842, 143066, 261383, 123658, 316710, 111651, 272918, 84894,
    126019, 390692, 15593, 294858, 290219, 320106, 3511, 320126, 31597, 85171, 360539, 312174,
    252916, 294665, 327341, 105801, 16174, 5001, 18135, 212139, 262255, 5148, 201536, 19157,
    254115, 57577, 380207, 38609, 68871, 21087, 75445, 390299, 183415, 379118, 359604, 207391,
    275894, 163523, 238509, 373145, 297295, 232108, 336630, 234505, 215862, 395642, 339381,
    165484, 333320, 366801, 359638, 359558]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 1, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [26594, 48123, 108708, 100638, 63963, 79045, 78847, 249, 69903, 78921, 10423, 129139, 103045,
    38809, 10296, 39095, 157807, 66328, 312803, 94041, 79129, 49308, 205626, 64479, 79064, 236328,
    42632, 34779, 53829, 54016, 37931, 196030, 27991, 161350, 100668, 94103, 70767, 79683, 64664,
    35844, 282190, 269890, 11532, 80305, 235144, 294176, 2117, 340054, 72968, 128842, 272111,
    107155, 187190, 102192, 248648, 309121, 193822, 85068, 301847, 201479, 74145, 64144, 210880,
    139033, 260845, 70882, 12309, 80541, 1261, 11689, 12230, 11971, 150892, 115821, 163898,
    104618, 125171, 170656, 375286, 261102, 80765, 258439, 46335, 321359, 261554, 343375, 280115,
    12973, 61901, 14884, 39775, 291349, 80868, 161599, 132097, 365458, 195331, 344250, 338279,
    290217, 85171, 309061, 212647, 179118, 327341, 211044, 132694, 18133, 62053, 63250, 352485,
    274676, 41559, 395943, 75445, 231436, 379118, 316431, 88908, 59739, 121013, 241749, 155930,
    90659, 366328, 215862, 391952, 343811, 353381, 216206, 146636, 359638, 239206, 359558]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 3, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [74, 108708, 26594, 68209, 26911, 69371, 78847, 249, 64641, 82, 78921, 10347, 103045, 79045,
    34436, 10296, 303796, 107143, 69723, 94041, 64479, 43713, 312803, 42632, 210880, 96120,
    266554, 27758, 161350, 64664, 52861, 35225, 236328, 242275, 193822, 78888, 79064, 28073,
    158039, 299012, 151036, 235146, 294176, 61901, 340054, 128842, 282444, 272111, 286269, 107155,
    102192, 152585, 248648, 309121, 85068, 85086, 105153, 74145, 70892, 136321, 35844, 80541,
    70930, 1261, 11971, 105295, 205920, 80691, 36171, 179306, 321359, 104879, 299206, 280115,
    12973, 13021, 72968, 109743, 39775, 111651, 272918, 131995, 73798, 132097, 14551, 290217,
    31597, 206719, 85171, 309063, 190502, 212647, 211044, 132692, 18133, 212139, 62053, 201536,
    118717, 355692, 335990, 302763, 68871, 395966, 269184, 231436, 395971, 379118, 316431, 207391,
    59739, 163523, 241749, 184354, 373145, 366328, 336630, 333041, 215862, 395642, 343811, 176562,
    297509, 210418, 165484, 353381, 333320, 395994, 290691]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 1, -8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [26581, 69604, 26665, 63060, 157729, 69647, 195200, 208502, 199404, 94245, 94319, 314906, 26911,
    249, 38919, 340031, 44732, 208154, 63594, 310, 129664, 266354, 208467, 69836, 103045, 64529,
    78888, 208116, 10347, 408, 150281, 198424, 69371, 311012, 266335, 94083, 43713, 44615, 188212,
    312131, 248817, 298940, 258485, 205473, 64060, 27334, 115531, 303830, 217481, 109282, 311408,
    396001, 104274, 150393, 115584, 293848, 160774, 128617, 243517, 211520, 64022, 226487, 317541,
    272181, 344030, 79908, 39462, 289951, 61625, 11455, 11457, 299957, 128581, 35430, 147138,
    334910, 299136, 300248, 355270, 158017, 330897, 27441, 80196, 315599, 823, 220752, 80292,
    129962, 70775, 12230, 260867, 80554, 71095, 205880, 80243, 43967, 147235, 136321, 268253,
    30725, 1647, 299078, 158277, 299129, 12061, 129522, 70539, 303711, 52803, 123184, 158938,
    70930, 44039, 150869, 44090, 39557, 64664, 64752, 35397, 45216, 150844, 320587, 196107,
    288039, 123252, 151036, 28714, 95263, 169590, 188392, 199771, 299012, 71053, 28730, 272042,
    158039, 95434, 272696, 116097, 29379, 112415, 196492, 147336, 299331, 189663, 206254, 112423,
    302518, 81915, 126061, 250271, 209085, 211808, 143066, 223293, 81441, 35373, 272640, 370667,
    95907, 187183, 355328, 43195, 273444, 181466, 158760, 164371, 29130, 171231, 361428, 312174,
    247144, 181715, 322667, 16174, 18135, 158879, 5157, 67333, 350482, 105267, 180384, 170654,
    36057, 317754, 267694, 46718, 54757, 149068, 101655, 226736, 81072, 308904, 303911, 189573,
    130384, 36171, 266903, 142866, 160884, 71548, 13749, 223556, 72888, 107993, 294296, 30872,
    166810, 28886, 116278, 293605, 161867, 49684, 50469, 299206, 351844, 221162, 222856, 95797,
    127536, 36312, 351644, 127006, 72048, 159137, 299487, 187768, 73082, 130048, 326512, 226863,
    140299, 229111, 14291, 73180, 290181, 217989, 147653, 236783, 212245, 14400, 116865, 351071,
    96772, 355315, 190096, 109868, 111651, 272918, 131995, 247128, 252886, 288307, 237138, 108033,
    140453, 125979, 83587, 105629, 73798, 14497, 270412, 4508, 50984, 170899, 126019, 211110,
    4635, 390692, 31479, 17078, 261787, 190502, 47059, 41222, 293523, 17407, 303201, 209368,
    237191, 63785, 152929, 226539, 190544, 261450, 67577, 31851, 181607, 201443, 209722, 127898,
    212139, 116581, 144507, 38559, 17711, 262414, 304666, 241444, 16326, 166065, 340673, 117350,
    170625, 105295, 13423, 322479, 272439, 250164, 30771, 348732, 13580, 115966, 294176, 327192,
    50454, 55607, 292397, 159058, 164027, 38247, 321294, 96411, 299455, 163131, 46191, 2228,
    293235, 267005, 235713, 113086, 301808, 235538, 355370, 38383, 181311, 12522, 101912, 72130,
    244298, 372239, 310884, 170216, 211929, 217825, 229874, 222881, 302320, 242352, 29967, 152302,
    143904, 115049, 83153, 294558, 131763, 256079, 356843, 228274, 72373, 294799, 65540, 68457,
    30120, 126264, 73763, 125993, 150109, 233916, 294847, 151815, 15542, 319529, 201390, 230002,
    153459, 327312, 132524, 41236, 180040, 181593, 123884, 105801, 132656, 137611, 65751, 236995,
    164795, 51203, 233977, 16271, 200733, 85506, 181208, 153050, 63517, 44355, 201536, 165888,
    340530, 74581, 221441, 64828, 2468, 292182, 13911, 158539, 177047, 109530, 239797, 208905,
    108023, 43107, 222641, 109005, 29890, 104961, 309007, 327268, 282571, 282644, 266794, 41120,
    241148, 73893, 113451, 85188, 62433, 56149, 206092, 273252, 209385, 195440, 350917, 355344,
    45612, 290296, 18201, 396030, 199269, 250814, 118206, 113607, 262464, 396036, 141120, 295180,
    144687, 118215, 348860]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [284968, 194415, 113697, 362430, 355433, 355452, 355462, 105957, 355477, 396062, 309392, 218795,
    372455, 317917, 255057, 355520, 133393, 221671, 234126, 65849, 395704, 355573, 148102, 390412,
    352326, 213639, 331991, 182472, 230594, 396066, 371630, 263175, 202282, 295937, 244982,
    358063, 352374, 202351, 355648, 133773, 207054, 355692, 202402, 87370, 20127, 57519, 319732,
    356939, 396081, 67722, 182667, 219048, 197931, 118844, 139698, 133928, 333926, 296089, 354979,
    133964, 371888, 172011, 68871, 396100, 194734, 396126, 259599, 20572, 296209, 377339, 355789,
    396141, 119064, 355834, 389931, 74849, 248390, 196905, 357185, 320303, 75276, 372024, 191913,
    21087, 396157, 390338, 355923, 306367, 390299, 355955, 194813, 326544, 251938, 21980, 88965,
    124169, 119717, 110774, 192221, 390912, 326033, 296699, 119776, 296707, 359816, 356092,
    345336, 296749, 318429, 328178, 328200, 257181, 154878, 271898, 326950, 356154, 183728,
    306648, 106390, 313874, 396164, 395361, 192373, 99241, 225015, 89528, 275828, 33359, 324070,
    176910, 396185, 395396, 339067, 356243, 385697, 203421, 211318, 396201, 238401, 155624, 67984,
    292761, 345441, 192830, 221806, 289438, 163523, 238470, 121074, 198093, 396210, 166649,
    358854, 371764, 232231, 396233, 165419, 337295, 37299, 121252, 91156, 225416, 396253, 388189,
    396268, 246320, 99765, 340852, 365207, 276612, 193099, 210418, 321141, 246339, 312656, 349718,
    371907, 60407, 197247, 156446, 346610, 9526, 9611, 356416, 339577, 216174, 314328, 121597,
    165511, 60594, 267571, 336794, 388711, 317021, 248500, 99965, 366450, 204308, 350348, 284161,
    246439, 121738, 77313, 156639, 380065, 165595, 91780, 356457, 396279, 278745, 356464, 302838,
    381282, 121817, 290592, 24787, 249328, 232676, 299811, 276865, 168188, 396301, 91872, 350710,
    146340, 350720, 24866, 330697, 396317, 225845, 92086, 225865, 188056, 396323, 219956, 156983,
    371834, 25385, 185238, 60924, 146636, 333320, 66752, 204507, 134986, 333355, 326318, 366667,
    285934, 372142, 258251, 246896, 389691, 226154, 61257, 93344, 93379, 93407, 122693, 227695,
    217272, 343085, 396338, 333618, 207972, 226376, 396357, 327062, 141934, 136045, 136054,
    129098, 157534, 157550, 239512, 389093, 142004, 241941, 325002, 396383, 205348, 391387]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [63079, 34365, 38781, 48806, 34505, 43566, 34329, 64641, 26786, 10024, 27144, 303690, 94234,
    10103, 64501, 37603, 63160, 217457, 157875, 148655, 107810, 252741, 49283, 104183, 128537,
    142072, 260685, 79093, 69875, 285984, 160763, 79035, 199436, 293781, 220082, 555, 79933,
    27175, 64544, 34620, 112084, 69863, 66898, 11485, 331595, 101047, 26872, 27881, 69737, 293871,
    27929, 45198, 220334, 139870, 79631, 107016, 249554, 198482, 27662, 150800, 80058, 157786,
    115499, 68361, 35924, 107956, 11271, 27823, 39421, 302313, 125171, 48271, 369533, 222513,
    104739, 1175, 163823, 103207, 63217, 104115, 66468, 79714, 266632, 310439, 28592, 302155,
    293926, 80313, 259163, 160711, 70235, 272093, 95468, 53968, 12322, 123244, 48899, 27845,
    80327, 235421, 28475, 267659, 217731, 39852, 103385, 266545, 841, 95153, 320053, 111345,
    62205, 103036, 103282, 70892, 61745, 12273, 104536, 150831, 52883, 11696, 35248, 28410,
    158924, 1709, 103146, 127029, 12369, 200082, 158316, 253973, 327310, 261383, 304302, 293477,
    17070, 126305, 226525, 64769, 70690, 35410, 193495, 293875, 70610, 124523, 72797, 70976, 1784,
    293893, 79657, 101645, 223151, 35487, 255865, 112932, 142214, 66403, 97433, 201598, 211072,
    271500, 252775, 198182, 286829, 104879, 3949, 35550, 64856, 72950, 169722, 255647, 223623,
    151474, 67429, 371560, 228214, 278062, 40205, 291008, 282449, 317117, 110141, 316710, 84763,
    147503, 3218, 105600, 291673, 30140, 229582, 164651, 4622, 171172, 280427, 309063, 110294,
    65674, 15912, 190283, 171032, 317723, 267170, 117293, 322836, 41299, 152059, 206160, 40512,
    3664, 40537, 35976, 112532, 150979, 193461, 66984, 125788, 28261, 42870, 272170, 37982, 95556,
    12079, 80673, 236743, 101687, 268521, 272561, 148768, 188426, 293503, 39709, 161852, 103596,
    221125, 123580, 178941, 209099, 167037, 179454, 82901, 67158, 54399, 311490, 299427, 372199,
    45489, 14885, 303141, 200193, 277947, 2903, 35625, 269674, 107372, 335530, 167357, 109768,
    130251, 81585, 103459, 116802, 272898, 130623, 236758, 158729, 36441, 84491, 136791, 299257,
    167425, 151634, 130683, 327362, 178264, 280099, 46925, 190049, 82516, 300457, 181674, 144031,
    105044, 365511, 63387, 211008, 85696, 151826, 18017, 110280, 309217, 188376, 48660, 47054,
    211140, 190299, 294677, 218465, 294707, 17472, 103821, 309243, 98307, 294724, 206815, 30399,
    212102, 140543, 278225, 201427, 266843, 123444, 305007, 139197, 3590, 50333, 152040, 46225,
    84197, 304645, 5148, 74102, 201522, 30653, 108108, 262294, 326501, 327074, 112864, 357503,
    181755, 102381, 212805, 319562, 48690, 45616, 171431, 390782, 194446, 319596, 291402, 319625,
    235773, 69491, 247360, 141306, 373640, 299605, 360344, 224035, 102492, 57577, 309701, 102591,
    167709, 371648, 249802, 67855, 326738, 256904, 119772, 172913, 318414, 154856, 173112, 371501,
    225139, 391022, 356227, 357631, 342180, 23329, 280635, 307227, 396397, 384863, 318735, 339381,
    396401, 291272, 166676, 281927, 227520, 370289, 121453, 114699, 297695, 372177, 374076,
    184923, 174626, 315628, 270351, 216356, 24905, 342623, 252388, 246763, 25321, 386266, 308288,
    141639, 162881, 175453, 370596, 93449, 351732, 371348, 371115, 371366]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16, 108707, 199386, 260653, 63127, 34912, 277818, 37652, 150245, 69903, 94775, 301759, 124464,
    269867, 279246, 27276, 26752, 42571, 248562, 115361, 39095, 108743, 104486, 293957, 140992,
    34685, 11806, 70423, 27263, 79683, 80541, 272342, 150912, 66788, 130917, 125950, 62407, 31718,
    29189, 171119, 54050, 38094, 11689, 28359, 61791, 115760, 28385, 158427, 317578, 912, 180506,
    266887, 97399, 197583, 285502, 193551, 259696, 294204, 168884, 169636, 4010, 104904, 311519,
    294479, 109736, 13277, 299498, 13385, 111594, 73831, 84894, 229841, 253994, 123434, 179104,
    294979, 105185, 5116, 295574, 209974, 274676, 172556, 319763, 296720, 290496, 203436, 198076,
    193202, 370559, 372156]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [108707, 126922, 260653, 48822, 208661, 63127, 109172, 180168, 269589, 26752, 115361, 94775,
    124464, 82, 69903, 269867, 34655, 27788, 321380, 26648, 69723, 78961, 108743, 103130, 157964,
    11613, 277818, 293957, 104505, 61672, 303768, 279252, 80541, 49644, 104486, 52823, 70423,
    34684, 100899, 35844, 101540, 129888, 40549, 124623, 64696, 259696, 4010, 14430, 137139,
    175946, 84894, 212403, 140992, 54050, 38094, 12114, 123181, 95483, 2280, 64789, 124600, 66788,
    317578, 101104, 180506, 130086, 96160, 97399, 36143, 179306, 294204, 168884, 271554, 108925,
    2796, 50496, 294479, 248003, 109736, 13385, 117466, 130580, 131616, 159175, 40791, 45516,
    304733, 4535, 229841, 196643, 123851, 102311, 294979, 17576, 118172, 396423, 295274, 18455,
    274676, 74641, 355794, 296272, 357268, 74900, 331521, 301394, 371817, 371841, 240363]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [16, 74, 199386, 82, 37559, 34912, 150241, 277818, 27272, 42571, 10172, 108743, 10829, 27263,
    34685, 353851, 150561, 241197, 140992, 69723, 150912, 79683, 80541, 300365, 49644, 28385,
    79537, 66788, 163696, 101136, 2117, 222843, 209499, 125950, 84894, 229841, 17509, 105185,
    54050, 35844, 43681, 61791, 158427, 236479, 322489, 197583, 193551, 179306, 13778, 168884,
    169636, 95764, 12952, 38275, 166259, 40734, 13385, 15303, 200425, 212744, 4535, 44901, 179419,
    36842, 31949, 300888, 209974, 254115, 372709, 172556, 323868, 321518, 245605, 319763, 296720,
    374357, 241708, 203436, 176562, 279464, 320528, 301394, 353563, 371841, 319177, 324875]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [108707, 52544, 74, 126922, 107004, 34554, 63127, 269589, 82, 26752, 260154, 34655, 129715,
    10829, 269872, 321380, 69723, 42571, 34912, 34685, 136312, 27263, 100753, 61672, 303768,
    129888, 142778, 293957, 48485, 104505, 330331, 158373, 101540, 300365, 37904, 104486, 239612,
    101144, 38275, 137139, 31225, 175946, 84894, 35018, 38094, 12114, 35844, 2280, 64789, 43681,
    96120, 70423, 284673, 96160, 180409, 197467, 36143, 197583, 261100, 193551, 108925, 169636,
    61901, 294479, 269610, 109736, 117466, 131616, 73187, 159175, 96762, 389139, 241246, 304733,
    161568, 15303, 176975, 3560, 294979, 17576, 340109, 396423, 18455, 389805, 86618, 207038,
    355794, 263679, 301067, 323868, 336467, 63876, 121343, 185089, 265221, 353563, 371841, 240363]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [126922, 52544, 108707, 160675, 74, 38781, 82, 34505, 43566, 48452, 108728, 10024, 120, 205395,
    94125, 27144, 109172, 64641, 107004, 94238, 64501, 69723, 10103, 63127, 217471, 157875,
    104183, 79093, 104331, 63160, 49283, 34554, 293781, 100685, 107810, 26752, 61672, 285984,
    299007, 142076, 37644, 69875, 79933, 34684, 27175, 555, 100753, 66898, 299, 34620, 293871,
    136312, 27881, 79035, 69863, 331595, 44563, 303768, 269872, 27662, 321380, 79631, 115499,
    198482, 150831, 107016, 293957, 70423, 68361, 53968, 35018, 293926, 27823, 259163, 48271,
    272093, 44021, 35924, 101571, 11271, 841, 64696, 104486, 125171, 266632, 123244, 35123,
    103385, 303123, 66788, 80327, 52823, 205678, 63217, 48485, 11613, 70229, 55681, 69737, 369533,
    95321, 158379, 300365, 193495, 35102, 63280, 35262, 28410, 266545, 199552, 239612, 253973,
    168543, 61910, 161568, 56401, 367384, 326693, 226525, 103282, 70892, 61749, 12114, 101068,
    229068, 80238, 129888, 11696, 193886, 268475, 150979, 293875, 72797, 158924, 1709, 272535,
    14718, 223151, 35487, 101136, 13707, 261343, 3993, 4010, 64856, 189160, 180369, 242321,
    166325, 371560, 54547, 303177, 261287, 299510, 137139, 280099, 250360, 175946, 158777, 212748,
    229582, 164651, 126313, 112840, 267170, 117293, 40512, 16318, 3664, 12273, 70690, 35844,
    104536, 2280, 64789, 35976, 162038, 161335, 124523, 66984, 79657, 37982, 147263, 284673,
    193512, 130084, 193933, 96160, 180409, 127029, 38156, 292431, 299173, 208853, 112932, 236741,
    116671, 101687, 268521, 272561, 252775, 71571, 206420, 187082, 108925, 280401, 179454, 67158,
    311490, 299427, 241223, 294479, 2903, 50079, 371540, 71863, 112452, 162076, 107372, 109736,
    335530, 338008, 109768, 17839, 73187, 158729, 152279, 16526, 304409, 378833, 334472, 3222,
    16920, 30140, 63387, 211008, 117063, 85696, 151826, 240506, 188376, 190283, 211140, 190299,
    196643, 294677, 218465, 294707, 17472, 123444, 294979, 17576, 105829, 193825, 85522, 304641,
    5148, 30653, 295011, 108108, 262294, 326501, 368577, 102381, 244370, 319562, 126479, 45616,
    181926, 331734, 331757, 18455, 341460, 295530, 389805, 201883, 317925, 330824, 224009, 299605,
    207038, 288842, 335990, 234254, 383827, 302755, 305977, 372756, 214215, 355794, 371648, 58104,
    110695, 186103, 389970, 323855, 390993, 89584, 370011, 370075, 184328, 155841, 384863, 63876,
    291998, 211353, 121343, 353353, 342455, 60382, 396445, 184801, 297561, 337315, 193124, 99905,
    114699, 297695, 210466, 315628, 185089, 207811, 238864, 25321, 371817, 336979, 308288, 370529,
    233194, 371841, 298586, 370596, 308668, 357468, 371348, 240363, 371366]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [34365, 63079, 34386, 103108, 26648, 48806, 160763, 180168, 269867, 69903, 27929, 139870, 380,
    37654, 78961, 26872, 227842, 279252, 95468, 100899, 123181, 163823, 261383, 124464, 27263,
    208164, 80541, 64865, 286832, 302313, 158316, 223623, 41034, 199943, 206168, 293770, 157786,
    267659, 38094, 108762, 79714, 49644, 70560, 68517, 123528, 80313, 235421, 80673, 36143,
    271500, 161852, 103596, 82901, 2796, 209539, 167357, 278062, 130623, 236758, 44717, 312200,
    4618, 171172, 170548, 98435, 57577, 20767, 291757, 296272, 225139, 352916, 252388]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [34386, 45721, 103108, 26648, 160763, 27164, 38892, 269867, 111322, 27928, 108736, 26872, 37583,
    380, 163819, 62098, 61640, 34490, 124464, 78961, 129715, 34912, 10434, 208164, 150050, 95468,
    80313, 40574, 157786, 53653, 179217, 217741, 123181, 128730, 96120, 291505, 101012, 284651,
    70452, 375424, 223623, 261383, 136715, 41034, 199943, 293770, 26747, 79338, 100899, 267659,
    38094, 108762, 79714, 29277, 1164, 286832, 12018, 227842, 79994, 199547, 235421, 163731,
    148982, 189988, 254675, 36143, 96323, 2796, 55651, 284716, 294083, 236758, 109825, 44717,
    180716, 312200, 267080, 4618, 170548, 132623, 338179, 206168, 370791, 20765, 291757, 296272,
    22546, 353433]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [34365, 34329, 34386, 48806, 161303, 37676, 38892, 37583, 380, 129715, 26872, 163823, 53653,
    208164, 10829, 62098, 303796, 150050, 95468, 53826, 302155, 34912, 96120, 40574, 302313,
    158316, 277947, 261383, 39775, 144399, 101047, 157786, 38094, 28073, 79714, 95271, 53894,
    235421, 255865, 36143, 211072, 271500, 161852, 71656, 198567, 340643, 223623, 151474, 167357,
    103459, 278060, 236758, 96695, 36441, 136791, 44717, 365511, 171172, 178174, 176975, 338179,
    340109, 193867, 390782, 396456, 182739, 225139, 342180, 23329, 265221, 252388, 246763, 353563]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [34329, 34386, 45721, 27164, 161303, 108736, 111322, 27928, 38820, 38892, 37583, 380, 129715,
    10434, 303796, 52699, 267984, 34912, 208164, 53826, 62098, 61640, 72586, 79338, 128626,
    108762, 1275, 128730, 96120, 70318, 115709, 284651, 40574, 37778, 163731, 70452, 136715,
    144399, 26747, 38094, 28073, 12018, 95271, 53894, 227842, 79994, 199547, 260988, 303718,
    254477, 189994, 302504, 36143, 266916, 271490, 161852, 49750, 96323, 340643, 209511, 243311,
    180840, 136791, 109825, 44717, 178174, 170548, 85871, 338179, 340109, 193867, 334489, 305892,
    20765, 291757, 191993, 340177, 22546, 342180, 353433, 266155]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [63079, 34365, 315666, 126922, 74, 38781, 82, 48806, 34329, 43566, 10024, 64641, 303690, 100702,
    217457, 301759, 64501, 157875, 49283, 10103, 69723, 34554, 220082, 129715, 160763, 199436,
    64552, 70008, 555, 260154, 269872, 34836, 79035, 10332, 321380, 42571, 210869, 10829, 27632,
    101045, 107016, 79106, 34912, 303768, 95482, 198482, 157786, 70892, 124940, 69863, 150800,
    302155, 27758, 158373, 43681, 302313, 104739, 267659, 129888, 1312, 79537, 353851, 285478,
    220117, 66468, 28073, 217731, 35225, 35262, 64923, 150633, 142778, 312822, 97309, 79714,
    300365, 163823, 96120, 150831, 123244, 70976, 103146, 193495, 11696, 293875, 70610, 105258,
    95556, 27823, 80327, 136449, 96160, 180409, 205920, 35487, 62205, 61901, 279602, 317597,
    54547, 293477, 290901, 196609, 31225, 197492, 17070, 29195, 105185, 98399, 12273, 35844,
    125788, 267674, 37904, 64802, 255865, 209025, 197467, 236743, 142214, 101144, 36143, 261100,
    242026, 261504, 158316, 101299, 194032, 179439, 178937, 167037, 169636, 222843, 209499,
    293257, 101818, 166325, 209549, 223623, 282444, 107372, 109768, 304302, 396472, 131630,
    278060, 40205, 291008, 130683, 96743, 282449, 137139, 304733, 113200, 15303, 218046, 147503,
    365511, 63387, 212744, 229582, 171172, 280427, 309217, 178174, 46626, 105153, 229871, 176975,
    317723, 126372, 85522, 334913, 74102, 123494, 350928, 39848, 123290, 101687, 268521, 46752,
    188424, 271500, 252775, 71571, 179306, 95730, 346727, 167068, 179454, 45489, 277947, 198567,
    161907, 290149, 82980, 139091, 39775, 371560, 66496, 130251, 130554, 103459, 73187, 36441,
    84491, 136791, 96762, 378833, 280099, 82516, 242439, 212275, 195314, 181674, 56391, 286269,
    211008, 261663, 85696, 44901, 98193, 17316, 17370, 290035, 179419, 196656, 226698, 98307,
    294720, 206099, 239932, 17509, 278225, 201427, 229618, 211044, 17576, 262255, 152040, 36842,
    84197, 340109, 201522, 108108, 74211, 327084, 223531, 396487, 273799, 287012, 250799, 320207,
    126479, 45616, 327438, 348891, 352096, 351130, 356869, 5947, 389805, 300888, 389883, 213783,
    335990, 102492, 349103, 356963, 133983, 305969, 20599, 283300, 167709, 371648, 270300, 263679,
    110691, 381203, 336100, 67855, 323868, 321518, 326746, 256904, 225139, 22546, 374357, 22623,
    276173, 241708, 342180, 278566, 203436, 396510, 220963, 176562, 349729, 370303, 165484,
    312610, 174511, 396520, 91447, 77295, 9822, 265107, 91758, 100092, 77730, 265221, 388750,
    77828, 207811, 242072, 246786, 353523, 25323, 396532, 210534, 353563, 252500, 78430, 308288]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [37522, 108743, 26786, 37603, 293781, 104183, 150241, 34685, 79093, 293871, 107810, 115499,
    27881, 27929, 139870, 94234, 10172, 69875, 44655, 303891, 277818, 142072, 28592, 841, 104134,
    104235, 160711, 95468, 101540, 1175, 80432, 158924, 158427, 369015, 259163, 235421, 49122,
    39413, 80058, 125171, 233734, 80344, 35018, 70690, 104536, 61791, 124523, 104618, 35457,
    239612, 322489, 12369, 249720, 169722, 142984, 73288, 83231, 167162, 110141, 125950, 126305,
    212693, 126388, 103282, 53968, 61745, 35410, 35924, 45236, 34857, 123213, 150979, 1784, 53756,
    79657, 28261, 103385, 37982, 151050, 150912, 180506, 193938, 148720, 292431, 80673, 228174,
    193551, 201598, 80771, 200082, 13778, 104879, 12952, 67158, 299427, 193611, 166259, 2903,
    198542, 35625, 229340, 253973, 261383, 40734, 272978, 168563, 185923, 272898, 130623, 236758,
    158729, 327362, 317117, 316710, 84763, 147760, 84894, 164651, 4622, 110280, 48660, 206815,
    212102, 327341, 206131, 103831, 5001, 139197, 50333, 193867, 295011, 206214, 112864, 102381,
    319566, 48690, 171431, 316216, 194446, 259801, 235773, 240811, 197896, 38609, 224542, 191621,
    172556, 391022, 23329, 318735, 339381, 121453, 232375, 42043, 216356, 396551, 289734, 342623,
    60803, 141639, 162881, 303582]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [52544, 34386, 27144, 26786, 38839, 34685, 27175, 269589, 100753, 27226, 66898, 38892, 299,
    293781, 293871, 260685, 107810, 104183, 161303, 299007, 380, 115499, 61672, 69875, 34620,
    27881, 79631, 142076, 369533, 53968, 48899, 160711, 53826, 266632, 28592, 11271, 94234, 63160,
    303796, 103282, 80344, 266545, 48485, 37579, 35410, 104536, 101540, 124523, 79657, 101645,
    841, 293926, 357142, 239612, 42894, 12369, 200082, 180840, 357167, 110141, 205966, 30140,
    326693, 126313, 190283, 171032, 34948, 12114, 70690, 35924, 35976, 72797, 1784, 28261, 71014,
    103385, 158924, 1709, 37982, 260988, 127029, 327241, 201598, 96373, 67158, 311490, 64856,
    299427, 2903, 253973, 269610, 261383, 29844, 168561, 17839, 272898, 96695, 158729, 73288,
    101971, 300457, 317117, 4622, 244106, 49195, 151826, 168629, 110280, 294677, 309243, 211182,
    126342, 206815, 267170, 123444, 40526, 304641, 128974, 193867, 295011, 262294, 326501, 102381,
    319562, 48690, 18455, 194446, 235773, 224035, 207038, 302763, 391022, 89584, 23329, 307195,
    396564, 339381, 227520, 121343, 114699, 315628, 396551, 342623, 252388, 396583, 162881,
    303582]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [37522, 52544, 43546, 269589, 108743, 37603, 38839, 34685, 79093, 157770, 10125, 10451, 150241,
    100753, 27008, 111564, 210880, 44655, 111811, 78909, 161303, 293781, 115499, 38892, 303796,
    53826, 158124, 70318, 104134, 123213, 53756, 227849, 303851, 48860, 233734, 10172, 161260,
    53968, 80344, 61791, 161533, 260978, 193938, 322489, 42894, 259703, 249720, 29844, 180840,
    84406, 17892, 112764, 164533, 110141, 190201, 49195, 326693, 199989, 1784, 28261, 80432,
    103385, 1689, 151050, 189563, 239612, 228174, 270873, 29483, 327241, 12855, 113047, 299427,
    193611, 272772, 64183, 65031, 261383, 272978, 185933, 96695, 158729, 196597, 143263, 125950,
    164651, 4622, 17027, 131201, 48660, 65264, 211168, 206801, 206131, 193867, 313151, 325326,
    5295, 319566, 48690, 236060, 194446, 369605, 396602, 235773, 240811, 391217, 262867, 230705,
    197896, 395178, 302763, 325905, 191530, 281122, 168699, 172556, 156278, 343811, 318735,
    264985, 91384, 247566, 396551, 289734, 51879, 281988, 232696, 356539]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [43546, 160675, 52544, 69622, 52579, 100753, 38839, 34685, 27175, 10125, 299007, 299, 150241,
    243485, 111564, 293871, 78951, 380, 115499, 78909, 108285, 142072, 1074, 161303, 161260,
    48860, 38892, 69875, 101540, 266545, 229039, 70318, 163731, 357142, 26968, 37583, 104536,
    124523, 95271, 53756, 80432, 53894, 11082, 260988, 39413, 193938, 239612, 42894, 12369,
    259703, 29844, 180840, 357167, 233734, 17892, 112764, 164533, 205966, 49195, 326693, 144399,
    34948, 303796, 54057, 12114, 70690, 35980, 49713, 72797, 1786, 79657, 103385, 1689, 1709,
    37982, 189563, 259163, 80672, 116135, 270873, 29483, 322489, 211665, 104800, 12855, 67158,
    38025, 290132, 304014, 65031, 269610, 261287, 266783, 185933, 17839, 284834, 196597, 167162,
    151691, 180999, 131201, 178362, 65264, 211182, 206801, 123446, 5001, 193867, 313137, 5295,
    319566, 137716, 44379, 236060, 293074, 391217, 262867, 295633, 118678, 230705, 302763, 224542,
    21176, 365310, 391022, 121231, 322289, 227520, 121343, 216344, 289734, 51879, 232696, 162881]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [43546, 126922, 160675, 52544, 34386, 74, 82, 38781, 43566, 34329, 38839, 120, 45721, 107004,
    52579, 69723, 10103, 267984, 205395, 299, 63160, 34554, 61672, 42677, 299007, 111322, 142072,
    285984, 69875, 34655, 100753, 10432, 104331, 78951, 37583, 70008, 27175, 380, 129715, 293871,
    44563, 79027, 10332, 303768, 101047, 161303, 335502, 269872, 34836, 321380, 303123, 38892,
    115499, 104352, 34912, 303796, 95482, 229064, 11271, 198482, 66468, 254351, 293926, 27758,
    53826, 64694, 353851, 115709, 279295, 104404, 37778, 163731, 101540, 35924, 1275, 35225,
    129888, 79657, 103385, 189555, 103282, 44021, 300365, 128730, 43683, 123244, 29280, 43923,
    124523, 95271, 266545, 1689, 53894, 260988, 253973, 396472, 70892, 267658, 12273, 217741,
    80383, 35262, 72797, 281643, 125780, 267674, 259163, 180409, 239612, 233604, 371560, 54547,
    143107, 258504, 196609, 159445, 17070, 326693, 229618, 17576, 16232, 322860, 3632, 128974,
    322681, 34948, 35018, 161489, 28073, 97309, 158379, 96120, 35980, 290026, 1786, 1709, 205678,
    272535, 193933, 96160, 205920, 302504, 209025, 42894, 62205, 13861, 3993, 311490, 189160,
    293257, 304014, 2950, 116764, 348657, 48541, 261287, 180840, 294498, 17839, 278060, 96695,
    136791, 153158, 341108, 221388, 290901, 299265, 205966, 161568, 143394, 197492, 49195, 84916,
    126313, 144399, 294720, 5001, 5041, 17685, 85522, 40526, 327084, 12114, 12201, 70690, 35410,
    35844, 104536, 71014, 37982, 150686, 270059, 38175, 193952, 271545, 123290, 206266, 270873,
    39693, 211665, 222783, 280977, 271490, 125723, 161852, 253965, 187082, 101330, 96373, 67158,
    64856, 299427, 241223, 180369, 107372, 303177, 261407, 243311, 338008, 73187, 282519, 109825,
    152279, 168592, 16526, 170259, 378833, 290070, 113200, 218032, 170893, 55133, 170444, 56401,
    161983, 211012, 85696, 151826, 168629, 44901, 240510, 319409, 98193, 178174, 132383, 293691,
    176975, 211182, 126342, 206099, 222696, 211044, 267170, 67326, 123446, 55536, 65780, 383025,
    340109, 193867, 313137, 262294, 74219, 319562, 295130, 351113, 396623, 374655, 126479, 380157,
    36896, 327438, 331757, 144721, 44379, 351124, 18455, 86181, 396456, 220199, 391217, 389805,
    201883, 262867, 86780, 218949, 213623, 263108, 114149, 334489, 330824, 224009, 207038, 118678,
    194655, 207279, 302763, 377598, 305977, 355794, 74870, 230965, 224542, 355876, 379544, 348185,
    323855, 245467, 7509, 346665, 326746, 391022, 89584, 22546, 326560, 291998, 396630, 227520,
    121343, 396654, 265002, 297695, 185034, 279685, 396551, 353433, 146325, 385908, 169099,
    265317, 207811, 134816, 25321, 377002, 353563, 391092, 138320, 162881, 371841, 303582, 298586,
    62981, 371348, 146998, 157501, 396657, 266161, 335401, 247058]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [108707, 108728, 34365, 94125, 37676, 27144, 38820, 64641, 109172, 217457, 10303, 26752, 555,
    63127, 104183, 49283, 94234, 34684, 160763, 107810, 10383, 157875, 69863, 53968, 48452, 10024,
    163819, 78909, 37644, 266632, 48485, 34620, 79714, 27226, 150831, 150904, 841, 285478, 302313,
    127029, 130683, 107016, 293781, 272093, 80344, 150800, 2280, 193495, 11696, 293893, 158924,
    1312, 27823, 80327, 111345, 48271, 255865, 236741, 158316, 252775, 67113, 290149, 282444,
    109768, 103459, 278079, 180999, 63387, 188376, 170534, 190283, 171032, 190299, 294677, 117293,
    30653, 102381, 341460, 88279, 381203, 91447, 315628, 185089, 336979, 370596]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [108707, 38764, 66873, 43570, 108736, 94125, 108728, 27144, 64641, 109172, 94375, 26752, 94234,
    104183, 34684, 217471, 27226, 107810, 63127, 49283, 69863, 48452, 37604, 157875, 108285,
    34620, 79338, 293957, 48485, 52699, 37644, 111849, 199547, 10303, 26747, 208164, 53968,
    266632, 12018, 49974, 27823, 1074, 70423, 70452, 127029, 299173, 168543, 42571, 107016,
    272093, 54057, 108762, 2280, 64789, 193495, 35123, 1164, 11696, 293893, 61640, 70318, 284651,
    49537, 48271, 130084, 236741, 221179, 335530, 101428, 72227, 322741, 181329, 278079, 299510,
    44717, 63387, 181048, 188377, 294677, 335667, 117293, 102381, 341460, 390353, 389970, 251879,
    336979, 334443, 280071]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [69622, 315666, 63950, 66873, 43570, 34365, 10125, 64641, 26752, 94375, 27080, 160763, 157875,
    111564, 217457, 49283, 45888, 10383, 35818, 229039, 243485, 66384, 70318, 1074, 52699, 161260,
    150831, 199547, 302313, 181476, 78909, 79106, 108285, 555, 268214, 49974, 27823, 136449,
    299173, 67113, 266783, 109768, 112764, 31395, 42571, 2281, 193495, 158099, 39536, 11696,
    293895, 11082, 48860, 351575, 255865, 236743, 189702, 261504, 158316, 12855, 49750, 35550,
    317597, 290149, 130554, 103459, 72227, 130683, 304409, 83231, 16599, 262105, 147503, 180999,
    63387, 181048, 131201, 309217, 188377, 205764, 294677, 239932, 322812, 261468, 284950, 352096,
    138025, 88279, 381213, 251879, 322289, 51879, 252500, 396583, 373425]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [108707, 38764, 69622, 34510, 63950, 315666, 66873, 108736, 43570, 34490, 26752, 27080, 10125,
    217471, 111564, 63127, 109172, 37604, 160763, 35818, 161260, 27108, 49319, 229039, 48452,
    78909, 27823, 52699, 27307, 49293, 108285, 220329, 208164, 268214, 80238, 12018, 70856, 49974,
    61640, 199547, 136449, 294216, 266783, 278079, 112764, 42571, 26747, 272093, 54057, 95321,
    2281, 193495, 158099, 70318, 284651, 255613, 351575, 112597, 236741, 189702, 49750, 221179,
    125233, 109768, 130603, 171136, 299510, 44717, 130888, 153303, 15468, 181048, 131201, 188377,
    171032, 294677, 261468, 335667, 390500, 352098, 341460, 138025, 389860, 255434, 354795,
    300044, 336731, 322289, 336979, 334443]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [48123, 37522, 195200, 108708, 26594, 114802, 315666, 48806, 111811, 78847, 285427, 112228,
    94423, 49519, 100685, 94201, 125122, 68984, 101045, 78921, 208467, 180179, 64543, 38809,
    100722, 199436, 94041, 78977, 42555, 10451, 94479, 79064, 157875, 107179, 42632, 27308, 49293,
    10296, 10332, 94099, 79009, 44548, 126931, 286002, 150281, 189459, 186886, 27384, 42693,
    189258, 193417, 272317, 64052, 385422, 282326, 163357, 109229, 266403, 346688, 150321, 45793,
    217544, 300228, 10784, 53566, 266428, 1261, 44039, 266554, 12057, 1496, 37812, 269890, 27991,
    115584, 44018, 80541, 40541, 12290, 220338, 289952, 39332, 49537, 150875, 175783, 27441,
    150561, 169522, 42870, 165980, 104134, 40574, 220117, 11857, 94756, 229040, 160711, 161350,
    235146, 205518, 272092, 53968, 217741, 96096, 158124, 289982, 247976, 125171, 115933, 266627,
    35988, 123213, 64900, 53756, 27545, 80386, 1217, 302313, 161335, 103395, 104430, 1477, 35203,
    95386, 158273, 95529, 266605, 80344, 321879, 64752, 12131, 95195, 195344, 163882, 261043,
    161533, 70899, 198637, 271500, 29532, 258461, 200972, 123580, 67113, 151109, 28896, 268271,
    38177, 194003, 195284, 1958, 110019, 30820, 103596, 266725, 223173, 12855, 1988, 223556, 2011,
    321359, 161451, 249720, 3942, 13900, 71779, 2031, 351840, 350432, 164061, 279602, 201058,
    311519, 116343, 272772, 198563, 290149, 64183, 229477, 338096, 195303, 261237, 351878, 40708,
    136563, 229662, 13355, 206581, 209217, 116081, 209425, 255545, 5321, 63639, 250164, 28780,
    288149, 228174, 30814, 197583, 254911, 258439, 82860, 123313, 35512, 81272, 168884, 340932,
    36269, 96388, 343375, 299206, 95772, 280115, 12973, 350421, 268168, 14884, 14908, 160911,
    55671, 103666, 101818, 166325, 226805, 82980, 229336, 130015, 72004, 82355, 226581, 350467,
    301803, 130463, 39775, 54547, 66496, 36349, 31060, 80868, 101914, 272111, 223326, 287378,
    73157, 138765, 36404, 159192, 158729, 270124, 150094, 17892, 124721, 132097, 140865, 309121,
    319488, 151903, 164671, 140932, 98135, 270602, 309182, 206719, 186597, 153454, 166454, 229863,
    103821, 209708, 101500, 239932, 237219, 212100, 67002, 270059, 260170, 312634, 148728, 54080,
    304159, 181234, 268523, 147441, 186389, 199840, 96444, 187687, 161872, 2938, 288181, 161907,
    71405, 163140, 304269, 351894, 286874, 169787, 96546, 140158, 38390, 143774, 84406, 168444,
    229127, 273348, 14351, 140670, 284765, 261939, 302353, 284773, 143263, 317114, 340921, 320165,
    42824, 195421, 159265, 140390, 320658, 270176, 107153, 67230, 381022, 137403, 161599, 241364,
    67293, 325044, 198254, 15567, 63414, 365458, 250513, 170981, 102192, 67533, 248648, 31537,
    286228, 167573, 313023, 290217, 98146, 85068, 40391, 152024, 209343, 270614, 98193, 18090,
    325758, 97000, 152887, 15920, 29176, 30357, 205764, 132616, 65264, 144463, 303302, 206801,
    140558, 209720, 38559, 29236, 131427, 62020, 364119, 62053, 5173, 350482, 123494, 206857,
    199989, 325326, 285503, 116219, 29657, 222860, 163131, 167080, 360445, 125741, 54568, 72110,
    180832, 82508, 287894, 176083, 299517, 112734, 250416, 131724, 44255, 74383, 83153, 356843,
    152379, 56315, 43169, 250351, 249765, 170074, 73465, 346060, 72440, 338253, 131947, 65145,
    17999, 40991, 396683, 212065, 270207, 317792, 72515, 248966, 179537, 180690, 377570, 16939,
    46468, 126264, 105044, 15395, 137411, 267887, 197667, 113269, 267075, 72614, 159414, 268425,
    5579, 198750, 168661, 193800, 291687, 65620, 334351, 370728, 255958, 262161, 83917, 47067,
    290240, 290035]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [346079, 102285, 139136, 337892, 226698, 149354, 211044, 69248, 41272, 282600, 313053, 299298,
    141023, 152040, 141035, 5091, 201464, 17711, 101515, 150117, 63507, 316731, 84333, 3829,
    71604, 321157, 359980, 244014, 341108, 55735, 116923, 317682, 123754, 248234, 130796, 72488,
    83504, 163201, 130874, 137325, 142395, 125963, 280492, 315050, 331711, 129512, 250607, 74060,
    43296, 223075, 271432, 113560, 144567, 351968, 290268, 379886, 181771, 295089, 43357, 309271,
    396694, 113640, 147928, 48709, 262478, 396038, 110368, 110387, 375304, 396717, 396733, 268736,
    190748, 391575, 144747, 198392, 351130, 273951, 355433, 194429, 137835, 352124, 171494,
    171507, 396748, 337719, 259786, 352137, 282857, 396763, 139620, 310343, 86306, 177562, 352144,
    352186, 352197, 133191, 18665, 5764, 148042, 290367, 305275, 282951, 230284, 396770, 396797,
    249651, 6308, 369667, 374735, 396803, 396817, 396833, 6413, 177610, 87013, 19487, 381349,
    236075, 380010, 396854, 148180, 263093, 19726, 350888, 373972, 396871, 352374, 202347, 352393,
    32306, 124085, 395156, 213850, 309619, 227918, 251411, 323277, 196296, 149643, 283197, 141388,
    352448, 396889, 352485, 224232, 249101, 118885, 202701, 395780, 395943, 207228, 379041, 67739,
    323351, 221770, 396898, 323413, 179983, 214215, 245186, 396920, 87886, 281106, 191594, 129238,
    224520, 390887, 235815, 168699, 176261, 323550, 352618, 75035, 396935, 396951, 396970, 352643,
    293564, 352698, 256703, 258734, 316343, 316365, 275041, 301044, 322108, 154246, 197994,
    349274, 58093, 88301, 286085, 352761, 199324, 127171, 352771, 359876, 381213, 352800, 256843,
    296656, 32916, 159806, 269184, 231436, 21536, 7678, 387505, 58462, 358448, 21605, 358468,
    316431, 396976, 263923, 281182, 397006, 386100, 338790, 183568, 47493, 110774, 352863, 397019,
    296703, 319763, 272220, 99114, 187286, 338873, 22095, 356109, 397031, 165118, 318429, 397054,
    106369, 387437, 397069, 275569, 271898, 306648, 53220, 214883, 75733, 352889, 300016, 22349,
    317479, 352908, 397074, 397096, 306772, 354475, 275830, 286119, 313910, 352956, 22615, 385682,
    215078, 264326, 397119, 59359, 237873, 330545, 286053, 108148, 120328, 339077, 397127, 198022,
    299701, 328486, 353007, 347318, 360839, 178584, 397150, 220704, 90088, 240099, 225325, 120884,
    397163, 353127, 187000, 184266, 353142, 59739, 8870, 121013, 291920, 397181, 356307, 241749,
    23527, 289471, 155825, 356381, 203539, 397185, 342306, 110999, 364901, 272067, 270326, 99653,
    107691, 114599, 33545, 195118, 397215, 381428, 358790, 90824, 174247, 9292, 397218, 106620,
    215862, 260445, 184588, 207702, 60175, 174317, 384990, 215937, 353333, 397246, 232290, 279456,
    184739, 24015, 47724, 365207, 91235, 385810, 264925, 346610, 174484, 397251, 227536, 387500,
    397277, 264985, 121514, 9611, 336781, 351338, 24315, 353381, 397293, 397298, 281432, 156583,
    9740, 77295, 347788, 350657, 216279, 24555, 9869, 265120, 385848, 225674, 216356, 297846,
    91801, 284212, 77659, 297876, 240196, 318900, 276865, 51879, 174797, 353457, 299854, 156809,
    228823, 216496, 156834, 299865, 308004, 397319, 252299, 397332, 92117, 269405, 234676, 287735,
    319891, 351398, 278790, 291440, 134590, 225909, 372123, 301361, 141539, 397352, 249480, 25130,
    42296, 216733, 397368, 353510, 185187, 326290, 353561, 336984, 146636, 385969, 216895, 252574,
    286156, 106771, 265750, 233078, 308359, 265765, 330128, 175200, 387008, 319999, 351434,
    397388, 265831, 138960, 397404, 397408, 334161, 351485, 93066, 52345, 302136, 271966, 254292,
    62954, 217121, 291466, 397439, 148926, 350188, 351513, 279116, 397451]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 1, -2) (1, 1,
  0) c43c450 = m43c450 := by decide +kernel
private noncomputable def c43c900 : List Nat := [329460,93476,390179,93553]
private theorem eq43c900 : m43c450 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 1, -2) (1,
  1, 0) c43c900 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 1, -2) (1, 1, 0)
  ((c43c0 ++ c43c450) ++ c43c900) = m43 := (fastChain (fastChain eq43c0 eq43c450) eq43c900)
private noncomputable def c44 : List Nat :=
  [16, 26577, 93917, 100621, 34310, 100638, 63079, 63056, 48163, 157770, 93962, 260646, 34365,
    301759, 129139, 49220, 157780, 157815, 10172, 340031, 34419, 38844, 150241, 26724, 279246,
    63963, 49248, 34690, 100668, 103016, 79129, 64479, 272135, 208116, 157851, 108743, 10271,
    64144, 128575, 69903, 27194, 49308, 10423, 259226, 79437, 112139, 199524, 39237, 45942, 69723,
    48189, 180212, 125568, 63986, 49445, 111338, 10700, 112163, 315599, 109401, 268075, 303891,
    123053, 64552, 268209, 311101, 124623, 37931, 108798, 312822, 319333, 555, 1615, 105258,
    208702, 34787, 107071, 79714, 28359, 70819, 267665, 272170, 28434, 27579, 38085, 43895, 12309,
    53829, 1591, 163823, 123192, 61791, 158401, 151050, 260850, 127525, 13771, 180595, 49766,
    340054, 303141, 95797, 72968, 290872, 112719, 35625, 4622, 197701, 372516, 143503, 55536,
    70767, 61745, 123180, 11979, 124583, 150888, 115915, 115838, 250202, 252771, 261531, 52956,
    293663, 50439, 38236, 69026, 383286, 28940, 167027, 212175, 321280, 2828, 178955, 101807,
    169722, 82076, 13031, 159108, 2886, 313071, 128829, 151500, 110060, 65335, 322011, 84796,
    170417, 49832, 322785, 3218, 83656, 67540, 40379, 55950, 140927, 344250, 17218, 294907, 15735,
    164709, 55290, 153398, 344188, 171239, 4928, 249752, 382988, 194315, 385432, 201479, 31949,
    309250, 74205, 66468, 282190, 1092, 95653, 115821, 293874, 64921, 80432, 79537, 158958,
    136625, 80970, 29405, 112954, 68430, 127725, 344233, 114969, 200123, 346727, 280451, 46827,
    45503, 14007, 209499, 2950, 115984, 326894, 169747, 299216, 272193, 71454, 136739, 243800,
    149944, 211888, 142984, 236447, 113200, 117780, 140433, 304814, 4440, 50181, 237138, 125950,
    73767, 212560, 187190, 48933, 247207, 181489, 273498, 29072, 158801, 132281, 30247, 132309,
    304587, 101482, 338277, 14565, 344095, 301847, 117093, 319409, 116529, 48660, 55376, 212647,
    343460, 14632, 281706, 317628, 293685, 273234, 17442, 279412, 142440, 210807, 290060, 117258,
    327341, 56199, 325248, 187547, 126372, 132694, 30491, 152960, 158354, 346788, 16215, 36842,
    208804, 228125, 50374, 128975, 201522, 163961, 365841, 354774, 349103, 213963, 41555, 237847,
    397464, 374318, 395875, 255201, 313659, 253277, 397485, 32723, 172556, 197312, 347891, 75632,
    172723, 192064, 58534, 386196, 338761, 336209, 263994, 119713, 289192, 186482, 183641, 328157,
    228684, 386292, 231710, 176428, 347936, 381115, 8893, 355087, 289487, 203585, 59921, 99680,
    60061, 215832, 291977, 386464, 369234, 321087, 302083, 289603, 215909, 342378, 33595, 343811,
    60232, 276549, 339414, 184780, 324484, 174588, 267575, 121741, 315646, 33832, 271946, 61070,
    359638, 290730, 397497, 108682, 34104]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [126922, 38773, 45163, 100648, 166778, 188, 205386, 280, 34706, 34368, 220082, 42571, 195236,
    61552, 284599, 45198, 10024, 140003, 66328, 633, 316923, 150703, 220752, 266848, 80020, 81404,
    272227, 103491, 70686, 34857, 293034, 125688, 80327, 35304, 294866, 74145, 293781, 79683,
    139033, 64783, 70882, 80546, 12230, 70594, 158427, 11532, 124502, 139939, 282390, 12839,
    46335, 299406, 186365, 97521, 50057, 229446, 115028, 243777, 229370, 243178, 193783, 212375,
    259769, 304565, 256099, 152792, 259725, 84172, 248620, 7419, 251884, 21392, 58464, 154527,
    360930, 289562, 386452, 193202, 61098, 135233, 350366, 135317, 360278]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [126922, 38773, 34329, 166778, 178918, 280, 45198, 79093, 220082, 64501, 42571, 27632, 45844,
    10024, 160763, 66328, 633, 140315, 124600, 220752, 157807, 70686, 266848, 150836, 35225,
    80020, 81404, 293781, 10714, 272418, 11532, 95208, 272370, 317053, 258407, 80327, 2599,
    153092, 17027, 131421, 74145, 266458, 139033, 64783, 70882, 80546, 12230, 39385, 293906,
    43681, 12322, 150962, 70976, 54016, 158427, 124502, 205920, 292458, 294050, 158316, 46335,
    299406, 112692, 229446, 200207, 355328, 252886, 365511, 150099, 51059, 131098, 212375, 83771,
    139197, 84172, 5043, 213857, 354979, 395195, 21392, 58468, 386452, 193202, 259541, 135233,
    350366, 359132]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [45163, 100648, 166778, 34525, 10179, 45198, 139064, 34706, 195236, 70209, 10347, 104342, 61552,
    52570, 66339, 243495, 66328, 68268, 140003, 316923, 11156, 27329, 125688, 179059, 112209,
    150703, 272227, 63151, 266458, 34779, 66951, 272370, 95286, 100879, 70686, 266848, 80622,
    129926, 34857, 115943, 127421, 112373, 124502, 49470, 80292, 139939, 201084, 288307, 137600,
    139033, 12230, 30717, 39385, 260954, 70594, 71085, 54016, 52910, 260223, 130105, 236425,
    292458, 247870, 127068, 320595, 12839, 96318, 299406, 186365, 261542, 97521, 38252, 115028,
    379771, 95879, 187107, 176055, 137335, 180683, 365511, 31495, 212375, 294866, 212613, 256099,
    152792, 56085, 259725, 16108, 31880, 248620, 74145, 58468, 192104, 154527, 386791, 360930,
    269270, 156021, 289562, 197171, 193202, 324475, 314369, 387411, 360278]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [126922, 38773, 63951, 34525, 94319, 208503, 48822, 70209, 104342, 10347, 10908, 10628, 61552,
    52570, 139064, 42571, 266458, 293647, 27329, 79521, 140315, 179059, 66339, 621, 68484, 287234,
    124502, 2599, 260684, 260954, 115867, 293034, 272370, 317053, 80292, 201084, 322312, 95830,
    78909, 64783, 266848, 52861, 39385, 80622, 34887, 150836, 158035, 162038, 123252, 70976,
    49470, 266886, 292458, 247870, 158316, 12839, 96318, 97521, 311135, 242321, 379771, 243776,
    153092, 14218, 229368, 268176, 355328, 288307, 357808, 139497, 262141, 233925, 294866, 212613,
    83771, 259725, 31880, 144499, 248620, 102341, 74145, 350552, 210079, 7387, 397518, 58468,
    192104, 360930, 38673, 193202, 165484, 135317, 269839, 360278]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49c0 : List Nat :=
  [111295, 43546, 126922, 63079, 157770, 48163, 34365, 10103, 94319, 301759, 125498, 49220,
    199186, 63963, 157780, 79129, 157851, 210, 27008, 266458, 293647, 100668, 69907, 34912,
    123053, 34615, 107016, 69671, 208116, 42571, 150241, 69978, 53613, 160763, 70008, 142110,
    136319, 321380, 298944, 115561, 124623, 27369, 10908, 161483, 286893, 26991, 100960, 259218,
    211434, 193443, 268209, 52861, 48189, 10829, 315599, 180212, 210880, 61749, 95653, 158401,
    105258, 1332, 104382, 148700, 112163, 108743, 70976, 211524, 199547, 312822, 107098, 66468,
    140315, 79537, 260850, 221046, 299034, 27758, 115821, 115800, 291327, 317053, 199693, 150499,
    103146, 63217, 129832, 52657, 129522, 150836, 35225, 125788, 124940, 95208, 147138, 169506,
    357137, 319333, 162038, 12092, 112373, 70364, 109331, 289989, 197543, 64552, 64783, 300365,
    39385, 123192, 61791, 272370, 105307, 555, 48598, 97330, 80432, 136449, 196474, 221464,
    282444, 299216, 113433, 11147, 11971, 1092, 28359, 142184, 1689, 150633, 136625, 35457,
    267694, 299156, 235155, 29405, 97388, 170143, 270873, 38001, 189715, 13771, 113047, 178937,
    159062, 167037, 167068, 299427, 55639, 340054, 178048, 242321, 160912, 152149, 82423, 201211,
    272193, 139042, 127006, 73050, 109768, 142984, 268176, 116840, 290901, 292329, 247207, 40379,
    140889, 233925, 158801, 85805, 147521, 132340, 48660, 190544, 304627, 31977, 115915, 28261,
    317754, 268511, 205920, 35487, 147336, 348732, 2468, 101268, 301879, 142883, 158316, 200123,
    303940, 38236, 217769, 28940, 206478, 61901, 46827, 247160, 303141, 65031, 209549, 240970,
    221180, 109743, 169747, 243776, 136737, 153092, 229368, 266783, 72205, 151613, 185933, 237095,
    272899, 73180, 278060, 84430, 124682, 239669, 170229, 233734, 123723, 96772, 196609, 282644,
    110141, 167440, 107454, 97836, 258517, 73403, 304463, 131957, 50910, 152489, 105527, 252886,
    67248, 150099, 108071, 244336, 48933, 267110, 193822, 170080, 65632, 17218, 320107, 85086,
    294907, 85097, 348528, 83833, 218128, 85171, 17316, 344188, 132524, 273234, 196656, 211168,
    211032, 35781, 139156, 18133, 17576, 144499, 149387, 228125, 201522, 1547, 123252, 64923,
    351575, 116097, 147297, 29483, 166981, 30852, 261529, 293663, 346727, 294296, 161867, 169636,
    290872, 116391, 201137, 125809, 397523, 29890, 73187, 96676, 189350, 362107, 15037, 152254,
    212245, 36462, 116865, 131782, 83241, 185966, 83321, 222922, 236829, 40875, 74446, 50865,
    40950, 162261, 337609, 107220, 111651, 355328, 113200, 107519, 247128, 357808, 49832, 147503,
    125950, 68459, 365511, 212744, 55180, 167195, 113372, 151876, 162308, 176184, 250530, 259756,
    83771, 319409, 178174, 279392, 40402, 299982, 293685, 17442, 113459, 181593, 200634, 126372,
    132692, 124780, 167628, 30491, 249754, 152960, 55536, 385432, 16215, 36842, 102341, 67333,
    350900, 350928, 317844, 181776, 290296, 396487, 41326, 149425, 319566, 364136, 357445, 293294,
    137739, 397549, 348891, 236060, 397562, 369605, 379776, 268813, 212991, 268820, 141180, 56592,
    145048, 213236, 262735, 218712, 237612, 313360, 67683, 397578, 313413, 191233, 263059, 145703,
    213639, 327640, 357541, 32295, 57439, 118717, 335990, 87434, 245029, 271066, 195917, 249688,
    354772, 349103, 146230, 224249, 172045, 397588, 385224, 114266, 397607, 397617, 154134,
    293701, 214439, 293331, 7238, 191890, 255201, 313659, 197412, 88495, 172556, 347891, 194803,
    326478, 325405, 154402, 367739, 397643, 395277, 214497, 172723, 162575, 207329, 58468, 379118,
    379130, 380641, 88908, 88927, 367784, 371436, 340196]
private theorem eq49c0 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 1, -4) (1, 1, 0)
  c49c0 = m49c0 := by decide +kernel
private noncomputable def c49c450 : List Nat :=
  [339037, 354499, 188187, 395396, 334778, 22726, 324213, 22792, 349386, 108183, 215314, 90035,
    90056, 397652, 366328, 99680, 380907, 9268, 271917, 391952, 168813, 302083, 339359, 33595,
    343811, 318735, 204028, 276612, 60443, 321843, 165484, 324484, 91447, 397672, 395470, 248526,
    271354, 265117, 347827, 289708, 42127, 396551, 381275, 289734, 134341, 24905, 281988, 77828,
    371035, 345700, 397694, 371254, 280270, 317244, 259012, 246708, 92495, 353531, 386979, 33836,
    25323, 373736, 271946, 146585, 390324, 252500, 207829, 324742, 92776, 321616, 138408, 106785,
    377130, 135317, 269839, 290730, 319058, 139247, 233175, 269568, 139017, 350766, 350800,
    355148, 326635, 350233]
private theorem eq49c450 : m49c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 1, -4) (1, 1,
  0) c49c450 = m49 := by decide +kernel
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 1, -4) (1, 1, 0)
  (c49c0 ++ c49c450) = m49 := (fastChain eq49c0 eq49c450)
private noncomputable def c50 : List Nat :=
  [16, 26577, 93917, 100621, 38773, 100638, 34329, 93962, 178918, 10024, 129139, 157815, 340031,
    217457, 64501, 260646, 38919, 69723, 193360, 220082, 79093, 49308, 10271, 412, 79027, 27632,
    175758, 27823, 303891, 279246, 79908, 109401, 10172, 45198, 158427, 258407, 53736, 180314,
    10423, 210869, 188212, 12309, 80327, 823, 205626, 37603, 312131, 79714, 104444, 163823,
    115003, 81404, 15735, 34779, 70767, 266848, 80546, 34857, 279572, 193495, 158035, 150888,
    272418, 151050, 311101, 100949, 142192, 127725, 383286, 66433, 169722, 201084, 112719, 151500,
    17027, 132320, 271637, 301847, 281706, 201479, 74145, 104739, 267659, 123180, 282190, 293906,
    1615, 112532, 288039, 150831, 71085, 37931, 269942, 292458, 294050, 250202, 252775, 2599,
    331624, 247098, 45489, 2833, 229446, 200207, 72968, 128829, 107372, 136492, 159153, 236447,
    84796, 140433, 288307, 50181, 142368, 187190, 262141, 55950, 344250, 117093, 178370, 374450,
    253994, 131323, 139197, 346788, 74102, 31949, 74205, 274571, 213783, 213857, 237847, 374318,
    397485, 7697, 386196, 159895, 347936, 386464, 386452, 193202, 121587, 267575, 121741, 258045,
    350366, 359638, 395994, 359132, 397497]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [16, 26581, 93917, 38773, 160675, 74, 100638, 69647, 34329, 178918, 82, 38919, 10024, 64501,
    26911, 34552, 340031, 217457, 34436, 10267, 79027, 10836, 129715, 248817, 220082, 63060,
    10347, 27632, 188212, 335478, 279246, 69723, 10125, 266354, 412, 210869, 10172, 103045,
    111564, 79714, 109401, 303891, 43566, 69836, 80622, 96120, 226487, 27823, 53736, 823, 78909,
    267659, 28073, 35397, 260954, 80625, 34857, 193495, 163823, 293875, 272418, 299012, 258407,
    302518, 107993, 169722, 201084, 223631, 107372, 136492, 152743, 132320, 178370, 41213, 35185,
    158039, 150831, 151036, 267674, 103385, 285478, 105295, 252775, 222603, 72892, 66433, 247098,
    294316, 45489, 277947, 127536, 66492, 159137, 226863, 236447, 140433, 73798, 262141, 195331,
    319354, 109932, 131323, 229618, 139197, 334913, 74102, 352326, 213783, 354819, 213857, 98868,
    133956, 154380, 234447, 176511, 276375, 297666, 24267, 197455, 267575, 258045, 397700, 333320,
    350366, 290691, 239206]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [16, 26577, 93917, 63951, 100621, 38773, 100638, 93962, 48822, 34525, 260646, 103016, 208495,
    49308, 66339, 112139, 69723, 129139, 193360, 70209, 52570, 10271, 34690, 79908, 49248, 279246,
    10172, 260684, 64479, 272135, 128575, 70819, 79521, 10628, 12309, 179059, 157815, 10347,
    27329, 43895, 34510, 39074, 68484, 79714, 80622, 293034, 71085, 37931, 11215, 10125, 28073,
    195833, 282190, 260954, 80402, 311101, 27579, 100949, 250202, 2599, 151500, 110060, 294788,
    262141, 67540, 294866, 259725, 281706, 123180, 266848, 107071, 101206, 80625, 1591, 158035,
    124583, 147228, 150888, 70571, 70856, 103385, 61774, 105295, 66429, 269942, 80970, 81665,
    222737, 261102, 71152, 252771, 331624, 247098, 101807, 201084, 72968, 322312, 14218, 159153,
    236447, 84796, 170417, 288307, 65539, 142368, 301940, 181489, 273498, 55950, 344250, 30247,
    212613, 304587, 338277, 152743, 109922, 131323, 123862, 288336, 288255, 290060, 117258, 39812,
    31880, 346788, 305015, 330434, 274571, 354767, 213781, 213857, 365841, 237847, 397464, 194716,
    210079, 392759, 397485, 214514, 386196, 260136, 275721, 347936, 335035, 397714, 291979,
    386464, 289603, 265536, 156918, 258045, 350366, 359638]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [26577, 52544, 160675, 100638, 74, 100621, 63951, 93962, 34379, 34329, 48451, 82, 69647, 103016,
    34436, 69723, 260646, 78960, 43566, 34510, 66339, 79027, 45820, 100857, 69836, 10125, 103045,
    186584, 44750, 80622, 80402, 94394, 10628, 195833, 80625, 299012, 63056, 34552, 335478, 28490,
    28073, 103385, 185746, 299094, 130292, 81669, 78909, 128575, 10347, 35397, 260954, 193495,
    96120, 267674, 71085, 53913, 239619, 267697, 3876, 164146, 206728, 426, 38892, 282190, 107071,
    101206, 158039, 188392, 70856, 158958, 287984, 111829, 105295, 196499, 72892, 101807, 201084,
    322312, 151500, 127823, 186933, 137463, 212613, 241418, 132369, 39074, 136321, 123180, 302155,
    170625, 313163, 277947, 66492, 250147, 14332, 97700, 36441, 273016, 130702, 112783, 228372,
    56391, 144041, 301940, 108056, 46572, 304581, 152743, 56085, 319354, 153394, 47045, 109932,
    288255, 380296, 261882, 46680, 31880, 305015, 351113, 118183, 123964, 86111, 397729, 379527,
    360211, 270656, 118611, 213781, 263254, 350506, 354819, 251476, 138179, 7420, 321550, 251938,
    397757, 379138, 372047, 276375, 259503, 397769, 329043, 381329, 24822, 51888, 351369, 366571,
    397783, 333320]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [26577, 267836, 100638, 100621, 34310, 63056, 48451, 48163, 93962, 260646, 34365, 78960, 280,
    208503, 27135, 34510, 64517, 272135, 49220, 157780, 279246, 103016, 34525, 63976, 34694,
    38844, 27194, 69907, 150241, 10179, 27008, 52570, 49248, 66339, 64479, 93997, 139064, 27289,
    266458, 27214, 157815, 108743, 49308, 157851, 38819, 78909, 69903, 179934, 104342, 10908,
    161483, 37559, 61552, 136208, 136258, 112163, 69723, 39084, 298940, 79521, 10628, 112209,
    180212, 621, 63986, 63963, 125624, 79512, 330897, 199710, 49470, 49445, 293999, 10125, 69441,
    80622, 287234, 44655, 125568, 68484, 12309, 268209, 195835, 11156, 158103, 272170, 71085,
    220390, 208702, 299101, 357137, 39353, 39385, 260954, 128714, 101206, 46694, 115838, 104382,
    272370, 199693, 289951, 38085, 123180, 52861, 1591, 125704, 70819, 140110, 162034, 80412,
    127421, 28434, 11270, 52641, 101807, 70767, 104739, 43895, 282190, 107071, 115867, 61787,
    115821, 267665, 79539, 311101, 12092, 112373, 124940, 300248, 250202, 123302, 261529, 299406,
    38252, 49766, 340054, 169722, 2886, 201084, 151500, 46893, 256079, 288307, 372516, 273498,
    40379, 233925, 279572, 1615, 63686, 293893, 124623, 158958, 221987, 147336, 29405, 247870,
    256047, 250176, 81909, 222808, 261542, 180595, 97521, 280451, 28940, 167037, 178955, 247160,
    211847, 322312, 95830, 35625, 272193, 110060, 381188, 103447, 268176, 127823, 15037, 220541,
    16484, 36462, 123723, 282458, 16529, 187154, 15146, 112783, 84796, 170417, 322785, 339851,
    212560, 261639, 48933, 280153, 212757, 30247, 132309, 212613, 304587, 56085, 241418, 344188,
    31719, 66468, 1093, 34887, 150888, 115943, 123252, 95653, 293874, 269942, 272432, 130105,
    196472, 109620, 81665, 13502, 236425, 116097, 170152, 267697, 189715, 176860, 71594, 300392,
    12839, 114969, 206478, 331624, 313163, 299412, 236531, 2833, 108937, 379771, 115984, 209539,
    250147, 82423, 322011, 279896, 14218, 243800, 280089, 31011, 229368, 266783, 142984, 236447,
    103459, 109002, 40781, 29890, 151619, 167425, 117563, 282536, 143846, 15075, 153139, 130724,
    35713, 355328, 304814, 65539, 125950, 41082, 365511, 48992, 139497, 108056, 243962, 113372,
    181489, 144131, 17159, 270589, 267110, 152678, 294866, 300679, 170080, 101482, 338277, 85086,
    164709, 178353, 259725, 187145, 293685, 273234, 206766, 17442, 15999, 153515, 255984, 113459,
    294706, 123862, 17472, 210807, 290060, 325248, 118183, 397801, 290307, 369605, 69294, 67683,
    397815, 374151, 87074, 191247, 270656, 396143, 339719, 356990, 255201, 119532, 127196, 7387,
    397518, 347891, 32932, 21534, 58468, 291859, 260578, 363115, 330509, 119713, 183641, 293578,
    186134, 383969, 328157, 384674, 387446, 89702, 397825, 366187, 381115, 360930, 354268, 289487,
    232024, 381421, 189039, 361378, 156021, 99680, 257472, 291979, 386464, 9268, 381450, 381251,
    381460, 350616, 207639, 302083, 289603, 246231, 38673, 381490, 33595, 343811, 276549, 339414,
    388188, 276612, 293623, 165484, 324484, 276860, 381275, 381282, 138236, 290624, 281988, 33832,
    271946, 122263, 270553, 185357, 290730, 265891, 108682, 378698]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [16, 45163, 63079, 157770, 34706, 129143, 100648, 26724, 272227, 195236, 63151, 64641, 39237,
    277818, 123053, 10423, 175731, 316923, 139939, 140003, 125688, 10271, 150962, 105258, 52910,
    268075, 11780, 80292, 27579, 95286, 303141, 2908, 3316, 344250, 132281, 171239, 53829, 79714,
    49608, 169227, 158401, 104596, 45503, 72968, 113200, 107519, 180683, 4622, 83656, 294907,
    256099, 116529, 48660, 14632, 253994, 187547, 17531, 177638, 32723, 58534, 154527, 289192,
    186482, 386791, 231710, 289562, 351587, 60232, 184780, 359638, 175342]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [43546, 63079, 157770, 111295, 129139, 48822, 94394, 301759, 26724, 94319, 321380, 208495,
    142110, 123053, 316923, 103385, 369111, 109401, 80292, 80625, 105258, 27579, 10271, 44750,
    28208, 140315, 158401, 70856, 53913, 287984, 268075, 111829, 270873, 303141, 178048, 290901,
    180683, 67069, 344250, 79714, 300365, 158035, 49608, 185746, 11178, 80052, 42810, 29319,
    205920, 13771, 321280, 54447, 65031, 236185, 153092, 152254, 170229, 113200, 49832, 83656,
    158801, 132281, 17218, 294907, 256099, 30306, 46622, 48660, 14632, 187547, 355590, 32723,
    252006, 58534, 22062, 386791, 231710, 351587, 184786, 146585, 390324, 359638, 175342]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [30, 166778, 129143, 100648, 34564, 94394, 61599, 272227, 26724, 208495, 63151, 10155, 277818,
    375998, 123053, 109401, 139939, 139833, 140003, 316923, 125688, 53682, 270735, 175731, 10979,
    11780, 95286, 10271, 150962, 28251, 1834, 52910, 150935, 287984, 1074, 111829, 2908, 54447,
    3316, 67069, 44750, 28208, 108810, 49608, 52872, 300571, 169227, 104596, 80436, 103385,
    185746, 53913, 333738, 12726, 250648, 104696, 72968, 236185, 272874, 107519, 180683, 273137,
    164303, 218073, 143479, 132273, 229791, 256099, 380279, 61985, 17531, 355590, 177638, 252006,
    379138, 326026, 22062, 155776, 289562, 351597, 376872, 354339, 175342]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [43546, 111281, 166778, 38764, 127365, 48822, 94319, 321380, 100648, 94394, 208495, 139975,
    142110, 311066, 27072, 266334, 123053, 61575, 128606, 80292, 53682, 10155, 316923, 105258,
    103385, 150935, 10979, 37778, 29063, 38892, 44750, 28208, 140315, 52910, 49590, 53913, 287984,
    1074, 111829, 161438, 270873, 303141, 178048, 164303, 67069, 26771, 300365, 80625, 97330,
    108810, 112547, 70856, 104596, 80436, 185746, 11178, 189627, 126969, 333738, 12726, 101407,
    54447, 65031, 236185, 268560, 272874, 152254, 170229, 290901, 113200, 107519, 113243, 180683,
    143479, 229791, 17218, 301995, 152743, 256099, 109922, 380279, 85298, 17531, 293292, 355590,
    379138, 386907, 351597, 184732, 376872, 134104, 350720, 175342]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [26577, 267836, 43546, 126922, 100621, 100638, 100648, 38764, 48451, 63056, 48163, 93962,
    260646, 78960, 280, 34510, 48822, 64517, 272135, 45774, 103016, 79106, 220082, 208495, 69723,
    34525, 52570, 94394, 66339, 260771, 179934, 321380, 142110, 27072, 10125, 49248, 266458,
    161483, 157851, 79510, 79521, 38892, 45820, 287961, 39074, 125624, 335478, 69804, 34552,
    123053, 139064, 157815, 108743, 260954, 44750, 80622, 107016, 52861, 105258, 103385, 71085,
    49590, 1332, 353850, 112163, 80292, 68484, 268209, 185746, 127421, 220390, 37778, 27754,
    28073, 195833, 128714, 80402, 260978, 317053, 11215, 48598, 101206, 80625, 95653, 300248,
    70318, 272370, 78909, 129522, 282190, 140315, 162038, 61774, 12092, 53913, 112373, 187732,
    357137, 111829, 45216, 107071, 39385, 125704, 115867, 28208, 70819, 293034, 115821, 293893,
    125780, 70856, 80436, 158958, 52641, 221987, 107082, 196472, 81665, 270873, 196499, 267697,
    303141, 272636, 272193, 381188, 355320, 186933, 247207, 294866, 300365, 97330, 80383, 112547,
    105295, 29319, 109620, 2468, 29483, 261100, 148768, 3876, 71152, 261529, 2599, 123604, 13835,
    28940, 101173, 240747, 167037, 321280, 95745, 54358, 101807, 178048, 50496, 101407, 322312,
    95830, 255714, 4101, 46383, 151500, 82423, 201211, 243776, 103447, 268176, 127823, 195404,
    282458, 290901, 196609, 288307, 49832, 212757, 17159, 152678, 30247, 132297, 212613, 83771,
    17218, 56085, 241418, 178353, 259725, 30306, 46622, 48660, 47045, 85302, 210807, 117207,
    66468, 123180, 129933, 28102, 142184, 63686, 115943, 123252, 268475, 287984, 378795, 136449,
    147336, 29405, 348732, 269988, 143048, 250176, 271512, 96318, 50439, 81909, 189188, 261542,
    206478, 313163, 247160, 54447, 35625, 65031, 250147, 152149, 136737, 211564, 280087, 49816,
    229368, 266783, 14332, 152254, 170229, 151619, 299532, 15075, 325787, 112783, 228372, 144041,
    355328, 113200, 108056, 113372, 181489, 273498, 189883, 229791, 152743, 320107, 85086, 17316,
    109922, 51100, 294707, 17472, 288336, 288255, 136900, 211168, 200634, 290062, 380296, 254670,
    117237, 261882, 317844, 181776, 290296, 319566, 250809, 118183, 212868, 369605, 133026,
    354197, 69294, 189388, 397844, 355590, 360211, 270656, 213675, 118611, 213781, 263254, 202553,
    87434, 274860, 332295, 330471, 224580, 191890, 119532, 32723, 21080, 58195, 251938, 32932,
    176372, 275295, 21534, 172723, 7690, 252006, 58468, 324213, 379592, 366187, 301179, 198104,
    276375, 90783, 379265, 203889, 351587, 339359, 349718, 382356, 165484, 379995, 276860, 302838,
    381275, 381282, 350720, 366571, 290624, 281988, 353523, 156918, 33836, 25323, 271946, 146585,
    122263, 157067, 324742, 138408, 289827, 290730, 139233]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [111295, 34379, 63976, 301759, 10267, 49220, 157780, 27135, 34694, 37559, 10179, 27214, 100857,
    12309, 42571, 64479, 94319, 69907, 49308, 136208, 64544, 38085, 69441, 39353, 289951, 150241,
    93997, 64783, 311101, 28434, 11270, 266540, 104382, 199693, 10155, 180212, 43895, 46694,
    158103, 272170, 79537, 105307, 269942, 12726, 167068, 110060, 123723, 164303, 4508, 338277,
    190544, 70767, 287234, 1591, 140110, 124623, 54779, 189715, 71594, 72892, 280451, 331624,
    209539, 221180, 159153, 142984, 237095, 116865, 16529, 48933, 280153, 67069, 304587, 294907,
    319409, 83833, 344188, 123862, 196656, 364136, 362248, 357445, 237612, 374151, 87074, 127196,
    347891, 120584, 99680, 291979, 207639, 302083, 343811, 388188, 265550, 386979, 390324, 359638]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [40, 111295, 74, 69622, 52544, 534, 34379, 160675, 26852, 100857, 272232, 27214, 659, 42571,
    198424, 426, 150241, 157780, 69907, 180212, 196021, 161438, 93997, 103275, 54057, 158099,
    299078, 299012, 104382, 268560, 164303, 4508, 69836, 64783, 136321, 28490, 188392, 115915,
    128738, 158150, 266540, 293999, 150499, 105307, 303966, 12775, 301879, 50469, 164146, 29810,
    116865, 151876, 48933, 271600, 162308, 67069, 176184, 294907, 206728, 197412, 263894, 210163,
    379138, 379186, 259503, 381329, 285262, 276981, 390324]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [40, 111295, 68, 52544, 534, 34379, 38844, 38819, 27135, 100857, 10179, 27214, 37559, 63976,
    64479, 69907, 52638, 150241, 49220, 27289, 34694, 104382, 157780, 93997, 180212, 104739,
    38085, 150933, 28434, 11270, 1074, 199693, 289951, 29063, 26771, 104074, 136258, 28490, 69441,
    46694, 299078, 115915, 115838, 272170, 268560, 83656, 10155, 103275, 70767, 287234, 140110,
    311101, 128738, 11178, 293999, 161438, 272432, 189627, 12726, 189715, 280451, 185781, 4070,
    164146, 29810, 130502, 136583, 142984, 16529, 113243, 271600, 67069, 338277, 292563, 67660,
    379532, 87074, 323855, 210163, 379138, 363119, 379184, 120584, 334110, 259503, 381329, 156817,
    239077, 176721]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [40, 68, 69622, 52544, 34379, 534, 26852, 27135, 27038, 100857, 10179, 44584, 272232, 198424,
    27214, 43733, 42571, 64479, 136258, 27289, 27108, 426, 659, 103275, 38085, 272170, 11270,
    196021, 199693, 136361, 82677, 260842, 54057, 299078, 79650, 299012, 158150, 161438, 61877,
    268560, 130536, 4508, 10155, 26771, 28490, 287234, 158099, 115915, 128738, 266540, 303966,
    12775, 187071, 50469, 4070, 164156, 29810, 131630, 262335, 16529, 123391, 83654, 271600,
    67069, 176184, 206728, 379532, 74991, 210163, 379138, 379184, 76307, 120584, 379610, 259503,
    381329, 276981, 156817, 265550, 390324, 92612, 239077]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [63060, 52544, 74, 160675, 298906, 126922, 43546, 43566, 38839, 69723, 94247, 208495, 27072,
    27051, 100685, 94201, 63594, 69836, 64529, 10125, 42571, 78939, 101047, 243485, 34554, 107016,
    78909, 27091, 64517, 10347, 44615, 161260, 129715, 160763, 272232, 38892, 150281, 111564,
    70008, 10432, 37579, 42677, 104331, 107098, 49293, 205470, 66971, 199513, 70114, 94701, 70129,
    10908, 220329, 335478, 64544, 53566, 375989, 100857, 321380, 161483, 269872, 282326, 34836,
    193397, 70156, 303768, 53826, 40541, 1689, 303711, 12092, 115584, 11082, 229039, 37812,
    267674, 103385, 12042, 12057, 142736, 272181, 70282, 39172, 43683, 129802, 284639, 299957,
    128581, 45230, 286069, 112244, 287984, 70318, 260978, 43967, 285478, 129832, 27758, 11457,
    303718, 96120, 64921, 188392, 299012, 1332, 266540, 259163, 195822, 64664, 35225, 1760, 49643,
    129888, 53913, 255613, 1477, 290026, 317053, 29279, 176939, 61749, 97309, 39385, 97330, 43931,
    299078, 1217, 80383, 151036, 1122, 158099, 123252, 125780, 150619, 28073, 70571, 12201,
    104763, 67425, 304052, 82423, 96573, 371560, 101912, 338008, 14313, 396472, 136449, 105295,
    3745, 130292, 61839, 81665, 97375, 205920, 35483, 123290, 101655, 233604, 242026, 3876,
    325769, 1958, 280977, 110019, 266725, 314987, 81966, 197264, 101173, 199840, 240747, 65031,
    38334, 67187, 282444, 389016, 201211, 254503, 267027, 39775, 29824, 66496, 125233, 229662,
    13355, 268176, 259256, 209217, 170625, 180384, 105322, 317746, 35457, 351575, 112415, 97388,
    80672, 302504, 116135, 142896, 101144, 228174, 270873, 29483, 97441, 261504, 104800, 271490,
    259703, 292182, 255873, 310218, 195657, 378048, 127753, 12855, 13771, 223556, 72892, 186896,
    255521, 113035, 346727, 161867, 177027, 158327, 211542, 95745, 299206, 372199, 222860, 311135,
    127536, 319445, 223253, 28973, 346189, 301808, 272640, 288281, 96556, 236636, 130039, 266783,
    258504, 271413, 143174, 96695, 282519, 171136, 143810, 127087, 96743, 196597, 282644, 164533,
    244309, 137446, 102192, 67509, 31597, 244284, 206728, 67577, 46680, 282600, 16160, 29195,
    17576, 48590, 38559, 334913, 117350, 70658, 218178, 270059, 221441, 282377, 223104, 81720,
    116671, 112948, 195284, 71150, 267955, 81274, 255382, 272750, 12937, 101330, 220485, 167027,
    322346, 2236, 67412, 103655, 161907, 255714, 40082, 81441, 185933, 180840, 131578, 262335,
    278060, 40791, 152254, 152279, 117584, 378833, 241246, 290901, 167162, 17892, 196609, 83241,
    112764, 72373, 237130, 127636, 362158, 50865, 18012, 98037, 337609, 262105, 161568, 285751,
    248966, 218032, 180999, 31395, 49189, 15542, 17078, 186933, 14551, 15586, 195709, 96945,
    132217, 331723, 362182, 181519, 166408, 85086, 144246, 62368, 85127, 131201, 98193, 123786,
    178174, 105153, 190502, 29149, 228288, 17407, 229871, 206064, 397867, 123884, 187830, 211044,
    65751, 162382, 18133, 55536, 115180, 138863, 65780, 383025, 200748, 179122, 5173, 36854,
    108108, 169817, 348732, 136547, 28776, 253949, 54278, 28844, 68649, 294247, 348611, 195404,
    131630, 239669, 83088, 136791, 221388, 110127, 137139, 290070, 299265, 304775, 152387, 167463,
    16693, 83405, 16707, 74425, 226930, 170328, 162220, 241261, 16787, 164611, 162261, 317777,
    152503, 113214, 115101, 137367, 3211, 339851, 31342, 16939, 30081, 16976, 15468, 200459,
    211012, 261418, 267075, 211108, 132087, 105675, 50202, 44901, 198254, 268437, 304855, 30179,
    17159, 176184, 17172, 397883, 152710, 132297, 85060, 131160, 98190, 113451, 132369, 267139,
    83897]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [240775, 153459, 132524, 83996, 113459, 131307, 65264, 126340, 97100, 209708, 228409, 148711,
    261882, 229618, 302660, 248016, 85434, 338217, 74219, 98404, 348719, 223531, 163961, 226744,
    200881, 288102, 360417, 12496, 29890, 97836, 258517, 268660, 317682, 56344, 299538, 248234,
    165999, 137267, 126232, 132035, 200483, 139490, 84937, 29072, 131244, 109932, 96059, 237191,
    126036, 322376, 140524, 181607, 290296, 319566, 348793, 305112, 293294, 348810, 320207,
    295160, 190695, 380157, 284950, 36896, 348860, 327438, 397891, 86111, 144721, 348895, 144747,
    181966, 113697, 209739, 334985, 213301, 206874, 369295, 6039, 391217, 383093, 268953, 106059,
    209788, 255071, 133362, 209792, 397907, 262846, 262867, 355550, 379892, 295633, 189388, 19286,
    348940, 397844, 142475, 142489, 63543, 270654, 348975, 317982, 234193, 385214, 251285, 19541,
    327596, 87089, 191233, 270656, 270495, 350888, 218949, 213639, 288745, 244927, 118611, 230612,
    19896, 303372, 57402, 322089, 57439, 118717, 202402, 242035, 323219, 230705, 202601, 87426,
    124121, 219050, 349072, 333914, 133915, 98868, 329720, 103897, 148315, 349103, 133956, 172011,
    32519, 305928, 323351, 57753, 134001, 172101, 20438, 299638, 397930, 32585, 178437, 338290,
    167709, 355756, 20716, 285103, 214196, 346856, 230932, 32658, 397947, 355876, 153860, 41655,
    227278, 219230, 74991, 74993, 224580, 349164, 153996, 318178, 349193, 349212, 88156, 327909,
    397963, 154191, 161118, 365371, 327945, 390608, 119390, 301044, 397969, 219251, 323702,
    335253, 326390, 397991, 311832, 381213, 21176, 7420, 317182, 245467, 326746, 259429, 386070,
    381229, 287775, 275268, 183392, 159855, 108595, 315994, 398013, 234320, 154481, 256953, 21605,
    316431, 396976, 332624, 313792, 359600, 379138, 210188, 58686, 381565, 267488, 356035, 245664,
    165229, 377640, 283667, 53220, 192373, 347227, 328262, 397096, 302810, 296965, 120230, 225120,
    22546, 397111, 219363, 379186, 257249, 398030, 331200, 245777, 22726, 398033, 347303, 398057,
    311378, 76299, 89984, 128219, 108183, 276011, 398069, 324309, 90162, 336367, 245880, 287866,
    369943, 22979, 259465, 355199, 379629, 358608, 398081, 245922, 90450, 347471, 343325, 99555,
    398109, 292731, 90472, 264448, 293354, 349487, 184226, 391924, 234447, 272067, 302068, 198104,
    44508, 349513, 203645, 99682, 276375, 349523, 177208, 350606, 276420, 398123, 177785, 349545,
    264684, 234485, 381460, 259503, 193030, 349619, 111032, 269321, 264783, 23838, 90982, 358846,
    349644, 203889, 349660, 60175, 349667, 349706, 248794, 337281, 337305, 121231, 398136, 326560,
    216037, 276612, 322289, 346428, 225481, 60397, 232361, 264892, 193240, 349769, 329043, 366417,
    45698, 60571, 356416, 349814, 24267, 225598, 267571, 317021, 286522, 372080, 276799, 347788,
    91758, 221846, 390256, 24660, 291286, 246539, 297876, 276865, 51879, 51888, 276886, 146340,
    265286, 281988, 232696, 252276, 92086, 265317, 397694, 216600, 291444, 292018, 330114, 353481,
    258975, 53321, 227590, 349989, 235895, 225954, 141554, 398159, 243423, 350051, 252370, 350075,
    353496, 207811, 25412, 398160, 390324, 353561, 138320, 252537, 138945, 398189, 61019, 398200,
    398219, 359102, 398226, 216988, 25679, 185407, 290691, 106785, 141718, 321638, 265786, 314716,
    176714, 386415, 139233, 52375, 233194, 353599, 326984, 26014, 329406, 397431, 176759, 204723,
    204750, 204783, 350766, 350188, 267594, 210576, 334209, 124317, 93472, 210635, 234916, 398248,
    246959, 350233, 350249, 266086, 205157, 314777, 221945, 325125, 334578, 359324, 205231, 53369,
    136054, 277767, 122930, 329944, 329565, 398270, 398279, 240385]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -1, -2) (1, 1,
  0) c64c450 = m64c450 := by decide +kernel
private noncomputable def c64c900 : List Nat := [355182,300067,357431,391387]
private theorem eq64c900 : m64c450 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -1, -2) (1,
  1, 0) c64c900 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -1, -2) (1, 1, 0)
  ((c64c0 ++ c64c450) ++ c64c900) = m64 := (fastChain (fastChain eq64c0 eq64c450) eq64c900)
private noncomputable def c65c0 : List Nat :=
  [37511, 26594, 315666, 69647, 82, 127259, 34329, 301759, 160727, 10103, 199186, 129664, 125498,
    52579, 266352, 108285, 44563, 129690, 34436, 79106, 34615, 26968, 94443, 208116, 45721,
    293647, 199436, 42623, 34912, 208467, 103045, 107026, 103225, 157875, 10332, 281607, 39494,
    346692, 28461, 373908, 70775, 27384, 266403, 10829, 285673, 26847, 198482, 49444, 109290,
    280331, 115829, 227849, 150393, 27369, 226487, 303796, 104352, 161489, 35397, 129522, 96096,
    158277, 199547, 299094, 222584, 26911, 66468, 344030, 310160, 112163, 286002, 158373, 95482,
    112547, 70976, 80126, 169506, 104134, 54057, 302155, 317541, 147138, 165980, 289989, 180268,
    302313, 136361, 235431, 64760, 123184, 123213, 105258, 158017, 196021, 53736, 103308, 103146,
    299034, 1496, 80625, 68510, 124888, 259247, 52657, 136427, 64060, 150844, 158039, 293895,
    150633, 266605, 107082, 280931, 79027, 35844, 95386, 161374, 249720, 49684, 40060, 290149,
    164146, 15037, 1261, 300365, 29280, 95263, 49932, 123219, 189563, 54757, 286900, 268521,
    308904, 36171, 42894, 286943, 71548, 30820, 158316, 206420, 72865, 319434, 218222, 211810,
    71779, 268271, 50469, 12973, 158539, 104885, 268168, 360455, 293257, 166325, 113078, 239797,
    322571, 115984, 223293, 40126, 109743, 54547, 291008, 293477, 36441, 212245, 268337, 123391,
    284851, 15181, 129357, 250513, 348700, 178189, 126372, 163275, 201536, 147235, 136321, 209025,
    189702, 322489, 69411, 13580, 178780, 258439, 292297, 261529, 194032, 81909, 321359, 95730,
    107993, 331656, 113047, 13860, 164027, 321280, 164032, 337983, 239579, 167080, 272772, 198567,
    14044, 101810, 178007, 35373, 40696, 272856, 95907, 228096, 109768, 130554, 84406, 272899,
    109005, 73187, 179076, 278068, 327268, 130702, 233734, 116865, 351071, 96772, 302625, 244246,
    236829, 17951, 72488, 163201, 196198, 164583, 236851, 68459, 301940, 17070, 244336, 304835,
    170981, 152585, 319488, 162308, 193822, 290217, 310271, 320107, 365480, 152024, 85110, 237170,
    14609, 262161, 319354, 41213, 293523, 196656, 239932, 206801, 201435, 139156, 132692, 124780,
    109969, 152040, 68794, 241444, 340109, 193867, 350928, 98424, 217731, 195344, 150755, 322479,
    39669, 64828, 81072, 293605, 280115, 95797, 160911, 240421, 130015, 107372, 350467, 164183,
    277953, 82464, 151613, 103459, 96762, 131724, 178264, 167440, 320165, 50734, 195421, 43169,
    139446, 188355, 169277, 109010, 152489, 109868, 206003, 4392, 291032, 151712, 147503, 365511,
    150099, 73798, 270404, 4508, 335616, 164651, 171172, 159412, 151815, 241148, 233790, 48933,
    67533, 55254, 152646, 158801, 143563, 351088, 51086, 294907, 315050, 167603, 113433, 270622,
    319409, 343872, 17316, 230002, 212673, 205764, 47116, 176975, 190544, 211168, 211032, 51160,
    206099, 322802, 273252, 97138, 5041, 284922, 141035, 113549, 67333, 123494, 163652, 212714,
    31958, 18201, 137716, 351113, 139563, 290944, 171379, 236060, 351124, 6290, 191114, 374735,
    222091, 237612, 313360, 234156, 320849, 344562, 19726, 398294, 352326, 271769, 389883, 398306,
    65932, 57519, 354819, 182667, 197896, 263408, 352448, 332216, 214055, 240019, 302763, 68871,
    323415, 224351, 283300, 330471, 379922, 355834, 270300, 357185, 176261, 381954, 129256,
    296448, 88048, 358255, 75158, 166883, 346320, 154246, 214478, 271182, 119484, 197412, 318288,
    382785, 352800, 395891, 172603, 323868, 194803, 75628, 256893, 251938, 346973, 269184, 168992,
    379118, 67937, 106344, 385623, 207391, 379955, 396164, 371432, 173203, 22349, 313910, 155085,
    286053, 120367, 398331, 215227, 398338, 257297]
private theorem eq65c0 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -1, -4) (1, 1, 0)
  c65c0 = m65c0 := by decide +kernel
private noncomputable def c65c450 : List Nat :=
  [90056, 397652, 351292, 120688, 337735, 324348, 398352, 326169, 23239, 392360, 398372, 110995,
    366328, 310018, 333041, 250036, 189046, 162767, 398389, 257504, 9412, 106620, 215862, 339308,
    351313, 156217, 186291, 207702, 246192, 300045, 166649, 333122, 340572, 303470, 121280,
    365207, 349729, 398402, 297625, 387564, 264985, 247566, 351338, 197455, 156583, 350348,
    284161, 77295, 216344, 100092, 396279, 289734, 43477, 398423, 350720, 77730, 265221, 225845,
    169099, 225865, 121955, 315950, 374415, 47915, 398437, 398462, 232769, 141583, 134811, 25323,
    377002, 45110, 165625, 375187, 333320, 333367, 126819, 285397, 398474, 321616, 351491, 246896,
    217145, 319179, 93344, 355148]
private theorem eq65c450 : m65c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -1, -4) (1, 1,
  0) c65c450 = m65 := by decide +kernel
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -1, -4) (1, 1, 0)
  (c65c0 ++ c65c450) = m65 := (fastChain eq65c0 eq65c450)
private noncomputable def c66 : List Nat :=
  [69604, 26581, 26665, 157729, 48123, 37522, 69622, 63079, 34365, 100702, 157770, 340031, 217457,
    44732, 108743, 38919, 100732, 64501, 27008, 94083, 555, 338032, 107179, 210869, 208154,
    195200, 10451, 27632, 385422, 188212, 111811, 208502, 78921, 157786, 412, 248817, 150241,
    78888, 10296, 28714, 243517, 353851, 48806, 68984, 158124, 158150, 124940, 27823, 315599, 823,
    94041, 53968, 272042, 267659, 150831, 71095, 293875, 158401, 161533, 71053, 185746, 112373,
    289951, 109640, 142866, 250271, 294296, 30872, 209549, 304302, 127823, 233844, 304666, 228121,
    80344, 44018, 80541, 193495, 61791, 39557, 205518, 29379, 250164, 189573, 303666, 61864,
    266901, 176855, 252775, 13749, 81944, 64183, 229336, 226863, 168563, 115049, 151691, 125950,
    73893, 201390, 186597, 226698, 105801, 236995, 201522, 113560, 198807, 391575, 273951, 202351,
    32295, 274618, 251411, 248390, 168699, 172556, 380617, 114384, 365310, 279456, 60443, 216053,
    227536, 174511, 395470, 188056]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -1, -8) (1, 1, 0)
  c66 = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [69604, 26581, 26665, 66873, 157729, 69622, 34365, 43570, 100702, 44732, 299, 34655, 38919,
    217457, 64501, 34510, 340031, 111811, 64580, 208154, 64641, 142072, 94087, 408, 555, 27334,
    188212, 353851, 823, 208502, 243517, 220752, 310, 78888, 52803, 124940, 322450, 289951,
    299007, 27632, 248817, 49713, 27823, 1074, 11455, 69371, 115531, 71095, 229064, 28714, 272696,
    143107, 40175, 69875, 272042, 70930, 2281, 35980, 150831, 61787, 39536, 95271, 104596, 158938,
    71053, 235281, 272535, 109640, 189573, 142866, 294216, 3993, 162052, 97614, 233844, 217825,
    357167, 131995, 326693, 144399, 85522, 195833, 193495, 158247, 11696, 1647, 293875, 199771,
    70856, 53894, 95434, 163731, 180409, 239612, 266709, 206254, 236743, 54204, 303666, 266901,
    158981, 176855, 294296, 30872, 221162, 151346, 178798, 72130, 226863, 200383, 153158, 284834,
    115049, 205966, 181476, 56401, 181048, 280427, 73893, 319529, 201390, 188377, 200592, 105801,
    236995, 85506, 304666, 153050, 54737, 390500, 141120, 138025, 202351, 356939, 67722, 398493,
    119064, 248390, 224542, 281122, 380617, 358854, 62767, 216053, 174511, 9683, 219615, 290592,
    146325, 52233, 207972]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -3, -8) (1, 1, 0)
  c67 = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [26581, 108708, 48123, 69622, 37522, 66873, 34311, 43570, 48451, 34365, 34379, 157770, 63079,
    260668, 27008, 111811, 34510, 26852, 48806, 260646, 199419, 555, 109229, 186584, 68984,
    150241, 78921, 45820, 49590, 28490, 158150, 39074, 49424, 53968, 71085, 112373, 195204,
    100732, 385422, 80541, 260954, 80402, 161533, 104382, 338096, 261237, 94041, 49319, 10451,
    44018, 195833, 115933, 150831, 158124, 158401, 185746, 196474, 169195, 61877, 350432, 270124,
    42632, 66882, 272092, 123180, 101206, 61791, 53894, 208183, 158958, 52641, 94756, 64972,
    109640, 29495, 294216, 313163, 64183, 229336, 131601, 124690, 302353, 112783, 152743, 150117,
    94394, 28261, 70856, 150499, 29379, 196499, 81944, 13835, 226805, 127823, 72225, 131633,
    273016, 144012, 67248, 113293, 294847, 137463, 271600, 46572, 267110, 152008, 85805, 229808,
    261807, 101500, 55484, 4935, 85836, 299298, 282618, 201522, 262289, 113560, 144567, 273951,
    245069, 149643, 172556, 397757, 245475, 398511, 21646, 358468, 380117, 361259, 108148, 238031,
    243013, 114599, 366312, 168813, 271935, 62747, 398512, 60443, 235346, 174497, 281278, 24555,
    225674, 351369, 271946, 254262, 336984, 111239]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -1, -8) (1, 1, 0)
  c68 = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [69604, 26581, 26665, 34311, 66873, 157729, 69622, 43570, 142, 266345, 34510, 260668, 94423,
    142072, 199419, 43859, 111811, 299, 64580, 247941, 162, 94087, 111322, 220752, 27108, 208502,
    69736, 78888, 27135, 161303, 49319, 11835, 43733, 49424, 49713, 317099, 34655, 10451, 175749,
    95023, 260646, 94394, 195833, 12018, 68528, 28714, 158150, 163731, 39463, 78921, 28490, 2281,
    161533, 71085, 53894, 185746, 235281, 293971, 111416, 294216, 72130, 200383, 83114, 115049,
    190096, 4528, 85522, 322681, 123180, 80541, 79702, 35980, 261043, 52872, 49631, 61787, 70856,
    104596, 208183, 11103, 112373, 158958, 64972, 109640, 239612, 54204, 303666, 29495, 158981,
    176855, 221490, 2069, 67158, 178798, 208905, 64183, 340882, 261237, 381188, 226859, 127823,
    131601, 72227, 17825, 160975, 153158, 284834, 181365, 123730, 67248, 212571, 181476, 181048,
    159445, 280427, 261807, 200592, 267152, 55484, 4935, 236980, 67326, 236995, 272968, 153554,
    113562, 390500, 331747, 194715, 248390, 224542, 275172, 231310, 380617, 289608, 111047, 60223,
    62767, 66044, 216053, 398533, 174497, 9683, 47799, 178746, 290592, 77866, 52233, 265946,
    289923, 122716, 207972, 205133]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -3, -8) (1, 1, 0)
  c69 = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [69604, 26581, 26665, 66873, 63950, 69622, 69647, 195204, 127259, 82, 43570, 34510, 34329,
    10103, 299, 129664, 266352, 34655, 78888, 38919, 94155, 78840, 103045, 285984, 208502, 52579,
    27108, 111322, 26968, 260668, 108285, 27135, 161303, 34912, 44563, 94087, 26911, 34948, 49319,
    139842, 27175, 142072, 299007, 43867, 217481, 109282, 45888, 270737, 136350, 111811, 150393,
    100961, 35818, 104352, 79332, 37778, 27928, 226487, 199547, 303123, 243517, 353851, 45721,
    64060, 2281, 70775, 115829, 64694, 344030, 158017, 163731, 79027, 129522, 158247, 63190,
    52699, 44021, 35410, 39530, 95263, 11835, 208183, 28714, 293971, 35397, 70930, 95482, 150844,
    158039, 71095, 95023, 272337, 49713, 266545, 11103, 272535, 193933, 116097, 239612, 64828,
    209025, 42894, 96507, 14958, 299233, 54547, 16599, 272918, 107489, 137296, 205764, 147235,
    268214, 35980, 49631, 158277, 95271, 70856, 189555, 180409, 62126, 112919, 38175, 81032,
    193952, 101687, 2468, 268523, 142866, 2547, 379816, 29495, 320079, 253955, 111416, 294216,
    97614, 40696, 272856, 355370, 50120, 164183, 243311, 72130, 226859, 151603, 130554, 73187,
    40175, 143777, 117490, 15063, 153158, 284834, 50684, 190096, 284851, 181466, 4508, 197685,
    181048, 159445, 319529, 261786, 188377, 47116, 144399, 288244, 322812, 222696, 113475, 158879,
    282622, 98424, 54057, 161489, 267658, 217741, 35844, 158373, 101206, 29280, 70976, 53894,
    147262, 299156, 189663, 30771, 266903, 69411, 261132, 165844, 176855, 71548, 116236, 81915,
    49750, 116278, 164027, 49684, 50469, 268294, 3993, 161874, 293257, 239797, 340882, 130015,
    43083, 95907, 48541, 81613, 72227, 294498, 17825, 104961, 243815, 357167, 147661, 160975,
    140673, 212245, 341108, 116865, 123391, 181365, 123730, 205966, 65540, 357834, 73798, 158758,
    170444, 56401, 161983, 159412, 41120, 73893, 240510, 229975, 319354, 41213, 83917, 230002,
    18096, 132506, 200592, 176975, 190544, 211182, 206099, 273252, 261468, 3551, 272968, 153554,
    5001, 194335, 62003, 260100, 5041, 68794, 284922, 195440, 322860, 3632, 85522, 181208, 54737,
    67333, 350917, 201536, 116596, 5295, 139563, 390500, 41386, 293303, 368348, 331757, 351124,
    291385, 237479, 105957, 355477, 372455, 323097, 379507, 138025, 267750, 202351, 330824,
    263408, 57688, 194715, 392161, 352498, 240019, 302763, 241564, 379905, 194734, 398493, 381922,
    182860, 379922, 224542, 323766, 323868, 251938, 358854, 336731, 62767, 66044, 121294, 365207,
    246339, 121339, 398533, 398549, 391406, 290592, 289725, 385908, 169099, 134811, 265556,
    333320, 391092, 126819, 285397, 324779, 324793, 52233, 207972, 122800, 298774, 226376, 157501,
    354633, 383432, 350858, 302978, 241941, 353836]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -3, -4) (1, 1, 0)
  c70 = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [315666, 157729, 34365, 34386, 100702, 107004, 310, 64641, 208154, 217457, 208467, 311408,
    188212, 44732, 157875, 380, 163053, 112547, 123244, 79908, 78951, 123184, 123213, 71014,
    104596, 299136, 272696, 43713, 250098, 272042, 104536, 103308, 107082, 302313, 289951, 11455,
    194032, 200383, 131995, 326693, 63785, 79106, 66468, 52811, 101540, 128730, 150869, 44090,
    72797, 1786, 293895, 158938, 37982, 266605, 95434, 205678, 206254, 236743, 335536, 221162,
    272772, 151346, 163366, 261287, 109768, 103459, 130683, 131698, 282575, 147503, 68459, 171172,
    17070, 293691, 180040, 105801, 141120, 138049, 67722, 119064, 248390, 230965, 165419, 37299,
    216053, 350720, 396532]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -5, -8) (1, 1, 0)
  c71 = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [315666, 157729, 9955, 38764, 34386, 120, 125506, 107004, 34490, 48452, 208154, 64448, 208467,
    10047, 109172, 310, 44732, 26747, 380, 125587, 163053, 79908, 53927, 104596, 299136, 272696,
    27307, 12018, 281643, 71014, 71053, 27564, 11455, 149900, 83114, 326693, 43713, 35018, 104536,
    52811, 124523, 72797, 1786, 293895, 158938, 37982, 284651, 205678, 206254, 80704, 39693,
    178770, 13861, 2174, 151477, 163366, 303177, 80847, 261287, 105388, 130603, 109825, 282575,
    228365, 256079, 187794, 180040, 123832, 322681, 141120, 124818, 262794, 67722, 377598, 74866,
    248390, 230965, 357185, 134279, 350724, 258024, 396532, 336979]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -7, -8) (1, 1, 0)
  c72 = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [315666, 157729, 34311, 266345, 160727, 279247, 142, 247941, 150350, 10451, 27384, 49424, 162,
    109172, 69804, 208467, 79106, 34615, 43733, 175749, 112547, 317099, 199419, 136377, 68528,
    260906, 205678, 200383, 69736, 12018, 266483, 185746, 189264, 107082, 302313, 303966, 64972,
    109640, 94041, 66468, 68510, 195344, 123184, 54079, 61787, 293895, 104596, 227849, 266605,
    158150, 53702, 80915, 63639, 54757, 178780, 30820, 194032, 221490, 13860, 294478, 151346,
    291558, 151477, 80847, 97622, 109768, 103459, 131601, 268337, 83114, 115049, 130877, 270404,
    171172, 280427, 326693, 212673, 123832, 55484, 201435, 322681, 262794, 67722, 197896, 6837,
    377598, 330471, 357185, 264828, 111047, 284252, 350724, 358966, 122291]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -5, -8) (1, 1, 0)
  c73 = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [9955, 38764, 34386, 266345, 45739, 310, 69804, 34490, 64448, 247941, 10451, 150350, 162,
    109172, 199419, 783, 380, 243160, 26747, 125587, 63200, 175749, 317099, 27564, 53927, 70245,
    79106, 27307, 61575, 69875, 79295, 222574, 107082, 193383, 1289, 80625, 53887, 71014, 104596,
    28142, 71053, 158150, 53702, 284651, 189264, 205678, 109640, 280427, 98308, 35018, 195833,
    101540, 3702, 72797, 37982, 28585, 185746, 266605, 80915, 2415, 40603, 80704, 325039, 166251,
    378808, 151346, 291558, 16407, 163949, 82269, 151477, 40680, 163366, 303177, 299486, 80847,
    97622, 131601, 105388, 130603, 131633, 282575, 83114, 195903, 147503, 152559, 5523, 326693,
    123832, 55484, 281100, 322681, 124818, 295486, 378945, 262794, 230635, 133717, 67722, 189395,
    146155, 377598, 284252, 134279, 350724, 324927]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -7, -8) (1, 1, 0)
  c74 = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [26581, 40, 26594, 315666, 66873, 69622, 38764, 100648, 34379, 195204, 127259, 43570, 34510,
    107004, 26852, 260646, 142, 78977, 27135, 534, 260668, 266458, 208154, 94423, 111811, 162,
    266345, 39074, 199419, 346688, 103275, 109238, 39494, 112228, 78921, 79106, 27108, 266403,
    44563, 43733, 42958, 42632, 186584, 310733, 94394, 385422, 748, 139064, 100732, 45721, 69804,
    34655, 26911, 185746, 49590, 158150, 199436, 129522, 195833, 80541, 44750, 96096, 227849,
    199547, 189264, 303890, 260954, 1289, 68528, 115829, 111338, 104130, 161438, 28490, 161533,
    71085, 128738, 302313, 39463, 235146, 161489, 161374, 112373, 158958, 107082, 161350, 271484,
    94041, 79702, 115933, 1496, 80625, 68510, 112547, 105258, 53894, 52641, 258384, 196021, 64769,
    64752, 54057, 123180, 35840, 101206, 63684, 11835, 12018, 42868, 208183, 260892, 266483,
    266605, 272370, 111829, 378795, 267848, 209025, 71152, 50469, 12973, 313163, 61877, 164156,
    261237, 83114, 302353, 123391, 55228, 321879, 140315, 95386, 150633, 303966, 64972, 29319,
    260170, 188273, 294164, 286900, 2468, 268521, 288149, 38177, 194003, 43006, 29495, 39935,
    30820, 206439, 294216, 13860, 71779, 268271, 321280, 280115, 67160, 101780, 350432, 101407,
    64183, 208928, 250147, 40696, 175888, 381188, 200383, 151613, 130554, 103459, 131601, 124690,
    131633, 160975, 299517, 44255, 236798, 178977, 4508, 280427, 98066, 250513, 170981, 152743,
    370728, 3551, 40463, 315134, 181222, 51258, 63253, 322681, 201536, 262289, 28222, 53887,
    195344, 1443, 11502, 49932, 70976, 70856, 28137, 221987, 94756, 1863, 193933, 189702, 196499,
    13580, 178780, 258439, 271512, 243596, 187071, 81909, 72865, 321359, 13835, 96428, 13072,
    167080, 14044, 293257, 290149, 136737, 268560, 299486, 211564, 97622, 243311, 130180, 127823,
    222199, 84406, 272899, 15075, 181365, 123730, 144012, 291032, 113293, 171172, 159412, 137463,
    271600, 189883, 55923, 83739, 151960, 152008, 14609, 270614, 4935, 236980, 132692, 137616,
    266843, 17556, 97138, 85836, 272966, 74006, 110337, 299298, 350928, 113562, 186072, 262459,
    48709, 18403, 190748, 273951, 331799, 354197, 267980, 262979, 320849, 197896, 115262, 350528,
    214055, 323413, 379922, 270300, 245243, 271182, 58195, 231310, 395899, 323864, 194803, 256893,
    88623, 251938, 245475, 269184, 176372, 58468, 210163, 367096, 68958, 379955, 254858, 361259,
    108148, 237998, 398566, 178584, 220704, 333041, 336650, 379265, 257504, 9412, 106620, 215862,
    271935, 165373, 350624, 174497, 281278, 24237, 351330, 351347, 24555, 350724, 265248, 290624,
    398583, 265302, 169099, 342626, 376974, 271946, 157067, 398474, 185336, 141644, 324779,
    330128, 269839, 157368, 37391]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -1, -4) (1, 1, 0)
  c75 = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [267836, 37511, 37522, 100638, 108708, 45774, 48451, 48123, 78960, 109229, 27308, 49270, 70059,
    208467, 37644, 66882, 266352, 103045, 94443, 104352, 220390, 357137, 260729, 260771, 53968,
    104430, 95195, 115821, 299094, 189188, 339703, 49832, 68984, 272092, 147235, 128714, 80622,
    80402, 293895, 28261, 221079, 302155, 247976, 196474, 101322, 101199, 337983, 280931, 95830,
    272193, 73187, 270124, 179481, 131724, 116865, 167440, 228372, 151712, 48933, 144567, 380010,
    352800, 263894, 58337, 380117, 379995, 225674, 285262, 321616]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, -1, -8) (1, 1, 0)
  c76 = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [37511, 48451, 233548, 10103, 94083, 129664, 266352, 272135, 111326, 266335, 45739, 49270,
    109229, 49713, 208467, 161303, 160727, 94443, 142072, 112084, 64052, 272337, 40549, 258407,
    266621, 103045, 260729, 2281, 39530, 293895, 299094, 247976, 107918, 136361, 26771, 104352,
    35410, 158373, 95199, 28670, 95023, 308904, 111416, 211102, 178798, 280931, 17825, 339703,
    49832, 304835, 126372, 70775, 101558, 95271, 11103, 260906, 54204, 158981, 71548, 107995,
    331656, 158539, 13059, 229336, 43083, 125746, 72227, 73187, 179481, 116865, 16621, 48933,
    82677, 310271, 139156, 67326, 67333, 340109, 98424, 244367, 139563, 331747, 351124, 262924,
    357384, 302763, 224542, 352800, 275174, 172603, 350586, 324191, 90056, 339308, 351313, 156188,
    134811, 398600]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, -3, -8) (1, 1, 0)
  c77 = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [267836, 37520, 100638, 108708, 48451, 45774, 78960, 272135, 69686, 109229, 45739, 27308, 48236,
    37644, 49270, 79521, 208467, 161303, 312154, 49248, 445, 66882, 260771, 70059, 35410, 272337,
    199693, 107918, 357137, 136361, 16529, 260842, 53968, 104430, 80622, 115821, 79650, 220390,
    267697, 179356, 189188, 49832, 10155, 26771, 147235, 128714, 95195, 80402, 260906, 247976,
    28750, 196472, 101322, 101199, 95830, 272193, 280087, 270124, 179481, 131724, 50686, 228372,
    82677, 247207, 40391, 255958, 144567, 378987, 262924, 378994, 380004, 379073, 263824, 352800,
    275174, 58337, 231413, 380117, 238024, 379995, 225674, 308359]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, -1, -8) (1, 1, 0)
  c78 = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [267836, 37511, 37520, 108708, 45774, 48451, 78840, 69819, 272135, 109229, 45739, 49270, 233548,
    266335, 161303, 94443, 94934, 129664, 103045, 111326, 445, 299094, 266352, 260729, 104352,
    80513, 39530, 272337, 199771, 258407, 107918, 136361, 205626, 17919, 10155, 338, 312154,
    147235, 104430, 268214, 35410, 28670, 80402, 40549, 189188, 50684, 26771, 260771, 2281,
    128714, 101558, 95271, 260906, 221079, 220390, 68290, 28750, 196474, 1921, 116703, 29518,
    71548, 101322, 211102, 158539, 30931, 294484, 43083, 17825, 179481, 228372, 105683, 82677,
    144567, 32086, 262924, 380004, 249973, 379073, 231413, 380117, 350586, 365320, 238024, 90731,
    379995, 225674, 138935, 221895]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, -3, -8) (1, 1, 0)
  c79 = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [26581, 40, 69622, 66873, 63950, 195204, 34379, 127259, 43570, 34510, 34329, 107004, 26852,
    279247, 272135, 260646, 78977, 27135, 129664, 266352, 208502, 260668, 266345, 233548, 111326,
    78840, 139842, 94443, 103045, 45739, 34436, 162, 27108, 199419, 161303, 260729, 69804, 445,
    79106, 49270, 34655, 26911, 142072, 44563, 94041, 69819, 27175, 27384, 266403, 150350, 109238,
    109172, 266335, 112084, 312154, 199547, 111811, 94392, 43733, 49424, 322200, 70245, 136377,
    35818, 104352, 52579, 42956, 748, 53702, 101237, 303062, 100961, 221079, 78921, 40549, 158150,
    260906, 107143, 79332, 35410, 195833, 95199, 68528, 49713, 115829, 71075, 63200, 104377,
    196021, 266621, 161438, 63190, 268214, 28670, 185746, 266605, 128738, 158958, 258407, 299094,
    107082, 136361, 28488, 1289, 39530, 101558, 68506, 11835, 272337, 70856, 227849, 260892,
    11103, 107918, 111829, 29495, 54057, 44021, 158379, 2281, 1496, 80625, 158035, 95023, 95271,
    199771, 53894, 208183, 266483, 53736, 271484, 62126, 109640, 42894, 142866, 294216, 40680,
    14958, 163366, 72130, 326526, 151613, 268337, 123730, 284851, 137296, 280427, 193783, 69081,
    64769, 70775, 101206, 28222, 158247, 39536, 378795, 303966, 64972, 193933, 268521, 142863,
    2547, 13580, 71152, 39935, 30820, 111416, 50469, 14044, 293257, 176951, 291558, 96507, 151477,
    43083, 40696, 136737, 267052, 299486, 130180, 131601, 72227, 124690, 131633, 160975, 140673,
    116865, 178977, 16621, 187183, 65540, 137411, 197685, 181048, 159445, 304835, 98066, 82677,
    278026, 54658, 137463, 152646, 152743, 177433, 242448, 113433, 262415, 98424, 161489, 267658,
    35980, 53887, 195344, 54079, 29281, 70976, 80915, 299156, 177389, 266709, 54204, 189702,
    196499, 130384, 130171, 178780, 258439, 176855, 71548, 187069, 300331, 253955, 327196, 116236,
    221490, 107995, 13835, 268271, 71820, 61877, 158539, 95797, 178798, 294484, 163949, 164118,
    82269, 208928, 164156, 261237, 80847, 48541, 236440, 128684, 125746, 294498, 17825, 84406,
    143777, 73279, 327268, 14393, 130702, 44255, 236798, 83114, 181365, 229915, 130877, 144012,
    365426, 291032, 317700, 147503, 212571, 73798, 158758, 250386, 171172, 273476, 261685, 189883,
    267099, 151932, 147822, 83739, 107541, 190435, 83771, 315050, 189913, 85090, 3551, 67326,
    266842, 17556, 272968, 260100, 200663, 85459, 3620, 5041, 68794, 284922, 17638, 141035, 63253,
    322681, 5277, 144588, 351968, 244367, 139563, 390500, 290944, 123931, 144658, 331747, 351124,
    390788, 230332, 237479, 182185, 317303, 378945, 290378, 67640, 262794, 379507, 262979, 295822,
    267381, 197896, 263408, 138143, 352448, 357384, 148879, 194715, 267770, 6837, 240019, 302763,
    379905, 194734, 353954, 381922, 230923, 379922, 183177, 172573, 323868, 88623, 251938, 269184,
    176372, 367096, 379955, 207400, 254858, 350586, 286055, 108148, 324191, 215227, 235087,
    398566, 232123, 333041, 184541, 271935, 185034, 138931, 318891, 350724, 265248, 265302,
    358966, 134811, 122291, 285397, 185336, 398600, 350374, 135279, 345975, 93726, 354914, 391422,
    324933, 157501, 354633, 129098, 266249, 241941]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -3, -4) (1, 1, 0)
  c80 = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [26594, 69647, 82, 37511, 299, 142, 39074, 10103, 285984, 160727, 346692, 94423, 39494, 45721,
    125587, 80541, 243517, 189264, 150495, 129522, 112373, 293971, 94087, 35397, 123180, 115933,
    63684, 112547, 49590, 303123, 52641, 94756, 209025, 286900, 12973, 179481, 284834, 5523,
    250513, 260954, 1308, 61787, 150633, 28714, 361394, 208784, 68290, 1863, 2468, 194032, 321359,
    236109, 272772, 101407, 54547, 130554, 73187, 130603, 147661, 212245, 50684, 4508, 159412,
    14609, 270622, 62003, 322860, 181222, 51258, 201536, 262459, 146170, 263558, 224542, 352800,
    256893, 237998, 391406, 376974, 324779, 324927, 298774, 266166]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, -5, -8) (1, 1, 0)
  c81 = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [69604, 9955, 69647, 82, 34490, 303, 38764, 285984, 27307, 64448, 61575, 79093, 270737, 107810,
    45721, 299007, 125587, 94731, 284651, 26747, 27564, 94087, 129522, 3702, 128730, 303123, 784,
    222574, 189264, 293971, 292424, 209025, 147661, 284834, 212480, 158879, 35397, 266848, 1308,
    101571, 266545, 28714, 239612, 266903, 73187, 130603, 50684, 272918, 159412, 151815, 5523,
    62003, 233827, 322860, 85506, 350917, 201536, 262459, 124818, 57688, 241564, 263558, 224542,
    173406, 391406, 134279, 324779, 324927, 298774, 350858, 353836]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, -7, -8) (1, 1, 0)
  c82 = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [26594, 37509, 34386, 100648, 142, 27057, 160727, 346692, 38764, 39074, 94423, 39494, 195999,
    39442, 37558, 112228, 45721, 63151, 208678, 189264, 94906, 26771, 125587, 129522, 80541,
    80527, 111338, 49563, 17919, 42632, 3702, 44750, 115933, 63684, 112547, 49590, 52641, 220390,
    94756, 205626, 209025, 286900, 12973, 179481, 339703, 10155, 123180, 266848, 35840, 260954,
    140315, 95386, 79634, 150633, 112373, 68290, 1863, 29319, 108386, 189188, 321359, 236109,
    211102, 48290, 30931, 81421, 130554, 127823, 233715, 222199, 130603, 262015, 159412, 151815,
    105683, 5523, 250513, 14609, 270614, 233827, 56511, 315130, 113562, 262457, 390723, 171992,
    62668, 263558, 58468, 290476, 237998, 207704, 225674]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, -5, -8) (1, 1, 0)
  c83 = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [69606, 34386, 303, 38764, 123088, 39074, 26999, 285984, 27307, 94423, 61575, 26771, 107810,
    150326, 45721, 243517, 284651, 107789, 26747, 125587, 27564, 94906, 10535, 94731, 784, 222574,
    49563, 94087, 3702, 80527, 95331, 128730, 70706, 52641, 94756, 205626, 1863, 292424, 179481,
    212480, 266848, 35840, 80541, 260954, 115933, 1308, 147228, 70803, 101571, 63684, 79634,
    49590, 239612, 247116, 108386, 236109, 211102, 48290, 266764, 222199, 130603, 147653, 262015,
    270157, 339703, 151815, 5523, 151861, 267189, 233827, 56511, 262457, 124818, 133332, 329739,
    62668, 263558, 173406, 237998, 225674, 376974, 266166, 378114]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, -7, -8) (1, 1, 0)
  c84 = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,7,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,5,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,7,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,5,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,3,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,3,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,1,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,3,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,1,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,1,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,7,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,5,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,7,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,5,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,3,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,3,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,1,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,3,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,1,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,1,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,-1,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,-3,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,-1,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,-3,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-1,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,-5,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,-7,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,-5,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,-7,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-3,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-1,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-3,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-1,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-3,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-1,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-5,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-7,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-5,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-7,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-3,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,7,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,5,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,7,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,5,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,3,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,3,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,1,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,3,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,1,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,1,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,7,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,5,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,7,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,5,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,3,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,3,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,1,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,3,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,1,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,1,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-1,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-3,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-1,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-3,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-1,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-5,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-7,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-5,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-7,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-3,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,-1,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,-3,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,-1,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,-3,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-1,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,-5,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,-7,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,-5,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,-7,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-3,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (1,0,3) (0,0,-1) (1,1,0) R02.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (1,0,3) (0,0,-1) (1,1,0) R02.union 0 :=
  done0

end Sun273568.Quad.Geo8.R02.NegZ
