/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R01Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R01.NegX
/-- Packed bitset 0 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask0 : Nat := sunMask% [
  "g246/08f40056ff4422f6a2aff6f2ffffff8ffcfc7fff1188fc9908f40f20f4f024f6880ff4104ffff2faf",
  "4118ffc8813fd5f4ff454f8fec8f2f62fffffffd86480f6f4445464f4d02f20ffffff502415702ff05f241",
  "1f02f4f5124f4f535995f3f3050aff3f424a1dfecccf2feffdf6454f9aec8f2362ffffffffc6f4ff7ff11f",
  "8afaf802f00ffffff446f4c63ff2288af99042f0f802ff0246f88cf2f1151bff3f02f018fef8af2ff4f4f6",
  "ff4f8af88f22f23fffffffcecccfffffff4f464g13/cf544f46f44f4e455f4e44ff464fcf464ccff6455ff",
  "effef77777g14/ecdcfceeccg12/0bf40407f40f0324318b2608ffffff23262f6f2f22f3241113242f0ff4",
  "f23f35992f241c4feffff3f5059fec8a03fc5f4f65f4fbaeaafb2623ffffff197531ceffcf022521c46744",
  "ffffff02f584702f2400251100251f0025f0242d8fff351044eff6f2f5118ffd88ffffffcffddcf8ff88ff",
  "2fa3g12/2ff622af3f22afaeaaffffff2f2f26ffffff2f2e332f26af2f2ef22f26aa7f7777ffffffff2633",
  "afeeaafffeeg15/aeabffffff2a762207f424403f28913715ffffff403414eafffa00341100340f0034f12",
  "4b4f84f3f11ffffffff35018fff8822fe6ffff45cf8bf88fabfabffffff98fefccffffcacafffaeaefcfff",
  "fff89aefcefaffc89aefdacaeff88aefcecaefc8faefce8affefceefd8feefc8affffcfeefcf8befcfaaef",
  "fffffff196600ffffff016620812e0fffffff4127166f2f084166130f260f0126f0ffffff2f2610f1aff2f",
  "92601ffffff03fe4ffffffffdeeccf32623ffffffececaffefcaf98ecaf89efafffffffacfcfffaffaf98e",
  "cbf88ecafacecffaeecafafeebfc8fffff8ecaf8fedaf8efcefcfecfff8eeaffaeeafffffff4d644f07f40",
  "0ffffff852600ffffff89ac8c612f00ffffff03240fffffff2f24882f26b2c9effaffffffafedca03fc4fc",
  "ffefcfffffff33623ffffff18e4f0f6f480127461916600ffffff106604ffffff12665110640ff064f0fff",
  "fff9f641050eff2f46401bfeeaa1ffc4f5f6454g18/99ff9917f51933377b913759ffffff1f35fd713f191",
  "13559bf373f113df9ffffffff351955bffbf13559bfffbb93fd5f5f755df9bf9df337bbffffff38640016f",
  "40098aca8b226f2g12/702f00g12/5024f0f42488ffffff50aff2f4644dffffff9afecf5f6554fcbecafae",
  "fafffffff19759317f591f135bf99ff99ffffff5575d7713f9111359311b59ffd75f5ffffff1f359359bff",
  "3ff35919ffdb933fddf5f75ddfdffddf337b3fffffff864f0f7f4f0f46ff4f0f6f0fffffff024f4f02ff0f",
  "4e4f5f424fff024f0f424f8ff2ff8f4affaf024f3ffecfff2fcffff64f4f9aef9f2a6ffffffff28640146f",
  "444ffffffa06602ffffff086404606f0a206f31006f0fffffff24f48f3f7511c9effef06405afecac8ffcc",
  "f4f6554f8ef88g12/0f6f0f0ff40f0f242f8f260fffffff2ff62f7f2f0f2f2e3f0f240f2f24ff2f248f0f2",
  "45f4faffffff48f9fec9f2ffccf4f6cffffaeffff262fffffff99fd99f7f511513531f3b733ffffff11351",
  "5f33f33fd755f11351ff135f13535993fb55f59bff3f57555dfff99f3fd5ffffffffdbf9ff3bf33ffffff0",
  "c664006f6c0802620842610g12/622f2204f615ffffff00f6f0242ff80f2630f8affaf537118ffe889afee",
  "ffffffffcaeacf23623ffffff5ce54cffffff4465e4c4674cffffff45e544646f44ffffff44655f4465f4f",
  "fffff5f65546eeff6f46d45efffee46fd5f4f6554feefeef66777ffffff5f7d555ff55511353199bf99fff",
  "fff1335157f3f11bf37f31f351f1135f13535993f37335fbff3f53df3bffdf993fd5f5ffd55fbff99g12/2",
  "a76a226f622323e22a33ea2ffffff22362eg12/22362f2236f3ffffff2fb63262bff3f33623effeeee6fe6",
  "f6f7677feffeef23623ffffff0f640057f71100a4a0g12/51353d602f000f24132226ff2024fff42c88fff",
  "fffc0aff2f024f5afeeaa02fe4fcfecdcf8aef8f22623g12/06f4001335b5f02600ffffff002c0c737f11f",
  "024510424ff4464ff2fa4880f243f40eff2ffffff8fec8f0afc4f4f6454fceeccfaaeabffffffc8ec8806f",
  "ff00f24a0g12/482f04622f2244645f002f0f1135f12f24f80f245044aff2f2f623cffc8802ff6f4f6454f",
  "cae88ff2e23g12/46f44482f4208aae88fffffff0240c60ff0f2226f311351f00f4f0f4248f4f6f5440fff",
  "6f02403afec8822fc4fffe454faaf88f22623"]

/-- Packed bitset 1 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask1 : Nat := sunMask% [
  "g246/08f40046ff4422f6228ff6f0ffffff8ffcfc7fff1188fc9900f40f00f4f024f4880ff4104ffff2f0f",
  "4018ffc8813fd5f4ff454f8fe88f2f62fffffff586400f6f4005464f4d02f00ffffff502405702ff05f241",
  "1f02f0f5024f0f535995f2f1050aff3f02401dfecccf2feff5f6454f8ae88f2262ffffffff86f0ff7ff11f",
  "8afaf802f00ffffff446f4462ff2288af99002f0f002ff0242f880f2f1151bff3f02f018fef88f2ff4f4f6",
  "ff4f8af88f22f23fffffffcecccfffffff4f464g13/4f444f46f44f46455f4644ff464f4f464ccff6455ff",
  "eff6f77777g14/ecdcfceeccg12/0bf40007f40f032421832600ffffff23262f6f2f00f3241103240f0ff4",
  "f03f35990f24104feffff3f4018fec8803fc4f4f64f4fbaeaaf32623ffffff197511ceffcf002521c46744",
  "ffffff00f504602f0000251100250f0025f024258fff251044eff6f0f5018fed88ffffffcffddcf8ff88ff",
  "2f23g12/2ff6222f2f22afaeaaffffff2f2f26ffffff2f26332f262f2f26f22f26aa7f7777ffffffff2623",
  "afeeaafffe6g15/aeabffffff2a762206f400003f20913711ffffff003404eafffa00341100340f0034f12",
  "434f80f3f11ffffffff34018fff8822fe6ffff454f8be88fabfabffffff88fefccefffc88afff88aefcfff",
  "fff88aefcefaffc88aefd88aeff88aefcacaefc8faefcc8affefceefd8feefc8affffcfeefcf8aefcfaaef",
  "fffffff096600ffffff01262081260fffffff0126046f2f000126110f260f0126f0ffffff0f2610f1aff2f",
  "12601ffffff03fe4ffffffffdeeccf32623ffffff88ecaffefcaf88ecaf88efafffffff88fcffeaffaf88e",
  "cbf88ecaf88ecffacecafafeebfc8fffff8ecaf8fecaf8afcefcfecfff8eeaffaeeafffffff4d644f07f40",
  "0ffffff812600ffffff89ac8c612f00ffffff01240fffffff2f24882f2632c9affaffffff8fec8803fc4fc",
  "ffcfcfffffff32623ffffff1864f0f6f400106421906600ffffff106404ffffff10641110640ff064f0fff",
  "fff1f641050eff2f06401bfeeaa1ffc4f5f6454g18/99ff9917f51933373b913719ffffff1f35fd713f191",
  "135193f373f1135f9ffffffff351951bffbf13519bfffbb13fd5f5f755df9bf99f3373bffffff18640016f",
  "40098aca8b226f2g12/702f00g12/1024f0f42488ffffff50aff2f46445ffffff9afccf5f6454f8ae88faa",
  "fafffffff19759117f591f135bf99ff99ffffff5575d5713f9111359111359ff575f5ffffff1f359151bff",
  "3ff35919ffd9913fddf5f75d5fdffddf337b3fffffff864f0f6f4f0f46ff4f0f6f0fffffff024f4f02ff0f",
  "464f5f024fff024f0f424f8ff2ff0f0aff2f024f1ffecfff2fcffff64f4f8aef9f226ffffffff08640146f",
  "444ffffff806600ffffff006404606f00006f11006f0fffffff24f48f1f7511c8effaf064018fec888ffcc",
  "f4f6454f8ee88g12/0f6f0f0ff40f0f242f8f260fffffff2ff62f6f2f0f2f263f0f240f0f24ff2f248f0f2",
  "41f4faffffff40f8fec8f0ffc4f4f64ffffaeffff262fffffff99fd99f7f511113531b33733ffffff11351",
  "5f33f33f5755f11351ff135f13535991f351f51bff3f575559ffd99f3fd5ffffffff9bf9ff33733ffffff0",
  "8660006f600002620802600g12/622f2200f611ffffff00f6f0242ff80f2610f8affaf137118fee888afec",
  "ffffffff8ae88f22623ffffff4c6544ffffff446564c46744ffffff446544646f44ffffff44654f4465f4f",
  "fffff4f655466eff6f46545efffee46fd4f4f6554feefeef66767ffffff5d75555ff55511353199bf99fff",
  "fff1135157f3f113f37f31f351f1135f13535993f37335fbff3f135f19ffdf913fd5f5f7555f9bf99g12/2",
  "a762226f622223622a23622ffffff223626g12/22362f2236f3ffffff2f363262bff3f23623effeee66fe6",
  "f6f7677feffeef23623ffffff0f640017f511002420g12/113515602f000f24112226ff0024fff42488fff",
  "fff40aff2f024f1afeeaa02fc4fcfecdcf8aef8f22623g12/06f400113531f02600ffffff002404713f11f",
  "024110024ff4464ff2f24880f241f40aff2ffffff8fec8f02fc4f4f6454fceeccfaaeabffffff88ec8806f",
  "ff00f2420g12/002f04622f2244645f002f0f1135f12f24f80f241040aff2f2f6238fec8802ff4f4f6454f",
  "8ae88ff2623g12/46f44400f42088ae88fffffff0240460ff0f2226f311351f00f4f0f4248f4f6f5440fff",
  "2f024018fec8802fc4fff6454f8ae88f22623"]

/-- Packed bitset 2 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask2 : Nat := sunMask% [
  "g246/4efff3ffff77ffffffeg23/dfff9f7ffffffeffff67fff9dffff5dffff3feff1ffffff95fff7fffff",
  "f5ffffdbffff3ffffffffafffbg25/afffffffffdg23/9fffff9fbfffbg23/dfbfff9fbg11/eg16/e2ff5g",
  "17/77fbfff9effffff7ffff76ff9feffff1f3fff7fbff3fffffdbfbff5ffffff5ffff9fffff3g38/efffdf",
  "7ff7dffff5dfffffff7fffffffffdfffffdfffffff7g20/ddffffddg22/bfcfffffcfffdg41/9g17/9fdff",
  "f9fdfffdfdg15/bg13/efffffdfffffcfffdfffffffcffffdffffffdfff316g11/7fff9ffffff1g10/1fdf",
  "ff99g16/b9ffffbbg12/7fffb7efffbg29/b37g15/bf7g15/bfffffbbg22/bbfffffffafffbfffffffaffb",
  "g14/bfffffefffffbff15fffffff6fffff7fff9fffff1g10/1fffff9dg10/ddfbff99g12/dg11/eeffffeg",
  "23/dbfffdeg16/dcffffdfbfffffeffffdffffffbffffcffffdfbfffffag40/dfffffffff5fffff7f7g22/",
  "df7fff7ffff7fffffff57ffdg11/ddg13/eg17/bg10/eeg10/dbffbffffffffeffffffffbfefffffdfffff",
  "faffbfdfffffdfffffcffffffbfffffaffbfffffff5fffff7g11/dg11/dbfffdg12/7g11/7fffb9fffffbd",
  "g17/5bff7g14/bffbbg17/3fbg33/7fffffff7g15/773fffbffffbfffffbb7fff7g25/dbffffffffbffbff",
  "ffdbg10/dffffff7ffdfdfffdffffffff7g16/57g17/bffdffffffffbff9fffffbffffffffbg10/dbffbff",
  "3g17/7g17/7fffff7ff9dffffffd3fff7ffffdffffffffbffffdfffddg18/dbffff7ffffbfbffffdbg10/d",
  "g10/dfbfffb7g23/dffffbffffffdffff973fffffffffdg19/bg11/efffff6g11/bfffdf7fffdfffff5fff",
  "ffff6g15/df7g17/bg11/bfffffag15/bg13/3g17/7ffffffff79g13/7ffdffffffddbffffffffdfffffff",
  "dfffdfdfffddfbffd9g12/6fffff7fffbfdfffbfdg11/eg15/3f6g23/dfffffffffbfdfffff7fffffcg24/",
  "bffffffffbg54/dffffffdbg10/dffffdfbg14/9fffffbfffffff5fffff7g15/dg23/97g12/7ffffbfffff",
  "bfbfffbffffbfdfff9bdbg17/bffbbffffffdg11/dfffffd7ff5g14/7fff7g13/7g21/7ffffdg17/57g10/",
  "77g24/dg22/dg22/bfffffffdg16/9dbfffffffffdfbffbg13/7bfff37fff7ffffffffbg11/bg16/7g22/b",
  "g22/7fffff77g10/73g12/7fff77feg23/6ff77ffff377ffffff6fffff6ffbffffffffbg14/bffbffffeg1",
  "2/aff3g13/6fff77g18/effffff7ff77ffff756ffffff7ffff6ffffdffffffdg17/dfffffcffff5fffffdf",
  "eg10/eeffff6ffff3g18/eafffff6fff7dfffdf6g11/6ffff9effff7fffff3f2ffbfdfff99f3ffffefffd5",
  "ffffd9ffffb3g12/6fff7fceffffeeg17/6ff5ffbfffbfffffff6fffff6ff9f4ffffd5ffffffeff7fffff9",
  "bffff5fffff5dfbff99feff3b"]

/-- Packed bitset 3 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask3 : Nat := sunMask% [
  "g301/eg23/eg71/eg41/bg29/bg64/eg17/eg84/eg100/eg71/dfffffdg35/efffffdg17/cg11/dfffff6g",
  "11/7g71/eg120/ag17/bfffffefffffbg11/6fffff7g58/dg12/eg28/dbffffeg17/eg12/effffdffffffb",
  "ffffeffffffbfffffeg40/dg59/dg48/bg10/eg11/dbg11/eg10/efffffdffffffeffffdg11/effffffbff",
  "fffeg40/dbg16/7g11/7g11/dg18/bg41/bg59/bg46/dg12/bfffffbg10/dg11/dg12/7g16/57g17/bg11/",
  "bg28/dbg41/7fffff7g10/dg18/bg28/dg12/bfffffbg10/dg12/bffff7g23/dg11/dfffff73g41/efffff",
  "eg11/bg59/bg17/eg29/3g41/7g10/dbg16/dg12/bg16/eg11/dg17/eg41/dg23/eg95/dbg10/dffffffbg",
  "28/5g59/7g12/bg10/dfffffdbg40/dffffff7g35/7g136/dg17/dbg11/bg16/7g30/bg16/7g84/eg23/eg",
  "10/7g12/7g47/eg16/eg23/eg24/7ffff7g35/eg23/efffffeg23/ebg10/dfffff6g11/6g18/bffffdffff",
  "ffbffffeg35/defffffeg17/efffffbg11/6fffff6ffffdfffffdg30/bfffffeffff"]

/-- Packed bitset 4 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask4 : Nat := sunMask% [
  "g311/dfffffdfffff7g11/dg71/dg23/dfffffdg112/bg17/bg11/7g11/bg48/dfffffdg23/dfffffdg35/",
  "dg22/bg53/bg17/bg72/dg10/35g16/bg17/3ffffffdg17/dg22/bfffffbg47/bg17/bfffffbg47/bg29/3",
  "5g17/dfffff5g16/bg17/bg60/dg17/dfffffdg88/7g30/dfffff7ffff7g24/dg58/bg17/bg17/bg72/dg2",
  "8/bdg28/7g36/7g59/7g10/bfffffbfffff7g35/bg125/bg47/bdg11/7g83/dg113/dfffffdfffff5g23/d",
  "g94/7dg23/dg35/dg22/bfffffbg29/3g35/bg203/b7g34/bfffffbg53/7g54/7g22/77g10/77g131/7g88",
  "/7fffff77g10/77g16/77g28/77ffffb7g64/7g17/77g28/77ffff7dg53/7g29/7g29/7g29/7fffff7ffff",
  "bfffffbg24/7g16/7g29/7g30/dg10/7g11/7fffff7ffffffdffffff"]

/-- Packed bitset 5 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask5 : Nat := sunMask% [
  "g292/bg35/3g11/7g17/3g145/eg29/eg11/7fffbfeg15/bg11/7g17/bg137/bfefffffcg45/bg17/bfdff",
  "fffdg35/efffffdfffffcg23/dfff3f6g15/bg17/3fdfffbg23/bg17/bfeg51/bg17/bfffffbg47/bg29/7",
  "g35/3fffffbg181/dg59/dg71/dg23/eg17/dfffffdfffffeg23/5g17/dg11/dg17/7g11/7fffbfffffffd",
  "g17/dg117/bg31/dg17/dg11/dg11/dg29/5g39/bg23/bg47/bfffffffdg47/dg29/dg17/7g35/dfffff7g",
  "195/7g25/dg17/dg29/6fffffffffbfdfffbfdg27/3f7g23/dfffffffffbfdfffff7fffffeg143/5g45/bg",
  "13/7g21/bfdfffbfdg21/bfffffffdg11/dfffffdfff7g77/7g11/7g25/dg45/bfffffffdg17/dg29/7g47",
  "/7g45/7g17/7g47/7fffffbf7g39/bg23/3g13/eg83/dfffffeg23/efffffeg35/dfffff6g11/6fffffeg1",
  "5/bfdfffbfffffffeg15/bg13/efffffcfffffeg21/7g25/cfffffdfffffffff7fffffbfffff7fffff7g13",
  "/"]

/-- Packed bitset 6 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask6 : Nat := sunMask% [
  "g247/eg53/efffff7fffdfffffdfffff7feg21/dg19/ag29/efffffffffdg23/dfffffdfbg29/bg63/dg23",
  "/5fffff7g23/5g49/efffffffffdg23/dfffffdg35/dg167/dg11/7g23/5g35/dg133/ag29/bfffffeffff",
  "fbfff5fffffff6fffffffffdfffff5g29/dfbfffdg55/bg29/bfffffeg23/bfffffeg117/dg167/dg29/dg",
  "25/bg41/bg59/bg59/bfffffbg35/7g17/7g29/bg17/bg11/bfffff3g35/7fffff7fffdfffffffbg17/bg2",
  "9/bg11/bfffffbg23/bg47/3fffffffffdg19/bg17/6g11/bfffdfffffdfffff5fffffff7g15/df7g17/bg",
  "11/bfffffeg29/3g27/dg13/7fffffffffdfbg27/dfbfffdg133/bg63/dfffffffbg17/bg75/7g25/bg17/",
  "bg47/7g35/7g21/7g23/7g139/bfff7g13/bg11/bg69/7g11/7g43/eg35/bg35/eg21/7g35/dfffffff7g4",
  "5/5fffffdg13/efffffffff7g19/afffffeg33/7fffff7fag11/bg15/dfffff7g25/eg17/efffffbg11/6f",
  "ffff6fffffffffdfffffffeg21/dfbfffdfeffff"]

/-- Packed bitset 7 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask7 : Nat := sunMask% [
  "g249/5g36/d5fffefffff4effff6f4ffffccfff4d4fffff7fffff5fffedg10/5fffffefefff7g10/e4g16/",
  "2g17/6fffff66ffff6fffff26g40/77g10/77g18/3bffffffff3g23/efffff6f2fff2ffeffffaaffff3fff",
  "ffffff2f2bffefefffff7fff7fffffeffbff3g42/dfdff7fd5ffffffffe4ffffeefefffffffff4d5ffffff",
  "ff7ff7g15/ddffffffdg15/4fffff6g10/2eg22/66ffff64fffff6g40/77g10/77g10/75f3ffffeg22/dff",
  "ff6f27ff6713fff53ffffff6fffffffff51ffffff7ffff33ffff9g18/ag21/73bffbfbg33/eeefff2eg11/",
  "77fffffffff2f3bffffbg21/bffbg15/674ffbfffff375g18/eff7651ffff6fff3ff5g10/55ffffffff3ff",
  "1ffffcfffff7g12/9g15/efdg29/dffeffefffefdffeeg13/cfffefcffffffffefffffeeg17/efcg14/eef",
  "cg10/bfff2e0g15/6f0fff675fff662g16/614fffff7ff6f27g21/efcffbg18/eefffffbfffefbg21/efbf",
  "ffffffffeeffffffaffffeg10/efafffefag15/eeg16/e6fffff600fffffffffecg15/ef00ffffffffee2g",
  "11/9bfff6b6fffffbffffffffefcfffff7g18/7ffffffffe4f0fff6f0ffffffffeeag12/dffffffff76f3f",
  "fffffff66f4fffffffff674ffffffff6f21ffefafffff7ffffdg30/bfffbfffff3g17/7f9fff77dfff77bg",
  "27/3g18/7ffffbfffff3g11/effafffe00ffffffff6eg16/6f00g14/eef4ffffd9g11/7ff6f6dg10/dffff",
  "f7ffffefag15/5fffff7f9g21/dfffffffdff77fbffffffff77fdfffffffff5g17/dg11/5g10/7g11/64f1",
  "fff6f7fffffffff6g11/dfdff6ff1ffe6f5ffffffff26f5fffff9fffffdffffffff6ff7fffcg11/5ffffbf",
  "f9ffb7g10/6ffdfff66effffffffe66g12/dffffffff6f7dff6g13/effff57dffffffffefedffeceffffff",
  "fff757ffffffdg14/6ffffff61fffbfbfff261g15/6f7fff6e3fff643g11/9ffff67g11/bffffd9fffffff",
  "ff7dffffafffff3g12/dfdfff7b3ffbfbfffb7bg17/33ffffffff7fffff37f5ffffb9fff57ffffff3fffff",
  "dg26/bg11/6ef6g10/bffff6bg15/6fe6fff6b7fffffffff6fffffffefffebeffffffff3fb7ffffbg15/ae",
  "feff37f7ffffffffeffcg14/67dg10/dffff6f5cffffffffedffff67f6fffffffffd7cfffff7ffeffdg15/",
  "dffffeffefffff7ffffffff7dfdffff55ffffffffbfbg10/dfdff7f5dffffffff753ffff7ffffff9dffffb",
  "fffffffff3ff7g10/5ffffdg22/76fbfff6a3ffbffffffeag27/766fffbeg11/ebfffffffffbfa7fffeeff",
  "fff7fffff7fffffffffbg18/777ffffbg27/6f33fff7ffffbffffffffbg11/3ff2ff7ffffeg15/affaff77",
  "f3g41/dff7f77fff655fffdffff7fffffffdffff47g16/ccfffff5fff775ffffffeg14/eefafffffaffbg2",
  "3/6fe6ff66ffff6feffff7f7fffffafff6fefffff3fffff3ffffefffffffff77ffffaefaff3ff3g15/66ef",
  "fffffffeecg10/dffffffcfff66ffff7f7ffff6feffffcfffff5fffffffff6fefffeccfffff5ffff55ffff",
  "ffeff77ff"]

/-- Packed bitset 8 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask8 : Nat := sunMask% [
  "g311/cfffff4fffff7g226/ag17/2g11/7g60/dfffffdg29/dg28/dffffffdg172/2fffff33g40/dg41/bf",
  "ffffbg65/bfffffbg24/bg17/4g34/55g59/bg47/dfffffefffffdg23/dg70/4g17/5g30/dfffff7ffff6g",
  "24/dg22/efffffbg29/bg35/bg47/71g28/33g22/bbg28/7g30/2fffff3g59/6g10/bfffffbfffff7g35/b",
  "g29/dg89/55g28/17g22/ddg11/7g53/bg29/dg89/7g23/dfffff5fffff5g17/dg41/dg34/7g23/7dg16/e",
  "ffffffdg10/eg24/dg22/3fffffbg23/7fffff3g17/bg23/bg156/7g40/b7g17/efffffeg10/bfffffbg53",
  "/dg54/7g35/7g131/bg88/7fffff7g29/77ffffbg29/bg108/dffff77fffffdg77/afffffag28/e7g23/ag",
  "11/3g29/bfffff3g16/7eg10/cg17/cg23/cg23/dfffff5fffff5g13/"]

/-- Packed bitset 9 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask9 : Nat := sunMask% [
  "g368/eg17/2g17/6fffff77ffff6fffff66g52/77g166/7ff7ffffffffe4ffffeefefffffffff5f7ffffff",
  "ff7g18/dg23/4fffff6g11/eg22/77ffff66fffff6g40/77g22/77f3g34/b7ff7733g11/efffffffff73ff",
  "ffff7fffff7g45/77g39/eeefff2eg11/7g10/3f7g27/bg19/7dffffffff775g21/7755ffffeg17/7fffff",
  "ffff7ff5g10/7g147/eefcg14/6e4g15/6f5g29/dcfffff7ff7f67g23/cg135/6fffff600fffffffffeeg1",
  "7/00g10/2g11/9bfff7b7fffffbg10/cfffff7g27/e6f2fff6f3ffffffffeeag46/776g10/abffffafffff",
  "7g35/bfffbfffff3g19/bfff77ffff77bg27/bg18/7g10/bg11/effeffff00ffffffff6g17/6f00g17/4ff",
  "ffd9g11/7ff7f7dg10/dg12/ag15/5fffffffdg21/dfffffffdff77g10/77fdfffffffffdg29/dg10/7g11",
  "/6ff9fff7f7g21/dfdff6ff3fff7g10/27fffffffbg14/7g23/bff9ffb7g17/66efffffffff7g13/dg10/7",
  "dg16/effff57g11/effffeeg10/5fffffffdg21/65fffbfbffff69g15/7f7fff7fffff74g12/dffff7g17/",
  "d9fffffffff7dg142/7g13/bg21/6fe6ffffb7g17/efffffeffffffff3ff7ffffbg15/effeff3g47/6g11/",
  "efffffeg14/dfffff7fffffdg20/eg144/6g41/efffffeg12/bg11/bffffeffffff7g34/777g65/7ff7ff7",
  "g20/effeff7g47/7f77g27/77g16/eefffff7ffff7g254/"]

/-- Packed bitset 10 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask10 : Nat := sunMask% [
  "g286/d7g17/7ffffdfffffd7fffff7g10/dg161/3g53/afffff3g11/ag11/7g95/dg210/7ffff33g11/6g1",
  "0/3g11/7fffffbg161/76g34/77g11/7g10/7g17/dg72/eg23/eg41/eg34/cg17/5fffff7g23/76fffff7f",
  "fff6g24/eg142/17g10/dg17/57g22/9fffffb7g41/7g11/2fffff6g47/eg10/76g10/bfffffafffff7g35",
  "/bg29/dg84/effff46g28/06g17/6ffffdg12/7g16/dfffff7ffffffeg143/7g29/7g124/7g17/efffff7g",
  "11/efffffeg11/7g29/7fffffbg23/7fffff3g35/bfffffbg156/6g10/bg29/b7g17/efffffeg10/bfffff",
  "bg18/eg34/dg54/7g29/eg52/5g23/9fffffbg23/dg30/bg64/bg11/bg11/7fffff7g30/7ffffbg29/bbg2",
  "9/bg10/eg18/afffff3g46/77g22/dfffff7g17/eg18/eg246/"]

/-- Packed bitset 11 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask11 : Nat := sunMask% [
  "g287/5g23/cfffffcfffff7fffff5g166/7bg40/7g12/bg16/7bg10/7g12/bg292/67ffff77ffff7g30/7g",
  "23/bg95/bg46/7g35/55ffff6g18/7g11/5g23/dg154/4g17/6g11/eg18/dfffff7ffff67g23/cg22/eg53",
  "/eg23/eg41/60g10/eg17/62g10/6g12/bg11/bg10/efffff7g18/7g11/afffff3g35/7g23/6g10/67ffff",
  "efffff7g150/bffff73g28/71g23/9g16/7dg16/7g30/bg29/dg89/7g23/dfffff7fffff5g23/dg35/dg34",
  "/6g12/dg10/7dg16/effffffdg10/efffffeg18/dg22/7g29/7g90/3g53/9g11/bfffffdg83/7g17/effff",
  "feg11/7g23/efffff7g28/dg48/dfffff7fffffdg29/7g131/bg82/efffff7g35/77g53/bg17/7ffffeg18",
  "/eg47/dffff7fffffddg40/cfffffdfffff5ffffffeg246/"]

/-- Packed bitset 12 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask12 : Nat := sunMask% [
  "g246/4ffff6g12/effff6g12/7fff57efff9dg11/47fff9ccfff14cffff7ffff3fcfffac5fff5g17/3g137",
  "/3fffffafeg41/6fffafefff3f7fffffffffafffffefffff7feg15/3g23/eg23/eg29/dg29/dg24/64fff8",
  "f4fffffffffcg13/6fffefffff95g11/e7fff9f6ffffc6fffffffffafdfffdf5fffdfcg29/dfffff5fffff",
  "dfffcg12/dffffffdfff15g11/eg10/1g11/3fdfff8cg10/dg11/bg13/7fffb7efffag42/effffbf7ffff7",
  "g10/bfffffbg23/bg17/64ffff2g24/effff15g11/5fffffcffff1g11/2fffff8cg10/dg42/eg17/efffff",
  "dg11/cfffffcfffffdfffffeg11/eg52/cfffffffdfffffffff5cdfff5g19/7fff75fffff7ffff6fffffff",
  "5g29/efffffffffefffffafffffeg19/dfffbg19/efffbg11/afcfffefdfffffeg15/bfffffff5fffff5ff",
  "f35ffffffdfff7fffffffdffffdffff75g22/bd7ffff7dg17/7fff7g18/7ffffff7ffff6fffff67fff6fff",
  "ffceg35/4ffffffdfff545fffffffffbfffffae5fff5fdg23/dfffff5fff3f7fff7fdg11/dfffff7fff5fd",
  "g29/5fffffffff7g17/7g11/bg12/edfff44g28/46g17/4ffff9fffffff5ffff6g12/dfffdg25/5fffff5f",
  "fffdg18/dfffff7ffffdg17/dg24/dfffff7g40/6g11/6g11/dfffff4fffff5g29/eg42/6g21/dg19/efff",
  "35g12/6fff8f7fff55cfffffffff2fffffacdfffffdfff5g19/6fffff5fff7f5fff3fdg17/7fff7fffff3g",
  "13/7fffbf6fff7f4fffffffffbfdfffbf7fffffeg143/6ffff66fffe6ffffffeffff6g18/efffb7g12/6ff",
  "ffeeffffeg10/bfffffbg23/bg19/5fffffdfff5g12/dg23/5ffffffdfffff7ffff7g22/5g11/77g12/dff",
  "ffdffffbfdg21/ddg22/9dffffbfdg16/ddfffffffffdg19/7fffff7g16/7g42/7fff377ffff7ffff3g11/",
  "7fffff7g11/37g12/5fffd55fffag13/dfffff6fffc6efff9g30/effffffefffeeffffffcg15/b7g12/4ff",
  "f665g17/dffffd7fff75ffff75g12/6ffffc4fff7g13/cfffefdfffffcg28/efffff6g28/76g17/7g10/76",
  "fffff6g10/beffff7g17/37g12/cfff6ecfffafcfffceg12/efff4g18/effff8fcfff5ecffffeffff3ffff",
  "feeffff5fffff5g13/"]

/-- Packed bitset 13 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask13 : Nat := sunMask% [
  "g292/bg23/7g11/3g11/7g17/3g143/bg43/7fffafefff7f7fffffffffbfffffefffff7g17/3g23/eg23/e",
  "g89/bfcg47/7fffbfeg15/bfdfffff5g35/dg11/dfffeg19/dfff3g23/7g11/3fdfffag23/bg13/7fffbfe",
  "fffeg47/bg17/bfffffbg23/bg23/ag29/3g23/7g11/2fffffag191/7fdfff7g23/7g11/7fffffff5g71/d",
  "g41/dfffffdg29/dfffffdg113/7g69/7g17/bf5fff7g25/dfffffffffbg31/dg69/bg71/bg55/dfffff5g",
  "83/7g195/7g23/7fdg17/dg29/6fffff5fff7fdfffbfdg27/3g13/7fffbfffff7fcfffffffffbfdfffbf7f",
  "ffffeg143/7g45/bg13/7g21/bfffffbg23/bg19/dfffffdfff7g49/7g27/7g11/7g13/dg11/dg53/dg17/",
  "dg29/7fffff7g65/7g21/7fffff7g11/7g13/7fffffffffag23/efffffbg41/eg23/bg13/cg59/cg17/eff",
  "fffdfffffeg111/bg23/bg13/cfff7fcfffafffffeg17/6g23/afefffffcfffffffff7g11/7fffff7g13/"]

/-- Packed bitset 14 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask14 : Nat := sunMask% [
  "g286/dfffffbg17/9fffffbg11/bfffffafffffdg17/bg143/bg47/afffff3g11/afffffefffff7g17/bg4",
  "7/eg59/dg185/3g23/3g11/3fffffbg161/6fffff7g53/5g11/6fffffdg11/dg161/dg17/5fffff5g23/7g",
  "11/6g167/3g11/7g17/7g23/bg71/7g53/7g11/bfffffafffff7g35/bg29/dg71/bg17/cg29/cg23/dg29/",
  "dg311/7g17/efffff7g11/efffffeg11/7g29/7fffff3g23/7fffff3g17/bfffff7g11/bfffffbg197/bg3",
  "5/bfffffbg23/bg29/5g137/dg149/bg11/3g11/7fffff7g11/7g23/bg29/bg41/eg23/bg95/eg161/6fff",
  "ffbg23/4g23/8fffff5g11/3fffffefffff5fffff7g13/"]

/-- Packed bitset 15 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask15 : Nat := sunMask% [
  "g246/cg39/7g29/7fdfffffffff7fffffffdfff7g17/7g187/6fffafefffbf7fffffffffbfffffefffff7g",
  "17/3g133/4fffbg25/6fffeg19/7fffbfeg15/afffffff5g35/dg11/dg23/dfff3g23/3g11/3fffffag37/",
  "7fffffeg177/7g11/6g199/dfff7g23/7g11/7fffffffdg149/dfffffdg113/7g11/7g59/dg15/af5fff7g",
  "25/dfffffdfffbg31/dg69/bg47/eg23/bg55/dfffff5g83/7g195/3g17/bfffff7fdfffffffffbfffffbf",
  "dfffffffff7g19/6fffff5fffff5fffffdg17/7fff7fffff3g13/7fffbfefff7f4fffffffffbfffffbf7ff",
  "fffeg143/7g45/bg13/7g21/bfffffbg23/bg19/5fffffdfff7g43/dfffff7g119/dg17/dg29/7fffff7g6",
  "3/3f7fffffffff3g11/7fffff7g11/3g47/efffffbg41/eg23/bg19/dg53/cg23/dg155/dfffffeg23/eff",
  "f6g23/afefff7fdfffffffff3g11/7fffff7g13/"]

/-- Packed bitset 16 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask16 : Nat := sunMask% [
  "g311/dfffff5fffff7g11/dg166/bg47/afffff3g11/bg11/7g17/bg77/dg29/dg161/cg12/dg10/35g22/",
  "1g11/3fffff9dg40/bfffffbg47/bg17/bfffffbg23/bg17/75g34/55g22/5g17/ddg10/dg66/dg17/dfff",
  "ffdg88/5fffff5g23/75fffff7ffff7g53/bg29/bg23/bg11/ag29/bg17/75g23/dg28/bdg59/7fffff7g5",
  "8/77g10/bfffffbfffff7g35/bg29/dg71/bg17/d5g28/d7g22/9g12/7g53/dg29/dg119/dfffff5g118/7",
  "dg22/7dg58/7fffffbg23/7fffff3g17/bfffff7g11/bfffffbg156/7g40/b7g34/bfffffbg23/bg29/5g1",
  "2/dg41/7g34/77g46/ddg22/9fffffbg18/dg100/bg23/7fffff7g11/7g18/7ffffbg29/bg65/bg47/77ff",
  "ff75g22/7g60/7g29/7g29/7fffff7g10/bg23/b7g16/7g11/eg17/4g23/cfffff5g11/7g11/5fffff5g13",
  "/"]

/-- Packed bitset 17 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask17 : Nat := sunMask% [
  "g247/eg33/cfffff5g19/6fffcfffffcfffff7fefff5fffffff7fffffffff5fffffefeg15/af6fffeg10/6",
  "ffffffff2fffff2fff8ffff39ffffeffffffff7fff9fffffcf3fffbf6ffaffffffff6g11/bfffbfag11/ef",
  "f6ff7ff73fffffff2ff6g20/effb9ffff2ffffffff7ffa9fffff5f3fff3faff21fffffffaff7ffffff5faf",
  "facg43/efffcf7ff7dg10/eg12/dfffffdfffffff7ff7g18/dfffffdg142/eg24/4ffff26ffff31ffff3g1",
  "1/affffff4g11/1g22/a8fffffbg17/eg23/eg47/bg29/bfffffffbfffag10/bg14/3fffffbfffffbff31f",
  "fffeg18/5g11/1g17/dfbffa8fffffbg11/eg13/eg15/cfffffefbfffdg23/cfbfffffefffdg17/dfafffe",
  "feg14/eag13/7ff6ffffffff7fff6ffff6g11/2g18/df3fff3fbff23fffffff3g14/ecfbg14/efffffeg35",
  "/bfffffag11/ag17/bg11/eg11/eg23/62g10/eg14/bff22g10/2g12/9fffffffbfffbg13/3ff6g30/afff",
  "fa3fbg29/bfff3g23/6f3fffff7ff37g10/7g32/7ffbffbfffff3g17/3ffbg11/bg20/7g29/bg17/bfff7f",
  "fff37fbffbff3g17/3ff35g22/bdfffffff7fff7f7ff7ffffffffbffffffff7g20/bfffff7fff3fbfffffb",
  "g11/7fff7f3fff5fbg27/7g19/3fffffffffdg11/7fffffffbfffff7fff7fffffff6g11/3fff5f3fff7fff",
  "ff5g13/7fffdfffffdf7fffff6fff7fffffff2g11/bfffdfeg11/eff6g14/6ff6g14/6ff6efeff7dg13/6f",
  "feffffffdfffffffeffeg18/dfffffdg16/6fffff2fffffbg23/6fffff3g47/eg26/bffffffffbbg23/dfb",
  "ffbg23/b9fffffffbfffffffffdfffffffbg14/bffffffbg11/bg13/6g23/eff35g13/6fff8fffff4fbfff",
  "ff7ff33fffffffag14/acfbfff3g10/7g14/7g17/7g33/5fffff7f7ff75fffffff7ff7fffff75g11/7g127",
  "/bfff3g10/bg14/3g20/3g26/bg11/7ff7fffff77g11/3g13/7ff37fbffbg14/3fffff2ff66ffff37g13/6",
  "ffaffffffffbfffff2fff7g19/afffefag17/6ff6afbg17/3fffcf3ff3bfefff9g46/efffff7dfeffeefag",
  "11/affeafefff2g19/afffcfaffe6g10/eg12/8fffff5fffff3faffe3fffffffaffeg11/eefffff3g16/67",
  "g10/eg17/6g11/7g24/7ffff67g10/6fffff75ffffedffffff"]

/-- Packed bitset 18 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask18 : Nat := sunMask% [
  "g281/dg25/7fffcfffffdfffff7fefff7fffffff7fffffffff5fffffeg43/afffffffffdg19/7fffdfffff",
  "df3fffffeg23/bg63/dg23/5fffff7fffff7g17/5g49/efffef7fffdg23/dfffffdg29/dfffffdg167/cg1",
  "1/5g23/4g11/7g23/cg23/eg23/eg85/bfffeg31/bfffffbfff5g23/5g11/7g17/dfbfffcg55/bg29/bg29",
  "/bg35/7g53/3fff7fffff7g23/dg197/dg65/7g31/bfff7g23/7f3fffffffff7g55/bg17/3g35/7g65/bg1",
  "7/bg101/bg21/dfbg57/dg19/bg17/6g11/bfffdf3fff7fffff5g13/7fffdfffffdf7fffffffff7fffffff",
  "ag11/bfffdfeg29/7g27/dg13/7fffffffffdg29/dfffffdg133/bg35/bg35/bg17/bg75/7g25/bfffffff",
  "ff7fffffffbg47/7g17/7g39/7g13/7fffffffff7g11/7g127/bfff7g25/bg59/7fffffffff7g11/7g43/a",
  "g35/bfffffag23/efffffeg21/eg23/cf7fffffffffdg53/dfffffeg17/efffff6g19/afffcfafff7g23/c",
  "fffff7fffff7feg11/ag21/7g107/dfffffdffffff"]

/-- Packed bitset 19 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask19 : Nat := sunMask% [
  "g281/dg29/cfffffcfffff7fffff5g17/dfffffeg143/bg35/dg17/9fffffdfffffbfffffdg17/dfffffcg",
  "287/7fffff6g29/6g11/3g23/bfffffbg17/eg101/bg53/5g23/5g11/5g23/dg167/7g35/dfffff7fffff7",
  "g23/cg143/ag29/ag23/bg11/bg47/bfffff3g35/3g23/6g11/7g161/7fffff7g29/5g23/dg65/bg29/dg5",
  "9/dg29/7g23/5fffff7fffff5g17/dfffffdg11/7g23/dg59/dg23/dg29/dfffffdg143/bg155/7g17/eff",
  "fffeg11/7g23/efffff7g77/5fffff7fffffdg17/7g11/7g131/3g221/eg47/dg11/dg53/dfffffeg23/2g",
  "23/dfffff6g23/8fffff5fffff3fffff3g23/efffff7g120/"]

/-- Packed bitset 20 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask20 : Nat := sunMask% [
  "g281/dg29/cfffffdfffff7fffff5g17/dg202/bg17/3g11/7g11/bg48/dfffffdg23/dfffffdg29/dffff",
  "fdg172/37ffff33g35/3g22/bbfffffbg89/bg29/bg11/ag10/bg29/35g23/5g11/1g22/b9g47/dg11/dg2",
  "3/cg11/dg17/dg40/7g17/7g30/dfffff7ffff77g23/dg58/bg17/bg17/bg47/7bg28/3bg23/9g28/7g36/",
  "3g35/3g23/7g10/37g10/7g35/bg29/bg95/bg23/37g22/bdg65/bg29/dg59/dg29/7g23/dfffff7fffff5",
  "g17/dfffffdg11/7g23/dg34/7g23/7dg23/dg29/dfffffdg22/bg35/3g83/bbg53/9g17/dg22/bg59/b7g",
  "34/b7g113/7fffffdg17/7g11/7g131/3g10/bg77/7fffff77g28/77g34/37g35/7g71/dffff7ffffffdg5",
  "3/dg23/efffff2g29/7g23/afffff7fffff3fffff3g29/3g16/7g29/7g41/7g11/7fffff7dfffffdffffff"]

/-- Packed bitset 21 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask21 : Nat := sunMask% [
  "g307/6fffcfffffdfffff7fefffdfffffff7fffffffff5fffffeg19/6fffeg25/2fffdg19/7fffdfffffcf",
  "3fffffeg51/7fffffffag51/7fbfff7fffff7fffffffbfffffffff7g49/efffff7g273/6g11/7g157/bg35",
  "/bfffffbfff5g23/5g11/5g23/cg151/7g11/7g41/3fff7g13/bg15/cg143/eg53/dg97/bfff7g23/7fbff",
  "fffffff7g55/bg17/3g35/7g65/bg17/bg101/bg17/bfffdfbg57/dg19/bfffff7fff7fffffff6g11/3fff",
  "ff3fffffffff5g13/7fffdfffffdf7fffffefff7fffffff2g15/dfeg29/7g27/dg13/7fffffffffdg29/df",
  "ffffdg205/bg17/bg75/5g17/dfffffdfbfffffffff7fffffffbg15/dfffff7g25/7g17/7g33/5fffff7ff",
  "fff5fffffff7fffffffff5g11/7g127/bfff7g25/3g47/bg11/7g59/bg41/bfffffag51/eg35/dg53/dfff",
  "ffeg19/efff6g19/efffffbg27/cfffff5fffff7fefff7fffffffbg21/7g120/"]

/-- Packed bitset 22 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask22 : Nat := sunMask% [
  "ffffffa362a210d00193517398cac8fffffffcf44g13/115f3f3373ff0048000fc12a22e62ff0f8f0304fc",
  "0547e44dddfdf25e0f8g12/89ca8affffffaf2ff25c464cffffff591357010b10ffffff5557ff11f3f5008",
  "2000f8f0f23e722f01ac4340e8f446ef4ffffff05f20abbfbfbg126/a1cff00086f1a2a6f2188ef0ffffff",
  "8f8efc2486f080ffff33f7ff33b7f70096f00f87f862e6f3f096f0308ef04feff455d7ff01aff833b7fbg1",
  "26/99ca88010281a32222190200ffffff0b0214c5465481ff0011533f1913f501020f0f030823f632f1139",
  "999ff88677e66f5577f01a2f83f33ffffffff81e80f24680ff8e8af1cfa0fffffff4c6c4f00681f08ffff5",
  "57d7f557fff00690f0f690ff2fe2ff0788f10fc8f466e5f557ddf05e80f337bffffffffb37f33a22febf22",
  "f223aff23ffffff6a2f2633ffb32fff26ffffff333ff7666f663f2f2f22ef23f2ffa6726fa2eeefee777f7",
  "fa3af2abbbffbffffff9140003a6223d0402199ca88ffffff5c444410401818ff0091513f1153f51040f01",
  "f519976e766f05080104c8f546f45f555ff99ff883f73f7ffffffc5ff5455ff5dc6f4645df755ffffff4ff",
  "4444cf4def4ff6455f57fffffff66f6664fff6ceefeeef5f4f45cfcc444fe54ddfddf47f64c77f7f7g12/8",
  "a00f1ffffff3a02f0ffffff8a88fc4a00f002fff01b51fff31ff58a88f8ffffff22e6f2f614f0564cfcf66",
  "efc77ffff03a0f8b333f3ffffffc54445dceccfcceced5f4645ffffff4cf44544455566ff6fffffff5557f",
  "54444454f4f4feeef77f454c5dccccd447e6555755fededcd7777f7ffffffc5400fc2000fc888ag19/c800",
  "1f40ff0f5ff13fd113ffc8888f6f210f6fe6afffffff500c8f446e4f5d555f63a2af77g10/c5c44423e223",
  "8080b41882f0ffffff08810f00ff1108ff0011f13f119ff51999130f8108a2f622ffffff108d8064ee6455",
  "f5ffa9a888b3b3f3fffffff36232223233a22f323a2232ffffffaaaebeabaefa66fff633733fffffff2222",
  "322f233a22e736f2f2f2bebebaeefe7777777fabaaba3337f3ffffff9155f5911ff5b337f73917f5ffffff",
  "1f15f51115f511fff53377ff3337f7ffffff1f1ffdg12/151ff5557ff75f75ff11f5fdfbbfffffffff8148",
  "0f00ff118018f03a2a22ffffff08082d544e5480ff0011f93f111ff5919951ffffff26ee26f018809c8c88",
  "4c6f445d5d5f01b808333fffffffff95713f11313ff1313f19333fffffff5d757f19f13f11ff3f55757f55",
  "77g14/33f77ff1f1bf113fbfffffffdffdff31f13ff337ffffffff8f6b001ff3058f21201f2b80ffffff4f",
  "21049fa9980fff8f1f7fff1f33ff0f210f0f3f08ffe726ff31991f2d804f6f445f775f0fa1f83f33f3ffff",
  "ffffeeee666667e667f67e6f76ffffff6e6666eeeefe66ff667777fff7f7f7666676ef676e66e666f676e6",
  "f66ee666ee76f7777f67e66f7777f7fffffff1d408f99c89f21420f8d600fffffff81404f15f30f0fff8f1",
  "55fff1f7fff014f0ff1599f2f622f0f580f01c8fff7e64f5555ff1b408f377f3ffffffc54457500111f0f0",
  "31f8aa9bffffffd9889d480f11c0ff1155757f5133f561f1114f8119eaeefbf898f9544cd5ff6e7555555f",
  "41a8bb73f3f3ffffffe7f667eeeeefe66666ffeeeeffffff6e766f66667666ff667f7f7f7777ff6666676f",
  "676e66ee67fe76e6766ef6666e6677777f6fe66e7f77f7g12/7444f5e6fef7g12/ecccff6544f564fff7ff",
  "ffff77f7f7755df56f4ffd66e6f7ffffff744cf5647efff557ff65e4g14/8fccd982f0119b88b93a2273ff",
  "ffff0f0f150310110aff1113553f3337f7161f118f899fffe637f21891128cddceeedf575f5f23a23b3333",
  "f3g12/36223faeaag14/6eef7f27223f26ff7f777f7fffffff37b33fffffff26e7fff6f2bf362eff666e7f",
  "ffffff27a23f3f73ffffffffc74474464475c6447c5e46f4ffffff4f447f46447446ff7f57557f57d7f546",
  "5474cfcffeeeeffef754fc564df4ffffffdfddff67ef7c7777f7ffffffe3622f622227f222f77a2227ffff",
  "ff6a22a762223762fff7737b3f7333f76223277f23affffffffafaef76fea7eefeef77777f63b22ffbbbff",
  "ffffffc140f0908009ffffff980600ffffff88000480045088ff00df557f9913f58f88a8cf4d4cb3f733f0",
  "14f2900ff4c46e64f5555fa5a108bb33f3ffffff8960000820038800201a020g13/09089088ff0099513ff",
  "b33f7f8888c0f214f2ae626fab2a23c1c805d7f55dd555f09f02f3f33f3"]

/-- Packed bitset 23 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask23 : Nat := sunMask% [
  "ffffffa3622200400191513198ca88fffffffcf44g13/115f3f3373f70040000f410822e62ff0f0f0104f8",
  "0446e44dddddf01e0f8g12/89ca88ffffffaf2ff25c4644ffffff191315000210ffffff55577f11f3f5000",
  "2000f0f0f22e622f01280100e8f446ef4ffffff01f208bbbbfbg126/81cff00086f1a2a6f21886f0ffffff",
  "8f8efc0086f000ffff33f7ff33b7f70086f00f87f822e6f2f096f0108ef04feff455d7ff01aff833b7f3g1",
  "26/89ca88010201a32222190200ffffff09020445465401ff0011533f1113f501020f0f030823e622f1139",
  "199ff88676e66f5575f01a2f83f33ffffffff81680f00680ff8e8af18fa0fffffff4c6c4f00681f00ffff5",
  "57d7f557fff00680f0f690ff2ee2ff0788f10fc8f446e4f557d5f01e80f337bffffffffb37f33222f23f22",
  "f223aff22ffffff2a2f2633ff332fff22ffffff333ff7666f662f2f2f22ef22f2ffa2322fa2eeefee777f7",
  "f23af2abbbffbffffff91400032622390402098ca88ffffff5c444410401010ff0011513f1153f51040f01",
  "f511976e666f05080104c8f546f44f555ff99ff883f73f3ffffffc5ff4455ff55c4f4645df755ffffff4ff",
  "44444f454f4ff4455f57fffffff66f6664fff4ceefeeef4f4f454fcc444fe44ddfddf45f44c77f7f7g12/0",
  "200f1ffffff1a02f0ffffff8a88fc0200f002fff01351fff31ff58a88f8ffffff22e6f2f210f0564cf4f66",
  "ef4777fff03a0f83333f3ffffffc54445cccccdcccced5f4645ffffff4cf44544445566ff6fffffff5557f",
  "54444454f4f4d66ef67f454c5dccccd446e4555555fcdeccd7777f7ffffffc1400f40000fc888ag19/4000",
  "1f40ff0f5ff13f5113ffc8888f4f010f6fe62fffffff500c8f446e4f55555f63a22f77f7ffffffffc5c444",
  "22a2238080201882f0ffffff08800f00ff1000ff0011d13f119ff51191110f810822e622ffffff108c8044",
  "ee4455f5ff89a88833b3f3fffffff36232222233a22f323a2232ffffffaaaabeaaaaba66fff633733fffff",
  "ff2222322f233a22e632f2f2b2baaeba66fe7677777fabaaba3333f3ffffff9155f5111ff5b337f71917f5",
  "ffffff1f15f51115f511fff53377ff3337f7ffffff1f1ffdg12/111df5557ff55f55ff11f5fdbbbfffffff",
  "ff81480f00ff018008f03a2a22ffffff080804444c5400ff0011f93f111ff5111911ffffff22ee22f01880",
  "988c88446e44555d5f01a808333fffffffff91713f11313ff1313f19333fffffff5d757f11f13f11ff3f55",
  "757f5577g14/33f73ff1f1bf113fbfffffffddfdff11b13ff333ffffffff8f61000ff1018f21201f2300ff",
  "ffff0f21048fa9980fff0f1f7fff1f33ff0f210f0f2f08ffe722ff31911f2d804f6f445f755f0fa1f83f33",
  "f3ffffffefeeee666667e666f67e6f66ffffff6e6666eeeefe66ff6677777f7777f76666666f676e66e666",
  "f676e6766ee6666e6677777f67e66e7777f7fffffff15400f89c89f01420f81600fffffff81404f01f10f0",
  "fff0f155fff1f7fff014f0ff1519f2f622f0f480f01c8fff7e44f5555ff1b408f337f3ffffffc544554000",
  "11f0f031d88a99ffffffc8889d400f1140ff1155557f5113f540f0114f0119eaeebbf898f9544cd5ff6e55",
  "55555f41a01973f3f3ffffffe7f666eeeeefe66666feeeeeffffff6e666f66667666ff66777f7f7777f766",
  "66666f676e66e666f676e6766ee6666e6677777f67e66e7777f7g12/6444f5e6f6f7g12/ecccfd6444f564",
  "fff5ffffff7777f77555f56f4ffd66e6f7ffffff744cf5646eff7555ff65e4fdg12/8bc89902f0118a88b9",
  "3a2233ffffff0f0f1502001102ff1113513f3333f7020f118f899fffe633f21091120c91ceeedd575f5f23",
  "a23b3333f3g12/26223faeaabg13/6e6f7f26223f26ff3f77777fffffff37333fffffff26e6fff6f2bf362",
  "ebf666e7fffffff27a23f3733ffffffffc74474464475c644745e4674ffffff4e447f46447446ff7f57557",
  "f5757f5464474cfcffceeeffef654f4564cf4ffffffdfddff47ef7c7777f7ffffffe36227622227e222f77",
  "a2227ffffff6a222762223762fff773733f7333f76222276f232ffffffffafaaf72fea7eefeef77777f63a",
  "22ffbbbffffffff8140f0800001ffffff980200ffffff88000480001080ff00df557f9113f58f8888cf454",
  "cb3f733f010f0900ff0c46e44d5555f81a008b333f3ffffff89400008000188002018020g13/08001008ff",
  "0019513ffb33f7f888880f010f2ae622fa32a2180c805d7f555d555f09f00f3b33f3"]

/-- Packed bitset 24 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask24 : Nat := sunMask% [
  "ffffffeffefebffdf9fffdffbcfefffffffffdg16/bfffffbfffffacfffaaffdfaaefffffcfef8bffff8fc",
  "fefffdfffffdfcf8g12/adefffffffffbffffffeefefffffffffbffffdbf9ffffffffdfffffdffffacffcf",
  "afef8fafeffffcbfcfbfaf8fecg11/dff8fbg131/afefffafaeffbfbfffbdaeg10/bffffcaeffbfffffbff",
  "fffffbfffacffffaffffffeeefffcfeffbfaeffffeg15/bfbg137/eg26/dfdfffdfdfffcfffffffdfffffd",
  "ffffffeffcfffefefdfffdg13/dfffffdeefcg12/bdecffafecfffffdfffcfefffffffffdfdfffcecfffdf",
  "ffffffdfffdffffacffffafeffffffefffcg10/efeefffdfdfffdecg14/bffffbbfbffbffffffbeffag17/",
  "bbafffaeg12/eeffeeffefafaefffbfeffeeffefbaeeefefffffffffbfbbg18/bfffbfffffbg22/effbfff",
  "afbg11/bfffffbfffbg10/eafbfeeafffefeg13/bg11/edfffcffffddfffffffdffdg14/dfddffcffecg12",
  "/eeffeeefffeeeefefefffefcfffdddecffdg10/ecdg133/decfdffeeeffdfdffffeecg10/dfdfceddffef",
  "feffffffffdfffdfdfffdffefcffeeffffcffcffffffffcfefffdfddffdedcdg132/edeeffaffeabbdffff",
  "bcfeg15/cff99bdff99bfffbfbdfffffdff9bafefaaaefefaffffffffefcceceeeg18/bffffffffeefaafb",
  "efbffbfbfbfaebfffffffbfbfffffeefeeffffebfffbfffffffbfffbfaffffaafeffffffefabfbebaeffeg",
  "14/bfbffbffffffbffdfdbfbffdbfbffffdbg16/dbffdfdffffbfffffbg29/bfbffdfdfffffffdfffdfdfd",
  "ffbfffffffffadefffafff99ffffffbeeeffffffffbdfffffcefdcbdff99bdfffffdfffdbfffd9ffffffae",
  "eefefcfeccffffffecefcfffffdffffeaag12/bffdffbffdbffffffffdbfbffffffffdfdfffdfdbfbfffff",
  "fdfffffdg16/bg11/bfbfbg10/dfffdfdbfffbg11/eff8fffffdffffffffaf8fffffffffbdfdffad98ffff",
  "8fffffffffbfffffff8fffff9fffeffeffffddfffd88ffffcfffffdfffbdf9ffbffbffffffffeefeg14/eg",
  "21/eeffeeg12/eefffeefefeeeeeefefefeefffefeeefeeg29/cf8ffbc89ffbdbffffe8g17/bffffff8fff",
  "dg13/8ffffbbfffffafffff9ffbd9ffffeeffffddfffbf88fffffbfffffffdfcfffffdbffdfdbffcfebfff",
  "fffffdfdfdfffffffdffbbfdfffffdfffffdffb9fffdb9fefefbfcfefdfffcfdg13/dg19/eg16/eeeg19/e",
  "effeeg12/eeffefefeffefeeefffefeeeffffffeeeeeg10/eeeg20/ecfdg19/dfdfffdecfdfcg17/dfffde",
  "feg18/efdfffffffdffffffecg14/afeffdffffffbfbfbfbfafffffffffbfbffdffbffdbfffddbfffffbff",
  "fffbfff9dafefbfffffffffbf9dbfffffefefdfffffffffafbg19/bfaebfbfbg23/aebfag17/bfffbg14/e",
  "feffffaeg16/efbfbg13/eefeffeeg10/eeg21/eg17/efffeffeffffeeffefffefefffffeg14/effeg14/e",
  "eg16/eeeg15/eeffeg17/efffefffefeg10/efffffeefeffeeg11/eg247/"]

/-- Packed bitset 25 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask25 : Nat := sunMask% [
  "g12/bffffbfffffffdg34/bfffffbdfffbbg12/dfffbg13/dg22/bg36/dffdffffffffdg10/bdffdfbfffd",
  "ffffffffdg28/bg131/afefffafaeffbfbffffdeg11/bffffcefffbfffffbg11/bdffffaffffffeeefffcg",
  "30/bg166/dg23/dfffffffffeg32/eefeg12/bffeffaffefffffdfffcfefffffffffdfdfffcecfffdg11/d",
  "ffffbdffffag12/cg10/efeefffffdg20/bffffbg13/effeg19/bfffeeg13/efffeg11/bfeffeg11/effff",
  "fffffbffbg18/bg53/bg21/efffeeeg31/effffeg13/dffdg20/dffeeg12/efffefeffffefffffefffffff",
  "ffddfffffdg147/eefffffffffdffffffeecg15/efdfffffeg23/dfffeffffdffeg10/eg10/eg135/efeef",
  "faffeebbffffffcfeg15/cffdbffffffbfffffbdffffffffdbafffffeefffaffffffffefcfeeeeeg27/eef",
  "afffefbffffffffeeffffffffbg16/eg18/bffffeffeffffffffbfffefffffeg26/bfffffbfbfffbfbg33/",
  "bfffffbg31/bg12/dfffffdffffbfffffffffafefffafffdbfffffffeeefffffffffdfffffcefdeffffffb",
  "dfffffdffffffffdbffffffeeeefefcg10/eeffcg10/efag31/dg11/dfdfffdfdfffffffffdfffffdg30/b",
  "g12/dfffffdffffbg11/effbg16/efffffffffbdffffedfbffffefffffffffbfffffffefffffffffeg12/d",
  "ffffffefffffffffbdfbffbg55/eeg12/eeffffeffffeeffefefeffefffffffeg34/effbedfffbdfffffed",
  "g24/efffdg13/eg11/effffffffbddffffefffffdffffbg28/dfdg27/dfffffdg11/dfffbg11/bfdffffff",
  "fdg78/eeg12/eeffffeffffefefffffeffeffffffffeefeg56/dfffffdeg58/dffffffeg45/bfbffffffff",
  "fbg11/bfffffbfffdfbg27/dfffffffffbg21/bffeffbg74/eg20/bg19/eg52/eg11/efffeg26/effeg51/",
  "eg20/eg26/eefefffeg259/"]

/-- Packed bitset 26 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask26 : Nat := sunMask% [
  "fffffffffefeg59/eg39/efeg32/efeg41/eg21/efeg171/eg54/efffffeg10/eg17/bg252/eg64/efffff",
  "feg16/effffffdg25/bg16/eg42/effeg17/efffffeg152/eg16/dg41/eg10/efffffeg23/eg136/eeg16/",
  "eecg45/efcg11/dg21/eg137/eeg17/eg53/efeg44/eefag14/eeg49/bfffffffffefafffeg154/eg17/ee",
  "g70/efeg150/bg50/bg47/bffbffbffbffffffffeg62/effefeffffefefffeg60/dg28/dg35/ddg10/ddg2",
  "2/eg17/eg49/bfffffffffefffffcg53/eg42/efffeg12/efeffffffffefeg112/eg16/eg17/eg17/eg47/",
  "eg13/dg21/ag102/eg16/eg92/eg29/eg100/efffffeg259/"]

/-- Packed bitset 27 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask27 : Nat := sunMask% [
  "g12/bffdfffffdg38/bfffffbfffffbffdg19/bg15/cg16/eg17/eg39/efffdfefffdg15/af9feg151/eff",
  "fafaeg10/eg39/afffffaffffffffefffffeg28/bg251/eeffaffcfffffdfffffeg38/afffffag23/effef",
  "ffffdfffffcg19/bbfbg13/eg42/effffbffffffbffffefffffbfffffeg167/dg37/efffeg12/efffeffff",
  "fddfffffdg147/eeffffeeefffffffffeecg47/dg11/eg10/effffffdfffeg137/eefffffeg11/eg53/efe",
  "ffffffffeffeg32/eefaffbeg10/eeffffffffbg21/bg11/bfafffffeffffffffefaffbebaeg128/dg22/e",
  "fffafffbfffffffffeeg38/bg11/effffefffeeeg10/eg31/bg79/bg35/effbg16/eg33/bfffffffefffff",
  "bg23/efffffffffbffbfffffbfffffffffefeg54/efffffefffffeffefefffeefffffffeffeg31/bffbd9f",
  "fffdffffffdg28/dg18/bffffffbfffffbffbd9g10/ddfffbffbg153/eg38/efffffeg14/eeeffffffefff",
  "eg10/efeg21/eg56/eg20/eg16/eg45/bg29/bfff9fbfffbg11/bg11/dfffffffffbg24/ebg76/eg20/bg1",
  "9/eg68/efffffefffffeg14/effeg100/efefffeg259/"]

/-- Packed bitset 28 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask28 : Nat := sunMask% [
  "fffffffffeg17/eg39/efffbfffffffefffffefffbg21/cf9g44/bffffdbg10/dg11/dg17/dbfffffag19/",
  "dg135/eg17/eeg10/bffffcag22/cg11/eeffffcffffffag23/bg252/eg17/eg15/cecg21/cffffffeg10/",
  "cg12/effffffdg25/bg55/efffeffeffffffffbg16/efffffffffbffbg137/eg16/dg14/dfdg24/effffff",
  "efffffefffffdg10/dg12/dg134/eefffffffffdffffffeecg15/edg19/dfffffdffefcffefffffcg11/eg",
  "12/edcdg134/eeg17/eg15/cfffdg19/dffffffefeefffffeg13/effeg27/eefag14/eeg16/eefeg29/eff",
  "effffffffbfffeg25/bg43/dg67/dg16/eg17/eeg16/eg53/efeg10/eeg123/bg14/bg16/dfffffffffbff",
  "fffbdf9g14/bg13/dg12/dfffddfffffdfffffffffbdf9ffbffbffffffffeg58/effffffefeefefffefeff",
  "ffffefeg36/eg15/edg28/dg13/eg11/efffffdfffddg11/dg32/dg47/dfff9fffffdfffffbfdfffdfffdg",
  "52/efeg38/effffffeffefeeffffeg11/eefeg63/effdg55/dffffffeg173/eg40/efffffffeg16/eg88/e",
  "fffeg29/eg51/eg30/eg16/eefffffeg11/eg247/"]

/-- Packed bitset 29 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask29 : Nat := sunMask% [
  "fffffffffeeeg14/efeeg38/eeeeffefeg52/eeeg14/efeeg38/eeeeg15/efeg161/bffffffffeffeffeff",
  "efffffffffefeg29/afffffffffeffffbefaffffffffeg11/bfffffbffbg249/eefffffffffefefffffdg1",
  "0/eeg29/cfffedcffffeg11/dffffeffffffddg24/bg16/eg11/eg29/eeffeg23/eg152/eg11/effffdg41",
  "/eefffffffffefffffeg59/efefffffffffefeg26/eefag15/eg10/eg11/bfffffbffbffffffffeeefffff",
  "ffffefefffeeeg45/efeg10/efffffdg11/dg22/efefffffffffefeg45/eecfffeffffffeg11/dg11/ddg2",
  "2/eg10/effeffeefeg53/eg44/eefeg14/eefefffffffffefeg32/eg12/efeg20/bfffffbg131/eeeg15/e",
  "g12/eeg59/eg267/efefffffffffeg18/eg28/eeffffffeffffefffffeg161/eg17/edg41/dfffffdbffff",
  "fffffefbg15/ddg33/effffffefefffffffffeg28/eeffffeg14/effffffffeg114/dg34/effbg14/eg44/",
  "bffefdg11/dbg26/bffbg110/bg32/efffefeg53/eg44/efeg29/eg59/eg259/"]

/-- Packed bitset 30 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask30 : Nat := sunMask% [
  "fffffffffeg136/eg239/eg54/effffbeg10/eg11/bfffffbg252/eg64/edfffffeg11/dffffeffffffdg8",
  "8/eg23/eg222/efffffeg119/eg10/eg11/bfffffbg12/eg64/eg119/effffffeg11/dg11/dg23/eg16/eg",
  "119/eg60/eg161/eg16/eg414/efffffeg161/eg77/eg106/eg23/eg114/dg52/eg47/eg155/bg489/"]

/-- Packed bitset 31 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask31 : Nat := sunMask% [
  "g446/bg23/bg324/dg17/dg496/bfffffbg96/dg11/dg107/dg11/dg244/bfffffbg828/dg370/bg603/"]

/-- Packed bitset 32 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask32 : Nat := sunMask% [
  "g371/bg77/bg20/bffffffffbg315/dg17/dg11/dg25/bg464/bffbg105/dg107/dg11/dg244/bg1178/bg",
  "630/"]

/-- Packed bitset 33 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask33 : Nat := sunMask% [
  "g446/bg23/bfffffbg271/dg47/dg16/dg12/dg281/dg201/bfffffbg96/dg131/ddg249/bg799/dg1003/"]

/-- Packed bitset 34 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask34 : Nat := sunMask% [
  "fffffffffeeedffdffdffdffdfefeg37/8fffae8ffdafffffafffffffffefeag12/bffdg16/efffffffffe",
  "fefffffefeg37/cfefefefffeg11/efffefefcfefffffffffdg139/effbffbfffefeeffdfeg39/8fffff8f",
  "ffffeffefffffefbffefffcfefffffffffdfbfffffbffbg248/eeafffffffffeceg37/dfffff8fef8fcffd",
  "fffffeaffffcfffffd9fcfefdfffffff9ffd9g18/bg16/eg37/efefeeffffafffffabffffefffefbfefeg2",
  "0/bg132/dfffffcffcfeffffdg37/efffefefffffeffeeffffefffffcceeg35/dfbdg20/bg29/9feffffff",
  "fffbffffbfffcffffecfeffeg15/bfbffbffffffffeecffffdffcfecefdfeecg43/cfffcfeffffffffccff",
  "fffffcg14/ddg15/efcfffffffffeceg34/dg10/efcfffffcffffeeg10/ccg33/eeg10/ecfeffeeg53/efe",
  "g11/eg32/eebaffbg11/eeffffffffbg21/bfffffffffefbeaffffbafffbffffefafffebaeg11/bfbfbg19",
  "/dg59/dg177/bg67/bfffffffffbfffffbg33/effaffffffffefffffefeg37/afefefafffafffffeeffffb",
  "bffefafffefefffffffbfbfffbffffbffffffffefeeffffffefeffeg42/efeffeefffefeffeeefffeeffff",
  "fffefeg31/bbfffffffffdg35/dg18/bbffffbbfffd9bfffd9g15/bg147/efeeeffffeg38/efefefefffeg",
  "10/eeeffffffefefeg37/eg53/efffffeffeg10/ecg36/dfffffffdg47/9fffbf9fff9fffffbfffff9ffff",
  "fffdfffdfffffffbfbfbg21/bg51/bfffbfffffffbg14/eg14/bfbfbfbg28/eg47/eg11/efffefefffffeg",
  "32/efefffffffffefffffefeg65/efefffeg259/"]

/-- Packed bitset 35 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask35 : Nat := sunMask% [
  "g11/edffdffdffdffdg41/8ffffe9ffdg19/bg32/eg17/eg39/cfffffeg19/efffcg151/efffffbfffffff",
  "ffdfeg39/8fffffafffffeffefffffeffffffffcg271/eeg11/dg38/dfffff8fffffeg23/cg14/dg19/bg1",
  "6/eg42/effffbg17/bg157/dffffffffdffffffdg37/efffefffffffeffffffffefffffddfeg106/bfffeg",
  "31/bffffffffeeefffffffdfffffdfeecg43/cfffdfeg17/cg151/eeg17/eg53/efeg11/eg32/eebaffbg1",
  "1/eeffffffffbg21/bg11/bfaffffbeffffffffefafffebaeg273/bg83/bg33/effbg14/efeg41/efffffb",
  "g23/eg18/bg10/eeg54/efffffefffffeffefefffeffffffffeg34/bfffffffffdg54/bbfffffbfffffbff",
  "fd9g172/eg38/efffefeg14/efeffffffefffeg157/dg47/9fffbf9fffbg136/eg20/bg76/eg11/efffffe",
  "fffffeg32/efeg15/efeg65/efefffeg259/"]

/-- Packed bitset 36 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask36 : Nat := sunMask% [
  "g371/bg77/bg29/bg315/dg17/dg37/bg435/dg31/bg213/dg637/bg77/bg29/bg1320/"]

/-- Packed bitset 37 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask37 : Nat := sunMask% [
  "g12/dffdffdfffffdg41/9fffbg24/bg275/bffbfffffffffdg64/bffffffdg22/bg300/dfffff9fffffff",
  "fdg11/dfffffdg102/bg17/bg24/bg132/dg15/dg64/ddg40/dg67/bfffdfffffdg44/dfffffdfffdg47/d",
  "g19/dg633/bg83/bg36/bg54/bfffffffffbg12/bg24/bffffbg618/dg47/9fffbfffff9fffffbg13/dfff",
  "dg133/bg485/"]

/-- Packed bitset 38 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask38 : Nat := sunMask% [
  "g11/eg59/eg74/efeg41/eg21/eg158/bg14/eg54/efffffefbffffffffeg17/bffbg249/eg71/eg11/dff",
  "ffeg32/bg16/eg41/eeffffaffffffbffffffffefffffeg169/dg41/eg10/efffffefffffefeg111/cffff",
  "eefeffeg17/bffbffffffffeeeg15/eecg47/cg51/efeg59/cg10/eg11/cg34/eeg17/eg53/efeg11/eg32",
  "/eebag14/eeg30/bg11/befffffbfffffffffefafffefag274/bg117/effag14/efeg41/efffffaffffffe",
  "g14/efefffffffffbffffffffbffffffffefeeg59/effffeffffefefffeg299/eg42/eg18/effffffffefe",
  "g112/eg96/bfffff9g33/bg79/bg22/eg109/efffefffffffeg32/efeg89/eg259/"]

/-- Packed bitset 39 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask39 : Nat := sunMask% [
  "fffffffffefeg15/efffffffffefeg27/afefefffffefafefffefffefbg19/efeg13/bfefeg14/efeeffff",
  "fffbbffffbbg22/8ffecg13/8bffcfdbffffffffcfffffffffeceg152/eefcffffffffaefeg13/bg11/8fe",
  "f8ffaffffafefbfabffff9bff9ffeffcffffffffbff9g253/bfeg17/edffffffffeeefffffdg21/8ffffff",
  "efdffafefff8fffffbfdfffeeffffffddffffeg19/bg25/aafeffbg23/efffeffeffffefffffeg11/eeffe",
  "ffffffffafeag137/eg16/dg38/efeeefffffefefefffffffcg10/dcffffdffffefdg33/efaffffffffaef",
  "eg20/bffffffefag17/affffffffeffeffffffffaffag14/eefffffffffdffffffeecdg15/dg19/dfffeed",
  "ffefcffefffffcffdffdfdfdfcfffdffffffffefcdg25/dg23/bbdg21/9feffffaffffffeg15/dffdffdfd",
  "dfffaeeg134/beefag14/eefafffffffaaefeffbg29/affafafffffafffaffbffbfeg51/dg47/dg19/dg15",
  "/dg14/eeg16/eeg10/aeeg57/efeg11/eg50/bg41/bg62/ddffffffffbg23/bg11/bfd9g10/ddfffdfffff",
  "fddffffffffbff9g14/eg28/eeefeg25/efefeffefeefefefefefffeg39/efeg15/ecg10/eg27/cfefefff",
  "fddfffefefcfffcfdfdffffffeefdffdffffefcg35/bfffffffbg29/9fffdfffff9fbfffbf9fff9fdfdfdf",
  "ffffdg45/eeefffffffefeeg26/efeefffeffefefefffefffefffffffeefeeg63/dg21/dfffdg19/dfdfdf",
  "dfffffdffffffeg166/eg47/eg11/eeg11/aeg17/efeg15/efefffffffffeg39/efffeg29/eg46/eg29/ef",
  "ffefeg23/eg11/eg247/"]

/-- Packed bitset 40 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask40 : Nat := sunMask% [
  "fffffffffeg17/eg39/ag11/afffffeg25/eg15/bg20/effffffffbbffffbbg22/8ffeg14/9bg25/dg153/",
  "eeg10/bg16/bg11/8g11/afffffeffffffbg274/bfeg17/eg17/dg21/8ffffffeffffafffffcg11/eeg32/",
  "bg26/bffffbg23/efffeffeffffeg17/eg12/bffbg137/eg16/dg41/eg18/dg23/dg134/eefffffffffdff",
  "ffffeecdg15/dg19/dfffffdffefcffefffffcffdffffffffeg12/efcdg80/eg25/dfffffdg140/beefag1",
  "4/eefefffffffbg41/afffffafffbfffffffeg51/dg83/dg14/eg17/eeg70/efeg11/eg155/dfffffffffb",
  "g37/dg11/ddg10/dfffffffffbff9g14/eg58/efffeffefeffefffefeg43/efeg15/edg42/eg11/efffffd",
  "g16/dg50/bg29/9fffdg13/9fffdg58/eeg37/effffffeffffefffffeg11/eefeg122/dffffffeg258/efe",
  "g15/efeg49/efffeg29/eg76/efffffeg23/eg11/eg247/"]

/-- Packed bitset 41 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask41 : Nat := sunMask% [
  "g446/bg23/bg277/dg47/dg29/dg281/dg201/bg203/bg31/dg881/dg47/dg29/dg1093/"]

/-- Packed bitset 42 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask42 : Nat := sunMask% [
  "fffffffffefeg59/eg39/eg36/eg41/eg195/eg54/eg16/eg11/bg258/eg18/dg45/efdffffeg16/efffff",
  "fddg24/bg59/effeg23/eg11/efeg138/eg16/dg41/eefffffffffefffffffcg10/dg10/eg35/efeg41/ag",
  "26/eg11/ag17/eeg16/eecdg35/dffffedffefcg11/dg21/efcg81/affffffeg23/ddfffeeeg135/eefag1",
  "4/eefeg59/ag59/dg98/eg17/eeg70/efeg11/eg255/eg62/effffeffffefeg45/efeg15/ecg42/effffff",
  "fffefefffffcfffdffffffefffffdg84/dg17/9fffdg53/eeeg40/efffeg14/effffffffefeg90/dg38/eg",
  "239/eg36/efeg53/eg110/eg25/eg11/eg247/"]

/-- Packed bitset 43 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask43 : Nat := sunMask% [
  "g127/bg29/bfffffbbg22/9fffdg40/dg182/bg11/9ffffffbg11/bg23/bg256/bg20/dg16/dg30/dffbg2",
  "6/dg24/bg31/bg66/bffbg215/dg16/dffffffdg290/bg29/bg25/dfffffffffbg136/bfffbg25/bg41/bf",
  "ffffffffbg59/dg83/dg514/dg38/dffffffffdg12/dg13/dffdg50/bg29/9fffdfffffffbfffbfffff9g1",
  "1/dg241/dg736/"]

/-- Packed bitset 44 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask44 : Nat := sunMask% [
  "ff44f32f66221f55134f44229fce8f8fcc8g13/1f5553ffffff4ff6028fdcae8ff4f2ffd5f31f4423ff460",
  "a5ff4020f460fff4cf2ffffffff1fff1f5fff1f1f1fffffff9f1f1f9f9f9fff1fff1f5f1f3f3f3f1f9f3f7",
  "f1f1f1f9fdfbfff1f5fffdf5f5f7fff1f1f5fff1fff1f1fffffff3f3fffff17f31f553fffffffffb5339f1",
  "f1f9f9f9fffffff1f5713bfbfbb9f15735f17539f9f9fbff5135f95931ff533ff171b7ff5131f15ffff55f",
  "33f3f33fff6ff0f46ff2f069f0f26bf9f0f9fcf8edf1f1fff6fc6df9f179f2f26bf4f46df1f079f8ff69f4",
  "f8e9f1f66bfffffff4ff6bf0f069fff46ff2f26bfff67f26ff622ff26222f2f2abf36ffafaeafffffffbf6",
  "6223f37332f2e226f26f22fffa6eff6336fa6a63f6622ff777ffff626ff262fff2ff22f2626ff44f2ff4c6",
  "aff6f62fff662ff4fffffdddfff5df3ff4466ff7773ffccfeff464aff45c6fff456ffcccaff676afffffff",
  "ff462ff444fff44f2ffffffff04f21f5ca20ff482ff8ca2ffae8f8fccff1f15f34f44c6ff17930f04e24ff",
  "68a0f04868ff4d2ffffff1f44a2ffffff4ff5c60f058ffff4f2ffffffff76f23f7623bfbefaffffffbf362",
  "fbfbfaf3f37f33f76f33f37333f37237f37227f76f6bff6327ff6e63f7622ff363a7ff6223f372fff36f2f",
  "fffffff8cff8fccff3ff7ff0f04ff9f8fff8f8cff1f15ff0f4g11/04ff6f06ff8f04ff9ff4ff4f84ff1f44",
  "ffff04ff5ff5ffff8fffff0fff2f2efffff4f2ffffffdf3f534f2462ff064fffaeef5f15f3ef46427f3773",
  "4f05f2ffffff4f0ccfcff45f4f84c27f4463ff155b4ff442ef8ccg15/4cf2fffcabffcc8afffc22ff6ffff",
  "fdd9fffddf3ff6c02ff5d13ff4c22ffffffff4ca6fffcffffcfc2ff4c2fff4c0afffc02ffcc0fff6ef2ff7",
  "f33ff46f6cfceee4f4646efcfeedfeecfcfeecf5f5ff74f4e565f57575f4667ef464e5f57d7cff6564fc6d",
  "75f5666ffffff4ff7464f464fff47f66f6666g122/17f31f566f1ff6023f06229ff64f9f9e8f1f37f39f46",
  "021f17f33faf225f060fff0696bff6935f86823f66f2ff070a5ff602ffffffff06f23f2ef2ff9fff1f4622",
  "9f06f21f06229f8eaf9f9fbf9f1ff31f46221f17331f07225f0622ff06a69ff672df8eaf1f4662ff062a5f",
  "f6231f462fff16f2ffffffff45fa0ff5aa8f8d8a2f27aa9f078f9f9f9fffffff5ff5df1f159f0f05aa4ff7",
  "ce0f059eg12/1fffeaff25caffffff0f058fff05faff27aaff66f2ffccaaff4c02ffffffff460ffffd8fff",
  "55ffff4402fff513ffffffffc646ff4586fffc9fffc482ff4422ff4c0afffc8bffe72fff66f2ffffffff9d",
  "fb1f553b1ff51b1f1f3bff9f9f9fbfff1f5ffbdffd9b5f151b1f1f3b5f171fff55df9ff51b5f959b1f5f3b",
  "ff151f5ff51b9f9d9fff15fb3f3f3bff04fb2f4cf32ff4232f04f7ff462fff8fafbf9dfb2f44233f15372f",
  "0c2f6f062faf8cafafff3f6fcce73f4423ffffff6ff4a32f846fff04f32f2623fffcfaaff4228ff402ffff",
  "ff9ff79fffffff9ffff3ffffff9ff5338ff4f3cff6028ff586cff45fcff4829ff42ffff40acffcfa8ff50f",
  "fffff2aff622ff04f20fcc220f04120f0c269f468f8f8c8f3fb7f30f440f1f15130f042a4f260f0f0486af",
  "f6324f94825ff533ff041a4ff4f24f444fff0ff26f66e6g122/24f20f64a20f24820f34b29f36ffafac8f3",
  "f37ff2f64c21f3593afafab4f268f4fa586cffcfeffb4821f64a2ff359f4ff4a32f248ffffcfe2f26aaff4",
  "cffffffff6f66764f64f6dff65fcfccdf5f55f74f44565f75574f447e4fc6f65f45dfcffcde6fe6f6dfccf",
  "effeefeffffff4f445fff4ff7ffffffff04f7cfcceeffffff0f242ebfaeaf9f8d8f1f17f79f55171f15170",
  "f04666f26260f04868ff49f4f84a69f4c26ff06fecffc8f0f240fff04f7fffffffff6f63ff73b3ff6322ff",
  "ef2bff63feffeff3ffff33ff632ffffff6ffe76eff6b2ffffffaff6326ff7f33ff672fff67afff6322fff3",
  "ffffff22fff32ff15f2ff5533ff0502ff0522ff27ffff8d8fff15ffffcd8fff9d9bff0f22ff8f8fff15a7f",
  "fff12ffcd82ff4562ff150afff52fff05ffff85faff2722fff4f26f6622ffffff4f0422g12/5f95f37f662",
  "25f35135ff5334f4647cff586cff4f2g14/1caacffd8f5f060fff04f2g132/0fff220fff020fff22bfff2f",
  "8fffcf9ffff30fff033fff730fff224fff821fff86cfff564fffa21fff22ffff4a5fff538fff0ffffff22f",
  "ff22"]

/-- Packed bitset 45 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask45 : Nat := sunMask% [
  "ff44f22f66221f55130f44229fce8f8fcc8g13/1f5513ffffff4ff6028fcc8e8ff4f2ffd5f31f4423ff440",
  "a4ff4020f440fff44f2ffffffff1fff1f5fff1f1f1fffffff9f1f1f9f9f9fff1fff1f5f1f3f3f3f1f1f3f5",
  "f1f1f1f1f9f9fff1f5fffdf5f5f7fff1f1f5fff1fff1f1fffffff3f3fffff15f31f553fffffffff15339f1",
  "f1f9f9d9fffffff1f5513bfbfbb1f15335f17139f9d9f9ff5135f95931ff533ff151b5ff5131f15ffff15f",
  "33f3f33fff6ff0f46ff0f069f0f06bf9f0f9f8f8e9f1f17ff4f46df1f179f2f26bf4f46df0f069f8ff69f4",
  "f869f1f46bfffffff4ff69f0f069fff46ff2f26bfff26f22ff622ff26222f2f22bf26ffafaeafffffff2f6",
  "6223f37332f26226f26f22fffa6aff6336fa6a23f6622ff777ffff622ff262fff2ff22f2622ff44f2ff446",
  "2ff6f62fff662ff4fffffdddfff55f3ff4442ff7773ffccfeff4642ff44c6fff452ffcccaff6662fffffff",
  "ff442ff444fff44f2ffffffff04f20f44a20ff482ff04a2ff8e8f8f8cff1f15f34f44c6ff15930f04a24ff",
  "6820f04868ff492ffffff1f44a2ffffff4ff4820f048ffff4f2ffffffff36f23f7622bfbefaffffffbf362",
  "fbfbeaf3f37f33f76f23f37333f36237f36227f76f6bff6327ff6e63f7622ff362a7ff6223f362fff36f2f",
  "fffffff8cff8fccff3ff7ff0f04ff9f0fff8f8cff1f15ff0f4g11/04ff4f06ff0f04ff8ff4ff4f84ff1f44",
  "ffff04ff5ff5ffff8fffff0fff2f26fffff4f2ffffff5f1f534f0462ff064fffaeef5f15f34f44427f3773",
  "4f04f2ffffff4f04cfcff45f4f84c25f4463ff155b4ff442cf8ccg15/4cf2fffcaaffcc8afffc22ff6ffff",
  "fdd9fff5df3ff4c02ff5d13ff4c22ffffffff4c86fffcffffcf82ff4c2fff4c0afffc02ff4c0fff6ef2ff7",
  "f33ff46f6cfceee4f4646cfceeedfcecfcfcecf5f5ff74f46465f57574f46674f46465f57d7cff6564fc6c",
  "75f4666ffffff4ff6464f464fff46f66f6666g122/17f31f462f1ff6021f06229ff60f9f8e8f1f17f31f46",
  "021f17f33f2f225f060fff06869ff6135f86823f66f2ff060a5ff602ffffffff06f23f26f2ff9ffb1f4622",
  "1f06f21f06229f8eaf9f9fbf1f1ff31f46221f17331f06225f0622ff06a69ff632df8eaf1f4622ff062a5f",
  "f6231f062fff06f2ffffffff05fa0ff5aa8f8d8a2f27aa9f078f9f9d9fffffff5ff5df1f159f0f05aa4ff7",
  "ce0f058eg12/1fffaaff058affffff0f058fff05faff27aaff66f2ffccaaff4402ffffffff460ffffc8fff",
  "55ffff4402fff513ffffffff4602ff4486fffc9fffc482ff4422ff440afffc8bff662fff66f2ffffffff9d",
  "fb1f553b1ff51b1f1f3bff9f9f9f9dff1f1ffb9ffd9b1f151b1f1f3b5f171bff55df9ff51b5f959b1f5f3b",
  "ff151f5ff51b9f9d9fff15fb3f3f3bff04f32f44f32ff4232f04f3bf062fff8fafbf9dfb2f44233f15332f",
  "042f6f062faf8cafafff3f6fc4e73f4423ffffff6ff4232f042fff04f32f2623fff4f28ff4228ff402ffff",
  "ff9ff71fffffff9ffff3ffffff9ff5138ff4f3cff6028ff486cff45fcff4829ff42ffff40acffcfa8ff40f",
  "fffff2aff622ff04f20f44220f04020f04229f060f8f8c8f3f37f30f440f1f15130f04224f060f0f0486af",
  "f6324f84821ff533ff040a4ff4f24f444fff0ff26f6666g122/24f20f64a20f24820f24a29f26ff8fac8f3",
  "f37ff0f64821f35938fafab4f268f0f2486cffcfeffa4821f64a2ff359b4ff4830f248ffffcfe2f26a2ff4",
  "4ffffffff6f66764f4476dff65fcfccdf5f55f74f44565f55574f44764f46f64f44dfcffcde6fe6f6dfccf",
  "effeefeffffff4f445fff4ff7ffffffff04f6cfcceeffffff0f0426bfaeaf8f8c8f1f15f71f55171f15170",
  "f04266f26260f04868ff41f4f84861f4426ff04fecffc8f0f040fff04f7fffffffff6f63ff7332ff6322ff",
  "6f2bff63feffeff3ffff32ff632ffffff6ff6766ff632ffffffaff6326ff6f33ff632fff63afff6322fff3",
  "ffffff22fff32ff05f2ff5533ff0502ff0522ff27ffff8d8fff15ffffcd8fff9d9bff0f22ff8f8fff0587f",
  "fff12ff8582ff4522ff050afff50fff05ffff05f2ff2722fff4f26f6622ffffff4f0422g12/5f15f36f662",
  "25f15135ff5334f46474ff486cff4f2g14/040acffc8f4f040fff04f2g132/0fff220fff020fff22bfff2f",
  "8fff8f1ffff30fff023fff330fff224fff020fff86cfff564fff821fff22ffff0a5fff130fff0ffffff22f",
  "ff22"]

/-- Packed bitset 46 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask46 : Nat := sunMask% [
  "g246/5ff5g11/5ffdfff5fdg15/dg10/57f7ff7f7ffffdffff777dff5f7fff57fffffff7ff75g17/7g10/7",
  "ffff2fffff37ffff3ffffffeg10/efffff37ffff26g22/effffff7g17/7g28/3fbfaf2f2fbfffffeffeeg2",
  "3/2feffeff6fffafeffe3f7fbffffffeag11/3fffffbg11/3g10/dg11/6efff7fffffddfffffdffffcfeff",
  "f77ffffecg12/dg10/dffff77g17/cdg19/5ffdf60ffc8fffacbfffbfdffffeffffffffefefdfff3f97fff",
  "fff4ff6fe3fff9faff4fefffffffff4afffffff5fffdf0ff5g23/7fffffffeg14/bfag15/3f37ffb72ffff",
  "7f6fffffffff73g10/73fffffbefffffffff73g25/3fffff9ffcff9f9fff9f9cffffddffffeg11/24ff7ff",
  "fffbfffffdff7g11/4g11/7g34/7ff7ff2f6fff377ffffeeg15/37f7ffag19/7fffffffff676g16/eg58/e",
  "ffefffffffffeg13/efffeffffeffeg21/eg32/efcfefffffdfdfffffffdfffefdfde5f775fff676g13/ef",
  "f777ffcffffff76fffffffdfff5f6ff75g259/5ffff6df6ef65f462g21/efeeffffffff7f3ffff6f6g12/d",
  "fceffffceffffeeae5ff73f5ff6g20/dfffff8fefafafefefbfffff9fdfbg11/dfdfffbfffefafcfffffaf",
  "ff9g17/efffefffffffff8fff9g11/bg10/dfffffccg16/dbg11/cffff7bg10/effffff9ffffc9ffff4fff",
  "ffcag11/9ffff7bg19/5ff5ff1ffdg22/dfffffffff7ff7ffffffffdff7ffffffffdfffffffb7ffff5ffff",
  "fdfff5ffffffffdg23/df7fffcf7ffcg23/cffffff7f7ffecfffff6g17/cf7ff4g12/7fffffdg11/7fffff",
  "fffeffff68ffc8effffff9ff7dg19/9fff37ffffffcffefeafff8ffff45fcffcffffff2ffffc8edg29/6ff",
  "ff64f6cf61f5f3f9f57ffaffeffffffffefefff3f7737ff643f7ff7ff3fffbfaff63e4fd4f6fff5bfffddb",
  "f7fffff6ffeg11/7f7g126/4ffdf6ffffffff35bfbff7ffafbeag13/1fff97ffffff4ff6ff6ffffecffcfe",
  "ffffffff77bffffd9f5ff7bf2ff49g10/7bg19/5ff5ffdff75ffffdg10/dg12/57f5ff7ffffffffdffdff7",
  "ff7ffffddg14/7ff7g20/dffdffffffff1f357fbfbfff9ffdffffdfffffdfdfffffffff357f7ff7f7fffff",
  "f9ff5ff5f95ffff5dffffdfffdg29/7ff7fffffefebfffffbfff7g31/effefeffffffafff366ff7f7fff67",
  "g10/73f2fff3g11/3g15/6fc6fff5afffffffff9fafffddg10/bf9fff3g19/d6ffefffff45ffffdffeffff",
  "bffff5g12/b7ffffffeffffeffffffcffcg35/dffcfffffffffdecffcg16/dcffdfffdfdffeg146/dfffef",
  "efffefbfffff8fffefffffffefffcfffff7fffff7fcffffeffff8effff5edfffffffff3fffffeeffff5fff",
  "ff3g13/"]

/-- Packed bitset 47 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask47 : Nat := sunMask% [
  "g246/dff5g14/dg32/7g17/7ffdff5fffffdg41/7g41/7fffff7g29/7g17/7g38/bg41/7g11/7g62/6g17/",
  "dg11/7fffffeg23/dfffff7g17/eg20/5fffff0ffcg26/eg23/3fffffag14/5ffffffff5fffffbff7g89/7",
  "g11/7g44/3fffffdg38/6g29/6g83/7g35/7g17/eg71/eg17/eg29/eg32/eg29/dffffffff7g14/eg14/7f",
  "fffffffdg269/7g11/7ff7g56/dg17/5ffffffff7g26/9fffffbg29/dg86/dg65/5fffffdg38/5ff5ff1ff",
  "dg35/7g44/5g38/cg35/7fffffeg23/cg35/7g14/cffcffffffffdff7g38/effffffff5ffcffcg11/cffdg",
  "29/7fffff4ffcff1fffff9g23/bff7fffff6ffffffff3fffffaff6ff4ff4fffff5fffffdff7fffffeffeg1",
  "1/7g128/7g14/7fffff7g38/7ffffffffdg11/7ffffffffdffffffff7g11/7g20/5ff5ffdg32/7g14/dffd",
  "ff7ff7fffffdg17/7g23/dffffffff7fffffbg32/7g17/7ff5ff5fffffdffffffffdg29/7ff7g68/7ff7ff",
  "fff7g71/dg47/5g50/dffdg50/dffdg17/cffdffffffffeg146/dfffffefffffbg17/eg35/dg41/"]

/-- Packed bitset 48 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask48 : Nat := sunMask% [
  "g369/7ffff2fffff37ffffbg17/efffff37fffff7g22/effffff7g46/3fbfff2f3g47/bfffffbfffbg19/3",
  "fffffbg34/6efff7fffffddfffffdffffcfefff77g29/dffff77g18/dg25/8ffc9ffffcbfffbg15/efefff",
  "ff3fdfffffffcffeffbfffbfaffdg11/cbfffffffdfffdf9g67/7f7g12/eg10/3g11/7fffffbeg10/3g34/",
  "eg22/eg30/7g11/6g11/7g53/eg130/effeg23/effffffffeg57/efcfefffffdg13/effffeffffdg19/eff",
  "fffffcg19/dfffffdg264/eff6effdf463g21/efeeg32/cfffffdeffffffffdff73fdg29/9fefbfbfefefb",
  "fffffbfdg13/dfdg53/9fff9g29/dg16/dg29/eg11/d9ffff4fffffcbg11/9g28/7ffbg38/7g11/7g22/7g",
  "48/cffffcg23/cffffff7g11/6g17/cffff5g30/7g13/ecffcffffffffdff7g32/cffefeefffeffff57fcf",
  "fcg11/dffdg34/ecffcff9fffff9ff7g14/efffffbff7fffff5fffff7ffbfffffaff7fecff4fffff5fffff",
  "dg23/7g142/75g26/dfffdfffffffdff7ffffffffdffdg10/77fffffdffdff7g17/7g20/dff5ffdff7g29/",
  "7ffdff7ffffffffdffdfffff7ffffddg50/9f3fffffbfffbffdffffdg18/5fffff7ffffffff9ff7ffdf95f",
  "fff5dffffffffdg32/7fffffeffbfffffbfff7g31/effeg12/3efff7g17/73fbfff3g27/efdg15/dfffffd",
  "dg10/bg25/deffffffff55ffffdffeffffbg30/effffffdffdg35/dg14/cffdg17/dffdfffdg151/dfffff",
  "efffefbfffffeg15/dg13/effffeffffaeffff5eg10/3fffffeeffff5fffff3g13/"]

/-- Packed bitset 49 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask49 : Nat := sunMask% [
  "g249/7g65/7ffdff5fffff7g11/7g29/7ffff3fffff37ffffbffffffeg10/efffff37fffff7g22/effffff",
  "7g46/7fffff6g12/eg41/eg11/eg53/6g10/ddfffffdffffcfffff77g29/dffff77g44/8ffcfffffcffffb",
  "ffffffeffffffffefefffff3fffffffffcfffffbfffffaffcg11/dffffffffdfffffbg290/eg130/eg30/e",
  "ffffeg57/efcg17/dfffffffffdg23/efffffffcg15/dfffffeg269/df7fffff67g22/eg33/dfcfffffdff",
  "fffffffdg35/9fffffag11/bfdg15/dg11/efffffeg35/eg32/dg17/dg17/7g23/dfffff7fffffdg41/7ff",
  "9ffdg35/7ffffffffdg19/b7ffff5fffffdg42/effffcg23/cffffff7g29/cffff5g30/7g14/8ffcffffff",
  "ff9ff7g32/cfffffaffffffff4ffcffcg11/dffdg35/cffcff9fffff9g17/efffffbff7fffff7ffffffffb",
  "fffffaff6ffcff4fffff5g14/eg14/7g260/dff5ffdffffffffdg23/7ffdg11/dffdfffff7fffffdg50/9f",
  "3fffffbfffbffdg23/7g14/9ff7ffdfb5ffff7dffffffffdg32/7fffffeffbfffffbg47/effffffff7g17/",
  "7ffag49/dfffffdg11/bg35/7fffffdg45/cffcg50/dffdg17/cffdg155/dfffffefffffbfffffeg47/dg4",
  "1/"]

/-- Packed bitset 50 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask50 : Nat := sunMask% [
  "g249/7g14/dfffdg28/5fffffff7ffffdffff777dff5f7fff57fffffff7fff5g28/7g41/7fffff7g29/7g1",
  "7/7g30/bfffff2fbg41/7fffafffff3f7fffffffffag11/7g40/6eg16/dffffffeffff7g18/dg10/dfffff",
  "7g17/cdg25/0ffcg26/eg23/3fffffaff4g11/5ffffffff5fffff8ff5g66/37g11/6g10/3g11/7fffffbeg",
  "10/bg25/3ffffffffeg53/7g11/6g49/7ffff6ffff77g22/7f7g22/7g10/76g16/eg61/eg23/efffefffff",
  "ffeg21/eg32/efffefffffdg17/de7ff75ffff7g14/efff77fffffffff76g17/dg264/6fffef65ff66g23/",
  "eeg17/6g12/dffffffffefffffeaedfff7fdff6g26/9fffbfbfffffbg21/dfdg53/9fff9g28/dcg29/cg23",
  "/dg10/dfffffdg12/dfffffbg22/7ff1ffdg89/dg25/7fffcf7g33/7f7g27/cg35/7g14/cffcfeffffffff",
  "f7g24/77g12/efffeffff57fcffcffffff6ffffceedg35/4ffcff1fff3f9ff7g20/3fff3ffff5ffffffff3",
  "fffbfaff6ff4ff4fffff5bffffdbfffffffeffeg145/7fffffffff7bfbff7g20/3fffb7g33/7bfffffbg22",
  "/7g20/5ff5ffdfff5g28/5g14/dffdff7ff7fffffdg17/7g32/1ff5ffbg21/dg10/5g14/9ff7ff5ff5ffff",
  "fdffffffffdg32/7fffffefeg10/7g43/efff367ff7f7fff67g11/7fffff3g29/d7fff5ag16/dg12/9g23/",
  "dg10/5fffffffefffffffffdg13/7g18/dffdg35/dg14/cffcg17/cffdfffffdffeg146/dfffefefffefbg",
  "17/efffcg18/effff8fffff5eg10/3g11/5fffff7g13/"]

/-- Packed bitset 51 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask51 : Nat := sunMask% [
  "fffcffffffee9fddffcfcceadfcfeg35/bb8fffae9ffdfffffdfbffffffffcfeaffffeg27/dg29/bg23/df",
  "bfdfffdg15/dfffff9f9fdfffffffbg138/effffcfffaf8eff8faeffdfcfffffffffbfbfffffceg10/bfff",
  "ffffffdfffffafffffcfeffffffeffffffffcfffffbfag20/bfffebaffeeffffefaafffeg16/eg31/bg10/",
  "efag10/efffefeg24/effeg11/eg17/cefeg14/dfffffffcg10/eceg15/eefffefeg15/ccffffdeaf8ffcf",
  "fffacafffeeeg13/cfccg14/dfffff8fff8f8ffdg10/dcbfffffffcfffdfbfag20/affffffffbg13/eg29/",
  "bfffffbbfffffeffffbg12/effbfbfffffefffffag15/ddg14/dfccffdg17/dfcg11/ddg14/dffdffdffdf",
  "ffffcffffecffdfffffffeg18/cfeffffffdfffffcffcfaffffdg16/edg19/cg11/cffddafffefbfffddfe",
  "ffeg22/cefafffffbffccg28/effeg27/dffffeffafffcffffddfffffeffffeg14/bfffeffffceefffceff",
  "efcfefdfeecg13/dfdfdg15/dfffffffdfcfffdfcfeedg13/cfffcfffefeg261/eebabfbeffffaebfffeef",
  "fffffffbfbfffffeefeg10/bg21/afbffffefaffaebafffeffbfeg17/cdfeffffaaff8fffffafabffefeg1",
  "6/ddg24/eg20/bdg10/afag12/bg130/bfffffffbfbfbg33/bfbg21/bfffffffbfffbfbfffffffffbg17/e",
  "fffffeffbffffffbfafffffefefffffffbfbfffefeg19/bfafffafafffbfffefefffffbbg10/efffefefff",
  "ffffbffffbfffcfefffeee8ffcffffffffdg29/dffdffffffbfafffbfcffdffcffcaefffebffffdbfcffeg",
  "14/bg16/acffcff9ffdffdg11/bfffffeffeffffffffdfffffdfffff8ffffebffffbcffcfafffdfbfffdg1",
  "58/cfecffcffcffdffeg16/ecdeg12/dfffffcfffcfcffdg11/cfefffdffcfffeg141/ddffffdfffffffff",
  "9fbdbg15/bfffdffddfffffffdfbdffffffff9fff9f9fff9fdfbdbfffddbfffffffdfffdfbg32/effbg26/",
  "eg18/bg28/eg20/bfffffffdffeffdfffffcdffffddfeg20/cdg10/dg23/efffffddfeffddfeffffffffeg",
  "23/efeg61/eg21/efefffeg259/"]

/-- Packed bitset 52 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask52 : Nat := sunMask% [
  "g372/afafff9fbfffdg13/bfffffeg27/bfffffefeffffffeffffffffefffffbfeg29/eeg60/bg10/eg12/",
  "efffefeg57/cg37/dg17/efffefeg25/8ffcffffbcbg19/efedg14/dfffffafffafbffdg11/cbfffffffcf",
  "ffdfbfeg73/bfffffbbg10/bg12/effbfbfffffefffffag34/eg22/eg42/effffeg11/eg36/eg61/efffff",
  "bfffffffffeg64/effeg27/dfffffffefffffffffdfffffeffffeg33/efffefffffdg17/dg25/dffffffff",
  "fdg13/cfffefffffeg387/cfffffefag23/dg57/efag213/bg11/bg38/bffffffffag23/eg19/bfffffaff",
  "fffbfffefefffffbbg14/efeg24/ecffcffffffffdg41/effffffffdffcffceefffffffffdffcffeg31/ac",
  "ffcff9fffffdg17/eg23/affffebffffbcffcfefffdfbfffdg167/cg22/eddeg12/dg11/dffdg11/dfffff",
  "dffcfffeg157/9fbg17/bffffffdg11/dg14/dfffffdffdffffddffffffffdfffffbg32/effbg45/bg49/b",
  "g19/cffffffdfeg20/cdg41/dfeffdffeffffffffeg111/eg263/"]

/-- Packed bitset 53 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask53 : Nat := sunMask% [
  "g12/9fddffffffffdfdg38/b9fffff9ffffffffdg10/dffbg276/bfbfffbfbfffdg47/bfffffdg17/dg266",
  "/dffffffff9fffffffbdg38/dfffff9fffffdffdg11/dffffffffdg28/bg86/bg150/dffffffffdfffffff",
  "fdffffffdg49/dffddg10/ddg40/dg71/dfffffdg50/dfffdg47/dfdfffdg13/dg397/bfffffbg71/bg167",
  "/bg71/bg38/bffffffbfbg45/bfffffbg16/bg24/bffffbg602/ddg14/9fbdg35/dffffffff9fffffdffff",
  "ffffdffffddffffffffdg137/bg19/ddffffdg66/dffffddg386/"]

/-- Packed bitset 54 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask54 : Nat := sunMask% [
  "g24/dfdg38/bbfffff9ffdfffffdg10/dffbg276/bfbfffbfbfffdg13/bg33/bg23/dfffffbfbg179/dg87",
  "/9ffffffffdg20/dfdg15/dfffffbfffffbffdg10/ddffffffffdfffdfbfbg29/bg77/bg236/bg41/bg75/",
  "dfffffdg50/dfffdg13/dfffdg35/dg13/dfffdg390/bg248/bg59/bg11/bg38/bffffffffbg45/bfffffb",
  "g16/bg24/bffffbg12/dg11/dg47/dfffffdg52/bffffffbg47/bfffffbffffbfffdfffffffbfffdg389/d",
  "g14/9fbg17/bfffdg14/dg14/dfffffffbdfffffdffffffffdfffffbg35/bg95/bg19/dfffffddg22/dg42",
  "/dffffddg386/"]

/-- Packed bitset 55 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask55 : Nat := sunMask% [
  "g11/e9fddffcfdcffdfdg39/8ffffe9ffdfffffdg10/dffag90/dg19/dfffffdfffdg155/af8effafaeffd",
  "fcg11/bg27/dfffffafffffeffffffffeffffffffcg169/eg35/dg18/efeg45/effaffeffffacg38/dffff",
  "f8fffffaffdg11/cffffffffcg51/eg42/effffbg12/effbfbfffffeg151/dfffffcffcfeffffdg37/eg11",
  "/cffddefffefffffddfeffeg103/afffcffffddfffffeg19/bfffffffffeffffffffefffefdffecg43/cff",
  "fdfffffdg13/cfffeg393/afffffafffffeg65/bg239/bg38/bffffffffafffffffefffffffffbg25/bfff",
  "ffafffffbfffffeffffffbg29/bg11/edg11/dg29/dg11/efffffefffffefffeeg12/eg34/bfffdffbffdg",
  "14/bg29/bfffffbffffbfffdfbfffdfbfffdg164/effefffffeg38/efffffeg14/efeffffffefffeg157/9",
  "fbdbg15/bg15/dffdffffffff9fff9f9fffbffffdffffddffffffffdfffdg34/effbg74/eg20/bg19/efff",
  "ffdffeg32/dg29/ddfeffddfeg96/eg21/efefffeg259/"]

/-- Packed bitset 56 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask56 : Nat := sunMask% [
  "fffefffffffaffffffcfceffffdfffag17/9g11/effefaeffffebg13/dfffffcffadffffeg147/7g11/5g2",
  "0/dg20/7g11/7ffdff5fffff7g11/7g23/6fffff7ffff2fffff37g16/3fffffefffff37fffff7g10/7g11/",
  "efffff76g11/6g22/6g11/6effff6g12/eg29/eg23/eg46/6ffffff7ffff7fffffddffff5dffffcfffff7g",
  "17/7g12/cffff77g11/4g22/eefffffffb8ffcfffffcg11/cffffffffcfcfffff3fffffffffcffefbaf3ff",
  "f9ffdfbffffffff5cffffffffcfffffbg19/7g11/bg17/bg17/3ffffffffbfffffag11/bg11/effbffffff",
  "ffeg141/efeg15/eg11/eg55/bfffffffffefag21/dg17/dg17/dffffeffefffdfffffdfeffffffffeffff",
  "ffdffffeg12/dfffffcfeg23/efffffeffffffefcg21/effffedg16/effffffdfffffffcffffffffefffff",
  "fcg265/dffffffffaff06ffff26g22/cffeg11/bfff6fag14/cfffffdefeg11/bg20/cffefffffbcfcfffe",
  "feg21/dfffffdg11/effffeefeffeg17/ag33/7g29/dg17/7g11/7g11/dfffff7fffffdg11/dg29/7ffbff",
  "7g14/bg20/7g11/7ffff7g11/b7ffff7ffbffbg29/66ffffffffaff6ffffe6ffff7g17/efffffb7fffffff",
  "feff6ffafafffbffffffffeffff77g14/bg14/7fffffdfffff7fe8ffcffffffffdff7g32/cffefeafffffd",
  "ff5ffcff4g11/dffcffcfeg21/4fffffffacff4ff9fffffdff7g11/7ffeffffffff7fffffffefff7ffafff",
  "ffbff7fbcff4fffff5fbfffffbg21/7g364/55g14/9f3fffffffffbffdffff97ffdg14/5fffff7ffffffff",
  "dff7ffdf95ffff5dffff9fffdffdg25/efff7fffff6ffbffffffff7g35/6fbfffffffff7fbfff7g19/abg1",
  "6/bff7ffefffffbff8g17/dg11/cfffffbffffffffeffffffffbffffffffbg11/aff9ffag23/bg11/effff",
  "ffdg29/dg23/dg22/ecg154/bdfffffeg11/eg28/bfffffabffffeg23/edffffbg18/"]

/-- Packed bitset 57 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask57 : Nat := sunMask% [
  "g249/7g65/7ffdff5g17/7g29/7ffff2fffff37g22/efffff37fffff7g10/7g11/effffff7g34/6g11/6ef",
  "fff6g12/eg53/eg53/7ffff7fffffddfffffdffffcfffff7g17/7g12/dffff77g11/7g22/efffffffff8ff",
  "cfffffcg11/cffffffffefcfffff7fffffffffcfffffbf3fff9ffdg10/5dffffffffdfffffbg19/7g47/7g",
  "14/eg179/eg15/eg11/eg130/effeg11/eg20/eg401/dg11/2effff26g22/cffeg17/eg14/cfffffdeg34/",
  "cfffffffffcfefffefeg27/dg11/efffffefeg84/dg17/7g23/dfffff7fffffdg41/7ffbg38/7g28/b7fff",
  "f7g35/efffffffffaffeffffeg23/effffff7ffffffffefffffafafffbffffffffeffff7g15/bg14/7g14/",
  "8ffcffffffffdff7g32/cffffeaffffffff5ffcff4g11/dffdg35/cffcff9fffffdg17/eg16/effffffbff",
  "fffbfffffcffcfffffdg394/7g15/bf3fffffffffbffdg23/5g14/dff7ffdfb5ffff7dffffffffdg32/7ff",
  "fffeffbg62/7g20/bg31/eg17/dg11/cfffffbffffffffeffffffffbg23/dffeg42/dg53/dg23/dg155/df",
  "ffffeg11/eg34/ebffffeg48/"]

/-- Packed bitset 58 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask58 : Nat := sunMask% [
  "g11/bg14/dfffbg34/bffffffbg19/dffbg278/bfffffbg17/bg233/ddg10/dg36/dg50/9ffdfffffdg11/",
  "dffffffffdfdg15/dfffffbfffff9ffdg10/ddffffffffdfffffbg346/bg33/dg17/dg71/dg122/dg265/d",
  "ffffffffbffffffffbg23/dg77/dffffffffbg258/bg49/bg11/bg39/bg53/bfbfffbg29/bg20/dfffffff",
  "f9g11/dg41/bffffffffdffdffdg11/dffdg34/bdffdff9fffffdg41/bfffffbffffbdffdfffffffbg393/",
  "dg14/bfbfffffffffbffdffffbfffdg14/dg14/dfffffdfbdfffffdffffffffdg175/dg11/dg47/dg387/"]

/-- Packed bitset 59 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask59 : Nat := sunMask% [
  "g26/dg36/efafffffeg14/dfffffdffbg267/6fffff7ffff2fffff37g22/efffff37g16/7g11/eg41/7g11",
  "/6effffeg12/eg29/eg23/eg53/7ffff7fffffddg10/cfffff7g17/7g12/dffff77g11/7g22/eeffffffff",
  "affefffffcg11/cffffffffcfcfffff3fffffffffcfffffbf3fff9ffdg10/5dg14/bg19/7g47/7ffffffff",
  "bg17/bg165/efeg15/eg11/eg67/bg39/dg22/effefffdg28/eg12/dg388/dffffffffbff2fffff2g23/cf",
  "feg11/bfffffag14/cfffffdg14/bg20/cffffffffbffefffffeg44/effeg54/7g29/dg41/dg11/dg41/7f",
  "fbg38/7g16/7g11/b7ffff7fffffbg29/67ffffffffafffffffe7ffff7g17/efffffb7ffffffffeff7ffaf",
  "afffbg13/7g15/bg20/dffffffff8ffcffffffffdff7g32/cffefeaffffffff5ffcff4g11/dg37/bcffcff",
  "9fffffdg17/eg16/eg12/bffffbcffcg13/bg386/7dg14/bf3fffffffffbffdffffffffdg14/dg14/dffff",
  "fdfbdffff7dffffbg36/7fffffeg11/7g35/eg17/7g43/effffffffag17/dg11/cfffffbffffffffefffff",
  "fffbffffffffbg14/9ffag23/bg48/dg23/dg178/bdfffffeg11/eg28/bfffffabg28/efffffbg18/"]

/-- Packed bitset 60 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask60 : Nat := sunMask% [
  "g363/6fffff7ffff2fffff37g22/eg12/7g22/eg41/7g11/6effff6g12/eg29/eg23/eg53/7ffff7fffffd",
  "dg10/cg36/dffff77g34/eeffffffff8ffcfffffcg11/dffffffffcfeg15/cffeffbfffffbffdg10/7cfff",
  "fffffdfffffbg19/7g62/ag177/efeg15/eg11/eg130/effeg32/eg57/eg23/eg29/dg23/dg265/dffffff",
  "ffaff26ffff26g22/cffeg32/cfffffdeg34/cfffffffffdfefffffeg21/dg80/7g29/dg53/dg41/7ffbff",
  "7g14/bg32/7g16/b7ffff7fffffbg29/efffffffffeff7ffffeg23/eg15/eff7ffafffffbg13/77g29/7ff",
  "fffdfffffffe8ffcffffffffdff7g32/cffefeaffffffff5ffcff4g11/dffdg26/4fffffffacff4ff9ffff",
  "fdff7g14/eg20/7ffbfffffbff7fbcff4fffff5g29/7g364/7dg14/9f3fffffffffbffdffffffffdg14/dg",
  "14/dfffffdfbdffff7dffffffffdg28/efff7fffff6ffbffffffff7g35/efbg15/7g49/bffeg17/dg11/cg",
  "32/bg14/9ffag23/bg11/eg348/"]

/-- Packed bitset 61 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask61 : Nat := sunMask% [
  "g126/5f7g17/7f3fffffffff7fffffffff7f7f3f5fff7f7fffffdfffdfffff1f5fffdf7f7f7fffff9f5g14",
  "9/2f6fff2f26ff1f37ff9f2fffffffff9fbfff6fefff9f77ff2f27ff4f66ff1fffff8ff7ff4faeff5ff6g1",
  "4/2f66g10/77ffffffff6ffefaff373bffffffff36g20/7f77ff2f2f3f6f66fe2fffaeeff73b6fffbf7f76",
  "2afffffffff62fff66ffffeffbbf3g24/7g16/7df7ff6de6ff77f7ffffffffeefeffffdffff5d7fffddfff",
  "77g12/efffecffffecfeg12/1f7eff0ffcffffbdffffaeg14/6f6dffff7fff5f6dff4ffeff1fffffaffdff",
  "ffffff5f7cffffffff4fffff0f6dfffffeg14/3f7ff3g12/bf3f2fffffff3ffff77f7ff33f7f333fff3f7f",
  "3ff27ffffeffff3f7fffe77fff66ffbfba7fffaf3fff3ffffff7g18/3ff7ffffbg15/3f37ff7f6g11/afff",
  "7f2effbffffffff7ffffffff7f76ffffaeff7ff7ffffefffffbfffbf3g15/df3f735f3f7fff375fffffff5",
  "f35f7eff7f3ff77734f2fffffffff4fffefeff77ffffddaff75f3ffbfdbfff65g28/efbg14/eg17/edfaff",
  "fffbffedg13/efffdffffeffafffcffffecfefffeffffecffffeefafffffbffffffefeefeg14/eecffffff",
  "f7ffff76f6f5e7f777fff677fef66fe7fffffefff56ffefdf7f7766ffffff6ff7ffffe65ffffff6g132/7f",
  "f6ff3ff6033ff7ff9ff64fffffff1ff7ffffef02ffffff3fff3fffefffffff9fbff7b3dfee9affffffffef",
  "ee7ff62fffffffffe6f6fffff3ffffffffe6f2ff26f35f373b9faeafffffff9f3ff77f6766ffffff1f373g",
  "11/af9ffffadfafbfdffeeaffaeaadff62f1f66g20/1fffff9fefaf3f7fbfbf6f8g13/7ff5df5f779fbf67",
  "bf7g23/5fffefffedcfffffff1f659ffff5g16/effeffff03ffffffff6eafffffffff7fffff6f02g14/eef",
  "6ffffcfffffffffeec6ff7e6eg10/8fffef3ffffef2g12/1ff7ff1ff5g10/bfffffffff1f7ffffffdff5f7",
  "7ff1fffffff37ffffffff9ff5g16/bfffffffff9ffdfffff5ffff3g11/6ef3fff6f7ff7ffffffeg10/bdff",
  "ff6ff3ff77g10/26g16/ecf7ff75fbfffffffff6ffffe5ffffa4f3ff37ffffffffeffff6cff467ffffffff",
  "f7g13/7ffffffdff777dff5ffffffffcfffeffff57fcffceefff46ffffceecffeffcff57ffffff7g12/0ff",
  "ef24f74579fbdbf9f779fffffff3ff7f7ef773f3f77fb1f353fffffff0ffffebff7b34fb4925ff533ffbd9",
  "f6ff6ff4f74ffffbff3ff77f7g126/7f7ff7ffffffff37bfbfbeg14/6f67e63f77b7ffffff6f26ffeffffe",
  "effffefffea67f76a6ffbfbfeffeaf3f7fbffffefebf37g20/5f75ffdff77fffffffdffdff6f655fff77f7",
  "ffefff4fe7ff5fffdfcffdfe7ff7f7dffdfefffffeffffff4f65ffffeff7g12/dg11/1f353fbfbffffffff",
  "f1f37f7ff755fffffff1f357f7ff7f71fff9f9ff5bf5ff5f7ff7df7ffffffdfff9f1f77fffff5f7g12/3ff",
  "7fbfff6bbbfffffbff63fffffff3fffffffffbag12/effefbg12/7ff7ff7ff6fffffefefff73g12/abg13/",
  "77f7ff6757fff5fbg14/35g12/9bff3fffffag13/9fffef93ff75f6fffffeffffffff65ffffa5faff3ff3g",
  "18/7f77g14/7ff7f77f7767ff77f77ff77fffffffefffffeff7f7g15/eefefffef7f767ffff7f7g246/"]

/-- Packed bitset 62 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask62 : Nat := sunMask% [
  "g381/7g29/7fffff7g47/7g30/3g41/7fefffff7fffafffff3f7fffffffffag11/7g40/7g17/dfffffff7g",
  "15/effffffdffff5d7fffdg23/cg26/0ffcfffffdfffffeg14/6g17/4ffeff3fffffag23/5fffff0ffdg25",
  "/bg12/bfffeg13/7ffff73fff33ffff7f7ffff6g10/3f7ffff7ffff7fffffbe7fffffffffbg25/3ff7g44/",
  "7fffffbffffffff7g60/77ffff7ffff75g22/7f7g22/7g17/dfffffdg66/eg23/eg11/eg21/eg41/ecg13/",
  "6fff5e7ff77g19/efff76g10/6fffffff7ffffffffedg142/7ff3ff737fffffffff77g17/77g10/7g11/bf",
  "bff7b7g41/bg11/2fff6f75ff77g35/7g11/bffffffedg14/eaedfff7f5ff6g26/9fffbfbfffffbg21/dfd",
  "g53/9fff9g29/47g28/03g17/7ffffcg12/7ffffeg11/dfffffbg22/7ff5ffdg20/dg11/7ff7g11/7g11/7",
  "g29/dg25/7fff6f7fffffffffeg19/7fff7g11/6g17/cg35/7g13/7cffceg10/7g24/77g12/efffeffff57",
  "fcffcffffff6ffffdffdg35/4ff47f9fffbf9ff7g18/3f3ffffffff57fffffff3fffffbff7ff4ff4ffffff",
  "bffffdbfffffff6ffeg11/7g133/7fffffffff7bfbffeg20/3fffb7ffffff6ff6ffeffffeeffffeg10/bff",
  "fffbg22/7g20/7ff5fffff77g10/dff6g17/6ff7ffffffffeffdff7ff7g20/6ff5g32/1ff57fbg21/5g10/",
  "57f7ff7ff3fffdf9ff5ff5ff5g14/dfffdf5ff7g23/7fbfff6ffbfffffbffe7g31/effeg14/7ff7g18/7g3",
  "4/7f7fff7g30/bbg29/bg11/eg23/bg18/7ff7g20/7fff77fff7f7fff7ffffffffefffffeff7g18/eg265/"]

/-- Packed bitset 63 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask63 : Nat := sunMask% [
  "g174/dg11/dfffdfffff9g17/9fdg151/efffafaeffbfbfffdfeg11/bfffffeg21/dfffff8fffffffeefff",
  "ffeg281/eff8ffcffffbdfffffeg14/efedg14/dfffff9fffffag23/cfffffdg28/bg16/eg42/effffbg11",
  "/eeffbfbeffffeg63/eg42/effffeg39/dfffffdfffffffffdg13/eg23/efffeg10/dfeg10/dffffedg63/",
  "effefffffffffdg13/eg11/afffffffffdfffffeg19/bffffffffeeg16/eecg13/efefdg25/efffdfffeg1",
  "5/efffffffffdg142/efffffeg11/eg53/efeffffffffefeeg32/eefaffbeffffbfbbffeeffffffffbfbff",
  "fffeffeg10/bg11/bfbfffffffeffffffefaffbebefffeg32/9fefffbfffffffeg18/dg56/dg44/eg18/dg",
  "23/dg16/eeg11/eg111/bg35/effbg26/bfffffeg35/eg50/edffdg38/dffdffffffffeffffffffdffcffc",
  "fefffeeffffdffeffeg31/acffcff9fbdbfdg11/bfffffeg11/dffdffffffff8ffffebfffbffffcfaffffb",
  "bffbd9g172/eg16/effeg18/efffffeg14/eeeffffffefffeg40/dg50/eg65/9fbfbg15/bfffffffdfffff",
  "ffdg11/9fff9f9fffbg19/dfffdfdg32/effbg74/eg20/bg19/eg65/effffffffefffffeg96/eg21/efeff",
  "feg259/"]

/-- Packed bitset 64 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask64 : Nat := sunMask% [
  "g374/2fffff37g22/eg11/27g22/effffffeg16/6g29/3f3fffffffff7g31/3g17/3g11/ag11/3fff6g36/",
  "7g17/dffffedg24/dg10/dffff77g16/eg27/0ffcffffbdg20/efedg14/4ffeff1fffffaffdg10/7cfffff",
  "fff5fffff1f6g73/3ffffff2g10/3g11/7fffbfbeg10/bg25/7ff7g28/eg15/7g14/7g11/6g11/7g48/dg1",
  "0/dg43/afffffbffffdfffffdg63/effeg23/effffffffeffeg20/eg26/eg16/dg13/efefdeffffffff677",
  "fffffff7fffffefff7fffefffffff6g17/dg264/2ff26ffdf373g21/effeffffffff3f3g21/effffffefbf",
  "faebedff73f5f6g27/9fefbfbf7fffff7g19/dfffffffff6fff7g41/1f6f9g29/9g29/dg16/effffffcg16",
  "/eeg11/9fffffbg22/7ffbff7g47/7g28/bg38/7fff7g28/eg18/7g16/edf7ff75g11/7g17/7g13/6cffcg",
  "11/7g38/cffffffff57fcffcfefffffffffdffdg34/24f74ff9fffffdf77g14/eg13/75ffffffff1fffffb",
  "ff7fb4ff4f2fff5fbfffdffffffff7f7g12/7f7g140/77g22/effeg12/7ff6ffefffffeg13/77g14/7f7g1",
  "2/7g23/5g17/dg20/7ff7g11/dff7ff7fffffdg14/7f7g33/9f3d7g22/ddfffffffff357f7ff7f7ffffff9",
  "fffff5ff5ffff7dffffffffdfffdf1f7g24/7fffff6ffbg28/eg12/effefbg12/7ff7g18/3g28/7f7ffe7d",
  "ffff5g17/dg16/7g19/dfffffffff75fffffffeffffffffeg14/7g21/7g35/77g13/eff7g18/eg265/"]

/-- Packed bitset 65 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask65 : Nat := sunMask% [
  "g126/dg19/7f7g25/5fff7f7fffffdfffdfffff9f7fffffff7f7fffffbf5g149/efefffffa6ffffb7ffdfa",
  "fffffffffdfbfff6feg11/efff6fe6ffdfffffcg29/7ff7g11/7g143/7g17/dffff7df7g14/eefefffffff",
  "ff5g10/7g18/dffffeefeg12/1ffeff2ffeffffbdfffffeg14/6ffdg14/4ffeff1fffffag23/5fffff5f7d",
  "g20/3f7ffbg12/bfbfag13/7ffff7g17/e7ffffeffff3f7ffff7ffff77ffffbg37/3ff7g20/bfffffff7g1",
  "1/efff7f6effbffffffff7g10/7fffffffff7g51/dg65/dfffffdg147/eefeg14/eecg15/6f5g29/5effff",
  "ffff7f67g16/dffffffeg132/7ff6ff3ff603bff7fffffeg18/12ffffff3fff3fffefffffff9fbff7bffff",
  "ffbffffffffefff7fff7g18/bffffffffe6f2ff76f3df7f7f9feebfffffff9g33/bf9ffffeg11/bfffebfd",
  "fff7f5f77g20/9fffffbfffbfbf7fbfff7g27/bf77bf7g41/5ff5g22/efffffff03g26/6f12g14/eff6fff",
  "fdg12/7ff7f6g11/dg12/ag12/5ff7ff7g23/dffffffffdffffffff5fffffff77ffffffffdffdg26/dffdg",
  "10/3g11/6ff3fff7f7ff7g17/bdffffeffbg14/27g22/7g18/7ffffbffbffb7g14/eff66g49/effffffff5",
  "7g11/6ffffdffffffffdff5g20/0fffff6ff65f9fbdbf9ff79fffffffbfffffff7f3fffffff1f75fffffff",
  "f1fffffbff7ff7fffffffff3ffffd9fffffff5f7dffffbfffff77g128/7f7ff7g30/6f6ff6g12/7f6fffef",
  "ffffeffffeffffffff7ff7g23/eff7g24/dfffff7g11/dff6f65g10/efff6fe7ffffffffefffff7ff7f7g2",
  "0/77ffffeg15/dg11/df757fbfbfffffffff9fbfffff755fffffff3f757f7ff7ff1fff9f9ffdbfffffffff",
  "7ff7ffffffdfffdf5f77g20/3ff7fffff6ffbg41/effeg29/effffff7g33/6777fff7g34/7fffffeg23/7f",
  "f7g20/effeff7g23/77g20/7f7777ffffff7g11/efffffeff7g17/eefffffff7f77g254/"]

/-- Packed bitset 66 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask66 : Nat := sunMask% [
  "f9f9f9f9f1f1f1f3f1fff1fff1f3fffff1fffffffff1f1f1f5f5f5f7f1f1f1f9f5f1f9fbf3f3f7f3fff1fd",
  "fff1fffffff3fffbf5f5fffff1f1fff1f1f8aaf8f9eaf8g13/46644ff225ff22244f13351f13353f26f40f",
  "ffffff8abecf12254f32f40f82f4fffa24fff3b5fffffffff62c0f062f0fcecfcfd65fffd6644fffffff66",
  "f44ff764ff4f4c4ff6444f57555f6644ff4e444f4ff6cf56644ff6f64fe6f55fff44ff66c6cf46464ff77f",
  "7ff64f4f8aaffffecf8f2226af1315ff1a34cff204fffa84cf02f48ff7159f26fc8f0204ef02068f1224cf",
  "23f6af82f4bff2f4g20/030f8f9f9f9f9f1f1f17351fffffff133f5ff715fff3d55fffffffdfdddf37153f",
  "93157f9f9f9f13f55f73f51fd3f51ff335ff33959f5f555ff71d1f131fff8a8fff9f8fff0f2fff131fff8a",
  "affffa8fff020fff57g10/660ffff20fff820fff122fff33ffff92ffffff0fff228fff4e4ffff20fffff8f",
  "ffae8fbf9f0f9f66afbf1f1fff062ffff6ffff064fdf460f9f971f9f262fbf464fdf170f9f166fdf26ffdf",
  "86ff9ff62fff2e8f9f464fdfffffff060f9ffecfeff60f2fe6242f3315fffffffff2f4ff22446fbf553f77",
  "557fffffff2304ff2a0faf72256f22f42fa2ff3fffffff2284affffffff31d3fea8faffbbfbfff2ffff226",
  "6ffb35fffa2c6ff224fff6f46fff646ff7757ff62c2ffaaefff326aff76c6ff2f46ff2f63ff224fffaacag",
  "14/22f2fdfdfcfd65f4f5675ff5755ff56754ff674ffffffffdedcff57555f77544f57554f7676ff56744f",
  "76f44fd6f45ff654ff76f6effffffff65c5f575f4g121/9f9fdf9e8fcf16244f9f15ff16244fff9fff1604",
  "4f9604ff17155f36044f17044ff606cf16246f36f54f96f47ff614ffbe8fcffffffff60c4f162f4ffbbf9f",
  "ff6ffffa640ffbb5fffafdcffa24fffaf44ffaac8ffb351ffffffffa244ffa26cffa2f4ffaf40ffafffffe",
  "64ffffa4afff755ffa2c0ffaaf0ffbff8ff62f0ff2240ff33ffffaaccff664fffffffffa240ff3f51ff6a6",
  "2ffffffff3268ff2244ffafd8ffaff9ff664fff2a48ffffffffa2c0ff7ef4faeefafbeefaf2e263f3f37ff",
  "aeaeeff626ffefaeef26262f37373fe62e2f36276f3737bf36366f27f62fa6f63ff726ff26a7bf66666fff",
  "ffff262f2f9fdfffff9f9fbbfd9f1f3dff133d5ffb9dff1f1d5f13fd1f331d1f371f1f1f1d5ff33fbf1f3d",
  "5f33fd1f93fd1ff31dff339d9f5f5d5ff31f1f9b9f9f9e9f8f96ff2f96240f1755ff163f6ff715ff56044f",
  "16f40f1715ff360f0f5fc44ff6069f5664ff36f40fd6f59ff604ff36848f5e44fff70c0fffffff9f9f9f97",
  "0f8f33ffbfffffff03fccff32cff474ccf8b8c8f131f9f27feaf030ccf030e9f1ffceg14/30cfffffffff7",
  "4ccff34caf030f8f8a8f8f962f8f022f0f57d5ff0aa44ff204ff0a064f02041f13151f264f0f020c4f0206",
  "8f33f55f22f4ffc6f45fff04ff22948f6666eff20c1f222f2fcacf8f965fff4264af575fff0264cff244ff",
  "0254df02448f13559f264f8fcfcdcf23c68f1264cf22f5cfaafefffafefff2d48f464ccff35f9f424f8fff",
  "8fcff62f4f42254fdb9dff4a25fff20dff4207ff42f54f53175f660f4f4a0f4fca8fcf52254f62f5cfcfff",
  "5ff205ff6aa7ef46454fffffff428f6f9b8f8fdecfcf93371f1717ffaaaeeff207ff024e4fffffff13171f",
  "66464f02066f02068f9a264faaff8f82ff9ff207ff2286cffffffff60eff024f0fffffff97ff9fffffff9f",
  "f5ffc2f44ffafcffffffff82f40f93f55fa6f40f82f5ff83f68f92ff4faafcffa2ff3ffff4ffa2f48fc6f4",
  "4ff2fc0f83ff0feeffffd6ff5f56f45f5ff5ff57fd5ff6f6ff4ef4ff56f45fffffffe6f4df6ef67fffffff",
  "56f47ff6f45fc6f45ffff4ff67f5ff4ff45ff6fc7f4fff5g121/aaafbfb6ff3f22263f3337fffffffffa2f",
  "ff2266ff66667f33773f26a6ff222e7f332fbfbaaeffffffffaafebfff27ff66e6fffffffffeeeff222f3g",
  "13/76644f3395ff66644ff2f4ff22044fffffff33551f26272f33f55fa3f68fffffffabff8fa2f4fff204g",
  "15/a1ccf360f0ffb8f8ff74ffffbaf8ff31ffff3355ff314fff3044ff3040ffb9d9fff8f8fff044ff317cf",
  "f3246ff3ff4ffff41ff38cfffba48ff7444ff31c0ff30fff8fffafdfff4f0ff50f9ff5ff0ff44fffffff0f",
  "f44f0ff40f5ff57f2ff48f0ff44f1ff68f1ff44f3ff53faff63ffff4ff2ff4cf4ff44ffffc2f8fff0g120/"]

/-- Packed bitset 67 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask67 : Nat := sunMask% [
  "f9f9f9f9f1f1f1f3f1fff1fff1f3fffff1fffffffff1f1f1f5f5f5f3f1f1f1f1f5f1f1f9f3f3f7f3fff1f9",
  "fff1fffffff3fffbf5f5fffff1f1fff1f1f8aaf8f9eaf8g13/46644ff224ff02244f13351f13351f26f40f",
  "ffffff8aae8f12244f22f40f82f4fff224fff3b5fffffffff22c0f022f0fcecfcfd64fff46644fffffff46",
  "f44ff644ff4f444ff6444f57555f6644ff46444f4ff6cf56644ff6f44fc6f55fff44ff66c4cf46444ff77f",
  "7ff64f4f8a8ffffe8f8f2226af1315ff0224cff204fff204cf02f48ff3159f26f48f0204cf02068f1224cf",
  "22f48f82f49ff2f4g20/020f8f9b9f9f9f1f1f13351fffffff133f5ff315fff3155fffffffdfdddf37151f",
  "13155f9b9f9f13f55f33f51f93f51ff315ff33959f5f555ff31d1f131fff8a8fff9f0fff0f2fff131fff8a",
  "affffa8fff020fff57g10/260ffff20fff020fff122fff33ffff82ffffff0fff228fff464ffff20fffff8f",
  "ff8e8f9f9f0f9f262fbf171fff062ffff6ffff060fdf060f9f171f9f262fbf464fdf060f9f162fdf26ff9f",
  "86ff9ff62fff268f9f464fdfffffff060f9ffecfeff60f2f22242f3315fffffffff2f4ff22046f3f153f77",
  "557fffffff2204ff220faf32246f22f42fa2ff3fffffff2284affffffff31d3faa8faffbbfbfff2ffff224",
  "2ff335fff2246ff224fff6f46fff646ff7757ff6242ffaaefff226aff6646ff2f42ff2f43ff224fffaacag",
  "14/22f2fdedfcfd65f4f5674ff5755ff56744ff654ffffffffdedcff57555f76544f56544f7676ff56744f",
  "76f44fd6f45ff654ff76f6effffffff65c5f565f4g121/9f9fdf9e8fcf16244f1f15ff16244fff9dff1604",
  "4f1604ff17155f36044f16044ff606cf16244f36f54f96f45ff604ffbe8fcffffffff60c4f160f4ffbbf9f",
  "ff6ffffa240ffb35fffafccffa24fffaf44ffaac8ffb351ffffffffa244ffa268ffa2f4ffaf40ffafffffe",
  "64ffffa48fff755ffa2c0ffa2f0ffaff8ff62f0ff2240ff33ffffaaccff664fffffffff2240ff3f51ff624",
  "0ffffffff2268ff2244ffafd8ffaff9ff664fff2a48ffffffff22c0ff66f4faeafafbeafaf26263f3f37ff",
  "aeaeeff626ffaeaeef26262f37373f26262f26266f3737bf36266f26f62fa6f63ff626ff26a7bf66666fff",
  "ffff262f2f9b9fffff9f9f9bfd9f1f1dff133d5ffb9dff1f1d5f13fd1f131d1f371d1f1f1d5ff33fbf1f3d",
  "5f33fd1f93fd1ff31dff339d9f5f5d5ff31f1f9b9f9f9e8f8f96ff0f16240f1715ff162f4ff715ff16044f",
  "16f40f1715ff360f0f5f444ff6069f5664ff36f40f96f51ff604ff36848f5644fff60c0fffffff9b9f9f97",
  "0f8f33ffbfffffff03fccff30cff474ccf8b8c8f131f9f27feaf030ccf030e9f1ffccg14/30cfffffffff7",
  "4ccff30c8f030f8f8a8f8f960f0f022f0f5755ff02244ff204ff02044f02041f13151f260f0f02044f0206",
  "8f13f55f22f4ffc6f45fff04ff22848f66666ff20c1f222f2f8acf8f964fff02648f575fff0264cff244ff",
  "0244df02448f13559f264f8f8fcccf02468f1264cf22f58faafefffafefff2c48f4644cff35d9f024f8fff",
  "8fcfd60f4f42254fdb9dff4225fff205ff4205ff42f54f53155f660f4f420f4fca8fcf52254f62f54fcfff",
  "5ff205ff62a7ef46454fffffff420f4f8a8f8fdecfcf13371f1317ffaaaeeff206ff02064fffffff13171f",
  "66464f02064f02068f12264faaff8f82ff1ff207ff22868ffffffff20eff020f0fffffff97ff1fffffff9f",
  "f5ff82f44ff2f4ffffffff82f40f93f51fa6f40f82f4ff82f68f92ff4faafcffa2ff3ffff4ffa2f48fc6f4",
  "4ff2fc0f82ff0feeffffd6ff5f46f45f5ff5ff57f55ff6f6ff46f4ff46f45fffffff66f45f66f67fffffff",
  "56f45ff6f45fc6f45ffff4ff66f5ff4ff45ff6fc5f4fff5g121/aaafbfb6ff3f22263f3337fffffffff22f",
  "ff22267f66667f33373f2626ff22267f222fbfbaaeffffffffaafebfff27ff66e6fffffffffeeeff222f3g",
  "13/66644f3315ff66644ff2f4ff22044fffffff33151f26262f33f55f22f68fffffffaaff8fa2f4fff204g",
  "15/20c0f220f0ffb8f8ff74ffffbaf8ff31ffff3355ff304fff3044ff3040ffb9d9fff8f8fff044ff3068f",
  "f3244ff3ff0ffff41ff304fff3848ff7444ff30c0ff30fff8fff8fdfff4f0ff40f1ff5ff0ff44fffffff0f",
  "f44f0ff40f5ff55f2ff40f0ff44f0ff68f1ff44f3ff51faff63ffff4ff2ff48f4ff44ffffc0f0fff0g120/"]

/-- Packed bitset 68 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask68 : Nat := sunMask% [
  "g241/eeffefdg29/cf4f4fff5fdfffffffeeffffffff4f6fffcffeffcfffff5feeff5fffffff7fdfffffff",
  "5g11/dffeffffffdfbfefefbfffffff3bf6fffffffffacfdf0aff8fff579f26feffffffff5fff9ff2ffcf3",
  "fffbfc2feg26/03ffffbfffffbfff3fffffbfffffff33g11/3g16/77f7fff3ff7fffffbff3ff7f77ff3ff7",
  "f77fffffffb3f7ffffff7g13/9a9fff9f9fffffeffffbbg15/9affff5g11/7ffffff24fffdffffff2fffff",
  "7ffffb7g35/effffff5fffffeg10/7g11/75fffff4ffff75g10/64g10/7g24/eg16/7fffffeffeff75f7g2",
  "7/4f6fff77fff757g10/cg10/76f6g11/7g26/efffffbbfffff7fffffafeffbfffffbg11/6ffeffffffff7",
  "7g10/aefffffffbff77g22/bg17/affbfffdfcg20/7g19/effff575ff7f6fff7df4ffffffff7ff5fffffff",
  "f7ff5g22/edff7ff5g135/eeefffffff3ff6ffffffff362f4fbe66fffffffff6f6ffff7f5ffffffffeafff",
  "37ff5g13/beag10/eeecf36g18/eeg45/efffffffeg15/eg12/eeg15/efffffbffdg11/affffffffbg17/a",
  "ffaff7ffdffeg14/9ffaffcfffff9ffaff9ffffffff2g17/7ffdfbfffffffffbfefbebfffbg15/efafefff",
  "ffff377f3ffffffff76f6ffffffff7ff6fbfff3fe7f77fffffffffag15/67ff3g21/bfff33g16/1bffff77",
  "ffffb7g18/3fff3fffffbg12/7dg11/bffffbg124/9fbfdfdfffffffffbfffffffbg11/cfefef8fefcfbff",
  "fdfafffffffefcfcfff9fffffeg29/dfffefff8fff9fceffff973fffefefffffffff6ff6ffffffff1f3f5f",
  "2a66ff57775f77fffff26f5f5fffdff3ffdf7fffffc6fe5fffffff22b6fff7f7fffbbfdf6effffcedfcfd7",
  "g16/2bf6fffffffff35fdfffffff1ff79f26g10/6ffefff77fdf37ffdfaafeg15/7ffdffbff9f42ff9g15/",
  "ag10/bf7g10/affffaf7fff7f7fff6fffffaeg11/2ffff7g17/af7fff7g11/bffff9bffffdfdfffffbfbff",
  "fbfffbbg10/135f7g13/77f7fff35f7ffffffffb3fffbfffff93g10/339g11/bg15/97ffbg13/eff6g14/8",
  "afe8f9ff75faefeffffffffcfff8fffff4fbffffff2ff3fffffffaag11/afe8g13/dfff7g13/77g10/dfff",
  "fffefeffffffffeefeg15/6ff7ff7ff5fcff65fffffff67f7ffffff5fffffff4fff5g122/bffffb7ff3fff",
  "bg21/33g16/37fffff3ff7ffffffffbbfffffffffbbg10/77g16/77g28/effeffffffffaag16/affffffbf",
  "ffffffebfffffffbfffbfaag23/abfffbeffffff9fcg14/bbg16/3ffcfff66afffdf9fffffffff5g10/32f",
  "ffffffdffff6bfffffffffeffffff7dfffbefff3ffff8fffefdfffffefffag19/efffefbfffefffff7faff",
  "effffff7ffffe8fffff5fffff3ffffe3fffffffbg14/eefffff5g120/"]

/-- Packed bitset 69 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask69 : Nat := sunMask% [
  "g247/dg59/7g29/7g35/eg11/3g17/0ag22/5ffffff3ffff3fffffcg29/d7g10/bg17/b3g35/7g11/bg11/",
  "7g10/b3g58/bfffff5g18/6g11/6g71/7g23/7g11/7g11/7g41/7g53/7g23/7g41/eg23/bg17/6g11/7g11",
  "/eg11/7g23/bg17/eg77/7g11/7g178/7g11/77g40/3g17/bg18/7g65/eg23/eg29/eg47/bg29/bg23/3g5",
  "8/eg11/bg12/7g11/7ffffbfffffeg59/33g16/1bfffff7g28/3g197/dfffff9fffffbg77/9g17/7g11/1f",
  "ffff2affffd7g11/6ffff5ffffff3ffff7fffffc6g10/22fffff7fffffbffffeeg11/7g16/7g12/7g28/7f",
  "fffff7ffffbffffffbg17/7g11/7g47/afffff7g11/eg35/afffff7g22/dg18/bg10/7g24/7g11/bffffbf",
  "fffff7g10/33g28/b7g34/aag22/eg11/bffffff3g10/aag11/ag34/77g47/7g22/77g148/bg29/33g23/7",
  "g11/bg10/bbg10/77g17/7g40/bbg40/bfffffbbg23/afffffeg23/bg53/3g52/dfffffeg23/efffffbg53",
  "/bg142/"]

/-- Packed bitset 70 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask70 : Nat := sunMask% [
  "g279/4f5fff5fdg23/dg11/5fffffdfffffffffdg19/dfffffffffdfffefeg22/affdf8aff9fff5fbfaeg1",
  "0/dfffdffaffdfbfffbfcbg28/9g139/eg22/eg35/6fffff7fffff7g42/dfffffeg10/7g11/75fffff4fff",
  "f75g10/7g11/7g24/eg22/eg119/bbfffff7fffffafeffbg17/6ffeffffffff77g22/77g22/bg20/bg51/7",
  "f7ffffeg18/7g11/5g22/edfffff5g135/eeeg10/effffffffb62f5ffe6g28/ebfffb7ff5g15/ag15/bg19",
  "/eeg53/eg28/eg22/bg44/bffffffffeg17/affdfffff9ffbff9ffffffff2g32/bfeffeg20/efafeg11/bg",
  "29/bfeg13/ag19/bg26/7g16/dffffff7fffff7g18/7g165/dfbfffdfffffffffbg19/dfefef9fefdfbg65",
  "/9fff9fffffff97ffffeg14/effffffff9fffffaaffffd7fffff7fffff3ffffdffffff3g10/c7fefffffff",
  "fa2fffff7fffffbg47/37fffffffffbfffbfb7g17/77fffb7ffffbbg17/7fffffbg24/ag23/affffafffff",
  "7fffff6g18/3g22/afffff7g16/dbffffffdg11/bg15/9f5g16/7fffff3g11/b3fffbfffff97g10/b39g27",
  "/b7g19/eg14/aag10/aefeffffffffefffefffffffbffffff3ff7fffffffaag11/bg16/dfff7g14/7g10/d",
  "ffffffeg10/eeg23/7ff5ffffe5ffffffff7g16/dfff5g127/b7g28/b3g16/b7fffff7g11/bbfffffffffb",
  "bg11/7g49/effffffffbbg23/bg16/bfffbfabg23/bg12/bg16/bbg23/efbfffdg22/33fffffffdffffebg",
  "21/beffffffffefffffdfffffffffbg19/efffefbg11/effeg11/ecfffff5fffff3ffffe3g22/eefffff5g",
  "120/"]

/-- Packed bitset 71 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask71 : Nat := sunMask% [
  "g247/dg33/4fffffdg19/7fffcfffffcfffff7fffff5fffffff7g35/eg29/0ag22/5ffffff3ffff3fffffc",
  "2g28/83g10/bfffbg14/7g31/7fff3ffffffffbff3ff7f7fff3ff7f77fffffffb3f7g57/effff5g30/6g11",
  "/7g59/7g23/7g11/7g11/7g41/7g11/7ff7g29/6ffff7fff7f7g21/7ff6g11/7g26/eg20/effbg17/6ffef",
  "fffffff7g20/bff7g23/bg17/affbg52/75ffff6g18/7g11/5g22/edfffffdg136/eeg10/6ffffffff36ff",
  "6ffef6g11/6g15/effffbfff7g13/bg12/efecfb6g19/eg53/eg15/eg13/eg15/eg20/ag26/bffag23/bff",
  "bffffffffbg14/bg20/dg11/bffffebg19/efffefffffff77ff3ffffffff7g11/7ff6fffffffeff77g29/b",
  "g26/7g16/1bg71/bg130/dfffffffffbg19/dfffff9fffdfbg65/9fff9fffffff97g28/1fff5f2affff5ff",
  "f5ffffffff3ffff5fffdff3ffdfffffffc6g10/22g11/bffdfeeg10/d7g19/7fffffffff7ffdfffffff5ff",
  "7dg20/7ffdg26/7ffffffffdg34/7g15/af7fff7f7g45/afffff7g22/dfffffffffbg19/13g23/3g11/bff",
  "ffbfffff97g10/33g29/7g34/aafefffff77g13/efffefffff6fbffffff3ff7fffffffaag11/afeeg17/7g",
  "14/7g17/efeg27/6ff7fffff7feff65fffffff77f7g18/5g127/bfff3g25/33g23/3g11/bg10/bbg10/77g",
  "17/7g40/bbg23/bg16/bfffffaag23/affffbeg23/bg17/3ffcffff7bfffff9g20/3g14/bg16/7fffffeff",
  "fbg10/dfffffefffag19/efffefbfffeg10/eg12/8fffff5fffff3ffffe3g29/7g120/"]

/-- Packed bitset 72 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask72 : Nat := sunMask% [
  "g242/eg36/6fffff7g28/eg11/eg35/effffffdfffefeg22/affff8affffff5fffag11/dffffffbffffbff",
  "fffcag28/dg30/7g47/7fffff7fffff7g10/b3g143/effffffdfffffeg10/7g11/75fffff5ffff75g10/7g",
  "11/7g24/eg22/eg119/bbg11/affffbg17/6g11/77g22/77g22/bg276/eg22/76fffbf7g29/bfffbg17/bf",
  "ag35/eg70/eg12/eg22/bg41/bfffff7g23/bg11/bg11/7g42/bg15/efafffffffffbg29/bfffffeg13/ag",
  "15/eg30/7g16/9bfffff7ffffbg19/3g22/7dg11/bg129/dfbg33/cfffff9fffffbfffffeg11/eg47/eg11",
  "/9fffffeg23/9fffffaaffffd7g11/7ffffdffffff3g10/c6g10/a2fffff7g10/eg139/ag23/affffeffff",
  "f7g24/3g22/afffff7g16/dbffffffdg27/9f5g22/7g11/b7fffbfffff97g10/b3dg27/97g34/8ag10/ag1",
  "1/cg11/bffffff2g10/aag11/bg16/dg18/7g10/dffffffeg35/7ffffeg12/7g16/cg126/bffffbg29/b3g",
  "16/bffffff7g11/bg10/bbg11/7g58/aag40/bfffffbbg23/ag12/bg17/bg29/dg23/7g35/bfffffffffef",
  "ffffdg29/efffffbg53/bg142/"]

/-- Packed bitset 73 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask73 : Nat := sunMask% [
  "g21/dfffffbg29/bfdfffffffbfffbfffbfffbg31/9f9fffdfffffffffbfafeg16/eeffaffffaaacef9bbg",
  "12/ddfffffff8ffecg11/ef9bg11/bfdg10/aceg14/effffffeg10/efcdffffdffffeccffeeg28/efcffff",
  "ffefffffdg27/efeffffffffeefefaaag10/ebfcffaaffffacfcf8ag10/bg11/8fff8ffabfdfafffbf8bg2",
  "8/dfcg129/bfffffbfag16/bbfffbaag22/bbg10/affffbfffffbbg10/bbg11/aefffffefffffffffbfaff",
  "ffeafffdfdfffffaffffeffff8ecfffce8g17/dfffbffffffeffffafffffcg11/afeg15/dfcg13/bffeffb",
  "g14/afeffaafcffbg23/affffffefdffeeg16/abfcbffffffffbffbg15/effffeaeg11/eg16/eg11/bg13/",
  "affffffffeffeg14/efeag15/efeg11/eg22/cg10/dg12/ddfffffdffffefffffeffffffefffffdg21/dfd",
  "fffffcg128/eeffffeeeffdfdffffeecdffffffffecfdfdedg19/dffffffffefcfffeg18/cfdffffffffec",
  "cdfdfeg17/eeg11/dfffeacfffffffffaag28/afffffefffffbg12/ecfffffdfffbbfffffeg129/beefafb",
  "fbfbffffffffeafeffeffffefafeffeag11/bg13/bfffffffafffafafffbfffffffaeefbg15/efeg29/dff",
  "fffffdfdfdg21/dfdg11/dg21/dg11/dfdfffdg131/efeffbffbg10/ccffbaeffffcdcfff8g24/eg35/dff",
  "fbdfffffcfcfffffffbfffffeeffffdffffffffcffffffff9bffffaag10/bfffffbfffff8ffefffbfdffff",
  "ffffdffdffffffffaafcfffffffffbg16/befffffaeebg19/aaffffaaefffffffffbg11/afffaffafeffaf",
  "ffefabg23/bg18/efefefefffdfdfffffedffffefffdfcg19/dfffffffcfffcffffddfffffefcfffdfffff",
  "ffffefefdffdg10/efeg13/bbffbfffdfffffbffffbbfff9bdfdg19/bbdfff9fff9ffbbfdfbfffbf9fff9f",
  "ffffffbbdfdg13/dg11/bg18/efeeffafeffffffff8ag14/dfbbffffcfffdffeffdfaeffffabg10/aafecf",
  "dffffffbffdg20/eg22/dffffffeg14/dg43/dffffffeg276/efeg49/efffefeg27/eg20/bag11/bfffffb",
  "efffbbefffbag17/bg10/bbeg22/eg10/bbeffffeg242/"]

/-- Packed bitset 74 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask74 : Nat := sunMask% [
  "g284/eeg28/effffffffefffffdg27/efeg13/ebeg22/adfdf8ag10/bg11/cfffcffaffdfafffbfdbg28/d",
  "feg137/eg22/eg35/eg36/efffffefffffffffbfffffffefffffdg15/9fdfffcfcg28/effffefffffdg11/",
  "efeg15/dfeg40/eg37/dfffeg19/eg34/ag67/eg17/bg15/efeg58/ddfffffdg10/effffffefffffdg21/d",
  "fdfffffcg255/eeg63/efffffbg13/efffffffffbffffffeg133/bfffffbg19/efffeg37/afffefbg15/bg",
  "17/eg99/dg11/dg145/bg21/efcfffag71/efcfffffffbfffffeg14/cffffffff9fffffaag22/cffefffbf",
  "dffffffffdffdffffffffaafefffffffffbg23/beebg20/ag16/bg18/bffffafffefbbg23/bg24/eg12/dg",
  "10/cg19/dg11/cffffddg11/dfffffffffefeg15/efeg14/bffffffdg15/9fdg22/bg11/bbfffbfffffbg1",
  "1/bbg16/dg11/bg20/eg14/aag22/eg11/aefffffbg10/aafeeffffffffbg46/dffffffeg14/dg43/dg335",
  "/eg54/bag22/bfeffffag28/bfeg34/beffffeg242/"]

/-- Packed bitset 75 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask75 : Nat := sunMask% [
  "g127/bfbg33/9bbg12/dffffffff9g17/9g12/bg12/bdg159/bfffffbdfff9g11/bg11/9ffffffbffffbff",
  "fffbbg280/bg29/dfdfffdfdg33/bfffffdg11/bg33/bg20/bfffffbffffbg53/bbffbffffffffbffbg160",
  "/dg76/dg292/bg29/bg35/bg136/bfffbg67/bfffffffffbfffffffbfffbg57/dg71/dg167/dfffffdg65/",
  "dg276/dffffffffdfdg27/dffffffffdffffffffdg17/dffdg45/bbfff9bdg22/bffff9ffffffbbfffbfff",
  "ffbg12/bg244/dg415/bffffbbg28/bg35/bbg248/"]

/-- Packed bitset 76 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask76 : Nat := sunMask% [
  "g67/bfffffffbfffbg31/bg15/bfbg18/effffffffaabfff9bbg21/8ffeg14/9bg11/bg12/bcg153/eg11/",
  "acfffceg10/bg11/8ffffffaffffafffffcbg280/bfag11/dg15/cecfffce8g21/bffffffeffffafffffcg",
  "11/eg33/bg25/aafeffbg23/effffffeffffeeg16/abfebffffffffbffbg15/eg47/bg40/efeg30/eg58/e",
  "fffffeffffffefffffdg21/dfdg320/afffffeg19/cfffffdfffbbg135/beffag14/eg10/efffeg37/afff",
  "efafffbg11/bg129/dg137/eg29/cfffffcg65/dg27/dffffffffdffffffffdbfffffbg22/dffffffbfdff",
  "ffffffdffdfffffffffbfdfffffffffbg17/eg28/eeg28/effffffefeffefffefeg45/efffffffffdfffff",
  "fdg10/cg19/dg11/cffffdg12/dg11/effffdg34/dg15/9bdfdg19/bbffff9fff9ffbbfffbfffbf9fffdff",
  "ffffffbg28/bg20/eg14/bg17/bfffffeg11/efffffeg11/effeeg55/dffffffeg58/dffffffeg328/efff",
  "efeg27/eg45/beffffeg17/bg10/bbeg33/bbeg247/"]

/-- Packed bitset 77 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask77 : Nat := sunMask% [
  "g127/bfbg48/dffffffffdg17/9bg11/bg12/bdg140/bfbg22/bffff9g11/bg11/dffffffbbfffbfffbfdb",
  "g28/dfdg249/bg13/dg15/dfdfffdfdg33/bfffffdg29/dfdg78/dg58/bg149/dg65/dg276/dg45/bg35/b",
  "g136/bfffbfbfffbg61/bfffbg17/bg57/dg59/dg11/dg156/dg119/dffffffffdg29/dffffffffdffffff",
  "ffdffdfffffffffbg11/bg157/dg10/dg27/dffffffffdffffffffdg17/dffdg26/bfffffffdg10/bffff9",
  "fdg22/bg11/bffffbfffffbg12/bdg15/dg11/bg35/bg41/bg11/bg59/dg65/dg391/bg22/bbfffffbg28/",
  "bg35/bbg248/"]

/-- Packed bitset 78 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask78 : Nat := sunMask% [
  "fffffffff7f5fffffffff7fff3f7g21/7f7f5f7fffff3fff7fbfffbf7f7f7f3fffffffff1fffffff3fffbg",
  "11/9g134/65g15/6efcg15/75d5f777fff666eff4f4f5f4ffecf767c4ff6ff4fe7fd5fffedff6fffdfdf5g",
  "10/66g10/ecfff6b6fffffffff1e7g10/bdfff0affffff7fff2effff3b6fff1fffff3a7fff2fffffcbffff",
  "feg22/0b6g135/7f6fff575g17/dfff57g10/7e4fffffcfffdfffff767fff77fffff7ffffffdfffffffffd",
  "f5ffffecfffffefffffffff9f4fff6fefff9fdfff4f6fffffffff175fff464fff977fff266fff474fff1ff",
  "fff36g10/87g10/2ecffff77fffffffff466g10/75f3fe7f5ff3357g14/3f5f7fbf557ff7757fffffff2f4",
  "fff2fffeff375fff6ff3fe7ff7ffffffffbfcbfffffffffddbg20/b66effb77g15/7g11/777fffeeeg12/b",
  "ff77fffffffeff3f7bffaeefffbffbg14/aefffffffffdf5f4f7f75ff5ff7ff5f75g20/5f755f7f54ff5ff",
  "f5f7ffeff7ff66f7fffcfffff5ffff7ff7ff7efffffffffdcdf5fff5g127/9ecfcf77666f9f57fff6e4fff",
  "fffff375d5ff645g14/175f5fffffcfbefcefb6ff4f9ffcffffffffbfcfdffffffffecccf166g11/effffb",
  "ecfffffffffefdg23/dfffffffffbeffffffefffafffffefffffbfffffeecffffecfffffdfffaeefffaeg1",
  "0/e6fcfff640fff7fffffeeg17/50ffffffffee6g12/affe7e6fffff8ffffffffef4fffee6ag15/ef5ffff",
  "ffffeefaf6f6e3f7ff7ffeeeeg20/777f7fe66efff76f7f7fffff77766f67ffffeff63ffff6ffffefbg14/",
  "6ef3fffffffffdffffbffff1f7fff17g16/13ffff377ffff75fff1g23/93fffff3g12/5fffffdfff9bg10/",
  "96ff2fffe40f17ffff76g10/57ffff56f50fffffffffefff5fff5fffff9fffffff76ff4fd7f5dff6e6ffbe",
  "ec9ffff5ffffeeeg13/df6f8f73ffbfffffff1g11/5f7fdf9fefcf377f9f7fffffd76fdfffffff3fffeg14",
  "/3g17/befaf136f9fffffff977f9fe77f5f57f7ff0ef4ffffffff9bdfdf22773f577dffffffff135f5f0ff",
  "eff33f55f66ffffd7f5dfffd5ff22d49ff777fffbdf9f227fffffffffdedfff6766efffffff7f77fffffff",
  "ff75fdfffffff5777df664fffffffffeffeff7676cfeeffcfeffefffefefffef6cfd75fffffdfdf5f7fdff",
  "ffffffeffffff65fffbdffffe65g10/7ffff6f7fff77ffff64g16/37dfff6g11/2c5fffae7fff75g10/3ef",
  "ffffffffdfdffff37f3f1757ffbg11/135f5g13/77f7ff135f7f1fff9ffb77ffbfff9f93ffdff3f7ff33f7",
  "g14/177g10/7g13/7ffeff6g14/a2f76fb7f77fffffffb3ffffafffeff2ff6faefffff3ff7ffff7ffaafee",
  "ffffffffafeefa3ff7fffffffd6ff5ffffcdf5fffff57fdffffffffdffffff6fddfffffffeefdg14/76fff",
  "ff7ff5g10/cff77ffffdffffffefeg134/b7ff7f636f3fbbg16/337g10/777ff27efffffefff3fffbfbbfe",
  "ffffffffabfeffffe7ff77f7g11/eff236g15/77776f77f7g14/777g10/777ffffffff77ff7feg11/efffe",
  "fe7f7fff7f7g15/effef767f7g20/35ffff777fffffffff3fdfff7673ffffd9fffcfffff5g10/376g12/9f",
  "f3ccffffe59fff55fffffefff36g242/"]

/-- Packed bitset 79 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask79 : Nat := sunMask% [
  "g287/5fffffffefffffffff7f7fffcfffffcfffff7fffff5fffffff7g30/effff6g24/bffff0ag10/2eg10",
  "/5g11/3fffffcg29/0bg166/57g10/7g11/dg18/7g71/7g11/7g11/7g53/7g11/7ff3g29/7ffff77ff7f7g",
  "30/bfffff7g23/bg22/7fffbg17/7g17/eg14/bg14/3f7bffffffffbg17/ag10/dfffef7ff7g11/dg20/5f",
  "f55f7ff6ffffff7g11/7f7fffffffff5fffffff7ff7g11/edfffffdg148/4ffffffff37ff7ff6f7g18/7ff",
  "fffdfffffffbfff7ffffeffffffffbg12/efecf36g19/eg53/eg29/eg15/eg19/50g28/72g10/7g12/afff",
  "ffefffffbg16/7g18/dffffffffeffaf6ffe3g31/77ff7g23/6f7fffffeff67g26/effbg19/bffffff7g16",
  "/3bffff77fffff7g29/7g29/bg11/7ff7ffff77ffffffff7g16/57f75g17/7fffffdg13/d7f7dg16/dg20/",
  "dfffffffffbg19/dfffff9fffdfbg65/9fff9fffffff97ffffffff5g19/9fffdf22ff7f5g12/3ff7f5ffff",
  "fffffdfffffffd7g10/22fffff7fffffbffdf6eg10/deg19/7fffffffff7ffdfffffff5ff7df66g10/effe",
  "ffffffdfffffffeffeg15/7ffffffffdg14/efffffff7g11/7g15/6f7fff7fffff6g41/afffff7g22/dfff",
  "ffffff3g19/13ff7g13/77fffff3ff7f5fffbfffffffbfffbf93g10/33g16/37g11/7g19/7g14/aaffefff",
  "f77g13/efffefffff6fbffffff3ff7fffffffaag11/bg16/deff7g14/7fdffffffffdffffff6g10/eeg26/",
  "7g13/77g149/7ff7f6ffffffbg16/73g16/67g28/ebg10/77g16/63g16/7ff77g19/77g11/7f7fffffffff",
  "7ffffeg17/e7g26/eg44/7fffff7f7fffffddg46/dfffffdfffffeg247/"]

/-- Packed bitset 80 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask80 : Nat := sunMask% [
  "g61/bfffffbfffbfffffffbfffffffff9g23/9g254/effffebeg10/eg11/bdfff8ag10/bg11/9g11/affff",
  "fcg29/bg139/eg58/eg36/eg15/bfefffffefffffdfffffefffffffffdfdfffcecg21/bffffffeg10/8g12",
  "/eeg31/bfeg23/bfffffbg23/efffeffffffffeffbg14/bfeg12/bg137/eg16/dg41/efffffeefffffefff",
  "ffdg21/dedg134/eefffffeeffdfdffffeecg10/dddffedg19/dfffffdffefcfffeffffdg13/eg10/ededg",
  "21/eeg45/bfffffffefffffffffeg19/cfffffdfffbg17/effffffffbg53/bffeffefffffeg44/eefafefe",
  "fbffffffffeeg51/efffffefffbfffffffffeg19/bg111/dg16/eg17/eg17/eg53/efeg10/eeeg15/effff",
  "bg22/dfffff9feg69/bg11/bfffffefffffdffffffffcffffffff9bdfdfaag16/bbffff8ffefffffddffff",
  "fffdfffdffffffffafcfffffffffbdf9g14/effffffeeg50/effffffefeefefffefeg49/efffffdfffffed",
  "g70/eg37/bfffdg15/9fdfdg19/bfffff9fff9fffffffbfffbf9fffdg25/bg32/eg14/bbg16/bbffffefff",
  "fffeffefeefffffbg10/aafefffffffffbg46/dffffffeg58/dffffffeg167/bg46/eg113/efffefeg27/e",
  "g51/eg30/eg22/eg12/eg247/"]

/-- Packed bitset 81 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask81 : Nat := sunMask% [
  "fffffffff7f7g13/bg29/7fffff3fff7fbfffbfff7f7f3fffffffff9fffffff7g15/dg254/effff6bg10/1",
  "eg11/bdfff4eg10/2eg10/1g11/3fffffcg29/3b7g137/7fffdg23/57g10/7e6fffffefffdfffffff7fff7",
  "ffffff7g40/bfcfff6fefffbfdfffefeg10/7dffff6cfffffffff66efffffefffbg17/ag18/7g10/77g14/",
  "bg71/bg29/bg20/b77fffbg17/7g17/eeeg16/7g10/3fffffeeeg21/bg10/dfdfcf7ff7ffffffff5f7dg29",
  "/effffffff7ffefffff77g11/5fffffff7ff7g12/dg133/9eefdfffffff9ffffff6e4ffffffffbf7f7ff67",
  "5g24/dffffdffbfff7f9ffeg21/effdf377g137/641fffffffffeg18/50fffffffffe6g12/bfff7f6fffff",
  "bg10/cfffff7g27/eefafff6f3ffffffffeeeg46/776g10/e3ffffeg24/bg14/bffffbfffff37g16/7g12/",
  "77fff3g23/bbg18/5fffffffffbbg11/efffffff41fffffff76g10/d7ffff56f50fffffffffefff5fff5ff",
  "fff9fffffff7fff7fd7ffdg10/dfffffdffffeg17/7g15/9g11/df7fdfdfffdfffffff7fffffd77fdg49/3",
  "3g10/97ff9fff7f5fdfffff0g11/9bdfdf66ff3g13/137fff1fffffffff5fffffffd7ffffffdfff7ffffff",
  "77ffffbff9f3b7g15/6f66ffffffff7f77g26/7f6fffffffffefffffff77ffffffffeffefffffeg10/7g29",
  "/edfffbdfffff65g10/7ffff7f7fffffffff74g17/7g17/ddfffffffff7dg10/7g10/dfdffff37f3f9fdff",
  "fbg11/b37f7g13/77ffff537f7f1fff9fff77ffbfffbf9bffdg25/377g45/e6ff6g19/efffffffff6fffff",
  "fff3ff7g20/bffffb3g28/57g10/dffffff6g10/eeg26/7g26/eg137/7ffff636ffffbg17/bg16/67effff",
  "feg21/efffffffefff77f7g15/77g15/77777g20/77g21/7fffffeg17/e7g23/effef777g40/7fffff7677",
  "fffffffffefffff7g11/77g16/eeg10/7g254/"]

/-- Packed bitset 82 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask82 : Nat := sunMask% [
  "g249/7g35/5f5g17/5g11/cfffff5fffff5g27/6g15/ebeg22/bdfff0ag10/2eg10/1ffffffa7fff3fffff",
  "cbg28/1f6g137/eg27/77g10/7g18/6fffff7fffff7g48/eg22/75fffff4g16/74g10/eg24/eg17/6g13/b",
  "ffffffffbg55/dffffffbg16/cg12/bg20/beffffbg17/7g32/bff77g22/bg18/eg60/4ffffff5g11/7g11",
  "/5g21/dedfffffdg135/eeg11/4ffffffffb75f5ff64g17/5f5ffffffffefdffb7ff5g15/eg10/ecedf3f6",
  "g17/eeg53/eg28/eeg16/eg19/bg29/9ffffffffeg14/affeffefffff9g35/dg11/bfefeebg10/eg33/76f",
  "7f7fffffffff6fffffffefff7fffffffffeg19/bg26/7g16/d7g11/7g54/dg137/7fffffffbg19/df7fff9",
  "fefdfffffff7fffffff6g51/1f6f9fffffffb77fffeg14/4ffffffff9fffff227g16/37fff1ffffff3fdff",
  "ffffffd7fdffffffff22f4fff7f7fffbffff7f7g17/eeg21/77g15/76g10/effffff77fffffffffeg18/7g",
  "10/7f7g17/eg12/7g15/7g11/7g17/37ffff7g17/be7fff7g29/bffbg19/9b5f7g13/77f7fff35f7ffffff",
  "ffb7fffbfffbf9g11/33g16/1f7g10/7g19/6g14/aag22/ag11/bffffff3ff7fffffffaafefffffffffbg2",
  "5/efffffffff7g10/dffffff6g10/eefdg24/5g13/77g161/bg17/3g16/77g17/bg11/bg10/77g16/7f7g4",
  "0/7g23/7ff7g19/e7g26/eg26/bfffff7f7fffffffff3fffff7efbg15/7g10/37g13/bg16/7fffffeffffe",
  "g242/"]

/-- Packed bitset 83 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask83 : Nat := sunMask% [
  "g121/cfffffffbg18/cfffeffffaeafffffffff9fffffeefcffffffffeffeffffbfffbffeffdg25/acffff",
  "fffffeg30/6fffff6ffffe6g10/eg17/eg47/ag10/afag12/dfffeeffffaffff8affffff5fffaefdffffff",
  "ffcf5ffffa3fffafffff9bfdg26/dg17/bg12/7g11/3g17/7g17/7fffff7fffff7g10/b3g156/efffff5ff",
  "ff7fffff6fffff75fffff4ffff75g10/7ffffff7ffff67ffff6g18/eg22/eg29/efefffeg37/dfffefcg39",
  "/bbfffff7fffffaffffb3g16/7ffffff6fffff7g17/7ffff77ffff2g17/ag24/dg29/7g11/dfffff5fffff",
  "fcfffffdg11/efffffefffffdg22/dg143/aeg11/cffffbffff64ffff60g10/6fcfffffdfffffffffebeff",
  "fffdg16/ag35/eefffbg11/bfffffbg11/bg11/bfeffffeg10/afefffbg12/eg10/bg11/bg29/7g17/7fff",
  "ff7g17/bfffffbfffffbg11/7g34/effeg11/efffffeffefafffffffffbffffffffeg17/effafffffbg13/",
  "ag21/dg24/7g16/d7fffff7fffff7g12/7fffff7dg21/7dg11/dg141/bg14/dffffaeffefefffafafffbff",
  "fffeffeffffffffefeefffffcg50/b7ffffeffffff7fffffffcfff2ffff9fffffa2fffff7fffff7fffffff",
  "effcffffff3fdffffffffd7fdffffffffa2fffff7fffffffdg136/7fffffeg16/66ffff6efffc6fffff7df",
  "ffe6g10/cfcffff77fffffffffdg12/efffff7g10/dfffffdbg10/bffffff79g10/33fff9f5g16/7fffff3",
  "g11/b3fffbbffffb7g10/b39g11/9g15/b7g17/7fefffbg10/8ag10/aefeffffffffcg11/aafeffb3g10/a",
  "2g11/bg17/7g17/7fffffffeffdffffff6g11/6fdg23/cfff7fdfffffffff7fffffffdffffffffdg272/ef",
  "fffffffbg11/bg29/afffffbg26/eg10/bg11/ag12/dffff7eg10/8fffffdg12/effffdffffffcg11/dg17",
  "/dffff9cffffffffeg26/dffffffffefffffbg14/cfffffdffdffeffffffffbffdg29/eg127/"]

/-- Packed bitset 84 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask84 : Nat := sunMask% [
  "g242/eg30/6fffff6ffffe6g28/eg47/ag10/efag17/effffaffff8affffff7fffag11/df5ffffb3fffbff",
  "fff9bg28/dg30/7g53/7fffff7g10/b3g156/eg10/7g11/75fffff4ffff75g10/7ffffff7ffff7g24/eg22",
  "/eg31/efffeg83/bbfffff7fffffaffffbg17/7g12/7g17/7ffff77ffff7g17/bg54/7g17/7ffffffeg196",
  "/aeg16/bffff64ffffe4g12/eg15/ebg23/ag35/eeg47/eg34/eg22/bg47/7g23/bg11/bg11/7g167/7g16",
  "/dffffff7g24/7g22/7dg173/afffefefffafefffbfffffeg11/efeg57/bfffffeg23/9fffffaag19/effd",
  "ffffffbg10/dg11/aag156/eg17/efffffefffcefffff7ffffeg11/cfcfffff7fffffffffdg12/efffff7g",
  "10/dfffffdbg30/7fffdf5g22/3g11/b7fffbfffffb7g10/b3dg27/b7g34/8ag10/affeffffffffcg11/bf",
  "fffff3g10/a2g11/bg35/7g10/dffffffeg53/7g16/dg281/bg41/bfffffbg37/bg11/ag29/efffffdg12/",
  "effffdg41/beffffffffeg35/efffffbg14/effffffffdffeg169/"]

/-- Packed bitset 85 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask85 : Nat := sunMask% [
  "g121/dfffffffbg18/dg29/dg26/dg25/bdg129/bg10/bfbg22/bffff9bg10/bg11/dffffffbbfffbfffff",
  "9bg28/dg265/dg17/dfffffdg150/dg45/bbg11/bg82/bg276/bg12/dffffbfffffdg112/bfffffbg71/bg",
  "208/bg41/dg97/dg11/dg156/dffffbg93/bg20/dffffffff9fffffbbg22/dffffffffdffffffffdffdfff",
  "fffffbbg184/dg23/dfdg15/dg29/dfffffdbg10/bfffffffdg10/bffffdfdg22/bg11/bffffbfffffbg11",
  "/bbdg27/bg24/bg10/9g23/dg11/bffffffbg10/bbg11/bg492/bg11/bg95/bg248/"]

/-- Packed bitset 86 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask86 : Nat := sunMask% [
  "g242/eg30/7fffff6ffffe6g10/eg17/eg47/bg10/afeg16/eeffffaffff8ag10/aeg10/dffffffa7fffbf",
  "ffffdbg28/dg259/eg10/7fffff6fffff75fffff4g16/7g36/eg22/eg29/efefffeg83/bbfffff7fffffag",
  "22/7g35/77g22/bg54/7g24/cg196/aeg11/cffffbffff64ffff64g28/ebg23/ag35/eeg82/eg22/bg29/7",
  "g41/bg58/eg23/eg41/bfffffbg35/dg24/7g16/d7g11/7g18/7g22/7dg11/dg141/bg19/afffffefffbfe",
  "g81/b7ffffeg14/cfff2ffff9fffffa2g11/7g10/dffffff3g10/d7fdffffffffa2fffff7g150/eg17/eff",
  "fffefffe7g10/e7g10/cffffff77fffffffffdg18/7g16/dbg10/bg18/b7fff9f5g22/bg11/b7fffbfffff",
  "bg11/bbdg27/b7g19/efffbg10/8ag10/aefeffffffffcg11/bffffff3g10/a2g11/bg17/7g17/7fffffff",
  "effdffffff6g11/efdg39/7g289/eg94/bg11/ag12/dg16/eg42/dg17/dffff9cg247/"]

/-- Packed bitset 87 in the quad geo6r01neg x certificate. -/
noncomputable def certificateQuadGeo6R01NegXMask87 : Nat := sunMask% [
  "g129/bg46/efcg11/effffbg35/bdfffffffffeg30/7fffffeffffe6g10/eg17/eg47/ag10/afag16/eeff",
  "ffaffffceffffff5fffag11/df5ffffb3fffffffff9bg28/dg259/eg10/7fffff6fffff75fffff4ffff75g",
  "17/7g29/eg22/eg29/efefffeg43/dg39/bbfffff7fffffag22/7g12/7g17/7ffff77ffff7g17/bg54/7g1",
  "7/7g12/dg23/dg166/aeg11/dffffbfffff4fffff4g12/cfffffdg10/bffffffdg16/ag35/eeg21/bg11/b",
  "g48/eg10/bg11/bg29/7g41/bg11/bg179/7g16/dffffff7g18/7fffff7g22/7dg11/dg156/dffffafffff",
  "efffffeg12/eg10/eg57/bfffffeg14/dffffffff9fffffaag19/eg20/dffdffffffffaag13/dg136/7fff",
  "ffeg16/76ffff7efffcffffff7dfffe7g10/cfcfffff7fffffffffdg29/dfffffdbg10/bg18/b7fffdf5g2",
  "2/bg11/b7fffffffffbg11/bbdg11/dg15/b7g23/bg10/8ag10/aefeffffffffcg18/3g10/a2g11/bg17/7",
  "g17/7g17/eg11/eg41/7g310/bg35/bg37/bg11/ag18/eg10/cfffffdg12/effffdg18/dg17/dffff9cfff",
  "fffffeg26/dffffffffefffffbg14/cfffffdffdg14/dg29/eg127/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R01NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R01NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R01NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R01NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R01NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R01NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R01NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R01NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R01NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R01NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R01NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R01NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R01NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R01NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R01NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R01NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R01NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R01NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R01NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R01NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R01NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R01NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R01NegXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R01NegXMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R01NegXMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R01NegXMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R01NegXMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R01NegXMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R01NegXMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R01NegXMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R01NegXMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R01NegXMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R01NegXMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R01NegXMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R01NegXMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R01NegXMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R01NegXMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R01NegXMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R01NegXMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R01NegXMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R01NegXMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R01NegXMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R01NegXMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R01NegXMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R01NegXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R01NegXMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R01NegXMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R01NegXMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R01NegXMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R01NegXMask49
private noncomputable def m48 : Nat := certificateQuadGeo6R01NegXMask50
private noncomputable def m49 : Nat := certificateQuadGeo6R01NegXMask51
private noncomputable def m50 : Nat := certificateQuadGeo6R01NegXMask52
private noncomputable def m51 : Nat := certificateQuadGeo6R01NegXMask53
private noncomputable def m52 : Nat := certificateQuadGeo6R01NegXMask54
private noncomputable def m53 : Nat := certificateQuadGeo6R01NegXMask55
private noncomputable def m54 : Nat := certificateQuadGeo6R01NegXMask56
private noncomputable def m55 : Nat := certificateQuadGeo6R01NegXMask57
private noncomputable def m56 : Nat := certificateQuadGeo6R01NegXMask58
private noncomputable def m57 : Nat := certificateQuadGeo6R01NegXMask59
private noncomputable def m58 : Nat := certificateQuadGeo6R01NegXMask60
private noncomputable def m59 : Nat := certificateQuadGeo6R01NegXMask61
private noncomputable def m60 : Nat := certificateQuadGeo6R01NegXMask62
private noncomputable def m61 : Nat := certificateQuadGeo6R01NegXMask63
private noncomputable def m62 : Nat := certificateQuadGeo6R01NegXMask64
private noncomputable def m63 : Nat := certificateQuadGeo6R01NegXMask65
private noncomputable def m64 : Nat := certificateQuadGeo6R01NegXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo6R01NegXMask67
private noncomputable def m65 : Nat := certificateQuadGeo6R01NegXMask68
private noncomputable def m66 : Nat := certificateQuadGeo6R01NegXMask69
private noncomputable def m67 : Nat := certificateQuadGeo6R01NegXMask70
private noncomputable def m68 : Nat := certificateQuadGeo6R01NegXMask71
private noncomputable def m69 : Nat := certificateQuadGeo6R01NegXMask72
private noncomputable def m70 : Nat := certificateQuadGeo6R01NegXMask73
private noncomputable def m71 : Nat := certificateQuadGeo6R01NegXMask74
private noncomputable def m72 : Nat := certificateQuadGeo6R01NegXMask75
private noncomputable def m73 : Nat := certificateQuadGeo6R01NegXMask76
private noncomputable def m74 : Nat := certificateQuadGeo6R01NegXMask77
private noncomputable def m75 : Nat := certificateQuadGeo6R01NegXMask78
private noncomputable def m76 : Nat := certificateQuadGeo6R01NegXMask79
private noncomputable def m77 : Nat := certificateQuadGeo6R01NegXMask80
private noncomputable def m78 : Nat := certificateQuadGeo6R01NegXMask81
private noncomputable def m79 : Nat := certificateQuadGeo6R01NegXMask82
private noncomputable def m80 : Nat := certificateQuadGeo6R01NegXMask83
private noncomputable def m81 : Nat := certificateQuadGeo6R01NegXMask84
private noncomputable def m82 : Nat := certificateQuadGeo6R01NegXMask85
private noncomputable def m83 : Nat := certificateQuadGeo6R01NegXMask86
private noncomputable def m84 : Nat := certificateQuadGeo6R01NegXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [54797, 27430, 75426, 34144, 27588, 214794, 75608, 75583, 54381, 143, 22804, 83133, 119999,
    30986, 48223, 80276, 242770, 83520, 99549, 75631, 22581, 49479, 242787, 100772, 119904,
    100725, 222146, 22487, 50223, 232081, 54932, 9365, 22646, 242807, 235965, 104143, 203545,
    34743, 103428, 55078, 242824, 89242, 52528, 446, 83420, 9833, 170048, 242846, 170146, 242855,
    242876, 63653, 242884, 104207, 129434, 133620, 242911, 532, 85855, 242920, 242943, 9729,
    170173, 80378, 50886, 242948, 242963, 119716, 28348, 242984, 243002, 137239, 89564, 243019,
    11119, 55884, 55992, 131770, 55846, 164727, 188701, 10044, 120586, 1416, 51136, 40457, 91890,
    76039, 50939, 28035, 155465, 23809, 34292, 28435, 183175, 243035, 83365, 118901, 243048,
    100794, 98598, 219620, 55457, 55299, 159314, 83303, 104768, 105077, 10265, 243067, 1064,
    55676, 10287, 76843, 64212, 23510, 153996, 34306, 84084, 104294, 243083, 84055, 28373, 112249,
    27875, 155265, 30080, 35330, 56195, 101089, 35832, 76255, 190043, 54025, 155309, 41299,
    164755, 103501, 160481, 36127, 243102, 243104, 82308, 136672, 38486, 37890, 89495, 42037,
    43254, 170753, 155221, 243127, 221526, 221549, 51397, 117958, 65703, 243140, 57690, 166081,
    65391, 41485, 181432, 215720, 221590, 42249, 220101, 114401, 64962, 98718, 243163, 173257,
    243175, 112404, 11958, 166266, 66047, 243189, 243204, 81352, 243230, 243234, 170428, 81097,
    243253, 202475, 112364, 11554, 243270, 243287, 38785, 2361, 211980, 98686, 120742, 2408,
    137434, 243307, 131914, 2432, 92125, 2485, 162663, 91981, 76576, 76710, 56846, 51437, 4371,
    243324, 134668, 2644, 243337, 181655, 170713, 37928, 161570, 2723, 56534, 38977, 243346,
    43274, 137568, 243368, 189032, 58063, 203765, 176863, 236262, 156173, 14447, 118221, 147940,
    243391, 210199, 181773, 243406, 50006, 211399, 166564, 13950, 112918, 115576, 185808, 153980,
    24179, 93432, 163664, 176755, 211040, 98554, 100598, 143134, 120933, 127749, 120762, 215320,
    243415, 243425, 243442, 11208, 243457, 243477, 31733, 134978, 243490, 133729, 11759, 128136,
    11238, 12392, 243508, 42278, 190234, 144988, 138426, 189047, 105985, 15294, 186163, 243520,
    77028, 25624, 24577, 57326, 243544, 83868, 191379, 243564, 243581, 186242, 243590, 43818,
    243603, 171351, 159505, 177497, 166830, 41802, 51531, 243617, 243643, 243655, 152217, 200376,
    42613, 15487, 110216, 207500, 243670, 88558, 173573, 42717, 243692, 111322, 13689, 243703,
    138285, 66249, 106490, 78586, 4181, 77630, 243718, 78621, 28642, 43657, 87659, 42910, 138738,
    77679, 82457, 93323, 42932, 106613, 25836, 243734, 123240, 12850, 59061, 156529, 165911,
    14021, 84006, 41996, 66405, 174025, 24968, 14082, 165116, 243752, 165126, 40565, 67562, 25995,
    147746, 131902, 146584, 165296, 243763, 198156, 57783, 122024, 135115, 138037, 25417, 240381,
    138470, 127860, 115096, 93057, 222420, 43315, 243788, 36288, 235066, 147922, 237965, 118237,
    66870, 243795, 4602, 83902, 15440, 90267, 106303, 42579, 243815, 173883, 210229, 84300,
    106501, 112909, 68801, 25807, 201580, 28670, 67267, 84367, 243830, 15560, 220379, 92504,
    243849, 39108, 14152, 143145, 200846, 243865, 203138, 43833, 175740, 243887, 2878, 165584,
    243891, 243912, 111682, 132480, 105497, 161787, 181805, 135310, 136277, 25751, 138704, 147410,
    166438, 200411, 77601, 14938, 24823, 105756, 207332, 159308, 39746, 243925, 243937, 78823,
    69071, 243957, 243972, 15644, 235144, 148405, 243989, 244000, 244025, 244032, 197297]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [94431, 4949, 244049, 244075, 244090, 115931, 244098, 240470, 99131, 116027, 244114, 244139,
    244159, 204043, 244171, 244177, 244206, 244220, 206648, 5137, 154581, 244231, 244242, 244264,
    244287, 244289, 244315, 244323, 5290, 16263, 244341, 70112, 244358, 244373, 244396, 244410,
    244424, 244442, 189981, 16617, 244459, 244477, 244488, 244500, 149228, 244527, 81689, 167565,
    81713, 244543, 244551, 167649, 196308, 208223, 244570, 244590, 49145, 160090, 167750, 244597,
    94835, 244614, 44765, 244635, 203495, 244650, 99270, 157304, 70853, 244662, 244680, 244699,
    244706, 195709, 95063, 244733, 32882, 160183, 244741, 244755, 182315, 32902, 71001, 244778,
    17341, 244799, 163853, 244803, 59507, 244824, 244837, 143526, 71256, 6264, 238875, 95266,
    196654, 244854, 71401, 59691, 244864, 244886, 123654, 6416, 228220, 224597, 244905, 149713,
    221999, 244920, 59914, 59995, 221691, 244940, 244949, 244967, 244978, 244995, 72180, 245012,
    152407, 150187, 99319, 245026, 245042, 140734, 245060, 157993, 95725, 245086, 245088, 245105,
    245123, 39841, 245148, 46017, 245165, 245173, 245191, 245212, 245220, 245236, 60118, 18313,
    245256, 60142, 7634, 245277, 245284, 79458, 245300, 194003, 245317, 124496, 32967, 245335,
    245348, 245368, 158182, 136361, 245376, 245396, 140883, 245418, 160277, 72676, 245437, 245442,
    179388, 245467, 245481, 245489, 124936, 245510, 60645, 245522, 212931, 96421, 245542, 245552,
    245573, 245593, 245611, 245629, 245635, 245662, 79649, 245669, 18968, 245686, 245704, 228978,
    73071, 225534, 245714, 222097, 245738, 245744, 245773, 96913, 187598, 213139, 79731, 245791,
    73431, 26869, 19806, 245798, 46981, 97015, 245814, 245836, 245855, 245857, 83042, 245875,
    245888, 245912, 245927, 245938, 19957, 26911, 172799, 239621, 162335, 221724, 174967, 191038,
    245952, 245968, 245985, 79894, 246009, 246025, 246035, 160446, 169343, 151084, 246048, 214758,
    246069, 246080, 79938, 246102, 246112, 246143, 73912, 205322, 246152, 246172, 20378, 141992,
    135866, 117161, 85064, 246185, 246198, 107978, 246209, 246234, 246248, 246256, 246280, 246301,
    20598, 246305, 189871, 246331, 189886, 108248, 103347, 246344, 97770, 246363, 62507, 20932,
    246376, 99898, 246392, 182867, 85808, 246412, 169474, 110893, 47449, 21145, 246425, 172470,
    246437, 246454, 246474, 133284, 246488, 47591, 62731, 246501, 21311, 246524, 246531, 246558,
    246562, 199708, 180786, 246590, 108877, 246601, 111800, 180865, 180883, 151755, 52440, 246618,
    21680, 21696, 199923, 246636, 246648, 246668, 169630, 80051, 246677, 246698, 246709, 246732,
    169692, 246746, 246754, 221313, 246769, 246789, 109320, 126722, 246811, 98255, 246827, 246839,
    136872, 131031, 169934, 246856, 246864, 221402]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [75385, 54779, 82025, 246887, 102199, 50197, 100633, 98402, 100663, 235477, 75532, 246910,
    27565, 98399, 40872, 153139, 91420, 33566, 246918, 63172, 9234, 100684, 22527, 22568, 30957,
    50802, 246940, 30003, 54945, 63360, 55038, 9353, 29963, 209096, 200154, 55230, 569, 146432,
    170043, 75491, 97, 240, 27682, 246946, 83152, 137151, 22637, 170178, 143055, 232528, 246968,
    22993, 99635, 63407, 113809, 37855, 104109, 131369, 181355, 163311, 246989, 31669, 246999,
    55451, 247009, 136185, 64435, 111080, 91834, 267, 30041, 91660, 91022, 1441, 219638, 120269,
    203619, 31659, 64681, 10642, 41136, 1002, 127352, 136960, 1038, 1463, 56174, 235675, 56038,
    30057, 76268, 1280, 23277, 137273, 247035, 120543, 39149, 215147, 48457, 1172, 55822, 84075,
    55830, 136898, 170510, 56016, 247045, 153580, 112085, 1617, 38931, 1193, 219575, 240192,
    38464, 234850, 214082, 41168, 37330, 183611, 170745, 67246, 94007, 94048, 53257, 55599,
    127537, 247067, 1161, 104316, 154014, 65134, 159404, 170576, 247087, 2385, 247095, 133638,
    247117, 221561, 28966, 51245, 65445, 92804, 132271, 247125, 98702, 247147, 128152, 195334,
    247164, 41737, 201460, 207140, 11342, 242316, 247181, 37374, 247184, 247215, 205701, 66076,
    14352, 13343, 207447, 176582, 106073, 200242, 4509, 247218, 52592, 198269, 185772, 122634,
    165813, 203369, 153008, 68312, 181822, 105815, 101837, 40551, 104041, 176748, 247238, 1331,
    28363, 127968, 104513, 24281, 104962, 23047, 91049, 76341, 63925, 231683, 10463, 83331,
    144860, 188676, 37591, 10872, 76140, 65038, 213739, 89929, 28812, 48503, 215244, 165218,
    147213, 247257, 112346, 247276, 247281, 185486, 247299, 78040, 152043, 28006, 12181, 78076,
    247325, 83760, 57727, 207223, 247335, 1872, 247347, 153165, 185914, 247369, 247390, 92183,
    38975, 11698, 247400, 183597, 51253, 56460, 247410, 85604, 247438, 64959, 247449, 247464,
    64977, 153754, 206099, 28303, 77432, 51877, 11971, 65591, 14209, 247482, 25425, 247503,
    132382, 138485, 143322, 247509, 247534, 247536, 106049, 155928, 12630, 247565, 159482, 200772,
    4492, 201666, 184221, 98954, 247572, 58823, 186268, 247586, 3720, 81473, 166470, 247614,
    68242, 98994, 51626, 247623, 247640, 201599, 28678, 111622, 114859, 67330, 105684, 81023,
    77045, 160669, 32566, 90373, 4236, 68404, 186108, 210128, 247663, 216132, 82475, 15568,
    135384, 37477, 247672, 82298, 159649, 203477, 247684, 247699, 247726, 167471, 44475, 247738,
    216859, 107562, 247754, 36640, 247767, 149382, 84612, 247785, 208257, 247801, 247819, 247832,
    247848, 81789, 216988, 59215, 247867, 247885, 247902, 17237, 223927, 247910, 123437, 178811,
    247927, 247939, 247964, 247970, 186988, 247994, 143595, 248000, 248025, 248037, 163009,
    248049, 248074, 84929, 248095, 248099, 248119, 124494, 72516, 60244, 214260, 248128, 248144,
    248164, 189630, 248176, 248206, 248212, 18745, 60562, 248229, 248243, 248256, 248283, 248292,
    248314, 61097, 248328, 248347, 248361, 248371, 73363, 189688, 248389, 248406, 194374, 248426,
    205171, 125837, 248445, 47184, 248452, 248473, 248493, 248505, 205398, 248523, 97746, 108399,
    248536, 142603, 248545, 248570, 248584, 142610, 248594, 248617, 133535, 248630, 188512,
    117633, 248655, 248661]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [26, 22264, 34211, 50781, 9503, 369, 54878, 27788, 248672, 50731, 109532, 34766, 64295, 27897,
    50330, 248696, 64180, 248707, 100270, 55372, 248729, 248747, 11048, 164701, 23658, 101439,
    50299, 729, 22990, 23196, 105088, 215223, 248765, 1763, 43098, 137988, 219770, 248782, 188769,
    166764, 39304, 206378, 215339, 215356, 38080, 248799, 248814, 3185, 248830, 248841, 217743,
    176060, 29563, 218244, 37531, 248857, 248869, 248887]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [46, 221760, 9110, 22308, 248672, 50731, 34845, 31087, 37835, 27481, 209072, 201522, 76355,
    248897, 14280, 248927, 41193, 120619, 64599, 109765, 248931, 100294, 147083, 131936, 65889,
    164952, 81301, 28263, 176835, 13153, 248953, 181733, 248961, 78323, 248983, 88523, 81796,
    248995, 210542, 195949, 249020, 108048, 249036, 249055, 180510, 249063]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [26, 46, 9110, 27788, 369, 50236, 90896, 248672, 40792, 34766, 27485, 100652, 40945, 109532,
    109765, 55372, 25312, 104919, 28386, 101439, 27729, 76355, 10859, 729, 43098, 137988, 56342,
    248782, 249080, 92143, 164952, 152123, 249089, 81301, 206378, 76990, 186203, 66770, 78323,
    248983, 90403, 176732, 248841, 95939, 249112, 217948, 249036, 249055, 180510, 248887]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [22264, 221760, 22308, 54878, 9503, 118882, 80194, 50731, 9178, 109532, 37839, 172814, 23203,
    34766, 64599, 100270, 206386, 225845, 164701, 38707, 98576, 248897, 23920, 50299, 248765,
    1763, 100294, 160639, 225732, 185514, 80901, 92196, 166764, 39304, 28263, 109948, 102937,
    183888, 13153, 181733, 249128, 249138, 248830, 140070, 217090, 249153, 210542, 195949, 249020,
    248869]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [46, 221760, 100633, 98402, 91420, 33566, 40792, 9178, 119868, 48251, 34199, 249168, 179,
    249188, 214836, 131574, 22527, 22568, 246918, 63172, 86782, 89228, 164229, 49495, 22993,
    99635, 31140, 241971, 209072, 209096, 201522, 200154, 246950, 83156, 80537, 127143, 100710,
    129917, 55117, 151926, 9853, 164339, 217, 9291, 120112, 200167, 76319, 22761, 137197, 27975,
    31669, 246999, 23047, 91049, 54062, 91781, 235950, 146832, 76355, 248897, 170510, 1197,
    163425, 120211, 111080, 35661, 91834, 35599, 64497, 76822, 28072, 76406, 249201, 181391,
    153567, 181325, 100925, 249230, 249247, 164684, 64630, 10859, 10232, 109741, 23920, 117999,
    788, 33862, 249248, 51038, 31659, 64681, 55498, 76516, 134581, 80487, 55951, 10253, 99957,
    10891, 64396, 91746, 86018, 249276, 64599, 109765, 28363, 88868, 127398, 24281, 76343, 63925,
    185427, 249281, 207069, 238207, 247125, 98702, 128152, 11254, 201460, 11860, 50389, 42318,
    92265, 58699, 249310, 181733, 122236, 248983, 13553, 110195, 41849, 112854, 249316, 191735,
    1002, 127352, 91660, 91022, 10463, 136898, 112085, 76132, 137935, 98634, 114205, 159384,
    89478, 65108, 225732, 170576, 127626, 90034, 207223, 133659, 221563, 92143, 249329, 3525,
    153593, 56460, 195334, 207140, 215339, 114262, 215356, 118065, 51877, 65591, 241624, 138410,
    209265, 14280, 13153, 132383, 39368, 135155, 143322, 234941, 176883, 4406, 248927, 78323,
    186058, 4493, 181585, 3720, 249349, 249370, 52022, 115304, 101803, 13580, 106320, 25719,
    112787, 249377, 249395, 53500, 249415, 156584, 249426, 52069, 68161, 216094, 1331, 164700,
    57641, 38707, 104513, 101438, 89403, 27729, 76428, 98531, 170359, 104468, 86972, 120398,
    248765, 43098, 248931, 171095, 161091, 188883, 249450, 163114, 224862, 249467, 247335, 146596,
    53344, 65889, 121393, 147112, 65432, 57833, 51253, 56464, 25361, 85619, 247181, 122063,
    135019, 242704, 138485, 247509, 247536, 12630, 176582, 132016, 31997, 80722, 201666, 247572,
    58823, 247586, 58403, 3760, 93811, 249478, 43492, 106196, 249492, 42551, 173860, 249507, 4001,
    118111, 106339, 68703, 171458, 176993, 43592, 144413, 118133, 112886, 249527, 249542, 249567,
    249571, 249595, 249609, 249624, 37752, 116069, 213992, 249647, 249662, 16198, 90606, 69990,
    70025, 249668, 249693, 249701, 249716, 249739, 16533, 59215, 190654, 249750, 206293, 128702,
    247910, 152364, 103172, 249764, 206227, 249786, 247939, 249807, 209624, 249812, 88611, 249834,
    249855, 17538, 249871, 249878, 249896, 124701, 248164, 124815, 18692, 96157, 249907, 248292,
    249929, 249944, 249966, 154869, 249978, 249994, 250010, 250029, 248328, 250033, 213068,
    250049, 158600, 201081, 20333, 250069, 36924, 130192, 203506, 250095, 250111, 40046, 237562,
    188267, 35225, 180568, 250120, 20962, 250142, 250155, 126264, 250172, 53849, 129073, 194739,
    126356, 239945, 21261, 250184, 250195, 151515, 126415, 21397, 250214, 250231, 108806, 250253,
    151655, 108890, 250266, 21644, 151763, 250276]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [75385, 54779, 27565, 98399, 100663, 235477, 37839, 27485, 75491, 97, 37855, 104109, 55230,
    146432, 131369, 137273, 181355, 247035, 34845, 31087, 247009, 64435, 137151, 22637, 9353,
    29963, 231683, 10872, 23673, 76327, 41193, 120619, 1463, 56038, 76268, 23277, 38464, 214082,
    143166, 183548, 57216, 14352, 78311, 52592, 120543, 39149, 84075, 56016, 153580, 219575,
    80841, 24347, 152043, 247087, 147083, 250294, 101540, 131936, 247369, 51245, 153270, 137729,
    85604, 64959, 247147, 64977, 247164, 41737, 206099, 11342, 247482, 250307, 159435, 248953,
    101659, 66090, 155928, 247565, 84196, 250320, 98954, 88523, 110152, 88537, 161856, 162578,
    250342, 69189, 250357, 186350, 69436, 250376, 69506, 250386, 81796, 129767, 178888, 247994,
    248000, 90810, 248212, 60562, 248995, 250405, 248452, 205398]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [75441, 9123, 34188, 75486, 37839, 27485, 64, 52738, 129858, 85312, 127326, 48284, 9353, 29963,
    83101, 40335, 49529, 83179, 55042, 22668, 1203, 104481, 250427, 89433, 41193, 120619, 250441,
    250455, 80252, 131710, 63581, 104191, 805, 203575, 184607, 10945, 75742, 85836, 109724, 63966,
    247164, 11342, 143166, 183548, 165700, 90310, 55599, 104919, 127537, 225845, 232154, 37617,
    86853, 86887, 240229, 85383, 118915, 155649, 80841, 24347, 130423, 2588, 135172, 40502,
    250470, 134269, 87310, 137884, 80546, 10544, 91709, 64355, 11424, 77234, 138380, 242254,
    28006, 147083, 211350, 121291, 153165, 131936, 25268, 53360, 87062, 181505, 65488, 136994,
    242327, 250490, 94159, 159435, 57216, 13187, 248953, 101659, 226404, 4432, 250500, 250320,
    78311, 14472, 250513, 4534, 88523, 88537, 224882, 250542, 121705, 84276, 57519, 114651, 78393,
    127872, 154370, 195517, 129545, 171526, 161875, 250357, 15789, 69506, 69614, 250546, 250569,
    250581, 16437, 116526, 250597, 208463, 6947, 228824, 160299, 221101, 73869, 250623, 250633,
    250652, 248505, 62311, 250660, 250680, 62475, 40107, 208784, 97746, 142306, 250698, 250714,
    175175, 250732, 180820, 250736, 250765]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [75385, 54779, 88371, 235477, 75441, 9123, 27565, 27485, 64, 104109, 130018, 250774, 146432,
    235636, 86646, 29963, 250455, 247009, 83101, 34845, 231683, 23607, 10872, 64435, 247035,
    101280, 41193, 56038, 23277, 38464, 98486, 49933, 143166, 13187, 247565, 52592, 75742, 41102,
    185215, 120543, 1669, 39149, 56016, 37617, 219575, 250792, 85383, 77234, 80841, 130423,
    145858, 81214, 131936, 2588, 51245, 153270, 53360, 137729, 247147, 39282, 64977, 247164,
    81301, 41737, 28251, 250812, 183548, 242327, 250307, 57216, 135180, 40502, 248953, 155928,
    250830, 14472, 250837, 98954, 88522, 88537, 250856, 250350, 94357, 15789, 69436, 69506,
    250871, 208341, 250881, 178824, 178888, 248000, 248212, 160299, 248452, 113982, 250662, 97746,
    250896]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [75385, 54779, 90925, 100663, 75441, 9123, 98399, 37839, 52738, 37855, 88416, 185076, 55230,
    31062, 196708, 9353, 250441, 64435, 40335, 31087, 231683, 51020, 10872, 247009, 137273,
    250912, 120619, 56038, 23277, 250932, 214082, 190111, 183548, 247482, 14354, 250513, 85836,
    51287, 160924, 120543, 81025, 39149, 232154, 56016, 219577, 10666, 240229, 11424, 24347,
    247087, 147083, 130423, 121291, 250294, 101540, 2588, 66581, 83689, 247147, 121513, 41737,
    82624, 206099, 11342, 28263, 121127, 143166, 144501, 250490, 250958, 248952, 101659, 155928,
    4432, 84196, 78311, 250478, 134269, 98954, 88523, 161875, 162578, 250357, 250966, 250376,
    212050, 250597, 247994, 250981, 201843, 251002, 251022, 90810, 60562, 73869, 248505, 251031,
    205396, 180533]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [46, 75385, 54779, 22308, 50197, 90896, 235477, 63172, 33566, 127129, 34199, 27485, 153139,
    246918, 27565, 40792, 100633, 22527, 164289, 86782, 104109, 80537, 99635, 55024, 217, 30003,
    246910, 137151, 22637, 50236, 83156, 164229, 88423, 146432, 113809, 55230, 143070, 34845,
    76319, 232528, 246968, 209072, 10872, 202245, 23920, 76150, 131369, 31669, 247009, 64681,
    200154, 246950, 64630, 1172, 188676, 76406, 137273, 111080, 101438, 41193, 231683, 1193,
    249248, 98486, 214082, 109765, 55372, 29963, 91660, 39149, 10859, 170506, 1617, 219575, 76398,
    144703, 38707, 10253, 23673, 23047, 76355, 56038, 10232, 153580, 104468, 23277, 114205,
    249281, 80841, 238207, 28251, 14280, 135180, 78323, 122236, 247586, 3720, 247238, 55599,
    104919, 27729, 236698, 48457, 84075, 83331, 136898, 64180, 76132, 76822, 251040, 225732,
    170576, 127714, 133638, 247125, 247147, 207140, 11971, 240874, 65591, 209265, 159435, 57216,
    251057, 144716, 248953, 176537, 155928, 132407, 251081, 4406, 132016, 58271, 4492, 52592,
    248983, 88522, 88537, 58574, 251090, 90403, 104041, 176748, 207375, 129726, 48435, 1002,
    120543, 10455, 24315, 28812, 251119, 160608, 251134, 23967, 185486, 130307, 249450, 127626,
    163114, 57727, 232401, 251148, 249080, 65889, 247369, 164952, 92183, 11698, 3525, 51795,
    51253, 56460, 53360, 137729, 56961, 247438, 64959, 247449, 128152, 64977, 247164, 81301,
    41737, 76990, 50389, 11365, 39323, 183548, 11935, 11381, 176835, 250307, 80716, 132383, 13182,
    138485, 58098, 114470, 90167, 106039, 14352, 98925, 247565, 210189, 207447, 186023, 39417,
    14472, 115242, 98954, 58823, 160669, 32566, 251160, 90373, 68355, 4255, 106777, 177474, 4272,
    251175, 176732, 210154, 58641, 25976, 78832, 139039, 251186, 162578, 250350, 159803, 251200,
    251225, 249595, 186350, 15789, 69436, 37752, 36541, 209411, 251246, 69506, 116900, 17030,
    251261, 247819, 247832, 81789, 17237, 182266, 251273, 129767, 247910, 251291, 251301, 204437,
    249764, 251316, 251340, 6203, 251349, 251366, 249807, 178824, 178888, 248000, 209624, 251384,
    249812, 123632, 88611, 174597, 187246, 193960, 163028, 248095, 95939, 251404, 60244, 214260,
    95998, 217875, 248292, 251413, 248328, 248452, 251429, 251445, 200813, 250095, 108064, 249036,
    97746, 251459, 250896, 251482, 188512, 248655, 27404, 251503, 49430]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26, 9110, 369, 98402, 40945, 100684, 54970, 240, 27682, 100652, 251508, 52956, 120008, 136620,
    248672, 513, 75657, 10560, 203619, 91834, 267, 176358, 729, 37477, 30041, 209096, 102380,
    136960, 104962, 76268, 234848, 41136, 106073, 37855, 170988, 1038, 91771, 247067, 1463, 23693,
    109740, 155476, 89929, 48503, 251522, 173387, 41609, 247117, 155755, 247347, 28966, 222519,
    153591, 152123, 195334, 153754, 86403, 201460, 183647, 42456, 223667, 4509, 184221, 185772,
    53257, 251551, 135384, 198425, 247767, 248841, 247785, 248049, 251553, 60072, 124358, 248229,
    205398, 248661]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [221760, 26, 89228, 64, 9178, 9123, 130018, 83101, 52956, 146832, 35599, 120, 9291, 100652,
    163425, 209096, 181391, 91771, 76268, 234848, 176883, 41102, 134581, 31295, 185215, 114344,
    54062, 91781, 109740, 77234, 53281, 170618, 81214, 90034, 247117, 153591, 195334, 201460,
    249609, 248229, 206266, 249944, 249055, 251573]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [26, 9110, 127267, 64, 82049, 120, 100652, 136148, 52956, 54970, 27682, 9123, 240, 127142,
    136620, 251508, 130018, 513, 196774, 248672, 75657, 146832, 251595, 30314, 63251, 104962,
    251611, 23693, 91781, 41136, 30957, 30041, 41102, 134581, 170988, 91771, 247067, 64198,
    109740, 76268, 155476, 234848, 89929, 77234, 197001, 48503, 34337, 209988, 215244, 251522,
    170618, 247117, 173755, 31727, 195334, 86403, 176883, 42456, 176623, 251629, 118949, 129700,
    251551, 157143, 248841, 202855, 60072, 124358, 251634, 206266, 201146, 251573, 175298, 248661]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [221760, 82025, 31087, 89228, 100663, 97, 9178, 513, 146832, 246999, 91420, 209096, 9353, 9291,
    22993, 163425, 91834, 98402, 201522, 1441, 27682, 30041, 54062, 91781, 76268, 31659, 64599,
    234850, 201460, 176883, 84196, 248927, 37855, 134581, 127352, 185215, 91022, 1463, 136917,
    56016, 235675, 48503, 207069, 247087, 28006, 90034, 207223, 247097, 247117, 31727, 85604,
    195334, 206099, 51877, 247482, 241624, 13153, 247184, 249310, 143322, 13343, 106049, 181733,
    234941, 186268, 116069, 247994, 248229, 250405, 248493, 249055, 205398]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [221760, 75385, 54779, 9110, 102199, 80194, 100663, 91420, 246918, 91438, 249168, 37839, 40872,
    63172, 98399, 9178, 98402, 22568, 22703, 89228, 37855, 127143, 22993, 63374, 9291, 54945,
    75532, 137151, 22637, 118882, 246950, 49495, 130021, 55230, 63407, 146432, 50841, 31087,
    137197, 170178, 143055, 201522, 231683, 33879, 10859, 75972, 181355, 246999, 64435, 31659,
    209096, 83156, 83331, 109741, 38931, 28072, 247035, 91834, 164700, 120619, 170510, 10872,
    51038, 250932, 64599, 38464, 100270, 9353, 120543, 91022, 55830, 56016, 23920, 1197, 251648,
    114125, 55951, 27729, 76327, 91049, 248897, 84075, 98531, 56038, 23277, 117999, 137935,
    185427, 207069, 24347, 121513, 13153, 249310, 143322, 247536, 248927, 250478, 68312, 127537,
    225845, 38707, 10116, 215147, 10463, 64497, 153580, 188676, 112085, 248707, 170402, 221563,
    92143, 120821, 92804, 98702, 195334, 41737, 197745, 51877, 14209, 251678, 77484, 201661,
    209265, 135019, 132382, 248952, 101659, 14352, 181733, 4406, 250320, 78311, 251683, 122222,
    98954, 88523, 36059, 165801, 249128, 161712, 153010, 77740, 181822, 24881, 80737, 127352,
    39149, 76140, 64761, 65038, 92036, 92578, 93564, 119117, 247276, 248931, 152043, 100294,
    160639, 12181, 83760, 90034, 207223, 121291, 250294, 251706, 171153, 247335, 251716, 249329,
    147112, 65432, 247400, 177226, 251742, 85604, 247438, 247449, 247147, 201460, 206099, 11342,
    28263, 109948, 42318, 251756, 185342, 143166, 128173, 57175, 176806, 251770, 247482, 242316,
    144974, 250490, 14240, 118189, 247509, 155928, 248961, 84196, 251790, 4493, 203420, 201666,
    52594, 118256, 14644, 147973, 251797, 81473, 166470, 247614, 42835, 82660, 132129, 170807,
    251818, 106716, 251833, 154414, 249138, 123279, 12868, 161856, 161875, 162578, 249567, 251850,
    139064, 251865, 250357, 251886, 251889, 148492, 69436, 250376, 156965, 116069, 178023, 251918,
    251935, 251949, 251967, 247738, 107562, 36640, 217028, 59215, 251970, 247910, 251991, 187380,
    124701, 251002, 252012, 252023, 90810, 124815, 252043, 18692, 60562, 249907, 204863, 248283,
    252061, 252075, 250010, 7990, 252082, 252103, 250405, 248328, 252125, 252135, 252144, 252170,
    252182, 158699, 194374, 248426, 252204, 125837, 249153, 210542, 199400, 248505, 251031,
    196008, 205396, 252215, 252231, 180568, 194651, 252255, 142603, 248584, 252270, 29697, 252276]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [22264, 22308, 9503, 100633, 23203, 9234, 82216, 240, 27682, 172814, 91450, 29902, 120159,
    252295, 50731, 137162, 229975, 23938, 120269, 111080, 30041, 237736, 50299, 114859, 267,
    200154, 173115, 127968, 1038, 1463, 240192, 10642, 37374, 104109, 51662, 136960, 51129, 1161,
    64631, 76442, 76268, 164010, 213739, 215244, 2385, 3392, 133653, 80901, 252309, 65868, 222046,
    183597, 132271, 252329, 247464, 252337, 128152, 207140, 173517, 159217, 252355, 247215, 66078,
    106063, 94007, 28678, 252369, 252391, 203477, 248830, 247726, 247867, 73373, 19731, 79786,
    252404, 248452, 248594]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [46, 22264, 86782, 52738, 40792, 75441, 88416, 40335, 29902, 235950, 35661, 80346, 217, 172814,
    120211, 200154, 181325, 51129, 1463, 240194, 241624, 51005, 160924, 80487, 222026, 81025,
    54062, 64631, 91781, 11424, 133653, 252422, 28977, 83693, 3525, 132271, 128154, 207140,
    249527, 247867, 252433, 249750, 195949, 188023]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [46, 246887, 34845, 86782, 235477, 75491, 40792, 137162, 235950, 31669, 33566, 217, 200154,
    29963, 99635, 120211, 111080, 100633, 209072, 219640, 240, 267, 54062, 1463, 91781, 240192,
    64681, 109765, 128152, 241624, 250307, 14280, 104109, 1002, 80487, 91660, 81025, 41214, 76268,
    1280, 219575, 215244, 238207, 153165, 51245, 3525, 137533, 65445, 56460, 132271, 64959, 64977,
    207140, 65591, 138410, 247534, 247565, 176883, 78323, 200242, 122236, 184211, 198269, 248983,
    3720, 249595, 247867, 129767, 248212, 248452, 195949, 108399]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [22264, 22308, 144817, 52738, 27951, 80346, 172800, 50794, 29902, 82216, 240, 75441, 27680,
    80536, 252295, 91450, 88416, 137162, 240148, 50731, 229975, 235950, 252457, 87348, 82145,
    127968, 103913, 54062, 76442, 10642, 30959, 267, 51662, 160924, 80487, 51129, 1161, 64631,
    1463, 23133, 164010, 240192, 213739, 11424, 51723, 101126, 155795, 48503, 215244, 252309,
    28977, 137533, 132271, 51833, 252337, 207140, 241624, 252355, 34925, 101695, 252478, 86474,
    252369, 252489, 248830, 116796, 252433, 79786, 252404, 97065, 252497, 188023, 252517, 248594]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [54797, 27430, 34188, 75486, 164229, 49495, 163215, 164244, 54381, 75505, 143, 154, 204, 119902,
    48223, 80276, 129858, 54928, 217, 63219, 9353, 83101, 85312, 22642, 33617, 9291, 29963, 40335,
    99549, 75631, 83133, 30986, 103428, 22993, 55078, 99635, 63357, 53939, 80269, 252543, 80252,
    131710, 22742, 9508, 34207, 249176, 129434, 252544, 63678, 133620, 76027, 111869, 252569,
    129894, 49529, 83179, 86788, 173115, 41075, 102380, 31214, 136630, 63596, 100845, 202553,
    252590, 55820, 247051, 104209, 252598, 55117, 31140, 9833, 151926, 241971, 242855, 236549,
    144393, 27714, 241986, 173196, 63799, 120112, 200167, 28035, 23809, 532, 242929, 163083,
    37952, 23879, 99701, 164700, 101438, 27875, 155265, 41348, 129479, 82501, 252614, 31684,
    64726, 176323, 111969, 56150, 120564, 64414, 206028, 55498, 76516, 34465, 250441, 137254,
    23722, 250455, 31608, 64383, 35364, 64129, 28769, 28163, 127475, 54595, 31489, 10115, 236701,
    91709, 64355, 250427, 89433, 184654, 155069, 64545, 252636, 86035, 197391, 232154, 37617,
    82167, 64069, 120457, 252643, 693, 76299, 967, 86317, 252671, 103997, 51183, 83540, 252682,
    55720, 1203, 104481, 109724, 63966, 101084, 83728, 102578, 171033, 89478, 65108, 156076,
    114238, 252689, 41649, 252715, 91987, 185535, 165420, 30270, 252733, 181532, 57935, 41102,
    160924, 30209, 211798, 92115, 2485, 2627, 3501, 181655, 2733, 221591, 87062, 131954, 114400,
    181505, 57077, 247151, 39282, 232612, 41741, 82624, 185574, 202588, 252738, 105068, 92830,
    101230, 176420, 81329, 252756, 137563, 43274, 252774, 12495, 121242, 83852, 25401, 29094,
    243368, 87460, 252792, 203322, 138380, 117958, 242254, 243140, 12122, 56694, 185230, 181410,
    252813, 173740, 101510, 243311, 145858, 173755, 36166, 78112, 2505, 121303, 90072, 28932,
    50352, 243341, 2672, 188799, 2094, 231732, 66581, 185540, 137714, 252827, 236869, 51833,
    247434, 24473, 30442, 87209, 121427, 247453, 121937, 49694, 127790, 173800, 252838, 11254,
    100020, 11860, 50389, 42318, 197745, 66023, 240874, 252848, 105980, 66627, 66057, 252870,
    39368, 40502, 31935, 252891, 66726, 3598, 252897, 252923, 134244, 186058, 134269, 32004,
    90180, 2825, 181776, 58998, 252937, 252955, 128523, 177049, 223748, 32059, 170428, 202475,
    25136, 163118, 252963, 252988, 98563, 164923, 146478, 30097, 83809, 65436, 235784, 127651,
    186149, 252993, 135019, 92942, 250958, 58098, 253017, 92305, 115190, 176562, 132016, 13381,
    250837, 118256, 4587, 92387, 138222, 253030, 159505, 52043, 253048, 67996, 154354, 253067,
    3936, 253072, 24645, 4721, 243670, 42732, 106435, 121810, 145712, 171513, 147682, 147710,
    253094, 253106, 192020, 43657, 51627, 42910, 253126, 185397, 87350, 253147, 165911, 68405,
    81601, 39701, 68463, 66405, 128609, 39134, 59149, 30312, 111161, 253166, 243865, 80955, 58715,
    253176, 14280, 207255, 135180, 188726, 203138, 128300, 84223, 248927, 104028, 250478, 43397,
    122292, 207470, 253196, 43492, 13517, 105460, 37434, 3854, 128426, 177499, 177529, 154335,
    115268, 253205, 166871, 122385, 114649, 165700, 253223, 118111, 253238, 253254, 253269,
    253281, 253301, 4033, 88544, 198318, 253325, 253334, 13699, 129545, 90310, 253355, 230005,
    83977, 77650, 118941, 114823, 253374, 243734, 106625, 43688, 4211, 13989, 253390, 3152,
    153632, 243752, 67551, 32150, 138485, 201666, 43833, 101317, 83913, 253398, 250542, 165601,
    85672, 191953, 205691, 115293, 253422, 78393, 68106, 161787, 129530, 48822]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [191997, 39582, 253430, 68137, 81482, 67188, 166484, 106661, 53514, 32561, 105839, 25051,
    253445, 253465, 253486, 253489, 253513, 69071, 253522, 211111, 253540, 251201, 118500, 253567,
    253583, 87751, 244049, 253595, 32663, 253600, 253621, 253647, 139345, 139418, 161372, 178022,
    166983, 69614, 253655, 198458, 154581, 53551, 192694, 253668, 253695, 204129, 148667, 197085,
    253704, 237430, 69827, 253718, 253739, 253757, 253768, 16263, 253780, 16342, 253805, 253811,
    52236, 250581, 253829, 207965, 253849, 139617, 171866, 253871, 253872, 253889, 16509, 253912,
    212261, 253930, 253942, 202191, 253959, 94638, 182179, 253975, 208189, 94652, 253999, 113226,
    119539, 84563, 116856, 186603, 82807, 160020, 254007, 116936, 254024, 5877, 118677, 119027,
    5896, 118705, 190576, 52880, 5961, 254036, 149526, 254055, 70792, 254072, 103121, 254087,
    254103, 130579, 254115, 189373, 254131, 217060, 178720, 249750, 254156, 254162, 254181,
    254197, 242643, 204421, 254215, 71106, 90743, 236370, 254236, 212467, 250871, 59507, 247932,
    254242, 254256, 254272, 254289, 6277, 214523, 213908, 123592, 254314, 254320, 26312, 6489,
    6500, 254336, 38243, 45447, 6947, 254356, 254374, 128823, 236719, 167948, 254391, 254410,
    145106, 254426, 223950, 254442, 254453, 179033, 254474, 99321, 254482, 79356, 72317, 254509,
    7357, 72415, 254525, 18221, 72429, 103219, 248030, 254537, 245123, 254553, 132940, 162461,
    254563, 18286, 193987, 81860, 187340, 79458, 190861, 254585, 250981, 254603, 194040, 254611,
    96055, 245396, 248151, 158213, 254635, 254651, 254665, 254678, 254696, 254714, 158326, 254732,
    254748, 254765, 217914, 96398, 146573, 254781, 254790, 249944, 72882, 254809, 143740, 254818,
    61033, 61052, 96466, 79666, 254844, 237172, 202966, 96568, 254853, 241645, 184080, 254878,
    96737, 199157, 254880, 254904, 254913, 254934, 194231, 125338, 84958, 254958, 73180, 221101,
    213101, 248348, 96913, 254971, 254977, 125630, 179891, 150897, 150927, 255007, 30751, 255009,
    255025, 255054, 255068, 255087, 255099, 49233, 255119, 255127, 239621, 255150, 255163, 255178,
    255193, 158811, 255210, 151101, 246075, 213262, 107843, 255219, 141882, 255234, 73859, 250623,
    251429, 97527, 255249, 110803, 113359, 197493, 255270, 255294, 203506, 250652, 255297, 182808,
    255312, 255329, 20536, 62396, 255348, 33349, 250660, 250680, 252215, 196037, 33395, 35225,
    108230, 40107, 255372, 97731, 255387, 199511, 108401, 255405, 255416, 175067, 119552, 47449,
    255439, 255447, 110919, 255457, 255474, 202074, 255499, 113462, 250698, 255511, 255531,
    250714, 172519, 151420, 175175, 255541, 143932, 255566, 255583, 180786, 255584, 199752,
    255609, 255629, 255632, 201256, 180820, 255650, 250736, 255673, 74757, 250765, 255680, 52448,
    255711, 255721, 255728, 255757, 255760, 255779, 255803, 255811, 255836, 255851, 255861,
    248869, 255882, 255899, 255908, 255933, 255949, 255956, 255981, 255987, 49348, 40726, 188413,
    75114, 256009, 75138, 256031, 256041, 129234, 256061, 126745, 62875, 256071, 256088, 40744,
    75225, 142904, 126855, 248887, 151884, 256111, 205622, 256118, 88321, 195213, 256130, 256154,
    256168, 256189, 256195, 256218]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [12, 52899, 52513, 75426, 34144, 75441, 9123, 64, 52738, 40792, 9178, 9365, 242807, 91420,
    33566, 242787, 100772, 86782, 89228, 9235, 100685, 179, 249188, 22804, 119999, 246918, 63172,
    209096, 200154, 83317, 311, 9410, 37648, 203545, 34743, 75742, 85836, 84055, 28373, 83290,
    256228, 249201, 153567, 64396, 86018, 27951, 225693, 52528, 82049, 22611, 446, 243081, 112251,
    52573, 137343, 27986, 137324, 9541, 55339, 51020, 10232, 23607, 117999, 91660, 91022, 54062,
    64630, 76428, 170359, 91781, 109741, 165176, 92051, 28477, 138367, 147035, 78009, 134581,
    88868, 80487, 127398, 55676, 76843, 137935, 11424, 114205, 77234, 207069, 238207, 78042,
    127626, 185912, 249329, 159435, 147366, 250320, 36036, 164765, 82316, 160495, 38494, 55951,
    10253, 76442, 23693, 98634, 159384, 118915, 155649, 256246, 2406, 243415, 66552, 86072, 65405,
    4369, 152106, 243477, 80922, 36224, 226876, 24577, 43378, 176606, 243603, 2883, 93811, 53448,
    43592, 48435, 80737, 57641, 89403, 35602, 183520, 100976, 86994, 161095, 130423, 256258,
    128049, 256284, 56342, 144285, 146592, 2588, 164976, 25283, 153775, 92196, 147198, 138410,
    250490, 209265, 192246, 250312, 147839, 256295, 143316, 101659, 67693, 234941, 4406, 256317,
    84195, 14472, 143357, 14528, 256335, 3720, 88537, 2878, 115257, 30477, 166815, 256339, 13553,
    115304, 101803, 110195, 4616, 14677, 152217, 200376, 112787, 68678, 112833, 136277, 112854,
    88574, 4052, 249395, 53500, 249316, 66251, 106490, 68161, 256359, 156358, 12784, 243406,
    14938, 143275, 256369, 77708, 78673, 99019, 249148, 24881, 207332, 25931, 185808, 34044,
    94122, 102571, 176722, 105861, 207375, 25039, 249527, 256389, 249609, 94471, 249647, 256413,
    256425, 256435, 195582, 256459, 256465, 249668, 167235, 256491, 110617, 241013, 182163,
    256510, 178410, 209555, 85762, 189331, 167601, 174337, 256521, 17044, 256532, 256553, 17160,
    189348, 190655, 256572, 256577, 128702, 256600, 256620, 256625, 256643, 150041, 256670,
    124192, 256674, 145179, 256695, 36769, 256718, 249928, 256722, 256746, 154869, 256758, 155007,
    256776, 256796, 256802, 97298, 256816, 256841, 158822, 126076]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [88371, 90925, 22823, 27925, 33520, 40843, 119868, 48251, 214836, 131574, 209134, 206316, 50792,
    136150, 55042, 22668, 242768, 83520, 170062, 242876, 119716, 243002, 256859, 158937, 127326,
    48284, 100710, 129917, 243100, 243104, 76319, 137197, 55992, 131770, 64212, 23510, 28363,
    24281, 34292, 170506, 28435, 1197, 28072, 76406, 75972, 76150, 83347, 41290, 256877, 31480,
    120762, 133729, 83301, 105079, 76355, 248897, 56676, 164727, 103951, 10044, 86853, 86887,
    117889, 173338, 155221, 243127, 256893, 85331, 127968, 104962, 10265, 243067, 23047, 100816,
    91049, 241186, 98598, 219620, 1064, 35832, 63991, 103456, 10287, 76255, 790, 33860, 30336,
    2164, 89938, 65078, 225732, 256904, 98686, 256918, 211350, 2432, 103826, 92143, 172879,
    134668, 25268, 155076, 65952, 161570, 122024, 15294, 249310, 127860, 226404, 43315, 243564,
    122236, 118227, 4534, 138580, 67863, 175780, 42577, 110216, 41849, 78421, 78499, 191735,
    78586, 211380, 68801, 256932, 185376, 123176, 14923, 201580, 256958, 42932, 211434, 90390,
    166645, 211451, 220379, 39733, 67562, 161875, 249567, 15789, 37752, 154574, 256972, 244459,
    49145, 123654, 26495, 256978, 245437, 257005, 79881]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [46, 221760, 88371, 90925, 75399, 257020, 29832, 214836, 131574, 163388, 103774, 22536, 104127,
    99553, 158883, 84, 22374, 33520, 40843, 257037, 257043, 83415, 170153, 82069, 126997, 91465,
    232523, 9401, 75787, 82145, 63251, 127290, 85368, 120486, 64580, 790, 33860, 83301, 105079,
    25086, 22886, 130284, 55620, 30336, 111256, 89938, 238170, 147077, 131938, 127107, 38273,
    196708, 86646, 1352, 64154, 136971, 1029, 120432, 55778, 257069, 127706, 99725, 35894, 92647,
    176385, 111109, 161731, 211051, 257083, 211350, 68488, 243449, 25268, 163559, 185643, 189015,
    249310, 226404, 118204, 37637, 39465, 122236, 4534, 144529, 238121, 67851, 42577, 122402,
    4025, 42694, 68803, 257097, 257111, 257126, 257142, 257160, 5412, 157098, 257169, 257193,
    46775]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [46, 88371, 75399, 29832, 27485, 84, 40843, 131574, 126997, 29913, 63251, 48249, 99553, 163388,
    104127, 63517, 22374, 136150, 243002, 38273, 257037, 242876, 119855, 232523, 242770, 127107,
    82145, 75787, 127290, 22668, 90950, 176317, 243100, 366, 10544, 257203, 790, 48284, 76319,
    86004, 137197, 86646, 83301, 1352, 24281, 76150, 184858, 82069, 83156, 85331, 22886, 120432,
    10265, 170506, 28072, 89938, 111109, 131938, 164045, 144529, 67562, 11048, 10186, 136971,
    104962, 30152, 104379, 164727, 10044, 127706, 86887, 99725, 155321, 188856, 118041, 166032,
    211350, 42132, 172879, 25268, 15294, 249310, 243564, 122236, 4534, 67851, 42577, 122402,
    210009, 78586, 166936, 211380, 177470, 166645, 211451, 39733, 43781, 66454, 257097, 257224,
    249567, 257242, 257258, 257264, 257280, 257142, 192800, 157098, 186701, 257300, 123654, 6936,
    257320, 72858, 168782, 257005]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [221760, 90925, 257020, 29834, 37839, 22374, 33520, 214836, 82071, 143015, 82145, 119868,
    158883, 103774, 22536, 111647, 84, 50792, 119716, 127107, 257043, 170062, 151917, 91465,
    83520, 38273, 63251, 9401, 55042, 85368, 120033, 257203, 243104, 28016, 80546, 176317, 33860,
    127326, 76319, 196708, 137197, 257338, 28363, 105079, 64154, 75972, 29976, 126997, 246950,
    256893, 55620, 55778, 243067, 1197, 76406, 30336, 92647, 147077, 210703, 42694, 42932, 127968,
    10186, 23658, 30152, 1029, 76809, 164727, 257069, 10044, 86853, 159150, 89619, 35894, 257355,
    12979, 256904, 211350, 257362, 25268, 15294, 249310, 226404, 243564, 122236, 238121, 197902,
    25690, 175780, 110216, 4025, 68803, 185376, 190304, 14923, 256958, 257384, 257399, 103046,
    257111, 37752, 257160, 257410, 161010, 257432, 257448, 257458, 257169, 211711, 257475, 257491,
    132644, 257504, 26495, 245437, 257535]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [12, 46, 221760, 88371, 90925, 75426, 34144, 75399, 257020, 75499, 105, 9150, 34172, 75441,
    9123, 84, 22374, 29832, 91465, 232523, 82069, 126997, 33520, 40843, 22536, 104127, 82145,
    63251, 22804, 119999, 109550, 75593, 83114, 31005, 83415, 83288, 23036, 170153, 256230, 63730,
    257037, 257043, 9401, 75787, 181363, 31629, 83317, 311, 89125, 257543, 257554, 202224, 120486,
    64580, 127290, 85368, 76442, 23693, 89735, 206341, 209096, 200154, 134581, 80487, 25086,
    55913, 22886, 130284, 55739, 55620, 120432, 55778, 134939, 63987, 30204, 103460, 183180,
    83374, 159056, 185865, 92647, 176385, 111109, 161731, 122063, 31997, 127107, 38273, 1352,
    80404, 10186, 64154, 38918, 136971, 30152, 1029, 82351, 257069, 55864, 127706, 92044, 99725,
    251111, 35894, 92633, 102811, 155247, 211051, 257583, 89769, 2406, 236750, 257597, 4369,
    243449, 29005, 138410, 15223, 185643, 209265, 189015, 136728, 153199, 24577, 257605, 234941,
    4406, 118204, 39455, 39465, 122285, 243603, 238121, 166815, 67863, 257617, 156231, 203352,
    42577, 156258, 122402, 78421, 257638, 4052, 122448, 128531, 257648, 68803, 257097, 257669,
    257111, 257691, 16035, 257126, 256435, 257707, 257714, 257142, 257160, 256465, 257741, 5412,
    157098, 195660, 257169, 26101, 257747, 257770, 228220, 257776, 257193, 152820, 257800, 228978,
    179774, 46775]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [29, 22271, 40792, 9178, 179, 143036, 249188, 127086, 9458, 127184, 164765, 83301, 243081,
    160495, 105079, 112251, 66480, 119090, 256425, 256491]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [38269,29,22271,55049,22663,210016,257822]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [38271, 22271, 27485, 55049, 22663, 86646, 85331, 83301, 80315, 112251, 64526, 154114, 257822]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [38269, 29, 37839, 55049, 22663, 196708, 256893, 243081, 105079, 89529, 219929, 136649, 210016]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [12, 46, 75399, 88371, 34144, 75426, 22374, 49460, 75441, 9123, 84, 27485, 75491, 29832, 40792,
    102342, 126997, 40843, 82069, 29913, 63251, 248672, 48249, 163388, 202224, 179, 99553, 136150,
    33576, 127129, 22536, 104127, 242770, 200154, 35306, 257829, 22804, 91420, 75787, 82049,
    34769, 127107, 38273, 366, 257037, 109550, 86004, 119855, 232523, 170153, 63730, 120486,
    83317, 86646, 63172, 9410, 127290, 35554, 23231, 112251, 237736, 257845, 9458, 85331, 80315,
    22886, 104555, 76489, 89938, 83301, 120432, 76127, 30204, 23693, 153567, 114205, 251119,
    185865, 206341, 111109, 131938, 39455, 58271, 11048, 10186, 136971, 30152, 164725, 88690,
    127706, 83374, 159070, 251040, 166032, 211051, 127626, 154114, 80922, 138420, 164045, 122063,
    243542, 3125, 25941, 39733, 104919, 84051, 91660, 111569, 120411, 241186, 257069, 23607,
    99725, 185849, 118041, 256246, 2406, 130423, 226334, 256258, 211350, 66552, 176784, 173395,
    42132, 2588, 121393, 29005, 103554, 133731, 15231, 250490, 185643, 209265, 189015, 159435,
    136728, 103569, 249310, 153199, 257862, 24577, 32329, 4406, 118204, 256317, 37637, 257873,
    39465, 4534, 98954, 176946, 68533, 257897, 14661, 144529, 93811, 240421, 257617, 101332,
    42577, 257910, 156258, 122402, 177629, 257925, 13638, 257648, 256359, 133800, 43877, 15030,
    4236, 185808, 14136, 257097, 257943, 249609, 257691, 201036, 69696, 256435, 257142, 257953,
    257160, 249668, 16374, 157098, 257980, 26101, 100171, 26218, 257984, 257747, 257770, 258006,
    258031, 258038, 6936, 258060, 258069, 84867, 258085, 7748, 190868, 72858, 256746, 179620,
    168782, 257005, 97131, 33181, 158822]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [9178, 64, 164, 119999, 89228, 100778, 249188, 63517, 37648, 63135, 235650, 50236, 243002,
    34743, 131574, 83290, 86782, 242876, 10544, 257203, 243100, 236810, 77234, 86272, 9439, 76097,
    41030, 25086, 76132, 28072, 137343, 138016, 130270, 22668, 48284, 134581, 127398, 103918,
    39149, 104962, 790, 86887, 238170, 188856, 258106, 249329, 15294, 36224, 122236, 156202,
    201690, 166815, 13553, 68161, 186121, 258120, 257280, 192800, 186701, 256620, 257776, 258130,
    245220]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [38271, 221760, 22271, 9150, 257020, 91465, 127020, 235650, 83415, 257554, 55049, 134581, 38918,
    103918, 39149, 64580, 249276, 137375, 166815, 257776, 152820, 257822]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [38271, 90896, 9150, 127020, 214859, 64, 89228, 50236, 164, 9846, 76097, 242876, 39149, 243100,
    184891, 249276, 138016, 63135, 22668, 86272, 10544, 192106, 31888, 137862, 36320, 186121,
    258148, 168376, 258175, 153851, 257822]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [221760, 9178, 9150, 75593, 119999, 164, 249188, 89228, 257020, 91465, 37648, 131574, 33520,
    83415, 103918, 137343, 92647, 31997, 166815, 257554, 134581, 243081, 88868, 25086, 55620,
    55778, 164684, 64580, 134899, 92044, 238170, 92051, 161731, 147077, 249329, 163555, 14472,
    13553, 136277, 43592, 68161, 68803, 258120, 16035, 192800, 256465, 257169, 256625, 257776,
    152820]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [12, 221760, 257020, 90925, 75426, 34144, 84, 126982, 9123, 75441, 22374, 37839, 97, 29834,
    9178, 9156, 82071, 33520, 126997, 143015, 82145, 50731, 119868, 103774, 257554, 249188,
    158883, 50792, 113770, 91438, 22536, 104127, 83520, 209096, 119816, 120055, 119999, 33566,
    9401, 27951, 111535, 127107, 38273, 28016, 257043, 75593, 257338, 151917, 91465, 83415, 23036,
    64580, 311, 196708, 246918, 37648, 85368, 131653, 170093, 243081, 176358, 10491, 127184,
    256893, 89529, 55620, 109968, 258187, 30336, 105079, 55778, 117860, 134939, 76442, 249201,
    137935, 92036, 159070, 89735, 92647, 147077, 201661, 136728, 10186, 23658, 30152, 1029,
    223589, 257069, 10034, 183180, 170402, 185865, 136649, 66552, 257362, 249329, 243449, 138420,
    243542, 210703, 31997, 14894, 207308, 256958, 225845, 28369, 91022, 113795, 28425, 100816,
    51020, 127706, 164798, 35894, 257355, 12979, 188883, 257583, 130423, 120756, 258192, 65405,
    4369, 2588, 164976, 25268, 51788, 57842, 145844, 80922, 181691, 163559, 66655, 185643, 209265,
    189015, 192246, 241296, 81403, 147575, 57287, 226404, 155928, 257613, 4406, 118204, 250320,
    39455, 58214, 14472, 39465, 122236, 128340, 122285, 243603, 12670, 38033, 238121, 203162,
    14677, 156258, 159582, 42694, 43592, 257638, 114708, 257648, 34006, 68803, 82678, 114786,
    243406, 42888, 98994, 66346, 249527, 257669, 258215, 257111, 191392, 249647, 258228, 258251,
    257714, 257160, 16286, 256465, 90634, 157098, 257169, 149113, 174257, 79042, 132644, 256577,
    212419, 257504, 26495, 18073, 258266, 36769, 152820, 257800, 258276, 258301, 258312, 257535,
    258331, 258343, 258353, 73454, 258374, 194399]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [40792, 52738, 22804, 22863, 86782, 242785, 179, 111647, 9410, 27501, 119929, 118882, 119716,
    203545, 214836, 256228, 89228, 170062, 80546, 176317, 243106, 104792, 11424, 111950, 38337,
    89256, 258387, 130284, 10463, 76406, 52573, 134167, 22508, 55042, 127326, 88868, 80487,
    120543, 127968, 251612, 86853, 33860, 111256, 89619, 127626, 11665, 249310, 177288, 243564,
    43378, 112787, 132097, 112854, 4052, 177447, 107027, 161010, 257458, 211711, 256718, 179774,
    258409, 245798]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [38269, 46, 29, 34172, 75399, 232523, 37310, 119929, 170153, 202224, 22663, 80404, 80487,
    120543, 251612, 120486, 91746, 35773, 4052, 257747, 210016, 179774]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [46, 40792, 34172, 109550, 22804, 22863, 179, 86782, 75399, 232523, 9410, 214836, 40843, 170153,
    251612, 52573, 111109, 122063, 4052, 202224, 80487, 112251, 127398, 22886, 130284, 120432,
    249230, 120486, 131789, 111256, 165176, 251111, 176385, 127626, 131938, 250490, 37633, 2878,
    93811, 42577, 112787, 112854, 107027, 256435, 257142, 257741, 257458, 257747, 155007, 179774]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [38269, 80194, 34172, 37310, 48229, 52738, 86782, 118882, 22863, 164344, 170062, 258385, 120543,
    91746, 243106, 82185, 134167, 27501, 55042, 111950, 80546, 258427, 224401, 102450, 87492,
    177447, 258437, 258461, 210016, 258474, 141535]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [46, 88371, 34144, 9123, 27485, 64, 30957, 40792, 91394, 54381, 131574, 40905, 222146, 48249,
    100778, 136150, 258489, 99549, 235636, 22823, 63172, 34199, 91420, 22646, 29963, 54928, 83101,
    80537, 258507, 48284, 130018, 82049, 75657, 50236, 446, 33735, 75742, 86782, 22668, 230859,
    9458, 9410, 111056, 104207, 9613, 133620, 243002, 76319, 120112, 532, 76097, 136620, 242948,
    31140, 9833, 86646, 85331, 129917, 242853, 131042, 242876, 23231, 219491, 102380, 183848,
    91781, 23607, 790, 173241, 241186, 202551, 258516, 64396, 243100, 64545, 161231, 146832,
    158996, 86887, 173098, 31669, 84090, 50939, 101438, 104962, 109724, 76822, 28072, 250455,
    10891, 91692, 153567, 86018, 249276, 38441, 200894, 83301, 104919, 252682, 80737, 64630,
    64681, 246998, 100350, 164765, 1002, 134581, 127398, 83742, 11119, 23693, 23920, 86317, 10544,
    76039, 170506, 104468, 37617, 23510, 99610, 181391, 258533, 202245, 41136, 38494, 249230,
    91918, 76150, 209126, 48435, 91660, 38707, 136898, 41102, 103501, 112251, 10253, 76428, 63991,
    206028, 24281, 10269, 76355, 91854, 103456, 98598, 55830, 155321, 206341, 43098, 119749,
    242254, 86994, 128152, 173257, 121242, 243189, 25401, 58699, 160594, 114205, 77234, 226238,
    184637, 64888, 146584, 81214, 90034, 207223, 120945, 176771, 42132, 181505, 247453, 247151,
    39282, 203342, 57128, 197729, 215339, 258545, 185342, 183548, 258574, 25361, 130039, 65591,
    210189, 197019, 186234, 147922, 99693, 14614, 68703, 210009, 144758, 53500, 111322, 68161,
    147710, 156358, 177402, 211382, 48859, 258580, 122565, 13989, 99798, 30314, 102578, 206420,
    93590, 170547, 159096, 111109, 258602, 78016, 185900, 225732, 243287, 127626, 163114, 232401,
    66539, 243415, 173755, 2485, 144275, 101564, 252715, 134971, 28954, 121393, 243442, 243324,
    28524, 92183, 48652, 3501, 2644, 83809, 153270, 33725, 173471, 12392, 38652, 86403, 28251,
    258615, 166266, 243346, 92267, 258630, 252772, 85619, 86416, 29116, 258640, 166296, 242327,
    156099, 250490, 122063, 156123, 57216, 135155, 207257, 147839, 147366, 24577, 112453, 132407,
    207443, 42476, 37637, 233006, 36320, 58283, 181585, 3656, 101280, 32370, 4534, 258666, 248983,
    176946, 3720, 15427, 144529, 93811, 36381, 258686, 253026, 258695, 159519, 112754, 253238,
    106389, 129695, 49742, 41887, 137884, 191759, 112901, 256355, 53223, 53506, 118949, 68382,
    15558, 39733, 34044, 24179, 99049, 170962, 147746, 117889, 80841, 238207, 78042, 152043,
    207182, 98686, 256258, 98563, 57690, 258718, 247117, 41649, 2551, 153165, 68488, 121410,
    137701, 25268, 200821, 258735, 161570, 11238, 105038, 207140, 197879, 104907, 92849, 177251,
    209265, 253180, 94159, 159435, 138055, 258737, 249310, 58059, 135180, 101248, 258755, 58098,
    188722, 67689, 181733, 258780, 184931, 209292, 200264, 155341, 36029, 58823, 88537, 14661,
    58413, 2870, 258794, 249474, 84238, 258800, 84249, 191953, 132446, 258824, 115293, 101803,
    121705, 173860, 84265, 114599, 138686, 235830, 42577, 25701, 258840, 114649, 258856, 243668,
    106414, 258878, 195517, 127666, 77601, 216094, 15030, 115578, 25943, 24940, 12934, 176732,
    207375, 90982, 137460, 78112, 201553, 258889, 258905, 136702, 128182, 176835, 256295, 104028,
    14472, 122236, 80722, 98986, 232750, 90192, 253205, 93228, 138885, 101332, 13580, 68678,
    165767, 13699, 4797, 77886, 68917, 258917, 94279, 68972, 253465, 257097, 258940, 78823,
    139039, 161875, 15644, 249567, 258944, 139082, 258974, 139117, 258990]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [106953, 249571, 249595, 258999, 106992, 259011, 244075, 249609, 32663, 214461, 259026, 69506,
    107180, 139450, 69614, 244216, 206646, 259043, 5137, 154574, 107229, 259070, 154589, 5194,
    192694, 148665, 204144, 259076, 259099, 259116, 174089, 198477, 259131, 259142, 259164,
    259183, 148741, 259197, 259211, 259229, 259234, 211155, 49082, 249668, 259248, 148921, 259264,
    253851, 16374, 259293, 157098, 249739, 70253, 195655, 107502, 259298, 157143, 160016, 259313,
    17018, 49161, 162070, 70620, 259339, 107701, 259354, 163797, 52888, 189350, 259371, 244824,
    259384, 259404, 250881, 6243, 44891, 259413, 44952, 259433, 244852, 248000, 249841, 6500,
    17538, 249857, 45283, 221999, 259441, 17712, 53641, 157598, 259463, 193563, 259477, 259489,
    161471, 259511, 259525, 259548, 149940, 259560, 259577, 259591, 259614, 259616, 259640,
    233807, 259650, 7256, 259677, 259683, 124109, 259697, 259714, 259740, 174611, 259756, 46119,
    259768, 258069, 258085, 259784, 168404, 259794, 187311, 7712, 193991, 259818, 158140, 259836,
    190868, 245319, 249896, 259848, 140856, 182520, 248164, 259868, 259887, 182538, 18668, 233961,
    79549, 196687, 259902, 259914, 60716, 259929, 217875, 158326, 259939, 259954, 60761, 212931,
    217914, 46338, 249929, 201305, 256722, 60927, 259975, 256746, 259989, 260006, 205821, 7966,
    249994, 260024, 260043, 250029, 260055, 260065, 260093, 260097, 260116, 19574, 221101, 260134,
    260144, 260172, 260186, 213189, 245952, 145799, 61825, 27010, 260206, 260218, 126076, 260235,
    248452, 141869, 250623, 260240, 251445, 246172, 260264, 260283, 260296, 260305, 250095,
    260331, 189812, 260340, 260359, 260373, 260399, 260402, 246331, 260421, 260442, 208784, 97746,
    62505, 53849, 108509, 260460, 260467, 169502, 47449, 21162, 37071, 208850, 126327, 250698,
    47551, 74537, 194807, 260483, 260502, 246501, 260527, 175152, 113990, 260537, 175175, 50124,
    119682, 260544, 62745, 260573, 21397, 250231, 255541, 114014, 255632, 180820, 151655, 130940,
    260590, 199819, 126664, 196931, 260605, 260609, 260632, 260646, 250765, 129234, 260657,
    206184, 209026, 49850, 98286, 142923, 88321, 260674, 251503, 126925, 118846, 109405, 48075,
    49446, 85287]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [22308, 126989, 214794, 27430, 90896, 27588, 54873, 31052, 249188, 127129, 30986, 100633, 31005,
    22527, 164229, 80272, 33566, 75583, 179, 242770, 113809, 119999, 22637, 120, 127084, 55078,
    158871, 83156, 246920, 127142, 34743, 27565, 100725, 104143, 83133, 100642, 251508, 75849,
    99635, 246910, 52956, 232081, 34845, 322, 183239, 109740, 9439, 242984, 55117, 209111, 22804,
    242884, 9599, 22761, 85855, 164339, 28435, 9394, 55024, 120129, 35289, 242920, 170146, 88423,
    260697, 146432, 31260, 196774, 76341, 153996, 55556, 200154, 37890, 41193, 31295, 260707,
    55372, 49479, 89242, 251611, 64487, 219620, 219665, 247009, 111080, 127250, 260732, 101089,
    80793, 170359, 64069, 991, 260737, 120380, 243104, 98486, 109765, 246950, 91504, 28373,
    231683, 76406, 243039, 33694, 28769, 41339, 33709, 159314, 51692, 114344, 91894, 54062,
    155476, 234848, 118133, 171526, 57611, 103389, 39149, 91771, 120586, 23047, 1615, 48377,
    164725, 76132, 76255, 1193, 219575, 50311, 159384, 236810, 243232, 81097, 155221, 185486,
    11554, 41571, 89517, 127646, 155755, 260756, 247125, 247164, 11971, 260773, 243564, 222477,
    13523, 51531, 152219, 111301, 238229, 59061, 84006, 203722, 1565, 63911, 243067, 1416, 10834,
    75835, 10859, 136919, 160534, 1484, 64180, 56018, 76843, 33862, 249281, 170428, 160955, 34337,
    173338, 160608, 92596, 85589, 260799, 42066, 130307, 41454, 170618, 247097, 260804, 31733,
    56460, 53360, 184232, 81301, 42278, 50389, 260824, 251757, 51894, 14280, 236262, 251085,
    243788, 118199, 39417, 78323, 186242, 260835, 33765, 177497, 166830, 201391, 146003, 200376,
    41849, 24678, 173569, 66969, 66994, 13689, 4113, 53202, 191731, 78586, 200411, 12747, 251160,
    14021, 14082, 66454, 128677, 163664, 136198, 136672, 127968, 28408, 1064, 243019, 83331,
    144850, 155779, 165166, 202475, 221549, 51397, 117938, 87146, 53281, 2361, 100598, 57727,
    166110, 249467, 183063, 120782, 92736, 260850, 249080, 29005, 92771, 134668, 132245, 202494,
    243457, 24436, 243477, 137729, 56961, 133729, 57067, 38977, 64977, 41737, 11958, 240874,
    260865, 241624, 122024, 138039, 144988, 135143, 15294, 138485, 101658, 176537, 122162, 137862,
    247565, 176891, 43315, 14447, 83868, 58271, 243581, 250837, 52592, 66870, 148271, 88522,
    224880, 177350, 260889, 58859, 91093, 3816, 216010, 249349, 66919, 260905, 243643, 159520,
    58973, 132478, 260917, 260942, 48584, 121722, 243912, 106328, 110218, 165693, 88544, 170786,
    112854, 39582, 147410, 106501, 128578, 36485, 66405, 153980, 203836, 58641, 53534, 115698,
    78832, 260946, 162578, 177737, 186350, 69436, 115931, 36541, 260973, 107150, 260976, 204043,
    16017, 244240, 261007, 261013, 198605, 107421, 261024, 139875, 248841, 44765, 202855, 251340,
    251351, 251366, 256620, 249807, 178824, 178888, 249812, 88611, 6556, 29517, 261048, 261062,
    59995, 261083, 261096, 161496, 261108, 168328, 245086, 245088, 124358, 245191, 245212, 245220,
    60118, 245256, 248119, 251634, 214260, 261125, 245662, 261136, 261162, 261170, 26977, 256816,
    103306, 261192, 246152, 113982, 249036, 20561, 246305, 251573, 251482, 20932, 110893, 261205,
    261220, 261242, 210562, 47591, 151515, 219112, 180856, 180865, 237152, 175298, 188512, 109348,
    246837, 62981]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [22271, 54779, 26, 54797, 153139, 219412, 248672, 131662, 232528, 242, 129434, 83450, 137151,
    75631, 9291, 246968, 805, 190026, 80349, 30077, 261258, 13553, 242824, 127415, 10232, 1617,
    251595, 49673, 42037, 163318, 257905, 122361, 243815, 14697, 94075, 27729, 236698, 23809,
    155265, 41242, 55992, 64198, 37591, 23277, 117999, 89929, 243253, 11573, 261272, 25194,
    251148, 65776, 261282, 81247, 153591, 152123, 114401, 64959, 33754, 98718, 128136, 38678,
    104741, 128426, 3876, 106303, 166850, 102257, 112787, 261305, 77777, 104041, 251175, 165126,
    67562, 244264, 261319, 244597, 261335, 248074, 261346, 251404, 60244, 95998, 261366]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [261384, 22292, 75486, 54901, 50753, 235477, 33617, 242, 9365, 224045, 127107, 34767, 53932,
    127238, 9291, 392, 29913, 127067, 169982, 34798, 257042, 49529, 119853, 249176, 513, 176299,
    86004, 22742, 9508, 103808, 76005, 164656, 175640, 191289, 163429, 23001, 242824, 83179,
    136971, 1203, 31684, 89938, 232003, 33836, 27729, 155265, 22897, 41242, 219594, 908, 41264,
    38768, 120399, 261402, 206721, 261411, 14631, 257905, 122361, 3936, 114753, 261439, 28726,
    104768, 28142, 98513, 48389, 120432, 249247, 183520, 55992, 10442, 261455, 261465, 185849,
    226520, 181410, 252813, 252988, 261483, 31872, 2588, 118065, 252756, 173813, 66859, 237965,
    261502, 232876, 128406, 261509, 24645, 53448, 145712, 261534, 67562, 235144, 261540, 253676,
    167142, 5896, 261562, 95400, 261573, 261335, 261585, 7533, 249944, 174846, 27033, 73696,
    201146, 180563, 197558]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [22271, 26, 261384, 37272, 84, 54901, 50753, 219412, 53932, 9508, 29913, 34798, 131662, 86004,
    34767, 261613, 176299, 175640, 83450, 206929, 248672, 22742, 83241, 805, 224045, 27676, 83179,
    222190, 214884, 136971, 22897, 41242, 1617, 31684, 49673, 206721, 251148, 122361, 114753,
    164656, 48389, 236698, 88927, 64198, 55676, 89929, 89938, 261465, 185849, 261631, 261402,
    54645, 181410, 252813, 261411, 12332, 81247, 261639, 173813, 236887, 128406, 138601, 41834,
    102257, 24645, 81594, 251175, 261534, 210240, 244264, 116587, 116946, 261655, 261671, 261335,
    54267, 174846, 160889, 73622, 73696, 97845, 261693]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [54779, 54797, 153139, 235477, 219412, 29913, 89228, 217, 9291, 235965, 249176, 242, 75631,
    9365, 86004, 232528, 176299, 9729, 129434, 23001, 22742, 163425, 23809, 190026, 104768,
    155265, 805, 30077, 55498, 242824, 170988, 1617, 131369, 38768, 42037, 65703, 33754, 128173,
    192246, 4406, 14697, 81594, 55599, 127537, 56099, 98513, 27729, 236698, 51136, 249247, 183520,
    55992, 10232, 37591, 10044, 261705, 25103, 185849, 243253, 261724, 261740, 4371, 2588, 114401,
    98718, 128136, 118065, 105985, 13153, 222420, 237965, 144031, 103628, 128426, 166850, 77777,
    104041, 251175, 261744, 165126, 67562, 235144, 197297, 15789, 244264, 253676, 244597, 261335,
    7634, 245284, 245552, 249944, 245611, 79649, 246143, 108064, 250662, 182824, 237053, 246474,
    126747, 48016]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [14, 54797, 29832, 126989, 90896, 75441, 49460, 75486, 63135, 163213, 164244, 248672, 33617,
    164229, 242770, 127107, 40843, 249188, 33576, 29913, 82069, 85312, 246910, 119853, 80272,
    53928, 154, 179, 392, 55078, 9353, 9508, 129858, 163388, 200154, 80252, 23001, 49529, 169982,
    86272, 99635, 257042, 54901, 83179, 55117, 90950, 103808, 86004, 22804, 83133, 22742, 257037,
    252598, 261772, 242929, 250427, 261781, 35364, 80269, 34798, 35554, 249176, 242803, 41030,
    120023, 27861, 91709, 261455, 214368, 127290, 22886, 260732, 112106, 23722, 64355, 163429,
    9439, 75884, 64487, 50954, 63799, 127706, 56089, 52971, 64069, 184654, 155069, 222190, 184852,
    260707, 56099, 103997, 89541, 30165, 76843, 76489, 89938, 261465, 236810, 261801, 185486,
    2302, 130423, 66552, 28726, 160916, 10115, 103918, 39149, 30152, 251611, 55620, 120432,
    120586, 1203, 249247, 104481, 111569, 120411, 64800, 159384, 261819, 210051, 261828, 211051,
    173740, 243311, 249467, 155755, 171196, 261844, 2588, 38968, 261858, 252827, 80922, 164045,
    37671, 243788, 257897, 106282, 53448, 67095, 215580, 24744, 122584, 14136, 136198, 136971,
    114344, 183520, 88927, 164725, 232154, 165176, 170428, 185849, 253166, 188856, 51397, 98655,
    23998, 258106, 12246, 12263, 77300, 56748, 56319, 101510, 261880, 261740, 28932, 12339, 29005,
    261897, 31888, 146977, 243341, 154303, 41664, 185540, 53360, 56464, 31756, 65997, 211779,
    130321, 105980, 14280, 192268, 103569, 15294, 39368, 101658, 153199, 137862, 115149, 251081,
    261907, 115190, 39417, 66859, 58271, 2789, 232876, 118256, 66893, 253398, 261921, 13513,
    85672, 51537, 155344, 48584, 122385, 110218, 12676, 105525, 165700, 48606, 177371, 257633,
    111301, 39582, 156584, 106490, 257648, 4211, 251160, 261947, 39701, 105839, 43029, 202737,
    78796, 66454, 115698, 253522, 257943, 261962, 261979, 244049, 253621, 203276, 257234, 113149,
    253676, 257280, 260993, 257142, 192800, 261988, 257980, 16509, 26101, 100171, 186701, 178617,
    5896, 44765, 257984, 149524, 261562, 262005, 261573, 258038, 261335, 258130, 262017, 261083,
    262040, 261585, 261108, 128899, 84867, 179259, 262058, 262072, 179464, 254748, 254777, 79666,
    154899, 46718, 262094, 46891, 229122, 262106, 262127]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [214794, 127020, 27430, 120, 9365, 27588, 127067, 158871, 63283, 33566, 9291, 33836, 34743,
    127084, 104234, 158855, 34845, 246946, 109740, 50753, 83156, 55024, 183239, 134828, 76132,
    127129, 88423, 242920, 226092, 112085, 41339, 120380, 42066, 251508, 91504, 63911, 170359,
    155476, 219665, 28769, 55299, 243232, 173338, 209222, 200233, 84006, 57611, 31005, 1565,
    28142, 48389, 91771, 28408, 100925, 10859, 136919, 76255, 33694, 137606, 98554, 262137,
    131376, 262152, 247390, 133729, 122024, 216010, 122361, 121722, 106328, 78477, 118133, 171526,
    58641, 260973, 204043, 256413, 244242, 212193, 192959, 254272, 178824, 6556, 59995, 245191,
    245220, 248119]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [38271, 90924, 75399, 9150, 84, 217, 63219, 127020, 27588, 143, 127084, 34188, 50753, 236618,
    232523, 9291, 40335, 33836, 63283, 33694, 76299, 104127, 89228, 85832, 91504, 226092, 213701,
    28769, 41339, 31005, 127129, 120564, 136919, 76127, 37952, 170519, 236603, 211798, 192106,
    2505, 247390, 262172, 133731, 78477, 48875, 81601, 127924, 186121, 254272, 258006, 258148,
    262185, 258060, 258175, 33181, 158822, 262198]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [38271, 90924, 84, 217, 127067, 127020, 158871, 27588, 85533, 64560, 127084, 232003, 246920,
    100725, 50753, 63283, 81059, 120380, 251508, 34845, 33836, 236618, 33694, 41339, 86705,
    127129, 91504, 145501, 206929, 213701, 262214, 31005, 85832, 224315, 10150, 120564, 91771,
    136919, 88690, 76132, 236603, 262137, 195319, 2505, 247390, 262172, 191946, 122361, 121722,
    78477, 114753, 48875, 81601, 84006, 127924, 118156, 178824, 59995, 258060, 262231, 245220,
    228719, 262198]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [75399, 27430, 127020, 84, 34188, 49495, 217, 143, 127084, 89228, 85533, 99553, 9291, 37648,
    104127, 34743, 64560, 33566, 63283, 246946, 85832, 202224, 83156, 76132, 40335, 252543,
    241971, 109741, 137343, 164, 200167, 104555, 170359, 120486, 122153, 84006, 120564, 63966,
    28435, 76255, 37952, 117999, 213701, 28769, 137606, 78009, 231439, 262137, 211798, 226334,
    2505, 262152, 146478, 262172, 133729, 252993, 243564, 105460, 78586, 81601, 256413, 254272,
    256620, 258006, 254336, 262185, 59995, 258060, 17955, 262231, 245191, 245220, 190861, 158822]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [22271, 22292, 261384, 37272, 90896, 126989, 84, 63135, 31042, 50753, 27588, 127067, 31005,
    54901, 158855, 100725, 53932, 127129, 242770, 29913, 119853, 9508, 127084, 127142, 113809,
    127107, 164229, 246920, 75583, 37854, 55023, 179, 127290, 120, 232003, 80272, 261613, 163388,
    246910, 40843, 34767, 22742, 251508, 31023, 88423, 34845, 75849, 158871, 91504, 322, 262245,
    145501, 242929, 183239, 55556, 248672, 54873, 224045, 34798, 176299, 103808, 83179, 35289,
    83357, 31684, 89236, 86004, 175640, 11074, 260697, 56099, 33694, 120023, 164670, 76341,
    112106, 219665, 41339, 214368, 120380, 89146, 232081, 52956, 49479, 55024, 9439, 55299,
    222190, 9394, 56124, 136971, 120586, 41242, 144850, 28435, 252636, 10491, 118133, 1565, 28142,
    91771, 41193, 82351, 83331, 170359, 76132, 81059, 64435, 236810, 262266, 128578, 114753,
    63911, 48389, 27857, 251611, 114344, 120432, 28408, 22897, 10838, 120411, 64487, 243019,
    160532, 48377, 89938, 261465, 92596, 51397, 206721, 185486, 42066, 261411, 155755, 262214,
    38968, 243477, 247164, 122032, 148026, 138601, 146003, 51531, 41834, 122361, 106328, 177371,
    78477, 39582, 4113, 106490, 53202, 24744, 122584, 262282, 84006, 3152, 53017, 203722, 100642,
    136198, 31295, 260707, 10150, 75884, 75835, 183520, 80793, 1064, 10859, 136919, 88927, 1484,
    37946, 164725, 56018, 1535, 207047, 111161, 2223, 185849, 93535, 243127, 221549, 85589,
    261402, 260799, 114305, 2302, 235974, 87146, 65762, 12159, 83761, 170618, 252813, 102621,
    249467, 127646, 226362, 251148, 249080, 82617, 262293, 12339, 2588, 29005, 247390, 31888,
    262310, 261858, 202494, 24436, 260804, 31733, 12369, 53360, 65997, 104845, 232027, 81301,
    260824, 99663, 262333, 11971, 147788, 173813, 260865, 57195, 207422, 103569, 15294, 101658,
    12630, 137862, 12645, 181583, 3816, 58874, 261921, 13513, 198278, 33765, 166830, 261509,
    262337, 260942, 191726, 48584, 121722, 3936, 165693, 24645, 88544, 29227, 145712, 105607,
    41898, 118383, 59061, 39701, 122836, 14109, 261534, 58641, 210240, 118156, 94290, 68982,
    161112, 69075, 257943, 235145, 262359, 207667, 262368, 253676, 257280, 260993, 236132, 262395,
    262413, 107421, 262427, 5896, 44765, 202855, 261655, 261671, 261335, 262433, 204614, 261585,
    133887, 261108, 54719, 124356, 124405, 60118, 245256, 145214, 262455, 262477, 251644, 198820,
    228719, 153726, 179240, 179259, 262490, 251003, 124721, 262503, 187477, 179321, 125426,
    174846, 160889, 20204, 27033, 97845, 27097, 262515, 74733, 180865, 197538, 237152, 197558]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [22308, 214794, 37301, 219412, 119874, 22527, 64622, 153996, 206929, 80349, 27565, 55117,
    242920, 170146, 9599, 100633, 246946, 127250, 120399, 164339, 1617, 76255, 262537, 152219,
    127968, 170988, 27883, 1615, 160955, 173338, 160608, 155221, 243457, 54612, 56667, 144988,
    13523, 262556, 260835, 41849, 112854, 23801, 106501, 78586, 153980, 235153, 244264, 245086,
    245191, 251404, 262561, 47591]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [38271, 14, 29832, 85312, 75441, 127165, 55117, 206929, 75486, 49460, 82069, 129858, 23001,
    127250, 120399, 22804, 83133, 63283, 86272, 236618, 80269, 261781, 10115, 22886, 120564, 1203,
    111569, 262172, 31756, 155903, 105980, 14280, 191946, 59023, 53448, 4033, 128541, 261947,
    127924, 105839, 228299, 245191, 251404]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [37301, 22527, 75486, 27617, 64622, 27565, 22794, 86272, 127165, 55472, 80349, 127031, 55117,
    250427, 206929, 120399, 82069, 22993, 127250, 9599, 236618, 100633, 164339, 28418, 111569,
    76255, 154078, 25206, 173495, 59023, 127206, 120564, 1615, 28754, 236603, 209812, 160955,
    196205, 160608, 155221, 65219, 261828, 56493, 50389, 101211, 144988, 112571, 262590, 253400,
    191946, 13523, 260834, 205691, 28311, 41849, 23801, 48875, 262599, 244264, 262017, 245191,
    262615, 251404, 262635, 194689, 262650, 199877]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [214794, 29832, 22527, 75441, 75486, 27565, 249188, 153996, 55472, 83133, 250427, 206929,
    246946, 34883, 63283, 55117, 1203, 191289, 100633, 22804, 129858, 23001, 127250, 120399,
    82069, 164339, 103997, 76255, 262537, 28769, 173495, 56667, 160916, 127968, 23809, 160955,
    173338, 160608, 155221, 261828, 261844, 56464, 50389, 241624, 144988, 105980, 14280, 152219,
    41849, 53448, 78586, 167142, 245191, 245220, 262561, 108565, 194689, 261242]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [75426, 214794, 27430, 75441, 75486, 54797, 9178, 30986, 164229, 249188, 179, 75583, 242770,
    83133, 33566, 22804, 55078, 34743, 83156, 217, 9291, 104143, 23001, 89228, 22742, 200154,
    129858, 99635, 9365, 49529, 63678, 104234, 104209, 27975, 49479, 83179, 246950, 134828,
    242884, 38768, 242984, 176299, 9943, 109741, 55117, 86004, 55285, 85383, 31684, 249176, 22761,
    63653, 40990, 1203, 28435, 35661, 242807, 503, 242920, 76341, 41193, 89433, 262659, 55498,
    242929, 28373, 10859, 10287, 252588, 10044, 137324, 109765, 76516, 103997, 22897, 100925,
    112085, 64355, 163429, 120211, 120380, 184852, 243083, 28035, 37890, 155265, 51136, 131770,
    144850, 183175, 27986, 256877, 160916, 80487, 127968, 27729, 91890, 55992, 30165, 89564,
    170359, 91709, 191289, 247164, 55712, 249247, 54062, 164727, 76132, 76255, 76843, 117999,
    76406, 173338, 24341, 53360, 42318, 197745, 88868, 164700, 55951, 10232, 33862, 64069, 64800,
    92051, 117958, 11554, 130423, 65889, 3525, 56460, 133729, 247125, 190234, 185574, 11320,
    137838, 262672, 51894, 192246, 14280, 234941, 4406, 115190, 134269, 66870, 166645, 32150,
    159314, 23809, 183520, 55676, 159384, 170428, 253166, 249450, 252988, 243311, 249467, 66552,
    53344, 131936, 185912, 4371, 2588, 262152, 147112, 154303, 2094, 152106, 87062, 56554, 38977,
    128136, 42278, 33939, 114262, 118065, 235784, 252756, 122024, 185601, 13187, 248953, 176883,
    43315, 251081, 36302, 83868, 248927, 243564, 134244, 186242, 2802, 14631, 256335, 105460,
    262695, 110195, 29178, 152217, 200376, 41849, 165700, 262706, 200386, 249395, 66994, 156584,
    147410, 106490, 78586, 118133, 32059, 77777, 81594, 84006, 211451, 92504, 262724, 102571,
    57611, 66454, 67562, 35863, 165176, 111161, 185849, 65108, 155221, 85589, 98655, 131902,
    161095, 188883, 23979, 2408, 252813, 100598, 145858, 92115, 190116, 28932, 48532, 134668,
    231732, 243477, 56464, 56493, 2733, 57137, 50389, 240874, 241624, 105980, 135143, 15294,
    36224, 39368, 40502, 138485, 93065, 200233, 260773, 14447, 84195, 78323, 43378, 250513,
    250837, 247218, 224880, 154207, 250542, 15440, 85672, 128426, 154335, 243912, 3936, 122399,
    105497, 78393, 106339, 135310, 53448, 136277, 88544, 112854, 78499, 68137, 66251, 145712,
    4211, 185808, 93422, 181842, 153980, 39134, 78796, 261744, 262750, 253445, 250856, 249542,
    115698, 253513, 69055, 243972, 262761, 235144, 94357, 87751, 262780, 209392, 262796, 107091,
    37752, 260973, 249647, 222780, 253655, 256413, 256425, 244242, 253676, 257280, 175916, 16271,
    261015, 139875, 160070, 160861, 160090, 250871, 256620, 249807, 262005, 95400, 88611, 123654,
    208487, 6556, 262805, 59995, 45447, 262821, 237668, 160263, 245191, 245220, 262837, 245284,
    187340, 204795, 262854, 254585, 196478, 158182, 96210, 254696, 228824, 249944, 249978, 61033,
    73071, 84958, 250049, 256796, 256816, 262873, 262127, 155448, 73859, 246112, 255249, 36924,
    141996, 213281, 262882, 262903, 250662, 229548, 97770, 20962, 86767, 74411, 261205, 108565,
    110919, 246439, 246454, 262922, 262930, 175133, 250714, 250184, 151432, 151515, 205540,
    262948, 126503, 196571, 151763, 21696, 126747, 262974, 48016, 136872, 188551]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [54779, 90896, 113809, 119868, 127129, 100633, 29913, 22527, 27588, 27565, 119999, 100725,
    80276, 235965, 104109, 242824, 55024, 52956, 9729, 164466, 129434, 130270, 129479, 209096,
    34845, 183239, 50830, 146432, 250774, 104191, 231683, 34292, 55299, 232081, 75631, 103389,
    85855, 260707, 23047, 56018, 76564, 153996, 155091, 104768, 260732, 101089, 1064, 55884, 805,
    247009, 991, 31480, 89938, 260865, 246918, 91504, 137197, 200167, 63581, 127537, 185215, 1565,
    243067, 248897, 1193, 250792, 41264, 64435, 33709, 236810, 130307, 131804, 49933, 57877,
    121127, 101658, 52592, 146003, 51531, 106320, 68355, 136198, 56099, 1416, 64487, 219620,
    80793, 136919, 83331, 64180, 219575, 86972, 98486, 165166, 249281, 243232, 81097, 160608,
    51397, 207069, 38785, 41609, 57727, 155755, 51245, 92771, 137729, 114401, 33754, 184232,
    64977, 81301, 41737, 76990, 11971, 189032, 186163, 243581, 118221, 88522, 177497, 13553,
    166830, 201391, 66919, 243643, 121722, 165693, 251160, 14021, 136780, 251551, 78832, 197297,
    69436, 115931, 36559, 261007, 5809, 247785, 244597, 178824, 178888, 7634, 248212, 245437,
    245552, 245611, 245662, 79649, 237502, 26977, 103306, 246143, 250069, 262976, 246305, 251573,
    110893, 210562, 246474, 47591, 263004, 246837, 129341]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [14, 34188, 90896, 163215, 49495, 40843, 29832, 119999, 29913, 63251, 82069, 143, 33576, 22374,
    164244, 40335, 169982, 54901, 33617, 252543, 83290, 246910, 9353, 85312, 127107, 90950,
    129479, 35364, 154, 130270, 80252, 83317, 250427, 80276, 322, 257037, 252598, 241971, 10442,
    76564, 151926, 35554, 23722, 31480, 89938, 236810, 119855, 209096, 103389, 155091, 137197,
    41030, 56099, 185215, 64487, 37952, 251119, 78009, 263014, 25931, 163388, 131710, 127290,
    200167, 136971, 103918, 63911, 89403, 30152, 120564, 120432, 120411, 63966, 232154, 261465,
    188856, 89478, 211798, 173740, 2505, 249329, 31888, 185540, 250478, 98954, 243603, 90180,
    216010, 166815, 37434, 13553, 106282, 110218, 121810, 90310, 110330, 32581, 43029, 253522,
    211111, 253621, 257234, 257264, 250581, 253829, 212193, 249722, 16509, 178617, 263036, 254336,
    262231, 263042, 262106, 158811, 158822]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [126989, 29832, 90896, 54873, 113809, 100633, 54901, 127129, 29913, 31005, 40843, 22527, 27588,
    120, 224045, 119999, 75849, 80272, 392, 119853, 127084, 22637, 33617, 242824, 34798, 246910,
    169982, 127107, 9394, 34845, 55024, 9439, 129479, 85312, 9508, 183239, 127182, 322, 119716,
    252598, 164466, 104191, 252569, 28142, 91771, 153996, 164339, 136630, 251611, 23047, 260737,
    91504, 513, 103808, 155091, 260732, 114344, 64487, 35364, 250427, 55299, 991, 89938, 236810,
    238229, 257037, 28726, 56099, 1565, 136971, 48389, 243067, 89541, 10834, 10442, 232154, 51183,
    64435, 261465, 249281, 243232, 160608, 81301, 11971, 260865, 137862, 146003, 51531, 106328,
    232081, 103389, 136198, 260707, 36125, 10115, 63911, 39149, 120432, 120586, 28408, 136919,
    56018, 127706, 250792, 261455, 41264, 33709, 98486, 225697, 170320, 155779, 130307, 144158,
    155755, 29005, 38968, 261858, 65997, 64977, 173495, 11860, 173813, 37671, 118199, 39417,
    88522, 148026, 58859, 33765, 166830, 201391, 66919, 121722, 165693, 25729, 24678, 128578,
    253349, 251160, 14021, 43029, 136780, 210907, 253522, 115931, 253621, 257264, 260993, 198605,
    182067, 157239, 178824, 258038, 261335, 7533, 245654, 125426, 103306, 180606, 47467, 263068,
    263087, 237152, 197558, 175298]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [34188, 29832, 100633, 52738, 22568, 119868, 49495, 75505, 22527, 224045, 75608, 80276, 33617,
    235965, 85312, 40335, 143, 214836, 55024, 75631, 91049, 34292, 35330, 64726, 80252, 127326,
    22611, 119716, 129434, 252569, 129479, 86035, 154, 209096, 243104, 252598, 83420, 83258,
    104191, 23047, 64487, 232154, 64180, 250427, 31480, 131710, 100710, 136630, 104481, 63966,
    35364, 240229, 119999, 170146, 241971, 84055, 89403, 1197, 153593, 90180, 232081, 85836,
    137197, 151926, 63581, 1644, 104768, 91022, 98531, 31659, 89938, 249281, 207069, 101230,
    11971, 87460, 250470, 51531, 14677, 249316, 249426, 90310, 243849, 251551, 14152, 246918,
    200167, 28363, 127352, 56099, 243067, 1064, 250441, 118901, 86972, 98634, 243234, 160608,
    89478, 12979, 256904, 173740, 2505, 249329, 243341, 185540, 165420, 56534, 33752, 232612,
    41741, 243508, 11860, 136994, 51877, 137568, 143316, 66726, 250830, 243581, 118221, 247572,
    88522, 256339, 37434, 13553, 166830, 205691, 243617, 67996, 166871, 154354, 110216, 173573,
    121810, 129545, 200411, 253355, 112886, 263096, 68801, 32561, 25931, 94122, 77829, 105861,
    25051, 253522, 197297, 115931, 253621, 263113, 250581, 110617, 16509, 157239, 244597, 26312,
    254336, 262231, 263042, 263134, 245437, 245552, 79649, 158811, 246143, 250069, 250633, 262976,
    201152, 110893, 113462, 151420, 263004, 246531, 108806, 250736, 263144, 263165, 129341,
    221402]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [221760, 75426, 90925, 75441, 37839, 52738, 30959, 9178, 63152, 143, 214836, 230859, 119868,
    119904, 50792, 242785, 91479, 75631, 31062, 27925, 246918, 249168, 33566, 54932, 9353, 22642,
    40335, 127143, 409, 127326, 88416, 27951, 229975, 118882, 52528, 76085, 89228, 85836, 55042,
    40905, 127184, 37648, 120071, 242884, 109615, 129434, 119716, 137197, 200167, 242943, 258387,
    252295, 50886, 196708, 256893, 9835, 100710, 241971, 242853, 170062, 263168, 170093, 188625,
    173115, 112006, 54062, 51020, 33860, 86939, 100816, 252588, 127370, 235950, 957, 86018,
    243106, 196746, 197391, 86853, 76184, 104296, 246999, 164700, 127968, 155465, 63966, 64497,
    99957, 250441, 11074, 76406, 249201, 64396, 91746, 263199, 48435, 1644, 105077, 225845, 55720,
    109741, 31659, 31668, 263212, 88868, 160495, 80487, 127352, 101084, 10859, 89556, 76442,
    252643, 80546, 40457, 98531, 232154, 1197, 263224, 64212, 263239, 181325, 33879, 10642, 82316,
    164684, 262537, 75972, 206308, 80737, 91022, 27729, 112085, 243081, 160924, 36127, 55951,
    170359, 103460, 64414, 28363, 243071, 248897, 63991, 56089, 219620, 1617, 159150, 89735,
    248765, 138380, 100976, 3319, 201462, 243163, 243175, 81329, 137563, 92265, 137935, 11424,
    165148, 11440, 101450, 81146, 12979, 243763, 83689, 3525, 196801, 56460, 24451, 87062, 247434,
    41741, 82624, 197452, 263258, 57139, 260822, 11365, 215356, 143166, 51877, 262672, 133692,
    85619, 251770, 25417, 90145, 263276, 263281, 159448, 249492, 197902, 216045, 101803, 243617,
    67996, 4616, 4632, 175780, 260917, 163638, 114631, 112787, 77650, 177149, 87348, 171033,
    155675, 260791, 92647, 102600, 65263, 146904, 188753, 210051, 173721, 263304, 188883, 211040,
    211970, 12181, 23998, 12263, 211798, 252963, 137434, 101540, 145551, 92143, 76576, 249329,
    65432, 177226, 32252, 153761, 181655, 80695, 165420, 243477, 51833, 185287, 252337, 263316,
    121513, 38821, 190234, 25361, 263330, 12458, 11406, 263358, 81352, 137568, 28580, 58697,
    87460, 242312, 77484, 163559, 92908, 102450, 138055, 135155, 240844, 122115, 143322, 241296,
    263361, 250914, 226404, 66744, 181733, 189088, 4432, 230912, 78311, 52584, 14472, 31997,
    181585, 43403, 143357, 93127, 243603, 36036, 13517, 33774, 24612, 50477, 177573, 14673,
    211869, 106295, 263381, 87310, 177376, 42694, 263402, 43592, 159589, 4725, 243668, 263408,
    252478, 171561, 67196, 25805, 143275, 256958, 166564, 25836, 191788, 148199, 173338, 207069,
    24347, 171104, 28006, 257075, 87031, 211350, 2432, 25207, 1981, 185912, 247369, 263436,
    134668, 164976, 30097, 41485, 185535, 191669, 152924, 132271, 230876, 195334, 243508, 242297,
    104707, 222293, 207400, 161675, 234927, 111187, 101659, 247509, 57287, 156191, 4406, 250500,
    84219, 250320, 42476, 112660, 3635, 122236, 147607, 118217, 250478, 159246, 248983, 118256,
    122288, 256331, 3697, 159519, 25657, 206460, 243891, 13580, 57519, 68668, 4005, 177007,
    166395, 136285, 29201, 48822, 206471, 53189, 14825, 105539, 253438, 154370, 53500, 138730,
    129547, 133783, 119786, 112886, 165787, 118388, 68803, 215580, 67161, 207308, 42888, 50004,
    263447, 249148, 24881, 263464, 24378, 56315, 261483, 137714, 137780, 56518, 240277, 58715,
    250490, 249310, 242704, 58120, 248961, 154305, 14528, 261920, 30477, 122385, 42668, 165746,
    253355, 263479, 166462, 34006, 216094, 263488, 211415, 243925, 249527, 253465, 78874, 262761,
    263517, 192550, 250357, 4949, 251889, 43899, 52183, 15789, 244098, 263529, 209394, 32663]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [257111, 190402, 37752, 148528, 263540, 222723, 263552, 263582, 157022, 263597, 116069, 139369,
    263614, 213992, 249647, 263617, 263643, 166994, 263649, 44082, 148665, 258228, 263674, 263680,
    257708, 263701, 257160, 70025, 70047, 244319, 244321, 139588, 5290, 16271, 253780, 250581,
    256972, 263727, 174156, 204248, 253849, 175922, 162841, 263734, 263758, 204267, 262415,
    263764, 263789, 162862, 263801, 263814, 263824, 263847, 263871, 214009, 252489, 263887,
    253938, 263889, 263918, 263933, 204318, 253983, 167601, 263945, 263959, 263976, 263991,
    264004, 217028, 103121, 264020, 264044, 190654, 264062, 240594, 264071, 152332, 178711,
    244733, 217060, 256572, 256577, 264093, 160162, 264100, 264124, 264131, 264144, 162956,
    103172, 206227, 264163, 193292, 103199, 249786, 247939, 44878, 71306, 211210, 100536, 264189,
    264206, 133869, 178911, 264220, 239022, 6454, 264230, 264255, 259463, 208539, 259473, 71658,
    264264, 6947, 7005, 244967, 140647, 132873, 145155, 256695, 193913, 217701, 264280, 264300,
    201843, 264305, 152953, 140876, 140883, 200515, 145447, 264327, 18586, 264347, 72678, 60562,
    217965, 264357, 264382, 125198, 46534, 264394, 264406, 264426, 264432, 184479, 264449, 264479,
    264480, 264507, 19375, 239380, 264517, 264535, 250047, 125338, 213068, 250049, 264557, 222097,
    206895, 125530, 264569, 85022, 19671, 179868, 260144, 260190, 264576, 264606, 19781, 264618,
    258343, 264632, 264651, 145484, 73454, 264667, 264687, 258374, 264695, 264715, 245925, 47133,
    264722, 49237, 264749, 141869, 264757, 136473, 246112, 264775, 199303, 260264, 246187, 248505,
    62311, 205396, 260399, 250680, 260442, 36985, 264786, 189886, 252231, 264810, 108259, 264819,
    108291, 180568, 108332, 250155, 53849, 175067, 260467, 264841, 255499, 261246, 21232, 250698,
    239945, 264856, 260502, 250714, 113494, 172557, 264867, 151472, 119686, 260573, 126464,
    250231, 264883, 264897, 151592, 264921, 264930, 180786, 264956, 180820, 264961, 264983,
    151713, 151755, 264993, 136046, 265022, 265031, 250736, 265042, 260613, 47743, 265069, 260632,
    265081, 52448, 265091, 265114, 265120, 265145, 200024, 142732, 255958, 265165, 265168, 265199,
    30873, 265209, 252276, 109258, 265221]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [9110, 49471, 27588, 54797, 80194, 214794, 27787, 48174, 179, 91438, 83133, 98402, 83114, 22568,
    49495, 48219, 91420, 75608, 249188, 83520, 63407, 22804, 137151, 80346, 143038, 103428, 28105,
    246950, 63172, 80536, 203545, 98399, 22487, 235965, 30986, 172800, 91450, 54910, 22993, 75532,
    29902, 50223, 31087, 85872, 225893, 64631, 38337, 242963, 134592, 151926, 119999, 104207,
    265240, 9853, 27975, 170173, 34292, 75776, 63374, 83420, 145491, 183163, 80378, 130021, 9691,
    55230, 170110, 240148, 63927, 34306, 265258, 209096, 136672, 120619, 77153, 51005, 100270,
    22581, 242824, 103913, 50277, 98598, 219683, 64435, 91834, 553, 129442, 56195, 23259, 76428,
    82167, 265265, 100911, 34524, 243102, 250932, 64599, 83156, 76194, 84055, 10872, 28072,
    118901, 38527, 223612, 265289, 54595, 76782, 104768, 222026, 51140, 91781, 164010, 240194,
    42551, 84276, 132533, 109567, 120543, 51129, 1416, 91049, 10463, 35832, 170510, 56016, 10044,
    82232, 114146, 85401, 98634, 104792, 243228, 243253, 243127, 112364, 247276, 43126, 132228,
    83510, 252329, 121084, 98702, 11342, 14209, 152994, 15294, 156222, 121687, 148154, 53480,
    243692, 66249, 77630, 78621, 265300, 10015, 49893, 10265, 120586, 1049, 51152, 55676, 41200,
    23920, 248707, 219577, 91729, 52971, 788, 185427, 101126, 117889, 202475, 238272, 92578,
    104814, 100275, 109904, 78024, 143134, 207223, 121289, 91030, 251716, 25241, 28977, 65451,
    128136, 101594, 28263, 39322, 42318, 258545, 127853, 251678, 135115, 144974, 189008, 13153,
    243520, 248927, 147940, 260882, 122993, 166826, 43520, 243643, 67971, 110216, 41853, 105497,
    119257, 265312, 106360, 106386, 88558, 173573, 211361, 171489, 106490, 191735, 42835, 87659,
    82457, 257384, 92459, 13950, 51668, 37890, 104962, 76218, 55884, 188676, 37589, 10287, 80593,
    265340, 170428, 221526, 66464, 265352, 65703, 160639, 257583, 12993, 98686, 184183, 185269,
    100598, 250294, 120762, 251706, 243415, 262214, 252422, 56846, 243457, 247400, 265369, 56464,
    137756, 166181, 265376, 130480, 87040, 56534, 247147, 206099, 165507, 197745, 243204, 247482,
    241624, 122024, 201661, 189032, 189047, 186163, 250958, 248952, 14354, 222420, 13357, 57326,
    176883, 43313, 36288, 231772, 243564, 201666, 99776, 87492, 88536, 36059, 83913, 177497,
    13553, 32441, 265392, 243815, 132480, 216077, 127872, 13661, 66974, 66176, 262706, 68127,
    166412, 148162, 249415, 13689, 138962, 161807, 249434, 265418, 110264, 166438, 78584, 12735,
    67116, 147724, 48859, 265426, 42910, 211399, 170928, 123279, 148220, 161856, 162578, 243957,
    251850, 69098, 243989, 265449, 115870, 265468, 251886, 265484, 69436, 115998, 265493, 265519,
    265535, 203290, 16365, 244396, 190498, 70353, 248830, 116796, 244527, 265538, 71001, 265556,
    265575, 191321, 193843, 256674, 251989, 187380, 124701, 256718, 251002, 252023, 90810, 124815,
    18692, 8185, 8387, 265587, 46687, 239394, 265603, 265624, 265638, 245744, 265654, 252404,
    26869, 19806, 245798, 46981, 97015, 245857, 245873, 97065, 248426, 47184, 265667, 210542,
    205322, 188023, 199400, 246198, 188184, 265695, 189871, 180533, 218982, 265702, 246474,
    242638, 246531, 126515, 265723, 130936, 27209, 21644, 21680, 142603, 252517, 188374, 246711,
    265735]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [29, 75385, 22264, 27430, 40872, 50758, 50731, 35557, 170178, 27680, 133620, 31816, 22637,
    99549, 217, 143055, 203575, 23176, 127, 64239, 265752, 112854, 89242, 101413, 55830, 117999,
    252457, 265762, 89495, 65969, 114707, 66235, 106501, 136315, 123109, 38707, 10116, 28035,
    27875, 23864, 131770, 144860, 56038, 10232, 23133, 213739, 243234, 56253, 133653, 80901,
    65794, 188938, 42216, 251742, 163243, 188805, 221590, 51457, 85604, 220101, 42278, 11940,
    65611, 4033, 238143, 68161, 68187, 112909, 110272, 68195, 265786, 153010, 42932, 123240,
    251833, 244410, 161141, 244551, 179801, 189688, 179936, 158699, 194374, 252204, 151617]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [80218, 40774, 34188, 75854, 219411, 100663, 63219, 27680, 242807, 83151, 38273, 109533, 109582,
    22676, 217, 75702, 143015, 91360, 236, 31088, 257036, 83179, 34207, 151919, 137162, 197257,
    257338, 22742, 9508, 210834, 9979, 28718, 185091, 111515, 120215, 99643, 89242, 49529, 1029,
    104481, 64726, 30336, 119944, 75646, 38707, 27875, 63779, 23864, 55889, 34898, 119570, 86973,
    35314, 105016, 224330, 155896, 93045, 138899, 121810, 114707, 66235, 132513, 184580, 159314,
    265795, 131671, 100860, 55778, 100925, 35602, 131770, 23697, 104353, 11419, 164798, 163443,
    65266, 130423, 146478, 2672, 188799, 258905, 114262, 29094, 197463, 203244, 138470, 147529,
    112622, 138222, 2883, 154354, 211917, 122551, 42932, 93376, 265818, 240470, 16350, 265828,
    113226, 249750, 265845, 265858, 95803, 154840, 265875, 205806, 265891, 179801, 187647, 252497,
    250088, 180676]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [75385, 27430, 40872, 100663, 50758, 143015, 86782, 9291, 217, 104143, 34207, 27680, 99549,
    242807, 257338, 170178, 197257, 242911, 133620, 99643, 9508, 120211, 28035, 23176, 159314,
    27875, 203575, 64239, 76516, 89242, 51662, 55830, 181355, 35314, 51397, 89495, 51457, 11935,
    209265, 256317, 136315, 211828, 55599, 127537, 265795, 38707, 10116, 34849, 100925, 35602,
    91890, 131770, 144860, 164727, 117999, 113835, 146877, 164798, 243234, 152750, 207102, 2408,
    130423, 221590, 220101, 42278, 114262, 138470, 122926, 241325, 191379, 78323, 66870, 4033,
    110272, 265786, 153010, 42932, 211630, 123240, 251833, 161875, 240470, 244159, 16350, 244410,
    244551, 95063, 249750, 244741, 244778, 179801, 245888, 172799, 73869, 142015, 230479, 246301,
    194651, 180865, 255836, 265906]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [29, 22264, 80218, 37562, 22374, 75854, 219411, 50758, 109582, 22742, 143015, 31088, 35557,
    257338, 109533, 303, 197257, 185091, 31816, 241155, 50731, 9508, 104226, 203575, 83151, 38382,
    49529, 137296, 104150, 1029, 63779, 23864, 55830, 64726, 265762, 224330, 251742, 138899,
    66235, 28704, 131671, 10116, 91928, 23133, 76843, 213739, 30336, 11419, 164798, 137972, 92615,
    105016, 56253, 143189, 2672, 188799, 130478, 155896, 12409, 197463, 138222, 173522, 211917,
    118349, 68195, 211828, 251833, 106750, 93376, 113152, 244410, 113952, 265845, 265934, 265940,
    265858, 8268, 265961, 179801, 265977, 265995, 266006]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [12, 27430, 29834, 49471, 80194, 9123, 126982, 34188, 27501, 164250, 163215, 50731, 63219,
    49495, 83520, 38273, 33520, 179, 113770, 143015, 126999, 129858, 75532, 151917, 48219, 109578,
    75505, 249188, 75702, 103428, 29963, 22742, 85312, 103774, 209096, 131710, 99643, 83179, 236,
    111950, 22993, 257036, 75854, 49529, 120033, 151926, 210834, 257338, 119999, 30986, 9508,
    104209, 257043, 534, 75966, 89433, 120087, 23722, 252543, 31088, 131653, 34207, 9361, 89256,
    146732, 38583, 104353, 64355, 241042, 85368, 129442, 55620, 266017, 91709, 35364, 120215,
    38337, 1022, 50277, 230680, 173196, 91854, 1484, 257069, 82167, 137296, 29976, 252636, 86035,
    77153, 252671, 34849, 155287, 55676, 81058, 258187, 30336, 11419, 104792, 247276, 242236,
    266043, 2588, 80922, 184580, 41094, 120543, 10186, 103913, 22886, 236701, 251612, 55778, 1416,
    100925, 1203, 113795, 28425, 104481, 65010, 98634, 137616, 159096, 266051, 2326, 247322,
    130423, 147232, 66552, 2505, 243449, 243341, 2094, 29038, 56464, 252329, 135115, 81403,
    210703, 105365, 2883, 138666, 93962, 138686, 105525, 12760, 66346, 51668, 222026, 1029, 35602,
    91932, 10034, 37617, 164798, 111161, 89619, 92051, 202475, 65703, 50349, 207102, 56694,
    242257, 257583, 164210, 258427, 128018, 144931, 243311, 90029, 249467, 121289, 195319, 207105,
    165343, 162719, 36166, 11665, 28524, 266065, 48652, 13027, 121022, 258893, 231732, 144298,
    251678, 121608, 144974, 201661, 252993, 203244, 266094, 58098, 66719, 112622, 3598, 248927,
    210763, 58214, 243564, 186058, 122285, 266111, 87492, 88536, 83913, 257626, 156222, 249370,
    200376, 156258, 253234, 129530, 191997, 165766, 13699, 265418, 24716, 232185, 78584, 266118,
    67095, 90310, 266131, 240994, 42835, 118941, 253106, 111365, 166484, 257384, 78706, 105771,
    115471, 69071, 253522, 192583, 265468, 253621, 191392, 266156, 15937, 237430, 258251, 116211,
    257714, 16350, 161010, 16355, 257424, 266175, 257458, 257169, 211711, 149113, 208189, 113226,
    244527, 79042, 266187, 134342, 184006, 254103, 254119, 254197, 162936, 266204, 266216, 193401,
    266233, 157532, 6860, 152792, 266253, 154840, 266263, 205806, 8185, 266275, 46609, 265891,
    265587, 179801, 258312, 258409, 266298, 258353]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [27588, 37310, 54797, 80346, 242807, 214794, 91360, 28105, 22785, 91420, 217, 75646, 203545,
    143038, 83233, 27904, 31087, 83152, 64631, 219411, 246950, 63360, 225893, 134855, 10463,
    91438, 130021, 80299, 80378, 136898, 34514, 265289, 109904, 91450, 76194, 49893, 76428,
    164010, 219683, 55457, 54595, 117889, 243253, 92068, 133755, 78621, 132533, 83114, 10015,
    131671, 100860, 51129, 76218, 249247, 35832, 41200, 23920, 223612, 2225, 39174, 78076, 120762,
    266306, 11208, 144946, 43313, 132422, 42551, 84276, 216077, 249434, 66235, 110264, 123279,
    69098, 243989, 107203, 266324, 167235, 244396, 251002, 254651, 239394, 245744, 26869, 245798,
    47184]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [38269, 88370, 257020, 34172, 22374, 9291, 33617, 37310, 214794, 54381, 143038, 75486, 219411,
    86833, 91465, 217, 83101, 75646, 22785, 120457, 223612, 22536, 75738, 86782, 76194, 80299,
    151959, 265289, 54595, 83114, 91438, 56150, 117860, 23468, 35568, 163083, 41200, 78076,
    266350, 120756, 3501, 224401, 252827, 132422, 119241, 253094, 78650, 177447, 258461, 258266,
    124241, 36769, 254651, 258276, 258474, 258331, 266359]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [257020, 54797, 37310, 22374, 75486, 164229, 9291, 54381, 143038, 86782, 22607, 158883, 217,
    9410, 22536, 203545, 23538, 91420, 22785, 75738, 83152, 257554, 246950, 10463, 83101, 80269,
    31140, 64630, 52573, 22863, 120112, 76428, 109968, 64580, 43483, 78621, 56150, 109724, 34292,
    35832, 163083, 10232, 151959, 54595, 2225, 147035, 39174, 252988, 266350, 120756, 38952,
    266306, 3501, 51788, 252827, 15294, 115190, 110216, 253254, 253094, 167235, 36769, 256718,
    254651, 258276, 266376, 84958, 245744, 258331, 266359, 26869, 245798, 205132, 255087]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [38269, 88370, 22374, 9291, 91360, 37310, 28105, 214794, 22607, 23538, 143038, 119944, 63178,
    219411, 22487, 22785, 30164, 34514, 91450, 75646, 31087, 86833, 23731, 223612, 265289, 91438,
    76194, 120143, 241155, 151959, 24436, 83114, 75738, 99940, 63877, 56150, 51129, 223589, 10463,
    35568, 41200, 78076, 266350, 266306, 252827, 31756, 132422, 138899, 119241, 222481, 66235,
    110264, 253094, 78621, 78650, 192050, 228093, 124241, 251002, 245744, 258331, 245798, 205132]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [34144, 27588, 54797, 9123, 34188, 27430, 40792, 83133, 49495, 179, 249188, 75608, 83520, 91420,
    30986, 119999, 103428, 203545, 246950, 9291, 217, 235965, 99643, 86782, 9508, 209096, 85312,
    22993, 242807, 83179, 252544, 83233, 252598, 22761, 22581, 49529, 83156, 134855, 104207,
    35314, 242963, 197257, 131589, 64630, 151926, 257338, 111895, 240229, 64726, 34207, 242846,
    27975, 111836, 104481, 34292, 35599, 9365, 9817, 80378, 63927, 120619, 250427, 104285, 76516,
    534, 84055, 1064, 202551, 164727, 23920, 27986, 64599, 55498, 252671, 63779, 249247, 136898,
    91709, 163425, 34514, 29976, 120215, 136672, 112249, 23809, 27875, 91890, 55992, 37589, 83365,
    83347, 137324, 41094, 134581, 38707, 104962, 51136, 131770, 76428, 11111, 81058, 64355,
    111515, 11342, 252674, 100925, 10463, 35832, 10232, 55676, 91781, 10044, 28072, 117889, 80839,
    121291, 50389, 240874, 127398, 101438, 10253, 117999, 788, 82167, 65010, 165176, 112364,
    243140, 248931, 90034, 207223, 120762, 2588, 98702, 12392, 232612, 11274, 130039, 127853,
    266396, 138410, 209265, 252993, 40502, 222420, 256317, 248927, 14923, 43688, 104768, 28035,
    35602, 76843, 98634, 111161, 202475, 78042, 171095, 39174, 249450, 147083, 2408, 130423,
    173740, 90029, 86072, 147112, 146478, 243341, 56464, 80922, 56534, 181505, 128136, 56561,
    42278, 114262, 112372, 118065, 127651, 29094, 241624, 122024, 251678, 138037, 189047, 14280,
    15294, 252870, 243520, 197989, 93045, 67693, 43313, 42483, 250513, 88523, 91093, 135253,
    43520, 249370, 115304, 252937, 42551, 200376, 132480, 110216, 253254, 121749, 249316, 66251,
    106490, 191735, 90310, 263096, 265786, 78621, 185376, 211828, 191763, 67267, 77708, 257384,
    42932, 132533, 164798, 137637, 92051, 253166, 89478, 243127, 104814, 50349, 56694, 266406,
    12159, 98686, 101510, 249467, 243415, 145391, 92115, 146592, 82416, 198156, 4369, 121393,
    188799, 243457, 66581, 2733, 197729, 42318, 197745, 152994, 189032, 250312, 13153, 36224,
    13187, 250958, 205701, 3598, 176883, 231772, 243564, 43378, 186058, 134269, 201666, 243803,
    133755, 175740, 2878, 2883, 138580, 250542, 106196, 177499, 13553, 205691, 152217, 154354,
    78393, 173883, 127874, 195501, 129530, 4033, 253325, 13709, 121810, 166438, 200411, 118941,
    243406, 170885, 32537, 211399, 185397, 211630, 78706, 68974, 94290, 156738, 197053, 253513,
    249567, 69098, 265468, 87751, 139249, 253595, 266416, 250966, 249624, 244090, 259026, 240470,
    212050, 154589, 265493, 70103, 16350, 161010, 249668, 253829, 167235, 256491, 244396, 266446,
    70353, 36623, 266452, 244488, 249750, 152364, 90743, 266473, 6264, 266480, 254314, 208463,
    149713, 254336, 249871, 256670, 256674, 152792, 266506, 266523, 250981, 124701, 256718,
    266263, 18692, 245437, 265875, 266537, 239394, 245744, 73180, 266558, 26869, 245798, 47011,
    174898, 29612, 266574, 73465, 141652, 255099, 172799, 255127, 189772, 73869, 99436, 130192,
    85064, 74139, 250660, 246331, 33395, 97779, 250142, 99902, 266585, 266602, 266613, 250184,
    62731, 47605, 143932, 266625, 265723, 266651, 246601, 111800, 213558, 21644, 47759, 266660,
    266684, 266691, 250765, 151763, 255836, 208956, 265906, 246698, 49372]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [75385, 80194, 63407, 48251, 91438, 98402, 143015, 22568, 214794, 98399, 22804, 22487, 48223,
    104143, 37855, 89242, 63374, 29902, 242911, 164389, 133620, 22508, 82501, 200154, 31087,
    225893, 222165, 55230, 185076, 63581, 10872, 28435, 55457, 50223, 99549, 109567, 170173,
    77153, 91049, 219577, 858, 34306, 226068, 159314, 129442, 56195, 243019, 10287, 203575,
    265265, 41290, 64435, 30336, 165507, 63172, 76194, 76319, 120112, 104191, 55599, 10015, 81025,
    10265, 76355, 170510, 10666, 119570, 247009, 38527, 104792, 190111, 251716, 266715, 42226,
    250812, 14354, 88536, 243692, 211361, 249426, 82660, 51668, 34849, 120586, 50277, 98598,
    23259, 56016, 41200, 188676, 248707, 120398, 250932, 265340, 185427, 243230, 243253, 92578,
    65703, 238207, 247087, 12993, 250294, 76710, 222046, 247400, 252329, 221590, 51457, 247147,
    101594, 206099, 28263, 109948, 14209, 186163, 58063, 248952, 14447, 243581, 88558, 173573,
    112854, 166412, 171489, 13689, 110264, 12735, 42835, 87659, 41970, 252369, 162578, 243957,
    91172, 251886, 244159, 16365, 16787, 247726, 244551, 95063, 244741, 71001, 244778, 247994,
    123654, 95573, 193843, 251002, 90810, 245888, 205322, 188023, 188184, 246301, 188267, 266727,
    246531, 27209, 180865, 40167, 21680, 246709, 181222]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [12, 75486, 80194, 164244, 164229, 33520, 29834, 22804, 143015, 82145, 54381, 126999, 113770,
    84, 163215, 83101, 236, 75854, 63219, 80269, 256228, 75532, 129858, 29963, 38273, 120033,
    82501, 23722, 75505, 22508, 131710, 311, 89433, 48223, 85872, 104209, 257043, 31140, 23697,
    858, 55117, 131653, 35364, 41290, 30336, 104792, 151917, 200154, 109567, 226068, 76319, 89256,
    34849, 81025, 50277, 163083, 92036, 147035, 93261, 12784, 103774, 80252, 85368, 120112, 57641,
    10186, 56150, 1029, 251612, 49893, 55778, 109724, 28425, 37617, 11419, 89619, 65108, 127626,
    258427, 36166, 3501, 2094, 252827, 135180, 155928, 66726, 24577, 3936, 165700, 216077, 253281,
    112854, 4052, 78584, 12760, 266750, 122621, 105771, 253522, 253621, 161372, 69614, 253655,
    107203, 237430, 69992, 257410, 257424, 266187, 266253, 79356, 36769, 194071, 84958, 205132,
    176080]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [75486, 29834, 98402, 64, 22527, 48251, 164229, 154, 22568, 83151, 75583, 48223, 63219, 104143,
    129858, 83101, 54381, 131574, 63374, 99549, 23047, 28435, 30080, 31684, 131710, 48284, 225693,
    243002, 133620, 76027, 155069, 82501, 75505, 200154, 243102, 104209, 170146, 170120, 63581,
    50277, 91049, 37617, 248707, 89433, 41290, 80252, 129917, 100845, 1203, 109724, 23722, 85383,
    22804, 83420, 31140, 57641, 28373, 170506, 133659, 66726, 50223, 75742, 76319, 55117, 104191,
    200894, 159314, 91660, 104468, 64681, 30336, 185427, 238207, 252774, 83852, 14209, 135172,
    110195, 106320, 165700, 243692, 256359, 28670, 243830, 252369, 63172, 120112, 1002, 24281,
    34849, 10265, 10287, 250455, 243035, 120398, 159384, 243253, 92578, 65108, 127626, 243311,
    36166, 252715, 42132, 172879, 2094, 252827, 51471, 38977, 247151, 11238, 11254, 65488, 185574,
    243346, 65591, 144501, 186163, 58063, 248952, 12630, 90180, 3720, 166830, 29178, 253205,
    173860, 42577, 3936, 114651, 105497, 112833, 253281, 173573, 112854, 111322, 68137, 145712,
    78586, 147710, 230005, 81482, 12784, 266754, 256369, 106661, 99019, 243957, 253522, 253621,
    244159, 69614, 237430, 256459, 116430, 266777, 244551, 95063, 244778, 123654, 79356, 254934,
    84958, 205132, 176080, 266796, 189783, 246301, 188267, 62475, 266727, 126264, 110893, 175175,
    246531, 201256, 40167, 255650, 266810, 221313, 75098, 181222]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [49471, 29834, 80194, 27787, 63407, 98402, 75854, 91438, 143015, 83114, 33520, 22568, 214794,
    80346, 83151, 22804, 54910, 48219, 75702, 151917, 143038, 137151, 63219, 89242, 31088, 75532,
    236, 38273, 75776, 31087, 38337, 63374, 82501, 129858, 22742, 225893, 100761, 85872, 104209,
    243002, 164389, 63581, 76027, 100860, 51129, 34306, 9853, 100845, 103913, 91049, 100911,
    76194, 137162, 210834, 226068, 129442, 222026, 50277, 23722, 89433, 265265, 55457, 30336,
    104792, 121687, 257043, 184580, 10015, 131671, 34849, 1029, 10265, 155287, 51152, 23697,
    83540, 37617, 247009, 11419, 185427, 243253, 92578, 28263, 165507, 14209, 87492, 243692,
    211361, 249434, 50223, 109567, 77153, 103501, 51668, 120543, 236701, 49893, 55778, 1416,
    76218, 257069, 41200, 219577, 104353, 10666, 119570, 38527, 250932, 170255, 164530, 80593,
    257583, 247322, 147232, 162719, 251716, 82617, 252329, 11254, 206099, 121525, 197463, 144974,
    189008, 248952, 105365, 266829, 122993, 265392, 253205, 106386, 173573, 266833, 66176, 166412,
    171489, 110264, 12735, 42835, 87659, 41970, 138789, 105771, 243957, 253522, 253621, 265519,
    266849, 257410, 16365, 266777, 70993, 266873, 251002, 179801, 258312, 187647, 199388, 188184,
    266881, 180676, 242638, 266896, 142498, 252517]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [29, 40774, 80218, 37562, 80194, 49471, 22374, 27501, 48160, 219411, 214794, 91360, 83114,
    75854, 27904, 22487, 109582, 91438, 83520, 143015, 151917, 22742, 143038, 80536, 63407, 38273,
    49495, 63178, 75608, 104108, 27761, 249188, 85368, 80346, 119944, 48219, 303, 103774, 75532,
    33520, 109533, 9508, 91450, 75821, 130021, 31087, 54910, 28105, 85872, 76194, 203559, 120143,
    534, 225893, 265256, 50731, 27787, 83151, 31088, 197257, 210834, 49529, 183163, 256867, 64726,
    242824, 257338, 185091, 91692, 9691, 34849, 223612, 146732, 28704, 63927, 266017, 219683,
    241042, 34514, 120344, 265289, 50223, 29902, 22581, 38337, 63360, 55457, 137296, 75776, 63774,
    1029, 1416, 23864, 34292, 37589, 184654, 257845, 42551, 10015, 100860, 51129, 120619, 10463,
    30164, 76428, 55864, 188676, 247009, 104792, 161233, 265392, 138899, 131671, 38579, 103913,
    222026, 49893, 55778, 76218, 28425, 50277, 63779, 51156, 55884, 91729, 114146, 30336, 11419,
    100275, 247276, 109904, 65703, 224330, 247322, 243415, 24436, 155896, 252329, 11342, 143202,
    83913, 132422, 67971, 138666, 93962, 200376, 265312, 173522, 266833, 243692, 118349, 211361,
    249434, 66235, 232185, 92417, 78621, 114823, 166530, 265300, 172800, 77153, 51005, 99940,
    1022, 51668, 1049, 35602, 23259, 266916, 41200, 91928, 10287, 23920, 10044, 219577, 52971,
    41405, 164798, 82528, 253166, 161588, 266941, 155221, 221526, 104814, 238179, 242236, 65688,
    265352, 105016, 78024, 166023, 242257, 160639, 257583, 78076, 144158, 130423, 258427, 2417,
    147232, 185269, 143134, 131098, 121289, 91030, 162719, 262214, 190116, 28977, 241264, 11699,
    128111, 188799, 251742, 56464, 121084, 155912, 76726, 114329, 28263, 101044, 114378, 258547,
    165507, 241209, 14209, 197463, 223646, 58214, 181756, 243564, 202667, 192365, 247572, 87492,
    88536, 138222, 266944, 177497, 154354, 101816, 68053, 266973, 253234, 106386, 173573, 68127,
    223729, 165766, 219869, 121810, 265418, 110264, 12735, 147724, 86380, 122551, 266979, 77630,
    253106, 89059, 192050, 192371, 123279, 106750, 93376, 266993, 177891, 262780, 267012, 191392,
    36569, 240471, 267038, 207805, 267049, 198479, 265535, 16350, 161010, 16365, 139702, 110649,
    116796, 113226, 244527, 266204, 267069, 228093, 135444, 267084, 267098, 178825, 267107,
    189477, 182359, 267127, 266873, 265845, 265934, 100206, 95803, 204989, 267144, 265891, 265587,
    265961, 179801, 265977, 267167, 205048, 252404, 169047, 245857, 245873, 267177, 97065, 180037,
    267190, 267206, 246474, 180676, 242638, 118796, 265995, 267230, 21560]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [9110, 27588, 127015, 50758, 145392, 22568, 49904, 34306, 241155, 127, 98385, 83420, 151926,
    80378, 265240, 98402, 83152, 553, 86973, 9853, 35832, 55830, 91918, 66249, 51662, 104962,
    155273, 82232, 117889, 238272, 92578, 243127, 100598, 88883, 109817, 57326, 13553, 67922,
    243815, 110216, 106360, 53480, 24699, 191735, 211399, 240511, 244410, 17679, 26869, 46981,
    158699, 21680]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [38269, 12, 29834, 129858, 9123, 54351, 151926, 241155, 34188, 126982, 126999, 85312, 99643,
    553, 86973, 119999, 30986, 22785, 111950, 86833, 252543, 120087, 56150, 236701, 55620, 113795,
    104481, 266350, 195319, 261416, 3598, 248927, 2883, 128426, 203354, 222481, 105597, 78650,
    111365, 166484, 229056, 26869, 158699]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [27588, 29834, 22568, 9123, 34188, 98399, 179, 34306, 112046, 30986, 89433, 241155, 83152,
    34273, 22785, 151926, 104481, 111515, 98402, 119999, 85312, 99643, 553, 86973, 126999, 9853,
    252671, 35832, 91918, 54595, 121525, 109817, 41094, 28035, 104962, 117889, 238272, 92578,
    243127, 266051, 2326, 249467, 42318, 57326, 3598, 176883, 248927, 2883, 110216, 66249, 191735,
    265828, 17679, 26869, 245798, 267238, 266651, 130936]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [127015, 22568, 34188, 242675, 49904, 98385, 63288, 111950, 54351, 112046, 127, 100697, 151926,
    89433, 241155, 86973, 126999, 99635, 553, 265240, 86833, 98402, 9853, 113795, 120400, 35832,
    109900, 200820, 121525, 105597, 267256, 56150, 35568, 82357, 82232, 85542, 238272, 154111,
    92578, 243127, 146888, 266051, 145391, 42318, 136940, 57326, 39481, 67922, 119241, 4684,
    106361, 191999, 53480, 222481, 68137, 222597, 191735, 267273, 244410, 95657, 266298, 26869,
    267292, 158699, 267307, 267238, 214577]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,7,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,5,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,7,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,5,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (0,4,4) (-4,3,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,3,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,1,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,3,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,1,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (0,4,4) (-4,1,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,7,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,5,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,7,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,5,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (0,4,4) (-4,3,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,3,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,1,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,3,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,1,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (0,4,4) (-4,1,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (0,4,4) (-2,1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-1,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-3,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-1,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-3,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (0,4,4) (-4,-1,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-5,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-7,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-5,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-7,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (0,4,4) (-4,-3,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-1,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-3,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-1,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-3,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (0,4,4) (-4,-1,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-5,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-7,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-5,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-7,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (0,4,4) (-4,-3,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (0,4,4) (-2,-1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,7,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,5,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,7,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,5,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (0,4,4) (-4,3,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,3,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,1,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,3,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,1,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (0,4,4) (-4,1,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,7,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,5,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,7,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,5,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (0,4,4) (-4,3,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,3,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,1,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,3,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,1,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (0,4,4) (-4,1,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (0,4,4) (-2,1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-1,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-3,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-1,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-3,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (0,4,4) (-4,-1,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-5,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-7,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-5,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-7,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (0,4,4) (-4,-3,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-1,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-3,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-1,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-3,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (0,4,4) (-4,-1,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-5,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-7,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-5,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (0,4,4) (-8,-7,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (0,4,4) (-4,-3,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (0,4,4) (-2,-1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,0,0) (0,1,1) R01.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,0,0) (0,1,1) R01.union 0 :=
  done0

end Sun273568.Quad.Geo6.R01.NegX
