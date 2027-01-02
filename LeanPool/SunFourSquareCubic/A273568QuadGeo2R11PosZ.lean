/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R11Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R11.PosZ
/-- Packed bitset 0 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask0 : Nat := sunMask% [
  "c454ff9f111d988f0d80f00fffffff82400d82f0fdffffffb1335dg13/11ffdcc44fdf44f4fb1f91d881ff",
  "dd1131f824f0dffffffe6f4fff8a4ffa0g10/a22ag14/bf33ffe1a0fffffffff22fffec66fff22fffb13bf",
  "fa8f0fff3b1ffb3f1ff88f40b88f009b8fc098af009ffffff8af20fa8f2f9ffffffb9f35989f009fffffff",
  "cfff9ccfc4f88ff4bb9f91988f009ddf5fd9bf1f9d6554f924f199aad0ffff119fffffff201299241f9fff",
  "fffb33319d3ff0dfffffff20ff9de454f9a0f8bb319199a33f9d3911992410ff2722b8240fbbae62b93f31",
  "fffffff82400b8240fbffffffb3f31bg14/6ffbcef46fc64f4fb3f91bfffffff7711b82400fff1f0fff0f2",
  "dff8f0dg14/0f0dff4ffdffffffff7fffff1f0dffffffff0ffdff4f4dff0f0fff9f9dffffffff5fffff6f4",
  "da2323bffffffbaa63ba2f63fffffffe667ffe6f6ffffffffb3333bg13/32ffbeef67fff2f3bb33b3bbaba",
  "bbf33f3feeeg220/272afc444cf99d59f82f08fffffff9240afc040ffffffffb9fbff8141fffffffff54ff",
  "fffffff804fffb15b9f8f538fd1519f82468fb1155baa27fbfffffff0f409fffffff2262fd444fdffffffb",
  "13719810c1ffffffff00ff9ffffffc44f4ff11d19881429d1151fffffff88148b880f0999840da8f419fff",
  "fff8a140daaf6ffffffffbd3f1ff90699g12/dc444f991f9bffffffcc5ffddbfd198a542990110b9009499",
  "a850f90f189g12/b263fbffffffb13319ff454dfffffff8fffbffffff904f0g13/d111599af9c98210fbf0",
  "f2f99995f9a2f2fbffffff8f00f9f242f9ffffffb133f98100f9g12/ef66ff889ffff999f98910ffd131f9",
  "fffffffff44fdff44dddf44dg12/dff44ddffffdfffffffdffddf5f64dfffffff7ffffddf44dd5ff4ff5fd",
  "5fddf5cdd5f55fd7f44d8f9fcb8f8f099fffc98fff89ffffff8f0f098f4ff9ffffffff3f1dcf4f4fffffff",
  "ff4ff9df5f5daf2fabbf1f198f1f0ddf1f19afff2b99999f9111199f951991f199ffffff9311199151f9ff",
  "fffff9731d911119fffffff99ff9ff777f9f9f9bffffff9f1119d11119ffffffb333fb8000899884298ff0",
  "0bffffff8a004d8040f9ffffffb1331d81000bfffffff13ff9dc444d800f1bb15d198e1209d555fd824049",
  "8f508f80519f9dd48dabf2afffffff82109d9050ffffffffb1739da732affffffff01ffdcc5cfdfffffff1",
  "199f8a908ddf319f82588dg12/da841990f019ffffff83000982f2f9ffffffb133198f0009fffffff22ffb",
  "cc444d800f8bb11939889009df1119a240098f100f999119dcc44d8ff009ffffff8200098040f9ffffffb9",
  "7319ef444dfffffff00ff9cc44cd880f0fb119199d115bd1111f82401d80504b80004998844f80f049ffff",
  "ff8280499151fdffffffb13759810049fffffff00ff9cc44fd802f5bbb7b7bf898cbd15559d35359c0102f",
  "a00029989429c0f0f9g12/9f51f9ffffffbf337991002dfffffff00fffcc446d800f2bfffffffcdcedd311",
  "3982402f80101b80000999c6098ff009ffffff82010bc444fdffffffb13319f11119fffffff00ffdcc447d",
  "80ff2bb11919881009d9111fa24019"]

/-- Packed bitset 1 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask1 : Nat := sunMask% [
  "c454ff9f111d988f0d80f00fffffff82000d82f0fdffffffb1331dg13/11ffdcc44fdf44f4fb1f91d881ff",
  "dd1131f824f0dffffffe6f4fff8a4ffa0g10/a222g14/bf33ffa120fffffffff22fffec66ffb22fffb13bf",
  "fa8f0fff331ffb3f1ff88f00b88f009b8f4098af009ffffff8af20fa8f2f9ffffffb9f31989f009fffffff",
  "8fff9ccf44f88ff0bb9f91988f009ddf5fd9bf1f9d6554f920f199aa50ffff119fffffff201299241f9fff",
  "fffb3331993ff0dfffffff20ff9de454f920f0bb319199a33f9d3111992410ff2722b8240fbbae62b93f31",
  "fffffff82400b8240fbffffffb3f31bg14/6ffbcef46fc64f4fb3f91bfffffff3711b82400fff1f0fff0f2",
  "dff8f0dg14/0f0dff4ffdffffffff7fffff1f0dffffffff0ffdff4f4dff0f0fff9f9dffffffff5fffff6f4",
  "da2323bffffffbaa63ba2f23fffffffe667ffe6f6ffffffffb3333bg13/32ffbeef67fff2f3bb33b3bbaba",
  "bbf33f3feeeg220/272afc444cf99d59f82f08fffffff9240af8040ffffffffb9fbbf8141fffffffff14ff",
  "fffffff804fffb15b9f8f538fd1519f82428fb1151ba227fbfffffff0f409fffffff2262fd444fdffffffb",
  "1371981041ffffffff00ff9ffffffc44f4ff11d19881429d1151fffffff88140b880f0999840da8f419fff",
  "fff8a140daaf6ffffffffb9371ff90619g12/dc444f991f1bffffffcc5ffddbf5198a542990110b9001099",
  "a850f90f109g12/b263fbffffffb13319ff454dfffffff0fffbffffff900f0g13/d111599af9c98210fbf0",
  "f2f99995f9a2f2fbffffff8f00f9f242f9ffffffb133f98100f9g12/ef66ff889ffff999f98910ffd131f9",
  "fffffffff44fdff44dddf44dg12/dff44ddffffdfffffffdffddf5f64dfffffff7ffffddf44dd5ff4ff5fd",
  "5fddf54dd5f55fd7f44d8f9f8b8f0f099fff898fff89ffffff8f0f098f4ff9ffffffff3f1dcf4f4fffffff",
  "ff0ff9df5f5daf2f2bbf1f198f1f0ddf1f19afff2b99999f9111199f951991f119ffffff9311199151f9ff",
  "ffffb1331d911119fffffff99ff9ff777f9f9f9bffffff9f1119d11119ffffffb333fb8000099884298ff0",
  "0bffffff82000d8040f9ffffffb1331d81000bfffffff13ff9dc444d800f1bb119198a1209d555fd824049",
  "8f108f80119f99948da3f2afffffff82109d9050ffffffffb1339da332affffffff01ffdcc54fdffffffb1",
  "199f8a108ddf319f82508dg12/9a841990f019ffffff83000982f2f9ffffffb133198f0009fffffff22ffb",
  "cc444d800f0bb11939881009df1119a240098f100f911119dcc44d8ff009ffffff8200098040f9ffffffb1",
  "3319ef444dfffffff00ff9cc444d800f0fb1191999111bd1111f82401d80104b80004998844f80f049ffff",
  "ff8200499151fdffffffb13359810049fffffff00ff9cc44fd802f5bb33b7bf898cbd1115993535980102f",
  "a0002998942980f0f9g12/9f51f9ffffffbf333991002dfffffff00fffcc446d800f2bfffffffcdcedd311",
  "3982402f80101b8000099986098ff009ffffff82010bc444fdffffffb13319f11119fffffff00ffdcc447d",
  "80ff2bb11919881009d1111fa24019"]

/-- Packed bitset 2 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask2 : Nat := sunMask% [
  "cf74ffff37dffdbfff9ff7bfffffffdf75df8bfefffffffff937dg31/bg36/ef6ffedg12/7g17/37g15/eb",
  "fffff7ffffbffffbffffffdg16/dff59bfffcdffffcdd9ff5bdg12/bffffdfffffffff7d9g17/bg22/dbg2",
  "2/dfffbdfffff5f9g12/9ffdfdffffffffb7fbg24/dg13/bffbg15/efffffcffffffff9g11/dffdfffffeg",
  "12/dg19/efffffcfffffbffddg129/bfbbfffffffff7bbfff7g28/bfbg22/7g250/7fbfff66fffff7bfeff",
  "7g10/7fffeffeg28/7fffffffffaaffffbg131/ef3d9bff3fd9fff5fdfffffdffffffdff5ddbg37/7fdfbg",
  "32/79bfc3fd9feb7fffcf5fdg14/7g10/93ff9g13/efffbfffffffcg30/7ffffcfffdfdfffdg14/7ffffe7",
  "g10/dg22/ef6fffccg11/dg342/7ffbf93ddffdbffbfffdbfffffffff7ddffd7dg31/bfdffdffbfffffffd",
  "dfff3ffbg135/6ff9df5g10/75ffbefefffffffffd77g15/e7fffff64ffbfffffbffdg27/dfdddfff7ffff",
  "f7ffffffffdffdfdff7g29/7fffff7ffdfffffffffddffd7fdg20/a26fffdb4ff88fff9ffffffdff5fff97",
  "ffdfffffff977f9g19/d7dfdffffffbffffffdg18/bcffffeffffcbcfbfffdg17/dg10/bg16/efffffefcf",
  "ffag11/cg23/b3fdbffffdffff5bbffffffff75dffd7cg33/deeg32/"]

/-- Packed bitset 3 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask3 : Nat := sunMask% [
  "cf74g14/9ff7bfffffffdff5ff8ffeg10/3g33/bg38/6ffeg13/7g17/37g16/bfffff7fffffffffbg23/df",
  "fffbfffffffffdddbff7g14/bffffdfffffffff7fbg40/dg28/dfffff7g17/dfdffffffffb7fbg24/dg13/",
  "bffbg21/dffffffffbg11/dg53/bffdg130/bfbbg15/7g28/bfbg273/7fbfff76fffff7ffeg13/7g45/bbf",
  "fffbg131/effd9bff7fddfff5fdg12/dff5dg39/7fdfbg32/7bbffbfd9fff7fffff7g16/7g10/b3ffbg17/",
  "bfffffffdg30/7ffffffffdfffffdg19/eg36/efffddg11/dg349/ddg11/bfffffffff7ddfff7dg39/bfff",
  "ffffddg142/6g16/75fffeg12/77g15/effffff6cffffffffbffdg29/dddfff7g17/dfdff7g35/7g40/b26",
  "fffff4g17/5fff97ffdfffffffb7g23/7g16/dg18/bg47/bg40/dg23/bffdfffffdfffffbfffffffff7fdf",
  "fd7g35/eg33/"]

/-- Packed bitset 4 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask4 : Nat := sunMask% [
  "cff6g10/bfff9ff7ffffffffdff5ff8ffeg10/37dg31/bg38/6ffedg30/37g15/ebfffff7fffffffffbfff",
  "fffdg16/dffffffffefffffdddbff7g14/bffffdfffffffff7d9g17/bg22/dg28/dfffff5g14/dffdfdfff",
  "ffffff7g43/bg21/dffffffff9g11/dg56/dg143/7bbfff7g28/bfbg275/bfff77fffff7bg15/7g46/bfff",
  "fbg135/9bff7fddfff5fdg12/dff5dg39/7fdg34/7fffdffddfff7fffffdg27/9bff9g17/bfffffffdg39/",
  "dfffffdg14/7ffffe7g35/effffdg11/dg347/d7ddfffbffffffdg10/7ddfff7dg39/bfffffffddg164/eg",
  "11/dg17/eg16/bg30/dfdddfff7g14/dffdfdff7g35/7g40/baeffffbcg33/9fffbg21/dg15/dg107/dg23",
  "/bffdfffffdfffffbfffffffff7fdg39/eg33/"]

/-- Packed bitset 5 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask5 : Nat := sunMask% [
  "dg29/dffddf8g12/bbg33/bg41/eg31/bg17/bg15/bg23/dfffdbfffcdfffffffbg17/bffffdg11/bg40/d",
  "g23/dg30/dffffffffbffbg24/dg13/bffbg21/cffffffffbg11/dffdg38/efffffcfffffbg181/bfbg275",
  "/bg13/eg59/eaffffbg135/dfffffddg18/dffddg77/9bffffd9fffffffdg29/bbffbg25/cg39/dg25/eg3",
  "6/efffccg11/dg345/bfbfddg11/bg10/ddg44/bfffffffddg160/dfffeg29/effffffecg41/dddg21/dfd",
  "g79/bfefffffffff8g10/dffdfff9fffdfffffffbfffbg30/bffffffdg18/bg47/bg16/efffffffefffag1",
  "1/dg23/bffdg11/bg11/dffdg36/eg33/"]

/-- Packed bitset 6 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask6 : Nat := sunMask% [
  "dg13/bfff9g11/dffdff8ffeg10/bg33/bg41/eg31/bg17/bg15/bg27/9ffffcdfffffddffffbdg17/dg10",
  "/d9g40/dg23/dg12/9g15/dfdg36/dg13/bffbg21/dffffffffbg11/dg21/dg25/dfffffbffddg177/bfbg",
  "275/bg13/eg17/effeg38/eaffffbg135/dfffffddfffffdfffffdffffffdffdddg76/dffdffddfebffffe",
  "fffdg25/9bff9g13/eg11/cg35/dfffdfdfffdg19/eg11/dg24/efffccg11/dg345/bfdfdfffdbffbffffb",
  "g10/ddffdfdg39/bfffffffddfffbffbg139/dg13/dfffefefffffffffdg17/efffffffcg11/dg27/dfddd",
  "g21/dfdg51/ddffdffdg20/bfefffdbfff8ffff9fffffffffdg15/9fff9g30/bffffffdg18/bg10/cg25/d",
  "g10/bg16/efffffffcg15/dg23/bffdfffffdfffffbg10/ddffdfcg34/eeg32/"]

/-- Packed bitset 7 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask7 : Nat := sunMask% [
  "fffffffffdfffbeffffbg12/ecfffbfeg35/cffffeg40/8effffdg10/eeeeg14/bffffffdeg22/bffffbff",
  "fffacg20/9ffffcffffffcdffff89fffffffffeeffffef9g11/9ffff8g35/89g22/9fdfffffffff99g12/d",
  "fddfdg16/8g13/dffdffffdfffffffffbffffbg17/bfffcffffffff9fff9fffffffdfffdfffdcfbg10/bbg",
  "22/efffcfffbffd9bg139/bffbbg30/bbffbg275/bfffffdffbdf9g15/efefeffcg15/bcg22/aefffbfdf9",
  "fefff8g125/9bffefdddfcfedafffb9ffffffcffdddg20/cffbg12/dfffcg31/dffffffdffdddbff9fbbff",
  "99g12/bffffbffffffb9fff9g25/ddg34/dfffdg18/efcffffeg15/dg25/cdfffffffffeg28/dg18/dffff",
  "ddffffdg11/dg54/bfffdbffef99ffffc9bfff89g10/cdbfdff9g10/bfffcfcg17/ddffeffbbfffbbbfffa",
  "g126/bfdecdfd9cff9cfffcfffffffcfdccdc9fcfdg11/df9cf9bg12/ddffddfbeffbffddddefffabg12/d",
  "ffffff9fdfffddffdg12/dedffdd8dcg32/dffffdffffffffddfffffffdg25/afffbbdfff9ffffffcffffd",
  "9afff9fffffff9fff9fffffbg12/cffffffbfffbbffff9g133/9eef9ffdfdfffffc9fffffffefccdg13/9f",
  "ff9ffcfcg14/cfcfdg11/bfcffcbg13/dffbffbefbff8dfag21/ddg15/befag14/cfceg14/cdfeg20/bff9",
  "fffcfdfffff9ffffffffecddffcdcg15/9dfdg14/cfeg15/cdfbg13/"]

/-- Packed bitset 8 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask8 : Nat := sunMask% [
  "fffffffffdffffeg24/eg82/effffdg36/eg34/cg25/effffffddfffffdg15/efdg16/dg35/dg35/bdg12/",
  "dffdfdg16/9g36/bg21/dffffffffbg213/bbg34/bg275/bg11/bg19/effeg15/beg22/eg140/9bffefddf",
  "feffdfffffdg32/effbg16/dg38/dffddffff9ffffffdg25/9fff9g91/eg15/dg25/cg140/dbffffdbffff",
  "dbbfffbdg12/bffffdg10/bfffefdg21/eg142/dfddg26/9fdg15/9ff9g14/dffdg38/dfdg27/cfcg55/dg",
  "30/bdg17/eg11/dg173/beefbffffdffffffdg25/9fffbg19/dfdfdg13/dffdbg51/dg15/bffbg16/dg15/",
  "dg23/bffdfffefdfffffbg32/dffdg14/dfeg15/dg16/"]

/-- Packed bitset 9 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask9 : Nat := sunMask% [
  "fffffffffdfffbeffffbg13/efffffeg40/eg40/9fffffdg35/dg172/dg23/dffdfdg16/8g16/dg14/bfff",
  "fbg21/dg70/dg151/bbg34/bg275/bfffffdfffdf9g15/efefeg18/beg33/efff8g131/dddfdffdfffff9g",
  "32/cffbg16/dg41/dddfff9fffffddg29/bg26/dg59/effffeg42/dfffffffffeg28/dg24/dffffdg11/dg",
  "54/bffffbffffdfffffcfffff89g10/efbffff9g10/bfffcfcg21/efffffffffbfffag154/eefeffeg75/d",
  "fdg21/effffdffdg55/dg29/bfdfff9g12/defffdfffffffdfff9g18/eg150/9fff9ffdfdfffffd9g25/9f",
  "ffbffdfdg14/dfdfdg17/bg19/bg31/dg15/bffbg33/dg22/bffdfffefdfffff9fffffffffeg22/9ffdg16",
  "/eg18/bg13/"]

/-- Packed bitset 10 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask10 : Nat := sunMask% [
  "g19/bg17/bfeg81/cfffffdg59/bg10/bdg20/9ffffcffffffddffffbdg17/dg11/9ffff9g35/dbg34/b9g",
  "12/dffdfdg16/9g31/bffffbg21/dffffffff9g213/bbg34/bg275/bg31/effeg16/eg22/ag140/9bfffff",
  "dfffffdffffb9g32/effbg12/dfffdg38/dffddg11/dg25/dfffdg25/dg35/dfffdg25/eg41/cg140/dg13",
  "/bfffbg13/bg15/bg37/bg130/bfffdg29/dg18/9bg16/dg18/bg19/9fdfffdfffdg21/cg32/dffffdg17/",
  "dg30/bdg16/beg11/dg22/dg150/bfeg13/9g25/9fff9g19/dfdfdg13/dffdbg16/bffbfffffcg25/dg16/",
  "efbg14/efcg15/dg23/bffdfffffdfffffbg14/dfcg33/dfeg32/"]

/-- Packed bitset 11 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask11 : Nat := sunMask% [
  "fffffffffdfffbeffffbg13/efffbfeg35/cffffeg40/ag17/efeg14/bg179/dg10/9g12/dffdfdg16/9g1",
  "6/dffffdfffffffffbffffbg21/dg28/deg13/bg26/cg148/bffbbg30/bfffbg275/bfffffdffbdfdg15/e",
  "fffeg19/cg23/eg13/dg126/bfffffddfdffdffffb9g32/cffbg12/dfffdg31/dfffffffffddg11/dg29/d",
  "g26/dg59/eg20/dg26/dg145/9fffffdfffffbg29/bg27/efffffffffbg130/bfffdffdg23/dffdg19/bg1",
  "2/dfffdffffffbg31/bfdg21/effffdffdg55/dg48/9ag11/bg173/bfff9g11/9g25/bfff9g21/dfdg17/b",
  "g19/bffbg27/ddg16/efbg14/efcg16/dg22/bff9fffefdfffffbffffffffeeg25/dg14/efeg16/dg15/"]

/-- Packed bitset 12 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask12 : Nat := sunMask% [
  "ddffffffff9fd9bf9g13/cefddfcg12/9bfdg31/bffddffdffffdbffffceefdg10/effffffffeg11/eg41/",
  "eg11/bg23/dfff9bfffc9fffff999fffbdffffffcfffdfeffffdg10/dbg17/dg22/dfdffdfddffffdg10/d",
  "dg29/dg29/dffffffdfffdffffddfffffffdffdddg15/cffffffff9g11/dffddfcfeg13/dg25/cfefdg16/",
  "ddfdfffffffbfbfffffbfffbf9dg16/ddfffffdg29/dffffffffbfdfffff9g17/dg20/bffbg27/bfbg27/b",
  "ffbbfffbbffbffbg232/bffffffffbffffeffefffffffffeffffeeeg29/efffffffffeaefffbg12/bffbg1",
  "15/dfffdfffffdddfffddeg11/cffdddg36/dfffffdfffdg19/cffffffdffdffefdddfefffffcfffdg25/d",
  "ffdg14/cg11/cg17/dfdddfeffddfffffffefefdddfffdeefeg13/dfeg11/dg24/eeffccg11/dg233/dffd",
  "ffffdddfffffff9g29/dffddg28/dbg10/d9fffdf9fffffffbfffbfbffbbffbfbfffffbg56/bfffbffffff",
  "ffbffbg19/afd9ffdff9dbbg10/defdfdfdg29/effffdffcg11/dffffffdddffddfdeffddg19/8feg15/eg",
  "11/dg17/affffffecfff9g11/dg20/9ffffd99ffffff9fffb9g12/dffffdg29/dfffdffffffdfbffddffdf",
  "fdbffffbfdffffdf9fffbffffffd9bfff88fff9ffffffcefdg15/9bff9g30/bffffffdbffbd9fdfbdfffff",
  "f9bffffffefbffbffbf8fefbg26/bffbg13/8ffffffecg21/bfffffeeffff9bffffbffbfffffffeffebg10",
  "/dfffdg11/9g24/ecg21/9fdbfeeefff"]

/-- Packed bitset 13 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask13 : Nat := sunMask% [
  "dfffffffffdg19/dffddfcg12/bbg33/bffffffdg34/eg53/eg11/bg27/9bfffddg11/bg18/dg11/bg64/d",
  "g30/dg36/dg38/dffffffffbg14/ddfcg41/cg64/dfffffdg394/bg13/eg17/eg31/efffffffffeaffffbg",
  "135/dfffffddg18/dffdddg36/dfffffdg108/eg39/dg25/eg36/efffccg11/dg345/bfbg14/bg56/bg12/",
  "bffbg157/eg29/effffffecg15/dg107/dffdg18/bg13/8fffbffffffdffdg15/bbffbg30/bffffffdfffb",
  "g14/bg16/8g30/bffbg13/afffffffcg39/bg14/bg14/dg36/eg33/"]

/-- Packed bitset 14 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask14 : Nat := sunMask% [
  "dg29/cffdffcg12/9bg75/eg11/eg53/bg27/9ffffcdg11/bdg10/dffffffdg10/dbg40/dg23/dg30/dg36",
  "/dg38/cffffffff9g11/dfffdfffeg13/dg25/cg63/ddfffffdg46/dg69/bfbg275/bg13/eg12/effffeg4",
  "1/eaffffbg135/dffffffdg18/cffdddg36/dfffffdg39/ddfffffffdfffdg25/dffdg26/dg39/dg25/eg1",
  "1/dg24/efffccg357/bg16/bg60/bffffffffbffbg19/bfdg20/defdfdfdg34/dffdg11/dfffffffdg31/d",
  "g17/eg11/dg25/cg15/dg129/bg12/88fffdffffffcefdg15/9fff9g30/bffffffdfffbg14/bffffffffbf",
  "ffffffdg30/bffbg21/cg39/bg14/bg10/dfffdg36/eeg32/"]

/-- Packed bitset 15 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask15 : Nat := sunMask% [
  "g10/dg19/cefddfcg12/bbg36/ddffdg10/dg23/eg11/eg41/eg11/bg23/dfff9ffffddg19/cfffdffffff",
  "dg11/bg17/dg46/dg30/dg29/dffffffdfffffffffdg28/dg20/dffdffcfeg39/cfffdg19/dfffffffffbg",
  "29/dg47/dfffff9g102/bfffffbffbffbg232/bg13/eg12/effffeeeg29/efffffffffeaffffbg135/dfff",
  "ffddg18/cffdddg36/dfffffdg23/dg72/eg11/eg39/dffffffeefeg15/eg40/ccg11/dg241/dfdg71/bg1",
  "1/9g13/bfffbfbfffbg67/bg12/bffbg19/bfddg19/defdg33/effffdffcg26/dfffdg38/eg29/ag11/dg1",
  "1/dg125/9fffbg13/eg10/ceg17/bbffbg30/bffffffdbffbffffffdffffff9g19/eg28/bffbg13/9g41/9",
  "fffffbg25/dfffdg11/bg25/dg32/"]

/-- Packed bitset 16 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask16 : Nat := sunMask% [
  "fdffffffffdg22/ddg14/9bfdg35/dffffffffbffffffefdg19/eg11/eg41/eg11/bg27/9ffffc9g23/dff",
  "ffffdg10/dbg45/dfdg16/ddg66/dfffdg13/dfffddg15/dffffffffdg11/dfffffcfeg13/dg25/cfefdg1",
  "6/ddfdg39/ddfffffdg40/dfffffdg99/bffbfffffbffbffbg232/bg13/eg12/effffeeeg39/eaefffbg12",
  "/bffbg119/dffffffdg18/cffdddg36/dfffffdfffdg19/cg150/eg11/dg28/ccg245/dffdffffdddfffff",
  "ffdg29/dffddg28/dbg10/dffffff9g11/bg86/bffbg19/bfdbg19/defdg38/dffcg18/dfffffffdeffdg2",
  "0/cg17/eg11/dg41/dg125/9fffbg13/cfffdffffffceg17/9fff9g30/bg10/bdbfdfbdffffff9g17/dg30",
  "/bffbg21/eg21/bfffffeg11/bffbg22/dfffdg36/edg23/dfffeefff"]

/-- Packed bitset 17 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask17 : Nat := sunMask% [
  "fddffffffbfdf9cffdg14/ccfdfffefdfffffff9fbfdg19/dfcfffdcffffffbg11/bfffbcffdg18/ag11/e",
  "ffeg14/bffbfffffeg26/bffbffbffbfffffbfffffbffffff9ffff8fdffff99ffffb9g10/dffffffdfffff",
  "ffffbf9fff89bg15/cdg17/d9fffdfdfffdfdg10/dddeffdffffffdfffffffecdffdffdfdg12/dg23/decf",
  "dfffdfdffffffddfffddfecddffffffffbf8ffbaeffb9bg10/dfdfdfcecfffffffffbbfbdbg19/effffcec",
  "fdfbff9dbfffffffffddbfae8g122/baffbbaaffbfffffffefffffeefeffffffffbffbbg19/eefeg11/bfb",
  "bbfbfbfffffffeg221/bfbbffffddf9bdfdfcg11/deecffcedcg14/8fc9g20/eaefffbfdb9fffdbdfdbf9b",
  "ffacf9ff9dffbfbg11/8ffb9fffffffeeeffdcccfdg12/cdccdg19/cccfdfffdd9bb9ddffd9fd9ffffffff",
  "fdf9bffffbddfdffdafffbbffffffcffcddg16/9fffcefbg12/dfffdfdfdf9bg12/dffdb9ffdcfddddfdff",
  "dfdddffefffddfffdg14/eg10/dffddg24/ddcg15/ddfddffffddddbfffbf9fffd99dff9g12/efcffdfecf",
  "ffffffffb9fff98dfffbg18/c8dffffffffbbbg134/9f9fffdf8fffbfffffffcfffdg17/9g19/dfffdfeff",
  "fbfbfdf9fbfdfdfdfff9fffffffd9df9ff9fd9dffffffd9ffb9ffffffdfddfdg13/9ff9dbfffbbg18/dfdf",
  "9bffffffbfddffd9fff9fffffffffbfbfff8ff9fefbfafffbfffffffcffcdfdffdg14/8fe89bg12/dfffdf",
  "efefbbbffd9bbfffdbdffdffffe8fffffffff9f9ffdddffdg12/cedffddffcfffffffff9fbfdeffbg14/cc",
  "feg10/ddfffbf9fdfffbg21/afffff8ffbg14/efefffffffff9fb9fffff9g20/bffbffffbbff9f9dffffbb",
  "ffbf99g109/dffbdbfdfddfffffff9ffff9ffffffdfffdg13/b9ffd9ddfdg14/ddfdfddfffdfbffbfbfbfb",
  "fbd9fddbfbfbddf9dbbff9ffbffffffffdg18/ddg11/bfbfde8bg14/cfcg15/dddfffbf9bffaf9bfffffff",
  "f9ffbfffcfbfffffbffffffffecdfffdccg11/bbffdd9bg14/cfdfffcffbg14/9fbbffacfbf"]

/-- Packed bitset 18 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask18 : Nat := sunMask% [
  "fdg11/9g18/edfffffefffffffffbg23/dg52/eg11/eg53/bfffffbg21/9ffffcffffffddffffb9g17/dg1",
  "1/9g40/dg23/dg12/dg12/dffdfdg75/cffffffffdg11/dfffffffeg13/dg25/efefffbffddg179/bg275/",
  "bffffffffbg18/efffeffeg38/eaefffbg135/dffffffddffffdeg11/cffdddg36/dg39/dffdffddffffff",
  "fdfffdg25/dffddg25/dg35/dfffdddfffdg14/effffeg40/ecg357/bfffdg12/bg60/bfffddfffffdbg19",
  "/9fdfffdfffdg12/defffdfffcg32/ddg13/dfffffffdg31/dg17/efefffffffffdg29/bg11/dg129/bg12",
  "/9ffff9g25/9fff9g19/dfffdffffffbffffbfffffbg13/dg17/dg19/dg13/bg19/cfcg39/bffbg11/bfff",
  "fffffeedfffdecg33/cg34/"]

/-- Packed bitset 19 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask19 : Nat := sunMask% [
  "g13/beg17/cffffffefffffffffbg25/cffffcg57/eg26/eg54/9ffffdfdffffdfffffb9g17/dg11/9fffc",
  "g36/d9g23/ddg10/dg12/dffdfdg12/dg25/dfdg12/dg21/dg20/dfffdfffcg14/bg26/cfdg146/bfffbg3",
  "0/bfffbg275/bfffffdffbdfdg15/efffeedg15/efdg21/efeg13/dg126/bfffffddfdffdffffbbffffffc",
  "fffddg20/dffbg12/dfffdfffff9bg24/dfffffffffdg12/dg29/dg26/dg57/efcffffeg40/efdg145/9ff",
  "fffdfffffbfffffffefffdg17/bg25/efffbfffffffbg130/bfffdffdg23/dffdg14/dffffbg12/dfffdff",
  "fffbbffffffbfffdbg19/bfdffdfdg15/cedffddffdfffffffffbfffdg41/dg49/efefffffffffbg166/df",
  "ffdbg17/9ffffffdfffdg14/bfff9g18/dffdfdg17/bg16/bffbffbg27/ddg17/ebg14/efcg16/dg22/bff",
  "bfffefffffffbffffffffecfffffccg12/bffffdg15/eg34/"]

/-- Packed bitset 20 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask20 : Nat := sunMask% [
  "g13/bg25/efffffffffbg54/eg21/eg11/eg53/bg27/bffffeffffffbbffffbbg29/bg169/bfffffbfffbg",
  "18/eeeg10/bfffbg19/effffeeeg20/bfeg131/bffbg29/bg36/bbbfffbg229/bg11/bffffeg12/effffee",
  "feg38/eaefffbg12/bffbg133/eg11/eg222/eg40/eeg267/bg59/bg17/bg11/bg10/bg78/bg19/bg23/ef",
  "ffffffeg32/eefeg15/bg38/bg16/eg48/bg11/bg120/bg12/bg30/bfffbg35/bfbfffbg13/bg51/bg19/e",
  "feg21/bfffffeg11/bffbg11/bg50/eg29/eefff"]

/-- Packed bitset 21 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask21 : Nat := sunMask% [
  "fffffffffbfffbg25/efffffffffbfbg28/eg18/bfffbg34/eg74/bffffffbffffbg41/bfbg41/bg127/bg",
  "30/efffffffffbbfffbg24/eeeg20/bfag124/bbfffbg12/efffffeffeffffffffbffbg38/bbfffbg240/b",
  "bg18/efffeeg40/eaeg16/bffbffag36/effffffeg38/efefffffffffbbg46/eg74/eg115/bffffffbg17/",
  "efeffffeefffffffffbffffbg24/eag146/bfbg17/eg47/efffbfffffffbfffffffffbg118/bfbfffbffbg",
  "65/efefbbffffffbffffbfffffffffafffffffffbfbg41/bg39/bfffffffbg47/eg11/bg47/bfffffbg113",
  "/bfbg43/bfffbg37/bfffbfffffffbg11/bg43/bfbg43/bfbfffafbfffffffffbffbg20/eefffffeeg11/b",
  "g27/effbg16/bfffaffbf"]

/-- Packed bitset 22 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask22 : Nat := sunMask% [
  "fefaf8fbd9f9fae8f8faf8f8fffffffac8f8faf8f8ffffffffebfaffdffbffcffcfffffffac8fcffccf8ff",
  "fffffecffcfac8f8fafffeaef88fffdddffac8cfbbf9dfffffffaac8eg13/aec9ffafcc8fffcfafffffffb",
  "bffbfafeaafffffffeac8ffbac88ffbf99g115/bbd999baf9cfaaf9c8ffffffead9c8eaf9f9ffffffefddf",
  "cabd98aafdfa8fffffffad9fcbfd988ffffffaad988feddccfaf98deff888bfd999ffffffaffa88ffffffb",
  "fc8d8eff8f8ffffffafc9f8bfd99bafefa8ffffffffc88cafcc88g15/888fff88g115/bfd999bbf8cfeffc",
  "ccg12/efc8f8ffffffafc9f8abc88aafcfafffffffbbfbbg13/abc898fffffffbf88ceffcccbbd999bbf8d",
  "8g12/abe8f9ebc8f8ffffffefcdfcbbd99bafffafffffffabc98cafc888ffffffabc888bbc888fbf88cfff",
  "bb9ffffffbbc8e9abf8ffffffffabc8ecebc8ffffffffbfcffcabc8eaafcff9ffffffabf8ecafc8a8fffff",
  "febc8a8bbc8e8fbf8acafff89bbdf99bbdfd9aaff89ffffffabcfcfeedffdffffffaecff9abcffbafcfaff",
  "fffffaacffdafefabffffffeacf89faff89ffff8dbeffebbfffbbbaccc9aafcabffffffaacccdebccf9g12",
  "/abfc9befcfa9g12/afdc89ffffffaacccfbacc99ffffffaff9f8bfd9b9ffd8f8affabbffffffaff9d8ffc",
  "8f8ffffffefc9f8bfc89aafcfbcffffffbfc89caff899ffffffafc89abfc898fff89cbff9f9bfd999bfd9d",
  "9bff999ffffffbfd9d9ffd9f9ffffffbffbfbffffffbfdfbdffffffbfd9ddffddddffffffbffbbbbfd9dff",
  "ff99daefb88bbd999g18/aacdc8eaebffffffffefcdfceffdcebfdfb9fffffffbd99dafc988ffffffaafbe",
  "abeeb89ffffffeefddcfffffffecddcfefddcffffffeecfdcffcdfcfffffffecffdefcddeefcffdffffffe",
  "eeffeefcddfffffffeecddcfedddffefddfaefaaabfdf99becac8affa88ffffffafcac8ffdbf9ffffffaec",
  "bfcafca8fefcfecffffffafeaaeafca88ffffffaecb8cbecaa8fefeecfffdddffddddffddddg14/ddfdffd",
  "dfdffffffffddfdffdddfffdffdfffffffffddfffddg10/ddddffddddfffdddaffaaabfd999bfc8c8aff88",
  "8ffffffafc8c8efc8f8ffffffafc9f8afc98ag12/afcf9fafc888ffffffafc8f9bfe888fff8ccffffffbbf",
  "9d9ffdcceaaf8c8ffffffaadfc8ead9f8ffffffaed9f8aff8eaafdfeaffffffeafaeg13/badcd8bad9c8ff",
  "ffffaef9c8bbf9d9baf8f8bbf9d9ffffffeefccceaf8f8ffffffaef9f8abf8eaafffe8ffffffaaf8cdfffb",
  "eafffffffff9dfbaf8c8faf8ccg111/999fbd999fbd9dffffd99fffffffbfbdbfbd9f9fffffffff9fbfbd9",
  "9fffdffdfffffffbd99dfffdddfffffffbfbbbffddddfbf99daef888bbdf99bac8c8effefcffffffaad8c9",
  "eec9f9g12/abc88aafcfacffffffaac88cg12/aecc88baeaaafafb8caefffabbd999bacacaabf888ffffff",
  "aae8c8fac8f8ffffffaeebfaabc8caafcfa8ffffffaac88cbfcb88ffffffaac8acbac88cfaff8c"]

/-- Packed bitset 23 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask23 : Nat := sunMask% [
  "fffffffbf9fffbeffffbg11/beafffbfag11/bg23/cffffceg39/bcffffbg10/baeag14/bfd9ffffdg23/e",
  "ag14/bfd9g123/bf9f9fbg17/afbfffefdfdg13/bf99ebffffefffffffefdfcffdfccffffffbfff99ffddd",
  "dfffffffffbfbg16/8ag11/bfff8feffffffbff9fbg21/cdeffcfcg17/9bg123/bbbfbg34/bg11/bg267/b",
  "bfbff9dffdfd9g12/bbefefeedffdg12/ebcfffafffafffffffeffffdffffabffffffffdf99ffffdbfffff",
  "fbffffbfffffbfffffffaffabffffffbaefeg19/ebff9g31/bfdfffbfdd99g11/bfffffdffdffcffffbbff",
  "ffffbffffeffeg17/cffaafffbeg10/dcg12/bfdffbbffff9g16/ddffdfdfffff99g15/bfbffffffbffbg2",
  "8/dfdg13/bg43/efefffeg14/dfffffeffffbg15/cfa8g16/bbg41/efffffeg12/effffeeg16/eg30/bffb",
  "bbffffdfffffdfffff88ffffffffeeeaffdffdffffffbfdbg20/effeeeffebaaffffffbfffffffdfbdg10/",
  "dffffdfdg38/ddfdffdddg16/dg22/ddddffffffbffffbg11/bffffeeffffffbffaeeeffafeffffffbffbf",
  "beffffag21/abag12/bffbfbg13/bf9fffffffeg13/efffeffd9fefffffffffbffeffafeeffffeffffffee",
  "feg19/dg12/bg12/bfffaffffd9fffffffffeffeffff8fffffffffbf9fbf8fabg11/effefffffbfbg12/bf",
  "f9f9g121/bf9f9ffdfdfffff99fffffffbfbfbg15/9fbfbd99g16/dfdffffddg10/bbffddddg10/dfffffb",
  "fffeg23/d9g14/efeabfafffafffffffeffccg15/dfdfbfffbg14/bff9fffffdffbff9ffffffffbg23/bfd",
  "dg16/ddg17/bfffff9fffffff"]

/-- Packed bitset 24 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask24 : Nat := sunMask% [
  "fffffffffdfffbeffffbg11/bfefffffeg35/eg45/bfffffbg10/baeg15/bfddffffdg198/dfdg16/9g16/",
  "dfdg12/bffffbg17/bg29/bfffcffffffffbffffbg21/cffffcg183/bg279/bbfbff9dffdfdbg12/bbffff",
  "effffdg12/ebeg26/bffffffffdf99g12/bffffbfffffbfffffffaffebffffffbaefeg19/ebff9g31/bfdg",
  "26/dffdffdg12/bg25/cffbg16/ddg40/ddffffdfffff99g24/bg31/dg59/eg47/cg135/bffffbffffdfff",
  "ffdfffffc9g10/ebffdffdffffffbfdg25/efffeffbffffffbg158/eefeffeg14/eg62/dg21/effffffddg",
  "55/dg25/bfffbffffd9g17/dg11/9fffffbg12/eg10/bg139/bfff9ffdfdfffffd9fffffffbfffbg15/dfb",
  "ffdfdg18/dfffffdg11/bg22/bfffeg23/ddg14/efefbg33/dg22/bff9fffffdfffff9ffffffffbg23/bff",
  "dg35/bg13/"]

/-- Packed bitset 25 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask25 : Nat := sunMask% [
  "fffffffffdfffbeffffbg11/bfefffbfeg35/cffffcg46/bg10/bag16/bg206/dg18/9g16/dffffdfcffff",
  "fffbffffbg17/bg16/9bg11/bfffcffffffffbffffbg21/dffffcfcg146/bg34/bg279/bbffffddffdff9g",
  "12/bbffffeffffdg14/dg35/dfd9g31/affebfffffffaefeg23/9g31/bg22/bfffffdffdffdffffbbfffff",
  "fbg25/dffbg16/dg13/bfdffbg22/ddffdfdffffff9g17/bffffffbg31/dfdg57/eg20/dg26/cffdg136/b",
  "bffffdfffffdfffff8bg10/ebg14/dg29/efafffffffbg130/bg30/effeffffffffbg10/bg22/bg32/bfdg",
  "21/effffffddg55/dg25/bfffbffffdbg12/effff9g11/9fffffbg163/bfffdg10/d9fffffffbfffbg17/b",
  "ffffdg16/dfdffffddg11/bg22/bg27/ddg18/bg33/dg22/bff9fffffdfffff9ffffffffbg26/dg49/"]

/-- Packed bitset 26 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask26 : Nat := sunMask% [
  "fffffffbf9fffbeg16/bebfffbfag11/bg23/cffffeeg56/bag197/bg17/afbfffffdg17/9g17/dg18/dg1",
  "6/bfbg16/dg16/8g11/9fbg21/cffffefdg142/bfffbg315/bffffffffdffbg12/bbffffeedffdg14/dg25",
  "/efffffffffdfddg12/bg21/effffffffaefeg84/dffdffdg12/bg25/dffbg16/ddg40/ddffdfdg22/bfbf",
  "ffffffffbg30/dg57/efefffeg14/dg26/effdg132/bffffbg26/effbg15/bg20/effeffffebg35/dfdg39",
  "/dfdg21/dg68/eg16/bfffffbg22/bg34/dg21/effffffddg32/eg22/dg12/bg12/bfffbffffdg10/effef",
  "fffdg17/bg21/bg143/9fdg10/dffffffffbfffbg15/9fbfff9g19/dffffddg34/bg27/dg18/bg34/dg22/",
  "bffbg11/dffffffffbg25/dg17/dg32/"]

/-- Packed bitset 27 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask27 : Nat := sunMask% [
  "fffefffbfbg21/bcbfffafag11/bg21/efeffffeeg26/eeg28/bbg40/bg23/beg125/bfbfbffffdg14/bfb",
  "cffffdffffffffeffdfefff9fbbffffeg11/eg16/cffefdeg10/bfag16/dcg15/8g11/9f8bfddfbfffffaf",
  "ffffffffafcffefdg17/99g123/b9ffffbdffffeecg14/dffcg11/8g21/bbg15/cedcg15/dfffffbfbfffb",
  "d9g12/bbeaf9efd8f8ffffffeffdffbfd9fbbfffafffffffafff8cffeccfffffffffdfddbfd999g23/9fff",
  "dffffffffbbfffdfbfdg13/dg27/dbg12/dfffff9ffffffag35/eedg15/bfdfffbg19/efefffffffefefef",
  "feffcfffffffbffffbg16/effffffffbcfcdeffcfdg12/bffffbg21/ebg36/dffdbf9g12/bffbd8ffeafbf",
  "ffffffffbfabfd9fbbfffbeffffffbffb9dg12/efeedeg15/dffffffddffdbdfffffdg16/bf9fffffffffb",
  "g23/bddfffddg30/eg32/eg14/cg10/bbg28/eeffffa9g114/bffefbffffffffdbfffffefdffffffffeffb",
  "g12/effbfdg18/affaffffebffffffffefcfffffdafdg17/dg23/dffddfdfffffffffdfdg54/affffag11/",
  "bffffeeg12/effffaffffffeffffabffffbg22/ag13/bfffaag27/dfcffffffffdffceefffeffffffeffff",
  "ffffdg14/eg22/cfffffeffffffbffffbffffdffffff9fffdddg10/ddfffffdg11/bfffffbbg11/bffbfff",
  "ffbg143/bf9fffffffffdddfffffffbfbfbg15/9fbfff9g17/bddfffddg16/dddffffffefffffffffbg10/",
  "effffffffbfffefefcg15/bff9ffbfffag25/efceefbfffafffffffbffffbfbffbg10/dddffffffbbfff9g",
  "18/bffdfbffffbbffffffbfff9dg17/dbg11/"]

/-- Packed bitset 28 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask28 : Nat := sunMask% [
  "fffffffbfbg21/bcbfffbfag40/eeg56/bbg193/bfbffffdg14/bfbcffffdffffffffeffffefff9fbbffff",
  "eg28/cffefdeg60/dbfdffbfffffag14/efdg17/99g123/bg28/dffeg11/cg38/dffcg23/bfffffbg18/eg",
  "11/eg31/eg11/dfffbfdffbg150/eedg15/bfdfffbg19/efefffffffefefeffeffeg38/bcfcdeffcfdg39/",
  "ebg36/dffdffdg12/bffffeffeg15/bfdffbbfffbeg24/efefdeg22/ddffdfdg22/bfdg40/dg63/eg14/cg",
  "10/bg29/eeffffa9g128/dg17/eg15/eg41/efffffffdag152/effffeffffffeffffebffffbg36/bfffag3",
  "9/dffcg12/effffffffdg37/cfffffeg16/dffffffbg16/ddfffffdg17/bbg20/bg143/bf9g19/bfbfbg15",
  "/dfffff9g24/dg16/dddg16/bg27/dg15/bff9ffbfffbg25/efcfefbfffag14/bffbg19/bbg22/bffdg38/",
  "bg11/"]

/-- Packed bitset 29 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask29 : Nat := sunMask% [
  "g31/bebfffffbg40/eeg57/bg193/bg21/bfbeg13/effffffffbffbg36/effeg232/bbffffbg25/eg50/eg",
  "32/bg12/bbfffbg12/eg47/bffffbg23/bg12/bg70/bg42/eeg16/bfffffbg19/efffffffffefeffffeg41",
  "/bffefeffeg41/eg56/bffffeg18/bfffffffffbeg24/effeg29/bg23/bg106/eg25/bbg34/bbg129/bg16",
  "/eg15/eg41/effffffffag152/effffaffffffeg10/bg83/eeffffeffffffeg52/eg23/bg41/bbg20/bg14",
  "5/bg19/bfffbg82/bg23/efefeg15/bffbffffffbg27/eeffffffag37/bbfffbg18/bffffbfffffbg30/bg",
  "11/"]

/-- Packed bitset 30 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask30 : Nat := sunMask% [
  "fffbfbfffffdfbeff9g13/bcaf9fffcfdfffffffffbfbg21/cfdffcff9g19/bg17/eg16/aafag23/dbg19/",
  "efffbffffffffbf9ffbbf9bffffdbg115/bff99fbaffdg14/adbfffefdg16/d9bg14/efdffffdf8bffffff",
  "bbfbfbffdffffaf98g31/bfcfdbfffffdffffffbfdff9bfdf9bg16/ddefcfcdg16/99g120/bffbffbbg22/",
  "effeffffffffbffbfbg36/bbfbfbg233/bffffddbbdff9g12/abefcfeedffdg12/bfdg21/efeffbfffffff",
  "fdfd9fbffbbffff8dffffffbfffffffcfd9g13/acecdfffcfdg36/efdfcdffffffbbfdg19/bbfffbdffdff",
  "9g12/efffddfffefdfffffffffdf9bfdf9bg15/dddffff99ffffffbffffbbffd99fffefdfffffffffddg27",
  "/ddfdg38/dfddg14/dddffffdddfffffbg24/abcfe9efeg11/dffdg24/efcfabffffffbbfffbbfffb9g120",
  "/bfff9fbeffdg13/afeecg13/bfdfffffdf9g13/effeefefefafffffffbfdfdfbfdfbffefeeg10/dddg20/",
  "dffdg14/ddfdg21/ddfffdg18/dddfffdfffffbfbbff9ffbfcg21/efccfdffffffbfdffbbfd99bg16/dfef",
  "cfa9ffffffbfdff9bfff9ffff8fdfffffffbf9g20/aadffdeffdffffffffbfd9ffbff9g14/eg17/bbfdfdb",
  "ffbg11/bfbfff9ddbafffbg13/efefdeffcfdfffffffffbf9bffffbg23/bfffffffff9dfbbfbfbfbf9dg11",
  "2/bfbfffdddg19/bffdg16/9fbfff9dg16/dfdffffdffffffffbfbfbfffdddfbfbddfffbffbbffbdg26/dd",
  "fdg15/9bbg12/eefcedg14/ddfdbbfbbbfeffeffffffffbffbffaeg15/eaeaeffeeeg11/bfffffbg14/eef",
  "eefffffaffffffffbfffffbfbfffaffaf"]

/-- Packed bitset 31 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask31 : Nat := sunMask% [
  "g13/beg17/cefffffeg11/bg28/cg22/bg17/eg16/eefeg23/dg41/9g129/ag17/efffffefdg18/bg21/df",
  "dfffffffbffffbffdffffaf99g49/bffffbg26/cfcg17/dbg127/bg34/bffbg286/dg17/efcfeedg15/bfd",
  "g23/eg11/dfdg11/8g32/eefeffffcfdg48/bg22/bfffffdffdffdg12/efffddg20/dffbg39/d99fffefdg",
  "10/dg69/dfddg21/dddg32/cfffffeg14/dg26/dg145/9fffffdg13/efefcg15/dfffffff9g21/efafffff",
  "ffbfffffffdfbfffffeg10/dddg20/dg17/dffdg47/dfffdg11/9g26/effcffffffffbfffffbffffbg22/b",
  "bg21/8fffffffffbf9g20/eedffdfffdg11/bfffffbg37/dg25/ag19/effeffeg11/bg47/bfffbf9dg114/",
  "bfffdfdg22/dg16/bfbfff9dg23/dg12/bfffddffbfbddg10/bg27/ddg17/9bg33/dfffffffbg14/bffbff",
  "bg89/bffbf"]

/-- Packed bitset 32 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask32 : Nat := sunMask% [
  "g13/bg17/bdbfffffeg11/bg28/cg57/abfag23/dg38/bff9g125/9fffaffdg14/afbfffffdg17/9g24/cg",
  "22/9ag42/dg11/9g26/efcdg16/99g123/bfffbg25/eg11/bfbg275/bffffffffdff9g16/dfeedffdg12/b",
  "fdg23/eg11/dfddfffffbg37/acfcdfffcfdg71/bfffffdffdffdg12/effffffffeg11/dfdffdffbg45/eg",
  "12/dg27/dffdg38/dfddg21/dg34/cfefffeg14/dg26/cg19/b9g127/eg16/efeg65/dffffffeg11/dfdg2",
  "0/dg18/dfdg51/dg38/eg16/bbffffbg22/bg13/bg20/dg21/edffdfffdg11/dfffffdg37/dg17/bfff9dd",
  "fafffbg13/efefdeffffdg17/bg36/bffbfffff9g119/dfdg19/bg19/9fbfff9g24/dg16/dddfffbg12/bg",
  "27/dg18/9g34/dfffbffbbg14/bffbg20/bg74/bf"]

/-- Packed bitset 33 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask33 : Nat := sunMask% [
  "g13/beffbg21/eg40/eg57/effeg62/bffbg302/efefeg18/bg126/bbg22/effeg50/bbfbfbg240/bbg18/",
  "efffeeg16/bg23/efeg16/bffbg38/eeeeffffeg38/efffefffffffbg47/eg74/eg115/bg24/efefffefeg",
  "39/eg147/bfbg77/bfffffffffbfffffeg112/bfbfffbffbfeg42/bbbg18/efefbbffffffbffffbfffffff",
  "ffafffffffffbfbg26/eg17/bffbg32/bbffffbffbg21/ag22/effeg14/bg38/bffbffbfffffbg113/bfbg",
  "85/bfbfbfffffffffbfffffffffbffbg46/bbbg39/bbfffffeffffffffbffbffag17/eefefffeeg17/bg24",
  "/affffffffbg14/bf"]

/-- Packed bitset 34 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask34 : Nat := sunMask% [
  "g11/dfbfff9g13/bdbf9fffcfdg38/cg57/affag23/dg20/efffbg13/bffbbg253/bg10/dg12/bffffbg22",
  "/eg18/bg127/bg22/effeg53/bfbg233/bffffffbbdff9g14/efdfeedffdg12/bfdg21/efeg11/dfd9ffff",
  "fbg20/cfdg14/acfcdfffdfdg40/efffffffbffdg19/bffffbdffdffdg12/eg25/dfdbg40/bbfffeg11/dd",
  "g27/ddfdg38/dg24/dg34/cfe9ffeg41/cg14/bffffbg125/9fbeffdg17/dg55/bfffffffffbffffeg11/d",
  "fdg20/dg72/dg11/dffffcg21/efeeg17/ddbg18/efcg24/cg11/9g20/bfdffdeg17/bff9g32/bffdfdbff",
  "bg17/9ddbag17/efefdeffcfdg12/bg41/bffbfffff9g119/dfdg19/bffdg22/9dg23/dg10/bfbffffffff",
  "fbg12/bg27/dffdg15/9fbg32/ddfffffbbbg13/bffbffbg16/ebfaeffffeg17/bg24/bg16/bffffffaf"]

/-- Packed bitset 35 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask35 : Nat := sunMask% [
  "fffffffbfffdfbfff9g13/bdbf9fffeg40/ceg13/dg12/bffbfffffddffff9g14/abfag23/dffffffbg160",
  "/dffbbffdg13/ebfbcbfffdg11/dffbff9fbbfffbbg12/bffbafffffffefffdffeffeffff9affffffbg24/",
  "bffffdfffffdg11/dbffffbfffffbg16/ag17/bbffffag118/dfdbbf9g20/efcdg20/bfeg27/effefdffff",
  "fffffcg14/bbg22/efefffffffffeg29/afefffffffffefefffbffffbg18/bffdf9g12/affeedefdcg14/b",
  "fdffbg18/afdcafffffffefdffdbffefbfffeafbffffbg26/cfdfeedffdg11/dbffffbbg17/afefbffffff",
  "fffcfddfefffbffffffbg11/bfdddbg13/bcfcdeffcfdg36/bffebfffffffeffeg24/bdffd9fdg12/effbf",
  "fffddg11/dfdffd9ffffefbg25/efeedffffabffffbbffffbfffffd9dffd9ddg15/bddffddfdg38/dddg16",
  "/bfffff9bg33/efefffeg12/dfdfffdffffffbbg14/ebg17/babg114/bffbffffffffbfdbg14/efeg15/eg",
  "13/eg27/efcffffefafffffeg11/dddffdddg15/dg18/dfdg63/d9dffddg20/efcefdffffffefffffffddf",
  "bg18/afcc8fffffffffdg12/ceg10/ddffffddg15/dfddeg14/dfffffdg36/ddg12/bffffbfbfdddbbfffb",
  "g17/dfffdfdg17/bbffffbg15/bg14/bffbfffff9g119/dfdg19/bffdg16/dfffffdg23/ddg36/dg18/aff",
  "ee9ffdffdg12/bfd9fbffefbg25/efcefffffaabg13/bffbfbbfffbg12/abeaebfeeeffffffffefffffbff",
  "bfbffefbbg12/bffbbfffffffefeeffbefaefffffaf"]

/-- Packed bitset 36 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask36 : Nat := sunMask% [
  "fffffffbfffffbg17/bdbfffffeg40/eeg26/bg29/bbg32/bg164/bffdg14/bfbcffffdg17/9fbbfffbg17",
  "/eg11/dffeffeffff9affffffbg47/dbffffbfffffbg16/eg17/bbffffag122/bg25/dg53/efdfffffffff",
  "eg218/bg35/eedg15/bfffffbg19/eg11/effffeg10/bg13/dfdg14/bcfcdeffdfdg40/bg35/bdffdffdg1",
  "5/bg22/d9ffffffbg25/efeedg10/bbg11/dfffdfdg24/dg40/dg22/9bg33/efefffeg14/dg10/bbg34/ab",
  "g114/bg31/eg15/eg41/efeffffefafffffeg13/dg20/dg18/dfdg90/efefffffffffeg10/bg20/efag57/",
  "dffdeg14/dfffffdg37/dg12/bffffbfbffdffbfffbg17/dfffdfdg17/bbg20/bg14/bffbfffff9g121/dg",
  "19/bg19/dfffffdg24/dg63/dg15/bff9ffffffbg27/cefffffaag14/bffbg20/bg50/bg25/"]

/-- Packed bitset 37 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask37 : Nat := sunMask% [
  "g31/bfbfffffeg40/eeg57/bg32/bg490/bg20/eg23/bfeg27/effeg50/eg11/eg47/bffffbg23/bg12/bf",
  "fffffffeg41/eag18/bffffbg37/eeg16/bfffffbg19/eg11/effffeg41/bffefeg45/bg35/bffffbg17/b",
  "g23/bffffffbg25/effeg11/bbg11/bffffbg17/bg71/bbg33/efefffeg25/bbg34/bbg129/bg16/eg15/e",
  "g41/efeffffffag152/efefffffffffeg31/efbg150/bg41/bbg20/bg14/bffbfffffbg141/bg106/bfffe",
  "g19/bffbfbffefbg25/efeefffffaabg36/bbfffbg29/bg30/bg11/"]

/-- Packed bitset 38 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask38 : Nat := sunMask% [
  "g13/bfffbg13/bdbfbfffeg40/ceg29/bfffffddg20/bfag23/dg271/bg24/bg23/bffffbg41/bg126/bbg",
  "22/effdg50/effeg11/eg223/bg26/efdfeeg16/bffffbg20/eg11/efdffefffbg18/bfdfdbg13/bcfcfff",
  "fdg42/bfffffffeg27/bfffdg15/eg25/d9g32/efeefffffabffffbbg10/dg24/dfffddg40/ddg23/dg36/",
  "efffeg18/dg22/eg18/bag127/bg77/effffffefefffffeg11/dffffdg17/dg89/dg21/efeg20/bg20/cg1",
  "1/dg130/bfddfbbg25/dg41/bg14/bffbfffff9g119/dg21/bffdg22/dg23/ddg55/bffffbffdg15/bff9f",
  "bg32/cefffffeabg13/bffbffbg16/ebfaeffffeg17/bg23/bbfffffffeffefffffaefffffaf"]

/-- Packed bitset 39 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask39 : Nat := sunMask% [
  "g13/bfffbg13/bfbg47/eg57/bg32/bg324/bg35/bg127/bfbg46/eg30/eg27/bg78/effffffffbg23/bg1",
  "5/eg47/ebg18/bg98/eg46/bffeg47/bg35/bffffbg41/bffffefbg27/eeg156/eg29/bg34/bbg207/eg13",
  "3/bg286/bg17/bg147/bg109/eg23/bffffefbg27/eeffffffbbg87/bg17/bffffffff"]

/-- Packed bitset 40 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask40 : Nat := sunMask% [
  "f0fa00f8fa81f01800fffffff0f880fc4c44ff5c44fff800f23a22ffffffff2f62ffffffff0f20f88cfaff",
  "090ff08f01f23af2f80840ffffff0ffa0866fe6e4cff4c80fa08e4fe4cfffffffffa8866feeg11/2afffff",
  "f04fa28eaffaa0ffb0affffff02ff0880fa0811f20f00f001001a00e6e666f020404444444f4f44fff4442",
  "33222ffffff7fff22ffffff000820e8c8caffffff2aff230f7000802400fff7555ff7557ffd5fffffff7ff",
  "f7f5f55f55f5d55fff5557f7777ffffff7f7f7g13/dffddfdfdfdf5fdfd55f7755df555fffffff91f99180",
  "1a20ccccf4812808ccccfcc44f44fff918a27a62ffffffbf2f23ffffff800820c8a88aff0902808f819238",
  "1190888423fa2289f88801380065c44401200045544c5f4cf5fff8c42732f2ffffff3f2f22ffffff332222",
  "c9888f4f2102ffffff033010fffffff4f64f10f02000388844efcf2222224f6444447e5cfff00f76f666ff",
  "ffff3fff22ffffff002020c8ac8a4f210288af8bffffffc4208098ff88dfffcc98ff89ffffff98af88dcef",
  "cfdccfccffff99babfaaffffffbfafabffffffd9dfb8dfcf8affffff98cf899aff88b98fa8f2f622f2f622",
  "f2ff22fff666f7f73ff6f666fffe66fff622f3f632g10/22fffffff2f6a2fbfffbfffff2feffabfaffaaf2",
  "f62289fadf88f89f9899ffcdccdf8ca8bfdeccffccccdffffcbg13/bfafbfffffffafaabfc8889f9f99fff",
  "88f9fcaf8bf88889f23f22221f0222f3a62c7c544012000654444454c44fff000f3322affffffbf3f2afff",
  "fff210020cdcdceff0542418f0503300fff00106ffe544ff45c4f5c746fef76ffffffcff4544ffef4fff47",
  "66f76ffffffff7f6f76ffffff5f5575cfdcdedfcdde4fcfd56ff6f6cf44f62ffebafff8c04f5ccf4fecc40",
  "f28814f4cc4cf4cd4fff8802f3ba2ffffff3f2fa2ffffff0f08e0eff8fa0f09920f8f810f38c18ff8c188f",
  "f88ffffff591b1344c64400220c4f4644444e4fffff00223262ffffff3f3f32g12/c89aaf0f070245cff51",
  "3331fa22222e9ff88ffffffc4ff01ccffcc40ff0254ffc444ff44ffff88eaffaaffffff7fff23ffffff40f",
  "fa4eaffae7fff226fffa353ff11c0ff404cf645fefeef445c45cdcccd447447444445fffffffff445e6766",
  "7ffffffff6f77ffffff54446dccdccf6fe76f44cf45577f55c44545d9fbd919f151111f5155d55519f15ff",
  "fffffddddddfff5513f337bffffff3f3ffbfffffff3337fd999dbff115f119f511333f1911f51fff223aff",
  "6f2af3a22efe666ffffffef7666fffffffffaaaafb222ffffffffafaeffffffbf222aefefaeaf2322afaf2",
  "3ef766g14/0f0000418004cc444f024044c44f444cc46fff0006f3223ffffff7f6f66ffffff40002fcb888",
  "bffffff888f8902384f888888f0f200fffffff23a22fcc545ff2024fffffffeeffefff888f6722afffffff",
  "f2f22fffffff00020f9999bfff333f08f09ff3202f1111g109/00f228ffffff999fb944c46c002028444e6",
  "c444ffcfff0ec2a322affffff3f2f2affffff22222acf88bf0f012a22affbf2b02a80042888faf8aff8f8f",
  "fffffcdccfcfeecfcffffffddddfdfffcfcaabafeffffffbfaffaffffffcecefcffffff9f89faffffff8ab",
  "8ff8888ff00fff000ff20103820e4ef6400e020ddfdff557d75fff020a2b222ffffff3f2f22ffffff20213",
  "0cca8aag12/0f3060802f30"]

/-- Packed bitset 41 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask41 : Nat := sunMask% [
  "f0fa00f0fa01f01800fffffff0f800f44c44ff5c44fff800f23a22ffffffff2f22ffffffff0f20f888faff",
  "090ff08f01f23af2f00800ffffff0ffa0866fe6e44ff4c00fa0844fe4cfffffffffa0866fe6g11/2afffff",
  "f00fa28eaffaa0ffb0affffff02fb0880fa0811f20f00f001001a0066e666f020004444444f4f44fff4442",
  "33222ffffff3fff22ffffff000020c8888affffff22ff230f3000802000fff7555ff7555ffd5fffffff7ff",
  "f7f5f55f55f5d55fff5557f7777ffffff7f7f77g12/dffddfdfdfdf5fdf555f7755df555fffffff91f9118",
  "01a20c4ccf4812800ccccfcc44f44fff910a23a22ffffffbf2f23ffffff800820c8888aff0902808f01923",
  "81190080023f22289f88801180045c4440120004554445f4cf5fff0002332f2ffffff3f2f22ffffff33222",
  "2c9888f0f0102ffffff033010fffffff4f64f10f02000380044ef4f2222224f6444447e54fff00f767666f",
  "fffff3fff22ffffff002020c8a88a0f210288af8bffffff80200098ff88dfffcc98ff89ffffff98af88dcc",
  "fcfdccfccffff99babfaaffffffbfafabffffff999fb8df8f8affffff988f899aff88998fa8f2f622f2f62",
  "2f2ff22fff666f3f73ff6f666fffe66fff622f3f632g10/22fffffff2f622fbfffbfffff2faffabfaffaaf",
  "2f62289fa9f88f89f9899ffcdccdf88a8bfdcccffccccdffff8bg13/bfafbfffffffafaabfc8889f9f99ff",
  "f88f9f8af8bf88889f23f22201f0222f3a2245c544012000454444454c44fff000f33222ffffff3f3f22ff",
  "ffff010020cdcdceff0102018f0103300fff00104ff6544ff4544f5c746fef76ffffff4ff4544ffef4fff4",
  "766f767fffffff7f6f76ffffff5f5575cfdcdedfcdde4fcf556ff676cf44f62ffab2fff8804f5ccf4fccc4",
  "0f28814f4cc44f4cd4fff8802f3ba2ffffff3f2fa2ffffff0f08a0cff8fa0f09920f8f810f38818ff88188",
  "ff88ffffff111b1344c6440022004f4644444e4fffff00223222ffffff3f3f32g12/c89aaf0f030245cff5",
  "13331fa22222c9ff88ffffff40ff01ccffcc40ff0254ff4444ff44ffff88eaffaaffffff7fff23ffffff40",
  "ff20eaffaa7fff226fff2353ff11c0ff0044f645fefeef445c45cdcccd447447444445fffffffff4456676",
  "67ffffff7f6f77ffffff544465ccdccf6f676744cf45577f55c4454599fbd911f151111f5155d55511f15f",
  "ffffffddddddfff1513f3373ffffff3f3f73fffffff3337fd999dbff115f119f511333f1911f51fff223af",
  "f2f2af3a22efe666ffffffef7666fffffffffaaaaf3222ffffffbfafaaffffffbf2222efafaaaf2322afaf",
  "23ef766g14/0f00000180044c444f020004444f4444c46fff0002f3223ffffff7f6f66ffffff00002fc988",
  "8bffffff888f8902300f888888f0f200fffffff23a22f4c545ff2020fffffffeeffefff888f23222ffffff",
  "ff2f22fffffff00020f9999bfff333f08f01ff3202f1111g109/00f228ffffff999fb944c46c0020284446",
  "6c444ffcfff02822322affffff3f2f2affffff22222acf88bf0f012a22affbf2302a80002888faf88ff8f8",
  "ffffffcdccfcfcecfcffffffddddfdfffcfcaabafaffffffbfaffaffffffcccefcffffff9f89faffffff8a",
  "b8ff8888ff00fff000ff2010382044ef64002020ddfdff557d75fff020223222ffffff3f2f22ffffff0021",
  "30c8a8aag12/0f3020802f30"]

/-- Packed bitset 42 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask42 : Nat := sunMask% [
  "g10/ddfabf9g14/efdddfffffdfffffffag24/effdg10/9ffdffddfbffffffafddffffff9ffff9ffffffeg",
  "11/eg34/bffffff8ffff9fffffbbffffbffffff9ffff98ffeffdfff9f9fff9fafbf99g12/cfffdfcfffddf",
  "fffffbfbffbg11/bffffffbfaebbefeedfffffffbfffff9ffdb9ffbdffffffffdfffddg18/dffffdg42/df",
  "ffffffffdg17/dfffffff99ffdf88bg15/cefdffccefffffffffaag22/98fcffcceedg13/9bfddf9aacfff",
  "fffbbbfffbb8fbf99effeffffffffefffdddfeffdffffffeg29/dfee9fdfff9bg36/eeg16/eeg11/eg15/b",
  "ffffffebfebbfffebbffffbbbbbffbffffffeeffffddfff9g30/ddg10/bbbg14/bfffffffdfffddfeg10/d",
  "fffd9bfff9bbaff9g109/9g10/99bfffeffeffffffffdefdffccefdg23/bfffffffbfaeffc8eebfbffffff",
  "fbfdfdffdg19/bg26/eg10/bbffbg18/bbbfbbffeg10/bbfffbbffbg11/dfdfffddcffffdeg11/cffdddg1",
  "2/eg23/dfffffcfffdg19/cffdg23/eg98/d9ffdbeefeg13/dfcefdfffffffeabg14/bg12/c8feff9fffdb",
  "fdg10/aaaefbg216/ddffddddffddg25/dffddg11/bg11/bg16/dbffffffbbffd99ffffbg11/bfffffbffb",
  "fbbg58/bbffffbfffffffffbffbg19/9ff9facff9feefeffffffffcefdg14/efffbg19/c8fcfffbff9ffff",
  "fffb9ffff9ffddf8afc9g17/bffeg17/eg11/eg23/eeffffdffdffffffff9ffdfffffbffbff9g114/bffff",
  "ff9fbff9g12/cg17/afbffbg11/bg18/bffffbffbffbfffdfbdffffff9fffffffffbfffffffffeg27/bbg2",
  "2/eeeg21/bfffffafcfff9fff9f9ffb9ffffffeg14/dfffdfffdffffffeafffbg19/8adbdfdffbbg15/dfd",
  "faafb9"]

/-- Packed bitset 43 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask43 : Nat := sunMask% [
  "g10/dg20/efddg14/ag38/dffdfffffbffffffafdg19/eg11/eg41/dg11/bg11/dg11/dfff9f9fff9g19/c",
  "fffdg15/bffbg42/dffdb9ffbfffffffffdfffddg66/dfffffffffdg25/9g23/dffdffffeg33/9g26/dffd",
  "fffffffffbfbfffbg23/dg47/dfdfff9g127/dffff9g43/bbg27/dg17/dbfff9fbaffbg126/effefffffff",
  "ffeffffeeeg39/eaefffbg365/eefeg15/eg10/eeg28/ceg11/dg233/dffddffffddg71/bg10/d9fffffbg",
  "11/bfffffbg83/bg19/bff9g19/defdg41/dfffbg16/dffddfdaff9g38/eg11/eg41/dg11/bffbg114/bg2",
  "4/cg17/eg35/bfffffffbffbfffdfbdffffff9g19/eg27/bbg46/bfffffbfffff9fff9fbffb9g21/dg15/a",
  "fffbg22/bg22/dfffaafb9"]

/-- Packed bitset 44 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask44 : Nat := sunMask% [
  "g11/dfbbfbg16/dfdfffffdfffffffbg47/bffffffaffdg30/eg41/ag11/bg23/dfffbf9fffbfbfffb9g12",
  "/cfffffcffffdg11/bg21/ebg19/dfffb9g12/dffffdg66/dg35/9bfffffbg16/dffdffceeg10/bg22/9ff",
  "fffceeg18/dff9affffffffbfbfffbf9fbfbg13/effffddfeffdg38/efffdfffbg95/bffffffbfffffbfbb",
  "ffbg229/bg10/bbg22/eeeg39/eaefffbg137/dffffddffffdg12/cffdfdg36/dfffffdg23/cg125/ddg21",
  "/dg42/ccg245/dfffffffffdg71/bg17/bg11/bffffffffbfbg75/bffbg19/bffbfbcffbg13/dffdg18/bg",
  "19/cffcfffbg11/bg116/bfffffbg114/bg24/eg53/bfffffffbffbfffffbfffffff9g48/bg24/eg21/bff",
  "fffag11/bffbg22/dfffdg36/adbffdg19/dfffaafbf"]

/-- Packed bitset 45 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask45 : Nat := sunMask% [
  "g10/ddfeg74/dffffffdg10/ddffffffdffffdg60/dffffdfffffbbffffbg11/dg124/ddg76/dg25/bbffd",
  "fffbg18/dg38/b9g23/bfdfffbffffffffbbbfffbb9fbffbg16/dg47/dfdfffdg100/eg20/efffffdffff9",
  "g43/bbg22/dfffddg17/dbfffbfbbffbg121/9g16/dffdg38/bfffffcaefffbfffffffffdfdffdg345/dg3",
  "6/bg27/cefefffffffbg12/efag220/dffddffffddg41/bg29/bfffffffbfffbg17/bfffffbg83/bg19/bf",
  "f9ffdg16/dffdg39/9fdfffbffdg13/dffddfcbffdg17/bg65/dg11/dfffffbfffffbg114/bffffffbfbff",
  "bg66/bfffffffbffbfffffbfffffffdg214/"]

/-- Packed bitset 46 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask46 : Nat := sunMask% [
  "g11/dfabfbg24/dfffffffbg38/bffffffffbffffffaffdffffff9ffff9g18/eg34/bffffffbffffbfffff",
  "bbffffbg11/9cg119/dffffdg18/dffffdg42/dg35/b9ffffefbg15/effdg39/bffffeceg16/bfdfffbaff",
  "fffffbbbfffbb8fbfbg13/eg47/dfffffdg88/bfffffffbffbbfffffbffffbfbbbffbffffffeg222/9g11/",
  "9g16/dffdffdg41/eaefffbg11/dffdg19/bg37/bfffbg18/bbffbbg13/bfffffbffbg13/dffffdcffffdg",
  "12/cffdfdg42/dg23/cg125/ddg36/bg14/bg12/ccffff9ffffbg12/efaffbg216/ddfffdddfffdg41/bg1",
  "1/bg17/bffffffbg22/bfffffbg83/bg19/bffbg19/dffdg39/bfffffbg10/bbg116/bfffffbg114/bffff",
  "ffbfbffbg12/eg53/bffffbffbffbfffffbfffffffdg95/bfffffbfffffffff9f9fff9g21/dfffffffdg11",
  "/bg19/bbfbg22/dfdfbafb9"]

/-- Packed bitset 47 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask47 : Nat := sunMask% [
  "fffffffffbfffbfffbg21/efffffffffbfbg22/effbfbeffbg15/bfbfbeefbffffffaffag20/effeg38/bf",
  "ffbbffffbbbffbbbffffffbfffbfaffabg223/bbffffeafffbg12/efeeffeeefffffffffbbg23/aeefbeae",
  "ffbfffffbfbfffbfbfffbbaeefffffbbbffffffafffbg13/efffffffeeg13/bg18/bfeabbefffbffffbbbg",
  "24/bafabfaaffbbg12/efffffeefeg32/aafabffeffbbfffbbbbbfffbffffffeeg122/bffbffbbg21/efff",
  "ffffffbffbg20/bfebbfbfffbfffffbfffffbg13/bfbffffffffbbg18/eeffeeeeg38/eaefffbffbfffbff",
  "fffbfbbffafbfffbfbbbabfbffeg19/eeffffeefffffffffbfbbg19/abeabbefeg10/bffffbbfbbfffeabf",
  "ffffffefffffeg17/effeg68/effeg11/effeg17/efeeffefeeg38/eg23/effefffffffbg10/bg13/efeef",
  "fefeeffffffffbffbfbg24/eeffbfbfffbbg133/effffeeg16/efeeg44/eeg22/eefffffffffbg77/bffff",
  "ffbfffffbffffbbffffbfffbfbaffeffafffbg13/effeg14/bfffbbg20/eeffefefbfbffbbbbffffbg19/a",
  "fbbfeeg22/efeeg11/bbbg18/eaeabffbefbbffffffbbfffbbffbg59/bbg29/bffffbbg10/bbffffbbg114",
  "/bg42/bbfffbg18/bbfbfbfffffffffbfbbbfffbffffffbbfffbffffffaffag41/bg20/eefeg20/bbfbfff",
  "afafffffffffaffbffaffbg34/bbg20/afbbfeeefbg16/bffeaefbf"]

/-- Packed bitset 48 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask48 : Nat := sunMask% [
  "g13/bg35/bg53/beg12/eg20/eg53/bg17/bg228/bfffffbg22/eeefffffffffbbg23/effffeeeg21/bafe",
  "ffffffbfffffffbfffbg13/efffffffeg43/bfffffbg55/eeg34/eefefffffffbfffffbbbfffbffffffeeg",
  "221/bg10/bbg22/eeeg39/eaefffbg12/bffbffafffffbg36/eg41/eg10/bfffffbffbg37/eg71/eg151/e",
  "fffffffffbg29/eefffffffffbg317/bffffffbg10/bg11/bg10/bg78/bg19/bffbffeg38/bg19/eefeg14",
  "/bbg104/bg11/bfffffbg114/bg42/bffffbg35/bfffffbg21/eg63/efeg21/bfffffafefffffffffbffbg",
  "62/effffeeffbg19/eaefbf"]

/-- Packed bitset 49 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask49 : Nat := sunMask% [
  "g13/bg65/beg18/bg17/bg20/effeg50/bffbg14/bffbg225/bg22/eg47/eeeg10/bfffbfbfffbg126/baf",
  "ffbg12/eg56/bffbbfffbffffffeg224/bffffffffbbg19/eg44/eaefffbffbfffffffffbfbbffffffffbf",
  "fbffbg25/eg44/efeg57/effeg68/effeg115/bg24/eg47/eeffbfffffbg205/eg112/bffffffbg10/bbff",
  "ffffffbfbffffffbg65/efffffbfffbfbffffbg19/bfbbffeg76/bbfffffffbg90/bffffbbg10/bbffffbb",
  "g114/bg81/bfffbfffbg111/bfffffefffffffffbffbg71/bg19/efffbf"]

/-- Packed bitset 50 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask50 : Nat := sunMask% [
  "g13/bg35/bfbg22/eg24/bfffbefffffffffbg23/effeg38/bffffbfffffbbffbbbg10/bfafffbg223/bbf",
  "fffeg17/effeg14/bbg23/afeffeeeg10/bfffffbffffbaefffffffbbffffffag17/eg51/bfffffbg31/af",
  "fffbg54/aafaffffffbbfffbbfbbfffbffffffeg222/bfbfffffffffbg19/eg44/eaefffbffbg15/afffff",
  "bffbbg27/eg38/bbfffbffeg10/bfffffbffbg19/eg17/eg71/eg164/bg26/efffbfbfffbbg239/bg77/bg",
  "29/bffffffeg17/effeg18/bbg21/effefffffffffbbfffffbg19/bffbg40/bbg19/eafafffbffbfffffff",
  "bbfffffffbg96/bg11/bfffffbg114/bg81/bfbfffffbg18/bg65/effeg21/bg17/bffbg40/bg21/bfbfff",
  "fffbg20/bffbf"]

/-- Packed bitset 51 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask51 : Nat := sunMask% [
  "g13/bg65/bfffbg15/bfbfbfffbffffffbffbg20/effeg49/bbffbffffffffbfffbfbfffbg224/bfffffaf",
  "ffbg12/eg48/bfffbfffffffbfffbfbfffbbbg124/bafffbg12/eg56/bffbbfffbg133/bg65/bfffbg11/b",
  "g25/bg19/eg45/bffffbg18/bfffffbfbffbbg25/eg72/bg31/eg267/bfbg322/bg17/bbffffbfffffbbg7",
  "7/bfffffbffffbg19/bfbbg79/bbfffbbffbg90/bffffbg11/bbfffffbg114/bg81/bfffffffbg18/bffbg",
  "89/bg15/bffbg71/bg20/bffbf"]

/-- Packed bitset 52 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask52 : Nat := sunMask% [
  "fdfffff9fffdfabfaffffffff8f9acg11/dfffffffbfbbg12/eg22/bffffffdfabaffffafecffffff9ffff",
  "9fffffeffffffcffffcg34/baffffffcffffcfbfffadffbbbg12/8bfff8g113/ddffffdg66/dg35/b9ffbf",
  "efbfag55/b8f9afe8ffeg11/bffbbfbfbbafefbbffbb99ffb989ffa9ffffff99f9b9g11/dg30/bbabeadff",
  "fefdff9g26/b9ffbbafbfa9ffffffeafbebg11/dg22/bbffffffe9f9ade9ffeffff9bfbbbfbbffffffefbf",
  "fbg217/dg11/8g10/bcf9g44/bfebffeaffffbffbfffbffbffefeg18/bbg12/bffffag19/bfffbg11/efff",
  "fffbbffaaffffeefffffffbffbfbbffafffffbefffffddffffdcffffcg23/dg23/efffffffffdfdcfffffd",
  "ffdg13/ecfefffffffbg23/adg11/dffffffffbfbg11/beffffffffbfecfffffeffffffffbfbfffbaeffff",
  "feg13/ddbfffffffff8ffbeg21/bbg26/ccffef9ffffbg12/afafebfffffdfffffffdffeg19/dffffdg30/",
  "dffffeffffeeg18/dffffcg108/d9fff9f9fff999fff9ffffff99fbg20/bffbfbg11/bg13/dfffbfff9fff",
  "bfffbg16/bbfffffbffffeeg34/bbg11/eg16/eg12/bfffeg15/bffbffdbg10/dfdg22/bg22/9a9affbffe",
  "fffffffbbbfffbbbbff8bbfefffffbbffffffffbfabg10/eg45/bfa9g14/bfb9ffbfabffbfbg109/bfffbb",
  "ffffffbfbfbbffffffeffbg36/bg19/bffbbbbfbffbffbbaaefefffddfffdbg18/efdfcg42/cefffcfffff",
  "ffff9fbffffffbbbag13/bfbfffbfabfafffffffeafbfag19/bbffbg11/effffffeafbbeeeffeag15/efef",
  "bafba"]

/-- Packed bitset 53 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask53 : Nat := sunMask% [
  "g11/dfeg11/dfdfdg35/eg29/dg11/cffffff9ffff9fffffeg11/cg35/effffffdffffdfffffbfffffbg13",
  "7/dg102/b9ffffefbg57/b9fdg21/bfffffbaffffbffbfbbffbf99g10/99ffbg55/dg30/dg16/eeg47/dfd",
  "fdfffffffffdg14/eg222/dg11/8g10/bg47/bfffffeag11/bg27/bg12/bffffag35/efffffffbffbbffff",
  "feg13/bffbg18/dfffffcg47/efffffffffdfdg151/dg10/8g53/ceffffdffffbg12/efaffffffffdfffff",
  "ffdg58/dg10/eg18/dffffcg108/ddfffdfdfffd99fffdffffff99g57/bfffffffbfffbg16/bbfffffbg83",
  "/bg136/bg83/bfffffbg113/bbffffffbfbfbfffffffeg63/bbfffffbffffbbffffffddg23/efdfeg42/dg",
  "143/"]

/-- Packed bitset 54 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask54 : Nat := sunMask% [
  "g13/abfbg32/bg38/bffffffffbffffffbffeffffffbffffbg65/efffffaffffbbg12/ag227/bbffffefbg",
  "58/afffffbg17/bffffbbaffffbffbbffffffbfffbg163/eg29/eg234/ag58/bfefffeag77/bfffbg18/bb",
  "ffbafffffefffffffbfffffbffbg24/eg84/eg82/efffffeg74/bg27/eefffffffffbg12/afaffbg227/bg",
  "41/bg29/bg11/bg17/bfffffbg40/bbg41/bg19/bffbg62/bffbffbg11/bg30/bfbg83/bfffffbg113/bbf",
  "fffffbfbfbbg70/bbfffffbffffffefefffffffffbg65/effffeg11/bfffffffbg15/bfbfffbg41/bg19/b",
  "ffbffffffbg19/bbfbb"]

/-- Packed bitset 55 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask55 : Nat := sunMask% [
  "fffffffdfffdfeg11/dfdfdg76/ecg88/bg138/dg102/b9ffbfffbfag77/bffbffffffefffbfffbfffffff",
  "99g10/99ffbg55/dg30/dg16/eeffeg49/efffeg19/eg222/dg11/8g10/bffdg50/eag17/efeg18/bg13/b",
  "ffffag52/eeg13/bffag13/dffffdfffffcg60/cg22/edfefffffffbg23/ag35/bg29/bffffeffffffeg14",
  "/dbfffffffff8g53/ceg22/efeffffffffdfffffffdffeg65/eeg18/dffffcg115/dfffd99fffdffffff99",
  "g57/bfffffffbfffbg16/bbfffffbg83/bg125/bg89/9fffffbg114/bfffbbffffffbfbfbfffffffeg39/b",
  "g35/aaefefffddfffdg21/dfcg59/bfffffffffeg116/"]

/-- Packed bitset 56 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask56 : Nat := sunMask% [
  "g13/eg92/eeg24/eg313/bfeg56/effeg20/bffffffefefbbffbfffffffbfffbfffffffbbffbg91/efffef",
  "ffffffeeffeg43/efffeg25/eg245/bffbg104/bffffag67/bg22/effffeg86/eg79/eg29/eg15/bffffff",
  "fffaffbeg73/efefeg108/eg113/bffffffbffffbffffffbffbg55/bg11/bg16/bbg10/eg78/bg137/bg77",
  "/bfffffbg114/bfffbbffffffbfffbbffffffeg77/efeg32/eg42/eg40/bg10/bffffffffbfffbg53/bg24",
  "/"]

/-- Packed bitset 57 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask57 : Nat := sunMask% [
  "f3fbb3fbffbffbffeffffffffbfbaaff7ff7ff7ff7fffffffbfbbg26/bfffbff6f7ffffffff37bf3fb6f62",
  "ffffff3fff3beffefeffffffbffbbfeffeeg48/b7g11/3fff3bafff2ag111/7f77fff77g16/7f7f7ff7g12",
  "/7f7777g50/7g10/bffffeffaefffffffabebefefeeg45/bffffffefffbfffeffbfbffbaefffb3fbb3ffff",
  "fffffaefffffffb373bfeff6efff7ff7fffffff773f3g32/7fffffffffbbfbbbg12/7ff777effeefffffff",
  "6ef76f7ff6e7ff7fffffffff7ff77g31/7feffffeffefffffffef6g114/7b7fff73g22/eg17/73g30/bg10",
  "/bbg10/7fbbfbfffffffffbg10/aeebffffeeg45/bffffbg18/affff33fbb333ffbg13/3f6ff27f6ef7f77",
  "ff7fffffff37bfbg32/6f7f77ff77bbfbbfffef327ffff77fffffeffffeg15/7ff7ffff7ffffff7f77g38/",
  "6ffff77ff7f7ef7g15/efffefffffffef6fffff6fe7g12/7f7ff7g36/6fffe77f7fffefffe7g15/bffffff",
  "ff27f32effffff777fffffffff777373g30/2f6f7f77fff7ffffffa66f22g24/66ff76fffffff7fff7g42/",
  "7fff7f6ffff77fff77eefffeg111/bfbfff7f3g12/3ff3g20/3ff3fbg29/bffff7f77ff7377f3ffb7ff73f",
  "ff7f3fff7f3effeeg13/ef76e7g15/733g30/ef7f7feffff3ff777g14/3f73bg15/77fffffff7g11/7ff3b",
  "bg25/bfffbffffffbbfffb33fb7g11/bg10/eeeffffffff6f26g58/7fffff2fff7f37ff7f3g109/bfffbbf",
  "fffffbffffbg12/7f7fff7f7fffffffff7ff77g33/7fffbffffbfff77fbf7f3fffffffbg18/efffeg66/bb",
  "fbffffffff3ffffb33ff3bbbfbffffffffbbfffbfffffff7g10/bff37bg48/b37f3b"]

/-- Packed bitset 58 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask58 : Nat := sunMask% [
  "g13/bg35/bfbg47/bfbfffffbg17/eg12/effeg49/bg12/bffffbbg233/eg17/effeg45/bg17/bfbffbbff",
  "fffbfbbbg24/effeg17/bfbg66/eg312/bfbfffffffffbg19/eg45/bffffbg56/eg15/bfffbg42/bbfffff",
  "fffbg13/effffeg249/bg32/bg17/bfffbbg221/bg42/bffffbg29/bg18/bffffbfffffbffffffeg17/eff",
  "eg18/bbg41/bg91/bg10/bbffffbffbg229/bffffffbffffbg72/bffffbg108/bbfbg13/bg47/bg49/bffb",
  "b"]

/-- Packed bitset 59 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask59 : Nat := sunMask% [
  "g16/eg11/abg21/bbg30/bffeg12/bfbfffffbg27/bbg54/bg17/bffffbg341/eg10/bbg24/bg79/eg242/",
  "bg30/bg11/bg25/bg11/effffffeg70/bfffffbfbfbg23/bffeg16/bfbfbg32/eg12/bfffffffbg124/eff",
  "fffffffefffffeg102/bag22/bg34/eg19/bg222/bg77/bg23/bfffffbg10/eg35/bbg41/bg63/bbbg29/b",
  "fffffffbfffbfffbg114/bg114/bg89/bg37/eg95/bg37/bg51/bffbf"]

/-- Packed bitset 60 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask60 : Nat := sunMask% [
  "g16/eg10/baag69/bfbg102/bg243/eg107/eg103/efffefffffffeeffeg319/bffbg56/bg47/bfeffag66",
  "/bg23/effffeg102/eg11/eg107/bffbbg55/bg244/bg18/bffbg67/bg24/efffeg78/bg137/effffffffe",
  "g189/bffffbffffffbffffbg77/bg37/efffeg78/bg11/bbg10/bbg82/"]

/-- Packed bitset 61 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask61 : Nat := sunMask% [
  "f7fbg12/eg11/eg57/6f7fffffffff7bg23/eg431/eeg106/eg22/7g52/eg127/7g130/eg82/bfbg34/7g4",
  "7/6g12/bg251/77g59/7g47/7g59/7g11/7g118/bg23/7g63/7fffff7f3g24/eg69/7f7g110/bfffff7fb7",
  "g356/eg97/bg92/"]

/-- Packed bitset 62 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask62 : Nat := sunMask% [
  "f36bfbf37f3ffbefebfbefabfbebabf37bfbg19/77f6g20/beaabf36f6fffffffff7b3bfb7f2fef66ffbf7",
  "33fbfeafbef7f2bff733fafeaabg18/efff6fffffffff7fffffffffafeaabaf626fffffffbf773baf762g1",
  "15/bf733fbbfbfbf37f3bffffffb3733bfff7g15/77f7ffffffff77fffffffffbbfbbbbbfbffb3f33bb373",
  "7bf3733ff36ffbbbffbfbaefebe26f2ba26f2bafefabg18/e67f6fffffffff7fffffffffaaefaba2ff6fe2",
  "ff2bf37f3ba37fffebeafbbbfbbfffffffeaefabaeebafabebabg19/effeffffffffbfbffffffffeafaafe",
  "aeaffbafaabbbfbbbffffffe3faffb37fffbaeafbe26ffba26ffba36afbff7g16/67g10/bfbfffffffffee",
  "effa27affa2fafbb37bffabfafff76ffff77fffbaefebff6fffb26fabb36fabg19/67g10/37fffffffffba",
  "effbfffffff6ffefb37fbbb37fbfefeafbbffbbfbfefebefefefbfebffafeebbg18/eg14/bffffffffafea",
  "bbafeaefaffaabffffffaffaafef6efbffffffbbeefbea6ffbae6fbbab6ebbff7g15/ee7g10/b7ffffffff",
  "faaeebbae6effaafebbbb7fbbab7effe362fbb3f73fbaeaebf26f2baf632ba3e22fff77g27/3fbffffffff",
  "aaeaabaf626faff22fb3737ba3723fef6ffbff7f3ffffaebef6f2befefafeff26bff77g14/eff76fffffff",
  "ff7bg11/bbbef626feff2abff73bbeff22ff766fff7777ffeefefe6ef6fef67fff7777g43/eeeeffe6666f",
  "f7f77fff777fef766fffffffbffbbffeefeff77f2fb7632fb7672bff77g15/677g11/bffffffffbeebabb6",
  "636fb6ff2bbf733fb7733fef66fffffffffeeeefffff6ff7777ff7666fff77g27/77fffffffffeeeeefe67",
  "66fe6f76fff777fe7766febeffffbffbfbaeeefe36f6fa27f2fff777fff7g16/67g11/7fffffffffaaeeaf",
  "f2666fa2f66ff3773fe3766fe762fbb773ffffebebe76f2baff3abafea2g19/e77f6ffffffff77bfffffff",
  "fafeaabe7626fffffffb7733ba7723fe362fbb373bfbbeaefe37f2ba3632ff7777fff77g14/e7f76ffffff",
  "ff37bffffffffabeafba36a6fb3f22bf77f7fa3f2ffff6fffb37b3ffeefefe26f2bffffffaf6b2bff7g15/",
  "e67f6ffffffff37bffffffffaaebabffffffaaff2bb37b3fffffffefeafff7733fbeefefff7f3fb6632fa7",
  "62ffff7g15/e6ff6ffffffff77bffffffffaeeaafa6626fe6f2afb7f33fa7722feb6affb37bfffaeafbe26",
  "ffbaf6bfbe37afbff7g15/eeg11/3g10/aaeaffaf6afff7ffffb37bffa37afff377fbbf73ffbbfbg14/b37",
  "b7fff77g15/7777ffffffff37bffffffffbbfbfbb3737fb3fbfbf777ffbb737fffffffbb733ffffeefe26f",
  "2ba2632fa362fbfff7g14/e6ff6ffffffff37bffffffffaaeaabbb737ff2f62bff733bf7766ffffffff373",
  "3ffafaefef6fafeeefefe36a2fff77g14/e6776ffffffff37bfffffffffbfbbff262efe6f66ff3f33fe37f",
  "2f"]

/-- Packed bitset 63 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask63 : Nat := sunMask% [
  "f7fffff3fffffbeffbfffffffbfffbfb7bfbg43/beffbf3g12/7fffff7fffffffffbffb3fbg14/bbfaffag",
  "20/efffeg19/afffafaffa6fffffffbfffbfaffe2g115/bff33fbbg17/b73fbg19/77f7g19/bbffbbbbfff",
  "fb3f37bb37b7bff733fffffffbbfffffaefebfffffffbffebbfeffbg19/77f7g20/aefeba2ff6ff3fffbf3",
  "ff7bff7g112/3fbfff7ffffbafffbfffffff2effbaf6bfbg43/eeffff27affbbfbfbffffffeg125/bfffeg",
  "13/affefbg18/eg23/afffbbaffeffbffffbffffffeffeeg13/bbg11/effffbbeg21/eeg22/aaeg10/bfff",
  "ffbffbfaffffffbfbffbbffffbfefefffffffffefaffbeag44/efffefefeeefbffbg24/7g19/eff7fffff7",
  "g14/eff77g34/7ffff7fffeff6fffff7ffffff7g16/7fffff7g54/7ffff77g10/77g15/efeffffffff7e3a",
  "fbf67fbff77g15/6f7g22/efabb66befb7ff7bbf7b3g116/bfffffbffbfbaffeffffffffaffafff77g21/e",
  "g34/b3f77ff37f3fef76fff7f7fbbff7g17/7abg24/e7ff6g19/bfefabe7ef6fffffffb7ff3faff73ffff3",
  "fbbffbffbfefefffffffffefag25/eff76g19/afeffbaf6a6fbff7fbff7f7faff2fffffffffbfb3ffeefeg",
  "37/e6ff6g31/bbfffbbbfb7g16/33ffeeg10/6ffafef66ffff7g15/e6ff7g19/bfffbfa66a6ff7f3ffb7fb",
  "3fbf733g112/7fbg25/b7fffff77g15/7777g26/3fb7ffbfbfbf77fffff737fffffffbfff3g16/3bfbffbf",
  "bfff7g18/6g25/bfff7ffff77bfffb3ffff66ffffffff3f33ffaffeffffffffeffefebeaffff7g15/e6776",
  "g23/bff66eeff7f77fffffffefffaf"]

/-- Packed bitset 64 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask64 : Nat := sunMask% [
  "g13/beffbg61/bfffbg54/effeg20/efffeg23/bg13/bfffbfbfffbg224/bg24/eg46/bfffbfffffffbfff",
  "bfbfffbg126/bag16/eg59/bbfbfbffffffeg233/bbg18/eg21/eeg23/bg17/bffbfag19/efeg15/eeg56/",
  "bg47/eg71/effeg142/eg22/eg26/bfffffffbffffbg133/effeg85/eg88/bg12/bfffffbffffffffbfbff",
  "ffffbfffeg41/eg24/bffffffbffffbg19/bfbfffeg40/eeg34/bbffffbffbg17/bbg43/eg27/bg10/bffb",
  "ffbbfbffbbg114/bg87/bfbg22/bg47/eg40/bbffffeeffffffffbffbffbffeg65/bg19/efffbf"]

/-- Packed bitset 65 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask65 : Nat := sunMask% [
  "fffffffbfffffbfffbg13/bfbfbg102/affag48/bg13/bfffbg229/bg88/bfffffbg126/bbg16/effbfbg5",
  "5/bfbfbg132/bg17/bg51/bg12/bg25/bg18/eg67/bfag17/bfeg16/beg57/bg47/eg71/effeg209/bg126",
  "/bfbeg76/bfffffffffbfeg119/bfffffffeg75/bffffbfffffffffeg92/bbffffbffbg21/eg19/eg62/bf",
  "fbffbffbg203/bfbg18/bfffbg19/bffbfbg64/bg14/bffbffbg16/ebfag48/bg19/efffaf"]

/-- Packed bitset 66 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask66 : Nat := sunMask% [
  "fffffffbfffffbeg10/bfffbfffbfbg43/bfffbg33/bg17/bbffffag24/eg23/bffffaeg11/bfffffbg224",
  "/bfffffaeffbfffffffbffffffeffbg43/bfffbfffffffbfffbfffffbg127/afffbfffffffbfffbfffbfbg",
  "51/afffbfffbg136/eg18/bg47/bfffefffffffbg25/bg11/effffffeg22/eg23/bg20/bffffffffbfbg10",
  "/eg17/eag316/ebag26/eg26/bfffefeg140/effeffffffffeffeg192/bg10/eg41/eg27/efeffffffbg19",
  "/bfbbg80/bfffbfffbg17/bbfffeg13/ag53/bffffbg11/bbfffffbg114/bg81/bfffffffbg22/bg22/bfb",
  "g22/eg56/bffbffbg19/bg48/bg23/bf"]

/-- Packed bitset 67 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask67 : Nat := sunMask% [
  "f7fffffbfffffbg15/bfffbg84/bg16/bbg53/bffffaeg11/bg230/bfffffag77/3fffbf7fffbg127/ag15",
  "/bfffbfbg55/bfbg155/efbg51/eg33/bg18/eg67/bg10/bg10/eg17/ebg107/7fffff7g53/7ffff7g143/",
  "ebafffffffff77g15/7f7g28/efeff7ffffff7g127/bffeg14/bg71/bg10/7g24/eg26/7ff7g29/eg11/7g",
  "12/bg20/eg30/77g27/effffff7fbg22/bg44/7ff7g32/bfffbfffb7g17/bfffeg13/afffeeg24/7g23/bf",
  "fffbg11/bbg147/7g23/77g29/bfffffffbg22/bg22/bfbfff7g18/7g34/77bffff7g14/bffbffbg19/bff",
  "ff7g17/77g24/bffffffff7f77g13/"]

/-- Packed bitset 68 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask68 : Nat := sunMask% [
  "f7fbfbf3ff7ffbfffbffffffffefebg58/eg29/3ffffbg11/bbg52/bbffffeeg11/bg228/bfbfffffag77/",
  "efffffffffbg11/bfbg18/ebbg52/bbffffffffefefffffbbbg13/7fffffafbg13/bffffffff7g52/6feg1",
  "5/77ffff7fffffag15/bg61/6fffff77ffbg23/bg69/eg33/bfffbg10/bbg70/bbfffffffffbg10/ebg65/",
  "bg41/bfbffffffffeg41/7g12/bfffffefffffeffff73fbg140/efefffffffff77g17/7g23/bffffffefff",
  "ffffff73g129/eg41/7g35/eg18/77fff7g20/eg27/7f7g29/efffffffff777g10/7ffffffbfffeg11/efb",
  "g28/77g34/6g24/3g27/7g16/7ff7g39/7b7g14/7ff3g16/bg27/7ff7g22/bbg16/bbg171/777g22/bffff",
  "fffff7fffff77g35/ebag29/7g34/67ffff77g14/3ff3ffbg14/efffffffff7g17/77g23/bbfffffeffff6",
  "7ff7f37fffffff"]

/-- Packed bitset 69 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask69 : Nat := sunMask% [
  "f7fffff3fffffbfffbg11/bg88/3g16/bbg71/bg228/bg95/bg127/bg79/eg259/bg70/bbg20/eg186/eff",
  "ff7bg142/efefffffffff77g17/7g23/bg16/7bg129/eg77/eg44/eg29/7g41/7g10/7g10/eg11/efbg28/",
  "77g34/7g24/3g44/7ff7g40/b7g17/7g44/7ff7g22/bg17/bg174/7g38/77g36/bbg29/7g34/67fffff7g1",
  "4/3ff3ffbg14/efffffffff7g17/77g23/bbg11/7g13/"]

/-- Packed bitset 70 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask70 : Nat := sunMask% [
  "f7fffff7fffffbfffbffffffffeffbg88/3g17/bg396/bg121/7fffffbfbg22/7g54/eg15/77ffff7fffff",
  "bg83/77ffbg23/bg374/7g24/effff73g154/7g42/bg16/7bg231/7g48/7g42/77g10/7ffffffbg15/efbg",
  "28/7g35/7g52/7g16/7g42/7b7g17/7g16/bg27/7g25/bg17/bg213/77g37/bg64/77ffff77g14/7g30/7g",
  "17/77g23/bg15/7f3ffffffff"]

/-- Packed bitset 71 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask71 : Nat := sunMask% [
  "f7fbfbfbfffffbg12/efebg58/eg29/3g16/bbg52/bbffffeg12/bg230/bfffffag77/efffffffffbg121/",
  "7fffffag15/bg61/6feg243/bfffbg11/bg70/bbfffffffffbg10/eg161/7g24/effff7g145/eg10/7g17/",
  "7g23/bffffffefffffffff7bg129/eg77/eg19/7g24/eg29/7g29/eg11/7g17/bg15/efbg28/77g34/6g69",
  "/7ff7g40/b7g17/3g47/7g22/bbg16/bbg171/777g38/7g37/bbg29/7g34/67fffff7g14/3ff3ffbg42/77",
  "g23/bbg11/7g13/"]

/-- Packed bitset 72 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask72 : Nat := sunMask% [
  "f7fbfbfffffffbg12/effbg93/bg11/bg59/eg327/efffffffffbg32/ebbg52/bbg32/7fffffbfbg75/7g1",
  "7/77ffff7fffffbg15/bg61/6fffff7fffbg225/bg11/bg65/bg41/bg52/7g24/effff73g144/eg10/7g17",
  "/7g23/bffffffefffffffff7bg207/eg23/7g50/7g40/77g17/bg15/efbg28/77g34/7g69/7ff7g39/7b7g",
  "17/7g47/7g22/bg17/bg174/7g32/7fffff77g36/bbg29/7g34/77ffff77g14/7g48/77g23/bg26/"]

/-- Packed bitset 73 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask73 : Nat := sunMask% [
  "f3fbfffffffffbefeffffffffbfbag26/7g26/bfff6f6fffffffff7b7fffffffff7eg10/eag11/bffffeg5",
  "3/6eg10/7g358/eebbg53/bffffffffafeaffffbg21/efefffffffff7g12/7g16/77g30/efffeg127/eg12",
  "/eg70/efffffaag26/beg10/e6fffffefffff7g17/7g52/373g10/eag16/efffff7g47/66g11/bg23/eg10",
  "/eg12/7g53/6ffff77g141/7f32fffffffff77g15/7f7g24/bfff6f6ff7ff3g16/eg21/7777fffffffff77",
  "g46/767ff6f7ffff7f7ffffffffbg11/afeeg74/2f7fff7f77ffffffff7f7g23/7g27/7ff7g28/77ffffff",
  "ff7f77fffffffff7g12/eefffffffff6g30/77g27/6f6ffff6g69/7g26/bffffffffbfffff7fb7g21/efeg",
  "10/bafffefffff7g19/7g23/bfff7f7g10/bg118/7g53/77g29/77g34/efffffffffef7g65/6eg26/bfbg2",
  "2/77g16/77g24/bg25/"]

/-- Packed bitset 74 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask74 : Nat := sunMask% [
  "f7g11/bffeffffffffbffag59/7fffffffff7bg35/bg431/bbg53/bg16/bg21/efefffffffff7g29/77g30",
  "/eg131/eg12/eg70/eg33/bg11/effffffeg76/3f3g28/efffff7g60/bg23/eg83/7g141/7f32fffffffff",
  "7g16/7g26/bfff6ffff7g137/efeg75/7fffff7ff7g34/7g27/7ff7g28/77ffffffff7f7g23/eeffffffff",
  "f6g30/77g27/6f7g74/7g26/bffffffffbfffff7fb7g35/bfffffffff7g19/7g23/bfffff7g10/bg172/77",
  "g29/77g140/bg68/bg25/"]

/-- Packed bitset 75 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask75 : Nat := sunMask% [
  "f3fbfffffffffbg14/eg26/7g32/6g11/7g10/eg23/bg59/eg371/bbg53/bg38/eg41/77g34/eg127/eg83",
  "/eg33/beg17/eg76/bfbg10/eg17/eg90/eg23/7g53/6ffff7g144/bag10/7g15/7f7g28/6feff7g137/ef",
  "eg75/6f7g17/7g51/7ff7g28/77ffffffff7ff7g33/eg30/77g27/6f7ffff7g69/7g35/bfffff7fb7g34/b",
  "bg29/7g23/bfff7f7g10/bg172/77g29/77g112/7g27/bg42/77g24/bg25/"]

/-- Packed bitset 76 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask76 : Nat := sunMask% [
  "f7fbg24/eg26/7g30/6f7fffffffff7bg23/ag539/eg22/7g17/7g34/eg127/eg90/eg38/effffffeg76/b",
  "fbg34/7g47/6g12/bg249/7f77g26/7g77/7ff7g59/7g11/7g142/7g27/7ff7g29/7ffffffff7f7g34/7g3",
  "0/77g27/6f7g74/7g35/bfffff7fb7g45/7g19/7g214/7g30/7g142/bg92/"]

/-- Packed bitset 77 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask77 : Nat := sunMask% [
  "f7fbg51/7g30/ef6g11/7fffffffff7eg82/7g11/7g497/7g34/eg127/eg90/eg27/eg17/eg76/bfbg119/",
  "eg23/7g58/77g155/7g15/7f7g28/6f6fffff3g52/7g46/7f7fffffffff7f7g22/eg75/6g19/7g51/7ff7g",
  "29/7ffffffff7f77g64/77g27/6f7g74/7g26/bffffffffbfffff7fb7g65/7g23/bg16/bg173/7g30/7g20",
  "9/bg25/"]

/-- Packed bitset 78 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask78 : Nat := sunMask% [
  "f7fbfbfffffffbg12/efabg25/7g25/bbffbff6g11/7fffffffff66g11/bfbfffffffffbg40/7g12/bffff",
  "72g10/77fbg223/7g11/ag71/7fffff2fffff7fffbg32/ebbg52/bbg11/bbg67/77g34/7fffff77g120/eg",
  "90/bg15/eg10/beffbg10/bbg26/7g11/7g13/bffeffffffffbfff7fbbfffffff773fffffffffaebg51/3g",
  "13/bg41/eg10/eg12/7g28/7g17/7ffffff6ffff77g144/eg10/7g15/7f7g23/bfff673eff6ffbfff73g10",
  "/6eg35/7g46/767ff6f77fff777g20/efeg12/ag62/6f6g17/7g24/eg26/7ff7ffffffff7g17/7f76g10/7",
  "7g33/efbg10/7g17/77fffffffff7g17/7f7ffff7fbg67/7ff7g32/bff7ff77b7g34/bbg29/7fffffffff7",
  "g12/bbfff7b7g10/bbg116/77g10/bg42/77fffffffffbg17/bf37ff3fbfbf7g37/bag10/7g18/7g28/b7f",
  "fff73bfff77g20/bg25/7g16/77g23/bfff373fff7f7g14/"]

/-- Packed bitset 79 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask79 : Nat := sunMask% [
  "f7fbfffffffffbg41/7g32/eg22/6g83/eg237/7g11/ag77/2fffff7g92/bg11/bg68/77g34/7fffff77g1",
  "20/eg90/bg15/eg10/beg79/bg16/bg10/eg108/eg23/7g53/6ffff7g156/7g17/7g30/efffffffff7g130",
  "/efeg75/eg19/7g51/7ff7g29/eg11/7g64/77g34/7g69/7g35/bff7ff7fb7g65/7g23/bg16/bg172/77g8",
  "9/7g18/7g34/77fffff7g20/bg42/77g33/7f7g14/"]

/-- Packed bitset 80 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask80 : Nat := sunMask% [
  "f7fffbfffffffbg74/6g22/6g11/bg71/6g11/7g413/bbg80/77g34/7fffff77g120/eg90/bg15/eg10/bf",
  "ffbg83/bfffffffffbg77/bg65/7g28/7g29/77g155/7g17/7g23/bfffff7efffffffff7bg227/7g54/7ff",
  "ffffff7g19/77g10/77g46/7g17/77fffffffff7g19/7ffff7fbg103/bff7ff77b7g65/7g22/bbfffff7g1",
  "0/bbg171/7g10/bg23/7fffff7g49/7g18/7g29/7ffff73bfff77g64/7g23/bfffffffff7g16/"]

/-- Packed bitset 81 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask81 : Nat := sunMask% [
  "f7g11/bg41/7g26/bfffff6g11/7fffffffff66g82/76g10/77g495/77g40/77g120/eg90/bg26/beg96/b",
  "fffffffffbeg108/eg23/7g46/7ffffff7ffff77g155/7g15/7f7g28/7feffeffbg15/7g36/7g46/767ff6",
  "f7ffff7f7g20/efeg75/6f6g17/7g51/7ff7g28/76g10/77g46/7g17/77g27/7f7ffff7g105/bff7ff7fb7",
  "g65/7g23/bg16/bg173/7g29/77g112/7g27/bg77/7f7g14/"]

/-- Packed bitset 82 in the quad geo2r11pos z certificate. -/
noncomputable def certificateQuadGeo2R11PosZMask82 : Nat := sunMask% [
  "f7g11/bg74/6g21/66g11/bg52/7g18/6g10/77g495/77g40/77g120/eg90/bg26/bg97/bfffffffffaeg5",
  "2/bg13/bg41/eg23/7g28/7g24/7ffff77g155/7g17/7g23/bffffffefffffbg15/7g36/7g47/77fffffff",
  "ff777g20/efeg95/7g51/7ff7ffffffff7g19/76g10/77g46/7g17/77fffffffff7g19/7ffff7g105/bff7",
  "ff77b7g65/7fffffffff7g12/bbg16/bg173/7g29/7g113/7fffff7g89/bfffffffff7g16/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R11PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R11PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R11PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R11PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R11PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R11PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R11PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R11PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R11PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R11PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R11PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R11PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R11PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R11PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R11PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R11PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R11PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R11PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R11PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R11PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R11PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R11PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R11PosZMask22
private noncomputable def m23 : Nat := certificateQuadGeo2R11PosZMask23
private noncomputable def m24 : Nat := certificateQuadGeo2R11PosZMask24
private noncomputable def m25 : Nat := (sunMask% ["g2592/"])
private noncomputable def m26 : Nat := certificateQuadGeo2R11PosZMask25
private noncomputable def m27 : Nat := certificateQuadGeo2R11PosZMask26
private noncomputable def m28 : Nat := certificateQuadGeo2R11PosZMask27
private noncomputable def m29 : Nat := (sunMask% ["g2592/"])
private noncomputable def m30 : Nat := (sunMask% ["g2592/"])
private noncomputable def m31 : Nat := certificateQuadGeo2R11PosZMask28
private noncomputable def m32 : Nat := certificateQuadGeo2R11PosZMask29
private noncomputable def m33 : Nat := certificateQuadGeo2R11PosZMask30
private noncomputable def m34 : Nat := certificateQuadGeo2R11PosZMask31
private noncomputable def m35 : Nat := certificateQuadGeo2R11PosZMask32
private noncomputable def m36 : Nat := certificateQuadGeo2R11PosZMask33
private noncomputable def m37 : Nat := certificateQuadGeo2R11PosZMask34
private noncomputable def m38 : Nat := certificateQuadGeo2R11PosZMask35
private noncomputable def m39 : Nat := certificateQuadGeo2R11PosZMask36
private noncomputable def m40 : Nat := certificateQuadGeo2R11PosZMask37
private noncomputable def m41 : Nat := certificateQuadGeo2R11PosZMask38
private noncomputable def m42 : Nat := certificateQuadGeo2R11PosZMask39
private noncomputable def m43 : Nat := certificateQuadGeo2R11PosZMask40
private noncomputable def m43c0 : Nat := certificateQuadGeo2R11PosZMask41
private noncomputable def m44 : Nat := certificateQuadGeo2R11PosZMask42
private noncomputable def m45 : Nat := certificateQuadGeo2R11PosZMask43
private noncomputable def m46 : Nat := certificateQuadGeo2R11PosZMask44
private noncomputable def m47 : Nat := certificateQuadGeo2R11PosZMask45
private noncomputable def m48 : Nat := certificateQuadGeo2R11PosZMask46
private noncomputable def m49 : Nat := certificateQuadGeo2R11PosZMask47
private noncomputable def m50 : Nat := certificateQuadGeo2R11PosZMask48
private noncomputable def m51 : Nat := certificateQuadGeo2R11PosZMask49
private noncomputable def m52 : Nat := certificateQuadGeo2R11PosZMask50
private noncomputable def m53 : Nat := certificateQuadGeo2R11PosZMask51
private noncomputable def m54 : Nat := certificateQuadGeo2R11PosZMask52
private noncomputable def m55 : Nat := certificateQuadGeo2R11PosZMask53
private noncomputable def m56 : Nat := certificateQuadGeo2R11PosZMask54
private noncomputable def m57 : Nat := certificateQuadGeo2R11PosZMask55
private noncomputable def m58 : Nat := certificateQuadGeo2R11PosZMask56
private noncomputable def m59 : Nat := certificateQuadGeo2R11PosZMask57
private noncomputable def m60 : Nat := certificateQuadGeo2R11PosZMask58
private noncomputable def m61 : Nat := certificateQuadGeo2R11PosZMask59
private noncomputable def m62 : Nat := certificateQuadGeo2R11PosZMask60
private noncomputable def m63 : Nat := certificateQuadGeo2R11PosZMask61
private noncomputable def m64 : Nat := certificateQuadGeo2R11PosZMask62
private noncomputable def m65 : Nat := certificateQuadGeo2R11PosZMask63
private noncomputable def m66 : Nat := certificateQuadGeo2R11PosZMask64
private noncomputable def m67 : Nat := certificateQuadGeo2R11PosZMask65
private noncomputable def m68 : Nat := certificateQuadGeo2R11PosZMask66
private noncomputable def m69 : Nat := certificateQuadGeo2R11PosZMask67
private noncomputable def m70 : Nat := certificateQuadGeo2R11PosZMask68
private noncomputable def m71 : Nat := certificateQuadGeo2R11PosZMask69
private noncomputable def m72 : Nat := certificateQuadGeo2R11PosZMask70
private noncomputable def m73 : Nat := certificateQuadGeo2R11PosZMask71
private noncomputable def m74 : Nat := certificateQuadGeo2R11PosZMask72
private noncomputable def m75 : Nat := certificateQuadGeo2R11PosZMask73
private noncomputable def m76 : Nat := certificateQuadGeo2R11PosZMask74
private noncomputable def m77 : Nat := certificateQuadGeo2R11PosZMask75
private noncomputable def m78 : Nat := certificateQuadGeo2R11PosZMask76
private noncomputable def m79 : Nat := certificateQuadGeo2R11PosZMask77
private noncomputable def m80 : Nat := certificateQuadGeo2R11PosZMask78
private noncomputable def m81 : Nat := certificateQuadGeo2R11PosZMask79
private noncomputable def m82 : Nat := certificateQuadGeo2R11PosZMask80
private noncomputable def m83 : Nat := certificateQuadGeo2R11PosZMask81
private noncomputable def m84 : Nat := certificateQuadGeo2R11PosZMask82

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [22275, 25014, 23981, 22326, 22387, 64931, 16843, 197479, 6900, 31260, 28409, 184551, 124878,
    27943, 44308, 16918, 31216, 22662, 68979, 167691, 127419, 17032, 135857, 353, 29571, 461,
    50491, 68065, 28054, 42044, 78545, 63813, 28560, 65946, 18217, 45092, 72921, 61280, 90709,
    25904, 25934, 7853, 100395, 50916, 120578, 29422, 172747, 40432, 78188, 79704, 17353, 17360,
    129358, 7600, 124962, 29494, 17494, 7266, 170088, 150987, 136273, 126813, 91560, 18319, 59778,
    25470, 78737, 66011, 1154, 26369, 118264, 172807, 7790, 65852, 24534, 25726, 66076, 31513,
    71066, 51465, 194721, 60280, 59720, 84422, 73079, 128759, 60085, 51420, 25728, 192241, 26393,
    8104, 80747, 229780, 125005, 155105, 22907, 170158, 114917, 22837, 25321, 51044, 64256, 51248,
    183730, 65884, 90693, 125457, 190052, 113601, 69440, 193483, 73785, 46581, 9790, 1286, 60349,
    51680, 84556, 33742, 61416, 113334, 24222, 102375, 2136, 26492, 78919, 68469, 32417, 101989,
    98179, 121889, 107765, 51638, 8460, 206484, 147621, 192274, 108866, 119544, 28750, 193634,
    60833, 218354, 127533, 113896, 28134, 52467, 188322, 174619, 71199, 66787, 2276, 73795,
    107750, 160344, 52147, 92254, 45581, 53727, 114429, 54431, 47065, 214600, 66197, 52295, 61841,
    194120, 87991, 256344, 113942, 65280, 151775, 79498, 18963, 149989, 66728, 156773, 150559,
    42251, 99440, 9261, 138098, 160091, 158998, 73850, 118489, 78107, 102796, 193704, 134569,
    114527, 10066, 68655, 204068, 32588, 41463, 66995, 20263, 74324, 53945, 11942, 141996, 61172,
    26282, 103047, 113466, 121540, 93339, 155221, 82450, 82488, 18742, 67045, 24455, 138226,
    31084, 102949, 147837, 53337, 12057, 251788, 77465, 147848, 93134, 26405, 19651, 160361,
    137870, 8921, 84683, 79586, 145655, 188568, 119219, 129624, 25810, 107292, 99562, 66851,
    78952, 82210, 130011, 142301, 26633, 61681, 84949, 82295, 52808, 147945, 102868, 224171,
    42735, 98216, 39937, 159103, 85080, 52341, 113475, 73651, 40786, 152092, 109494, 158598,
    26314, 107377, 38853, 41569, 71690, 122215, 91030, 46340, 47240, 90743, 10824, 102485, 100777,
    156767, 52549, 235517, 25690, 79984, 118476, 113644, 155347, 101675, 84707, 53610, 84891,
    192590, 32502, 79731, 52736, 93257, 69625, 157077, 93389, 67084, 82082, 81113, 54572, 39315,
    152287, 160483, 256770, 12440, 42143, 245205, 155509, 260184, 145787, 160502, 261108, 148106,
    103484, 103492, 40701, 160512, 262967, 231073, 130754, 142651, 109958, 55246, 67206, 160624,
    103545, 88663, 148231, 160688, 160144, 259666, 167485, 62439, 122660, 257105, 160735, 110258,
    246498, 86930, 36626, 90445, 258551, 263000, 69881, 145902, 160799, 207783, 74981, 99790,
    176526, 157091, 163303, 182580, 175618, 228898, 131147, 110484, 160810, 114010, 158669,
    253070, 47981, 141540, 5192, 238931, 205771, 55951, 183179, 103843, 67337, 156832, 56020,
    48123, 169948, 179598, 36850, 250193, 160915, 48218, 160934, 201432, 160944, 75210, 21111,
    106572, 103941, 191055, 156895, 56181, 93859, 157187, 204557, 196085, 14091, 104042, 225250,
    224596, 157157, 161065, 161082, 153254, 223047, 161097, 169780, 161157, 181632, 75327, 123186,
    240593, 14368, 78265, 14391, 161215, 111102, 212605, 161248, 245988, 48545, 69983, 161350,
    257368, 14535, 161376, 106476, 161418, 213764, 153430, 256670, 177645, 202534, 81306, 253917,
    235010, 68767, 48777, 146078, 205633, 117134, 208152, 247990, 70001, 75514, 80471, 104451,
    226795, 75560, 216964, 107504, 112978]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [153520, 41633, 189152, 161497, 213800, 178878, 161508, 5962, 163246, 98521, 70022, 111439,
    161520, 111445, 215406, 171955, 39508, 161584, 27606, 111532, 113807, 161631, 153775, 157066,
    15310, 174359, 126381, 161637, 239480, 161661, 33879, 6462, 250896, 257252, 153810, 139649,
    40706, 70067, 124002, 153948, 166475, 113699, 15519, 210561, 156154, 27658, 161723, 57596,
    6728, 167654, 205277, 144871, 221263, 254235, 178018, 57882, 241758, 49768, 161850, 186974,
    215659, 161865, 135742, 155670, 27792, 41852, 158277, 245028, 161878, 161897, 89169, 161925,
    58248, 264149, 63533, 161941, 253841, 179415, 161984, 76486, 39697, 220215, 129221, 162044,
    162073, 200807, 58743, 154483, 214274, 16662]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [6804, 22226, 63760, 59127, 33945, 44113, 63749, 28373, 39819, 187309, 33545, 44132, 95832,
    70569, 63801, 118219, 292, 44204, 7004, 25056, 59142, 65797, 124850, 59244, 137408, 59376,
    179028, 28457, 41987, 149848, 44367, 76898, 59254, 67999, 102082, 50326, 150455, 25369,
    127353, 28090, 25150, 6940, 471, 63840, 175807, 22423, 71050, 72456, 25262, 64070, 42403,
    60028, 180727, 59505, 30893, 60256, 41008, 72391, 7557, 201841, 59292, 141805, 50787, 50604,
    180173, 64334, 72759, 22927, 34069, 44792, 198207, 24311, 25878, 72433, 50992, 107182, 51347,
    118241, 168427, 91734, 60227, 68451, 51321, 41134, 1090, 7176, 188647, 65955, 42074, 34259,
    162773, 207080, 32022, 87681, 65200, 175906, 156793, 118273, 66277, 164210, 98977, 34185,
    31446, 51163, 8278, 187697, 108597, 71260, 51812, 8907, 45936, 102225, 130321, 71226, 2660,
    101938, 108813, 60209, 50969, 65923, 41143, 38899, 60007, 42430, 44699, 213201, 163708, 91989,
    26472, 121271, 9171, 38947, 45772, 52070, 193684, 149358, 134328, 163731, 78786, 154644,
    201990, 51898, 66442, 52681, 61158, 136906, 113434, 92799, 66971, 47608, 42702, 86757, 164821,
    145512, 200132, 3933, 71323, 60589, 87466, 115782, 127147, 93045, 28443, 86061, 22956, 193559,
    129812, 18950, 162335, 9668, 164312, 158511, 216100, 66713, 19033, 146843, 200161, 113846,
    113865, 174290, 92052, 52089, 45803, 114467, 73814, 106675, 64460, 179240, 51616, 66831,
    47345, 26143, 10956, 46828, 69513, 9973, 179214, 3080, 69539, 35470, 77402, 92744, 134762,
    3297, 67023, 130292, 74292, 69609, 26806, 52915, 234861, 66127, 28997, 53989, 42743, 11467,
    163379, 108125, 35127, 11639, 102601, 78505, 106810, 96929, 127188, 36185, 185739, 12939,
    110099, 244161, 207121, 202268, 55577, 237714, 90491, 249917, 107408, 250549, 77708, 42884,
    252614, 232034, 216130, 14012, 100577, 110804, 153269, 232052, 244366, 163866, 21502, 249159,
    243944, 163340, 94427, 205032, 230190, 15429, 67676, 16106, 16284, 112133, 163610]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [22490, 137392, 39895, 64014, 163657, 68785, 68316, 50341, 212452, 31471, 33684, 127154, 120628,
    65992, 65781, 59971, 60181, 84478, 40895, 207332, 50713, 114225, 59177, 59466, 45141, 235533,
    197543, 65128, 59893, 203870, 52115, 46597, 66502, 107348, 19455, 121591, 18878, 44413, 1342,
    129256, 25939, 44890, 52009, 151926, 10903, 45787, 3004, 73525, 182391, 51859, 45561, 198333,
    33788, 174020, 3165, 102862, 113411, 53900, 73980, 130050, 39182, 82052, 11606, 176905,
    177155, 130880, 211058, 214701, 240647, 230033, 252719, 64822, 56799, 21791, 58367, 105586]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [22722, 39895, 50364, 64014, 25168, 163657, 68785, 50341, 70639, 212452, 65992, 63882, 127154,
    65128, 65781, 59392, 59466, 59971, 41234, 33684, 50910, 59852, 91591, 60165, 114225, 59177,
    44413, 60181, 34568, 45141, 65343, 22851, 40895, 207332, 235533, 50713, 59893, 2786, 203870,
    151926, 2971, 73352, 52115, 71210, 46597, 64432, 107348, 197543, 44890, 168406, 168834, 10903,
    45787, 164540, 73525, 149340, 45912, 170354, 51859, 174020, 107062, 3165, 102862, 130050,
    66502, 53040, 39182, 11606, 121591, 66597, 151537, 157503, 176905, 88314, 177155, 20933,
    214701, 68745, 252719, 56799, 194588, 94877, 58159, 58367]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [13, 50287, 22490, 44340, 311, 64006, 68316, 17413, 115025, 59361, 65781, 31471, 50910, 120628,
    50880, 22855, 207332, 163293, 68687, 59177, 68785, 59971, 60181, 91539, 59893, 203870, 198786,
    18878, 39835, 102078, 50946, 45141, 33684, 127154, 91591, 65994, 60397, 2786, 151926, 185021,
    174020, 113411, 11606, 24465, 157503, 130880, 240647, 230033]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [13, 17019, 311, 40430, 17413, 115025, 31471, 59361, 50341, 65781, 78665, 59466, 17043, 50910,
    41234, 22855, 207332, 163293, 114225, 59177, 102078, 30933, 129256, 91539, 164540, 73352,
    64432, 18878, 39835, 70639, 91591, 2786, 91912, 52115, 71210, 185021, 107062, 10140, 113411,
    130050, 157503, 54326, 217213, 240647, 230033, 27541]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [13, 22226, 63760, 39781, 30873, 28373, 39819, 33545, 67960, 115025, 95832, 118219, 25056,
    22594, 41987, 59245, 135879, 17019, 124850, 40430, 76908, 192210, 42005, 149848, 65797, 64053,
    102078, 102082, 7117, 471, 17043, 59254, 212452, 63882, 50447, 25369, 78665, 25262, 65861,
    50910, 25168, 70639, 63840, 648, 189101, 7325, 229771, 59343, 65343, 207332, 59593, 78686,
    25190, 101938, 24311, 34069, 100725, 207080, 78774, 22722, 44367, 40516, 34185, 7905, 69171,
    162933, 60136, 25878, 30935, 22927, 41234, 164210, 28108, 8402, 66277, 45182, 66047, 51269,
    51025, 220862, 108813, 118273, 60209, 60055, 42403, 17734, 41008, 60028, 22851, 162773, 28005,
    18275, 65200, 76950, 158511, 52444, 1950, 141885, 45772, 164540, 45936, 52115, 64432, 134762,
    71226, 114225, 2660, 1006, 50559, 188647, 22956, 60007, 65955, 42072, 18950, 218671, 69157,
    149299, 164312, 2786, 19033, 61402, 45318, 113865, 174290, 77065, 9171, 52070, 149340, 45912,
    193684, 149358, 19751, 163731, 71210, 46597, 66434, 52681, 200120, 159592, 77402, 147689,
    66971, 52867, 69609, 130321, 87967, 35100, 60589, 53225, 32186, 115782, 183587, 65297, 176905,
    88314, 72759, 173979, 65923, 129323, 129812, 9668, 216100, 213201, 163708, 190040, 100433,
    200161, 91997, 92052, 52089, 115246, 134320, 87796, 66421, 170721, 86642, 61628, 46828, 69513,
    120001, 107062, 53731, 61158, 10123, 183794, 151049, 130050, 52923, 234861, 52964, 114587,
    66127, 163379, 108115, 107348, 26296, 250925, 192634, 87466, 102601, 157503, 3649, 109715,
    77590, 4772, 55539, 116371, 110447, 205629, 244315, 143469, 131400, 77708, 42884, 236557,
    234142, 216130, 56173, 48339, 253457, 42984, 122960, 163564, 56336, 110940, 253079, 14189,
    68732, 68745, 217213, 244366, 104141, 62765, 162611, 56608, 81132, 148472, 206925, 48851,
    56940, 6062, 181886, 33136, 139738, 76042]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [59127, 187309, 64953, 63740, 70569, 163657, 28457, 67999, 72456, 59142, 25477, 39895, 59292,
    50787, 34259, 65128, 63801, 59376, 34568, 107182, 50604, 124926, 44792, 50341, 137408, 59893,
    22641, 44413, 59466, 22423, 71050, 66131, 25552, 1380, 60320, 28090, 51347, 64334, 51321,
    87681, 157253, 108597, 71260, 51820, 30893, 86061, 1090, 7408, 31446, 51163, 19052, 113846,
    77053, 2971, 73525, 73352, 102225, 92761, 47015, 52316, 92944, 18689, 53261, 11785, 127188,
    71726, 110099, 249917, 20933, 137083, 201376, 232034, 153269, 252719, 68528, 15429]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [50384, 97474, 64953, 63740, 24088, 39895, 40247, 59155, 16928, 674, 25106, 127332, 189703,
    65128, 44413, 34568, 68000, 50785, 50604, 17195, 60181, 41357, 28090, 84513, 34308, 64334,
    51321, 51519, 77053, 185058, 50341, 30893, 193213, 68430, 71050, 170068, 1380, 60320, 72812,
    34466, 51347, 51203, 157253, 170311, 73525, 71260, 73352, 92616, 226455, 22641, 59392, 23199,
    18009, 51289, 162289, 200084, 19052, 34654, 9707, 23315, 10903, 219165, 71452, 138577, 66902,
    10100, 92761, 52316, 39182, 28602, 157663, 160652, 148200, 20933, 201376, 232034, 70517]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [59127, 187309, 64953, 63740, 70569, 31201, 50454, 28457, 67999, 17195, 72456, 39835, 175807,
    34259, 63801, 59376, 311, 137408, 180727, 50604, 44792, 50341, 22423, 151795, 64334, 51321,
    185058, 1090, 71050, 66131, 34591, 28090, 51347, 68451, 87681, 68367, 108597, 127188, 30893,
    7004, 59415, 59292, 64070, 86061, 78624, 18009, 107182, 31446, 51163, 157253, 113846, 26472,
    73352, 10956, 179214, 92726, 10140, 92761, 74292, 52316, 53261, 78505, 11785, 265564, 249917,
    98447, 157933, 232034, 100585, 153269, 243944, 232546, 27541, 15429]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [79449, 64953, 97474, 63740, 187309, 28457, 31201, 50454, 67999, 24092, 59155, 72456, 39835,
    40247, 63801, 25106, 34568, 129371, 189703, 34259, 151795, 44792, 59415, 34591, 193213, 17195,
    24118, 66131, 84620, 78624, 167272, 68451, 19052, 77053, 26472, 66902, 92761, 11250, 185058,
    78505, 60181, 1380, 18009, 107182, 31446, 89702, 200084, 157253, 23315, 66809, 121905, 77320,
    10140, 149453, 156805, 39182, 226455, 20429, 157663, 148200, 157933, 232034, 256028, 162831,
    258823, 27541, 15429]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [13, 6804, 59127, 28373, 187309, 39819, 44132, 95832, 63801, 50391, 6865, 31301, 115025, 24020,
    25056, 59142, 31201, 28457, 59376, 124850, 17413, 59245, 179028, 59254, 17019, 31471, 65833,
    65797, 44340, 102078, 67999, 28443, 311, 149848, 65781, 471, 59361, 63840, 76898, 50910,
    59415, 25262, 105814, 68316, 28090, 22927, 162746, 72460, 91734, 229771, 34367, 6987, 50880,
    86341, 115126, 180727, 180173, 137758, 173682, 30933, 7176, 120628, 31446, 60227, 64334,
    39835, 150455, 59292, 25878, 60209, 72433, 34259, 34185, 68451, 107651, 65923, 66277, 71042,
    41143, 17734, 163293, 17840, 32022, 59177, 7157, 18198, 86061, 129256, 22855, 141805, 91539,
    31814, 51269, 119850, 28726, 73767, 23280, 34968, 156793, 22423, 18884, 41134, 8256, 28632,
    60256, 41234, 73117, 18009, 81516, 45709, 8906, 203933, 164002, 28943, 64070, 1090, 28608,
    1060, 164210, 42074, 91591, 162773, 193559, 24163, 168904, 25754, 129812, 160326, 147454,
    2786, 91875, 129854, 91997, 52070, 149358, 3028, 185021, 194605, 52681, 11108, 216926, 113411,
    66971, 130321, 53989, 226617, 10509, 78505, 106810, 11747, 96929, 17952, 76994, 108803,
    188647, 98159, 68007, 155766, 85841, 162335, 220862, 216100, 218683, 2158, 26472, 9171,
    169565, 92052, 64414, 52060, 8851, 167768, 193684, 106735, 9830, 107229, 66831, 10956, 46828,
    77278, 9973, 3046, 26671, 79659, 3080, 185025, 80976, 130045, 11192, 2410, 134762, 152063,
    74262, 3305, 47608, 66532, 195175, 200132, 3933, 175700, 82052, 109471, 24761, 39231, 87466,
    24465, 11639, 102603, 239724, 108166, 42051, 128647, 157503, 11785, 18878, 32763, 27005,
    233079, 181234, 160618, 83080, 219524, 202264, 83336, 148319, 127030, 13398, 110348, 80122,
    28836, 93516, 119712, 107408, 234142, 100585, 110969, 163199, 153338, 238770, 81132, 153414,
    62810, 243944, 232546, 149621, 225997, 94421, 108751, 57356, 23839, 15429, 216002, 212120]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [63760, 50287, 22226, 44113, 22490, 6994, 70569, 79686, 120535, 44204, 25107, 50326, 17284,
    41987, 17043, 72391, 50604, 30893, 292, 68785, 118273, 33684, 7257, 173953, 68687, 24311,
    60007, 34069, 51321, 203870, 213201, 175906, 45772, 26538, 45936, 44367, 87394, 102083, 40528,
    7964, 174482, 42403, 98977, 41008, 50992, 103027, 60397, 163708, 187697, 102225, 129982,
    66442, 113434, 52964, 28997, 115782, 60729, 127188, 178679, 110668, 230033, 21502, 163340]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [63760, 50287, 22226, 39777, 33545, 67960, 6994, 17043, 50604, 40430, 17284, 41987, 78665, 292,
    118273, 207332, 64053, 44367, 17195, 24311, 42403, 129323, 60007, 180750, 51321, 45772, 73814,
    45936, 2660, 70639, 102082, 72759, 173979, 65955, 41008, 207080, 211159, 218671, 65200, 9668,
    213201, 163708, 10896, 69513, 66434, 107062, 130050, 52915, 234861, 52964, 28997, 11443,
    163379, 115782, 127188, 88314, 169668, 157933, 42884, 68732, 150722, 163340]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [63760, 50287, 39777, 28423, 22490, 158446, 22310, 120535, 25107, 50604, 292, 42002, 158926,
    25168, 167815, 22725, 31884, 60075, 26538, 87394, 102083, 42227, 7964, 107677, 31489, 102186,
    211159, 60397, 176699, 3004, 102225, 19905, 66442, 107062, 61730, 66944, 202032, 170606,
    23575, 54216, 68687, 127188, 185608, 12648, 228890, 245268, 169668, 13488, 178679, 75119,
    217828, 186056, 250558, 48157, 21503, 14666, 21672]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [50287, 39777, 120535, 28423, 67960, 7109, 17043, 17284, 40430, 127332, 167815, 17195, 24118,
    1380, 41008, 26416, 102082, 24311, 31489, 42403, 60007, 22526, 25222, 207080, 26538, 80943,
    68687, 25168, 72759, 107679, 91725, 207332, 147568, 176699, 200084, 99338, 163708, 151926,
    3004, 19905, 69513, 107062, 35331, 61730, 175876, 10140, 53825, 202032, 130050, 52915, 155888,
    52964, 28997, 11443, 107366, 185058, 127188, 88314, 185608, 167428, 169668, 188599, 157933,
    13897, 27388, 48157, 68732, 14666, 100015, 21672]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13, 39777, 30873, 187309, 67960, 95832, 63801, 24020, 40430, 118219, 25056, 39835, 31301,
    225588, 115025, 31201, 59245, 17019, 311, 17195, 76898, 17043, 102082, 24092, 102078, 67999,
    31471, 59361, 42005, 64053, 50454, 44367, 149848, 7117, 78665, 63840, 70639, 72456, 6987,
    50896, 44792, 34367, 207332, 7325, 25222, 34259, 31446, 180173, 167272, 29171, 30933, 24514,
    73117, 59593, 151795, 91591, 207080, 8358, 69171, 68451, 25878, 129371, 72986, 18198, 64070,
    24118, 34591, 60007, 78624, 41008, 180750, 168904, 8402, 158529, 184945, 59415, 72759, 41134,
    1090, 50559, 60256, 41234, 84620, 22851, 141805, 50649, 50988, 220862, 22956, 98159, 18009,
    18415, 42072, 121159, 200084, 26472, 23315, 38794, 8906, 157322, 146569, 130321, 52915, 28943,
    108803, 173979, 65923, 129323, 50880, 25754, 65200, 162335, 42441, 26416, 45652, 163708,
    19033, 190040, 91997, 125553, 73814, 134328, 26554, 80943, 212333, 79659, 159592, 73900,
    10140, 147689, 99578, 66971, 149436, 52867, 155888, 90995, 156805, 35100, 88200, 244592,
    159153, 185058, 114225, 102603, 42099, 65297, 7754, 65955, 129812, 69157, 60787, 85841, 2786,
    218683, 213201, 151833, 2158, 38976, 107231, 98302, 98777, 28974, 46828, 77278, 81817, 96289,
    9973, 77320, 179214, 107062, 11055, 115390, 26671, 61730, 185025, 174567, 46953, 11894, 20234,
    66944, 74292, 202040, 130050, 53926, 114587, 108115, 11491, 53292, 11639, 3588, 32343, 32362,
    88314, 71816, 185608, 208873, 265564, 83098, 4772, 148200, 152516, 162438, 162453, 169668,
    156386, 28836, 265256, 204420, 228920, 47932, 153046, 252354, 77698, 157933, 135325, 258675,
    13897, 27388, 236557, 252614, 234142, 216130, 100585, 131463, 42984, 236823, 256028, 163564,
    62765, 27541, 153635, 101435, 154932, 41740, 15429, 220078]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [6804, 63760, 22226, 59127, 39819, 33545, 28373, 44132, 124850, 59376, 22423, 59254, 17413,
    25262, 41987, 59852, 28443, 471, 162746, 180727, 91734, 34185, 28090, 60227, 121323, 65797,
    66277, 17734, 64334, 218671, 45936, 28457, 63882, 7157, 59292, 60209, 86061, 87667, 86341,
    91539, 100725, 229771, 45772, 52070, 163731, 185021, 108989, 78505, 106810, 2660, 76994,
    118273, 24311, 42403, 188647, 19589, 164210, 65343, 51269, 9668, 216100, 157289, 92052,
    167768, 99368, 193684, 149358, 10956, 69513, 66434, 52681, 175876, 77402, 134762, 113411,
    234861, 100891, 115782, 11747, 11785, 54326, 96929, 83080, 55539, 143469, 42884, 244366,
    104141, 81132, 153414, 252676, 262167, 33136]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [63760, 22226, 39819, 79449, 28373, 33545, 63740, 59155, 124850, 28457, 59254, 25262, 471,
    40247, 193213, 59852, 59343, 648, 34031, 229771, 25168, 42026, 34185, 18275, 63882, 65797,
    66277, 164210, 45182, 162746, 147491, 162933, 218671, 25106, 66131, 87667, 76918, 100725,
    44506, 72963, 52444, 108597, 45772, 45936, 10997, 66902, 89924, 11250, 78505, 50447, 25369,
    60209, 22927, 188647, 125117, 23199, 1380, 162773, 28005, 52406, 79892, 9668, 19052, 157253,
    45318, 113865, 92052, 46597, 61628, 10956, 69513, 134762, 92761, 183794, 159631, 234861,
    180904, 149453, 65594, 3649, 2660, 157663, 83080, 55539, 20994, 188948, 143469, 42884, 253457,
    56336, 162831, 14189, 56566, 56940, 33136, 124103]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [30847, 28373, 6804, 39819, 44132, 124850, 6865, 59254, 17413, 28457, 120513, 28443, 173682,
    154595, 22423, 162746, 115126, 180727, 28090, 121323, 41987, 7157, 65833, 229771, 193559,
    120366, 81516, 38943, 52070, 99368, 38560, 60209, 86061, 66277, 23199, 160334, 164312, 147568,
    167768, 193684, 149358, 185021, 108989, 66532, 107366, 107116, 106810, 29734, 96929, 83080,
    36699, 211694, 14666, 150726, 132117, 262167, 182709, 153621, 177892, 163877, 212120]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [30847, 6804, 77896, 63740, 27921, 31413, 17413, 28443, 120513, 65797, 162746, 168884, 72670,
    76918, 78281, 7157, 180727, 42026, 100725, 193213, 151003, 128788, 34546, 25106, 63882,
    125117, 78807, 38943, 1710, 100834, 38560, 87667, 1380, 147564, 201150, 66809, 189601, 10997,
    30162, 107366, 107116, 100891, 203213, 88227, 65594, 2660, 13226, 55539, 244402, 177746,
    132117, 153621, 235074, 15069]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [13, 63740, 67960, 25014, 23981, 79449, 42309, 30873, 39781, 118219, 97474, 25106, 24088,
    135857, 63882, 31413, 68979, 78281, 44316, 6960, 63813, 168884, 22658, 25168, 193213, 40247,
    16956, 225588, 78665, 7117, 17195, 76908, 25262, 70639, 59593, 96139, 50649, 69004, 65347,
    42026, 72688, 34052, 515, 78188, 227110, 100725, 126813, 28943, 7790, 38899, 18209, 30935,
    18319, 173979, 60003, 1272, 45182, 70339, 108843, 212452, 18009, 22851, 42072, 51123, 114917,
    76918, 28108, 34466, 51074, 189841, 127332, 29181, 59788, 64276, 229780, 28005, 51143, 34546,
    41077, 70332, 183730, 78339, 28560, 24514, 24532, 84805, 193569, 50559, 128788, 60114, 18436,
    60787, 184850, 65200, 189892, 151144, 157231, 9668, 101639, 38819, 73814, 45936, 45271,
    193083, 149299, 64393, 179435, 200084, 45652, 157434, 19052, 61402, 65219, 113601, 38943,
    52089, 194758, 147743, 160344, 207402, 8452, 169412, 193634, 163708, 190040, 2800, 157253,
    200161, 81181, 9707, 157289, 113865, 189930, 2158, 107258, 26492, 52016, 52056, 45415, 176436,
    8867, 79938, 164540, 61591, 78051, 112488, 77305, 47438, 26633, 35757, 157450, 69298, 200120,
    114523, 157322, 47065, 151049, 52867, 23315, 107274, 51729, 107716, 142151, 46110, 25690,
    98302, 178429, 212333, 80009, 10942, 64479, 115691, 77264, 69535, 130011, 130286, 68655,
    73873, 73900, 152063, 183794, 11250, 214600, 54461, 52862, 52923, 152067, 217108, 54502,
    180904, 10350, 61863, 90995, 61881, 119928, 113466, 108115, 91458, 35126, 187406, 19537,
    65297, 20429, 26326, 157420, 45833, 28960, 86642, 46953, 3305, 147966, 180135, 187864, 11451,
    156805, 87967, 197591, 157472, 90777, 54182, 100891, 234104, 114225, 88227, 67071, 239723,
    122163, 169073, 157503, 77455, 119569, 100206, 39315, 154790, 147469, 219233, 229475, 180030,
    198942, 103187, 77497, 130424, 190386, 219277, 74508, 196998, 85185, 197632, 79141, 118862,
    27087, 4231, 155509, 159197, 77612, 71816, 213403, 39331, 82922, 190503, 36085, 90239, 152417,
    157663, 257102, 182554, 224100, 252488, 157676, 157680, 91094, 83098, 157717, 148200, 157770,
    83247, 130917, 36463, 55539, 183122, 169668, 148265, 257105, 158632, 83402, 83450, 36626,
    221145, 74926, 55628, 157808, 155272, 257128, 260396, 74992, 188940, 108232, 20933, 107409,
    202382, 181415, 20994, 5106, 195924, 244315, 233397, 241083, 79308, 131345, 139251, 77708,
    157933, 257891, 216081, 42877, 157974, 257140, 158031, 75247, 191047, 156895, 110799, 169715,
    252014, 158089, 204557, 158117, 159954, 237261, 153220, 157157, 14189, 216583, 75442, 256670,
    245373, 230070, 80423, 205633, 209708, 70003, 220395, 75562, 112978, 149633, 261721, 174788,
    63039, 150772, 234569, 56940, 148587, 258823, 80559, 70022, 104598, 132324, 49053, 243180,
    154932, 232947, 226849, 231132, 57302, 70067, 202664, 113683, 234432, 256499, 139738, 250257,
    124103, 154064, 256517, 260873, 172161, 95035, 63400, 63417]
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, -1, 2) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [22387, 22326, 22226, 39835, 64953, 31260, 115025, 6900, 184551, 59301, 17019, 40430, 68961,
    50384, 127128, 59343, 59155, 72652, 124878, 50447, 22594, 65797, 42005, 102078, 461, 59254,
    25056, 65861, 44506, 189703, 64053, 44367, 229771, 16928, 40982, 155722, 51465, 44831, 34589,
    108772, 25904, 17494, 17085, 65343, 68000, 50910, 137727, 60085, 151018, 102082, 18032, 45092,
    41234, 25934, 72812, 179177, 69082, 34308, 28054, 91710, 50676, 84513, 8402, 1006, 44960,
    65852, 22956, 61280, 129323, 1380, 60028, 149227, 65065, 207080, 40516, 18031, 40528, 172807,
    29224, 188647, 90709, 73117, 65084, 155105, 51967, 220862, 26416, 77187, 52444, 192489, 45318,
    73174, 91997, 184945, 113334, 45400, 45772, 45797, 149340, 52115, 71210, 66809, 64432, 84891,
    92616, 73980, 60181, 60209, 65315, 34568, 25726, 89702, 8289, 108876, 170311, 69440, 174619,
    8590, 73795, 45912, 71452, 46597, 247479, 69513, 96289, 142301, 47445, 78105, 157297, 159584,
    10123, 92761, 11273, 40589, 121540, 185058, 101938, 72761, 72921, 65955, 72963, 129812, 69157,
    85682, 79907, 187818, 61416, 190052, 174290, 77053, 9171, 61474, 78919, 52467, 167928, 149358,
    107767, 140461, 66851, 46828, 53657, 61681, 118511, 214401, 193704, 35363, 47486, 66902,
    152041, 134762, 204068, 52808, 43675, 160445, 147798, 159631, 157332, 130050, 234861, 68185,
    141996, 114587, 42735, 194120, 11467, 157077, 26906, 159177, 183587, 28602, 42529, 88314,
    90743, 225707, 182541, 78231, 12440, 260479, 235915, 160563, 74905, 249492, 258551, 234975,
    116487, 110447, 131147, 114010, 201376, 181437, 119099, 262319, 258675, 56080, 257327, 216130,
    234195, 14091, 262448, 224095, 227043, 48707, 62884, 228056, 151722, 68767, 131927, 206925,
    149590, 208152, 247990, 80471, 14821, 226768, 113286, 33027, 80595, 6062, 112725, 98540,
    214348, 171942, 261181, 181899, 33136, 37773, 76042, 163275, 49301]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [63760, 28373, 64931, 22275, 41987, 33545, 25369, 68430, 65128, 44413, 22722, 16918, 108813,
    79463, 59724, 60136, 218671, 76877, 50495, 7622, 31513, 60294, 25470, 34069, 51289, 51420,
    164165, 52406, 167371, 216100, 66434, 22641, 124850, 170068, 23199, 60313, 7853, 41357,
    184237, 51025, 25321, 51203, 18950, 162289, 100433, 192310, 34654, 73525, 53727, 46906, 39044,
    3832, 11942, 163379, 35100, 39182, 53225, 256344, 53337, 163449, 90287, 116371, 143313, 42884,
    177451, 56173, 253079, 244664, 258813, 203611]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [6792]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [63760, 28373, 64931, 22275, 33957, 33545, 25369, 59415, 68430, 201685, 151795, 7887, 79463,
    25222, 34259, 31446, 16918, 29571, 87667, 17353, 218671, 18963, 22722, 31513, 84620, 78624,
    51416, 59720, 167371, 107750, 102796, 66473, 50495, 24118, 23199, 129371, 25470, 8358, 28750,
    84707, 77320, 53727, 2410, 11942, 19404, 159103, 163379, 35100, 39182, 115782, 256344, 53337,
    54572, 91030, 165220, 163449, 83080, 152936, 20973, 5192, 238931, 42884, 56173, 48777, 244402,
    258813, 223265]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [63760, 64931, 28423, 22275, 33957, 6891, 59227, 146651, 50514, 78732, 59415, 151795, 28093,
    22641, 68430, 91533, 201685, 7887, 84634, 25222, 31247, 17788, 22712, 7622, 24118, 31513,
    84620, 87675, 78624, 117566, 167371, 158531, 34998, 86692, 146569, 11309, 11942, 41109, 23199,
    129371, 41357, 208758, 147564, 51416, 8358, 157236, 136612, 46444, 73525, 102754, 77320,
    46906, 2360, 66473, 2410, 202040, 87910, 19404, 159103, 60595, 9570, 71678, 91030, 36157,
    222760, 152917, 152936, 20973, 143313, 177451, 21198, 132050, 244402, 94450, 166328, 223265]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [22226, 63801, 6891, 28423, 59301, 33957, 16977, 50384, 30886, 193032, 68961, 43402, 31247,
    59343, 22641, 59227, 22712, 22594, 50447, 78732, 42005, 146651, 50514, 78554, 65861, 25056,
    78581, 34031, 72864, 7310, 461, 40982, 229771, 64053, 119192, 61277, 189703, 78593, 91533,
    201863, 175806, 59155, 59415, 50699, 28093, 44367, 17494, 151795, 151018, 16928, 17085,
    155722, 18080, 7887, 97975, 78329, 18031, 68430, 493, 68369, 38602, 41234, 90709, 98964,
    41357, 137727, 40281, 1006, 7622, 34568, 87675, 91710, 90687, 137698, 117566, 69082, 114348,
    78192, 59393, 65852, 84620, 68000, 25904, 51416, 34308, 187689, 156434, 19007, 40528, 44938,
    44960, 34589, 78624, 73117, 1380, 60028, 147564, 84513, 72963, 772, 78901, 73279, 203751,
    220862, 137991, 73756, 77187, 24607, 159782, 2205, 73525, 149340, 169003, 71210, 46597, 46140,
    11273, 10285, 72761, 60209, 38611, 65343, 178343, 81449, 8358, 59724, 85841, 157236, 184484,
    192489, 158531, 60441, 73172, 188814, 92228, 46444, 164694, 92145, 136111, 150559, 73795,
    52115, 64432, 102750, 69513, 96289, 92616, 142301, 9455, 2360, 47486, 157297, 92761, 74262,
    147798, 11309, 35831, 87910, 74021, 68185, 30162, 39961, 78369, 101938, 60181, 38560, 65315,
    72921, 60294, 22755, 78886, 60360, 117796, 108913, 218354, 187818, 138305, 168834, 136612,
    170311, 77053, 52471, 174619, 45811, 115246, 149358, 73353, 71452, 66809, 30990, 107767,
    179876, 247479, 198238, 106749, 102754, 114999, 228019, 52710, 187949, 3194, 87893, 10123,
    43675, 40082, 79055, 40589, 46259, 73980, 157332, 130050, 173103, 146851, 184068, 74320,
    114587, 39109, 53076, 170610, 155221, 26906, 60595, 9570, 82524, 10653, 99533, 87475, 195369,
    4039, 12071, 54303, 79075, 42529, 39976, 32362, 91030, 115836, 185448, 234893, 260695, 4215,
    235915, 82990, 36157, 185679, 244245, 259806, 206531, 222760, 85348, 160799, 119076, 178670,
    226435, 114010, 201376, 181437, 159248, 160275, 140764, 48088, 262319, 222943, 153103, 75221,
    240568, 48312, 157187, 21198, 253462, 223017, 224095, 228437, 227043, 228056, 232781, 136196,
    131927, 132050, 113286, 132123, 67556, 98500, 98540, 161565, 247411, 114885, 97191, 214348,
    166328, 166445, 210561, 163279, 49301]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat := [6792]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [6792]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [27921, 77896, 41040, 22326, 187325, 40764, 115025, 64981, 33544, 72652, 102078, 72670, 184644,
    41109, 44807, 17019, 50454, 45051, 65797, 43449, 79712, 24500, 164206, 61280, 179177, 108876,
    184967, 81775, 99637, 86077, 188647, 27994, 50910, 50988, 207080, 100967, 91997, 121244,
    174290, 167928, 107738, 84890, 77324, 185058, 71678, 228258, 260891, 260087, 258551, 47865,
    228920, 62884, 206925, 247990, 80471]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [30847, 27921, 22380, 187325, 40764, 77896, 115025, 41040, 41987, 38716, 25267, 90890, 90867,
    248494, 170159, 44376, 64981, 22801, 137738, 140254, 38551, 28558, 24500, 164206, 45051,
    42431, 1492, 24479, 50454, 84410, 43449, 86077, 141206, 27994, 115137, 100967, 60128, 162333,
    129588, 77293, 77324, 42486, 99637, 185058, 80812, 79124, 122489, 171127, 90814, 152740,
    148781, 156428, 191631]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [77896, 64931, 22387, 22275, 22326, 63801, 39835, 6900, 31260, 33957, 24020, 17019, 115025,
    70700, 184551, 16918, 31201, 124878, 72670, 42005, 31247, 50454, 25222, 311, 61280, 87667,
    17494, 91591, 31446, 44367, 59415, 129371, 7887, 64053, 61277, 34031, 34259, 151795, 170158,
    24118, 149227, 50896, 155766, 102078, 18031, 69082, 18150, 164206, 207080, 51416, 69098,
    51465, 41109, 40528, 22956, 1380, 91710, 8358, 172807, 31513, 65852, 125117, 90709, 73117,
    59724, 25754, 108876, 42441, 26416, 102367, 158531, 184945, 26472, 60912, 107750, 26671,
    72759, 72921, 41234, 78624, 69118, 89702, 155105, 66728, 91997, 68469, 69440, 98189, 174619,
    46568, 26554, 81773, 77320, 11055, 115390, 102796, 102843, 152041, 10140, 86751, 20234,
    146569, 28984, 159103, 30162, 121540, 152118, 91030, 84620, 65955, 18415, 147564, 50988,
    129812, 147621, 69157, 85841, 61416, 174290, 9851, 98777, 106749, 81817, 96289, 26654, 214401,
    193704, 2410, 204068, 93257, 202040, 130321, 53949, 32314, 141996, 114587, 19404, 52295,
    39111, 70436, 155221, 82450, 159177, 185058, 108147, 71678, 169095, 148012, 126991, 2660,
    109543, 71347, 260479, 222760, 263000, 98375, 246560, 234975, 110391, 13763, 131147, 189662,
    114010, 205629, 188948, 228920, 159248, 114768, 220490, 153046, 103853, 156832, 5288, 27388,
    36850, 201432, 257327, 240568, 100577, 37001, 14085, 43763, 256028, 159324, 163564, 196206,
    151722, 68767, 104451, 244402, 132123, 166233, 41666, 148773, 223265, 259238, 210561, 156154,
    156160, 33200]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [27921, 95832, 59301, 65797, 67999, 78545, 59343, 16928, 29422, 22594, 25056, 229771, 167272,
    50447, 45092, 25904, 137727, 29571, 461, 1006, 17353, 44792, 60085, 17085, 25934, 84513,
    151018, 8402, 77187, 184480, 113334, 102375, 59254, 50495, 40982, 127419, 18198, 60181,
    108803, 188647, 52444, 159782, 45772, 45803, 34998, 61681, 66902, 159584, 92761, 159631,
    66995, 11942, 78211, 101970, 101938, 60209, 84634, 25470, 7853, 68451, 118782, 162335, 220862,
    187818, 190052, 24222, 134328, 46597, 66809, 107765, 99562, 46828, 47360, 69513, 79659,
    134762, 10123, 43675, 157332, 234861, 194120, 11467, 157077, 28602, 42529, 251788, 54572,
    156461, 12440, 4215, 67206, 167485, 258551, 69881, 28836, 13897, 160944, 216130, 234984,
    158811, 159042, 177645, 48777, 113286, 33027, 112725, 49132]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [27921, 6891, 50384, 59301, 146651, 22641, 59343, 59227, 158469, 22594, 25056, 50514, 119192,
    201685, 229771, 22712, 50447, 25904, 137666, 78593, 137727, 158453, 59393, 17085, 28093,
    151018, 461, 1006, 45092, 17788, 84513, 167371, 19007, 77187, 184484, 84634, 60028, 29641,
    201150, 184967, 159782, 69513, 86692, 92761, 40982, 78329, 68369, 78211, 101970, 101938,
    60209, 24500, 34589, 60327, 25306, 8323, 157236, 220862, 84668, 52444, 187818, 168834, 45797,
    1736, 149358, 46597, 34998, 107767, 179878, 84890, 47362, 61681, 10123, 11309, 87910, 157332,
    234861, 68185, 93410, 28602, 195369, 42529, 115666, 12440, 4215, 207571, 258551, 36697,
    262319, 160944, 75221, 216130, 226543, 132050, 80471, 113286, 177746, 33027, 163279, 49301]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [30847, 95832, 39807, 31301, 27921, 17413, 158469, 28443, 25056, 67999, 78545, 29571, 461,
    31471, 24500, 231304, 45092, 121159, 100834, 41225, 18198, 98159, 78807, 25904, 25306, 201150,
    32417, 107765, 50491, 127419, 102082, 38560, 34591, 25934, 25470, 60327, 7853, 68451, 162335,
    220862, 71199, 38794, 107231, 86626, 229293, 93339, 147808, 195369, 3643, 26363, 152287,
    12440, 231073, 67206, 162438, 246498, 69881, 177746, 153804, 156428]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [63831, 39807, 27921, 50292, 30886, 158469, 16928, 17085, 34283, 141249, 158453, 351, 137727,
    60181, 24500, 137666, 155791, 8379, 231304, 31471, 101938, 66061, 51352, 51436, 8323, 141911,
    101970, 38560, 1006, 84634, 60028, 25306, 34506, 201150, 184484, 184967, 32417, 107767,
    149411, 3130, 86692, 65574, 115666, 40980, 78329, 78211, 60327, 59700, 158921, 68451, 41088,
    162335, 84668, 24607, 24222, 134328, 34998, 79973, 87788, 47362, 118511, 185025, 147765,
    10122, 11309, 10261, 68185, 99643, 85014, 35858, 93414, 195373, 81101, 3643, 77475, 138959,
    36697, 114736, 234984, 150648, 132050, 113286, 177746, 33027, 212913, 156428, 186738, 163279,
    211117]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [27921, 77896, 64931, 50292, 6891, 63801, 33957, 24020, 16977, 115025, 40764, 50404, 68961,
    30886, 59227, 22712, 70700, 72670, 43402, 31247, 25222, 22641, 158469, 311, 25070, 146651,
    41040, 158453, 50699, 137666, 34031, 90687, 17494, 78593, 16928, 50454, 64981, 17085, 87667,
    118683, 151799, 27994, 137727, 59415, 129371, 137698, 41109, 1006, 90867, 50896, 97975, 351,
    38716, 43449, 24500, 22942, 178343, 78192, 61277, 65852, 184644, 78624, 1380, 18096, 7887,
    248494, 8379, 156434, 8323, 59393, 40982, 18031, 84634, 25306, 78901, 167287, 78329, 78211,
    101970, 40528, 44960, 164206, 24145, 91710, 60327, 51416, 100967, 38736, 99400, 184484, 9159,
    24607, 184945, 38551, 38560, 45051, 72923, 17788, 41008, 81408, 51436, 59724, 41088, 108876,
    162333, 157236, 201150, 60869, 187818, 66086, 158531, 184967, 136111, 34998, 107767, 69513,
    77324, 86692, 92763, 146569, 87910, 146851, 184068, 195559, 114595, 81101, 91030, 115666,
    78736, 101938, 86077, 84595, 84620, 81449, 60028, 69118, 147564, 8358, 225665, 60360, 117796,
    158524, 34645, 68469, 115246, 179878, 87788, 88056, 106749, 241227, 84890, 81817, 47362,
    159814, 185298, 10005, 11091, 87884, 187949, 3194, 102843, 47555, 82342, 10122, 115582, 46259,
    28984, 168006, 11309, 157332, 86765, 74320, 53949, 68185, 10298, 3399, 114587, 19404, 53082,
    92939, 91009, 155221, 185058, 24479, 93414, 152118, 9578, 10653, 71678, 195373, 54303, 80812,
    79075, 42529, 3643, 148012, 29017, 32362, 3658, 4215, 4357, 148124, 82990, 204282, 165388,
    74893, 138959, 13446, 103725, 36697, 13763, 47865, 216370, 20977, 206581, 114010, 224557,
    103853, 156832, 5288, 193933, 21198, 234984, 159310, 159324, 228437, 196206, 158842, 132050,
    113286, 244402, 177746, 132123, 33027, 210475, 223265, 156428, 163279, 211117]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [22326, 59301, 50384, 22387, 17019, 7310, 22594, 50447, 78554, 59343, 229771, 189703, 102078,
    64053, 44367, 78732, 155722, 151018, 50514, 68369, 119192, 61280, 90709, 98964, 34506, 155766,
    73117, 179177, 91533, 188814, 45797, 85080, 25521, 38602, 44938, 65955, 187689, 52444, 91997,
    168834, 159782, 210898, 174619, 167928, 149358, 73214, 71210, 64432, 247479, 46140, 96289,
    142301, 228019, 9455, 10140, 39109, 159103, 121540, 38853, 12071, 188948, 160275, 262319,
    155750, 75221, 240568, 253462, 223017, 228056, 98540, 166328, 210561, 49301]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [30847, 63831, 59301, 22380, 187325, 22594, 229771, 158437, 189703, 175806, 140254, 151018,
    78732, 119192, 137738, 34506, 78554, 59343, 50514, 44367, 34534, 42431, 839, 114344, 6927,
    84410, 28558, 38602, 44938, 29224, 98964, 719, 115137, 189946, 149358, 73214, 52115, 247479,
    192557, 40082, 35831, 96808, 54133, 4039, 39976, 79124, 82838, 171127, 244245, 259806, 232781,
    98540]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [70292, 63831, 22326, 22275, 17019, 22387, 39807, 188280, 50514, 31201, 22594, 44410, 31446,
    155766, 102078, 34506, 66061, 105860, 155791, 51654, 28558, 719, 51352, 158921, 18150, 231304,
    24222, 26472, 10140, 99643, 85080, 6927, 102367, 141911, 35292, 151851, 46568, 79973, 185025,
    102796, 147671, 3294, 39111, 35858, 122021, 38853, 263000, 220490, 155750, 261861, 112722,
    259238]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [30847, 167726, 22227, 63831, 23999, 31260, 44630, 187325, 44986, 71037, 31201, 140254, 44410,
    78732, 137738, 102078, 119192, 164065, 34506, 66061, 155791, 200849, 18150, 78554, 84410,
    50514, 44938, 29224, 34534, 98964, 115137, 51326, 231304, 46568, 73214, 192557, 164727,
    176871, 42265, 122021, 82838, 261861, 112722, 75973]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [67960, 6804, 39777, 68965, 22490, 24020, 95832, 28423, 22575, 135857, 28443, 25150, 17309,
    40848, 65797, 22432, 311, 25168, 149848, 29369, 44420, 50391, 59500, 127118, 17413, 31301,
    6960, 16956, 59361, 7117, 25190, 127332, 28054, 59415, 78545, 7157, 40229, 41040, 76908, 489,
    17195, 25369, 66257, 28943, 31489, 64070, 64256, 41134, 107679, 25878, 86341, 1380, 18009,
    18415, 25712, 79704, 91539, 98938, 127351, 7433, 90881, 17464, 180727, 50699, 100754, 84620,
    90687, 141805, 22526, 91591, 42181, 25920, 45271, 40931, 50896, 203123, 34466, 25306, 38560,
    98159, 7477, 68341, 136740, 25520, 24532, 50880, 129371, 18080, 17651, 201291, 30933, 96125,
    151003, 173682, 73137, 60227, 7835, 40298, 151814, 76994, 120664, 34367, 168904, 97975, 17711,
    200865, 24163, 195336, 96111, 8233, 98756, 1090, 1272, 68007, 24134, 22956, 19589, 34319,
    81516, 160334, 151926, 2915, 26538, 34831, 25754, 151900, 129812, 108866, 51662, 76958,
    149989, 147568, 71399, 99338, 129571, 125457, 28927, 113846, 98224, 101055, 2158, 174290,
    32097, 32417, 100834, 98189, 138043, 25679, 138068, 26042, 106675, 2324, 201903, 188823,
    46005, 151875, 52557, 25798, 26063, 45581, 152010, 34620, 136331, 194669, 85841, 182365,
    23280, 200084, 19664, 141885, 137850, 193661, 121271, 52016, 64414, 9192, 120418, 195351,
    168038, 9261, 160091, 208791, 147601, 23087, 9797, 19877, 9863, 107292, 28974, 138411, 107060,
    11108, 157320, 130321, 224171, 26265, 53188, 73685, 26936, 47186, 82082, 35247, 47671, 71347,
    52397, 99359, 2814, 10896, 92113, 179166, 189272, 32148, 8937, 188568, 152138, 107231, 79973,
    102518, 77278, 174690, 47405, 142301, 78988, 80972, 61719, 96562, 185025, 136631, 10066,
    11167, 130045, 187441, 10140, 152063, 106422, 108989, 30106, 170606, 9507, 152067, 98803,
    196989, 26835, 159103, 108125, 32649, 20390, 107366, 93339, 30179, 102572, 244592, 108678,
    107108, 30224, 24465, 102949, 53292, 106810, 64591, 3588, 121652, 151546, 29027, 29764, 29785,
    176772, 214452, 217092, 218683, 45309, 184897, 23433, 119229, 81773, 25839, 98777, 86626,
    66838, 170749, 78944, 106777, 61108, 26633, 115390, 79659, 3080, 10084, 119563, 175876,
    152041, 2410, 160437, 47115, 3785, 130292, 149436, 74292, 42688, 160107, 31376, 10298, 99651,
    200214, 91468, 180989, 26906, 243719, 35657, 122100, 53299, 152118, 10652, 35667, 26326,
    26970, 108220, 31591, 10967, 10982, 84732, 107786, 154750, 40082, 92425, 66944, 73979, 26771,
    66205, 150011, 141996, 217108, 92901, 99673, 173188, 9610, 247691, 82660, 115838, 142427,
    198942, 103206, 115927, 176945, 82712, 225741, 152213, 78231, 77527, 188020, 199000, 12370,
    152287, 178513, 229716, 74619, 232296, 256770, 42143, 256795, 168493, 220682, 135025, 256814,
    88479, 242411, 152352, 125874, 152396, 256654, 185608, 109931, 168110, 152441, 209656, 156008,
    265564, 67206, 119702, 36239, 36266, 256820, 259798, 185713, 4772, 90368, 242931, 135150,
    148231, 254787, 207710, 264260, 245290, 236805, 169668, 148267, 143038, 152694, 152716, 36576,
    127030, 152720, 152757, 122775, 24869, 86930, 148380, 4882, 55639, 152790, 4980, 69881, 83533,
    90817, 110326, 87005, 110348, 28836, 152847, 113507, 260233, 131147, 110484, 103791, 108258,
    205745, 116587, 152972, 228920, 36725, 265008, 262038, 263751, 48068, 77698, 195125, 259653,
    263337, 153103, 13897, 27388, 48157, 240568, 153148, 257148, 153177, 14036, 114032, 100577,
    14057]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [93891, 226543, 153220, 209976, 245982, 202475, 153269, 215783, 213746, 224740, 107689, 30483,
    179070, 111120, 123367, 153376, 104213, 67507, 120264, 153414, 161380, 104235, 106476, 21503,
    153430, 151637, 14666, 179608, 178836, 94266, 249164, 229091, 247977, 209718, 252117, 232787,
    153484, 216964, 104478, 132117, 149621, 112988, 14895, 41633, 63039, 242993, 48920, 29064,
    153567, 101392, 177838, 14976, 163246, 153621, 235074, 153635, 15069, 114879, 37460, 256679,
    243176, 244696, 21537, 222272, 151664, 200500, 182723, 205022, 108743, 230170, 100280, 243371,
    228667, 195261, 104842, 153791, 153837, 41740, 63320, 244743, 57397, 228680, 205119, 153948,
    106518, 65727, 154031, 154032, 21664, 100673, 154064, 49215, 154118, 106311, 177906, 30634,
    154201, 258456, 27718, 154229, 154245, 253581, 154278, 155636, 133118, 160182, 221908, 265436,
    176119, 154293, 76129, 141629, 154325, 247565, 105178, 220957, 239260, 148853, 205269, 249326,
    210984, 49647, 178039, 182832, 87165, 162671, 154377, 49720, 149739, 49741, 105270, 76296,
    15978, 154396, 196641, 133479, 27786, 27792, 87246, 230302, 16274, 208536, 248376, 218194,
    261094, 191989, 235707, 223767, 21906, 174327, 79436, 233900, 22018, 63711, 89473, 264799,
    222322, 154483, 149133, 154511, 16641, 151082, 202937, 218525, 192162, 22115, 154517, 260069,
    154537, 95766, 178264, 242237, 226290, 154547, 222592, 154570]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [13, 23981, 187309, 64931, 28373, 59127, 25014, 44132, 63801, 22310, 22326, 124878, 31260,
    39835, 120535, 22677, 115025, 31201, 25107, 70318, 150455, 59245, 17019, 22531, 44340, 17271,
    64981, 63840, 22662, 34052, 162746, 31471, 67999, 461, 164002, 22423, 18884, 179177, 167815,
    6987, 63922, 17032, 115126, 182999, 194721, 59282, 34259, 59720, 274, 78737, 73117, 29909,
    137758, 68451, 51091, 129256, 7266, 7325, 31446, 23173, 71114, 84635, 22991, 51193, 155766,
    28409, 28560, 18217, 86061, 102186, 60075, 91560, 28457, 18198, 22927, 41234, 25470, 7853,
    78339, 180173, 32022, 41090, 149358, 22725, 24290, 118264, 60256, 91725, 25904, 17753, 50984,
    188318, 60349, 51638, 28736, 25770, 125544, 169565, 64230, 68469, 212305, 156767, 45447, 3028,
    108813, 66011, 8256, 172807, 25392, 141207, 42074, 162773, 17872, 81748, 147454, 216100,
    33742, 203700, 10864, 24222, 136612, 19125, 52060, 52070, 3004, 66756, 113388, 150537, 170439,
    106735, 19905, 134689, 52681, 73850, 47065, 155888, 26274, 32668, 82450, 73651, 82488, 78505,
    53337, 54216, 113496, 77465, 96929, 50946, 42370, 125117, 184644, 38899, 1175, 193559, 102472,
    162335, 193634, 42441, 35274, 29970, 174619, 26496, 167768, 9830, 99562, 185021, 60549, 84707,
    10956, 102751, 77290, 81817, 11039, 26669, 115394, 82295, 69306, 47486, 10053, 114572, 61752,
    204068, 52808, 253390, 93257, 74262, 53825, 42521, 3305, 96819, 53926, 39937, 217402, 103055,
    102892, 155221, 226617, 35574, 31084, 102603, 138269, 12057, 11738, 41573, 42051, 68687,
    39323, 109191, 32763, 90743, 88504, 185651, 55246, 244245, 20721, 13197, 183122, 145876,
    246498, 13380, 13398, 262142, 140670, 178699, 47905, 245120, 118067, 36751, 186056, 93620,
    70840, 156832, 27365, 234142, 104095, 224675, 212590, 155552, 155576, 24902, 221742, 212901,
    171757, 81132, 14535, 216583, 104310, 225487, 255127, 104451, 249631, 56914, 264187, 182709,
    213802, 178878, 100015, 153732, 238546, 6430, 186718, 107909, 175729, 27658, 94981]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [50287, 29123, 102053, 72380, 39819, 43923, 25262, 124850, 65833, 63813, 59376, 28163, 29408,
    22273, 59177, 65781, 33610, 96007, 31814, 105814, 65923, 102124, 28090, 51269, 91734, 42002,
    59778, 42227, 100373, 120628, 170109, 66076, 16918, 102083, 101970, 60045, 66277, 164210,
    65955, 8531, 66532, 59142, 29571, 17952, 60209, 31513, 17734, 27970, 1342, 33686, 91665,
    65884, 31884, 26397, 91875, 46487, 129624, 66831, 2346, 114429, 213179, 3144, 3165, 66971,
    107810, 10331, 113475, 239724, 82065, 67084, 122189, 233079, 83080, 185758, 62439, 103718,
    13488, 155279, 106107, 253857, 42895, 245988, 211645, 146078, 94421, 250612]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [6850, 22387, 77896, 39819, 184551, 124850, 65781, 59376, 102078, 65833, 63813, 59254, 353,
    29171, 31814, 22275, 63982, 16918, 120513, 78188, 29422, 59142, 31513, 137698, 120628, 22907,
    66076, 59778, 78624, 120612, 69004, 28090, 192241, 155689, 101970, 71042, 1060, 164210, 25222,
    26393, 51044, 26416, 8531, 80943, 66971, 88254, 72759, 65923, 24118, 17494, 207080, 172782,
    147621, 220862, 164312, 28134, 155823, 160336, 66831, 86556, 61730, 73900, 66532, 28997,
    113475, 159153, 24455, 11690, 67084, 122189, 83080, 231934, 36699, 75327, 146078, 232546,
    94421, 250896, 6580, 27696]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [97474, 6832, 22218, 77896, 72380, 39819, 43923, 28496, 184551, 70569, 65833, 7052, 96007,
    63783, 164157, 63982, 105814, 247341, 120612, 102124, 31814, 29408, 105839, 8288, 28163,
    120513, 33610, 22613, 120628, 28090, 26397, 102209, 1763, 203172, 29571, 101970, 42227, 59802,
    100373, 31884, 155823, 46487, 8531, 160336, 11202, 32560, 66532, 67084, 11804, 9593, 22819,
    60045, 71050, 64276, 1342, 164210, 91665, 164253, 210065, 121105, 164312, 195467, 91875, 2233,
    214370, 66831, 96506, 2346, 114429, 3144, 3755, 136906, 66971, 107810, 10331, 82065, 122189,
    224316, 106107, 222524, 13638, 47931, 166038, 211645, 94218, 104266, 104406, 163314, 196280,
    27696]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [97474, 6850, 22387, 77896, 72380, 184551, 23999, 114162, 65832, 164157, 29171, 31814, 63982,
    16918, 25702, 247341, 113297, 29408, 40868, 120513, 137698, 8288, 120612, 102124, 31884,
    26397, 8531, 1763, 203172, 22819, 64276, 26416, 190040, 102209, 155823, 214370, 80943, 88254,
    9593, 72759, 31513, 1061, 1342, 154595, 147621, 173721, 201887, 66809, 30028, 96506, 174510,
    176862, 86556, 138462, 3755, 73900, 102438, 107810, 24715, 159153, 36699, 106947, 166038,
    128237, 104406, 196280, 247192, 27696]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [30847, 13, 187309, 64931, 23981, 30873, 97474, 22275, 77896, 22387, 184551, 126881, 63801,
    39835, 115025, 31260, 31201, 17019, 24092, 16918, 28409, 65974, 25222, 120513, 29171, 59778,
    34259, 31471, 155791, 59720, 154595, 102078, 31446, 68451, 78665, 17032, 31513, 137698, 72986,
    945, 155766, 81498, 8288, 51091, 24118, 50984, 51139, 207080, 155823, 107750, 18206, 95976,
    66011, 172807, 78807, 78624, 18971, 2786, 154665, 68469, 38943, 147743, 66809, 102275, 107765,
    72759, 73117, 7853, 162335, 201150, 3305, 155877, 88007, 70639, 41008, 147621, 193634, 84546,
    29980, 134689, 176846, 80943, 241227, 77320, 189601, 149411, 86556, 165015, 102796, 73900,
    204068, 52784, 52808, 115714, 93257, 53825, 28984, 96808, 147962, 53949, 155888, 102864,
    24715, 183581, 28997, 155221, 88200, 159153, 24455, 185058, 53337, 11690, 53382, 29734,
    113488, 41573, 42051, 208843, 4084, 91030, 39323, 84768, 155957, 147027, 130754, 162384,
    142651, 109956, 151605, 55246, 12816, 231934, 246498, 13398, 88819, 263000, 156041, 131907,
    146078, 228551, 171791, 104358, 178916, 215406, 155212, 49131, 23818, 94955, 257610, 247192,
    27658, 156160, 27696, 15586]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [28373, 6900, 22326, 44132, 28457, 44340, 162746, 78188, 141263, 42005, 17271, 115126, 29422,
    41109, 461, 22423, 59282, 18319, 245561, 194721, 29571, 28560, 25470, 66076, 194712, 121323,
    167815, 63813, 78737, 86061, 7790, 60256, 24514, 102186, 207332, 65884, 8452, 64230, 52070,
    149358, 68065, 63840, 18217, 38899, 29909, 162773, 193559, 22991, 220862, 164312, 3004,
    174619, 167768, 106735, 10948, 3130, 47065, 66971, 66532, 52295, 82450, 82488, 102603, 10602,
    12057, 67084, 77465, 96929, 145876, 244402, 182709, 70022, 250896, 186718]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [27921, 39807, 23999, 25106, 118219, 158469, 22326, 78188, 63882, 188721, 141263, 115126, 29422,
    41109, 461, 28560, 18319, 194721, 76918, 118237, 42020, 114917, 41088, 72670, 127419, 212452,
    87667, 25470, 50649, 8452, 231304, 1710, 174619, 102603, 63813, 7754, 41225, 193569, 51465,
    60912, 34661, 3130, 11894, 47065, 81909, 52915, 147808, 82450, 82488, 239723, 3550, 67084,
    36214, 226795, 244402, 148773, 153804]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [23999, 22326, 25107, 65832, 44132, 59310, 17271, 71114, 118683, 115126, 96064, 42020, 29422,
    194721, 60136, 22539, 59282, 114917, 167815, 22725, 23173, 25470, 22991, 19125, 78211, 78737,
    28560, 86061, 24514, 1342, 25702, 183730, 84518, 8379, 73006, 81748, 64230, 8531, 10602,
    203172, 41225, 22819, 19568, 64276, 25539, 29909, 162773, 3004, 174619, 167768, 149358, 30028,
    96506, 10948, 3130, 74262, 24744, 26889, 12057, 9593, 109191, 88541, 246265, 185767, 241041,
    145876, 116389, 183945, 182709, 186718, 177891, 94981]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [27921, 39807, 23999, 158437, 72638, 25106, 118219, 78188, 188721, 115126, 65832, 668, 42020,
    1710, 180956, 44132, 18319, 207358, 64230, 63882, 87667, 1342, 8379, 19125, 34661, 102603,
    31247, 72670, 22539, 212452, 78211, 41225, 19568, 25702, 29909, 162773, 1763, 151210, 77334,
    3130, 147808, 239723, 9593, 245420, 226795, 244402, 183945, 219908, 148773, 153804, 156428,
    221857, 177891, 231280]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [13, 6850, 97474, 77896, 6828, 25014, 22387, 59127, 184551, 44132, 22326, 23999, 115025, 25107,
    28409, 39835, 65832, 16918, 17019, 50292, 68983, 70700, 70318, 441, 17271, 59282, 274, 292,
    63982, 22677, 167815, 70645, 120513, 27994, 150455, 22539, 615, 31814, 100967, 194721, 63922,
    247341, 25125, 22423, 51091, 23173, 7673, 7266, 44340, 22725, 40868, 113297, 18274, 788,
    155766, 29909, 515, 120612, 164157, 78211, 78737, 18892, 71050, 81474, 29624, 69118, 51193,
    8288, 81332, 22819, 25904, 7325, 28672, 29641, 8531, 8880, 86061, 64276, 25539, 84635, 17753,
    210065, 25321, 64230, 2233, 155823, 46487, 18206, 26383, 8256, 7772, 25392, 51060, 125005,
    22991, 26397, 2783, 225139, 19125, 52060, 52070, 214370, 1763, 66809, 10602, 203172, 11804,
    50946, 17788, 1061, 91725, 50984, 184664, 117667, 225665, 8810, 170439, 179722, 9219, 107765,
    9897, 176862, 20102, 174540, 11039, 138462, 109108, 82327, 26733, 172956, 11202, 53825,
    183581, 26282, 100868, 198839, 10684, 113496, 2588, 82143, 108813, 22927, 81426, 102186,
    22855, 84831, 162773, 84518, 193559, 8379, 51912, 25987, 216100, 10864, 113864, 222653, 32403,
    29980, 3004, 26496, 201887, 25660, 26021, 9838, 73381, 99562, 101653, 30028, 96506, 93183,
    9361, 10942, 247478, 10956, 233064, 84926, 46184, 73438, 35331, 61695, 115394, 35757, 3165,
    138472, 69306, 107963, 3755, 10053, 92744, 102438, 52784, 96749, 67009, 107810, 66554, 28997,
    39937, 142193, 26854, 217402, 20357, 32668, 182450, 228149, 88254, 107381, 138269, 11690,
    53382, 11738, 10730, 92539, 9593, 39323, 109191, 12137, 62146, 193761, 185511, 103417, 142690,
    225799, 203028, 241041, 20729, 145876, 246498, 13380, 13398, 36705, 116464, 13638, 13705,
    131204, 213617, 186237, 37146, 224701, 72079, 202490, 212590, 106947, 155552, 155576, 173816,
    128237, 156041, 225487, 131907, 255127, 104406, 163314, 114843, 177761, 196280, 132155,
    249631, 182709, 27535, 28309, 100015, 101435, 248871, 30580, 15168, 6291, 107023, 111585,
    186718, 177891, 6538, 175729, 94981, 27676, 27692, 27696]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [187309, 6832, 44113, 28496, 28373, 72380, 7052, 39806, 31260, 33610, 22218, 31201, 67999,
    66075, 68451, 32022, 63783, 96007, 6987, 71112, 100373, 34259, 102124, 22970, 180173, 31884,
    134689, 28457, 120535, 31471, 22613, 28560, 66011, 129256, 234029, 29408, 31446, 87436, 17872,
    60349, 23276, 169565, 3036, 106735, 71333, 102991, 28163, 59142, 461, 1154, 118264, 91665,
    7853, 60075, 164253, 105839, 18950, 206279, 113359, 66756, 92654, 32560, 204068, 52963, 53337,
    41573, 2614, 55246, 245120, 108380, 252664, 24902, 100643, 94218, 104266, 6430]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [30847, 23981, 187309, 28496, 28373, 22275, 31260, 59310, 31201, 164002, 71114, 6986, 67999,
    68451, 81498, 154595, 63801, 29171, 34259, 29408, 22970, 149358, 38508, 31471, 28560, 73117,
    509, 31446, 18449, 38943, 66756, 134689, 28457, 28163, 19568, 129256, 7853, 164253, 147621,
    106735, 86556, 11008, 204068, 52808, 155221, 26889, 159153, 74096, 53337, 41573, 77991, 55246,
    88817, 206376, 178878, 155699, 238546, 6430, 247192, 27658]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [27930, 6832, 28496, 44113, 28373, 6870, 63810, 39806, 7052, 22218, 464, 28559, 28457, 250,
    6986, 96007, 59572, 234029, 46616, 28163, 38508, 29571, 96034, 129256, 100373, 31884, 23276,
    2186, 18555, 22613, 19568, 29408, 66075, 108911, 169565, 38947, 113359, 3036, 106735, 77991,
    120535, 31471, 28560, 18242, 91665, 60075, 22970, 87436, 164253, 105839, 206279, 1593, 92654,
    26669, 53703, 2346, 86084, 32560, 136900, 90983, 18803, 79517, 185421, 223847, 245120, 252664,
    204791, 100643, 94218, 206376, 191476]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [30847, 6911, 16826, 72638, 6870, 39806, 28498, 31260, 44113, 22275, 59310, 7052, 464, 7013,
    31209, 59182, 250, 63810, 65019, 28163, 154595, 38943, 22970, 66075, 68451, 23276, 38947,
    6986, 40247, 668, 113359, 40507, 38508, 19568, 96034, 7781, 18052, 7853, 40922, 29408, 164253,
    18555, 77320, 136900, 90983, 229293, 26889, 18803, 102601, 74096, 185421, 27023, 103426,
    223847, 218423, 88817, 132503, 137246, 33102, 191476]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [30847, 27921, 22275, 97474, 77896, 25010, 30873, 44132, 184551, 72638, 22794, 23999, 115025,
    31260, 25107, 22387, 188721, 65832, 31209, 28498, 6927, 24092, 6940, 68983, 250, 38551, 59310,
    22539, 31471, 182942, 120513, 70641, 38508, 17271, 31814, 42020, 154581, 77920, 44308, 16918,
    18206, 7551, 118683, 41225, 72759, 1342, 30969, 668, 154595, 38518, 25904, 101620, 17788,
    8288, 65372, 65912, 69138, 78211, 24290, 28108, 155791, 68451, 60136, 29509, 26563, 29171,
    26383, 81498, 60327, 59814, 125026, 40469, 89713, 2783, 8531, 9241, 176658, 173760, 19568,
    64276, 91725, 44846, 25702, 84635, 29909, 29624, 51234, 207080, 22991, 8379, 24348, 201150,
    115367, 38943, 19125, 214370, 78939, 239000, 35757, 95976, 78807, 73117, 18052, 162773, 81165,
    9046, 113359, 179722, 172828, 155840, 215959, 246324, 73381, 225627, 241227, 89895, 77320,
    77334, 86556, 11039, 222402, 147907, 197610, 10053, 172956, 74324, 2523, 10398, 69373, 182450,
    159153, 228149, 203172, 88254, 88007, 29734, 80071, 20472, 82143, 118264, 125117, 22855,
    84518, 103014, 40630, 115293, 154669, 19136, 99440, 69475, 42664, 9838, 98300, 112488, 174540,
    138462, 115531, 165015, 26671, 11839, 115394, 190206, 82327, 142386, 52808, 96819, 197997,
    29268, 53949, 11942, 168468, 11451, 103058, 100868, 185058, 10602, 74096, 11690, 12064, 77454,
    35709, 141128, 9593, 213010, 4160, 103426, 106858, 88541, 247492, 55246, 12816, 217605,
    185767, 248530, 148303, 110268, 221135, 258946, 116389, 68914, 104358, 101783, 104406, 247533,
    182709, 27535, 132503, 221857, 177891, 225010, 94981, 218542, 27696, 231280, 57664, 95100,
    158171, 243122, 135624, 189580, 218104, 241093, 258860, 33350, 166628, 178098, 159708, 105332,
    230306, 261006, 176187, 200602, 149056, 105690, 40221, 30830, 39769, 244040]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [13, 23981, 158437, 16826, 187309, 17019, 28409, 22326, 39835, 51091, 17753, 464, 115126, 31446,
    107765, 167815, 72986, 155766, 86061, 40922, 59720, 114917, 67999, 78665, 59282, 18884, 64230,
    149358, 134689, 80943, 10956, 3755, 32668, 155221, 88200, 53382, 39323, 130754, 156041,
    177761, 248871, 30582]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [13, 167726, 22380, 158437, 16826, 64931, 17019, 267, 41039, 31247, 230, 39835, 102078, 51091,
    72986, 34323, 40922, 137727, 40247, 41109, 34259, 200849, 207358, 107765, 69218, 63801, 7013,
    173940, 45133, 78624, 50984, 59720, 159773, 142113, 9219, 134689, 80943, 73984, 35118, 10401,
    261110, 155212, 262265]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [13, 158437, 39806, 6870, 6828, 16826, 17295, 39835, 17019, 44113, 464, 7673, 185, 17753, 41039,
    22326, 65019, 39985, 7013, 25125, 63810, 81474, 8880, 40507, 31247, 102078, 201685, 40922,
    137727, 509, 40247, 72670, 7097, 22819, 114917, 34998, 9219, 46184, 92744, 185421, 39315,
    103252, 177282]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [167726, 22227, 39806, 16843, 16826, 6828, 16864, 137, 22380, 464, 64931, 17295, 59326, 70,
    31247, 41109, 65019, 137727, 120605, 173940, 41039, 150042, 185, 6950, 454, 7661, 1358, 33668,
    207016, 35118, 7013, 40247, 163650, 38602, 156603, 125005, 95840, 17760, 29589, 38666, 9219,
    40070, 45595, 212488, 92404, 26806, 3894, 92887, 88200, 198839, 24841, 94635, 144852, 162625,
    209287, 135798]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [30847, 27921, 22275, 39807, 25010, 64931, 30873, 16843, 197479, 97474, 31260, 94, 23999, 25106,
    113, 24020, 22575, 22794, 31247, 40430, 68983, 31201, 24092, 28443, 76882, 59326, 27943,
    38508, 76898, 31471, 41040, 72670, 64031, 41109, 38551, 7117, 158453, 188721, 118237, 147491,
    163293, 25222, 167691, 78188, 7715, 31446, 44308, 81407, 70641, 668, 42026, 147507, 120605,
    247338, 137698, 134187, 7661, 40528, 107679, 51326, 8288, 29171, 18150, 207358, 154595,
    147550, 72759, 24188, 8214, 29589, 38560, 200865, 30969, 160016, 41008, 60327, 25306, 117659,
    155766, 8323, 73079, 98756, 50454, 77123, 17651, 155791, 147526, 102078, 66257, 1207, 50559,
    164206, 29909, 7905, 59720, 91416, 42072, 193569, 134103, 207080, 147564, 40638, 41088, 32417,
    51751, 95976, 44951, 45271, 84634, 189213, 147621, 78352, 231304, 81573, 87711, 9668, 60920,
    38943, 79786, 212305, 34661, 73352, 147743, 46005, 173760, 25798, 96478, 206484, 201150,
    115367, 60932, 142113, 147722, 120418, 52483, 147615, 170354, 225646, 215959, 40665, 40681,
    151758, 42664, 145655, 11055, 26671, 176871, 102843, 157320, 3399, 147808, 11561, 167351,
    60693, 228145, 256344, 1061, 24532, 38783, 207394, 30988, 92254, 31577, 61046, 24431, 127597,
    240289, 3130, 88082, 147765, 35764, 102862, 146973, 96637, 142386, 47067, 11910, 53825,
    146851, 150011, 74324, 53949, 98216, 108125, 200214, 90120, 88200, 23132, 18740, 65574, 90793,
    99721, 119070, 234119, 9578, 71678, 38853, 40170, 121105, 24412, 40070, 25814, 9863, 79973,
    79988, 212333, 101675, 66838, 81817, 47362, 175615, 81070, 61108, 89897, 189601, 79730, 78988,
    80972, 185025, 151037, 242779, 10122, 86751, 146569, 115582, 66995, 127649, 73979, 11327,
    92839, 10261, 183338, 158575, 43704, 24715, 39111, 66584, 35858, 119928, 71304, 100537,
    108059, 114225, 203933, 79498, 107381, 239723, 155877, 195369, 11690, 35210, 41573, 148012,
    38870, 127508, 102983, 100206, 147840, 79854, 125858, 71726, 213010, 10828, 152297, 185521,
    178513, 148016, 190422, 148053, 82838, 106858, 40691, 162384, 148149, 247492, 109992, 39398,
    261470, 24841, 39417, 242939, 192775, 208900, 69811, 148176, 83167, 88663, 148202, 248530,
    148265, 202248, 148303, 13331, 256386, 4980, 160231, 64716, 70003, 239053, 232787, 101783,
    150722, 147174, 81032, 149601, 232546, 243152, 177746, 197949, 250104, 148544, 37410, 248450,
    14963, 148640, 148668, 166233, 15069, 104594, 132324, 104617, 232945, 173397, 215820, 94635,
    219908, 148773, 49131, 153804, 21595, 211081, 228680, 262265, 247181, 256484, 156428, 156128,
    248030, 216980, 100673, 226970, 154998, 163279, 30634, 33200, 256542, 144852, 148853, 168270,
    249326, 105227, 178098, 238152, 186966, 148915, 111832, 148949, 203330, 215664, 230302,
    252454, 239775, 238647, 178987, 223749, 83972, 161943, 31676, 182123, 38122, 148995, 206211,
    149013, 149034, 252335, 231729, 79436, 245048, 149056, 231757, 149100, 21977, 264799, 222322,
    150866, 133875]
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -1, 2) (1, 1, 0) c64 =
  m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [77896, 39777, 118219, 63801, 22387, 67960, 39835, 115025, 230, 78304, 16918, 407, 158469,
    17413, 17019, 78665, 63882, 17195, 311, 40980, 84350, 25168, 34259, 172747, 87600, 95900,
    18319, 151113, 78545, 59415, 212452, 24500, 25497, 72986, 17309, 59788, 118264, 30933, 78807,
    97975, 489, 28560, 41225, 28943, 127332, 61277, 73137, 34466, 65039, 68451, 8233, 59937,
    89713, 176772, 129812, 98189, 65852, 73117, 1380, 18415, 40469, 25754, 151146, 51662, 107765,
    193213, 87667, 86341, 244914, 151003, 154669, 68469, 118320, 145544, 29980, 194758, 151210,
    180956, 248392, 121346, 121932, 8953, 87851, 3844, 176895, 52923, 61174, 42099, 3550, 32343,
    81101, 91030, 84620, 96125, 129371, 78624, 193634, 77243, 99440, 168038, 9261, 149862, 34823,
    19856, 125639, 198333, 107231, 98777, 149411, 77334, 26633, 10005, 115390, 35757, 96562,
    102796, 10140, 93257, 66944, 202040, 197997, 73984, 68185, 224171, 54502, 109415, 90995,
    159103, 85080, 92939, 35118, 10401, 121540, 35126, 244592, 24744, 54182, 53292, 203213,
    152118, 108157, 122163, 3588, 23586, 169095, 26363, 185420, 71347, 265155, 80080, 261110,
    257102, 130754, 91094, 181281, 217605, 244256, 180587, 236805, 91182, 69881, 155272, 194138,
    236560, 244402, 149621, 27535, 6023, 112758, 150794, 41740, 72312, 172161, 210984, 245512,
    162692, 151482, 261824, 89169, 252369, 39658, 105603, 84064, 151082]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [13, 63740, 23981, 95832, 72638, 31301, 22326, 127118, 141263, 76918, 91591, 25520, 135857,
    64053, 18206, 98159, 173682, 8452, 192274, 160334, 120513, 45182, 65955, 22851, 114917, 70639,
    22539, 34591, 100725, 183730, 50988, 51352, 51465, 69440, 195402, 86626, 47438, 130321,
    155221, 82450, 53337, 3643, 251788, 39323, 152287, 125874, 163624, 226795, 235074, 151664,
    156160]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [13, 63740, 23981, 63831, 33957, 72638, 31413, 149227, 25262, 193032, 30886, 277, 101970, 91591,
    41077, 34546, 17077, 114917, 6927, 40247, 70639, 351, 22539, 78211, 81449, 65955, 22851,
    137727, 200849, 8379, 64053, 101938, 45182, 60028, 100725, 34506, 66061, 50988, 51352, 128788,
    51465, 19610, 84668, 69440, 34998, 47438, 175127, 86692, 122021, 82451, 93414, 73711, 109543,
    115666, 60728, 9593, 39315, 125874, 79532, 220395, 132050, 220455, 235074, 112722, 212913,
    216692, 250257, 186738, 124148, 211117]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [13, 167726, 31301, 72638, 59310, 158437, 127118, 149848, 31413, 6927, 38518, 135857, 65797,
    173940, 8379, 44410, 120513, 7477, 137727, 200849, 29785, 65832, 18206, 40460, 98159, 22851,
    50984, 149989, 150502, 138068, 22539, 76994, 19568, 34591, 1350, 38666, 195402, 11039, 84732,
    52784, 81911, 34858, 96808, 130321, 122021, 163624, 14666, 194171]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [167726, 22227, 63831, 149830, 72638, 65817, 33957, 22510, 59310, 149848, 149227, 31413, 70,
    30886, 277, 38518, 41077, 44410, 120513, 64963, 40247, 173940, 351, 22539, 22855, 137727,
    29785, 169480, 84842, 6927, 38716, 101938, 40460, 118273, 38735, 60028, 719, 200849, 8379,
    7933, 68624, 40970, 150502, 138068, 151520, 122021, 2523, 81324, 22748, 38602, 1358, 7666,
    45182, 81449, 100725, 59700, 34506, 24563, 24348, 38666, 84668, 47438, 175127, 11039, 35352,
    84732, 3200, 185315, 81909, 34858, 41498, 87910, 3892, 226610, 82451, 150585, 53243, 163624,
    150661, 149562, 132060, 245396, 228606, 15046, 236589, 212913, 135647, 155025, 97423, 218194,
    182906]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [167726, 6828, 77896, 22227, 72638, 149830, 6891, 64963, 39781, 63831, 115025, 33957, 63801, 70,
    277, 149846, 22510, 31413, 78304, 149227, 30886, 150454, 90867, 31216, 313, 40247, 120567,
    17199, 44410, 635, 137727, 59505, 43396, 146651, 81324, 100725, 31836, 351, 17309, 173940,
    22748, 18031, 59415, 40980, 78329, 60028, 8379, 126839, 6927, 64981, 72923, 1358, 168414,
    97975, 150502, 63813, 193213, 38716, 61277, 101938, 30933, 18319, 45051, 65852, 41235, 78624,
    41357, 22851, 719, 34506, 18096, 51352, 41077, 7933, 8233, 59937, 68624, 108039, 169480,
    218380, 84842, 8953, 82342, 152118, 95900, 118273, 38591, 7666, 45182, 1380, 81449, 84805,
    18009, 42089, 244914, 66061, 24563, 24348, 40970, 38666, 193634, 84668, 34998, 9219, 77243,
    168038, 34806, 149860, 47438, 175127, 10005, 35757, 96562, 86692, 84732, 3200, 69221, 118512,
    92404, 147945, 66931, 81909, 35498, 41498, 11309, 73984, 86765, 68185, 3420, 68663, 145512,
    29886, 35082, 142190, 90995, 10401, 91458, 35126, 82051, 226610, 82451, 150585, 53218, 82528,
    39339, 148124, 252468, 262410, 104421, 244402, 132123, 149621, 220455, 94450, 243176, 212913,
    153962, 135647, 124178, 162692, 85487, 16460, 58534, 105603, 58576, 140174, 84064]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [118219, 22387, 63740, 84350, 17019, 25262, 41225, 34546, 89713, 78665, 22942, 178343, 150979,
    128788, 248494, 114917, 40469, 51674, 107767, 42265, 67960, 1006, 96125, 22755, 167287, 38736,
    121932, 218621, 77334, 10140, 3844, 85080, 67071, 180587, 27535, 232669, 239592, 158358,
    151082]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [118219, 63740, 16928, 16977, 59227, 140254, 187325, 184269, 78732, 137738, 59881, 34546, 31525,
    39894, 84410, 22801, 22755, 248494, 114917, 150947, 42265, 78665, 25262, 43449, 1006, 22942,
    34589, 96125, 178343, 38736, 134328, 218621, 10398, 230823, 75755, 75973, 251592, 239592,
    158358]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [118219, 22387, 17413, 84350, 91515, 59310, 41225, 170088, 89713, 120513, 8982, 150951, 118264,
    1791, 22927, 34589, 96125, 40469, 98189, 99440, 77334, 11039, 42265, 3844, 3892, 10390,
    214875, 80080, 217605, 163624, 14858, 27535, 218194, 151082]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [140254, 16977, 454, 91515, 137738, 39894, 78665, 41225, 59881, 34546, 89713, 100770, 84410,
    22801, 120513, 64263, 723, 248494, 150951, 42265, 1791, 1006, 22942, 34589, 96125, 178343,
    34331, 128788, 32012, 38736, 8982, 45580, 218621, 77334, 11039, 42486, 41477, 3844, 3892,
    10398, 14858, 75973, 83840, 256591, 239592]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [167726, 77896, 22227, 16826, 16864, 72638, 38495, 67960, 22380, 39777, 22387, 149848, 267, 70,
    33957, 230, 16918, 120569, 59310, 29494, 40922, 6950, 40247, 173940, 28498, 31301, 81324,
    17199, 135857, 7013, 22539, 454, 22748, 120513, 6927, 31413, 137727, 38518, 101938, 149978,
    489, 41225, 18206, 19568, 95896, 118264, 1350, 18052, 8379, 8233, 40469, 89713, 17413, 64068,
    38602, 34323, 38644, 24348, 59937, 31956, 29785, 149989, 9241, 35757, 185315, 35812, 142017,
    28943, 22855, 28108, 38666, 150042, 8953, 217355, 19877, 115394, 118511, 68185, 3894, 11356,
    10398, 152118, 24500, 34591, 44846, 41357, 51662, 77162, 218354, 69475, 96562, 102796, 84732,
    3200, 174567, 150057, 150068, 92404, 42486, 66929, 81911, 34858, 35498, 130292, 162990,
    176895, 160107, 168468, 217108, 53000, 31040, 159103, 122021, 2523, 35118, 69373, 32649,
    35126, 114244, 150585, 160076, 80080, 260201, 39331, 122530, 4788, 217605, 163624, 148233,
    27535, 236589, 101448, 40336, 135647, 205269, 191853, 16052, 149804, 37900, 124328, 37952,
    218194, 252369, 261006, 40376, 39658, 91286, 38220, 220207]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [63801, 39835, 59415, 65797, 40460, 180727, 127118, 17309, 25168, 7551, 34259, 170088, 127351,
    34534, 2783, 107765, 45581, 61174, 25150, 40980, 64256, 98159, 96125, 129371, 25904, 25712,
    115293, 162289, 40057, 79659, 11108, 61719, 136631, 160437, 3844, 73984, 141996, 26265, 85080,
    10401, 116145, 261110, 232327, 245512, 40844, 176187]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [63801, 64963, 78304, 59415, 91515, 64256, 149221, 22510, 43396, 25438, 170088, 41077, 25168,
    40460, 90867, 34259, 84350, 168406, 7933, 40970, 17309, 61277, 118273, 18319, 96125, 129371,
    705, 34506, 97975, 38736, 85685, 162289, 84668, 100770, 118320, 73984, 61174, 10401, 90066,
    82528, 4447, 148124, 83019, 228606, 162692]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [44132, 137, 65797, 250, 59415, 31814, 44340, 170030, 163650, 28054, 64256, 149221, 195320, 185,
    17309, 25168, 25190, 34534, 25904, 7551, 207016, 69138, 24655, 45581, 45595, 61719, 102572,
    17295, 25150, 7157, 1234, 129371, 25712, 162773, 189835, 120664, 95840, 125026, 41039, 17760,
    33668, 51677, 85685, 79659, 11108, 69218, 141996, 245512, 40844, 176187, 209287]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [23974, 65797, 250, 91515, 163650, 149221, 17295, 25438, 25904, 45595, 43396, 187735, 40460,
    34534, 170088, 41077, 40970, 162289, 24655, 102572, 17305, 7157, 61277, 34569, 1234, 38735,
    129371, 705, 42089, 95840, 41039, 69138, 115293, 85685, 84668, 160386, 118320, 136631, 82051,
    69677, 82528, 83019, 228606, 209287]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [167726, 6828, 77896, 22227, 16826, 72638, 64963, 22387, 39781, 63831, 70, 33957, 28498, 43396,
    31413, 17413, 59310, 17199, 91515, 44410, 30886, 149221, 39990, 31216, 40247, 22510, 90867,
    173940, 95896, 454, 351, 40980, 137727, 100725, 8379, 140254, 22748, 120513, 61277, 97975,
    89713, 6927, 81324, 193213, 25438, 40460, 118273, 34323, 40970, 41225, 101938, 38602, 41148,
    38591, 1358, 18052, 18096, 248508, 7933, 59937, 150502, 100770, 118320, 38716, 1791, 30933,
    70743, 45182, 41357, 22855, 705, 244914, 34506, 24563, 128788, 41077, 24348, 9046, 85685,
    162289, 41251, 108039, 35757, 85000, 41477, 3892, 82051, 82451, 219227, 22927, 24500, 34589,
    41235, 7666, 7993, 28108, 42089, 200849, 38736, 117680, 38666, 84668, 218354, 34998, 9219,
    32228, 115497, 179361, 81199, 149411, 175127, 11039, 235549, 35352, 118511, 84732, 174567,
    92404, 42486, 81909, 35498, 41498, 162990, 73984, 86765, 26799, 160107, 168468, 68185, 11356,
    68659, 142190, 10398, 10401, 35126, 41551, 226610, 69677, 150585, 53218, 53243, 82528, 4447,
    148124, 83019, 217605, 150669, 244402, 247533, 14858, 149621, 5788, 228606, 210530, 139649,
    135647, 191853, 37900, 16262, 218194, 252369, 40376, 91286, 39702, 146393, 220253]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [149830, 23974, 63801, 16864, 67960, 16918, 22539, 120569, 84350, 149848, 78304, 59415, 78329,
    17309, 40922, 170088, 84842, 152118, 7013, 18031, 60028, 168406, 40469, 61492, 8953, 102796,
    150057, 39339, 261721, 236589, 162692]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [23974, 63801, 149846, 16977, 150454, 120567, 39824, 78304, 59415, 17309, 84414, 22801, 126839,
    24069, 78329, 64263, 60028, 65039, 32012, 84840, 38675, 18031, 22942, 25385, 723, 168414,
    149233, 68624, 40055, 101095, 79646, 42265, 66931, 106072, 149453, 183585, 261721, 212770,
    75973, 206947, 83840, 124178, 162692, 140174]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [23974, 16864, 67960, 149848, 22380, 16918, 120569, 7157, 22539, 18198, 45595, 17295, 17305,
    187735, 34534, 40995, 40922, 170088, 160386, 24655, 24069, 19568, 34569, 151003, 40469,
    176648, 102796, 66929, 34858, 53000, 185207, 236589, 205269, 16052, 149804, 37952, 209287,
    220207]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [23974, 16864, 126868, 22380, 150454, 22539, 39824, 149846, 7157, 17295, 17309, 84414, 18198,
    160370, 45595, 24069, 187735, 78329, 34534, 40995, 51074, 84840, 18031, 34569, 40922, 168406,
    149233, 69213, 160386, 24655, 40055, 42265, 66929, 34858, 3785, 106072, 26877, 185207, 236589,
    75973, 37952, 220207]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (5,3,3) (7,7,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (5,3,3) (7,5,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (5,3,3) (5,7,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (5,3,3) (5,5,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,3,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (5,3,3) (7,3,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (5,3,3) (7,1,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (5,3,3) (5,3,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (5,3,3) (5,1,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,1,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,7,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,5,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,7,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,5,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,3,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,3,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,1,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,3,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,1,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,1,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (5,3,3) (7,-1,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (5,3,3) (7,-3,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (5,3,3) (5,-1,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (5,3,3) (5,-3,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,-1,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (5,3,3) (7,-5,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (5,3,3) (7,-7,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (5,3,3) (5,-5,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (5,3,3) (5,-7,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,-3,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,-1,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,-3,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,-1,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,-3,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,-1,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,-5,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,-7,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,-5,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,-7,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,-3,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,-1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,7,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,5,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,7,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,5,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,3,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,3,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,1,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,3,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,1,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,1,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,7,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,5,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,7,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,5,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,3,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,3,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,1,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,3,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,1,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,1,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-1,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-3,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-1,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-3,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-1,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-5,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-7,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-5,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-7,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-3,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,-1,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,-3,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,-1,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,-3,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-1,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,-5,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,-7,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,-5,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,-7,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-3,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (5,3,3) (0,0,1) (1,1,0) R11.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (5,3,3) (0,0,1) (1,1,0) R11.union 0 :=
  done0

end Sun273568.Quad.Geo2.R11.PosZ
