/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R01Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R01.PosX
/-- Packed bitset 0 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask0 : Nat := sunMask% [
  "g240/2014fc0e242f45446effffff755fff20282cffffff98a8ec421f2d008f2c00f02c00882cf5d5fdf11",
  "1fdff3a2f44f67f1f11ffff80acffffff2f88fc5f44fc4f446g19/4f64f4ffffff5f55754f55644f4f744f",
  "f5644fcc74ffd575g15/77f5f5577ffcc64ffffffefeeee0484a437f3ff898caeffffffe024f40421affff",
  "fff3222e642f1b4000fa400f8a40088a4ffc5f4f111ff3f3bbfffffff1f11bff488af226ff7ff08ac0c8c2",
  "40ef02f0d202fffffff6f44f44cf464ffffff1d1064cf99ac0f4f2f8cf424fc8824fdc464fd55752f2fa60",
  "cfa3f9f5137fca0af2ffff74f3824f2262ffffffff33337fffffff222f6f322ag14/23326f23f26f2f227f",
  "2aa27fffffff33377ff3b37g13/eeeeeff7ff7ffaa26f1f5f5fe88fff3f2f6ffffff6c44ff2232f6ffffff",
  "1000f44211f6100ff402f0f41199f5f4c4f4f111f52f2ff6f4f2ff1f51f7f080f4a8cffd3f88f4a22f26f6",
  "222fb10126ffffffe00ff4a0a824ffffffb004f4fa99aca82f24f0f2f4af8824f4f46cf91375bf2a26f4ff",
  "7fbf3337f28524a0cff5af0cfc44456fa622ff01002fffffffef88ff1f3f3fffffff5f4f6f42116f400f2f",
  "01f02f11993ff4f46ff1137f2f2a2f8cfabf1f113ff5882f2f4fff0f082ff8fdac8e89af89c9aeffffffe8",
  "89fcaaebaeffffff9999fffffffffbafae88f9ad88c9acfccdecfbbbffafbbaeccfbbf9f9dbfff89aca9cf",
  "fd8fc9ac91153586002fc10026ffffffe000f4g12/d44f64f21124a00f24g13/5f5f7f3537daf2aa695f37",
  "ffffffff2b226a04ff5ffffffccdeec8e98af9999ffffffffe898fc8fbfacffffff989aecffffff889fbcd",
  "ffcec889aacfcddecf9b9fdafbaae9cfabfdfddfff89aacaadffdff98ac84862ef6012f810f27g12/80206",
  "6ffffff980066fffffff00f2680f026848a66g12/af2a268ff23fdf5577f28026a04ff79f0826ffffff0e0",
  "02f2bf226ffffff6800f4193135ffffff1a00644f1124ffffff0cf024fffffffcc46cffffff3f3f7f0cf23",
  "f5f53b7ffffff395ff74f4d6491f537f7f53f73f537fffffff5f5ff53ff3fffffff19f5f757f53753ff371",
  "1f53791fd37f5f577f1f5773fff3717f73f1ff5b7f1f53731ffff5ffd77080466ffffff890066ffffff6f1",
  "0f42868e4ffffff18f074ffffff080f640ff06428c866fcc464fb3377ffffff0cf27ffffffff98064f84ff",
  "54f086453fff53f3fff913f7fffffff7f3ff5193f75ffffff573f75733f75113f7553ff7519bf75f5ff75f",
  "13f7d3f3f7715ffff1f3f77f3bf77717ff51f3f75c4447c46446f45456eg12/44746cffffff5c457cfffff",
  "f44cf6c44f46cfffffff4c46cf777ff6fee6e76f67f7f777ffcc46c64cffd4f4c6d888cacafaaafafaabef",
  "fffffef88fc8ca8acffffff9999fdca99ac888fac8ff8acdfcfecfffffffd99ffafaabf9cfabfdf9fbffac",
  "fbcafcffdcfccec2227a6ffffffa332a7ffffff6222f62a22a7ffffff3232e6ffffff222fa622faa6fffff",
  "ff6eee6f777f72f2aa626fabf7f77fff2a2b6676ff7af2aa610046406036f030266ffffff6444f4g12/120",
  "864421ff4000f6fffffff02a86ff4c46cf33575ffffff95f77f1f117ffa88ecf15ff50f0c64a88cacfe88a",
  "f9999bffffffffcccfc88a8acfffffffcccedca99acf88fac88f8acfbfaaefcccfdfbf9fdfffffffcfabfb",
  "f99fffaaaaea9cffdcffaad0ff4240ff02f0ff0f6ffffffeff0f44ff46fffffff1ff0644ff1244fff240ff",
  "0244ffc74fff464ffff752fff364ff33f9ff937fff12f2ffff50ffa24ffffff26222f418026ffffff6050f",
  "6012026ffffff50406642f12fffffff00f0f6408cf6fffffff111f72f2aa61ff33f5f3537f0a026397ff7c",
  "f88aef22ff6fe0f2ff10f26fffffff00ff4f02f24fffffff00f6ff21f24f00f24f2ff24f2af27f4ff65f99",
  "f75ff2f26f4ff3fffff37f0cf24f25ff5ff1ff414042f26222g13/60f0fff03024ffffff151175f2f12400",
  "0f2f88f8ac44cf64f4c464f511f5ff2a2744f23f5f1137f0c024206fff2f2af60f0524060fff311137ffff",
  "ff6444f42120f4g12/4f1f24888fac00f0f422fa26ffc474f311752f2a2604f6ff3f113ff4c46f224ff50f",
  "0a248cadac06002g13/ec88fe003034fffffff000644f112522ff2602ff24f08a24f5d575f333772f2a260",
  "5f23f1ff137ffffff204ff70ffc24000525ae88ef0f0026ffffff6000f4a8bcacg13/2113440ff2444ff64",
  "0fc824f4c464f11f753f3b3704f27f5f5577f0af24304ff5ffffff"]

/-- Packed bitset 1 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask1 : Nat := sunMask% [
  "g240/0004fc06002f45446effffff755fff00202cffffff9888ec421f2d000f2c00f02c00882cf5d5fdf11",
  "17dff2a2f44f67f1f11ffff802cffffff0f08fc4f44f44f446g19/4f64f4ffffff5f55754f55644f4f644f",
  "f4644fcc64ffd575g15/67f5f5577ffc464ffffffefeeee0004a437f3ff8988aeffffff6000f40020affff",
  "fff3222e642f1a4000fa400f0a40088a4ffc4f4f111ff3f3bbfffffff1f11b7f080af226ff7ff08a40c042",
  "40ef02f0d002fffffff6f00f44cf464ffffff1c0064cf99ac0f0f2f0cf024fc8824fcc464fd55752f2f260",
  "cf23f1f1137fc802f2ffff70f0824f2262ffffffff33337fffffff222f6f2222g14/23326f22f26f2f227f",
  "2aa27fffffff33377ff3b37g13/eeeeeff6ff7ff2a26f1f5f5fe88fff1f0f6ffffff6444ff2222f6ffffff",
  "1000f44211f4000ff400f0f41199f5f4c4f4f111f52f2ff6f4f2ff1f11f7f080f4a8cffd0f08f4a22f26f6",
  "002fa10026ffffffe00ff4a02024ffffffb000f4fa99aca00f24f0f0f4af8824f4f464f11175af2a26f4ff",
  "7fbf3337f08024a04ff5af08f444446f2622ff01002fffffffef88ff1f3f3fffffff1f0f6f42112f000f2f",
  "00f02f11993ff4f46ff1117f2f2a2f8cfabf1f113ff0802f2f4fff0f082ff8fdac8e89af8989aeffffffe8",
  "89fcaaabaeffffff9999fffffffffaafae88f9ad8889acfccdecfbbbffafabae8cfbbf9f99bfff89aca8cf",
  "fd8f89ac91153586002f810026ffffffe000f4g12/d44f64f21124800f24g13/5f5f5f11175af2a2695f33",
  "ffffffff2a226a04ff5ffffffccdcec8e98af9999ffffffffe898fc8fbfacffffff9898ecffffff889facc",
  "ffcec8898acfcdcecf999fdafbaae8cfabfdfddfff898aca8dffdff98ac800426f6002f810f26g12/80202",
  "6ffffff900066fffffff00f2680f026808826g12/af2a268ff23fdf5577f08026a04ff78f0826ffffff0e0",
  "02f2bf226ffffff6800f4193135ffffff1800644f1124ffffff08f024fffffffcc464ffffff3f3f3f0cf23",
  "f1f1137ffffff395ff54f4c6411f537f7f53f11f537ffffff75f5ff11ff3fffffff11f5f753f53711ff371",
  "1f53711fd37f5f577f1f5773fff3715f73f1ff537f1f53731ffff5ffd77080464ffffff090066ffffff6f0",
  "0f4082064ffffff18f064ffffff080f640ff064088864fcc464fb3377ffffff0cf27ffffffff88064f84ff",
  "50f086411fff5373fff113f7fffffff7f3ff5113f75ffffff113f75533f75113f7511ff7511bf75f5ff75f",
  "13f753f3f7715ffff1f3f77f3bf77317ff51f3f7544446c46446f45446eg12/44646cffffff54446cfffff",
  "f444f6c44f46cfffffff4c46cf777ff6f6e6e66f67f7f777ff4c46c644ffd4f4c6d888cacafaaafabaaaef",
  "fffffef88fc88a8acffffff9999fdca99ac888fac8ff8accfcfecfffffff999fdafaaaf8cfabf9f9fbff88",
  "facafcffdcfccec2226a6ffffff2322a6ffffff6222f62222a7ffffff3222e6ffffff222fa622f2a6fffff",
  "ff6e6e6f777f72f2aa626f2bf7f77fff2a2a6666ff72f2aa600046406006f010066ffffff6444f4g12/100",
  "064421ff4000f6fffffff00886ff4c464f11175ffffff15f37f1f1177f888ecf15ff50f0864888cacfe88a",
  "f9999bffffffffcccfc88a8acffffffdcccedca99acf88fac88f8acfafaaefcccedf9f9fdfffffffcfabf9",
  "f99bffaaaaea8cffd8ff8ad0ff4240ff02f0ff0f6ffffff6ff0f44ff46fffffff1ff0644ff1240fff240ff",
  "0244ffc64fff464ffff752fff260ff23f1ff137fff02f2ffff50ff824ffffff26222f010026ffffff6000f",
  "6002026ffffff10006642f12fffffff00f0f60088f6fffffff111772f2a261ff33f1f1137f08026315ff78",
  "f88aef22ff6f60f2ff10f26fffffff00ff4f02f24fffffff00f6ff21f24f00f24f0ff24f2af27f4ff65f11",
  "f75ff2f26f4ff3fffff37f08f24f04ff5ff0ff400042f26222g13/60f0fff02024ffffff111175f2f12400",
  "0f2f88f8ac44cf64f4c464f11175ff2a2704f23f1f1137f08024204fff2f2af60f0424060fff111137ffff",
  "ff6444f40020f4g12/4f1f24888fac00f0f422fa26ffc464f111752f2a2604f2ff1f1137f4c46f204ff50f",
  "0824888cac06002g13/e888fc002024fffffff000644f112522ff2600ff24f08824f5d575f333772f2a260",
  "4f23f1ff137ffffff204ff50ff8240004248e88af0f0026ffffff6000f488a8acg13/2112400ff2444ff64",
  "0f8824f4c464f11f753f3b3704f23f5f5577f08f24204ff5ffffff"]

/-- Packed bitset 2 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask2 : Nat := sunMask% [
  "g241/5fdfffffffff5dg10/7fffffdg17/e9ffff6g11/da8fffffffffd99ffffbbg10/b9fffff8g10/8fff",
  "7ffdffefedg41/dffffffffefffffffcdffffddg22/ddfffffdffffffffefffffbfffff7g23/3fbfffffff",
  "ff3ffbffeff9ffffffff6fffffbf8cffffddffff9dg14/bf99fffff8g10/8fff3ffffffffdg32/3ffbffff",
  "f9g23/dffffffffbfffffbffbffbff9fffff9g39/ebefff7bg17/bffffeg12/bag10/bbffffbbg15/eg12/",
  "bg16/7g12/eeg14/74faffe6f9fffeffff7ffffffd9ffffffcfffff9ffffaffffdfaffffdbfffdfcfffcef",
  "ff7f8g16/5dg11/bffff5g18/9g22/dfffffd9fffffbg22/ddfffff9g11/eeff27cg27/7fffff6e9ffff7f",
  "fffefffffbff9fffffcffffdbffffafffaffeffff9ffff7f8ffbfcfffbfaffffdffffefdfffbdg12/bfffb",
  "g11/bdg16/effffffddg17/bfffecffffbf9fffffffffbfdfffffffffbdfdfffffffffdg11/eg17/cfffff",
  "eb9fffeg28/bfbbfffdg13/bffbceg10/dfffffffdffbdg11/efbffbg11/bdg11/eg10/bffbfffffdfffdf",
  "9fffffffffdfbg14/aeg11/dffffffcg46/eg12/eg21/effeffffddfffffdffecdfffffefffffffffeffff",
  "fag17/bdbfffffffffbfffffef9dffffffffeg12/dddg14/adfeg14/bfffffffdg16/7g16/77g11/dfffff",
  "ffdfff7g10/bdfdfff5fdfffdffff3fffffbfffffbffffff5fdffbfffff7g32/affbg29/effffffffeg10/",
  "bbffffffffaefbg11/efffeefffffbfff77g10/bg29/7fffffffbfffffffff7fffffbdbffff5fffffdffff",
  "3fbffffdffffbffffff7fffffdffff3fbfffffffffeffeffedcg16/dg11/dg16/eg13/ceg10/eefffffeg2",
  "2/dg29/bg15/bffffffffdg27/dfdffffbfffbdffffff9fffffffffbg11/bg11/bg12/eeg15/befaffffff",
  "fffeg18/eeg10/eag17/bffffeg15/efffffag32/bffefdg17/e9fffdddg14/bdffffbfd9fffffdfffddff",
  "fffdg12/dfffdg36/bg24/dfffff9fffffffffdffffbfbfffffffffbdg10/bffdffeffdff6g17/7g11/bg1",
  "7/6ffffffffcg14/3fffffefffffbffffffffdffbg25/dg10/eg17/cfffffefbg16/9efffffffffd9bffbf",
  "bbffbffbg11/bffbdffffffbffff7g11/dg11/ebffffdbg10/6g11/6g12/affff5fffffdg11/dg17/effff",
  "ffbfff37ffff6ffeg15/6fag14/77fffff6f9fff6g11/ddffff7dcfffd99ffffbafffffaffffd9fff7feff",
  "afffff2fbfffffffff6fcfff77g11/6efff75g16/6f9fffffffff6fffffbffbffffcdffff9bff7fabfffcf",
  "fffbf99fff4fdffffcfff7fefffffffff6feeg15/eeeff7g17/6fbffffeffff6fffffffaefff7ffffffbff",
  "f3fafffbg17/bg12/7ffffefeeg15/6eeg21/6fdfff6ffffefffffffecfff5fcffffffff7ffffffdffffff",
  "fdfffffffffdg10/"]

/-- Packed bitset 3 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask3 : Nat := sunMask% [
  "g241/5g23/7fffffdg17/efffff6g11/dg52/7g119/bfffff7g23/3g17/eg11/6fffffbg53/7g89/bfffff",
  "bg54/7g148/7g53/7g36/7g47/dg29/dg65/7g47/7g17/dg10/bg17/bg12/dg16/effffffdg22/ecffffbg",
  "11/bg11/bdg47/efffffeg35/dg16/bg12/dg10/bg17/bg12/dg11/eg10/bg12/dg11/dg16/aeg11/dg107",
  "/dg40/bdg16/eg11/eg30/dg16/bg41/7g12/dg11/7g10/bdfffff7fffffdffff7g11/bffffff7ffffbfff",
  "ff7g35/bg59/bg30/7g10/bg47/7fffffbdfffff7fffffdffff7ffffffdffffbffffff7g10/7g17/eg18/d",
  "g28/eg138/dg10/bdg16/bg11/bg42/eg11/eg76/ag35/eg41/bdffffbg12/dg101/dffffbg11/bdg10/bg",
  "11/7g17/7g53/7g23/bg54/cfffffeg29/dg10/bg17/bdg11/7g29/dg11/7g29/7g17/dg28/b7g23/7g17/",
  "7fffff6fffff6g11/dfffff7fffffdg28/bfffffbg11/7fffff7g17/7dg16/6g11/6fffffbg17/7ffffffd",
  "ffffbffffffdg22/7g23/7g17/effffffeg28/7g36/7g23/7g23/eg10/eg12/7g46/"]

/-- Packed bitset 4 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask4 : Nat := sunMask% [
  "g243/dg46/bg17/acg11/dg17/dg16/affffffdfffffdg41/dg47/dfffffdg46/bg18/dg16/acg10/bg17/",
  "bffffffcg23/dg41/dg53/dg40/bfffffbg17/bg29/bg35/bg54/dg29/dg11/eg11/dg40/bg23/bg65/bg5",
  "3/bg47/bg11/efffffbg29/bg96/dg46/bdg58/eg18/dg118/eg84/efffffdfffffdg10/eg35/bg17/bdg4",
  "1/eg77/dg17/dg35/dg41/eg52/bg24/effffefffffbg53/bg17/bg47/bg17/eg59/eeg10/eefffffeg191",
  "/eg28/eeg10/eeg22/eg77/edg29/dfffffdg137/dfffffdg59/cg35/dg82/beg10/bg35/bg29/bfffffbg",
  "35/ag47/bg12/eg17/eg52/bffffffefffffeg11/eg10/bg11/eg17/eg47/eg24/dfffffdffffefffffeg1",
  "1/eeg16/eeg40/beg16/eg41/eeg16/eeg40/edfffffeg44/"]

/-- Packed bitset 5 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask5 : Nat := sunMask% [
  "g243/dg65/eg29/dfffffcg14/7ffffffffdg41/dg47/dfffffdg14/bfffff7g35/3ffffffffdffffffff6",
  "fffffbffcfffffdg20/bffdfffffcg14/7ffffffffdg32/3ffffffffdg38/bfffffbffffffffdg176/7fff",
  "ffeffdffffffff7g14/dg17/eg11/dffffffff7g194/dfffffcg17/eg11/cg26/bg17/bg29/eg29/efffff",
  "bg26/dg47/dg56/bg23/bg17/bg11/bg23/bffffffffdg32/ag110/dg32/ag17/bg11/bfffffeffdffffff",
  "ffeg29/bg17/bg77/bg17/7fffffbfffffbg17/7g35/bg59/bg161/eg47/eg14/eg17/eg68/bffffffffdg",
  "38/bg17/bg11/bg11/bg29/bffeg29/eg11/eg44/ag35/eg20/dfffffdg14/bfffffbffdfffffdg134/bff",
  "dfffffdff6g29/bg17/effffffffcg14/7fffffefffffbffffffffdffbg80/eg20/bg17/bg131/3fffff7g",
  "20/eg14/7g44/efffffefffffdfffffeffbfffff3g11/7fffff7g35/6g11/6fffffbffffffffdffffffff7",
  "g11/bffdfffffdffffffff7g11/7g77/7fffffbg56/eg32/effffffffdfffffcg23/dg20/"]

/-- Packed bitset 6 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask6 : Nat := sunMask% [
  "g253/5g11/7fffffdg18/bffff6g11/dag10/dbfffffbg29/ag155/bg35/eg11/bg35/ag149/bffff7g18/",
  "bg29/bg35/bg71/bg17/ag23/efffffag16/5g12/bffff7g18/bg28/dg29/dffffffbg16/7g35/ebffff7g",
  "30/bg16/7ffffffefffffbffffdg11/dg29/dg23/dg18/bffffcg29/dg11/dg29/cfffffebffffeg35/dg1",
  "7/dg11/dg41/dg11/eg23/dg29/eg11/dg107/dg42/bg17/bg40/dg228/bg106/dfffff7fffffdg23/7fff",
  "ffdg23/deg16/dg11/dg30/eg11/eg196/eg11/eg30/eg23/eg77/eg22/dg17/dg23/dg36/bg40/dg17/dg",
  "173/cfffffeg18/bg10/dbfffffbg22/dffffffbg16/dg12/bffffdbg10/6g11/eg12/affff7fffffdg11/",
  "dg17/effffffbg28/7g17/7fffff6fffff6g11/dfffff7fffffdbfffffbg16/7g12/bg11/effff7g11/7ff",
  "fff5g42/efffffbg10/dg11/5ffffffefffffeg11/eg46/eg12/bg11/bfffffag58/7g47/7g35/dg10/"]

/-- Packed bitset 7 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask7 : Nat := sunMask% [
  "g245/dff2e6g15/7g18/aecffffffffaffcfff6ffff8a6effffffff9g12/efffff3ffff8ffcffffffffaaf",
  "ffffdfdffdceg47/74fff777ffffffffdffdg21/dffffdcf4fffffffffeeg10/7ffffcfaeffffffffe4f6f",
  "fffbg21/6ffffffcafffc8e6ffffffff5g18/9ffffccffffeffffff8ag11/6fffff2g29/74g10/6fffff26",
  "ffff66ffffeeg10/eeg56/abfeffbfbg21/7f77ffff27g14/bffffffbbg15/effeffffffffab2fffffffff",
  "dcg37/cff55ffff7ff4fff4f6fffff7fffffcffdff7fffffefffefffff7f7ffd4f4fffffffffcg18/27g11",
  "/6g17/4g10/64fffff6ffff66ffffeeg10/eeg46/afffffffffabg22/33ffff2f6ffff72fffff7fffffeff",
  "f7f7fffffag10/b7fffafffffefffff2b2fffffffff9fefffffafffffffffbfffffffbg21/bfeeffffffff",
  "dfeefffffeg10/ag11/bg17/afffffffff007fff5ff7ffffffff00f6g16/76ff9bffff2f77g20/5f7ffffe",
  "fffffbg10/b6f6ffeg14/dfffdg17/9feg17/cg15/deefffbeefffffcfffffdffffeg18/cg20/0f6fff0f2",
  "7g14/bg12/577ffffffff2f66ffffffffcf6eg16/bffffefffff5f7ff84f6ffffffff2e6fffffffff006ff",
  "fff67ffffffff00f7g15/37fffd9g11/477ffffffffeg18/efffff3f7ffffffffdfffff6d6ffffdfffff77",
  "g34/df7fff5ffffff77fffffffffdf7g10/77g15/5f7fff5f7g10/7ffffdg10/3f77fffffffff0f6g15/07",
  "4g15/466fffae6fffffdff3f7g21/e4f6ffefffff286g15/bf7fffffffff7ff7ffbg17/3g13/77ffbf7fff",
  "ffffff3f7g17/77fffff7ffffffff3f7ffffffdffc56fffdf6eg27/57g11/7dfff66eg11/dfffffffffeff",
  "fffefffff77fffe5fdfffffffffd7fffffffffaaffffbfbeffffffffbafeffbfbg10/dfdffb9ffffffefff",
  "fcaeg22/bffffag10/effcfffffffffdg16/3ff7ffffffff3af6ffffbg10/be6ffffffff6fe6ffffb7ffff",
  "ffffefffff7ff7ffffbg15/bff7ffefffff3ebffffdg10/6f76ffffffff67f6g15/d6fff7fffffff6fffff",
  "ffffed6fffefecff7f75g15/dffffedfcffffffff7d7ffffdfdffcdefffbfbfffffffffccg17/dedff9dff",
  "ffafecfffffeg11/dg26/bfffffcffffffeaffffdfdfff86ffffff6fffffffffef6g15/864fff9g11/c26f",
  "ffc76fffffcfffff5ffffbefffffffff9bffffdg11/e6fffffffff766fffbff6g14/bg12/667fff7g13/6f",
  "fbef6ffffffffbffffffeaefffffffff737ffb7f7ffffffffbeafffffffffef6fff8f26ffffffff8ff6ffb",
  "fbg11/6fff9fffffaf64ffffffffaf67ffffedff9ffdffffag11/3fffeff6ffffffffbg11/766g16/3ffff",
  "ffbg10/377fff3ffff7f6ffffefeffff66ffffeeff7ffffffaaffffafffff337fff7f6fffffffffaffffff",
  "fdff5fffff5f77ffffffff67f6g20/5fffffefeffff7f6ffff66ffcffcff5f75ffffeefffffffff7ffffcf",
  "ffffcfffff7f6g27/eefeffbg18/bfffffffeffffbfffaa6fffffffff7ffffffaeefffafffff33g16/e2ff",
  "ffdffffeeeg39/dffffffffdffffefffccf6ffcfeeff5ff5g15/7ffffeff4ffcfffffffff"]

/-- Packed bitset 8 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask8 : Nat := sunMask% [
  "g248/2g59/aag10/dg42/dfffffdg64/dg24/dfffffdg41/4g40/ccg29/bg166/bfffffbg47/bffffffbg2",
  "8/bg54/5g41/eg11/4g184/3g59/efffff2g11/dg17/bg101/aag16/e8g22/bbg58/eg18/dg17/bg100/cf",
  "ffff4g78/efffffdfffffdg10/6g11/8eg16/ccg22/ddg41/eg29/dfffff7g59/dg35/dg41/ag17/2g34/b",
  "g24/6ffffefffffbg29/7fffffbg35/bg47/bg17/dg72/efffffeg191/bg28/eg35/eg23/eg35/7g17/edg",
  "29/dfffffdg10/7g126/dfffffcg17/eg23/dg17/cg29/dg65/efffff7g16/beg10/bg24/7g10/bg11/eg1",
  "7/afffffbg17/bg17/ag11/bg47/7eg17/3g17/3fffff3g35/afffffafffffbg28/5fffff5g11/e7g22/5g",
  "23/cfffffdg29/cg35/eeffffbg35/bg54/dffffeeg59/dg50/"]

/-- Packed bitset 9 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask9 : Nat := sunMask% [
  "g248/beg35/aeeg15/7ffffaaeeg21/eg10/affefffffffffeg11/eeg47/74fff777g11/dg27/efcg10/eg",
  "15/cfeeffffffffedg28/7g11/cceeg32/efffffeffffffceg11/6fffff2g29/7g11/6fffff66ffffeeg16",
  "/eeg56/effeg26/7f77ffff27g22/bg18/effffffffefag138/7g11/6g17/4g10/66fffff6ffffeeffffee",
  "g170/bfffffffafffffffffbfffffffbg21/bfeeg10/eefffffeg10/bg29/bfffffffff00ffff7ff7fffff",
  "fff00f6g17/6ff9bffff2g23/5g12/bg10/befeffeg14/dfffdg17/dg19/cg15/deeffffeefffffdg10/eg",
  "18/dg20/cf6fff4f67g27/577g45/efffff5ffffd5g10/6eefffffffff006fffff6fffffffff00g17/77ff",
  "fd9g11/4g29/efffff3g10/dfffffedeg135/3f77fffffffffaf6g15/276g32/3g23/e6feffefffff3bg13",
  "2/6g47/7fffff7g28/effffff7ffffdg11/dg151/6g29/7fffff7g17/7g20/bfffffefffffbffffffdg13/",
  "effffffff67f6g20/7g17/edfffffffcff7ff7g15/dffffeffcffffffff7g126/dfdfffa6g16/efeg15/96",
  "ffffbg12/2efffffeg16/befffffffff9bg17/efffffffff766g21/bg13/effff7g16/beg10/bfffffffag",
  "10/77ffff7g11/eafffffffffefefff9ff6ffffffffcff6ffbfbg15/dfffffffe4g10/efffffedff9ffdg2",
  "3/eg278/eefeg58/effffefffff77g16/eefffffffffeeeg66/eff7ff7g20/effeffefffffffff"]

/-- Packed bitset 10 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask10 : Nat := sunMask% [
  "g248/6eg46/eg11/eeg29/bg17/eg148/eg29/6g11/ccg29/dfffffeg11/cg239/bg11/cg41/5g41/eg11/",
  "5g11/cg148/ebg23/bffffeg42/bg10/efffffebg130/62ffff7g11/60g23/bffff6g23/7ffffffefffffb",
  "g16/eg18/dg17/bg100/6fffff4g41/7g36/efffff5fffffdg10/6eg10/e8g16/eag17/bfffff9g22/eg41",
  "/edg149/ag17/3g23/eg10/7g24/6ffffefffff6eg28/7g23/7g29/7g53/dg72/efffffeg11/dg11/dg29/",
  "ag23/9g41/bg23/dg47/bg34/7g29/eg12/dg10/6g35/7g17/edg10/7g18/dfffffdg10/7g126/dfffffeg",
  "17/eg41/cg29/dfffffdg65/7g17/eg17/eg11/7fffff7g11/eg10/eg17/eg359/eeg23/bg28/7g18/7g17",
  "/efffffdffffeg59/ddffffcfffff5g18/7g10/dfffffffff"]

/-- Packed bitset 11 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask11 : Nat := sunMask% [
  "g249/eg53/6ffffaag10/bg23/ag11/eg107/dg41/e6g35/effffeeg10/dg23/eg263/deg40/dg12/eg16/",
  "dg12/eg10/deg160/ag23/3g53/afffffefffff3g11/dg17/bg101/ceffffdg11/8eg22/9g36/eg16/beg1",
  "42/cfffff5g53/eg24/efffff7ffffe6g10/6g11/06g16/46g17/7ffffdg12/6g10/eg18/efffff7g10/dg",
  "18/7g41/7g47/7g47/6g17/2g17/7g16/3g23/e6ffffefffffbg137/dg78/efffff7g185/bg28/eg29/bff",
  "fffefffffbg53/7g17/efffffefffff7g23/eg11/7g11/cg41/9g53/bfffffdg18/eg17/eg124/bg12/6ff",
  "fff7g16/beg10/bg18/7fffff7g10/bg11/eg17/efffffbg35/ag11/bg35/bg270/effffbg35/bbg10/7ff",
  "ffffafffffbfffff3g28/eeg40/dg29/7g18/7ffffeg15/"]

/-- Packed bitset 12 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask12 : Nat := sunMask% [
  "g243/4ffff26g16/7g23/3fffffag11/a8g17/bg10/31fffff4g11/8ff7ff5ffefedg41/dffff7g18/dg23",
  "/dfffffdffffffffefefffafffffbg25/bfffffffffbff3g10/7fffffffffbfa8fffffdg11/bffffffffbf",
  "31fffffcg11/8ff2fffff2ff1ffff6fffffffff6ff7g17/3ffeff9ffff7g11/a9g14/3fffffaffbffbffbf",
  "ffff5ff6fffff6f3ffffff7g23/7g59/bg29/bfffff5fffffcg32/7fffff6ff5g23/cffffffff7ffffffff",
  "efffff7fffff5ffefffff7ffcg134/2f6fffffffffefeag14/7f6fffef39ffff2fffffffff7fb9fffffcg1",
  "4/affaff3f35fffffcff3fefff3f28ffffffffafbfffag11/efbfffbg25/bg33/efffffbg29/bf22ffff7g",
  "11/62g23/9ffff2g33/bffbg14/af6fffffffffeffeffaffcffbg11/effaffbg11/bg23/bffffffffdg11/",
  "eg17/effag11/eff6ffff6fffef6g29/73g10/2g27/bfffffaffaffff75fffffdffafffffbf2affffffffa",
  "facffag13/aeffbfbfffffffffbffeffffbdg22/eg15/effeg14/bfffffefeffffff5fffff7ff7g32/7g20",
  "/bffdfffffdffffffff7fffffbfffff3ff7fffff5ffffffff7ffdg28/3affbg14/3g20/bffag20/ag14/6f",
  "fffefffefaeg28/7g17/7fffff3fffff3g11/bg29/7g11/7fffffbfffffffffefffffeg31/eg29/ecg11/e",
  "fffffeg11/cffefefffefecfffffdffbfbg17/bbg14/bfffffffb9g35/bffbfffffffbfffffffffbffffff",
  "ffdffag31/bfffffffffbffag10/ag17/eeg11/ag20/efefffbg11/6f67ff6f6g27/7f6fff6f7g15/7fedf",
  "ffffdg23/dfffffdffffffff7f7g123/affcffaffeff6g11/effeg14/bfffffeffdg17/cg14/7fffffefff",
  "ffbffdfffffdff2fffff6ffeg14/6g32/bff6ff1g14/7facg14/bffaffbfffffff35fffff4ff3fffffefaa",
  "g10/6g17/2fffffbg11/6g23/ag41/7fffffffff3ff5ff3f76g14/7ff2g14/3f73fffff1ffff7g30/affff",
  "faffff77fffffcff3f7fff3f7ag10/6fffff7g11/6eg28/eg17/ecg17/effff7dg10/6fffff6effafffff2",
  "f66g14/efaeffbfbg15/6f3g17/aeg14/3fffffbfffff3ff7g14/2ffeffaff5ffafabg14/6f63ffbg35/7f",
  "f9ffffedffffffff3g11/7f77g10/7fffffffff"]

/-- Packed bitset 13 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask13 : Nat := sunMask% [
  "g243/5g65/cg29/5fffff4g11/eff7ff7ffeffdg41/dg23/dg23/dfffffdg20/bg35/bff7g20/bffcfffff",
  "dg20/bff5fffffcg11/eff3ffffffffdg38/effdg38/afffffbffffffffdffffffff7ffffffff7g23/7g95",
  "/dg44/eff5g23/cg17/efffff7fffffdffefffff7ffeg191/dfffffcg17/eg11/cg11/effffffffafffffb",
  "g77/eg80/dg77/dffbg53/bffffffffdg56/eg77/affefffffdg17/effffffffbfffffbg173/bg23/bffff",
  "fbg50/eg38/bffeg20/ag14/eg11/eg128/efffffeg62/eg11/efffffeg14/eg17/bg35/bg47/bg17/bg11",
  "/bg41/bffeg29/eg11/eg20/eg23/eg35/eg20/dfffffdg23/dfffffdg134/bffdffaffeff6g29/bfffffe",
  "ffdg17/cg14/7fffffefffffbffdfffffdff3ffffffffeg71/eg20/bg17/bffffffffeg122/3ff5ff3ffeg",
  "17/6g17/7fffff5g35/efffffeg11/eff3fffff7g80/dg23/dg26/3g77/7fffffbfffff7g17/3ffffffff5",
  "ffeg20/7g41/dfffffdg23/7g20/"]

/-- Packed bitset 14 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask14 : Nat := sunMask% [
  "g243/efffff6g77/bg11/bfffff6g11/ag191/cg29/dfffffcg11/cg149/7g59/bg35/dg47/5g23/dg17/e",
  "fffff7fffff5g11/cg149/bg23/9g17/dfffffdg17/bfffff5fffffdg11/dg131/3g17/3g23/bg41/bg35/",
  "dg17/bg47/dg47/eg89/efffff5fffffdg11/eg11/cg17/eg17/efffffdg215/ag17/bg23/ag35/6g11/eg",
  "197/eg11/efffffeg11/cg11/dg29/bg137/ag143/dfffffdg23/dfffffdg137/cfffffeg17/eg23/dg17/",
  "cg29/dfffffdg11/eg53/7g17/eg17/eg11/7fffff7g11/eg125/dfffff6g17/2g23/1g35/efffffafffff",
  "7fffffcg11/ag221/7g23/dg65/dfffffdg23/7g20/"]

/-- Packed bitset 15 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask15 : Nat := sunMask% [
  "g345/6g11/eff7fffffeg119/bg35/bg23/bffcg29/5fffffcg11/cffffffff2ffdg14/6ff7g20/effdg38",
  "/ag14/5ffffffff7g173/6ff5g23/cg17/efffff7fffffdffefffff7ffdg134/3g14/eg47/eg14/bffeg11",
  "/effbffffffffeffffffffafffffbg77/eg56/7g23/dg74/bffdffbg53/bffffffffdg44/eg11/eg77/aff",
  "efffff5ffffffffbg17/bfffffbg293/bffeg20/bg14/eg11/eg128/efffffeg62/cg11/efffffeg11/cff",
  "effffffffcg92/bg17/bg11/ag41/bffeg62/efffffbg17/eg35/eg20/dfffffdg23/dfffffdg134/affff",
  "fafffff6g11/effeg14/bfffffeffdg17/cg14/7fffffeffffffffdfffffdff2fffff7ffeg53/dg17/cg17",
  "/effbffffffffdfffffdffbffffffffeg122/7fffffbg17/7ff6g23/5g35/efffffeg11/cffbfffff7ffeg",
  "122/bg89/bg23/3g32/7g41/dfffffdg23/7g20/"]

/-- Packed bitset 16 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask16 : Nat := sunMask% [
  "g248/aeg58/aag17/bg10/bbg17/afffffdfffffdg41/dg23/dg23/dfffffdg46/bg12/3g22/acg28/b9ff",
  "fffcg11/8g209/bg29/bfffffdg47/5g23/dg17/eg11/dg11/cg172/bg47/bg11/efffffag11/bg17/bg10",
  "1/abg16/ebg23/9g58/eg18/dg17/bg47/dg52/efffffeg78/efffffdfffffdg10/eeg10/aeg22/bg17/bd",
  "g71/dg65/dfffffdg29/5g11/dg29/ag41/ag35/effffefffffaeg52/bg17/bg47/bg78/eg11/efffffeg2",
  "3/dg28/bbg23/9g46/bg18/dg34/bg12/ag28/eeg34/eg23/eg53/edfffffdg23/dfffffdg137/dfffffeg",
  "17/eg23/dg17/cg29/dfffffdg11/eg70/beg46/beg28/bg41/ag60/eg17/2g17/7fffff3g35/afffffag1",
  "1/eg11/ag10/eg17/eg47/edg23/dg10/efffffeg29/eeg40/aeg47/efffffdffffeg60/dfffffdg44/"]

/-- Packed bitset 17 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask17 : Nat := sunMask% [
  "g243/dfffffffffd5g10/dfffffcg31/7fffd8cffffdffffd15ffffbg17/8g11/ag11/7g23/7g41/dg29/d",
  "g24/7g16/64ffff2g18/5g11/cffff8cffffdfffff15g22/8g11/2g148/ebefff73g17/bg12/7g16/bffff",
  "fbg16/efeg10/bg10/ecefff7f6g27/4f6fffe95g11/4fff79dfffffffff535ffffaffff5fefffffffff58",
  "4fffccfffffag10/67fffff5g10/41ffff4g13/6fffe9g12/7ffff9cfff5fffffddg10/6g11/6f5fffcdff",
  "fff3g16/7g12/afffff3g16/63g22/7ffffff7fffffaffffeg11/7afffffefffff3ffffdfffffecffffdg1",
  "1/caffffeeg10/dg23/dffffffeg11/bffffcg24/effffdfdffffecfffdeg10/cacg15/cffffffbdg35/ef",
  "ffdg11/efefffeeg10/dfffffefdg15/cfdg15/cg19/dg15/dg29/eg11/dffffffc5ffff5g52/dcg24/eff",
  "fffffffeecfffcffffff6g11/46g15/d44g17/7ffff9g12/4g27/cf6g15/ddg18/7fffff7g35/5g11/5fff",
  "ffdg11/7g11/7g11/dg28/57g11/6fffe6g10/ef6g17/4fffffffffdffffff37fffffffffcg11/dc4fffcc",
  "fffffbg17/7g11/7fffff3g10/7g23/dbffff7fffff57fffffbg16/7bffffdffffff3ffffffdfffffffffd",
  "cg16/cg31/cg10/cg11/eefffefefffffffffdg151/efffffffffeg17/eg30/eg11/aefffefefffffffffe",
  "aeffffefffffag17/dg28/6fffff61g16/7acfffdcfffff35fffffffff5g11/eccfffdffffff2g11/ddfff",
  "dg11/dfdffffbg17/9dg22/dffffffdfffffffffdg12/bffffdg13/dfffff4fffff6g11/6g41/cg23/7g39",
  "/7f6fffffffff676g15/6f6fff6f7g15/7beg10/bfffffbg16/7f7g10/bg10/eeffffdg11/ceffffcag10/",
  "6fffffebg17/affff7fffffdbg10/4g11/6effffeffffffbg11/e6g17/6g17/7g17/eg16/b7ffffaefffff",
  "6g10/e6ffffeg16/74ffff557fffffffff567fff53g17/1g12/7g10/cfffff77fffffffff5f7fffffffff5",
  "c7ffffcfffffaffffdfffff656g15/cdcfffc3g34/79ffff5fffff777ffffbefffff7g27/dfdfffeecg15/",
  "466fffcg17/6f5g16/ecfff5fffff57g22/4effffdg10/"]

/-- Packed bitset 18 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask18 : Nat := sunMask% [
  "g253/d7g10/dg41/dag10/d3fffffbg17/eg11/ag11/7g23/7g119/3g35/ag11/3g23/eg11/2g148/ebfff",
  "f77g17/bg29/bfffffbg29/bg71/bg17/ag17/efffffefffffag29/bffff5g17/ebg28/dg23/7fffffcfff",
  "fffbg35/bg16/e3g29/7fffffaffffeg11/7efffffefffffbg29/bg16/dg23/dg18/bg58/dg17/dg101/cg",
  "17/dg65/eg18/eg58/deg35/effffcffffffeg53/bg232/eg36/bg23/effffceg76/dg11/dg29/dg23/deg",
  "16/dg42/eg11/effffeg173/eg17/eg30/eg11/effffeg18/eg77/eg22/dg12/effffdg23/dg11/dg65/dg",
  "17/dg173/efffffeg18/bg11/bfffffbg29/bg16/dg11/ceffffdbg10/6fffffebg17/affff7fffffdbg10",
  "/5g12/effffeffffffbg83/bfffffbg41/6fffff7g10/5effff53g17/3g23/eg16/5g11/7ffffffefffffe",
  "g11/7g16/effffff3g35/bg11/7fffffbg58/5g47/7fffff7g23/5fffffdg10/"]

/-- Packed bitset 19 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask19 : Nat := sunMask% [
  "g308/ag11/bg23/ag11/ag11/7g65/dg71/6fffffeg41/dfffffdg23/cg11/6g251/dg41/9g17/bg11/3ff",
  "fffbg17/bfffffdfffffbg155/bg17/3g29/7fffffbg17/afffffefffff3g11/dg17/bg59/bg41/efffffe",
  "g11/ag23/bg197/cfffffdg53/cg35/eg11/6g11/5g17/5g23/dg59/dg161/eg47/3g23/efffffefffffbg",
  "137/cg299/eg11/eg17/bfffffefffffag53/7g17/efffffefffff7g23/eg11/7g11/dg299/bg11/bfffff",
  "bg29/bg11/eg17/efffffag17/bg17/ag11/bg23/eg11/bg131/4g17/6fffffbg17/1g23/efffff7g23/cf",
  "ffffcfffffag35/bg35/bg11/7fffffbg113/7g39/"]

/-- Packed bitset 20 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask20 : Nat := sunMask% [
  "g243/dg10/5g53/acg10/9dg22/8g11/ag77/dg29/dg41/ecg40/ccffffdfffffddg22/cg161/bfffffbg1",
  "7/bg29/bfffffbg29/bg54/dg29/dg11/eg11/cg166/bg17/3g35/bg17/afffffefffffbg11/dg17/bg59/",
  "bg36/dg22/ecg22/bdg77/dg17/dg100/cg59/cg24/eg10/ecg10/eg11/deg16/dcg22/9g42/eg77/dg17/",
  "dg35/dg41/eg17/eg34/bg23/eeffffefffffbg35/bg35/bg17/bg17/bg11/3ffffffdg10/cg71/eefffff",
  "eg220/eg11/eg17/bfffffeg77/edg34/edg22/ddg40/9g30/dg22/bg24/dg59/cg95/eg22/beg10/bffff",
  "fbg29/bg11/eg17/efffffbg17/bg17/ag11/bg23/eg11/bg12/eg17/eg52/bfffffbefffffeg11/eg22/4",
  "fffff7g11/eg23/5g23/cg29/cfffffcfffffeg30/effffbg35/bg17/bg41/eeg58/ecg34/eg15/"]

/-- Packed bitset 21 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask21 : Nat := sunMask% [
  "g253/dg11/dg41/dag11/3g23/ag11/ag227/eg11/6g148/efffff7g96/eg34/5g42/effffdg12/effffde",
  "fffffeg10/67g16/4bg22/ebg52/7fffffcffffff3g52/63g29/7fffffaffffeg11/7bfffffefffffbg28/",
  "dbg16/dg23/dg18/bg58/dg17/dg101/cg17/dg65/eg77/deg35/effffdffffffeg11/7g41/bg220/eg11/",
  "eg36/3g10/dg17/ceg142/deg16/cg59/eg11/dg161/eg17/eg30/eg11/affffeg12/afffffefffffag53/",
  "bg17/afffffefffffbg10/dg12/effffdffffffbg94/dg17/dg173/efffffeg18/bg11/bfffffbg29/bg10",
  "/eeffffdg11/cfffffcg11/6fffffebg17/affff7ffffffbg10/4g11/7effffeffffffbg130/76g16/dfff",
  "ff7g18/3g23/eg16/dg11/7efffffefffffag11/7g59/bg11/7fffffbg64/dg71/5fffffdg10/"]

/-- Packed bitset 22 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask22 : Nat := sunMask% [
  "9cce8a80800b5c4546g13/3f22fffffff911353000012ccffce88fcfag12/4a1f07bbfbfba2227ec003f2f",
  "00f1f44f4670f54835f4ff4ffffff195153ffffff0808d0a9eac8ffffffa3326200004188afcfaaffeafff",
  "fffdddfdf0a504fffffff222f76c2f170f023584c44e70ff0f136262faabaff3a2affffffff237b2f2f222",
  "fffffffabaaef66666fffffffaafeaff226ffeeefef2e326fbbfbbf222a7fa3233ffa2f2f77777f2f36ffb",
  "08402c5c446980002ffffff801802a32222ffffff991153800f0288afca98fc8a8100ffcfefce9911fffaf",
  "faaa2a2f680f132f0010ae666e78f998af444f454d7f4dcccfeffffffcccdff6564f4ffffffc5c4ff6666f",
  "6cceffcffffff4f64ffdddffd5c54f5eefefe7777f7e445f6f465ff44c4f7cff4f4f1f51742f01618f017f",
  "fffff00f81623f236ffffff83f05f00f096aafffeaafebe01ffffccffde0af017aafbbe26fa7680f13ff0f",
  "11ef4f47f0ff0965c4444088140991153ffffff3a2a620d2840ffffff89004008f04089afc888fcca1800f",
  "fcfffcc081f45fafeea6e667e9911fff899c84c4c6f0f10c0g120/544f65008f61580ff3ffffff420f611f",
  "3f71ffffff810f71000f69ccefedccffef10ffffccdfed081ff5aaffeb2f2ff7c00f71f00f6964cf670f1f",
  "e1g121/8fc8c88fc8c9afc8effffff89fc8fabfeaeffffff89fcccffffffaaffeeaafeae88fcfffcffecc8",
  "fc8fbfffbfffffff88fdfcf8fd8fccfeefffffff100f180088ff18f012ffffffa22a7201b410ffffffc544",
  "54988a9988aff888fc9f1000ffccfffc08101dabfaba2322f6931131f00118466477ffffffdcefec98aff8",
  "98afaaffffff88afa88fafa8ffffffc9afe8ffffffccefecccffee88affffdfffd88bfafafffaeaaeffe8a",
  "aff8g12/8fbff8544cf444cc4cfc4c46ffffff5d5f75557d75ffffffc54c44444c44ffffffccfcce666fff",
  "cccfec5d5d55eefeee77ee7fd75d7df44f4f446ce74f5cc4102d014cc4473a2223ffffff0088ff01f081ff",
  "ffff810f4189c89988aff988fc8f0100ffdccfcd591115aaffaf6226778001b1ffffff54446f0f108131f5",
  "1134f0003af002ffffff31f800g18/31f111b8ffc8affc8f20f0ffeeffff6cf545abfaaa22f276a0f130ff",
  "ffff6ff5676ff08433b737b3f3373aa222ffffff22aaa223a22fffffffafa26222a222aaafeaffffff66f6",
  "ffeeefee7bb3b7aafaae22a67eb3b333f2a32a77eef72ff2f2ffffff158f00g12/250f00153f11ffffffc5",
  "0f40151f11fcaff88dff8a040fffdccfcc0c1f05eefffff63f76a63f32f60f28444f67ffffff57ff55c6fc",
  "44g12/4efc4467fef7g12/cefccdffffffeefefe46feffcfffce4efc45ffffff66fe76c6ff74f6fd4f46ff",
  "e7ffffff9d9d1114880f1f9b33ffffff0c88080fa8f0ffffffc5ce448688f8ccefec8cfcaa0588ffcccfcc",
  "4cdc45aefafa37fb7784bb31f48918ffec671ff99176ef7fe2af22g12/6aaf2273ff33g12/eaafbaeeefef",
  "ffffff62efffffffff6aff27faffea62ff7ee2af32ffffff66ef676fbff276666677f7777ee66fffffff66",
  "6e6667f66effffffff777766e666eeffeeeffefe6666ffefefee6f7667eefeee666676e66f76f7676e66e6",
  "776f76e6f08c0fa088803aea22ffffff2188f0b9b911fffffff1d95568888fa8afccaafeae3088ffeccfcf",
  "28dd15aafaaaffae76a2ab32f19f1975df772f9881f40428f99139f8102bfffffff80cfaf12028fffffff1",
  "006bf00f28f8ffeff8ffaaf01ffffccfeef8102dfafaaaff267ef0f138f001aff4446fff99a8766fe666e6",
  "66ff7777ffffff777f77676666ffffffe76ef6666e66feefefeeffee6666ffeeefee6ef667fefeee666e77",
  "f66776f6676e6666677f76e61f04848fa0cf1f00d6ffffff9f19952f2084ffffff8f01d40ff0848fffcc8f",
  "fffe0ff1ffcfcfcc0f1f85affaee2f22f68f01b4ff998cff64e70f10fc11040001c004190006ffffff0909",
  "10g12/85f040f13111fdefcc99fc8a1100ffcfcfcc09f40fbbfaaaabaafec30138f5454d4564670ff284ff",
  "ffff909001380f02ffffff100a20112000ffffff9100601f151199afc8bffeaa1100ffddcfcc5a1085fafa",
  "aa322676902ff0f04f28dcccef3f32b2f4ef4464e4447cf446ffffff64ec4465e544ffffffe5e44464e4c4",
  "ecefccecfcde64effffdffdd6cf44deefeee77f77fe6e57ff5f75fffffffeff5c4363e2226ae223e2e22ff",
  "ffff262e222ffe22ffffffa72f62262e2aaeafebaefeaa26feffeeefee6e3ef7bfffbbffffffa62fb2fe3f",
  "2a777ff73f7ff3"]

/-- Packed bitset 23 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask23 : Nat := sunMask% [
  "988c8a0080025c4446g13/3f22fffffff911153000002ccefce88fcfag12/081f07bbfbbb2222768001f2f",
  "00f0f44f4670f10825f4ff4ffffff191153ffffff00084089a8c8ffffffa3226200004088afcfaafeeafff",
  "fffdddfdd08104fffffff222f7680f170f001484444670ff0f032262faaaaff3a22ffffffff222a2f2f222",
  "fffffffabaaef66666fffffffaafeaff222ffeeefef2a322fbbfbbf22227fa2233ff22f2f77777f2f32ff9",
  "00402c4c446980002ffffff800802a32222ffffff911153800f0288afca88fc8a8000ffcfcfce9911fffaf",
  "faaa222f680f132f0010ae666678f988af444f444c4f4dcccfeffffffccccff4564f4ffffffc544ff6666f",
  "6cceffcffffff4f44ffdddffd4c54f5eefefe7777f7c445f4f445ff4444f74ff4f4f1f51700f01618f016f",
  "fffff00f81623f236ffffff81f05f00f016aafffeaafebe00ffffccffde08f017aafabe22f27680f13ff0f",
  "11ef4f47f0ff0965c4444088040191153ffffff2a2a62092040ffffff89004008f04088afc888fcca0800f",
  "fcfffcc081f45fafaea6e66769911fff889c84c446f0f10c0g120/544f65008f61180ff3ffffff000f611f",
  "3f71ffffff810f61000f61ccefedccffef00ffffcccfed081ff5aaffeb2f2ff7800f71f00f69444f670f1f",
  "e1g121/8fc8c88fc8c98fc8effffff88fc8fabfeaeffffff89fcccffffffaaffeeaafeae88fcfffcffcc88",
  "fc8dbbffbfffffff88fdfcf8fd8fccfcefffffff100f100080ff18f012ffffff222a32012010ffffffc544",
  "5488889888afd888fc9f0000ffccfffc081015aafaba222276911131f00118444477ffffffdcefec88aff8",
  "98afaaffffff88afa88fafa8ffffff89afe8ffffffccefecccffee88afffddfffd88bfafafffaaaaaffe88",
  "afb8g12/8fbff8544cf444cc44fc4c46ffffff555d55557d55ffffffc54c44444c44ffffffccfcce666eff",
  "cccfcc5d5d55eefeee666e7fd55d75f44d4f444c674f5cc410040144c4453a2223ffffff0008ff01f001ff",
  "ffff810f4188888988aff988fc8f0000ffcccfcd191115aaffaf222277800131ffffff4444670f108131f5",
  "1120f00038f002ffffff20f800g18/31f111a8ffc8affc8f20f0ffeeffef6cf445aafaaa22f276a0f130ff",
  "ffff6ff4672ff08033b73333b3333aa222ffffff22aa2223a22fffffffafa26222a222aaafeaffffff66e6",
  "ffeeefee3bb337aafaaa22a276b3b333f2a32a66e6f72fb2f2ffffff048f00g12/040f00153f11ffffff85",
  "0f40151f11fcaff88cff8a040fffcccfcc0c1f05eefffef62f76a62f32f40f08444f67ffffff57fd5546fc",
  "44g12/46fc4467fef6g12/cefcccffffffeefeee46fcffceffcc4efc45ffffff66fe76c6fd74f6fd4f46ff",
  "67ffffff159d1104880f1d9913ffffff0488000fa8f0ffffffc5cc440488f0ccefcc8cfc8a0488ffcccfcc",
  "4cdc45aefafa37bb77848930f48908ffcc671ff99176ef6f62af22g12/62af2273bf33g12/eaafaaeeefee",
  "ffffff62afffffffff6abf27eaffaa62ff76e2af32ffffff66ef676fbff276666677f7777e666fffffff66",
  "6e6667f666fffffff77777666666eeefeeeefeee6666ffeeefee6e7667eefeee666676e66776f6676e6666",
  "676f76e6f08c0f2088003aaa22ffffff2088f031b911ffffffb1995120880fa8afc8aafeaa2088ffeccfcf",
  "289805aafaaaffaa76a2ab32f19f1975dd772f9880f00428f19139f8002afffffff008f8f12028fffffff1",
  "0068f00f28f8ffeff8ffaaf00ffffccfecf8102dfafaaaff227ef0f138f0012ff4446fff98a8766f6666e6",
  "667f7777ffffff777f77676666ffffffe766f6666666eeefefeefeee6666ffeeefee6e7667eefeee666676",
  "e66776f6676e6666676f76e61f04840f808f1f0086ffffff1f19950f2084ffffff8f00c40ff0848fffcc8f",
  "fffe0ff0ffcfcfcc0f1f85affaae2f22f68f01b4ff898cff44e70f10f4110400018000190002ffffff0108",
  "00g12/81f040f11111fdefcc89fc8a0100ffcdcfcc09f00fabfaaaabaafe810130f5454c4544670ff080ff",
  "ffff108000180f02ffffff100800112000ffffff9100401f111198afc8bffeaa1000ffdccfcc181005bafa",
  "aa322276900ff0f00f08dcccef3f32a274ef4464e4447ce446ffffff64ec4465e444ffffffe5e44464e444",
  "ecefccecfcce64effffdffdd6cf445eefeee77f77fe4e57ff5f55fffffff6ff4c4362e2226ae223e2e22ff",
  "ffff262e2227fe22ffffffa72e62262e22aeafeaaefeaa26feffeeefee2e3ef7bfffbbffffffa62f32f62f",
  "2a777ff73f3ff3"]

/-- Packed bitset 24 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask24 : Nat := sunMask% [
  "ffffbfdf9fbf7f7f7g14/bg10/d3ff7f535fffdfffffdg18/b1f3ffbfffff3ff7fdf1ffff31f7f57ffff5f",
  "5fbfdg11/5bfff7fffffffbf9fdfffffdfffffff7f7f753f3fffbfffffbg10/dffffffbf1ffffffff73fff",
  "fdff1f5f3f3fd5ffff75ff1f7ffffffffbbff7b3g10/bfbbg14/bfbff7777g15/337g10/b37fffffff73fb",
  "ffffbbbfff3f7f777f7f7f77fffffdffdffdg18/7g19/dg11/dfffffdff5ffdg20/7f7dff577fff57fffff",
  "ffdffdffffffffdfdffddfdg11/ddg14/d7f5ff7777g14/5f75g10/ddfdffffff77f7f7ff5df7f777ff57d",
  "ffffff5f7ffffbf5fff37dbff37fffffff3ff37fbffbffffffff3ff7f53fffffbffffffffbffbg11/bff37",
  "fbffbf7fff77fffffff3ffffffff7f5ffff7g11/7g13/bbfffffbg16/bfffffbg11/b3g10/b3f77fbg17/b",
  "bfffff7f7fff3ff7g120/dffffd5fff755ffff7fffffff3ff75fffffdffffffdbff7553fffffffffddffff",
  "fdfffffdffffdg17/7dfff75f3ff7ff7ff775g131/dffdbfdfffbffffffffbfdbffbffbffffffffbfdfdff",
  "fffffbfffffbffffdg10/dfbfdbfffffbfffffffdffdfdffffffdg17/5f99ff5bfff7fffffff33bf7dbg10",
  "/d7ff77df9bfffbbfffdbffffdb99g10/557ffffbff73f3f7fffffff3337f577f77ffffffdffffddfbffdd",
  "fbfbffffffffbbffdg13/bfffdffffffdfffffdffffffbfffffffffdfbbfbfffffbffbffffdfbffdg21/df",
  "d5fdf7dff5f77ffffffff7f77dffffdffffffdffd75dffdffffffffdffdff7f7fffdfdffdg12/7fff7fdf5",
  "d7dff5f7f5ffff75f5fffdbffff5fd57f7bff77fffffff399g14/d3ff7ffbd9ffdbffffdffdffdb99ffffd",
  "g15/73f777ff33f7ffffff575f7f5f55f7g121/bffbffff777fbbf37fffffff3fbb7ffbfbg10/377fbbfff",
  "fbbg10/7f7fffffffffbb3b7fbfbbff3ff7ffffffff3f3fff7fff7fff3f7g120/dffffddffd75g15/d75g1",
  "8/dffdg14/5fffffdffffffffdf7g16/75f7ff7g13/dffdfdffffff5fbff7ffffffffbffddfbffdffffffd",
  "ffff5dfb9ffdfffffdfffffdfbbg11/df5ffffff7ffbf7dfffffffb9fdffffff5ffdf7ffffffffbf37g13/",
  "bbf37fbffbg14/bbg16/3g14/37fbg12/bf7g13/7ffff7g16/7g28/77777f7g14/7777g10/777fffffff77",
  "f777fffffff7777ff7ff777f7ff7fbfdbffffdbffbff3g14/bbfbffffffff3fd7ffb9dfffbfffffbfffffb",
  "ddfffffffffbg18/bf3ff3bf7ff7df7fff9dbffffdbdff913dff1f3g10/dg17/17fff1g13/bfff1fffffdf",
  "ffff11fdfffbbffff77ffff9bdff9fffff5fffffddg16/7f77g29/7777g15/7777g20/7fff77ff77f7f7f7",
  "7f777f777f77f7ffffffffbfffff1ff7ffffffff19b5ffbfbdfffffffff1f5fff1fffffffdfffffffff1ff",
  "ffdffdff9fbdfffbfffff3ffff11bfffbbffff7ff7fff9g258/77g10/77g15/7777ff7g14/7g14/7ffffff",
  "ff7ff77ffff77fffff7g10/7f7g10/77ff7f77g28/77f77g16/7g12/7ff7g14/7fffff7f7ff77ff7fffff7"]

/-- Packed bitset 25 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask25 : Nat := sunMask% [
  "ffffffdfdg34/bffffdbdfffdg30/bg17/bdfffffffffdg17/dg12/bfbg20/dbfbfffffffffbg10/dg30/b",
  "g10/dffbg14/7f7g28/bfbff7ff7g15/b77g23/bfffffbbfffffffff7fff7f7fffffffffdg41/dg50/777f",
  "ff7g26/dfdg28/7f7fff77g15/df77g10/dffdfffffffff7fffffffff7f7ffffdg13/bf5fff7fdfff7ffff",
  "ffff3ff37fbffbffffffff3ff7fdbfffffbg11/bg20/bf7fff77fffffff3g10/5g30/bg23/bg30/7f77g32",
  "/7g123/dffffd5fff755ffff7fffffff3fff7fffffdfffffffbfff7dbg10/dfffffdg10/dg25/3fffff7ff",
  "775g150/bffbffbffbffffffffbg11/bfffffbg15/dffffbfffffbg12/dg24/5fdbff5ffff7fffffff37bf",
  "7fbg11/7ff77ffdbfffbffffdbg18/5f7fffffff77f3fffffffff3ffff777f77ffffffdffffddffffddg41",
  "/dfffffdg16/dffffbfffffbg12/dg26/df7fff5f77g12/dg15/77g20/7g25/7fffff7fffdffffffff7df7",
  "fffdfffff5fd77f7fff77fffffff3dbg15/3ff7fffdbffdbffffdg29/77f777fff3f7ffffff775fff5g126",
  "/bg14/77fffffffffbf7g15/377g21/7g13/7g10/7ffffffffbf7fffffff7fffbg122/dfffffdfff7g61/d",
  "g27/7g49/dffffdg12/dffbffdg11/dg16/dfffffffffbg20/dg30/bfff7fbg51/7fbg82/77g18/77g21/7",
  "f7f7fffffff7f7fff7ffff7f7ffffbffbg44/bdg10/bfffffbg32/bffbffffffdg13/bdfffb7dff7g30/b7",
  "fff7g13/bfff7g14/dffffbfffff7ffffbbdffffffff7g57/77g18/77g20/7g12/7f7ff7f7f7f7f7g17/df",
  "f7ffffffffdfb7ffffbdfffffffff7fffff7fffffffdfffffffff7fffffffdffdfbdfffffffff7ffffffbg",
  "12/7g274/7g19/7g41/7ff7fffff77g30/7g37/7g30/7ff7g25/77fffffffff"]

/-- Packed bitset 26 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask26 : Nat := sunMask% [
  "g14/7f7g33/7g29/7f7g82/7f7fff7g47/7f7g32/7g30/bfffff7g30/7g23/7fffff7g141/dg30/7ffff7g",
  "44/7fffff7g17/7g16/7g71/bffffff7g16/7ffffff7g287/7g29/dg17/7g10/7fffff7g264/7g28/77g45",
  "/7f7g158/5f77g28/77g52/7fff5f7fffffffffdg19/77g28/7g63/7f7g143/77g27/377g35/7g21/bg11/",
  "3f7g203/7g16/7g36/7g29/7g35/5g21/bg13/7g83/7g16/7g65/7ffff7g41/7f7ffffffff7f7g12/7g16/",
  "7g29/7g53/3fffff7fffffffffdg48/bg18/bg22/bbg10/bbg36/7g32/7g55/7fff7f7ffff7f7g14/dg44/",
  "dg14/dffdffdffdg369/7fffff7g100/7g29/7fffffffff"]

/-- Packed bitset 27 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask27 : Nat := sunMask% [
  "ffffbfdfffbg37/dfffffdg27/3g15/dg15/dfffbg18/7g29/77ffbg38/7ffffffff9f5g12/7ffbg47/bff",
  "7ff7g41/bfffffbbfffff7fff7g135/dffffdffdg30/7ffff7g42/7fffffdfffff7ffffdffffffdffffffb",
  "f5fff3fffff77g28/7f5g33/3fffffbf7fff7g19/5g251/5fff75fffff7g29/75g28/dg28/7fffff7f5g13",
  "1/dg94/dg24/5ffdfffffff7g28/77dg44/7g10/777f7f7g97/bg41/7dff5f77g12/dg15/77fffdg11/dg2",
  "6/7fffffff5d7dff5f7f7fffff5g15/7fffff77g28/7g51/7ff7ffffffff7f7g136/777ffff77g27/377g3",
  "5/7fffbffffff7g10/7g11/bg131/d7g61/dg27/7g49/dg17/dff9g31/dfffffffffbg11/dffffffffdffd",
  "g12/7g72/7g16/7g13/7g51/7f7g31/7f7fffffff7ff7g10/777fffffff7g129/bffff9bdffdg30/bg18/b",
  "g15/dffdfffbbg10/9bdffdfffffdffffffdg16/7f7g31/7g41/7fff7g10/77f7f7f7f7g19/dff7g27/7ff",
  "fff7fffffffdg14/dfffffdffdfffffffff7g23/dg332/7ff7fffff7g31/7g68/7ff7g14/7fffff7fffff7",
  "fffffffff"]

/-- Packed bitset 28 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask28 : Nat := sunMask% [
  "g16/7g29/7ff7dg29/9f3g20/7dffff7g35/bfffdfffffdg13/bg11/bg19/bg19/5fbfffdg26/7g10/bffb",
  "g16/bfffff7g28/bg12/bg10/bfffff7fffff7g137/dg34/77g29/dffdfffffffff7g16/dffffffff7g16/",
  "7ffffffff3ff37g16/7ff3g38/bffffff7fffffff3g15/7g257/7fffffff3fff5fffffdg10/77f3g27/dg2",
  "3/5f3fffff7fff7g203/dg59/7g11/7g16/77g33/77g10/7f7g49/bg56/bg51/5f77ffffffff7f77g16/77",
  "g26/dg25/7fffdffffffff7ff7g19/77fffffff3bg19/7ffbg41/7f7g16/7fffff77f7g121/bg14/77g10/",
  "b7g15/377ffbfffffbg23/b3b7fffffff7g11/3fffff7fffffff3f7g149/7g53/7g16/7ff7g162/bff7g53",
  "/7fbg79/7f7f7g41/7f7f7fffffff7fffff7fff7ff7ff7fbg47/b9g49/bffbbfffffdfffffbg17/7g30/b7",
  "fff7g13/bg22/bg11/bbfffbfffff7g26/7g31/7g49/7f7f7fffff77fffff77f7g14/dg11/9fbdfffffdff",
  "fffffffbg13/dg14/dffdff9fbdfffffffffbfffffbbfffbg12/bg270/7g52/7g11/7fffff77g16/7g82/7",
  "g28/77fffffffff"]

/-- Packed bitset 29 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask29 : Nat := sunMask% [
  "g14/777g27/77f7ff7777g63/7f7g14/777g27/77f7ff7777g50/7f7g15/7g11/7g30/bffff77g54/7ffff",
  "f7g141/dg18/7g11/7ffff77g43/7g23/7fff7f7fffffffff77g16/77g10/bfffff3g35/bbffffff7ffffb",
  "g11/7ffff3b7g242/7ff7ffffffffdg17/7f7fffffffff7ff7ff5g23/dffdfffffdg11/7ffffffff5f7dff",
  "ff7g262/777g15/77g12/7g45/7g160/7f77g14/7f7fffffffff7f77g29/dfffffdg20/7f7g12/7ff7ff7g",
  "10/7g27/7f77g62/7g12/7f7fffffffff7f7g33/377g33/bbg11/bg11/7ffffff7fff7f7fffffffff777g2",
  "7/777g40/bg11/bfffff7g10/7f7g32/7f7fffffffff7f7fff5f77g20/dffdfffffdg11/7g10/7g96/dg50",
  "/dff7g29/7ffdg23/dffdg26/dbg11/bf7g100/bg24/7g28/7fffffffff7f7fffff77g41/7ffffffff7g14",
  "/7g16/7g28/b7ffffbg35/bbg15/df7fffffffffdbg127/7fffffffff7f7g16/7g17/77g52/7fffff7ffff",
  "7g377/7f7g15/7g59/7g28/7g41/7f7g63/7fffffffff"]

/-- Packed bitset 30 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask30 : Nat := sunMask% [
  "g16/7g150/7g178/7fffff7g222/7g23/7g16/7g71/bffffff7ffffbg11/7fffffb7g287/7g29/dfffffdg",
  "11/7g10/7dffff7g263/7g30/7g239/7g58/7g29/7g30/7g160/bg11/bg11/7ffffff7g16/7g102/7g77/d",
  "fffffdg11/7g10/7g96/dg83/7g71/7g100/bg114/7g23/7g16/7g89/7g239/7fffff7g607/"]

/-- Packed bitset 31 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask31 : Nat := sunMask% [
  "g700/bg17/bg324/dg23/dg569/dfffffdg244/bg11/bg107/bg11/bg96/dfffffdg233/dg370/bg871/"]

/-- Packed bitset 32 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask32 : Nat := sunMask% [
  "g494/dg193/bg11/bg17/bg255/dg59/dffffffffdg20/dg578/dg244/bg11/bg107/bg105/dffdg266/dg",
  "1215/"]

/-- Packed bitset 33 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask33 : Nat := sunMask% [
  "g285/bg359/bg41/bg12/bg16/bg319/dfffffdg23/dg569/dg249/bbg131/bg96/dfffffdg633/bg842/"]

/-- Packed bitset 34 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask34 : Nat := sunMask% [
  "bfffbfbfffbfff777g25/bff7f71f75g26/dfffbg15/57f7fffffffff5ff1ff5bf7ffff7g11/7g27/7f73f",
  "f7f7g24/bg11/3ffff7fff7f7fff7ffffffff7ff7ff3f7f3fbg38/bff7ff7g38/7fffffff733fffff7f7ff",
  "77f7g139/dg30/7ff7f77f7g20/dg15/7ffff7fffdf7fff7ffffd5fffff5fffff737fffffffff577g30/1f",
  "f1f7bg23/9ff9bfffffff3ffbf7fff9bfffff3ffff57f3fffbg241/7fff77fffffdffdff7g24/bffff71g2",
  "5/dffdbffffdffffff3ffff7fffff7ffdf7f7fff7f1g140/dg83/dfffffdffdg137/bg107/bg16/dff5d77",
  "g12/dg15/77ff7df7fffffffffdg14/dffdfdffffff7fffffff5d7fff5f7f5ffdff5fdfffff7f37g10/77g",
  "28/77g50/7g11/7f7g10/737fffffffff3f7g33/3f7g10/bg34/33g10/77ffff3ff3ff737ffffbffff377g",
  "24/bff377g33/bbfffffff3g14/33f7fffff3ff3ffffffffbfffbdg18/dg17/9ffff7g18/dfdffdg17/7ff",
  "7f37ffff3fdfdg20/dg36/dffdg20/dfffffdffdfdg16/7fffffffdg11/bg14/bg32/9ffdg26/dffdfdfff",
  "fffbffbg11/9fffffdff9ff9ff7g99/37ffffff7fff7f7fffff7ff777g40/7f7ff7f7g36/7ff7f7fffffff",
  "f777fffffff7ff7g126/bfffffffffddg48/bg18/dg15/9bfffd9bfffddffffddff7f7ff7ffffffff77f7g",
  "30/7f7ff7g36/7ffff7fffffffff77f7f777f7ff7fffffff7ffffffff5ff7g27/7f75ff7f7g18/dfdfffdf",
  "fffdfffffffff7f7fff5f7ffddffff77ff5ff5g247/7fffffffff7f7g27/7f7g42/7ff7fffff7g22/7g47/",
  "7g47/7fffff7f7fff7fffffffff"]

/-- Packed bitset 35 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask35 : Nat := sunMask% [
  "bfffbfbfffbfff7g27/bfffff1f7g47/dg15/9fffbg18/7g29/73g41/3g10/7g12/7fffffffffbfbg38/bf",
  "f7ff7g38/7ffffffffbbfffff7f7g145/dg30/7ffff7g48/dg17/dffffffbg11/77g30/1fffffbg27/bfff",
  "ffff3g23/7g256/dfffff7g24/bffff71g41/3g15/7f7fff7f5g140/dg83/dg271/dff5d77g12/dg15/77f",
  "ffdg11/dg26/7fffffff5d7fff5f7f7fffff5fdg19/77g28/7g51/7g11/7f7g127/bg14/777g24/bff377g",
  "42/3g17/7fffff3ffbg76/dg31/7fffdg81/dg27/7g19/bg47/9ffdg62/9ffdg168/7f7ff7g38/7ff7g10/",
  "7f7fffffff7g129/bfffffffffdg84/9bfffdfffffdfffffddg16/77g32/7g41/7g15/7f7f7f7f7g19/dff",
  "7g27/7f7fff7g22/dg18/7g23/dg257/7f7g27/7f7g42/7ff7fffff7g70/7g47/7fffff7fffff7ffffffff",
  "f"]

/-- Packed bitset 36 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask36 : Nat := sunMask% [
  "g494/dg205/bg17/bg255/dg59/dg29/dg835/bg213/dg31/bg867/dg59/dg29/dg495/"]

/-- Packed bitset 37 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask37 : Nat := sunMask% [
  "bfffffbfffbg31/bfffff9ffdg46/dg147/bg38/bg53/bbg213/dg24/dg17/dg50/9fffffbg45/bfffffbg",
  "11/bg252/dffdg27/bg31/dg15/bg13/dg150/dg83/dg620/bg41/bffbg44/bg26/bg12/bg89/bfffffbff",
  "fdg81/dg47/bg47/9ffdg38/bffbg17/dfffff9g616/dg33/dg23/dfdg29/dg12/dg482/"]

/-- Packed bitset 38 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask38 : Nat := sunMask% [
  "g14/7g35/7g114/7f7fff7g49/7g63/bfffff7g46/7f7fffff7fffff7g141/dg30/7ffff77g43/7fffff7f",
  "fffffffdffffff5g18/7g78/7ffffbg11/7g261/dg32/7g26/dffdg17/7ffffffffdf7fffff7g142/dg358",
  "/5d77g28/77ff7dg11/dg34/5f7fff5f7fffffffffdg19/77g28/7g51/7g11/7f7g22/7f7g33/3g48/3g11",
  "/7g22/777g27/377g69/3g76/dffdg17/7ff7f77ffff3g64/dg48/7g70/dg31/dg33/9g102/7g65/7ffff7",
  "g41/7f7ffffffff7g269/77f7g32/7g55/7fff7f7ffff7g16/5ff7g27/7f7fff7g22/dffffffffdfffffff",
  "ff7f7g14/7ffffff5g257/7f7g75/7g124/7fffffff7fff7fffffffff"]

/-- Packed bitset 39 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask39 : Nat := sunMask% [
  "g14/7f7g14/7ff7g11/7ff57f7g27/7f7g14/dfffff77ffff5ff7fff7g16/d7f7ffffffffdfffdfdfffdff",
  "ffffff77f7f137g28/737fffffffff3ffffbfffdf13ffdg26/7g30/bfff7777g27/bf7ffffbffff3bg10/3",
  "ffff7ff7fff7g137/dg10/dfffff5f7f5g13/77g29/57f5fffffff77ff7fffffff7fffff7fffffffff7g13",
  "/dff7g11/bff7ff77fffffffffb7ff1g32/7ffffbbff7fff7fdffbff1fffff5ff7ffffbf7g272/7f75ffff",
  "ffff3f77f11f7ffffffffdg18/9ffdffffffff3ff7f99ffdf5fffdf5df7ffffff5g145/dg77/dg32/77g15",
  "/775g10/77g33/7g11/7f7g68/bg35/bg10/bg24/bg16/d5f77g11/df57f75ffffffff5f77g43/7ffffffd",
  "ffdf55ffff5ffffff5ff5g121/bg23/dffbdg19/9ff7g28/775fbfbbffbfbg18/7ffffff5fbg14/77g10/b",
  "g15/b377ffb77fffbg23/b3f7fffffff3bffffbbfbff3fbfff7fffffff3f7g32/7f75ffffffff5f7fff5f7",
  "ffffffdg20/5ff5ffffffff7ff7ffffffff5g46/7g50/75fffffff7fff7fffffff7g164/bg20/bbg32/7fb",
  "fffffbfffffbbfbg50/7f77fffffffff777ff7f77g38/777f7fffffff77ffff7ff7fff7ff7g31/dg12/dff",
  "ff9bg41/bffffbbfbff99ffffddfffff9g17/7f7g17/7g10/37ff37f7g27/3f7ffbfbffff77fffbffbff33",
  "fffff7f7fffbbg19/7g13/77f77g13/77f7g50/77ffff77f7fff77f7g35/dffffffffbbg13/dg20/9ffdff",
  "ffffffbbffffffbfffbbg10/9bfdg273/7g17/7g29/7g11/7g23/7f7g14/7f7g17/7fffffffff7f7g33/7g",
  "28/77fffffffff"]

/-- Packed bitset 40 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask40 : Nat := sunMask% [
  "g16/7g29/7ff5g32/7g20/7fffff5g23/dg11/dfffdfdfffdfffffffff7fff1f7g29/bg21/9fffdg26/7g3",
  "0/bfffff7g28/bg23/bg149/dg10/dfffffffffdg13/77g29/dffdfffffff7g17/7fffffffff7g13/dff7g",
  "11/bg17/7ff1g41/7fff7fffffff3fffff5fffffffff7g275/dg10/77f1g11/dg39/df7fffff5g267/7g28",
  "/77g33/7g11/7f7g68/bg35/bg52/d5f77g13/dg12/7f77g43/7g11/5dffff5g217/bfffffbg25/7fbg14/",
  "77g10/bg15/b377ffbfffffbg23/b3f7fffffff7g11/3fbfff7fffffff3f7g443/7fbg78/77fff7g41/7f7",
  "f7fffffff7fffff7fffffffff7g31/dg17/9bg52/9bg29/7f7g28/b7fff7g36/bg16/bfffff7g26/7g31/7",
  "7g52/7fffff77ffffff7f7g35/dfffffffffbg34/9ffdfffffffffbg10/bbg11/bg293/7g29/7g11/7g23/",
  "7g16/7f7g27/7f7g33/7g28/77fffffffff"]

/-- Packed bitset 41 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask41 : Nat := sunMask% [
  "g285/bg359/bg41/bg29/bg325/dg23/dg819/bg31/dg203/dg681/bg41/bg29/bg722/"]

/-- Packed bitset 42 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask42 : Nat := sunMask% [
  "g14/7f7g33/7g31/7g82/7fffff7g82/7g30/bffff77g30/7g10/bg10/3fffffff7g141/dg35/7g30/7f7g",
  "11/7g23/7g16/7g28/bg41/bbffffff7g16/7ffffbf7g287/7g35/dg11/7g16/7g264/7g28/77g33/7g11/",
  "7f7g68/bg89/5f77g26/7f77g56/5g216/777fffbbg23/7ffffff5g16/77g26/b377ffb7ffffbg24/3f7g2",
  "1/bg11/3f7g44/7f7fff5g32/5g11/7g107/7g206/bg32/7g80/777ffff7g41/7f7ffffffff7g14/7g50/b",
  "g49/bfff9g29/7f7g28/37fff7g36/bfffff7ffffffbfff3fffff7f7g24/7g32/7g59/7f7ffff7g443/7g1",
  "1/7g25/7g44/7f7g63/7fffffffff"]

/-- Packed bitset 43 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask43 : Nat := sunMask% [
  "g133/dg11/dfffdfdg17/9bg30/bg118/bffffffbg16/bg149/dg10/dg54/dffdg49/dg14/bg16/bg41/bg",
  "21/dfffffffbg291/9g11/dg21/dg23/dg11/dg404/bg35/bg52/ddg16/dg72/dffffdg159/dg53/dfffff",
  "ffffbg25/dg565/bg185/dg17/9bg41/bg11/9ffffddg54/bfffbg35/bfbg16/bg12/bg722/"]

/-- Packed bitset 44 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask44 : Nat := sunMask% [
  "2f44228fc8aa4f4466ffcf22g12/1ff1339ff1731f753b2f406fffffff8fcaaaffffffff4f320ff062af40",
  "2fff50628fc422ffcfab1f4f2fffffff8ff8f88ffffafffff88ff8fafffff89ff9f99ff8f88ffbf9eff8f8",
  "8ffcf9cffcfccffffcfffffffff8f8aff8fffff8f8affefaaffbffdff8ff2f4624bfcafcffffffff4f2f7f",
  "4262afcfa8fff775fff2602ff330ffffff2f4fa0efceecg12/7ff3312f422fffdaa8efc6222f43213ffa2f",
  "0fff20cfffef1fff33ffff310ffff28fffa81fff319ffff11fff206fff60ffff20ffffff4fff74fffff0ff",
  "fff1afffafffff208fff222fff219fff2fffffffdf5f7dcfc46eff4f6ecfcf6ecfcfecdff5fddff46cef6f",
  "6eef44eccfc4eccfccecffffffff4f6ccff4ecef446fff5c6ccf446eef676fdf4c6fff45310f412f8f453a",
  "ff4f202f63228fcfa81fff33fff1750f61202f516f0f4720ffc9e8ffffffff4f2f0ff1a02f63afffffff8f",
  "4522ffffff1f4b2fff466fff46f6ff5632ff4f22ff6622ffcfbafffbbbfffff2ff63a2ff5262ff7f33ffce",
  "eeffffffff4f22fff222ff462fffffffff56e6ff5333ff6a2f4f54f4ff44646f446fff4fe6df4466ffffff",
  "5ff575dfff6c4f65ff6f4f644f4474cfccec4f6464ff4ff4fff464ff646ffffeeecf44666f65657fcc6f0f",
  "fd644ff9600fff62ffff6f6ffb638ffff83ffb719ff9f08ff9e02ffb624ffd649ff9e84ffd64ffff620ff9",
  "602ffd6fffffff8ffd662ff9711ff96fffccadffffff8ffcaaffcfe88fc8eaffffff9ff9f99ff8f89ff9f9",
  "afcae89fcea8dfddfdcfccfcffcfaa8fffa8efc8afffd8e88fccafafc9a9dfc8af8fdcf88fd8af8fdcaaff",
  "dfb9bfd9bf8fdffa9ffffdfff9f9fffbaaaff8e88fdcf8afd8a8cfdcfcffdfa89ff9b9afd8affff8a88fdc",
  "faafd9a99fd8afffffffff4032ff5533ff4f66ff4022ffffaafff1bffff062ff61a2ff6263ffffffffc8af",
  "ffffffff4f66fff4e7ffd13fff5032ff4422ff4123fff93f4f55e41f51b10f55afff5fa2affbafffffff9f",
  "f9f99ff1e00f79a02f73ef0f55a08ff9a8ff55e4ff5fa00ff1a0ffffffff53a48f57g14/8f44609f4f608f",
  "4462fffff98f44629fcff89ffdf99ff571ff6560af44608f44e08fcce8ffffffff4f688ff462afc46fff54",
  "608f4662bff5719f4e6fcf44608f406f8ff66affcfe89f40628fcfec9ff1799ff26fff6960aff060cf44f5",
  "8fcfe8cf4f74ff4f60ffffffaf406fff50e0cf4f66af4161dfc96g121/7f77f32f62623f7773ff6f622f6a",
  "72afeffa3ff377bff377afebea7f7262afe662afeaea6f6666ff6fe22ff2622f62efffffffaf666a2feb63",
  "3f6a6fff443fff5133ffd53fff4f32ff4036ffcfbbfff9bbfffff6ff6532ffffffff4432ffc8baffccfeff",
  "4f76fff033ff403fff5032fff432ff43f3ffff3f4f4f7fcf4c6fcfdcefff6f6fcf4c6fcfcfff7fff7fdffc",
  "6fffffff7f4d6f6f6e7fffffff4f4cffff4fff4ffcffff4c6fff5e6fcf4e6f6fcfef5f4c6f0f7424ffffff",
  "3f7733ffef209fe8aa8fefe89ff1b1dff5750f61206f64640f66208fe8a8ffffffffef200ff0243ff13fff",
  "7f609f64322f65211ff92f2f6f266f6e66g10/322f6a22afefaa3ffb33bffa6faffba22f6f632f7e22afea",
  "aeffffffffeff22ffa22ffffffff7f77bf7f336f6f673f7b3f0f4d2c0f41240f4526ff4f244f4326cfffec",
  "5ff1359fff6c2f61a52ff1645fd5f58fc9ac4f5564ff7f3f4ff1242fc52ffff9ac8f4526ff412d3f7f3g12",
  "1/0f64300f48200f4433ff4f200ff022cfcfed1ff1319ff1620f61202ff0640f54208fc8a86f6766ff4ff0",
  "2ff2222f4f2fff5820afccaf2f41295f4c6fffffff1f402f5f442fff5f3fffffff9fcfffffffff9ff9ef1f",
  "61af3f406f1fcf2f9fccaf5f446fff4fff1ff0af3f5f3fff502f9ff42f3f412f3ffa2f4fef204fc42f4fcf",
  "32ffdf204fc422dfdfb9fff5f1fff4625ff5316ff4604ff430cfeca84fc464ffcf204ff6216fc52fffffff",
  "cfc4226fe7335ffcff0f44ff0f40ff0f44ffffffff0fc0ff9fcfff1ff3ffdff4ff8f61ff2f41ff0f44ffcf",
  "ceff4f44ffff4fff1ff0ffafcaffff52ff8f44ff2f45ff3f6ag122/2f4420ffffff6f4466ff4f2fef4466a",
  "fcfa9g12/3f61af2fe262afccafafc8acffffffff4f20aff0603ff1bfff5538g12/3f4f2fff44a0ff40a0f",
  "fccaaff4fa8fff1b3ffffa8fff1b1ffffe4ffe5a8fff1f1ff44f0ffd9b9ff44e4ff5fa1ffffa0fff4afff5",
  "0a8ff46a2ff41b3ff48ff"]

/-- Packed bitset 45 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask45 : Nat := sunMask% [
  "f44228fc8aa4f4466ff4f22g12/1ff1339ff1731f71332f406fffffff8fc8aaffffffff4f220ff0222f402",
  "fff50228f4422ffcfab1f4f2fffffff8ff8f88ffffafffff88ff8fafffff89ff9f99ff8f88ff9f9aff8f88",
  "ffcf9cffcfccffffcfffffffff8f8aff8fffff8f8affefaaffbff9ff8ff2f4620afcaf8ffffffff4f2f2f4",
  "222afcfa8fff775fff2602ff320ffffff2f4f20efceecg12/3ff3312f422fffdaa8af46222f43213ffa2f0",
  "fff20cfffef1fff33ffff310ffff28fffa81fff319ffff10fff202fff60ffff20ffffff4fff64fffff0fff",
  "ff1afffafffff208fff222fff211fff2fffffffdf5f7dcf446eff4f6ccf4f6ecfcfecdff57ddff46cef6f6",
  "eef446ccf446ccfccecffffffff4f6ccff46cef446fff546ccf446eef676fdf4c6fff45200f412f0f4522f",
  "f4f202f63228fcfa81fff31fff1710f61202f416f0f4520ffc9a8ffffffff4f2f0ff1202f412fffffff8f4",
  "522ffffff1f492fff466fff46f6ff4622ff4f22ff4222ffcfaafffbbbfffff2ff6322ff4262ff7f33ffcee",
  "effffffff4f22fff222ff422fffffffff4666ff5333ff4a2f4f44f4ff44644f446fff4f644f4466ffffff5",
  "ff575dfff644f65ff6f4f644f4464cfccec4f4464ff4ff4fff464ff446ffffeeecf44666f45655f4c6f0ff",
  "d600ff9600fff62ffff6f2ffb638fffe81ff9719ff9f00ff9602ffb624ffd648ff9e84ffd64ffff620ff96",
  "02ff96fffffff8ffd622ff9611ff96fffcca9ffffff8ffcaaffcfa88fc8aaffffff9ff9b99ff8f89ff9b9a",
  "fc8e88fcca8dfddfdcfccfcffcfa88fffa8afc8afffd8a88fccafafc9a99fc8af8fdcf88fd8af8fdcaaffd",
  "fb99fd9bf8fdff89fffb9fff9f9fffbaaafd8e88fdcf88fd8a8cfdcfcffdfa89ff9b9afd8affff8a88fdcf",
  "aafd9a99fd8afffffffff4022ff5533ff4f66ff4022ffffaafff13ffff062ff6122ff4063ffffffffc8aff",
  "fffffff4f66fff467ff513fff5022ff4422ff4123fff93f4f55e41f51b10f55afff5fa0affbafffffff9ff",
  "9b99ff1e00f71a02f73ef0f55a08ff9a8ff55e4ff5fa00ff1a0ffffffff51a08f55g14/8f44608f4f608f4",
  "462ffdff98f44628fcff89ffdf99ff571ff6560af44608f44608fcce8ffffffff4f608ff460af446fff546",
  "08f4462bff5719f4c6f8f44608f406f8ff462ffcfe88f40628fcfe89ff1719ff06fff6160aff060cf44f58",
  "fcfe8cf4f64ff4f60ffffffaf406fff5060cf4f66af41619f486g121/3f77732f62623f7773ff6f622f626",
  "2afeffa3ff373bff373afebea2f62622f6662afeaea6f6666ff6f622ff2622f626fffffffaf66622f63633",
  "f6a6fff443fff5133ff553fff4f32ff4032ffcfbbfff9bbfffff6ff6132ffffffff4432ffc8baffccfeff4",
  "f76fff033ff403fff5032fff432ff41f3ffff3f4f4f6f4f4c6fcfccefff6f6f4f4c6fcfcfff7fff7fdffc6",
  "fffffff6f4c6f6f6e6fffffff4f4cffff4fff4ffcffff4c6fff5c6fcf4c6f6f4f6f5f4c6f0f6420ffffff3",
  "f7733ff6f208fe8aa8fefa81ff131dff5750f61206f64640f64208fe8a8ffffffff6f200ff0203ff13fff7",
  "f208f64222f61211ff82f2f6e226f6e66g10/222f6a22afefaa3ffb33bffa6f2ffb222f6f632f6e22afeaa",
  "affffffff6ff22ffa22ffffffff7f77bf7f336f6f673f7b3f0f45240f41240f4526ff4f240f4126cfffec1",
  "ff1359fff640f61252ff1641f55f58fc9ac4f4564ff7f3f0ff1242f412fffd9ac8f4526ff41253f7f3g121",
  "/0f44200f40200f4423ff4f200ff022cfcfed1ff1319ff0600f61202ff0600f44208fc8a86f6666ff4ff02",
  "ff2222f4f2fff50208fccaf2f41215f4c6fffffff1f402f1f442fff4f2fffffff9fcfffffffff9ff8ef1f6",
  "12f3f406f1f4f2f9fc8af5f446fff4fff1ff02f3f5f3fff502f9ff42f3f412f3ffa2f4fcf204fc42f4fcf2",
  "2ffcf204fc422dfdfb9fff5f1dff4605ff5316ff4604ff420cfcca84fc464ffcf204ff4216fc42fffffffc",
  "fc4226fe7235ffcff0f44ff0f40ff0f44ffffffff0f40ff8fcfff1ff1ffdff4ff0f61ff2f40ff0f44ffcfc",
  "cff4f44ffff4fff0ff0ffafc8ffff50ff8f44ff2f41ff3f6ag122/2f4420ffffff6f4466ff4f2f6f4466af",
  "cfa9g12/2f612f2f6262afccafafc8a8ffffffff4f202ff0203ff13fff5020g12/3f4f2fff44a0ff40a0ff",
  "ccaaff4fa0fff1b3ffffa8fff1b1ffffe4ff61a0fff1f1ff44f0ffd9b9ff44e4ff4fa1ffffa0fff0afff50",
  "a0ff44a2ff41a1ff48ff"]

/-- Packed bitset 46 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask46 : Nat := sunMask% [
  "g243/6f4ffeffeg27/77ffffeecg17/5ffefecg16/7g16/6e6fffffffffeff9fff3fcg22/7ffffbb9fff39",
  "9ffff9dfffffefffffffff24g28/eg11/2fffffffbfffefffffffff7fffffffeg22/5fdg14/6feffff4edf",
  "fecfcg15/cefffffffff7dfffffceg10/ceffffd350ff13faf6fbfffffff7ffbf7g10/7ffffbfdcff9ff2f",
  "7f6fffffffffe9fcg12/0fffafaffbg11/52fffffff5f7f2ffff76g11/bg10/7f3ffffbfffffbbfffffeff",
  "fbg12/37ffffeeg15/b3g17/eeffffbfffffff5ff4f4fffdfcg24/7ff77fdfffff6ff5ff7fff7ffff4g11/",
  "cg11/dfffffcg11/57feffffd7ffc7fffffecfffff4ffffeg12/7g10/7ffffffcg16/64ffffecg16/eg17/",
  "effffff7g10/afffffffafffag10/bffffffffbfffffbffafffffbffefefeffffeag10/eg14/effaeg10/e",
  "afbfefafffeeefffffff8fffbfafffag18/bg18/bfffefffffffefffeg17/bfag10/bfffffaffffedbg14/",
  "33fffffbg10/3g11/dbg10/9ffffff7g10/deg16/deffff9g11/53fffff2ffff93f5ff7f71ff5f7bg14/bf",
  "fffffff9ffdfbdfffff5ff9ff3ffffffff5f7bffdfffffdffffffff1ff9g13/7fff7g14/aff462bf6f76af",
  "6g11/77f7g26/6f6ffffcfeg18/afff6faffcefff7577ffff73bfff73g246/7ff7f3g18/7f7bfbfffffbbf",
  "fffffffbg17/6e6affaeeg12/6ffaefbffag11/6effffff37feeeg27/7ff7g20/7g13/7g23/7g21/7ff7ff",
  "ff7fdfffffff7f7fefffeg25/dffeffffffff7f7f7g16/cffffffff4ffcfffffceg10/e6f6fefef5f6cff8",
  "ffeacffffffbfffbg10/bfbfffffb9fffbfdffffdffffffefefeffffeacg24/bg10/bffffbaafffa99fffa",
  "fafffag24/bg10/bfbffaefffffffafffeffffeag19/efffeg17/bbefffefbfffbffffdacffffff2f6fbg1",
  "9/5ff57ddfffef6f7fff2fff6fffffff8fe9fffffdefffffff4ff92faffdeffff9bffffdeeffffff3f7f3g",
  "121/8ffcfa2f6f366f6fffffffff7ffff7ffffff5fff7f9fffeacffdffefffeffffc26cfeceeffefefffff",
  "ff6fff7feffffffffdbbfffdaf2f6f2b5f7c6fffffff1f713f7f6g27/9ffbef5ff1ff3f7f7fffffff9fecg",
  "20/bfffffff713ffff4ff3fff3ffffa2ffffff3ffef3fffefbg12/3g28/6fffff37ffefefffffeg11/bfff",
  "ffeg12/2ffef3fffffff7ff7ffbff7g14/7ff3ffffffff1ff7ffdfffffff71ff3f7ffffffefffffeg17/cf",
  "ffffaffff77fffffcffbfffffff7ag122/3fff3fffffff7f7g35/7bff3fffffffffbg19/bfff7fbffbffff",
  "ff3bg12/3fff3ffff5afff63f6g22/bbfff5f9g23/cfff9fdffedg12/affffdffff7ffbffffa2fffff7ff6",
  "bff"]

/-- Packed bitset 47 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask47 : Nat := sunMask% [
  "g310/eg17/7g17/eg13/bfffffcg57/6g41/6g119/eg11/efffffff0fff3fag11/7g23/cg35/dfffefag15",
  "/afffffff5fffffffff6g29/bg29/7fffffeg17/7g17/efffffbg49/dfffffeg59/eg27/eg47/efffffeg1",
  "7/eg17/eg25/bfffag25/bg21/eg41/bfbfffafffffefffffff8fffbfafffag53/eg19/ag39/bg95/bffff",
  "fafffffffdfffff9g59/bg53/efffefffffffeg75/efag17/bg251/7g63/efbg23/bg15/efffffff7g69/7",
  "g23/7g29/7g13/efffeg89/efefffefffffffeg15/bg25/dg21/eg25/bg15/bfafffafffffefafffag37/b",
  "g21/eg23/eg17/bfefffefbfffbfffffefffffffeg33/efeg27/eg11/efbg15/eg11/bg121/8fffff2fff3",
  "feg29/9fffffcg15/6fdfffefffffefffffff7fff7fefffffffffbfffffaf2fff2f5fff6fffffff3fff3g3",
  "1/bfffef7g41/bfffffffff3fffffff3fff3fffffag11/3g53/7fffffefffffeg35/3fffffff7fffffbg17",
  "/7g17/dg65/bg131/bfffbg83/7fbfffffffff3g13/bfffbg35/bg71/ag13/"]

/-- Packed bitset 48 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask48 : Nat := sunMask% [
  "g280/7g83/7g24/7g64/eg11/6g11/eg57/7g12/efeg15/cg10/7dfffffeg11/cfffffd3f1ff93g13/7fff",
  "f7g17/ddffdff3fff7g10/bfcg12/9fffffbffbg11/d3fffffff5fffbffff76g22/7f3ffffbfffffbbffff",
  "feg22/eeg15/bg18/eeffffbg10/cf4fffdfcg39/dg35/dfffffcg19/dfffdffffffecfffff4ffffeg12/7",
  "g17/dg16/efffffecg34/effffff7g132/dfffffffffeg41/eg11/eg36/eg21/bg30/bg17/7g34/9g11/d3",
  "fffff2ffff9bfdff7f79ffdf7g15/bffffffffdffffbdg23/bg17/9ff9g32/bffc62ffff76ff7g11/77f7g",
  "54/bfffffbffceg11/7bfffff3g246/7ff7f3g18/7f7g18/bg23/bg17/bfffffbg19/37g31/7ff7g20/7g6",
  "2/7ffffffdfffffffff7fffffeg25/dffeffffffff7fff7g25/dffcfffffceg17/efff7cff9ffffcg29/bd",
  "fffbffffffdg10/efffffag25/bg15/babfffa99fffefbfffag37/bfffefffffffbfffefffffeg41/bbfff",
  "fefbfffbfffffaeg48/bfffefffffffbffbffffffeg13/bfffefffffbfffffeeffffffbfffbg121/9fffff",
  "3fff3fff7fffffffff7g17/9fffefdfffffffffefffffafdfffefffffeg23/bfffffaf3fff2f5f7fefffff",
  "ff3fff3fff7g27/bfffef7ff7ff3f7f7g31/bfffffffffbfffffff3fff3ffffeaffffff3ffff3g18/3g28/",
  "6g11/efffffeg30/affff3fffffff7ff7ffbg20/bffffffff7fffffdfffffff75ff7f7g30/cfffffaffff7",
  "7fffffcg10/7ag122/bfffbfffffffff7g49/bg25/bffbffffffbg13/3fffbg10/bf7g22/bbfffffbg29/d",
  "g21/dffff7ffbffffaaffffffff7bff"]

/-- Packed bitset 49 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask49 : Nat := sunMask% [
  "g280/7g323/3f1fff3g13/7ffff7g10/7ffffffddfffff3g16/cg12/dfffffbg15/bfffffff5fff3fffff6",
  "g24/3ffffbfffffbbg28/eeg34/eeffffbg12/6fffffeg28/7g65/7g11/7fffffecfffffcffffeg12/7g10",
  "/7ffffffdg16/efffffecg34/effffff7g22/eg77/eg11/efbfffafffffefffffff9fffbfffffeg37/bg15",
  "/eg30/bfffffaffffedg16/bg29/bg29/eg35/bfffffefffffbf5fffff9g29/dffffbffffff7fffff7g11/",
  "bg17/7g39/e6bffffeg17/7g60/bg16/bbffff3g246/7ffff3g29/bg30/bg17/7fffffbg22/37g34/7g83/",
  "7ffff7fdfffffffff7fffffeg25/dg41/5fffffffffeg17/ef7fffff9ffffcg30/dfffbffffffdg16/eg25",
  "/bg15/bebfffad9fffefbfffag35/bfbg11/bfffffffffeg41/bfffffefbfffbg241/9fffff3fff3g13/7g",
  "17/9fffffdg15/efdfffefffffefffffff7g21/af3fff2f5fff6fffffff1fff3g31/9fffef5fffff3g35/b",
  "fffffffffbfffffff3fff3fffff2ffffff3ffff7g18/3g40/efffffeg30/affff3fffffff7fffffbg29/7f",
  "ffffdg65/bg131/3fff3g85/bfffffffff3g13/bfffbg36/bfffffbg29/dg29/bfffffeg12/"]

/-- Packed bitset 50 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask50 : Nat := sunMask% [
  "g243/6ffffeg36/eeg21/efeg17/7g16/6eg10/effffff7fcg99/6g11/eg57/6g11/ecg17/dg10/7dfffff",
  "eg11/cffffffff0fff3g13/7g23/cg35/1fffafag15/afffffff5fff2ffff76g22/7ffffffbg16/bg18/eg",
  "16/b3g17/efffffbg10/4fffffdg32/dfffffeff5g41/eg11/5ffeffffffffcg18/eg47/efffffeg17/eg1",
  "7/eg29/eg25/bffbfffffbffffefffffffag25/effag11/eafbfefafffeeefffffff8fffbfffffeg71/bg4",
  "0/3bg16/3g23/bg35/dfffffbg12/bfffffbfffffffdfffff9ffdg17/bg14/dg23/bg17/9ff9g32/aff66f",
  "ff6f7fff6g11/77g28/6g27/bfff6fbffeffff757fffff7fbg251/7ff7g22/7bg17/bg18/efeffaeg16/bg",
  "17/6efffffff7feeg28/7g23/7g37/7g21/7fffffff7fffffffff7f7fffffeg28/eg41/cfffffeg11/e6fe",
  "fefef7f6cff8fffag22/bg14/dg21/ag25/bg15/bfafffaf9fffefafffag37/bffag18/ag23/eg17/bfeff",
  "fefbfffbffffdefffffffffeg27/dfffeg19/cfedffffffeg22/dfffffdeg133/8ffcff2fff3g31/9fffef",
  "cffdg12/afcffcg14/7fff7g10/dbffffdaf2fff2f5fff6fffffff3f7f3g35/ef7ff7g16/eeg20/bffffff",
  "f773ffff6ff3fff3ffffeafffffffffef3fffeg53/efefffffeg35/3fffffff7ff7ffbff7g14/7ff3g14/d",
  "ffffffff1ffff7g30/efffffag11/cg10/7ag122/bfffbg59/bg19/bfff7fbfffffffff3g13/3fff3ffff5",
  "afffebg24/bg34/9ffffeg13/bfffffffff7fffffffag10/bff"]

/-- Packed bitset 51 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask51 : Nat := sunMask% [
  "3f57339fffbbff77ffffff3g19/bff7f31f75ffffddg35/7ffff57f3ffffffffdfbf9fffbg18/bg17/dg12",
  "/bffbfffffdfbg29/dbffffffff9f9fffffbg12/3f5f3fbg13/7f3ffffb7g16/bff3g41/7fff7ffffbbfff",
  "df7f3f5bbfffffffbfff33g16/bbbffff3g12/bg21/bbg23/7bfffffffff37ffff3fbfffbfbfffbg12/dff",
  "ffffff5g24/7ffff7fffffddfffffdg23/5fffff7fffffdfdff7g12/dfffff5351fff3ffff57bffff333ff",
  "f33g15/7771ff1ffbg29/dffff53ffbg11/d3bffffff1fffbg12/7ff7g11/7f73g17/7fff3fffffffbg27/",
  "7f7fff77g15/737fffffffff55f7ffff77ff5d7fffdffffffff7g16/7g40/7f7fff7g10/5f7g10/dff1fff",
  "755fff71fffff3ffff7fffff73dffffdffffffbffff3bg16/dg18/dffff53g15/7f3ffff75g125/dffdfdf",
  "ffffffffdg47/dfdg23/dfffffffffdfdfffdfffffffdg128/d5f5fffff1ff55ffff7fb3fffbbg16/7f7ff",
  "7g23/dg12/5f5g10/bdg21/d75dfff7dff5d77ffffffff7f77dffffdg10/77g15/dg20/dffff7ffff7fff5",
  "d75ff5f7ffffdf5g246/7ff7f3ffff73fff773ffff7fbffbfbg12/bff377fffbfffffffbg27/7f73ff3g14",
  "/3ffb773ffbg12/33ffdfffff5f73ff7ff7g44/dg14/7ffff7fffffbbffff3fff5ff7ffffbfdfffffffff7",
  "g17/7g28/dg14/dg27/7g19/9ffdbdg11/bffffbbbffbbffffffdg12/9ff9ffffffffbfffbdg18/dfffffb",
  "ffbg11/dbbbffdbd9ff9g122/3fff3f3fff37g14/7b37g12/bfff7f3ff3ffbg35/3ff7ffffffbfff7f3fff",
  "ffff3fffbg121/9fffbf3fff3fff5fffffffff7fff7fdg11/bfffff1f7fffbfffffbg39/bfffdfbf3f5f3f",
  "dfdfffffffff1fff3fff777fff7f3g19/bfffff5ffdfffffdffbfffbfffffffdg17/3fff7ffffdbffffd7f",
  "3f753f3fffbfdffff5ffffffffdff7fffff77ffff7dffffdfffffffff7f75ff5fffffdg14/dfdg12/7f7ff",
  "f7g10/ddfffff7f75ffdg257/7f7g72/7ff7fffff7g14/7fffffff7fbbffffb3fffffbff7ffbffffb3g35/",
  "bg23/7ffffffff7fbbff7fbbfffff7ffffff"]

/-- Packed bitset 52 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask52 : Nat := sunMask% [
  "g244/7g89/7fffffffffdfffff7g13/7g24/7g59/7g11/7ffff7g69/ddfffffdg23/5fffff7fffffdfdff7",
  "g12/dfffffd3d1fff3g13/7fffb7g18/5ff5ffbg29/dffff73ffbg11/d3fffffffdfffbg30/3g57/7f7fff",
  "7g17/bg18/77g75/7f7fff7g12/7g10/dff9ffffd5ffff5g17/7fffffdffffffbg41/dffff77g15/7f7fff",
  "f7dg226/dg11/dg129/5f7fffff3g15/bg59/5f7g390/7ff7g23/bg17/bg41/7ff3ff7g17/bffbg31/7ff7",
  "g59/7ffff7fffffbfffffffff7fffffffbfdfffffffff7g46/dg14/dg47/9ffffdg22/bffffffdg28/bg19",
  "/dfffffbg15/bbbfffbfbg129/3g21/7bb7g24/bg35/3ff7ffffffbfffffbfffffffbfffbg121/9fffff3f",
  "ff3fff5fffffffff7g17/bfffff5f7g49/bfffdfbf3f7f3fdfdfffffffff3fff3fff7g27/bfffff7g41/3f",
  "ff7fffffbfffffff3f773fffffbffffff5ffffffffdg14/7g21/5fffffdg29/7f7g14/ddfffff7f7fffdg3",
  "32/7g31/7fbffffff3g16/b3g59/7ffffffff7ffbff7fbg13/"]

/-- Packed bitset 53 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask53 : Nat := sunMask% [
  "ffffff9fffbbg30/bffffb9fffffffdg41/dffbg10/bf9g129/bfbg15/bg22/bg53/bbfffffffbffbbg147",
  "/dg80/dg22/bd9g15/bg25/9fffffbg35/bg15/bfffffffbfffbg241/dffffddffffdg30/bg47/bg17/bff",
  "fffdg130/dg95/dg143/dfffffdg89/dg420/bffbg44/bg17/bffbfffffbg12/bg89/bfffffbg85/dg47/9",
  "fffbdg16/bbg24/9g15/bg25/bg15/bbffffbfbg605/dffffdffffffffdg33/dg23/dfdg29/dfffffffffd",
  "g370/bffffbbg88/bbffffbg13/"]

/-- Packed bitset 54 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask54 : Nat := sunMask% [
  "g42/bffffbdfffffffdg41/dffbg10/bf9fffbg225/dg146/dg89/dg22/bf9g17/bffffbg18/dfffffbg29",
  "/dffffdbffbg12/bbffffffdfffbg30/bg210/dffffddffffdg23/dffffffbg41/dffffdbg23/dg130/dg9",
  "5/dg11/dg140/dg489/bffbg14/bffbg44/bffbg17/bg22/dg85/bfffffbg13/dg71/dg47/9ffffdg16/bf",
  "bg10/dg28/bg19/dfffffbg15/bfffffbdbg365/dg13/dg33/dg51/bfffdfffffffbfdfdfffffffffbg35/",
  "bg65/bfffffbg10/dffffffffdg33/dg23/dfdg29/dfffffffffdg369/bbfffffbg17/bg70/bbffffbg13/"]

/-- Packed bitset 55 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask55 : Nat := sunMask% [
  "3fff3b9fffbbff7g27/bffffb1f7g47/5ffbg10/bf9fffbg49/bg41/bg10/bfffffbg12/3f7f3fbg38/bff",
  "7g41/7fff7ffffbbfffff7f3f7bbg172/7ffff7g42/7fffffdfdff7g12/dffffff355fff7fffff7g31/1ff",
  "fffbg35/3g15/3fffffff5fffbg48/7g11/bg50/7f7g127/5fff755fff71g23/dffffffbffff3bg41/3g15",
  "/7f7fffff5g226/dg143/5fffff5g35/7g53/dg378/7ff7g12/7g25/bff37g43/3ff7g17/bff3ffbg76/dg",
  "19/7fffffbbffff3fff5fffffffffdfffffffff7g61/dg27/7g19/9ffdbdg29/dg12/9ff9ffffffffbfffb",
  "g25/bffbg12/bbffffbf9ffdg122/7fff7g41/7f7g41/7ff7g10/7f7fffffff7g125/dfffbfffffbfffdg1",
  "5/dg17/dg51/bfffdfbfffdfbfdfdfffffffffbfffffff7g27/bfffff7g11/bg29/7g17/7f77ff7g10/5ff",
  "ffffffdg20/dfffffffff7fffff5fffffdg16/dg29/dffffff7fffffdg332/7ff7fffff7g14/7fffffff7f",
  "fbfffff7g53/bg32/7fbbff7fbbg12/"]

/-- Packed bitset 56 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask56 : Nat := sunMask% [
  "3fff73ffffffff5fffffff7g13/5g10/b7f7fff7f5f7fffffff9g23/bf7fffff5ff3fffffbffffffdg129/",
  "7g15/7f7g17/7g51/5f7fffffffffdg146/dg11/eg17/dg14/5fffffdffffffffcg20/7ffffffffdff7g11",
  "/dfffffff3f1fff3fffdfffffff773ffff3g10/3fffffff5ffffc3fdf7g12/cg12/dfffff3g15/3affffff",
  "9fdfbfffffeffffff6g17/3ffffbaffffbbfffffefffffeg17/eg22/2g11/eeffff3g12/6ffff76g11/6g1",
  "6/7g17/7g47/7g17/ecfffff4ffffefffff6ffffff7fffffcg17/eg10/efffffecg22/6g11/6efffff7g10",
  "/ag11/efffffffbg33/eg35/eg11/efbfffafffffefffffffdfffefffffeg19/dg16/effffeg11/eg30/df",
  "fdffeffffedg28/eg17/bg17/eg11/eg23/bg11/bfffffefffffbf7ffff73ffff3ffdfffff7ff3bg23/7f7",
  "ff77f7fffffffffbg37/5g19/64ffff60ff5ffffffffbff7ff3g26/5f6fffdg29/dg11/7f7bfffff3g246/",
  "7ffff3ffffffff7fffff7fff7f7g29/7fffffffffbg23/3g13/7ffffffff3bfffffffffbg17/bfff7ff7ff",
  "ffbg18/7ffffffff7fbfffffbg21/7f3fffffbg12/7ffffbfdfffffffff6fffffefff7g25/efffffffffdf",
  "6g15/dfffffffffdfffffff5g19/efffdfef9ffffcg16/aabfffffffffe9dfffbg17/efffffag25/bfffbf",
  "fffff9ffffbabfffa9bfffeg361/9fffff3fff2fff5fffffff2f7fffffffffefffffffbfffef5fffffffff",
  "efff7fffffffefffffeg21/dfffffdfaf3fff2fdfdfefffffff1fff3fff7fefffffbg19/bfffef5fffff3f",
  "7f7g31/3f7f3fffffbfffffff3fff2fbfffafffff675fff6g11/66fffff7g17/e5ffff57fff6g11/edffff",
  "efffffffdg21/eeffff7fdfffff7fffffbfffffffdg21/7g11/df7fffff5fffffdg27/bfdfffff7g141/bg",
  "13/7g51/bg23/3fffffff7g15/bg16/1ffdfffff7ffefffff3g11/bg11/dffffffff7ffffffffdffdg23/5",
  "ff9ff5g11/dfff"]

/-- Packed bitset 57 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask57 : Nat := sunMask% [
  "g244/7g15/7g19/7g222/eg32/7g14/eg52/3f1fff3g12/77ffff3g10/3fffffffdffffc3g16/eg12/dfff",
  "ffbg15/baffffff9fffbfffffeg24/3ffffbfffffbbfffffefffffeg17/eg22/eg11/eeffffbg12/6ffff7",
  "6g11/6g16/7g65/7g17/ecfffff4ffffeg12/7g23/eg10/efffffecg34/effffff7g22/eg77/eg13/bfffa",
  "fffffefffffffdfffffffffeg53/eg36/effffedg46/bg29/eg35/bfffffefffffbf7ffff73ffff7g11/3g",
  "24/7ffff77g11/bg57/64ffff74g11/bff7ff3g26/7g49/7bfffff3g392/7ff7g32/7g50/7ffffffdfffff",
  "ffff7fffffeg67/dg27/efffffffdffffcg17/eg12/dfffbg23/ag25/bg15/bebfffadbfffeg361/9fffff",
  "3fff3g13/7g17/bfffffdg13/7g43/bf3fff3fdg11/1fff3g31/bfffef5fffff3f7g33/bfffffffffbffff",
  "fff3fff2fffffaffffff75fff7g12/7fffff7g18/5ffff57g15/efffffefffffffdg22/effff7fdfffff7f",
  "ffffbg29/7g11/df7fffff7g183/bg89/bg23/bg16/7g17/3g11/bg11/dffffffff7ffffffffdg26/7ffbg",
  "18/"]

/-- Packed bitset 58 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask58 : Nat := sunMask% [
  "g14/dg21/dg10/bffffffffdg41/dffbg12/dg229/dg259/bf9fffbg13/bffffbg10/bfffffffdfffffbg2",
  "9/dfffffbg15/bbffffff9fffbg30/bg10/bbg70/bg132/dfffffdg23/dg240/dg64/dg11/dg140/dfffff",
  "fffbg101/dffffffffdffffffffbfffffbg420/bg33/bg17/bg77/bg139/dffffdg16/bfbg10/ddfffbg23",
  "/bg25/bg15/bfbfffbdbg365/9fffffbfffbfffdg27/bfffffdg55/dfffbfffbfdfdfffffffff9g15/bg19",
  "/bfffffdg41/bfffffffffbfffffffbfffbfffffbfffffffdg41/dffffdg30/dg29/dg394/bg11/bg59/bg",
  "18/"]

/-- Packed bitset 59 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask59 : Nat := sunMask% [
  "g47/bff7fffff5f7g39/dffbfffffbg136/7g15/7f7g17/7g51/dg170/eg38/dffffffffeg44/dfffffff3",
  "f5fff7g11/773ffff3g10/3fffffffdffffc3g16/cg12/dg21/baffffff9fffbfffffeg24/3g10/bbfffff",
  "efffffeg17/eg22/eg11/eeffffbg12/7ffff76g11/eg16/7g17/7g47/7g17/ecfffff4ffffefffff6ffff",
  "ff7g23/eg16/ecg41/7g132/dfffffffffeg36/eg16/eg30/dfffffeffffedg28/eg17/bg65/bg11/bffff",
  "ff7fffff7ffdffffffff3g29/7ff7g68/4fffff4ffdffffffffbff7ff3g26/5fffffdg29/dg14/bfffff3g",
  "370/bg21/7ff7g40/bg29/bg12/7g16/7fffffeg29/eg11/7g53/efffffffdffffcg16/bebg11/dfffbg23",
  "/bg36/dffffbebfffbdbg365/9fffff3fff3fffdfffffffff7g17/bg19/7g35/dfffffffff3fff3fdfdfff",
  "ffffff1fff3g11/bg19/bfffef5fffff3f7f7g41/bfffffff3fff2fffffafffffe75g15/e6fffff7g17/e5",
  "ffff57fffeg11/edg12/dg22/effffffdfffff7fffffbfffffffdg21/7g11/dfffffff5fffffdg29/dffff",
  "f7g207/bg47/bg16/5ffffffff7ffffffff3g11/bg11/dffffffff7ffffffffdffdg23/5ff9g14/dfff"]

/-- Packed bitset 60 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask60 : Nat := sunMask% [
  "g244/7g15/7f7g17/7g222/eg32/5g67/3f1fff3g11/773ffff7g10/bfffffffdfffff3fff7g25/dfffffb",
  "g15/3effffffdfffbfffffeg24/3g10/bbfffffeg58/eeffffbg12/6ffff76g11/eg16/7g17/7g47/7g17/",
  "ecfffff4ffffefffff6ffffff7g34/eg48/7g132/dfffefffffeg19/dg21/eg42/dfffffeffffedg28/eg1",
  "7/bg65/bg18/7bffff7g11/3bg99/64ffff64ff5ffffffffbff7ff3g76/7bfffff3g246/7g23/7g65/bg23",
  "/bg31/7ff7g83/7ffffffdfffffffff6fffffefff7g25/efffffffffdf7g53/efffffff9ffffcg16/bebg1",
  "1/dfffbg23/bg25/bg15/bebfffbdbg365/9fffff3fff2fff5fffffff2f7g17/bfffefdfffffffffeg17/e",
  "g29/af3fff2fdfdfefffffff1fff3fff7fffffffbg19/bfffef5fffff3f7f7g31/bfffffffffbfffffff3f",
  "ff2fffffaffffff77fffeg12/7fffff7g18/5fffff7fffeg17/eg29/eeffffffdg259/7g116/7ffdg14/3g",
  "11/bg32/dg23/5ff9g14/dfff"]

/-- Packed bitset 61 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask61 : Nat := sunMask% [
  "g132/affffeg17/efffffffffcfebffbffefffffaffeffeffcfeg18/affffffff9ffeffefeaffbfffff8ff",
  "affefcbfcefcg12/7fcfefafefacfffffffffaec2ff7ffffffff2ffff4ffceeeg21/a6fffdbfdffcfaeff5",
  "bbf7ffeeffffffdcfffeg13/effff6cfffecg12/dfffffefff74fffff5ffffffdffffcfffffdfffff7efff",
  "efffff75efff6eg10/eg13/cfcffeffffffefcffecfefffffffffdff4fcef7fffef4ffccffcffcfccfefff",
  "fffffefffcffcffeff5ffff5dfdef66ffefe7fffffcffffffbd0fff3f8fff7effffff6fffb6g16/758ffff",
  "f2fff7fafffb6fffffeg10/7f0fffb62g11/afff3effffff5fffbfffffeg21/67b6ffefbeg15/bffff7f77",
  "ffffffffefeeffffffff7f37ffff37fff7g12/eefffbbfffebafffffffffdcec6f5f7g29/6c4f75ff6f7f6",
  "64ffcf4efffeedffffcffdff7ffff66fff46fffffffef546e6ffdff7fdcef8fffec4fff644ffff6ffffff6",
  "ffff79ffffdffffff9ffff48fffff2fff664fffe49fffeeffffeeffffff4fff66g12/afff6f2fff751fffe",
  "g127/8fffaf8fffeg11/bf8ffffeg11/dg10/ec8fffffafffeefffffcffffaf9fffbg12/dg12/9fffaffff",
  "fffffc0ffff7ff7ffffffff40f6fffffefffffffff576fff3ffff6f77g20/4f7ffffcf7fff1g10/767eff6",
  "377ffffffcffdfe9ff5f78g11/effbag13/dff1f6ffffffefffffdffde6aff9eeg10/af8ff9a6fffffffff",
  "3b7aff7g14/afdcecffcf64ff4f67ffffffef66e69feffcffffff9ff575fff5ffffffff8ffcecg18/8fff6",
  "6bff46fff5575bf577fbffdf59f5fffcfffefcfc06fefff6fffffffff40f78fffefffffff9ff26ffff9fff",
  "ffff7cffcg10/cfffff6f67ffffffeff46fff77f7ffffffbf5977dfcdeg133/7f7f77ffffff6f7af6efeg1",
  "2/377efffff7f7f66fffee6effeeeffffffff6ffffffa676fffefffffffef66eefffbf77f6ag16/df7ffff",
  "fffff5fb7g17/7ff7g13/b7ffdfffffdfffff5f77ffff37ffff7fff7f37ffff3fff5ff7ffffbfdfffffffd",
  "d6fcfdfefffffffff5dffcg11/dffc6fffffff7fdf7g13/dfffffff5g12/cefff7f7fefff6fefffeffffff",
  "f8ffcacffffffbg14/aae8fefecffffffdffffd8ff9ffefefef8ffeacg14/efaf8fffeebff9g10/efbeafe",
  "faf9ffdafafffaeg18/6ffaa6bfffbfffffffbffeefaffbff2fffe7fffff7ffefeeffffffffeff72fffa6f",
  "fffffff7fffbf7fbfefefef3f7fbffffdecffffffefeffeffffff6f67e6g12/dfff7d7f7fff6fff64fffff",
  "fcfedeedfffecff7f7fcffdfe7ff57ffffdfdef656eff657f7f7g123/9ffdbd2fea2e0f4f7fffffff7ffce",
  "ecfefefffffff9ff9ee0f7fffffffff8ffcaccfdfeeffefeeffcffd2fff2e6fff6ffff9bdafccaf2f492dd",
  "fcdefffffff3fe62f7f6g17/eg13/ef3ff7ffffffffbfffafbfeeefffffffffefff3ffeaf3fff7fff773ff",
  "ff62f3f773ffffeaffffffeffef6fffcf76ffffffffcff6ffffbdg10/7g11/64g10/eeffffecffcf25ffff",
  "a7ffff6fffffffffdfaeffef37g246/efffeeg18/efe6eeefefeg13/7g11/effeefffefeeffffffffefefe",
  "ffe6e7ff7fffff77g13/7fefefffdfafffeae6ffefeeg16/acg23/5fffffcffd9ffffcffcff5fa5ffffa6f",
  "fffffff7fffff6faeffc9f7fff9ff"]

/-- Packed bitset 62 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask62 : Nat := sunMask% [
  "g243/effffeeg35/aeg21/efeg22/bfffffbg17/effffffffcfffeg37/dfffffeg63/eg15/dfffffffffef",
  "eg15/dff7ffffffffef6ffffffeffcfccg17/dffefffffff7dfffffeffefeffffffcffffffbf0fff3g13/6",
  "g21/7fcfffff2fff7g25/0fffbfag23/5fffffffffeg21/efffffffbg16/bffffff7g29/3g23/bfffebag1",
  "0/cg38/eff5ff7ffffffffeg29/eg11/5ffeffffffffcffffffeg59/efffffeg17/eg157/afffbfffffeg1",
  "3/bg27/efffffffefffeg17/bg29/efffffffffe2g16/c0g23/3ffffeg30/dfffffbg11/7ffffeffffffff",
  "fdfffff9ffdg17/bg14/dg23/bg17/9ff9g32/affeefffef6fff4g36/dg11/eg20/afff6fbffeffff757ff",
  "fffffbfffffff7fffffffffcfecefffffefffffffffeeg17/eeffffdg11/eg10/dg39/dfedeg145/6f7ag1",
  "7/37g19/effeeg16/b7feg14/6ffffffff7f6eg28/7g23/7g37/7g21/7fffffffffdfffffffff6fffdfeg2",
  "5/dffe7fffffff7fff7g34/eg14/efffefffffff8ffeag22/ag14/dfffffcffbffefffeffffeag19/afffe",
  "fbffbg14/afffaf9fffafefffag19/6fffffffffbg10/eefffffff6fffeg25/6fffag19/efffef7fffbfff",
  "fdefffffffffeg27/dfff7f7f7fff6fff6fffffffcfedffffffeg22/dfffffdffffffff7f7g123/9ffdff2",
  "ffe2g16/cg14/9fffefcg14/eafcfffffffffefffffff6fff7g10/dbffffdff2fff2fdfffefffffff3ff73",
  "fffeg31/ef7ff7g16/eeg20/bfffffffffbffff6ff3fff3ffffeafffffffffef6fffeg11/eg19/7g11/6g1",
  "1/efffffeg35/3g247/efffeg19/efeeg20/7g15/efffefeg28/7g14/7fffefffffefffefeg57/ddffffdg",
  "23/7g11/dfffffffff"]

/-- Packed bitset 63 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask63 : Nat := sunMask% [
  "g168/bffbffffffffbg29/bffffffff9g17/9ffbfffffbg17/7g20/bff7ff7g41/b7ffffbg10/7fbg36/7g",
  "71/7ffff7g27/dg30/7ffff7g42/7ffff7dfdff77g11/dffffffbd1fff3fffff7fffffff7fffb7g16/7f9f",
  "ffffbg29/bfffff3g23/5g245/dffffd5fff75fffff7g11/7fffffdffffffbffff7bg57/7fffff771g226/",
  "dg45/bg18/7ffffbg41/7g11/77g13/dfffff9ffff7g16/bg18/7g36/bg37/ddfdffff7dff5f77ffffffff",
  "7ff7dffffdg10/77fffdg11/dg30/7fff7d7dff5f7ffffff7dg15/7fffff7g29/7g51/77f7ffffffff7f7g",
  "143/77ffffff7ffbf7g15/377g39/bff7g22/77ffbg28/7ff7g20/7g13/bfffffffffdg19/7fffffbfffff",
  "ffff5fffffffffdfffffffff7g61/dg27/7g19/9ffdfdg21/bfffffffdg12/9ff9ffffffffbg23/bfffffb",
  "ffbg20/9ffdffffffbg109/7g31/7ff7g16/7f7g41/7ff7g10/777fffffff7g125/9ffdbd3fff3fff5ffff",
  "fffff7fffffdg11/bfffff1f7fffffffffbfffbg34/9bdffddffff5f3fdffdffffffffbfffbfff7g33/7g1",
  "1/bfffbg25/7fff7fffffbffff77f3f7f3fffffbg15/dff7g11/7fffffdg77/7g336/7ff7fffff7g14/7g1",
  "6/7g86/7fffff7ffffffff7ffffff"]

/-- Packed bitset 64 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask64 : Nat := sunMask% [
  "g274/bg10/bg47/bfffffbffffdfffff5g15/efffeg18/7g24/eg39/eg11/6g11/eg57/4ffffffcg23/dg1",
  "0/7dfdfffeg11/cffffffbd0fff3g13/7fffb7g18/8fffff2fff7g25/8ffff6ag15/3effffff5fffbfffff",
  "eg23/b7ffffbg16/bg37/7g16/eeffffbg16/cfcg35/eg15/cg25/6fffcg11/5g11/cffffffecfffff4g17",
  "/7g34/e4g23/6g16/7ffffff7g132/dfffefffffeg41/eg42/dg27/9g17/bg23/3ffffff7g28/dfffff9g1",
  "1/77g13/dffffe9ffdf7g15/bg19/effffffeg10/6g18/8ff9f6g30/bffcecffff64ff4g11/7ff7g33/cfc",
  "g18/affff6bffcefff7d75ffdf7ffffff7g260/7fffffffff7f7bf7g15/bffeg14/ee6g21/bg17/6ffffff",
  "f77ffeg28/7ff7g20/7g38/7g20/7ff7ffffffdfffffffff6fffffefffffffff7g27/7fdf7g34/cg14/eff",
  "fefffffff9ffebcg21/bbg25/efefeffffeacg18/8ffffebffbg12/beafffaf9fffffffffag29/bg19/eff",
  "feg25/effffeg16/bfefffefffffbfffffeeg20/7ff7g18/7fffffefff6g17/efffffffeffffeg16/eefff",
  "fff7g125/9fffff2fff2eff4fffffffff7g17/bfffee8g15/aeffffffffefefffffffeffffeg10/bfffdfa",
  "f2f4f2fdfdfefffffff3fff3fff6g31/ef3g41/bfffffffffbfffffff3f7f3ffffeag11/efffeg14/7g28/",
  "eg17/eg17/eg11/aeffefb7g250/eg58/eeg34/7g14/7fffefffffaffffbe7ffefeg17/bg30/effffffffe",
  "g14/7ffffffff7fffffffaefffffffffbff"]

/-- Packed bitset 65 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask65 : Nat := sunMask% [
  "g132/bg32/efebffbffefffffaffeg26/affffffffdfffffefeeffffffff9g47/bg47/bfffffbg26/cfffe",
  "g18/edg17/dfffffefff76fffff7g24/eg16/eg10/eg13/cfdffeffffffefeg15/dff5fdef7fffff7g42/d",
  "ffffeeffefeffffffcffffffbd4fff7f8fff7fffffff6fffbg17/7f8fffff2fff7g25/afffbeag23/5ffff",
  "fffffeg21/efbeffffbg21/7f77g20/7f77ffffbg18/eg10/ag125/edffff657ffff7ffffff6ffff7bffff",
  "dffffffbffff5bfffff6fff67fffff7g10/efffffffefffeg25/3g131/efffffafffeg11/bfbg27/eeag16",
  "/cffffffbfffbg25/bfffbfffffffffc0fffffff7ffffffff48f6g21/bffff6ff7g20/5g12/bg11/6feffe",
  "fffffffffdffdfedffdff9g34/effffffefffffdffdeeg18/afffag31/bffefeffcf6eff4f67g12/9g11/9",
  "ffd77fffdg32/afffeebffefffffd7fffdfffffffff9f7fffdfffefcfc06fefff6fffffffff48g18/7ffff",
  "9fffffff7cffcg10/dg15/effefffffff7ffffffffdfffdffdeg135/7f77fffffffffaf6g15/377g32/7ff",
  "ffffbg16/e6feffffffff7ag122/dfffffffff6fcfffeg37/7fff7g34/effffff7g19/bffeaeffffffbg14",
  "/aae9ffffdffffffdffffd8ff9ffefffefcffeaeg18/afffeebffbg10/effeffffff9ffdbfffffbg19/6ff",
  "fa6ffffbg11/efffffff6fffe7fffff7g17/7ffffeeg18/efefef7g17/efeffeffffff6f6ff6g18/7fffff",
  "effff6g17/eff7g23/effeffffff7f7g123/9ffdbd6ffa6f0g14/cfedg11/9ff9ef8g11/8fffaeg10/eeff",
  "fffdafffbefffffffff9bffffcffefffffdfffefffffff7ff66g37/7g35/bfffag11/bffff6g11/eafffff",
  "feffefefffcff6ffffffffdff7ffffbdg22/e4g16/edffdffdffffeg18/eg256/eeg18/efeeeeg18/7g11/",
  "eg23/efffeefffffffff77g13/7fffefffffefffeee6g47/7fffffeg11/eff7ff7g20/effeg12/"]

/-- Packed bitset 66 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask66 : Nat := sunMask% [
  "ffff8ff88fcff98f8ff99f9ff88f8g11/8ff8ffcff8df9ff8af9ffe8f8ffaafafff8f8fff8f8ffaffaffcd",
  "g10/b8ffffc8ffffcefcg14/91f57f11f55f88accf42244fffa44f22266f137d5fffffff402f6f8caccf00",
  "f46ff0346fffffffffadcfff245f1f2f4fc02f4f82a44fafaaefafae6fb2fa6fb3fbffbf3b7fffffffff2e",
  "6fa2ae6fef6e6fa2aaefe22aefaaaaefa2faeffa3a6fffffffe76f6fff2a6fba2f6fe22f6fa22e6fffacdf",
  "f6644ffff4fffdfddff626fff62f6fff244ff6345ff564cfff755ff4346ffeaeeff4f44g14/5355fff244f",
  "fc6f4ff62f4ff636efcfa8cf74246ff4f06ff7f37fdcaaff46224fff2f4fffffff45f05f4f20cfffffffee",
  "aaef75f15ffcb8cfffffff45214fffffff5cff4f442f4fe6a44f8ff8ff6df56f99f0ff5df17f29f06f0bf2",
  "6fffff6f0ff46f89f0ef2bf26f4df46f99f8ef09f06fffffff2bf26f49f17ffff46f19ff6f4bff6f8bf66f",
  "8ff8cf0ff4ff9ff1ff1ff15fafffef0ff04ffff15f1ff55f1ff04ffff04f6ff06g10/1fffff04f2ff27f4f",
  "f14ffff0ff9fff4fcfffcf8ff44fffffff88acef98f8ff99f9fffffffffaabcfffa8ef8afccf99f9ff9ea8",
  "cfcca8efbbbbff8ff8cff8b8efaaaaffc9a9cfffaccfb8afcfe8afcf8aafcf8fa8cf45644ff1f37f1ff55f",
  "012f4ff3215fff204f832c5f01604f07204f413f6ff9a8ef01f0cg21/2f4f1d2f4f456fcf83244fffffffb",
  "2266fbffa6f33f37ff2226f2232ffff26ef622f6f236fff22227f6f226faaaaeff2f26ffefeef22626f636",
  "36fff22ff7aaf6ff26f6fa2266fffffffcdffcf91f0ef99f9ff1131df2332efff34cf033fcf0970cf0330c",
  "f457fef89f8cf01f0cff532cff332efffffffff30cg13/873fff8faaef90246f94ff6f91f97f802f6fa220",
  "6fffa8ef86fc6ff9606fa223ffc0f06f8fa8effffffff030efaf227fc1216fff206fb9af6fc02f6faf266f",
  "8fbcffd9bfdff9f9ff9ffbff88bfcf8ab8ffffb9df8abccffdfccf8ab8ffc8f8efc8b8cf99f9dff8f8cfaa",
  "baffc9b9cfffb8cf98bfcfc8bfcf8abcffcfecff4c647fd5f77f55f77f44646f7775ffff646f57757fcdec",
  "efc6e46f74746fccecef44f46fffffff66666f4de56fff64ef5c6f6f446fefc66c6ffffccff0244ff0f46f",
  "f1ffdff0245fffffffff266ff3355ff164cffffffff4656ff8afcff2f7eff0345ffffffff1254fff266ff9",
  "ff5ff1bf5ff2244fffaddff0265ffff6fff9fddff1355ff22f5fff245ff3bf5ff3645ff2245ffffffff8ac",
  "dff0f55ff0345ffaaefff525ffff267fffff5ff02f5ff2f45f9fa8ff82246f93f17f9bf9ff9f206f82206f",
  "fff9ff82246ff3606f8220efc2206f8aa8ef82f46ff2306fffffffd3f17fff286f9e2f6fc2af6f86246g12",
  "1/cfeccf4c644fdcff6f5df55f6e666f4f664ffff45fffffffcdf4cf4e744f4f656fcceecf4cf44fff777f",
  "ffffff6f676fffe4ff5d7f5fffffffdf755g121/afafffaa2f6fbaff6f7fff7faa2f6f2f2f7fff6f6faabf",
  "efffffff6e6f7f7b2f6fffffff2afffffe3f6f2a2fff6fafefff2fff3a2f6ffa2f6fae2f6f9fafffffffff",
  "99ffefffffff102f4fffffffff3f5f322f4f116fcf1faf4f502f6f9aafcf10ffcff03f4f322f6f512f4fff",
  "2fff5cff4f5f3f5f92ff4f8fe8ef98eccfb3f37f91f1dfffffff02724fffe04f57755f01604f06604f6262",
  "6f88e8cf00f24fff706fffffff43614fffe04f19ff4f51ff5f92645fbfb9df22a44ff2f46ff3f1ff22af4f",
  "2fe04fffb04f2fa45f33f15f22f05f62f06faae8cf26f14fffffff22a26f67e55fffa04f3affff63af4fa2",
  "a44faffaef25264f9ffa6f31f35f01224f0b2a4fff224f03264f4163cf33b3ff41f26f89aacf21f24ff9fa",
  "cf23326ff12b4fff7f5f5f7f5f43af4f83264fafabef00f44f91f46f11f15f08204f02605fff204f02255f",
  "01604f02304f40f26f88a8cf44f44ff8304f67666f41294fff20ff3a2f6f4f2f4fcaafcg121/9fafff00af",
  "ffb2ffff15ffff002fff022fffffffff022fff816fff022fff412fffaeafff10fffff43fff222fff432fff",
  "ff2fff5c6fffccafff822ffffff8cff1f5dffff2eff1f1dff020cff220cfff28cffaaccff3e8cff220fff1",
  "f1fff9b9dffff0cff038cff222eff125dfff31cff82ffff2ffcff624cfcfa9cfe2266g19/42204fff2f4f6",
  "2266f516fcfcaafcf44e46fc8aacfc0f06ff3385g15/204f5f2f4f51ffdffffff"]

/-- Packed bitset 67 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask67 : Nat := sunMask% [
  "ffff8ff88fcff98f8ff99f9ff88f8g11/8ff8ffcff89f8ff8af8ffc8f8ffaafafff8f8fff8f8ffaffaffcd",
  "g10/98ffffc8ffffcefcg14/91f57f11f55f88accf02244fff244f22266f11755fffffff402f6f88accf00",
  "f44ff0344fffffffffadcfff245f1f2f4f402f4f82244fafaaefaf2e6fb2fa6fb3fb7fbf3b7fffffffff2a",
  "6fa22e6fef6e6fa22a6fe22a6faaaaefa2fa6ff23a6fffffffe76f6fff2a6fba2f6fe22f6fa22e6fffaccf",
  "f4244ffff4fffdfddff626fff62f6fff244ff6245ff5644fff755ff4246ffeaeeff4f44g14/5355fff244f",
  "fc2f4ff42f4ff6266fcfa8cf44244ff4f06ff7f37fcca8ff46204fff2f4fffffff45f05f4f204fffffffee",
  "aaef55f15ffcb8cfffffff45214fffffff5cff4f442f4fc6244f8ff8ef4df46f99f0ff19f17f09f06f0bf0",
  "6fffff6f0ff46f09f06f2bf26f4df46f89f8ef09f06fffffff2bf26f49f17ffff46f19ff6f49ff6f8bf46f",
  "8ff8cf0ff4ff9ff0ff1ff15fafffef0ff04ffff15f1ff55f0ff04ffff04f4ff06g10/1fffff04f2ff27f4f",
  "f14ffff0ff1fff4fcfffcf8ff44fffffff88accf98f8ff99f9dffffffffaa8cfffa8cf8afccf99f9df8aa8",
  "cfc8a8efbbbbff8ff8cff8b8cfaaaaffc9a9cfffa8cf98afcfc8afcf8aafcf8fa8cf45644ff1f17f1ff15f",
  "012f4ff3204fff204f03245f01604f03204f412f6ff9a8cf01f04g21/2f4f192f4f412f4f83244fffffff2",
  "2266fbff26f33f37ff2226f2222ffff226f222f6f236fff22227f6f226faaaaeff2f26ffefeef22226f632",
  "36fff22ff3a2f6ff22f6fa2266fffffffcdffcf91f0ef99f9df1131df2332efff30cf033fcf0170cf0330c",
  "f457fef89f8cf01f0cff130cff332efffffffff30cg13/833fff8fa8ef80246f90ff6f91f17f802f6f8220",
  "6fffa8ef82f46ff1606fa222ffc0f06f8fa8effffffff0306faf227fc1216fff206f982f6fc02f6faf266f",
  "8fb8ff99bfdff9f9ff9ff9df88bfcf8ab8ffffb9df8abccffdfccf8ab8ffc8b8ef88b8cf99f9dff8f8cfaa",
  "baffc9b9cfffb8cf98bfcfc8bfcf8abcffcfecff44646fd5f57f55f57f44646f57757fff646f57757fcdec",
  "ef46646f44646fccecef44f46fffffff66666f45656fff646f5c6f6f446f6fc6646ffffccff0244ff0f46f",
  "f1ff5ff0244fffffffff266ff3355ff1644ffffffff0246ff8afcff2f66ff0345ffffffff1254fff266ff9",
  "ff5ff13f5ff2244fffacdff0245ffff6fff9fddff1355ff22f5fff245ff33f5ff1645ff2245ffffffff8ac",
  "dff0f45ff0345ffaaefff125ffff267fffff5ff02f5ff2f45f8fa8ff82246f93f17f9bf9ff8f206f82206f",
  "ffb9ff82246ff3606f82206fc2206f8aa8ef82f06ff2306fffffffd3f17fff206f9a2f6fc22f6f82246g12",
  "1/cfeccf4c644fdcff6f5df55f6e666f4e644ffff44fffffff4df44f4e644f4f646fcceccf4cf44fff777f",
  "ffffff6f676fff64ff5d7f5fffffffdf755g121/afafff2a2f6fbaff6f7fff7f2a2f6f2f2f6fff6f6faaaf",
  "efffffff6e6f7f6a2f6fffffff2afffffa3f6f2a2fff6f2f6fff2fff3a2f6ffa2f6faa2f6f9fafffffffff",
  "98ffefffffff102f4fffffffff2f4f122f4f116f4f1f2f4f502f6f98afcf10ff4ff03f4f322f6f512f4fff",
  "2fff5cff4f5f3f5f92ff4f8fe8cf88eccfb3f37f11f15fffffff02604fff604f57755f01604f02604f6262",
  "6f88e8cf00f04fff704fffffff41614fff604f18ff4f51ff5f82645fbfb9df22a44fb2f06ff3f1ff22af4f",
  "2fa04fffa04f2fa45f33f15f22f05f62f06faaa8cf22f04fffffff22a26f67e55fffa04f3affff62af4fa2",
  "a44faffaef01264f9ff26f11f35f01224f03224fff224f03264f01624f1333ff41f26f89aacf01f24ff9ba",
  "cf23226ff1234fff7f5f5f7f5f412f4f83264fafaaef00f44f90f06f11f15f00204f02204fff204f02245f",
  "01604f02204f40f06f88a8cf44f44ff0304f66666f41214fff20ff3a2f6f4f2f4f8aafcg121/8fafff002f",
  "ffb2ffff11ffff002fff022fffffffff022fff016fff022fff402fffaaafff00fffff03fff222fff412fff",
  "ff2fff5c6fffc8afff822ffffff8cff1f5dffff2eff1f1dff020cff220cfff20cffaaccff160cff220fff1",
  "f1fff9b9dffff0cff030cff222eff121dfff20cff82ffff0ffcff224cfcfa8cf62266g19/42204fff2f4f6",
  "2266f416f4fcaafcf44646fc8a8cf40f04ff0305g15/204f5f2f4f51ff5ffffff"]

/-- Packed bitset 68 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask68 : Nat := sunMask% [
  "g260/3fbffff7g19/effffffff2fbefff6feffaeafffaffeffb7g22/affeffffffffaffefffffdff7f5fff",
  "ffefffffddffffffff7ff6g11/dffdfffffff75g10/eeffdff5g17/dg22/eeg14/efaeff7ff7fffeefff6f",
  "2g23/3g10/eaefffff7g26/eg11/6f6eg10/7fffffaffffff7ffff2fffffaeg11/eg10/26g10/aefffffeg",
  "16/7g24/effffddffff7ff9ff9ff9ff95fafffff9fff5g13/bffffffff24feg41/dfffefffffefffff4fff",
  "fffffdffffdcffffdg15/cfffffffcfffcffdfffffeffcfefefeg20/effffdfefcffffffffeefefecffeff",
  "effcfffffff7df7fffdfbffffff7f01ff5ffbf35fffffffcf6fdfa9g10/4f7f6ff9eaff0fffcg25/3f7f4f",
  "cdfffff3ff4g13/bfffff77ff7ffbfaff32f2g14/63fffff2ffff7fff7ffffffffbg11/affffeffbffffff",
  "ff7aff7ffafffff3ff7ffffffffdffffbfffff9bfdff13f7ff37f7ffffffffdfffff39fffff3f7ff5fffff",
  "dbffff19fffffff7fffbg29/7g127/dg20/8fffdg13/cfffcg13/dfffefefffefffffdffffdg11/befffff",
  "ffdfffffcffffffffcfffffdff7d7dfffdffffdg11/77f5g21/6f6efffffffccfeef6cffeg16/5ffffffff",
  "7eefefdcfffff6ffeffffffff5g11/bffdff5ff5g17/dff9g14/7ffbffeffbffeg17/4ffffffff9ff5ff9f",
  "ffff3ff5fffffffff77g40/7fffffff7g17/7g15/77g12/7g20/777g14/df667fc2f46fffffffcf6g10/af",
  "effff6f6fffffffcfff6ff3777fffffffdff57g13/caffeffff57g130/dffdcffefffffdfffffffcfffcg2",
  "0/effcfcfffefffffffefffeg13/efffefffffffdfffdg10/ddg133/beg12/7f7fbg11/efffeg13/7f7f7f",
  "ffffff2ag11/affff6fefefffffff3a6ffffaffeffeff6g13/9dffefffffff117f5g13/7f6fff31g10/5f7",
  "f7f9aeg10/17f5fffffff5fff5ffffffffcff4fdffffff2fffffffdfffdfdffbffbff9fffdfffffff8efac",
  "fffffffdfffdffffffffefacfefefeg16/dffffffffcff9cfffffff9fffcfdffffffffcdg10/5g16/ef5ff",
  "ff5g10/efdg10/75fffff6fffefefffffdg11/efffef5g17/effff4g14/bfffef33fb7ffffffffbfacffff",
  "fff4f6fdf6f7fffffffff4fff6f89efff29ff4ff9ffdffbffeg13/5f7f5fcbffeffbfeefffffff7ff7ff9f",
  "fcef3fff7f4f665f8afcffffffff6f6fffabfffffaf64fefffefaaeeef6fff7ffbfddfffefef4f6d4fffff",
  "ff3a7f6feffffffbffcg127/75ffffbfffff17ffffd7ffff77g17/17ffffeffff5f7ffffefffffafffff77",
  "fffffffffdg12/c7ffffcfffffafffffffddg14/3f9fff566fff3ffcg22/afffffffff9fbffffffcfff7df",
  "ffbeffffff7fffffffffd6ffffbfffffff4cg31/5fff5fffffff7f7ffffd7fffffffdf5g11/dfff7ffffd5",
  "g19/5fff5fddfffffffff"]

/-- Packed bitset 69 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask69 : Nat := sunMask% [
  "g347/eg11/efffffdg29/6g23/7g11/efffff7g17/dg23/eg71/efffff7g41/eg47/eg11/eg11/efffffeg",
  "41/eg25/afffffdg27/6g59/6g13/dg29/dfffcg11/eg31/dfffcg11/eg11/dfffffff7g17/0fff5g13/cf",
  "ffffag23/bfffeg25/3fffffcfffffffffcg13/bg35/eg41/eg53/9fffffbg35/dg197/8fffdg13/cfffcg",
  "23/eg37/cg41/7g27/efffffffdg35/7fffffdfffffffffeg29/dg65/cg23/dg59/7g17/7g29/7g43/efff",
  "efffffffeg33/eg13/dg17/cg143/dg17/cfffcg23/eg17/eg13/efffefffffffdfffdg11/dg163/efffeg",
  "43/efffeg23/eg13/dfffefffffff5fff5g19/7g33/5fffffff5fff5g11/cfdg23/bg17/eg15/dg11/eg31",
  "/cfffcg11/efdfffffffffdg29/5g29/7g11/eg17/efffff5g41/eg17/efffffffefffffeg27/eg11/eg17",
  "/dfdfffffffffeg13/9g11/4fff5f8g11/efffffafffffffff6fffffffbfffef7fff7fffffdfffffef4fff",
  "4fffffff3fff6fefffffffffcg127/7fffffbg11/dfffff7g59/dg33/dg113/cg31/dfffdg41/7fffff5g1",
  "9/dfffdfdg10/"]

/-- Packed bitset 70 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask70 : Nat := sunMask% [
  "g303/7ffffefefffafffffb7g22/ag11/effffffffdff7f5fffffefffffddffffffff7ff6g34/eeffdg20/",
  "dg22/eeg23/7g106/7fffffbg11/2fffffaeg11/eg11/eg10/aeg22/7g24/eg10/7g24/7g71/efffffefff",
  "ff6g127/7ff7fffffbffffffff19ff5ffbff5g13/bbg10/5fff7ffdfaff9g29/3fffdfddfffffbff5g26/b",
  "fafffaf2g15/bg23/bg19/bfffffffffbfffffag17/dffffbfffffbffdff9bf7ffb7f7g32/dfffff99g190",
  "/bg21/eg17/efffffeg46/effffffff7f7ffffdg16/77f5g33/dfffffdg19/5ffffffff7ffffffdg32/dff",
  "dg38/7g29/4ffffffff9ffdff9fffffbff5fffffffff77g40/7g42/7g33/777g17/67fdaf46fffffffff7g",
  "27/dg20/5g14/daffeffffd7g133/dfffeg13/dfffcg23/efdfffeg29/efffffffdfffdg10/ddg133/beg1",
  "4/7fbg15/eg13/7fff7fffffffbag20/effffffffa7ffffaffeg19/dfffefffffff5fff5g15/7fff77g10/",
  "5f7f7g17/dfffffff5fff5ffffffffeffcfdg14/dg11/bffbfffdfffffff9ffag24/cfffffeg25/dff9cff",
  "fffff9fffefdffffffffcdg10/5g18/5ffff5g30/6fffffeg17/efffff5g22/cg35/ecg25/dfffefddg14/",
  "dfffffeg13/dfffdfdfffeffffeefffffff7fffff9fffefffffff5fff5f9g13/7fffbfffffffffcfffffef",
  "bfffeg11/dfffffef5fff4fffffff3f7feg11/cg128/dffffbfffff7fffffdfffff77g17/37fffffffff7f",
  "7g10/afffff77g22/c7ffffcfffffafffffffddg16/dfffdf7g41/bg10/7dg21/d7ffffbfffffffccg31/d",
  "fffdfffffffff7g13/dg23/dg19/5fffdfddfffffffff"]

/-- Packed bitset 71 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask71 : Nat := sunMask% [
  "g303/6ffffaeffffbfffffb7g22/ag11/effffffffdff7g23/7ff6g14/dg20/effdff5g17/dg23/eg14/ef",
  "fefffffffffeffff6g36/efefffff7g26/eg11/6ffeg47/eg11/eg11/efffffeg41/eg25/afffffffff7g7",
  "1/eg11/6g13/ddg32/effdffffffffcfffeg27/dfefcffffffffeefefecfffffeffcfffffff7g17/0fff5g",
  "19/ag23/1fffcg25/3fff4fcfffffffffcg13/bg12/bfffff2g16/e3g40/eg12/afffffefffff3g11/dfff",
  "fbg11/9bffffbg35/dfffff99g190/8fffdg17/eg29/dg50/d7ffffdg16/77g26/efffffffecffeffdg28/",
  "7eeg10/6ffeffffffff5g17/5ffdg20/dg23/bg20/dg14/dffffffffdfffffffff7g41/7g25/7g15/7g13/",
  "7g20/77g17/6f7fc6ff6fffffffff6g17/6fffffffffdfff6ff37f7fffffffdg17/deffffffff7g133/dcg",
  "16/cfffcg23/cg17/eg13/efffefffffffdfffdg11/dg134/eg12/7f7g17/eg26/ag16/efefefffffff7a6",
  "ffffefffffeff6g17/efffffff5f7f5g19/77g17/eeg10/77f5fffffff5fff5ffffffffeffcfdffffff6g1",
  "1/dffffbg17/8fffcg23/cg31/cfffcfffffff9fffefdfffffffffdg27/ef5g15/eg23/efeg17/efffff5g",
  "37/bfffeg14/bffefffffffffeg21/abeg10/bffffffffeg26/bffeg13/9fffefffffff4fff5f8ag16/abf",
  "fffffffcfffffffaaffff7fff7ffbffdfffffff4fff4fffffff3fff6ffffffffbffcg127/75ffffbg11/d7",
  "ffff77g17/1g12/7g10/eg29/c7ffffcfffffaffffffffdg20/deffff3ffcg32/9ffffffffdfff7fffffeg",
  "16/dg14/cg31/dfffdg23/dg13/dfff7fffff5g19/5fff5fdg10/"]

/-- Packed bitset 72 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask72 : Nat := sunMask% [
  "g365/dffff5g11/ddg11/6g34/eeg23/dg22/eeg23/7g106/7fffffbffffff7ffffafffffaeg11/eg11/eg",
  "10/aeg22/7g24/eg167/eg43/dfffcg11/efffffefffffefffffff7ff7fffffbffffff7f1fff5fffff5g13",
  "/bg11/5ffffffffaffbg29/3fff5fdfffffffffdg23/7ffffefffff6g72/7g11/7g19/bffdff9fffff3g17",
  "/7g11/7fffffdfffff7g191/9fffdg17/eg13/dfffffffffeg10/dg11/beg22/cfffffdg26/7ff5g32/dff",
  "fff7g20/5ffffffff7fffffdg33/dfffffdg41/eg23/eg11/dg11/dg10/7g83/7g12/7g22/7g14/dffefff",
  "ff6eg55/dff5g14/dffffffffdg134/dfffffffffdfffffffdfffcg23/efdg33/efffffffdfffdg11/dg13",
  "3/bg15/7fbg15/eg25/3g21/efffffff7fffffffffeg19/9fffefffffff1fff5g19/3g11/5g21/dfffffff",
  "5fff5g11/4fdg26/bffbfffdfffffff9ffag24/eg31/dffbcfffffff9fffefdffffffffedg10/5g18/7fff",
  "f5g36/eg17/efffff5g22/cg128/7fffff9g11/5fff5f9g17/bfffffffffefffffffbfffef7g15/ef5fff4",
  "fffffff3fff6g11/cg133/bfffff7fffffdfffff7g59/dg32/dg17/dg47/bg11/dg35/eg32/5fff5g47/5g",
  "19/dfffdfdg10/"]

/-- Packed bitset 73 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask73 : Nat := sunMask% [
  "ffffbg41/dffddg11/bfdg11/bfff9f9g26/dffffffffdg14/d7f5ffffffff9ffddf57355fffff5ff77fff",
  "137g10/bbg16/735g10/bfdfffffff9fffdff7g23/7g13/bg10/3g11/7ffffbfffffbbg10/3fffffbfbg21",
  "/bfffff7ffffff7g11/757ffff7g11/7g16/7ffff5g13/dfffffffff7f7g15/57f7g14/7ff7g14/dff7ffd",
  "g10/dfffff5f3f5fff7f5fffffff5g30/dffdfffffff5d3fdg13/7fff7fffbf7fbffbfffff57fdff5fffff",
  "fff3ff17f1ff37fffff7ffff5ffdffffffffbg14/bff3g14/5ff7ffffffff3fffff5fffffffff7fffffffd",
  "ff5ffdg17/dff55ffffddg16/ddg16/7fffff75fffffffdfffdfffffffdfffdfdfffffffff5g127/5ff55f",
  "f7f77fffffff1fff5ff3f35ffff55ff3fd7f11g10/dg11/bff3g26/1fffdf5dfffffbfd5g10/7ffffff7g1",
  "0/77ff337ffffbffffb3f7g26/7f7g27/bfffff7ffffff3f7ffffffffdffdff7f7g11/1fff3b3ffff75dff",
  "33fffff7g22/3f3fffffbdfffbg183/bbfbfffffffffbg11/bfbg17/bfffbfbg11/bg21/bg10/ddfdffd5f",
  "77g10/57f77f5ffffff7ff7f57ffdg13/dfffffffff7f7g14/5df77fffffff5dffff55g138/77g17/55fff",
  "ffffff357fffbg30/7fffffddfffbfffff37g12/dfffff7fffff5fbffbffff777ffff77fffffffbffb7ffb",
  "f37ffffffffb377ffffffffbg16/bff7fffb337ffffffffbf3g18/7fff3f7g371/7g17/7fbg30/bg20/7fb",
  "g47/dg11/1fff5fffffffff7f5ff77f7f3bffffdfffdffbg17/bffdfbfffff537f5fffffff5fffdf5fff7f",
  "fbff7ffffbffddffdg19/9bfbdffffddffffdff99ffffdffbdg13/bg17/dbfbdfffffff99ffffddfffffbf",
  "ddfbffbff7ff7fff7f7g14/bff3fffff7ffffb7ff33g11/bg11/7f7ffffffffbfbffff7f7ffffffff3bfff",
  "ff7fffffbbg10/d775fdfff7fffffff5ff75f5fff5g13/55g10/dg21/dg19/5fffdf57ffffff7f5fbfffff",
  "7fff7fdg11/5fff5f9fffdfffffffff3fff1f7fffdfffffdg21/dfffffff5f3f5fffffffbfbg11/bfdg250",
  "/5dg16/5dfff7ddfff7dfffffdg11/dg17/7ffff7ddg10/7g22/7ddg44/7f7g33/7g22/7fffff77fffffff",
  "ff"]

/-- Packed bitset 74 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask74 : Nat := sunMask% [
  "g296/bfffffbbg10/3fffffbfbg21/bfffff7ffffff7g12/5g63/7f7g15/dg17/7g44/7g57/7g19/7fffbf",
  "fffffbfffff7ffdg11/3ff3ff9ffbg38/bff7g14/7ff7ffffffffbfffff7fffffffff7g10/7g24/7g40/7f",
  "ffff7g36/7g127/7ff7dg13/1fff5ffbfb5g13/33g10/dg11/bff7g26/bfffdf5dfffffbff5g28/77g44/7",
  "f7g27/bfffff7ffffffff7ffffffffdg19/5fff3f7g39/3f7g245/bg11/bg33/dfffffdg16/77g41/7g17/",
  "dg10/dfffff57g138/77g65/7ffffffdfffffffff7g13/dfffff7g515/7fbg30/bg22/bg47/dg11/5fff5g",
  "15/7fff7g33/dfffffff577f5g11/df5fff7g10/bffffffdg19/9ffbg24/dg13/bg17/dfffdfffffffdfff",
  "ffdffffffffddg10/7g23/3g10/bffff3g11/bg11/7f7g15/7f7fffffffffbg11/bbg10/d77dg23/5g25/d",
  "g21/dg19/dfffdf57ffffffffdfffffff7fffffdg11/5fff5f9g13/3fff3f7g31/dfffffff5f7f5fffffff",
  "bfbg11/bfdg250/5dg16/5ffff7fdg40/7ffff7dg34/7fdg109/7g10/"]

/-- Packed bitset 75 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask75 : Nat := sunMask% [
  "g133/dffdffffffff9ffddg19/9g13/bg17/bdg12/dfffffff9g55/bg42/bg171/dg10/dfffffffffdffff",
  "fdg38/dffdfffffffddffdg37/dg11/bffbffbffbg56/dg11/bfffffdg275/9ffffffffbdfffffdfffffff",
  "9g11/dg41/dfffdfdfffffffffdg148/bfffffbg47/bg191/bg47/bg50/ddg76/ddg11/dffffdg159/dg53",
  "/dg35/dg565/bg185/9ffbdffffddfffffff9fffffffffdg35/dfffffffdfffffdffffffffddg31/bffbg1",
  "0/bfffbg35/bfbg15/bg13/bg510/ddffffdg47/ddg35/dg120/"]

/-- Packed bitset 76 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask76 : Nat := sunMask% [
  "g49/dg32/dg26/dffffffffdg14/dffdffffffff9ffddf5ffd5fffffffff7fff1f7g29/3dg12/dfffffff9",
  "fffdg26/7g36/7g28/bfbg21/bfffff7ffffff7g18/7g47/dg28/7f7g38/dg10/dfffff5f7f5g13/7g30/d",
  "ffdfffffff5d7fdg13/7fff7fffff7ffffbffffffffdff5ffffffff3ff17f3ff37g13/dg41/7g11/3fffff",
  "5fffffffff7g265/3fff7ffff35g11/7f1g11/dg41/3fffdf5fffffffff5g136/7g11/3fffff3g47/bg239",
  "/bg50/d5ff7g13/77g14/7g44/dg10/5dffff57g211/ddfffbfffff3g19/7fffff5g509/7fbg51/7fbg47/",
  "dg11/dg19/7fff7fffffdg35/777fffffffff7fffff7g14/bg26/9bfbdg13/99ffffdfffdg35/dfffffff9",
  "bffffddfffffffddffffbfffffffff7g19/3g10/bffff3g11/bg24/bffff7g11/bg12/bg19/7g13/7fff7g",
  "13/7g53/7fffff77ffffff7f7fbg27/dfbfffdfffffffffbfffbg33/dfffffffffbfdfffffffbfbg11/bfd",
  "g268/7ffff7dg23/dg22/7ddg33/7ddg80/7g22/7fffff77fffffffff"]

/-- Packed bitset 77 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask77 : Nat := sunMask% [
  "g133/dffdg32/bg13/bg17/bdg12/dfffffff9fffdg40/bg53/bg47/dg226/bffffffbffffffffdg11/bff",
  "bffbffbg38/bffbg26/bfffffdg257/dffdg14/9fffffffffdg13/bg11/dg11/bffbg26/bfffdfddffffff",
  "fddg165/bg228/bg47/bg11/bg32/ddffffddg77/dg16/ddg174/bg37/dg35/dg511/bg53/bg47/dg11/dg",
  "65/dg11/dg20/bffdg23/9ffbffffffdg17/dg13/bg20/bdfffffffdfffffdfffffffffdg34/bg10/bfffb",
  "g35/bfbg15/bg13/bg153/bg13/bfffbg33/dg11/dfffffffbfbg11/bg252/dg17/dfffffddg46/ddg35/d",
  "g120/"]

/-- Packed bitset 78 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask78 : Nat := sunMask% [
  "ffffefffffffffafeg26/cffeffddffffceffffefffffeafefffffffff9g10/cdg11/8ffffcfffffeefeg1",
  "22/afefffefaeffb2fag26/afaeffef7fffaaffffef2affaaaeffaafffffb3bffffffffe7efffffeffffaf",
  "fffe3ffffe66fffffeedff766dg23/eg14/dg12/777fffeeeffff75g14/dffdfff775ffdefcff7fffffffe",
  "efcfeacf7fafeffcfaefffffffdeaaffcefag14/47ffff4ff2fffffffffeaeeffffffffdbbfffffffffd3f",
  "dfffffff7effeffcff6fffaecf9ffbff6ff7ff9ff2ffffffff2ff26f8ffaefffffff2ff6ff8fffff2ff2ef",
  "4ff66f9ffeef2ff66g10/eef4ff37fffffff1fffefffffffcfff6faffaefeff6g14/afffeffffbg14/bfff",
  "fffff3ffeff27g10/7fffff37fbffag11/bffffffefefffefeffe6g127/6ff6dffff37fffffff0fff5ffff",
  "bdfffffff8ffe7f8fffffcff6df4fff7ffffeff0ff6dg23/7f3fffdf4fffffcffe5g16/a6ffffffffabaeg",
  "13/6f3f7f237fff2af2ff6f766feffeeffff66fffffffbffaff6bffffffb7ff7abfeff2ff6fe23e6ffffff",
  "fedffcfb1f6ffffffff93f7ffabfeffffffff8g11/bbf6efefffffc9feef89f6cff5f7dg17/cg13/c7ffff",
  "8fffeff027ff94ff6fffffffa0af6fafffefffffffefff6ff9ffffaafffffff7g15/777ffffafffd9377ff",
  "f676fbbafefe2ff6fffffff8ffeffffffdffffbffffffff8fffcg13/8fffefffffff8ffffffffaefcffeef",
  "9fffdffffbfffffag12/cf9fffcg13/efefff6c76fff5f77g25/7f777feffffffef6ef7f766feefeeffcf7",
  "6g14/df7ffff6fff7c6fff6fffefe66eeffffefff026fff3f67ffffffff0ag17/77fff5g12/677ffffffff",
  "af7g15/5677fff2f7ffffffff1fffff67e7fffffffff37dffff7g28/bf7fff7ffffff7dfffffffffbfffff",
  "f75fff775fffbfffff37ffff377fffffdfffff7fffff5f9feaffe666ef93f37fffffffffa26fcabaefffff",
  "ffff276ff3ffff8afaeg13/8ff66ff3337fffffffdbf3ffffffff9f3fffd2ff6fd73f7g121/dfffdf6cf6c",
  "fdeffeg13/cffecg13/cdfffffff7ff4ff7efffeeef4ff6cfff7fffffffffefefefffe7ff5f7fdfffffffd",
  "f7fdg121/affffffb3fffbaff6ffffffffbbf6fbg11/afbfeg13/7fbf7g15/7f7fbfffffefffefff3g10/a",
  "ffefefff6fffeg13/efffffff56ef4g13/7f6fff57ffffdfffcfffffffdeefef5effcff77f5fffffff577f",
  "5fffeffffeffcf5fff7ff6ff4f8feaeffcfecfbffbg14/8afacfffffffdfffff89ffff8efacfefefefffff",
  "ff8ffeeg13/cfefcfffefcf9bffcfd9ffffffeedffffbdfffa6ffffff7fffffffffef6ffffeg10/a67g16/",
  "26ffffeeffff7cg10/aefffe75fffa34g11/6fffbecfffffff6766efbffb7g14/bfaefffffffefeeff7f7f",
  "ffffffff6ff26fabeeefabfefffbfbffbffaeff36f7fff7f7f7f7fff73ff7fe36e6fafefef7afeef99feef",
  "ffffff4cee4f9bfbdfffffff0f2f7f0f7fff8afacfffffffafbeef4ffe4ff9fbdfffeeef492b4fffabffbb",
  "afef6fff6fcaafcg244/acg20/ce6efffbfcfffffffffeeeg10/afffff3fff9bffffff6cfff7fffffaafff",
  "9a7ffff33cff9g12/6ecfefefefe6eeeg19/effeeg13/7fffffeeffefffffffffeeefeefe6ff7ff7g15/ef",
  "ef7fefef77fffffffff"]

/-- Packed bitset 79 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask79 : Nat := sunMask% [
  "g247/efefffb7g30/bg10/effffef6fffaaaffffbfffffb7fffffffffefeg10/affffeffffffeffffffffd",
  "fffeg25/eg14/dg14/7g11/5g17/dffffffffdefcg26/cffeffffffffeeffffeg36/efeffffffffdg23/ef",
  "ffffdg44/eg23/eg11/efffffeg67/afffeg19/bg11/eg45/eg139/6fffffffff7fffffff0fff5fffffdg1",
  "3/ag11/4fff7fffffff0fffdg25/3fffffcg36/ag22/e3fffffeffff7g29/eg12/afffffefffff3g11/dff",
  "ffbg11/9bffffbg35/dfffff99g53/eeffffeffefffffffaaefeg17/effbfffffeg30/bg15/bbefeg13/dg",
  "23/cfffdg17/eg17/efefffefffffdg29/eg19/6c7ffff5ff7g49/eeffeffdff7g25/7e6fffeffffff6g11",
  "/0ag16/4eg22/5g12/eg10/bg18/eg16/dfffff7g12/7g41/7g25/7g15/7g53/ef6fceffefffffffff2fff",
  "fbfffffeg16/cfff6ff37f7fffffffdg13/7fffdeg134/df6ffffffeffeg13/efffcg25/6fffefffffff6f",
  "ffcg13/efffefffffff7fffdg145/beff7g11/6fbg13/bfeg13/7fff7g25/efffeg14/eg26/efffffff57f",
  "f5g15/efff77g17/eeg13/dfffffff5fff5ffffffffeffcfdffffff6g11/cffffbg17/8effcg13/adfffff",
  "effcfefffefffffffcfffeg13/cfffcfffffff9fffcfddg18/efffffff7fffffffffef6g15/eg19/6fffff",
  "eg17/efffff5g37/bfff7g14/bffefffffffffefff7f7fffffffff6fff6fabeg10/bffffffffeg13/7f7g1",
  "0/bg11/affff9fffefffffff4eff4f9bg16/affffffeffcfffffffafffff6fff7ffbffdfffffef4fff4fff",
  "ffffbfffeffffffffbg270/efefffffeg32/bbg11/7fffffbfffffbg33/eeeg21/efffeg13/7fffffffffe",
  "fffffffffefeffffffff7g22/7fffeg12/"]

/-- Packed bitset 80 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask80 : Nat := sunMask% [
  "g49/ddffffdg24/9g23/9ffffdg144/7g30/bfffff7g28/b7bg21/bfffff7fffff77g129/7ffffffdg10/d",
  "fffffdg17/77g29/dg12/7fdg14/dff7g10/bfffff7ffdff7ffffffff3ff37fbffbg11/7ffdg44/77fffff",
  "ff1g15/7g10/7g71/7g36/7g127/7ff7dfffff7fffffff1fff5ffffbdg11/7f9g11/dg11/dg29/3fffff5g",
  "141/dffff7ffffffff9ff7ffbg41/dg63/7g11/7g17/7g32/777g10/7f7g106/bg44/7df7fff5f77g28/77",
  "g26/dg19/7ffffffff7dffff7g18/dffffffff7g32/dg59/7fffff7ff7fffffffff77g40/7fffffffdg23/",
  "dfffbfffff3g19/7fffffffbffbffff77fffff77g10/b7ffbbbg10/377ffbfffffbg23/b7b7g10/7ffffff",
  "ffbfffffffff7fff3f7g155/dg67/7g165/7fbg51/7fbg59/dfffdg15/7fff7fffffdfffdg23/dfffffff5",
  "f7f5g11/df7fff7ff7ff7ffffbfffdg22/9bfbg14/99ffffdg17/dg29/9bffffddg13/bfffff7g34/b7g47",
  "/7g34/77ffffff7g31/7g53/7fffff77fffff77f7fbfffff7fffffdg11/5fff5f9bfbdfffffffff3fff1f7",
  "fffdfffdg20/9fbdfffffffff3f5fffffffbbg11/bbg270/7g52/7g12/7g22/7g82/7g22/7fffff77fffff",
  "ffff"]

/-- Packed bitset 81 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask81 : Nat := sunMask% [
  "g14/efeg26/dfffffddffffceffffeg18/bg10/eg12/9ffffcffffffefeg128/efefffb3fbg26/afbeffef",
  "7g11/7g16/bg10/efeg10/ag11/eefffffffdfffeedg23/eg27/777g11/dg21/777fffffcg10/eg15/dg65",
  "/dg29/dg10/dffbff6ff7ffdff3g11/36ffffbefffffff7ff7ffdffffffff7ff6ff76fffffffefffeg11/e",
  "g13/5g17/bffffffffeg14/afffeg19/bffffffff7ffeff67g41/efeffffffffeg128/6fffdfffff7fffff",
  "ff2fff7ffffbdfffffff8fff7f8g11/4fff7fffffffcffedg25/3fffffcg146/effffffffbbffffbbfefff",
  "fffff9g11/bbfeefeg11/cfffcg50/82fffffff7fffffffa0af6fbfffefffffffefff6ff9ffffaafffffff",
  "7g17/7ffffbfffffbfffffffffbbffefeeg10/dfffffffffdg13/eg17/cfffefffffffcffffffffeefffff",
  "ffdfffdg10/ag14/dfffdg20/cf6fff5f77g27/777g26/dg24/7ffffc7g10/6eefffffffff826g15/0ag18",
  "/7fffdg12/67g28/efffff3g10/dfffff6feg122/9g11/9bf77fffffffffae6fdefeg10/276ffbg22/cffe",
  "effbff7g19/9f7fffdeffffffbg127/df6ff6cfffffeg17/dg22/7ff6ff7eg10/eeg13/efefeffff7ff7g1",
  "65/6fbg11/afffeg13/7fff7g17/7g26/eg34/76ff6g19/7g23/dfffcfffffdg20/effcffffffff6ffff9f",
  "fbfffcfecfbffbg14/defecfffffffdfffff89ffffaefecfefffefffffffcffeeg25/9bffdfddffffffeef",
  "ffffbdfffb7g16/efeffffeg10/a6g17/2eg11/eg10/befffffffffbbg17/effffffff6f66g32/efeeff7g",
  "11/eff6g23/eg10/7fff7f7g11/eeffbffffffafeff99ffefffffff6cff6f9bfbdfffffff0fffff8fffff8",
  "ffecg13/cffedff9ffdffffeefeffffffffbffbfffeffffffffag269/ee6efffffeg22/efffff7g23/eg10",
  "/77g16/eeffffffffeeeeeg22/eeg13/7fffffeg17/effeeff7ff7g19/7fffeg12/"]

/-- Packed bitset 82 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask82 : Nat := sunMask% [
  "g296/affffff2g10/bfffffb7bg21/ag11/effffffffdffff7dg23/eg14/dg25/7g18/dg22/eefffffdfff",
  "fffffdg65/dg12/3g16/dffffffbg12/7g17/2fffffaeg22/2eg16/6g17/7g24/7g10/7g14/efffeg31/eg",
  "45/efffffefffff6g127/7ff7dg13/0fff5ffffbdg13/8g11/4fff7fffffff8ff6g26/3fffdfcffffffffe",
  "5g16/efffffffffafag27/ag19/6g27/afffffafffff3g11/dfffffffeffffffff9bf7ffbffeg23/6ffeg1",
  "1/89f6g188/bfffeg17/eg17/eg16/bg44/7d77fffdg30/7fffeffffffef6eg14/dg19/7ffffffff7eg11/",
  "6g11/dg17/9g23/5g14/7ffffffffbg35/9fffff7ff7fffffffff77g40/7g24/7g16/77g34/77g17/26fda",
  "faefffffffff2g10/afag14/cff6fffb737g10/7g14/daffefffbf7g125/dg29/cg25/efffefffffffeffe",
  "g14/efffeg11/dg11/dg129/7g19/6fbg15/eg13/7fbf7g25/efffeg14/ag26/efffffff5fff5g15/6fff5",
  "g33/dfffffff5f7f5ffffffffeffcfdg18/dffdg19/9efadg20/efacfefefefffffff8ffeg14/cfffcffff",
  "fff9fffffddfffffffedg10/7g18/eg15/eg19/eg23/efffe7dg17/effffecfffffffff77g23/eeg13/7g1",
  "1/efff6fffffffeffeg12/eg13/7g14/eefffffff7fffffdffeefffffff4ffe4f9g13/2fff8ffffffffecg",
  "13/effeffffffdfffefef4f2f4fffffffbfbfefffffffffbfcg245/dg20/df7efffffcfffffffffefeg10/",
  "eg17/7ffff7fffffeg16/dg13/ecg35/eg20/effeg20/7g22/7fffeg12/"]

/-- Packed bitset 83 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask83 : Nat := sunMask% [
  "g136/dff3g11/5ff57fffff7fff3fff7f7fffffffff7f3f7f9g13/35g20/bfffffdf7ffffffdg23/bfffff",
  "bg11/eg16/bfffff3ffffffag11/bg22/bfffff7fffff7ffffffcdffff5fffffefffffddffff6ffffffeg1",
  "6/eg17/eg24/5g17/4ffffeeg23/7g11/7fff7f7g69/3f7fffbffffffafffff7g17/2fffffaefffff6ffff",
  "feffffeffffffeg10/aeg22/7g18/6ffffe6g127/dg27/cg11/eg17/eg25/dfffcg11/efffffefffffefff",
  "ffff5ff5g12/5f1fff5fffff5ffff77fffbfff3ffaffffffff5fbf7ffffaffbg29/9fbfdf5ffffffffc5g2",
  "3/7ffff67ffff6fffff6g24/7g53/7fffffffdg17/5ff5ff7ff7ffff75ffffbfff7f77ffffffff7f7fffdg",
  "49/3g141/bfffffbfffeg17/effffeg12/efffffeg10/bg11/beg21/beffffffff7f7g21/7ff5ffff7ffff",
  "f7g17/7fffdg26/5ffffffffdfffff5fffffff7g25/dg17/eg23/efffffeg23/eg11/dfffffdfffffdffff",
  "fdfff77g24/dfffffdg10/7ffff7fdg11/dg11/dg10/7g12/dfff7f5g15/75g17/06ffff26ffffdffff3g1",
  "1/bfffff3f6g28/5g16/bfffff7d7g377/eg11/6fbfffffff7fffffffeg15/bf6fffffffbg13/bfffffffe",
  "fffffffffbfefff3g21/dfffefffffff1fff5g11/dfff7fef3g11/5f7f7g17/dfffffff5fff4fffffffdff",
  "fcf5f7f5g10/9efdg11/bfffdfffffff9ffafffffccg17/cfffffeg16/9ffffffffdff9cfffffffdfffefd",
  "fffdffffcdg10/7fffffeffffffff3fff6ffff76ffff66fffffff3ff3ffffffff7fff6ffffbefbg15/efff",
  "ff7fffffffbg14/eeg125/ef7fffffdfffefffffff5fff4f9fffffffff4fff3fff3fffffff7fffffffefff",
  "ffefffffffffbfffffffef5fff4fffffffbfbfefffffffffbfcg139/7fffffdfffff7g13/bfffbf7fffffb",
  "fffff3g17/7g27/dfbg18/5g11/dfffff1g10/7effffbffffffbffff7g12/bg10/39ffffbg17/bg11/3g33",
  "/dg13/7g21/dg13/7g21/dfffff5g10/"]

/-- Packed bitset 84 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask84 : Nat := sunMask% [
  "g280/eg22/7ffffffeg54/dffff5fffffefffffddg11/eg16/eg17/eg24/dg17/effffeeg23/7g11/7fff7",
  "g90/7g17/2fffffaeg11/effffeffffffeg10/aeg22/7g24/eg167/eg43/dfffcg11/efffffeg13/7ff5g1",
  "2/5f1fff5fffff5ffff7ffffffffbffaffffffff5ffffffffeffbg29/9fffdfdffffffffcdg23/7ffff67f",
  "fff6fffff6g78/7g25/5ff7ff7ff7fffff5ffffffff7ff7ffffffff7fffffdg197/bg21/eg23/eg22/beg2",
  "2/eg144/dg47/eg23/eg11/dg11/dfffffffff77g46/7g36/7g34/75g17/27ffff26ffffdg22/7g30/5g23",
  "/d7g389/7fbg15/eg25/bg21/eg37/dfffefffffff1fff5g19/3g11/5f7g19/dfffffff5fff4g11/cfdg29",
  "/bfffdfffffffbffafffffeg18/cg31/dffbcfffffffdfffefdffffffffedg10/7g14/3fff7ffff7fffff7",
  "ffffffff3ff3ffffffff7fffffffffefbg15/efffff7fffffffbg14/eg128/7fffffdg11/5fff5f9g17/bf",
  "ffffff7g33/5fff5fffffffbg15/dg139/7fffffdfffff7g17/bf7g11/7g66/5g11/dfffff7g23/bffff7g",
  "12/bg10/7dg68/dg71/dfffffdg10/"]

/-- Packed bitset 85 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask85 : Nat := sunMask% [
  "g136/dffbg25/bg17/bg17/bdg20/bg146/dg11/ddg71/dg141/bffffffbg23/bfffffbg332/dffdg12/df",
  "9fffdfffffdg13/bg11/dg11/bg29/9fffdfdffffffffddg160/dffffbg213/bg62/bg11/bg134/dg165/d",
  "fffffdg41/dg46/dg23/bfffffdffffbg567/dg11/9g15/dfffffffbg33/dfffffffdfffdg11/dfdg14/bf",
  "fdg11/bfffdfffffffbffbffffffdg17/dg31/dffbdfffffffdfffffdfffffffffdg25/bg23/bffbg20/bg",
  "29/bg149/dg11/dfffdf9g13/bfffbg41/dfffdfffffffbfbg11/bg252/dg11/dg59/dg157/"]

/-- Packed bitset 86 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask86 : Nat := sunMask% [
  "g280/eg22/3g66/5fffffefffffddg11/eg59/dg22/eeg23/7g11/7fff7f7g88/7g17/2fffffaefffff6ff",
  "fffeg11/eg34/7g272/5ff7g12/df1fff5fffff5ffff77fffffffbg11/5fff7fffffffbg29/bfffdfdffff",
  "ffffe5g23/7ffff67ffff6fffffeg24/7g53/7fffffffdg17/dff7fffff7fffff5g218/bfffffbfffeg17/",
  "eg17/eg16/bg11/beg22/effffffff7g23/7g71/dfffffdg33/dg17/eg77/dfffffffff77g83/7g34/75g1",
  "7/26ffff26ffffdffff3g48/5g23/d7g377/eg11/6fbfffffff7fffffffeg15/bf7g29/eg37/dfffefffff",
  "ff1fff5g11/dfff7fff3g11/5f7f7g17/dfffffff5fff4g11/cfdg17/dg11/bfffdfffffff9ffafffffedg",
  "17/dg31/dffbdfffffffdfffffdffffffffedg10/7g14/7fffeffff7fffff7ffffffff3g11/7fffeg23/eg",
  "13/bg14/eeg127/7fffffdfffefffffff5fff4f9fffffffff4fff3fffbg15/eg23/ef5fff4fffffffbfbfe",
  "g11/cg250/5g11/dfffff7g16/bg35/39ffffbg17/bg59/7g74/"]

/-- Packed bitset 87 in the quad geo6r01pos x certificate. -/
noncomputable def certificateQuadGeo6R01PosXMask87 : Nat := sunMask% [
  "g136/dg34/7g11/3f7g15/bdg35/dg41/eg16/bg12/eg34/bg24/5fffffefffffddg11/eg16/eg17/eg24/",
  "dg17/effffeeg23/7g11/7fff7f7g69/bg18/7g17/2fffffaefffff6fffffeffffeg17/aeg22/7g272/5ff",
  "5g12/5f3fff7fffff5ffff77fffffffbffaffffffff5ffffffffaffbg29/9fffdg10/cdg23/7ffff67ffff",
  "7fffffeg24/7g53/7g28/7fffff7fffff5ffffbffffff7g10/7g201/bg21/effffeg18/eg10/bg11/beg22",
  "/eg144/dg17/eg65/dg11/dfffffffff77g24/dg35/dg11/dg10/7g34/75g17/2fffff2fffffdffffbg11/",
  "bfffff3g30/5g16/bffffffdg378/eg11/7g17/eg17/7g29/eg37/dfffefffffff1fff5g11/dfffffff3g1",
  "1/5f7f7g17/dfffffff5fff4g11/cg19/dg11/bfffdfffffffbffafffffedg17/dg22/bffffffffdffbdff",
  "fffffdg14/edg10/7fffffeffffffff3ffffffff7effff6efffffff3ff3ffffffff7fffeffffbefbg29/bg",
  "14/eg128/7fffffdg11/5fff5f9g13/bg11/7g23/bfffffffff5fff5fffffffbfbg153/7fffffdfffff7g1",
  "3/bfffbfffffffbfffff3g17/7g29/bg18/5g11/dfffff3g10/7g12/bffff7g12/bg10/39ffffbg17/bg81",
  "/dg35/dg16/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R01PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R01PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R01PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R01PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R01PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R01PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R01PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R01PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R01PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R01PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R01PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R01PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R01PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R01PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R01PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R01PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R01PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R01PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R01PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R01PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R01PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R01PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R01PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R01PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R01PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R01PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R01PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R01PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R01PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R01PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R01PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R01PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R01PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R01PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R01PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R01PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R01PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R01PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R01PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R01PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R01PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R01PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R01PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R01PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R01PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R01PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R01PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R01PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R01PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R01PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo6R01PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo6R01PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo6R01PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo6R01PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo6R01PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo6R01PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo6R01PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo6R01PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo6R01PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo6R01PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo6R01PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo6R01PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo6R01PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo6R01PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo6R01PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo6R01PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo6R01PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo6R01PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo6R01PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo6R01PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo6R01PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo6R01PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo6R01PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo6R01PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo6R01PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo6R01PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo6R01PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo6R01PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo6R01PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo6R01PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo6R01PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo6R01PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo6R01PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo6R01PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo6R01PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo6R01PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo6R01PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo6R01PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [60, 27447, 9105, 22307, 27589, 214795, 22526, 22569, 54846, 103804, 134126, 83115, 75797,
    31004, 48190, 27653, 31569, 214803, 22590, 49484, 99542, 75620, 214818, 50901, 214835, 75558,
    131569, 50852, 48238, 214848, 75671, 214870, 277, 63268, 104158, 214892, 206056, 86262, 423,
    53973, 38331, 214905, 27953, 55103, 158901, 158971, 114078, 214917, 183139, 214934, 214957,
    9908, 31437, 9752, 172705, 214975, 100743, 214981, 63536, 215006, 164364, 27819, 55157,
    215022, 34254, 215033, 215051, 215065, 146742, 111093, 215074, 37869, 38765, 215098, 64750,
    1325, 120587, 1417, 175462, 1239, 63837, 170380, 41363, 23046, 100945, 91048, 55993, 131771,
    120248, 76752, 100810, 2130, 85893, 80802, 31380, 109652, 196726, 215114, 215129, 50923,
    215141, 48455, 690, 960, 104929, 104948, 135059, 31302, 215162, 64024, 1085, 55657, 23914,
    64046, 114103, 32197, 85907, 144749, 10517, 76535, 104440, 80756, 32166, 215178, 127984,
    80418, 86675, 82241, 51280, 1666, 87097, 23294, 91794, 144012, 173162, 103480, 136208, 87374,
    170994, 54044, 215185, 215215, 88867, 89319, 127393, 30133, 93591, 188752, 38694, 92836,
    105088, 11155, 48511, 215223, 92568, 215236, 183032, 215258, 65175, 171051, 118021, 215270,
    215285, 28857, 215300, 12094, 91948, 195289, 215321, 3467, 185920, 11758, 215340, 215351,
    215366, 127828, 112279, 101236, 215381, 12502, 89712, 1751, 215395, 93579, 147057, 215417,
    215437, 133709, 35932, 28866, 41436, 23633, 2383, 23767, 56773, 215448, 195414, 165336,
    131843, 56786, 88905, 131927, 2009, 203869, 48527, 215463, 215478, 56856, 11632, 147131,
    215498, 56913, 41692, 161643, 57012, 130326, 215508, 197706, 29048, 215523, 188717, 215551,
    104749, 65603, 32398, 112748, 215566, 138677, 195484, 202694, 171401, 4110, 173278, 211924,
    122508, 215575, 100055, 215599, 200950, 175477, 67327, 118423, 165889, 106793, 143437, 77058,
    43049, 128657, 92519, 215605, 173691, 64855, 159369, 65625, 64937, 215619, 215632, 215648,
    83652, 215667, 121315, 65390, 162528, 215684, 48411, 200305, 191826, 50663, 215702, 145823,
    162644, 152004, 215721, 155595, 198189, 215735, 183892, 37391, 66664, 92972, 215757, 106027,
    25579, 12584, 105243, 215766, 147580, 58148, 189110, 135184, 186207, 192296, 215786, 92347,
    101274, 215792, 215814, 106153, 93156, 68542, 145976, 211081, 32045, 2911, 215833, 166835,
    175762, 215853, 215868, 215874, 215895, 94219, 171414, 153373, 148139, 215905, 115360, 68799,
    166914, 35408, 24133, 78601, 93992, 36442, 13779, 25820, 24767, 215927, 24846, 30280, 122643,
    93311, 215943, 123257, 42970, 110308, 93349, 78701, 66355, 92493, 32087, 175862, 67396, 4756,
    122816, 77817, 67475, 181880, 12916, 185421, 91156, 78810, 14171, 138339, 215961, 181639,
    3350, 207389, 215970, 175649, 152729, 161631, 200324, 190250, 32301, 115124, 15296, 112652,
    68497, 31967, 39498, 93106, 110126, 215990, 138579, 216011, 93842, 87537, 216029, 216044,
    110188, 216050, 13575, 59051, 216076, 78504, 156329, 138948, 121802, 144759, 133765, 106553,
    216085, 42816, 78638, 32526, 13890, 81007, 201597, 216103, 68841, 89877, 216120, 42009,
    216138, 67593, 209199, 154136, 78246, 128196, 132346, 136271, 195436, 203690, 185975, 147857,
    137843, 24560, 185697, 57343, 94184, 216158, 191373, 216162, 105416, 113875, 161745, 216185,
    210643, 216200, 68235, 77718, 114925, 198085, 130141, 90435, 192403, 207549, 216223, 216227,
    216242, 216269, 192464, 192482, 216280, 113081, 216303, 115740, 101913, 139130]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [69265, 69281, 216315, 69368, 94440, 107068, 186355, 34049, 216333, 216347, 161957, 216356,
    216375, 216392, 189207, 94518, 5066, 216409, 69534, 216420, 216442, 216448, 171758, 216476,
    69703, 216481, 216505, 171807, 53554, 116281, 216521, 195586, 216537, 49803, 216554, 44219,
    216569, 5274, 70069, 212171, 216585, 216606, 16281, 216609, 26051, 216631, 216653, 116539,
    216656, 32745, 107448, 159995, 216680, 216695, 70235, 149017, 216713, 216731, 26114, 186495,
    216740, 216761, 216781, 216797, 208130, 216813, 216820, 216843, 216848, 172957, 216875,
    216883, 44590, 216906, 216922, 116889, 216932, 139859, 216944, 162902, 149417, 216966, 216987,
    186751, 217001, 217009, 217039, 217043, 17278, 217059, 217083, 217088, 217105, 217132, 45204,
    217137, 217159, 204546, 217171, 144617, 6612, 217191, 217208, 217228, 217242, 217252, 217266,
    217287, 217305, 217316, 71689, 26384, 217343, 217355, 217365, 146530, 123911, 161464, 217377,
    217401, 217414, 217429, 17861, 135540, 217443, 217468, 217472, 217496, 217514, 193773, 95620,
    45734, 217527, 79316, 18022, 72063, 217543, 217566, 45808, 204706, 168127, 26562, 217569,
    217598, 217600, 30675, 217618, 217645, 217654, 72212, 217667, 217689, 189950, 217700, 132926,
    79374, 217713, 174591, 217741, 168358, 26631, 217744, 217761, 187310, 217784, 217800, 217810,
    135615, 217828, 217841, 206247, 124525, 217857, 141088, 217876, 217896, 217917, 217929,
    217950, 8011, 8074, 61161, 217962, 46419, 19129, 217972, 154935, 8210, 217993, 218002, 218023,
    183119, 218039, 218049, 8362, 19320, 61505, 125319, 218076, 218083, 46694, 182588, 218103,
    218122, 218137, 19444, 135782, 218146, 218164, 84979, 73164, 218190, 218203, 19560, 195898,
    84999, 128972, 218214, 218228, 218250, 218269, 19845, 218274, 218291, 49206, 218307, 134518,
    141626, 218325, 47132, 141695, 218339, 218357, 125880, 218374, 218388, 218413, 218421, 218444,
    218450, 218477, 90848, 97184, 218495, 218497, 218512, 61747, 8895, 218533, 8919, 73640,
    218553, 218565, 27011, 218581, 218604, 218612, 53830, 158833, 180162, 218635, 218653, 20305,
    218663, 218676, 218692, 73878, 218714, 218722, 20347, 218745, 218763, 218777, 218787, 218806,
    143844, 218829, 214217, 62416, 218842, 218848, 218879, 218894, 218896, 218915, 108554, 218939,
    218954, 62564, 218960, 47502, 218983, 49290, 219006, 108698, 219018, 219027, 213482, 74669,
    219045, 219060, 27190, 21374, 219072, 219092, 219113, 142452, 219124, 184976, 219137, 219153,
    219176, 219196, 219210, 173020, 75000, 219221, 219241, 172652, 219262, 29696, 219278, 29720,
    142781, 219286, 188464, 183781, 99496, 219307, 219327, 200094, 188535, 136091, 219332, 48098,
    219351, 219371, 126969, 49431, 210742, 98380, 219386]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [26, 22264, 219398, 29816, 52900, 52518, 50712, 48195, 219412, 50758, 219439, 22461, 48174,
    31052, 91433, 127122, 52735, 40861, 9205, 219447, 34211, 50781, 75609, 75582, 83084, 219469,
    9331, 240, 27682, 9489, 383, 82154, 63256, 209083, 201529, 152865, 170090, 623, 23224, 54848,
    22402, 30003, 54945, 31105, 219475, 75692, 146654, 188627, 154030, 219489, 219513, 49586,
    75984, 9534, 111536, 109532, 34766, 173146, 146760, 219526, 83572, 219548, 131086, 41275,
    119577, 10706, 161224, 219552, 954, 82216, 54970, 40415, 41117, 56016, 219575, 11000, 10682,
    64307, 28449, 211762, 134108, 55599, 127537, 160937, 55611, 219594, 1463, 1615, 56038, 55889,
    76268, 23277, 82232, 219610, 146808, 89916, 154158, 98600, 219626, 164719, 1441, 1263, 32186,
    160499, 1271, 55765, 53032, 219638, 89698, 219652, 145533, 56176, 104404, 219667, 206003,
    219681, 89297, 91713, 88451, 170536, 196250, 13775, 43638, 43697, 102776, 136960, 1038, 55752,
    219706, 114125, 144703, 197781, 197797, 64783, 92024, 181463, 160553, 219725, 219738, 48495,
    219748, 101004, 41559, 219768, 131758, 11620, 42117, 56816, 219790, 188769, 219804, 219814,
    134631, 128173, 11935, 171335, 115256, 198278, 219827, 209139, 58956, 207484, 102257, 165693,
    219852, 88575, 219869, 214436, 219873, 219902, 12733, 51598, 68193, 200424, 177092, 156395,
    143409, 14985, 195535, 91142, 52140, 114950, 54680, 191821, 219911, 104387, 112224, 77176,
    120593, 55970, 80778, 10164, 23348, 40456, 76038, 31330, 152029, 219922, 64206, 64521, 23133,
    170389, 88678, 214610, 144475, 11136, 219945, 11182, 219960, 33893, 219983, 24329, 80654,
    101460, 65186, 11542, 67600, 41542, 219999, 65267, 89758, 220008, 166059, 143180, 220025,
    196284, 220035, 1949, 101028, 25229, 65844, 31873, 220060, 80471, 145882, 25257, 3486, 56385,
    220070, 197958, 220082, 220109, 98710, 81293, 39304, 206378, 11887, 118059, 220120, 137820,
    175699, 220128, 220157, 220162, 165567, 211333, 128395, 220188, 209315, 58973, 48779, 220197,
    166860, 3961, 166893, 4662, 220211, 220238, 78480, 220251, 146020, 161807, 220271, 220276,
    220289, 137899, 121833, 66279, 110272, 101355, 48883, 14915, 171591, 29296, 220319, 220329,
    201582, 220342, 114837, 28686, 13923, 81015, 105706, 105719, 24148, 166653, 15061, 58589,
    84391, 128604, 39668, 220366, 220373, 202625, 30298, 30123, 135376, 159657, 220393, 88580,
    68897, 220410, 212087, 44147, 113182, 220424, 220437, 220460, 220472, 149075, 220491, 220505,
    220521, 220528, 149098, 220547, 107616, 220574, 162030, 167697, 220583, 220600, 220612,
    220629, 220641, 220666, 220676, 220690, 6952, 220713, 220731, 171983, 220737, 220753, 220773,
    220785, 220815, 220821, 71992, 7267, 172121, 18082, 220842, 220856, 220866, 220887, 220907,
    179095, 220916, 95697, 212738, 220940, 158044, 220957, 220963, 220982, 220994, 194138, 168621,
    221019, 153226, 221025, 221055, 73092, 221066, 221084, 8542, 158652, 221094, 221111, 221131,
    221136, 221160, 221172, 130800, 221190, 33264, 221202, 221230, 20245, 206901, 8965, 128991,
    221237, 210724, 173054, 98042, 221263, 221266, 117595, 221291, 221307, 221322, 88289, 142855,
    221334, 200096, 221352, 221368, 33509, 221386, 29804, 221405, 221417, 221433]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [75385, 54779, 9234, 100684, 63374, 55024, 127, 80349, 9194, 221441, 37855, 104109, 50971,
    221465, 10630, 80440, 10469, 221474, 50303, 733, 221496, 221514, 51662, 76603, 170988, 64697,
    75983, 76157, 100266, 55368, 213739, 89929, 221533, 221546, 170576, 166733, 221563, 221583,
    221590, 114401, 42299, 131973, 221612, 56610, 89025, 221630, 221647, 57616, 221652, 221670,
    221685, 88650, 221704, 221726, 191517, 81978, 221743, 221752]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [47, 221761, 75429, 34151, 9194, 221441, 38382, 27676, 37272, 37562, 209091, 200145, 221776,
    23362, 221806, 68073, 120330, 37608, 109684, 10902, 80614, 28788, 12128, 185225, 161601,
    137498, 221810, 50359, 221824, 25666, 221846, 37450, 191970, 67040, 221864, 177060, 221885,
    221902, 183951, 221910, 202815, 182044, 221933, 116657, 221938, 29589]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [54779, 47, 34151, 80349, 55024, 48317, 40257, 221441, 91401, 37855, 37276, 50749, 91504,
    104109, 109684, 733, 77953, 51662, 80304, 80739, 114342, 23362, 64506, 55368, 213739, 28788,
    23967, 185225, 221961, 41614, 221968, 145914, 2119, 221583, 42299, 131973, 13523, 166826,
    25666, 221846, 39634, 165949, 221885, 221902, 183951, 221670, 221997, 222009, 47362, 221752]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [75385, 221761, 75429, 127, 63374, 113779, 27459, 9194, 63163, 104109, 37566, 164319, 76194,
    37855, 10902, 50303, 203843, 48433, 170988, 89522, 222020, 221776, 76817, 100266, 80614,
    89929, 119117, 41621, 166733, 136990, 222037, 50359, 28532, 165403, 221612, 56610, 173569,
    53480, 67040, 177060, 222057, 222067, 202815, 182044, 221933, 221652, 222080, 222099, 150791,
    221743]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [47, 221761, 50712, 48195, 52735, 40861, 91401, 63163, 98426, 129405, 222113, 27526, 222133,
    54882, 119911, 222149, 75609, 75582, 9205, 219447, 38301, 35519, 48150, 164260, 49586, 75984,
    222162, 50821, 209083, 209091, 201529, 200145, 31109, 219479, 158870, 28104, 143068, 50839,
    134055, 460, 181298, 63628, 63210, 9272, 209110, 134593, 80454, 146668, 472, 23342, 219526,
    83572, 40456, 76038, 103519, 41252, 137297, 222191, 221776, 23362, 164719, 53036, 41275,
    86862, 119577, 86892, 127378, 127584, 10848, 23927, 145518, 175580, 222192, 195278, 23447,
    80521, 222222, 170301, 51068, 222239, 63977, 10983, 64506, 111150, 104508, 76817, 23493, 875,
    11000, 10682, 100895, 222241, 85559, 55397, 64012, 1406, 28054, 127428, 109684, 10902, 222269,
    34483, 41219, 10733, 64618, 49908, 77176, 136679, 37893, 80778, 10164, 23350, 65013, 197797,
    64807, 160553, 48495, 219748, 92607, 100276, 41528, 4362, 222272, 165490, 197884, 222302,
    118167, 222309, 176518, 66752, 105330, 92408, 135277, 221846, 222335, 177060, 40415, 41117,
    160937, 55611, 160499, 64206, 23125, 104404, 197781, 181463, 221533, 112320, 221546, 104583,
    101460, 11542, 222336, 41614, 219770, 57668, 1949, 144248, 162523, 188769, 222037, 39251,
    121050, 197958, 135097, 104668, 48555, 147486, 11941, 38679, 222358, 122889, 222368, 222386,
    102989, 101636, 14304, 222403, 222431, 101719, 106089, 51962, 222436, 222459, 66877, 78358,
    105426, 112689, 221806, 58887, 191938, 222476, 195360, 25666, 58972, 166363, 3961, 68073,
    201696, 148155, 222489, 136290, 67040, 90297, 161806, 137899, 51663, 38570, 80304, 112224,
    170989, 3224, 89522, 55970, 48370, 23469, 114149, 170518, 120303, 35709, 51744, 33906, 132208,
    137417, 12128, 102849, 127733, 3400, 11609, 1953, 101028, 171218, 222507, 128082, 166150,
    221810, 222527, 129579, 220070, 222538, 42299, 221612, 93657, 184160, 177267, 112430, 115042,
    15278, 58016, 152140, 112452, 112631, 93701, 115173, 222549, 222567, 43346, 58225, 3618,
    93126, 190293, 222578, 83884, 161697, 171335, 209315, 28307, 220197, 4662, 220211, 159258,
    129662, 219852, 146020, 222593, 220276, 220289, 66279, 222620, 68996, 115671, 222630, 222647,
    156830, 222667, 111707, 139110, 69213, 139218, 222677, 177810, 159888, 222698, 103032, 222717,
    156953, 69452, 222728, 156981, 222745, 222754, 139434, 90543, 222779, 167114, 222793, 192745,
    16216, 222815, 69971, 211528, 70108, 222820, 164129, 87869, 222846, 222862, 198643, 123369,
    204397, 222864, 222880, 222904, 220629, 222927, 143620, 222937, 222956, 222971, 222987,
    223003, 220713, 220773, 157676, 223017, 140510, 71925, 45692, 223026, 223047, 72819, 223070,
    223086, 223102, 220994, 223115, 201961, 223125, 37506, 223147, 174751, 8542, 214772, 130191,
    223159, 221111, 214738, 223173, 53781, 125549, 223189, 223204, 223228, 223237, 223258, 74116,
    223278, 74295, 223295, 40095, 20999, 21016, 223305, 223320, 47561, 108612, 206777, 223335,
    223350, 223374, 223378, 223402]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [26, 22264, 48174, 31052, 219412, 50758, 37276, 37566, 54848, 22402, 109532, 34766, 152865, 623,
    173146, 219610, 146760, 146808, 38382, 27676, 10706, 219552, 82154, 63256, 75692, 146654,
    219922, 64521, 120330, 37608, 23382, 76616, 1463, 56038, 76268, 23277, 206003, 89297, 196205,
    154111, 25638, 102257, 2993, 68193, 89916, 154158, 1441, 32186, 219638, 145533, 64783, 214610,
    92024, 219725, 11136, 219738, 11182, 33893, 101004, 220008, 161601, 144167, 137680, 137498,
    219790, 145882, 223415, 51845, 28568, 77450, 223425, 32421, 220188, 48779, 37451, 37464,
    119257, 135290, 223442, 220251, 221865, 12747, 52090, 121833, 212087, 220437, 221938, 223460,
    39819, 220821, 7267, 168633, 221019, 221025, 29589, 164166, 169471, 223481, 21101, 21267,
    223491, 133345, 223511, 133923, 21620, 223524]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [63106, 22336, 22399, 29853, 37276, 37566, 102355, 22353, 33537, 160451, 98461, 119983, 82154,
    63256, 9390, 30972, 31162, 99592, 75709, 387, 111952, 55794, 38616, 223546, 120330, 37608,
    223558, 223576, 129423, 27613, 111278, 9708, 64544, 197390, 211734, 55412, 34237, 22735,
    10207, 109709, 64783, 219725, 196205, 154111, 39399, 185781, 136960, 222020, 1038, 114342,
    223595, 88688, 33686, 223604, 35654, 35588, 56717, 120694, 121104, 109842, 28568, 77450,
    147373, 36047, 138620, 223623, 91127, 122469, 64273, 28147, 10802, 41164, 160595, 11441,
    165200, 35735, 143180, 161601, 78085, 102865, 80471, 137498, 200903, 153178, 24483, 65521,
    147789, 223647, 159217, 25528, 122899, 181724, 164056, 189095, 223663, 223667, 155960, 32373,
    2846, 105450, 67801, 223425, 223685, 25638, 58865, 223696, 58999, 37450, 37464, 135290, 43870,
    2993, 223723, 223734, 66978, 221864, 52090, 223749, 223773, 192533, 223777, 223804, 148515,
    223819, 223835, 190454, 223845, 223865, 5226, 44147, 198481, 90618, 16316, 223886, 223896,
    5622, 220472, 223917, 223932, 135498, 223945, 61090, 199166, 223956, 223972, 73924, 107887,
    20671, 223987, 224008, 74428, 21267, 133362, 223524]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26, 22264, 37186, 219412, 63106, 22336, 31052, 37276, 22353, 109532, 119955, 224023, 152865,
    224037, 35287, 82154, 219552, 223558, 30972, 27676, 219922, 64521, 31446, 10706, 219610,
    51553, 37608, 1463, 76268, 48327, 89297, 154111, 99996, 220188, 102257, 66978, 22735, 89916,
    56196, 164670, 154158, 91679, 1441, 88688, 219638, 33686, 224057, 80602, 92024, 219725, 11136,
    28788, 219738, 89939, 196205, 224077, 101004, 56717, 161601, 144167, 102865, 137680, 120694,
    152051, 29023, 24483, 28568, 67801, 224095, 224100, 48779, 37451, 37464, 223442, 2993, 223734,
    91127, 122477, 221864, 121833, 223847, 44147, 224113, 220437, 118991, 135498, 220821, 194121,
    224128, 199044, 224150, 168633, 221025, 21101, 74428, 21267, 223519, 224169, 47748]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [26, 22264, 40284, 50758, 63106, 22336, 48174, 37566, 102355, 34766, 37249, 164421, 623, 83143,
    183157, 63256, 10706, 223576, 9390, 38382, 100877, 219922, 64521, 219552, 146808, 224177,
    120330, 1463, 76268, 206003, 224197, 196205, 173454, 223696, 220251, 68195, 34237, 28704,
    89916, 154158, 130301, 101094, 223595, 1441, 219640, 223604, 64475, 64783, 214610, 80614,
    92024, 30337, 155784, 219738, 154111, 154230, 56717, 13012, 31704, 120694, 137498, 219790,
    153178, 223415, 51845, 65521, 77450, 32421, 25638, 58865, 138620, 223631, 48779, 37450,
    223723, 153812, 224223, 221865, 52090, 121833, 212085, 192756, 16316, 220472, 224230, 224255,
    224267, 209714, 224276, 39819, 7267, 221019, 223956, 223481, 224295, 205539, 133923, 133362,
    223524]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [47, 26, 22264, 75429, 52900, 40257, 219412, 9205, 52735, 153144, 27526, 37276, 127122, 219447,
    31052, 91401, 50712, 75582, 172720, 35519, 28104, 109532, 49586, 369, 27682, 9272, 219439,
    75692, 146654, 48317, 31109, 164260, 37254, 152865, 111536, 623, 129919, 27676, 219489, 23342,
    219513, 200145, 64521, 209812, 76817, 83572, 146760, 23191, 11000, 219552, 209083, 219479,
    10983, 55765, 170389, 119577, 146808, 23447, 51663, 37608, 219922, 53032, 48327, 109684,
    206003, 733, 222241, 82154, 89916, 41117, 164715, 64506, 219638, 56176, 23439, 154014, 64012,
    89522, 23362, 76038, 76616, 63977, 1463, 76268, 145533, 114149, 80602, 104668, 222272, 28568,
    222302, 25666, 135277, 3961, 220211, 68073, 122477, 219911, 224315, 80304, 1038, 114342,
    98600, 10469, 32186, 31330, 160499, 23927, 23125, 197781, 219738, 219748, 65186, 11542,
    224331, 188769, 222037, 163475, 134631, 224337, 3790, 161697, 58887, 224360, 122998, 58973,
    221846, 102257, 37451, 37464, 135290, 2993, 201696, 224368, 153949, 221864, 176648, 121833,
    224387, 39634, 4255, 54680, 191821, 198126, 121919, 154158, 98578, 55611, 64198, 92024,
    160553, 219725, 11136, 28788, 11182, 219960, 219983, 196205, 65134, 100276, 89978, 41508,
    23967, 64900, 41542, 65267, 12128, 220008, 185225, 221961, 57668, 1949, 102865, 137680, 2528,
    101570, 101028, 162523, 222507, 162674, 3486, 224400, 129579, 224429, 224446, 77418, 81293,
    224463, 76990, 136705, 165567, 67801, 90248, 166310, 202684, 220188, 48748, 198278, 106251,
    48779, 4662, 223442, 191970, 146020, 28333, 67071, 161806, 39606, 115382, 4147, 105607, 68193,
    58574, 115560, 84391, 128604, 39668, 224473, 15106, 4272, 202651, 165949, 192227, 224486,
    58641, 12969, 221885, 44147, 224113, 224498, 224523, 220437, 224532, 224548, 198620, 116625,
    222862, 220574, 167697, 79133, 224574, 99271, 224580, 224594, 220629, 220713, 223102, 194121,
    224612, 224631, 61210, 224653, 168633, 201961, 224665, 221025, 223125, 158545, 37506, 73092,
    182619, 224676, 224696, 221111, 164166, 224714, 213108, 223173, 224725, 169167, 180068,
    180089, 130837, 221230, 47362, 206901, 8965, 47391, 224749, 169471, 21101, 74428, 47561,
    88220, 224767, 202082, 21267, 223519, 133923, 27169, 126446, 224771, 136010, 224792, 224801,
    223402, 109333, 224828, 75271, 221386, 29804, 221417]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [54779, 34151, 55024, 48195, 91504, 50781, 267, 50749, 30003, 54945, 224837, 22717, 160477,
    134857, 221441, 55184, 22616, 41275, 211762, 64337, 54970, 170247, 55368, 88580, 201529,
    82216, 52781, 104387, 127537, 23277, 219665, 28449, 115256, 34766, 55599, 164701, 219706,
    41242, 56038, 104509, 76652, 120517, 197797, 144475, 34930, 181463, 196270, 41559, 224854,
    144246, 145914, 92136, 190122, 224867, 219804, 121034, 220082, 98710, 39304, 224882, 54121,
    58956, 166860, 165693, 102776, 224910, 159657, 212087, 220612, 220676, 158759, 8809, 221136,
    224912, 208920, 221334, 221752, 221368]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [221761, 54779, 38301, 22353, 63163, 63106, 119955, 22717, 30972, 86862, 137297, 54873, 50749,
    63210, 127584, 201529, 195278, 41242, 23277, 219665, 191938, 104921, 164670, 28142, 91679,
    127428, 103519, 41252, 104509, 197797, 181463, 144246, 170683, 3424, 39251, 29023, 219804,
    24483, 221902, 224932, 214715, 220676, 222937, 223320]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [54779, 34151, 119874, 22353, 29856, 54873, 50749, 127029, 267, 22717, 30003, 63106, 158871,
    54945, 160477, 224837, 119955, 183239, 55184, 221441, 22616, 224954, 137297, 82491, 9346,
    224970, 104387, 41252, 76652, 28449, 83084, 82216, 164701, 91679, 127428, 219706, 41242,
    10455, 104509, 23277, 219665, 120517, 34930, 181463, 170683, 224867, 219804, 183578, 83710,
    220109, 11216, 200197, 98710, 184232, 24483, 39304, 54121, 191938, 191726, 224988, 113908,
    224910, 164085, 210283, 224932, 174323, 220612, 214715, 158759, 8809, 224995, 126774, 221752,
    210598]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [221761, 29816, 38382, 38301, 50758, 54848, 63163, 55184, 219526, 137297, 40861, 63210, 201529,
    63256, 75984, 41275, 127584, 48195, 209091, 56016, 30003, 82216, 103519, 41252, 23277, 219667,
    10682, 10902, 197797, 32421, 221806, 191938, 34766, 40415, 164670, 160937, 127428, 219594,
    1441, 160532, 56038, 214610, 181463, 33893, 101460, 80471, 219790, 39251, 219804, 219816,
    197958, 83710, 98710, 197884, 222476, 166893, 220251, 222489, 67040, 219873, 222335, 137899,
    177060, 110272, 51598, 212087, 221902, 220460, 220676, 223460, 221019, 108612]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [221761, 26, 22264, 34151, 52518, 27459, 50758, 40861, 219447, 40879, 222113, 37566, 91433,
    9205, 48174, 63163, 48195, 75609, 75726, 38301, 158870, 34766, 75984, 9503, 240, 63210, 22461,
    75692, 146654, 113779, 219479, 48150, 119956, 623, 9534, 152865, 100712, 38382, 188627,
    146668, 154030, 209091, 219922, 85542, 64506, 219526, 173146, 22981, 10682, 10706, 201529,
    31109, 31330, 104508, 89698, 41275, 219610, 80521, 170989, 120330, 164719, 64521, 224197,
    89297, 10902, 50303, 100895, 63256, 40415, 154158, 1441, 1271, 53036, 76817, 225009, 104316,
    80304, 1406, 221776, 40456, 23382, 1463, 32186, 48370, 111150, 76268, 155784, 147486, 165490,
    197884, 77450, 221806, 223631, 67040, 222335, 220289, 137899, 14985, 63877, 89522, 136960,
    222020, 219626, 10848, 64206, 221474, 145533, 170389, 104404, 92024, 181463, 48495, 101460,
    206720, 67600, 41614, 219770, 155572, 42117, 165475, 223425, 25638, 58887, 225026, 132079,
    48779, 37450, 87322, 159258, 201696, 209356, 24685, 225055, 161807, 221865, 52090, 177060,
    68193, 132129, 173288, 222057, 143411, 24877, 195535, 77744, 89916, 28384, 160937, 23133,
    197797, 64783, 214610, 80614, 219738, 219960, 33893, 219983, 154111, 159404, 92607, 164863,
    225069, 119117, 2310, 137417, 222336, 225077, 220025, 192107, 11609, 225103, 65844, 31873,
    136990, 221810, 145882, 50359, 39251, 188944, 220070, 197958, 153178, 223415, 225115, 41717,
    11304, 11887, 43213, 109948, 42323, 220157, 32421, 221824, 209315, 225135, 210717, 58972,
    102259, 138692, 225140, 112801, 68053, 68081, 223723, 123023, 220251, 225163, 192007, 219869,
    112876, 220276, 121833, 161712, 170822, 171591, 29296, 93282, 220319, 30517, 225179, 66373,
    154414, 222067, 115501, 123279, 225192, 212085, 225206, 225222, 178138, 192745, 225246,
    202815, 208057, 220472, 182089, 224230, 220505, 149098, 225263, 81712, 225269, 220666, 225292,
    225306, 222971, 59943, 225318, 220713, 223460, 225340, 225347, 225366, 225389, 157676, 224267,
    225398, 167909, 39819, 140510, 225418, 71925, 223026, 212670, 7267, 225425, 225446, 225467,
    225479, 220907, 179095, 225501, 124282, 158044, 222080, 225507, 225525, 8542, 221111, 223481,
    21101, 225551, 225552, 142285, 126340, 108612, 225583, 194822, 133345, 133923, 133362, 223374,
    225595, 225608, 151689, 223524, 225630, 225646, 225660, 117595, 221307, 88289]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [75385, 75429, 63374, 50712, 76194, 34211, 30041, 164319, 30003, 54945, 40891, 82095, 225670,
    134830, 9194, 146699, 225686, 119577, 134108, 76851, 82216, 225705, 100266, 105706, 209083,
    54970, 173130, 55599, 120593, 56038, 219681, 64307, 88575, 109532, 127537, 101439, 55752,
    23864, 23483, 10982, 23277, 129963, 197781, 160553, 219945, 225712, 165260, 225743, 12157,
    225748, 196284, 131758, 225768, 56816, 57825, 121044, 28532, 220109, 206378, 225778, 127872,
    219902, 12735, 110286, 43638, 81015, 225792, 220437, 220547, 225813, 26539, 18092, 72098,
    221066, 225830, 210724, 221743, 221263]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [47, 75385, 35519, 102355, 91401, 22336, 37249, 82095, 9390, 86892, 222191, 27787, 164319, 9272,
    127378, 209083, 175580, 23864, 56038, 219683, 222489, 28704, 225851, 130301, 28054, 100860,
    103519, 10982, 41252, 197781, 160555, 81168, 225863, 57668, 31708, 131758, 121044, 65521,
    182044, 167254, 225872, 221066, 223159, 223350]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [47, 219398, 27676, 35519, 219412, 22402, 91401, 146699, 83572, 222191, 52735, 209083, 82154,
    9272, 49586, 119577, 127378, 50712, 200145, 219577, 54945, 54970, 103519, 56038, 41252, 11000,
    109684, 219681, 160553, 223442, 68073, 222489, 109532, 28704, 41117, 28054, 55611, 219638,
    55889, 23277, 91743, 197781, 11136, 11182, 11542, 101004, 143180, 57668, 147100, 131758, 1949,
    11620, 220109, 222302, 220188, 191938, 25666, 209139, 135277, 221846, 207484, 166850, 3961,
    148155, 220271, 113182, 182044, 220437, 220821, 221066, 164166, 223402]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [75385, 75429, 145392, 102355, 52558, 27787, 164305, 100699, 30041, 82095, 54945, 22336, 28105,
    30001, 225670, 40891, 37249, 225893, 146699, 9194, 225686, 225912, 222191, 36101, 29952,
    54536, 120593, 23483, 103519, 64307, 83086, 54970, 130301, 28054, 101439, 55752, 23864, 10982,
    56038, 76140, 219681, 129963, 197781, 225712, 81168, 225748, 147100, 131758, 101528, 220109,
    98710, 51479, 121490, 101594, 65521, 206378, 225778, 222489, 86380, 52126, 225935, 225792,
    35035, 225936, 167254, 225956, 220547, 225813, 26539, 45864, 225872, 225976, 221743, 109213]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [60, 27447, 22399, 29853, 54827, 54846, 22432, 103804, 48150, 164260, 164277, 131342, 129391,
    31037, 48190, 27653, 33537, 63210, 85344, 75667, 82154, 9390, 160451, 9250, 9272, 273, 63256,
    30972, 22590, 49484, 83115, 31004, 423, 49586, 53973, 75984, 9484, 103394, 225998, 27644,
    129423, 27613, 63381, 75751, 222121, 27534, 158901, 9791, 226001, 158971, 111852, 23018,
    158951, 226024, 31162, 99592, 35541, 173130, 91634, 52781, 50988, 9677, 160903, 83231, 202456,
    226047, 1261, 219658, 134055, 222162, 214934, 460, 50821, 9752, 226055, 109584, 226067, 80291,
    155096, 226084, 170317, 10070, 209110, 134593, 76752, 2130, 214992, 55157, 127450, 88929,
    76790, 49652, 51663, 170989, 127984, 80418, 11095, 83557, 176338, 117808, 30324, 226103,
    91877, 161254, 131717, 1543, 23493, 875, 214029, 10783, 163410, 103954, 83456, 10336, 10288,
    80578, 10830, 83625, 223558, 86693, 146775, 223576, 86048, 76683, 224316, 63874, 184606,
    34498, 226125, 10944, 131148, 197439, 38616, 223546, 10802, 41164, 223595, 88688, 34828,
    55462, 23306, 55300, 226130, 155512, 29990, 10404, 54636, 226158, 100974, 31589, 1145, 226171,
    111952, 55794, 10207, 109709, 31793, 51309, 82399, 226188, 165277, 3342, 170669, 41458,
    165358, 226202, 226208, 92224, 165448, 53123, 11941, 38679, 122013, 104767, 130301, 91679,
    92028, 30337, 165143, 219742, 89939, 226229, 105089, 165200, 2212, 215222, 35735, 161587,
    226243, 197725, 42031, 114365, 147034, 226261, 93579, 226279, 176453, 28832, 51423, 81127,
    78008, 215417, 36149, 31853, 65742, 155723, 53266, 57740, 195414, 56796, 82432, 203671, 41682,
    57012, 49973, 65013, 226295, 64807, 159055, 99727, 156032, 164809, 219964, 35896, 82523,
    77256, 155810, 219979, 92607, 100276, 206720, 12070, 224331, 226305, 100289, 39161, 81189,
    13012, 56721, 170638, 56335, 226325, 215452, 165317, 226346, 147251, 226356, 101528, 164959,
    65915, 2615, 152051, 215502, 195299, 226380, 165021, 51783, 183578, 87415, 57032, 25297,
    155910, 206619, 226393, 112279, 147789, 215381, 223647, 161306, 226405, 32314, 181560, 195441,
    226426, 4535, 226440, 58447, 226448, 226474, 138620, 83941, 162421, 166363, 39525, 57496,
    112829, 13618, 12712, 91127, 83966, 226487, 90297, 226506, 13735, 226521, 163442, 170602,
    11613, 31856, 137359, 82272, 78145, 226541, 48418, 226546, 129583, 197706, 188717, 215735,
    77492, 58720, 92989, 115058, 138067, 144993, 189080, 143331, 138111, 135184, 147599, 226567,
    101738, 226585, 14605, 226593, 58369, 122323, 226618, 161697, 54468, 165571, 106215, 224100,
    112801, 59034, 41858, 159258, 42655, 226624, 166900, 224223, 4147, 226648, 41904, 93992,
    101354, 226659, 226679, 177125, 165044, 226695, 93311, 36103, 226714, 90356, 29328, 15006,
    175862, 15060, 89903, 135344, 12916, 4812, 82489, 226735, 109832, 226736, 57984, 226756,
    37377, 207407, 226772, 226791, 112430, 226807, 226822, 226839, 226860, 39399, 66690, 164056,
    226868, 226890, 88491, 159467, 58191, 192298, 184936, 114517, 93701, 66828, 226909, 198239,
    106117, 143374, 176598, 226916, 185781, 147984, 105448, 54669, 32414, 221806, 210643, 163629,
    93892, 223631, 156277, 226937, 68073, 4714, 216200, 28618, 122477, 198022, 170471, 113900,
    24787, 32072, 105670, 94041, 226959, 215943, 110288, 226975, 67428, 58594, 57553, 28695,
    145601, 215961, 14190, 90127, 176828, 98855, 147515, 132346, 25528, 14267, 226991, 14296,
    226999, 176864, 33961, 223663, 185680, 227015, 31976, 51492, 94184]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [106108, 213754, 209315, 146020, 13845, 29307, 170901, 115428, 84384, 103003, 114974, 77898,
    192403, 227025, 207577, 227054, 227071, 154477, 227076, 211481, 192533, 227096, 227116,
    227121, 223777, 227139, 223804, 227153, 227176, 15700, 227184, 107014, 94440, 227214, 227222,
    111729, 190394, 107111, 223819, 227235, 209435, 227258, 223835, 177926, 227270, 227290,
    190454, 139533, 84436, 223845, 223865, 227301, 5197, 227312, 69753, 84498, 225206, 181988,
    44130, 227338, 227357, 16216, 90618, 116295, 227369, 227388, 111392, 207878, 227395, 16306,
    223886, 227410, 148859, 116402, 204255, 227424, 224532, 44326, 227447, 184772, 118574, 119410,
    195625, 227457, 198643, 227472, 223917, 227503, 227517, 227522, 227546, 227554, 227569,
    227596, 227601, 227624, 101937, 227646, 227658, 227669, 227692, 227701, 227724, 227739,
    227748, 221652, 227770, 227788, 91239, 99173, 227794, 167628, 16891, 227816, 91273, 227833,
    227846, 5706, 157192, 163779, 227868, 227880, 227902, 16979, 139901, 227918, 212311, 36672,
    227927, 157222, 221670, 149465, 17080, 178652, 227939, 227963, 227970, 227996, 228009, 228027,
    228047, 32879, 178710, 228055, 157355, 223932, 17325, 204460, 228068, 228092, 44921, 210359,
    228111, 196385, 228121, 228129, 45072, 208452, 228144, 228167, 140300, 228188, 228204, 228219,
    45247, 228237, 123735, 228253, 17587, 222937, 6840, 6861, 228259, 228280, 154813, 228293,
    228317, 45491, 26403, 217365, 123876, 220758, 228330, 228346, 228354, 45558, 228378, 178953,
    224276, 228391, 228408, 228427, 228441, 228463, 228464, 140560, 179010, 82942, 228494, 140590,
    228496, 45808, 228522, 228528, 152399, 220845, 228557, 228570, 228590, 228606, 217700, 228614,
    99328, 228634, 228655, 228664, 124474, 228683, 228699, 217834, 140844, 163862, 228718, 228727,
    228741, 228758, 187469, 228779, 228795, 228811, 228831, 141043, 228833, 60760, 79641, 60773,
    228849, 89170, 61090, 96518, 228864, 61172, 8210, 228883, 220989, 228897, 228913, 224150,
    228941, 204946, 206517, 205834, 228955, 158505, 228962, 228981, 194241, 172284, 163042,
    228994, 229014, 53712, 229030, 229053, 223159, 229058, 229076, 229092, 229107, 39958, 229123,
    229142, 19683, 213124, 194344, 229156, 49208, 229179, 229196, 229203, 26925, 20108, 229218,
    218450, 229240, 133197, 134556, 229256, 221167, 20158, 61660, 20172, 73596, 229276, 53794,
    73663, 29621, 27011, 169293, 180130, 229288, 175052, 199228, 229300, 102061, 223972, 229317,
    73815, 229340, 229346, 229369, 73878, 229384, 137072, 180299, 229393, 229422, 74140, 229433,
    229440, 180391, 229461, 229486, 202400, 103342, 208763, 143844, 229494, 188230, 20671, 142122,
    184508, 229513, 229527, 229543, 20850, 229564, 229578, 85094, 229585, 229610, 229630, 218960,
    37046, 229636, 126368, 229662, 194823, 133341, 151563, 229664, 21374, 229688, 229704, 229727,
    229732, 229747, 224800, 229765, 200710, 229790, 113541, 229799, 205556, 229819, 209982, 33426,
    113611, 111810, 229830, 200044, 229846, 196162, 47903, 47917, 229870, 169786, 30886, 109273,
    229878, 109305, 133477, 229897, 111042, 62948, 113716, 229913, 175361, 142999, 229925, 63016,
    102497, 229942, 22233, 63033, 113728]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [38269, 102192, 50194, 9105, 22307, 63106, 22336, 102355, 22353, 91401, 63163, 214870, 63268,
    52735, 40861, 214818, 50901, 38301, 35519, 34210, 50780, 222133, 54882, 134126, 75797, 9205,
    219447, 209083, 201529, 31126, 31316, 88721, 63299, 206056, 86262, 34237, 22735, 80756, 32166,
    229957, 31275, 145518, 222192, 34483, 10733, 52558, 229980, 27953, 29856, 75650, 55103,
    104442, 215176, 146829, 10739, 146862, 102220, 63412, 714, 63977, 100877, 111150, 31446,
    40415, 41117, 23469, 103519, 10983, 41252, 104508, 170518, 41698, 183625, 147774, 80940,
    137562, 25400, 136679, 28054, 37893, 127428, 1085, 23914, 222336, 166057, 162523, 25259,
    104668, 24483, 147486, 65521, 197884, 222302, 223425, 87301, 135290, 137879, 64012, 1406,
    89327, 136222, 30141, 171004, 23483, 76652, 28864, 11596, 143291, 28491, 215684, 2007, 229991,
    13065, 215702, 34553, 135097, 48555, 121104, 109842, 93657, 102969, 43346, 4450, 93907,
    215874, 166879, 87569, 35408, 230013, 38570, 3224, 28384, 98578, 171009, 86867, 56717, 127729,
    185249, 78098, 41621, 144494, 137487, 120694, 128086, 230019, 162736, 230045, 137804, 2119,
    51265, 35795, 57973, 37375, 118167, 128196, 112544, 15239, 222386, 102989, 222309, 14304,
    12586, 105243, 122183, 230054, 66752, 230066, 186222, 82652, 106072, 57343, 106089, 51962,
    105330, 67716, 58793, 105426, 145976, 211081, 67801, 230092, 32418, 58887, 222476, 67937,
    138236, 3961, 37464, 230110, 177607, 223449, 201696, 223723, 148155, 230118, 131470, 14860,
    137893, 52090, 68235, 215599, 66305, 24813, 230128, 152090, 25856, 222077, 48906, 77744,
    165889, 78746, 198085, 53002, 43755, 85725, 113012, 165939, 198126, 77934, 143470, 230153,
    222905, 230167, 230187, 143620, 230195, 230223, 230227, 230253, 230257, 230280, 46163, 124455,
    124557, 230288, 230306, 230333, 174750, 230345, 230352, 130191, 230381, 230399, 141512,
    230403, 145466, 134497, 230422, 88096, 230442, 187922, 223189, 230448, 110824, 230468, 230482,
    230504, 230524, 223278, 182831, 230538, 47414, 223320, 230548, 223350, 196098, 195035, 230575,
    34131, 172626, 172656, 202114, 191248, 75205, 230584, 230600, 75353, 172693, 230613]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [40284, 37186, 75814, 31012, 91354, 85297, 98426, 129405, 119911, 222149, 213693, 201551,
    100697, 127031, 75709, 387, 31569, 214801, 214957, 172719, 215051, 111093, 230634, 127224,
    98461, 119983, 143068, 50839, 215185, 215213, 146668, 23342, 120587, 1417, 10517, 76535,
    77176, 80778, 164715, 85893, 53036, 80802, 230652, 83481, 31346, 91819, 23447, 80521, 22981,
    23191, 162528, 155595, 104950, 31300, 221776, 23362, 175462, 2149, 63837, 54590, 35654, 35588,
    173787, 112144, 215366, 127828, 33602, 230668, 104387, 120593, 215141, 48455, 40456, 230675,
    76038, 50945, 215162, 64024, 10214, 55657, 87097, 64046, 23294, 54001, 85557, 55399, 133709,
    171150, 41614, 144261, 78085, 12305, 131843, 48527, 230697, 222037, 200903, 230711, 56913,
    54435, 11815, 39283, 57109, 82625, 25410, 25460, 25579, 176518, 15296, 200933, 14390, 147925,
    93104, 176933, 92408, 106153, 93842, 110178, 215853, 135277, 58999, 156329, 133765, 68799,
    222335, 223749, 152249, 68250, 165025, 230725, 230751, 201597, 93349, 201002, 39655, 186100,
    201019, 90420, 216138, 14171, 217468, 230764, 26664, 125319, 79822, 230771, 230797, 143871,
    74428, 47561, 133362, 223374, 219210, 99496]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [47, 221761, 40284, 37186, 22278, 230813, 82041, 119911, 222149, 54351, 127165, 109550, 75593,
    127090, 49504, 75463, 54805, 91354, 85297, 183144, 31430, 230818, 230844, 127044, 29876,
    230858, 40904, 22794, 63288, 9346, 29952, 33641, 158923, 10917, 155527, 85557, 55399, 1013,
    155261, 75879, 77951, 104950, 31300, 161603, 137492, 39283, 230875, 82625, 105033, 89200,
    129874, 35287, 183157, 55588, 127546, 10427, 55961, 1219, 134145, 230892, 127467, 215624,
    15161, 78085, 230906, 200314, 200903, 87207, 49692, 42342, 191632, 119588, 132290, 92887,
    58008, 156115, 15298, 14378, 230920, 153792, 93104, 88708, 90200, 112733, 135277, 58999,
    171446, 128502, 165754, 222335, 223749, 94982, 230936, 62021, 126187, 230944, 230967, 230983,
    231001, 231014, 231032]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [47, 37186, 22278, 82041, 37276, 54805, 91354, 119911, 127044, 82104, 9346, 98424, 49504,
    127165, 109550, 9612, 75463, 127031, 215051, 89200, 214957, 230844, 230858, 127086, 29952,
    129874, 214803, 75709, 158923, 22794, 40311, 215213, 191596, 55023, 64273, 55399, 231042,
    98461, 146668, 35287, 34437, 23342, 77176, 55961, 31300, 184891, 23191, 29876, 31109, 33602,
    75879, 134145, 64024, 164715, 80521, 161603, 39283, 119588, 153792, 130012, 14171, 104387,
    82329, 127546, 63947, 64697, 104458, 175462, 63837, 127467, 35654, 171150, 92693, 78085,
    173409, 200903, 171273, 121448, 49692, 111608, 200360, 156115, 25579, 186185, 200933, 14378,
    93104, 215853, 135277, 58999, 68799, 222335, 201002, 183695, 186100, 90420, 94132, 12951,
    178703, 231065, 17627, 230764, 61145, 125319, 126187, 231073, 231089, 231115, 231131, 230983,
    180625, 231145, 231032, 223374, 169836, 231157]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [221761, 40284, 230813, 82043, 37566, 75463, 85297, 222149, 29878, 152982, 29952, 129405,
    127090, 54351, 75593, 109614, 54805, 100697, 111093, 129874, 172719, 230818, 40904, 143036,
    9346, 89200, 31569, 33641, 387, 63288, 134064, 215185, 231042, 27761, 28147, 85557, 191596,
    119983, 231179, 146668, 23342, 183157, 10427, 104950, 80778, 82185, 22981, 127044, 219479,
    230668, 1013, 1219, 215162, 53036, 23447, 137492, 82625, 42342, 92887, 203438, 93349, 55588,
    82329, 76603, 120593, 63947, 23848, 175462, 230892, 63837, 35588, 231187, 78085, 230697,
    66562, 200903, 87207, 38802, 135007, 231210, 58008, 15298, 207167, 230920, 78347, 176933,
    106153, 215853, 135277, 68799, 222335, 223749, 173905, 68250, 165025, 230751, 231225, 231238,
    231262, 217468, 231265, 231282, 162277, 79822, 231305, 231321, 231331, 133219, 231347, 230944,
    231001, 231014, 53863, 47561, 201518, 231362]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [38269, 47, 221761, 40284, 37186, 9105, 22307, 22278, 230813, 54856, 22410, 27501, 63135, 63106,
    22336, 75463, 54805, 82041, 230858, 40904, 127044, 29876, 91354, 85297, 109550, 75593, 9346,
    29952, 134126, 75797, 83132, 30987, 22536, 104127, 229959, 183144, 9971, 31273, 31430, 76013,
    230818, 230844, 22794, 63288, 83612, 195250, 31126, 31316, 231382, 38196, 203521, 231395,
    10917, 155527, 33641, 158923, 23483, 76652, 205668, 38998, 209083, 201529, 1114, 1013, 155261,
    1368, 75879, 77951, 28054, 127428, 1219, 134145, 129466, 10210, 82381, 54005, 31391, 196733,
    166232, 129601, 42342, 191632, 119588, 132290, 83884, 129662, 89200, 129874, 55588, 82329,
    127546, 10427, 38583, 63947, 55961, 27861, 230892, 30190, 127467, 1305, 81164, 215624, 28864,
    231420, 231439, 2007, 38952, 231454, 200314, 120974, 224438, 87207, 41725, 49692, 42376,
    53434, 57973, 231463, 25460, 156115, 153602, 131393, 231473, 15298, 231488, 14390, 186222,
    230920, 210633, 122246, 93104, 122307, 90200, 90238, 58887, 112733, 222476, 231508, 215874,
    156252, 121737, 201696, 171446, 165754, 68758, 148155, 35408, 122526, 94982, 193247, 217059,
    132773, 231529, 230936, 231537, 217917, 231554, 231579, 231596, 62021, 230448, 126187, 182797,
    230944, 79988, 230482, 74178, 230967, 231610, 231619, 230983, 231001, 231014, 231642, 231032,
    231652]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [75390, 54780, 91401, 63163, 222133, 119855, 54882, 151917, 129921, 63331, 104442, 136222,
    104950, 215176, 171004, 31300, 13073, 109859, 230442, 230504]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [12,75390,54780,75702,392,231679,202193]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [14, 75390, 37276, 75702, 392, 33602, 35287, 104442, 27738, 31300, 10879, 131155, 231679]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [12, 54780, 37566, 75702, 392, 230668, 183157, 38712, 104950, 215176, 231688, 121368, 202193]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [38269, 47, 22278, 37186, 9105, 22307, 75463, 37301, 22336, 63106, 54805, 37276, 22402, 82041,
    91401, 52711, 127044, 91354, 29876, 82104, 9346, 221441, 98424, 127165, 203521, 54882, 49504,
    127031, 27577, 153144, 109550, 75593, 209083, 214803, 52939, 231700, 75797, 40861, 22794,
    29856, 86272, 89200, 129874, 55023, 230844, 104127, 34437, 230858, 127086, 183144, 9971,
    155527, 31316, 35287, 9205, 158923, 63299, 86819, 574, 104442, 231716, 225705, 63331, 33602,
    75879, 27738, 109642, 23528, 39283, 31300, 134145, 23150, 82381, 76652, 145518, 161603,
    224446, 166232, 104668, 205668, 119588, 3790, 90238, 82329, 127546, 63947, 64697, 175460,
    127467, 37619, 31391, 131155, 28491, 162523, 200314, 173409, 224337, 129615, 215831, 129662,
    148133, 130012, 57524, 78756, 90420, 41117, 32162, 114342, 111552, 129562, 230675, 230892,
    31446, 132208, 81164, 56717, 92693, 54083, 162530, 2007, 120694, 229991, 230019, 200903,
    231743, 13065, 166178, 191857, 166216, 49692, 111608, 66615, 231748, 156115, 192268, 231473,
    230054, 231488, 231764, 43346, 153792, 51509, 93104, 122307, 231783, 88708, 231792, 90200,
    230092, 58887, 112733, 84248, 48779, 58999, 231816, 15476, 42628, 177363, 135290, 121737,
    54176, 201696, 171446, 223723, 165754, 68766, 222335, 35408, 231831, 122526, 165889, 68423,
    58589, 94228, 162569, 67577, 178703, 230187, 17627, 193605, 84844, 46074, 230764, 124455,
    231847, 61145, 231869, 231554, 231579, 231879, 231902, 231908, 231924, 33218, 33253, 175029,
    223189, 74007, 126187, 79988, 231949, 230482, 20593, 230983, 231001, 231952, 223320, 211613,
    231642, 231032, 231974, 50170, 80139, 231985]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [63163, 22353, 134126, 54901, 38301, 50907, 222133, 9612, 88721, 9150, 232003, 48317, 215051,
    86262, 119911, 31275, 35519, 214957, 64273, 215213, 231042, 232027, 24483, 34769, 34798,
    91591, 23104, 77951, 23125, 146862, 80521, 147457, 161551, 98461, 75709, 104387, 89916, 54543,
    136679, 127428, 35654, 55399, 222336, 232043, 171273, 230875, 14304, 66752, 186222, 209291,
    135277, 122379, 68799, 87569, 166680, 231537, 232051, 230333, 218421, 231089, 180625, 232073,
    169836]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [14, 221761, 75390, 63135, 230813, 40904, 126989, 232003, 31430, 231395, 392, 89916, 54543,
    38583, 127428, 222269, 10917, 137710, 186222, 231679, 132773, 231537]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [14, 40257, 63135, 126989, 232090, 22353, 38301, 48317, 54901, 63623, 214957, 23104, 89916,
    222269, 215213, 184858, 147457, 9150, 75709, 34769, 64273, 83777, 177227, 87521, 147431,
    166680, 231679, 143610, 232110, 232117, 174985]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [221761, 63163, 63135, 22536, 134126, 54901, 222133, 38301, 230813, 40904, 88721, 119911, 85297,
    31430, 54543, 146862, 42342, 186222, 83884, 231395, 1013, 77951, 215176, 37893, 127428,
    170301, 1219, 120274, 10917, 222336, 137492, 41698, 230875, 41725, 132290, 93657, 128196,
    14304, 15298, 66752, 67801, 128498, 132773, 230288, 231537, 230448, 230944, 74178, 180625,
    232073]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [38269, 221761, 230813, 40284, 22307, 9105, 54805, 127015, 63106, 22336, 75463, 37566, 54848,
    82043, 63163, 63141, 29878, 85297, 127044, 152982, 29952, 9194, 129405, 54351, 231395, 222133,
    127090, 100697, 113755, 40879, 109550, 75593, 201529, 31569, 119833, 153126, 134126, 52735,
    63288, 52558, 111950, 89200, 129874, 27761, 230818, 22536, 231179, 40904, 143036, 31430,
    76013, 10917, 31126, 183157, 219447, 33641, 88721, 145364, 170044, 215176, 64250, 170247,
    129921, 230668, 1013, 38712, 104561, 232138, 82625, 104950, 1219, 112069, 129466, 23483,
    222192, 137492, 41717, 129615, 147486, 38998, 42342, 121737, 209356, 55588, 82329, 76603,
    63947, 230892, 232148, 63827, 196733, 215624, 222336, 231187, 121368, 13065, 166232, 165475,
    83884, 215831, 203438, 148133, 29279, 198077, 230751, 40415, 80752, 222020, 104418, 1432,
    50945, 100877, 127467, 28864, 56717, 11596, 101517, 185249, 78085, 120773, 3411, 28491,
    120694, 171218, 231454, 66562, 155589, 232161, 87207, 185311, 231210, 231463, 93657, 92887,
    135151, 231473, 105173, 85639, 15298, 230920, 210763, 36304, 66127, 67716, 122307, 67801,
    90200, 223425, 90238, 3799, 58887, 112733, 231516, 135277, 215874, 156252, 159557, 177607,
    201696, 171446, 128502, 13614, 165754, 166394, 138278, 29242, 3046, 232177, 121833, 223749,
    93241, 48883, 215599, 105651, 30503, 12843, 232201, 231262, 232218, 132773, 231529, 232229,
    232252, 232262, 18111, 232272, 232295, 179118, 231265, 230352, 162277, 205058, 232315, 73400,
    79822, 88096, 230448, 73919, 126187, 39979, 230944, 223278, 232325, 231619, 232346, 231001,
    231014, 176161, 223350, 232358, 231652, 142584, 191216, 27315]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [91401, 102355, 75854, 75797, 35519, 214816, 54882, 109614, 63299, 34172, 119944, 113779,
    111093, 206056, 222149, 229957, 38301, 172719, 28147, 215187, 191596, 114329, 65521, 111535,
    31088, 232370, 38361, 155261, 64206, 102220, 23447, 120854, 54573, 119983, 387, 224973,
    120593, 154158, 28054, 37893, 85557, 35588, 65296, 162523, 38802, 105033, 57973, 118167,
    161664, 105426, 215853, 93907, 222335, 166425, 175830, 193247, 232392, 230223, 217543, 133219,
    231347, 117394, 201518]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [12, 47, 54780, 27501, 22278, 230858, 49471, 119944, 183144, 203521, 75702, 224973, 154158,
    28054, 27861, 41219, 155527, 87036, 57973, 193247, 202193, 231554]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [47, 91401, 27501, 104127, 75797, 75854, 54882, 35519, 22278, 230858, 63299, 222149, 91354,
    183144, 224973, 102220, 119588, 57973, 129662, 203521, 155261, 75879, 104442, 136679, 28054,
    222239, 134145, 127580, 155527, 161603, 162523, 224438, 183625, 105033, 191632, 118167, 43346,
    57343, 93104, 105426, 88704, 223723, 143470, 193247, 231554, 231596, 231347, 230482, 230983,
    117394]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [12, 27459, 27501, 49471, 50212, 102355, 35519, 113779, 75854, 181305, 232368, 172719, 154158,
    215187, 29976, 41219, 120854, 34172, 387, 111535, 28147, 232400, 232426, 36389, 52851, 175830,
    232443, 134430, 202193, 232460, 232468]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [47, 9105, 37186, 63106, 37276, 22353, 40787, 83084, 91401, 103804, 98424, 214835, 119911,
    91464, 127031, 50907, 232488, 49484, 224037, 75814, 9205, 27526, 40861, 75671, 82154, 273,
    28104, 30972, 232506, 98461, 119955, 29856, 48317, 22616, 55103, 85430, 75709, 35519, 22735,
    232522, 63331, 63299, 119697, 114078, 158901, 63516, 160477, 214981, 23342, 134593, 23104,
    55157, 215051, 33602, 143068, 214932, 35287, 50821, 9752, 214957, 163219, 574, 232530, 52781,
    196361, 41252, 31446, 55399, 181400, 230675, 202454, 134885, 137297, 136190, 215213, 10733,
    232549, 10944, 32203, 83572, 190027, 35654, 51663, 104387, 100810, 109709, 23927, 222269,
    34483, 34328, 145518, 64618, 223558, 41133, 80521, 28384, 203231, 31300, 114342, 226171,
    10983, 11000, 219527, 50415, 31807, 136679, 171004, 127428, 55611, 76817, 64750, 76652, 34828,
    64273, 23046, 164715, 88688, 114149, 209812, 28449, 232564, 195278, 49563, 76535, 89327,
    222239, 41391, 201543, 23191, 41117, 89522, 98578, 160499, 64012, 104442, 91679, 54044, 23469,
    10214, 214029, 77176, 23362, 64028, 41327, 54001, 48455, 1271, 160553, 183032, 78008, 4362,
    215300, 155723, 121448, 42299, 205668, 111172, 223647, 35795, 219742, 89939, 165200, 219964,
    196205, 232576, 164863, 221546, 210623, 2265, 207024, 161286, 232607, 51744, 11542, 92693,
    152729, 39251, 29023, 155760, 197958, 191842, 197420, 104668, 232623, 24483, 136995, 11401,
    200360, 15278, 102989, 106027, 138471, 14304, 98906, 156132, 232629, 138111, 122183, 200935,
    192155, 138579, 166795, 184250, 202684, 49644, 68007, 67428, 49751, 82491, 80602, 232646,
    34930, 89469, 65625, 164830, 171051, 232663, 41530, 215395, 226277, 185881, 81149, 232673,
    34945, 33906, 215437, 41542, 80877, 132208, 215619, 2347, 159194, 31856, 56773, 98845, 57740,
    144167, 85420, 162523, 215478, 222037, 224400, 13050, 129579, 183578, 215702, 51821, 226202,
    137794, 57012, 53123, 166242, 43255, 213781, 129641, 166285, 25377, 119588, 232699, 115028,
    226807, 92286, 99759, 147854, 147373, 102742, 230050, 176558, 112644, 135198, 232710, 87484,
    43346, 153792, 226563, 232735, 118243, 88708, 232751, 87521, 39517, 198274, 122998, 58473,
    195360, 3882, 58999, 221846, 232763, 84275, 51553, 68626, 3961, 177363, 122410, 2993, 223723,
    129662, 122418, 223734, 198024, 136290, 131470, 137879, 118132, 35408, 68839, 113908, 15135,
    102995, 77058, 85725, 90420, 48952, 138339, 188835, 197781, 111263, 64855, 207062, 114314,
    42064, 134211, 15161, 143180, 137364, 78085, 232782, 209172, 131843, 197935, 48527, 145882,
    25259, 3467, 230019, 48418, 219804, 232799, 56934, 92224, 112144, 28568, 222302, 215733,
    105951, 232815, 163459, 181724, 24560, 222431, 176864, 32328, 232817, 32351, 222563, 57335,
    232843, 3628, 232857, 106108, 155960, 51962, 136751, 93104, 232871, 147951, 105350, 190293,
    32360, 232889, 105448, 78372, 232905, 201693, 177522, 121692, 209337, 87292, 42628, 37464,
    4662, 135290, 43870, 226941, 147654, 201696, 192194, 51569, 4106, 122477, 232912, 222335,
    4147, 170467, 14856, 232930, 232957, 177060, 78758, 68423, 106795, 77853, 165949, 198126,
    66439, 160959, 209152, 232968, 232984, 40359, 147141, 25297, 177238, 15239, 66690, 233007,
    39457, 51509, 66877, 226916, 148276, 42509, 67801, 54669, 28307, 135277, 48795, 191970,
    129671, 230118, 25023, 59132, 68996, 227076, 222630, 233020, 162797, 233039, 192533, 139110,
    118975, 227121, 233040, 156873, 183362, 233068, 207642, 223804, 233079]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [233097, 69355, 87726, 198355, 94440, 233106, 186335, 233133, 103032, 115964, 5022, 223819,
    15816, 156998, 233143, 233154, 177974, 5112, 233169, 190454, 233192, 111379, 100141, 107191,
    233214, 216420, 190465, 233219, 216442, 233246, 233252, 233270, 233284, 233307, 44147, 198481,
    5272, 223886, 148892, 220437, 233322, 233337, 233345, 216653, 224548, 233365, 171893, 222862,
    233386, 233401, 233408, 233424, 163779, 36672, 149434, 99851, 44703, 214633, 198771, 117004,
    94874, 233443, 224574, 113311, 149500, 99255, 32838, 233456, 233484, 233488, 233511, 223932,
    71047, 233525, 233537, 233563, 233581, 222904, 211656, 95459, 233587, 6488, 228219, 204546,
    224594, 123735, 233602, 6557, 233624, 233643, 214060, 59855, 230187, 233655, 233668, 6798,
    233686, 230195, 222956, 233705, 233722, 222987, 233734, 233757, 220773, 174393, 134697,
    233769, 223017, 71773, 195771, 233790, 233800, 233823, 183102, 26476, 217713, 204740, 7568,
    145782, 233835, 233855, 79459, 233866, 124557, 233876, 233894, 136366, 140901, 233913, 233933,
    233945, 233966, 233969, 233999, 234006, 234024, 234032, 60585, 234051, 158284, 234066, 234092,
    72819, 223056, 96370, 223072, 60773, 234096, 217950, 179594, 234118, 234132, 125119, 8024,
    72993, 234144, 19026, 96586, 224128, 234170, 217993, 234189, 234201, 218021, 234212, 96697,
    234232, 221025, 97094, 234249, 231908, 234269, 169186, 234275, 234301, 234307, 231924, 234329,
    169269, 234347, 169342, 180134, 61889, 218614, 175029, 234365, 126093, 234369, 126104, 234385,
    223189, 99419, 200626, 229386, 74007, 126187, 223258, 234412, 234419, 182790, 117263, 20508,
    180391, 62395, 143852, 143871, 117276, 234447, 218825, 214215, 62416, 234450, 20671, 234471,
    234494, 234509, 234522, 142120, 234538, 234549, 213361, 234573, 206572, 180520, 142164,
    234588, 234602, 234611, 234636, 85094, 218954, 223320, 234643, 205916, 21267, 151499, 117421,
    133362, 74669, 27190, 126446, 231032, 234669, 47622, 229704, 21453, 234676, 21460, 234703,
    151643, 151660, 234719, 234721, 223374, 117528, 223378, 117537, 234738, 223402, 234758,
    234768, 133473, 126774, 22061, 75259, 99528, 133591, 129348, 234794, 117748, 234811, 172695,
    102505]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [75429, 127020, 214795, 27447, 40257, 27589, 120, 27565, 222133, 153144, 83115, 50712, 83132,
    75582, 164260, 27649, 52735, 22526, 54882, 214803, 111536, 134126, 75692, 54873, 119853, 423,
    127142, 31109, 219449, 158871, 86262, 50852, 31052, 104158, 31004, 50739, 224837, 22856,
    49586, 219439, 22717, 214848, 34883, 27676, 196774, 104509, 34798, 200166, 460, 215065, 75797,
    63470, 214917, 181298, 472, 34254, 80802, 63283, 369, 183139, 86648, 134832, 215033, 37254,
    183239, 152865, 83261, 234824, 23348, 885, 144749, 209083, 88867, 37608, 234834, 28142, 733,
    99542, 38331, 224970, 215141, 10838, 119577, 219552, 234848, 155203, 234877, 51280, 28408,
    170518, 48327, 109684, 234880, 215185, 145709, 55582, 10404, 40945, 219479, 80756, 219922,
    40348, 85391, 91866, 10288, 215118, 23447, 104921, 101405, 135059, 41367, 103519, 219665,
    120517, 112452, 189095, 3210, 53932, 89916, 76038, 41242, 131771, 175460, 98536, 56174, 53032,
    219638, 23125, 23294, 100246, 219725, 219748, 65186, 234901, 38636, 92162, 121034, 159119,
    29048, 215521, 135097, 232027, 127828, 65603, 165567, 105956, 234916, 66770, 234940, 101274,
    145978, 234948, 215853, 32087, 4756, 211851, 10150, 56124, 22842, 64483, 215162, 55993, 1443,
    10469, 56013, 136919, 160534, 64506, 23914, 85559, 92519, 28788, 197001, 225068, 234969,
    100276, 101479, 1949, 83652, 102865, 234981, 170683, 91967, 162674, 219816, 11216, 173787,
    136698, 188717, 222272, 33940, 42309, 136705, 235006, 92851, 13128, 77479, 183888, 66664,
    58032, 13203, 25579, 176514, 203690, 66090, 102707, 235010, 85476, 186207, 192296, 138130,
    209310, 92408, 211081, 90248, 112726, 224364, 216029, 166835, 25666, 68073, 215575, 67396,
    224473, 67475, 163652, 128657, 12951, 120593, 127393, 127415, 80793, 31330, 215098, 152019,
    55657, 92024, 11136, 2202, 89712, 65175, 235024, 224331, 42082, 133709, 81164, 221961, 210079,
    215648, 121924, 77317, 137680, 162528, 2528, 215684, 56856, 3424, 50663, 165391, 3486, 42193,
    235043, 222538, 196630, 145855, 197706, 121506, 172895, 215340, 101236, 36011, 112211, 90127,
    118167, 181539, 37377, 115124, 137843, 163587, 235067, 192167, 235080, 4426, 58201, 40516,
    223665, 215786, 4492, 128305, 13414, 235096, 222436, 235119, 235124, 148271, 106155, 185772,
    112697, 131419, 98745, 216185, 3790, 32398, 32045, 220188, 93842, 191946, 224100, 215868,
    132478, 102257, 13575, 37451, 159574, 153373, 156329, 222489, 138950, 146020, 68799, 176648,
    52091, 156339, 147431, 87668, 143437, 12916, 4272, 211965, 103023, 192464, 235145, 192521,
    235153, 235173, 235188, 107068, 202771, 235211, 94518, 139434, 216448, 69728, 221885, 224932,
    224523, 70069, 235225, 216585, 53579, 118991, 167697, 174323, 116965, 216964, 6020, 235243,
    235249, 235268, 217343, 235283, 230257, 7680, 235306, 235317, 136377, 235337, 235351, 235369,
    60717, 81884, 8074, 223102, 230333, 194121, 224614, 224631, 224653, 168633, 223125, 37506,
    158759, 218374, 218413, 218421, 218495, 218497, 187817, 8919, 218553, 221190, 206901, 224995,
    235380, 208732, 117212, 235406, 218785, 74208, 169471, 21101, 108554, 88220, 235420, 235425,
    111791, 213482, 235443, 133923, 108771, 27169, 194872, 235457, 126706, 221752, 210598, 98380]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [75390, 26, 54779, 60, 127122, 235477, 221441, 145375, 219489, 54947, 158971, 31515, 146654,
    63210, 22590, 219513, 173099, 55412, 27788, 235499, 82268, 66752, 214905, 136198, 63977,
    56176, 224954, 131111, 99736, 92836, 231776, 148008, 67784, 215990, 43722, 76752, 224315,
    80304, 91771, 1417, 127984, 10455, 111150, 76268, 88678, 159369, 105088, 85451, 11182, 48511,
    89479, 112356, 28910, 144246, 145914, 235513, 65412, 12369, 235523, 78203, 224429, 215508,
    39304, 159467, 58277, 52592, 184211, 110126, 105426, 235544, 24912, 54680, 224486, 14171,
    181639, 235559, 235574, 221131, 235587, 8965, 47391, 224749, 218777, 235606, 219332]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [235625, 75413, 22399, 164, 100656, 219412, 85344, 54947, 235644, 63268, 37854, 129874, 103389,
    136887, 63210, 55049, 82104, 129946, 170271, 9439, 99592, 230819, 222121, 127084, 34437,
    181290, 55184, 63381, 75751, 23028, 54385, 185201, 164473, 127588, 175416, 214905, 75992,
    31162, 127546, 55794, 83557, 39283, 235650, 85533, 80304, 91771, 75888, 127984, 235675,
    120302, 769, 91825, 55549, 235682, 197744, 235707, 105280, 58369, 231776, 148008, 68038,
    235726, 34452, 48352, 31295, 51703, 104929, 1417, 222222, 171009, 134145, 64171, 235742,
    112320, 226261, 164868, 56717, 83761, 226541, 195299, 226380, 235754, 166216, 235768, 235785,
    77492, 102969, 144993, 147911, 235796, 13482, 235823, 216044, 235837, 235855, 14171, 184727,
    210283, 192738, 190703, 222937, 18337, 79416, 235856, 235574, 235883, 46585, 235892, 61596,
    229469, 188279, 235909, 219113, 63033]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [75390, 54779, 235625, 27481, 54805, 164, 100656, 235477, 103389, 63381, 82104, 9439, 145375,
    34437, 37854, 235932, 164473, 181290, 214368, 31515, 221441, 75751, 31224, 55412, 235644,
    34845, 31162, 235951, 235957, 127546, 91771, 75888, 56176, 83557, 224429, 99736, 197744,
    105280, 148008, 224315, 34452, 185201, 10455, 1085, 37950, 164868, 235974, 28910, 235990,
    195299, 226380, 235682, 65997, 166216, 39283, 235768, 39304, 236014, 235707, 104004, 77492,
    147896, 147911, 92379, 52592, 29371, 202737, 235855, 224486, 43908, 236028, 190703, 137048,
    18327, 18337, 103706, 235574, 236038, 236054, 108106, 218777, 109379]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [26, 60, 127122, 235477, 219412, 82104, 38301, 9272, 63210, 214892, 222121, 54947, 63268, 22590,
    219489, 34437, 158971, 63536, 181290, 75751, 75992, 127584, 76752, 173099, 104929, 127984,
    875, 55412, 82268, 214905, 164701, 56176, 146760, 769, 85451, 159404, 12502, 92836, 67784,
    58887, 177607, 29371, 224315, 48352, 80304, 1570, 136960, 1038, 1417, 222222, 171009, 100945,
    63977, 63837, 88678, 236072, 159369, 105088, 48511, 112320, 28866, 56717, 236093, 236109,
    215508, 166216, 78222, 159467, 184211, 216044, 155358, 54173, 67040, 115360, 216085, 24912,
    54680, 224486, 14171, 181639, 236113, 216347, 223847, 195577, 236140, 216606, 116625, 157194,
    94769, 217137, 217242, 222937, 26384, 235574, 61747, 218565, 229469, 218777, 74428, 219113,
    184976, 219332]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [38271, 60, 82041, 127020, 40257, 22336, 37301, 22399, 9150, 131340, 164277, 221441, 85344,
    164260, 214803, 129874, 91354, 222133, 27577, 82104, 29876, 33537, 219439, 127084, 27649,
    103385, 54827, 54882, 55049, 423, 63256, 63381, 160451, 127165, 209083, 27613, 75992, 99592,
    170271, 34769, 49586, 230819, 164, 40311, 460, 31162, 34437, 54385, 75797, 31004, 75751,
    214992, 236157, 226055, 230844, 223546, 236164, 86693, 27644, 9439, 86819, 222121, 214866,
    91591, 127334, 80404, 206929, 235742, 41164, 158923, 234877, 75879, 117883, 127588, 10802,
    76683, 34798, 22893, 10838, 100827, 23898, 1512, 127467, 10070, 235951, 184885, 131148,
    197439, 10404, 54636, 1570, 234834, 38724, 82356, 23914, 23528, 120694, 13065, 39283, 232027,
    235768, 236184, 165567, 57199, 224970, 1013, 89916, 82329, 54543, 63874, 51703, 130293,
    222222, 111552, 111952, 129562, 55794, 134145, 131771, 89753, 56717, 236197, 236211, 226346,
    28491, 200314, 215502, 165021, 121034, 222538, 188989, 236234, 135097, 11249, 236245, 202514,
    102969, 13254, 77529, 122153, 236269, 110139, 216029, 231816, 130012, 88774, 67577, 104921,
    127546, 127415, 171009, 175460, 223595, 37950, 81164, 81189, 65762, 236109, 92097, 131376,
    215452, 120926, 236280, 83777, 165317, 203634, 162656, 12332, 1953, 102865, 83677, 232043,
    76943, 2669, 2110, 51783, 65927, 11734, 24421, 236297, 226735, 171273, 166216, 188717, 183625,
    48574, 101236, 90127, 231456, 105956, 122889, 231473, 105243, 33961, 66824, 227015, 236304,
    144017, 101296, 36367, 176954, 106155, 66133, 185781, 114548, 147984, 98745, 3790, 13482,
    90248, 106215, 224360, 236322, 57476, 235837, 13596, 112801, 177629, 68073, 54176, 112829,
    68799, 90297, 52091, 106572, 147431, 122526, 90356, 236346, 224473, 58594, 114974, 25965,
    93444, 210240, 12951, 95055, 236367, 95098, 236371, 228184, 228253, 236393, 193433, 143650,
    26403, 193658, 236411, 236427, 236446, 235306, 236457, 235317, 235856, 153698, 235574, 231847,
    232051, 236464, 235883, 236484, 235892, 33218, 79988, 74140, 231949, 236501, 229469, 235392,
    231089, 231107, 113404, 230983, 180625, 218960, 229636, 211005, 108771, 229747, 231974,
    236523, 236538, 169836, 50170, 195224, 142997, 63033, 231985, 98380]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [214795, 126989, 27447, 54873, 63268, 27589, 129946, 127142, 9394, 52735, 63210, 85533, 86262,
    119853, 109627, 134806, 27676, 219475, 104509, 100656, 31109, 369, 120157, 196774, 23125,
    153144, 37254, 236557, 215033, 104404, 145709, 91866, 92851, 224837, 40945, 10150, 170518,
    690, 10288, 234848, 120517, 173787, 215521, 201639, 209208, 32087, 3210, 83132, 34452, 31295,
    56124, 51068, 41242, 80793, 160534, 64506, 23294, 85391, 219999, 236569, 162528, 236584,
    48411, 146977, 147335, 25452, 112452, 189095, 235067, 112697, 131419, 148008, 156329, 4272,
    60717, 8074, 194121, 228897, 218374, 218421, 221190, 205280, 180382, 218787, 230524, 235420,
    213482]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [14, 40285, 22278, 63135, 54805, 9272, 9250, 126989, 27589, 54846, 119853, 29853, 100656,
    236603, 230858, 63210, 9390, 9394, 85533, 23306, 85391, 109550, 40945, 34233, 38301, 236557,
    206084, 91866, 10288, 83132, 153144, 131717, 160534, 170358, 236618, 88929, 23150, 219999,
    236637, 162530, 177227, 203671, 57032, 25452, 98890, 137013, 29328, 166680, 232110, 84844,
    124455, 236647, 232117, 231869, 236664, 228897, 231879]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [14, 40285, 54805, 9272, 129946, 126989, 127142, 27589, 33836, 10961, 119853, 100656, 50852,
    235650, 219449, 9394, 28754, 145709, 224837, 85533, 27676, 236603, 35376, 85391, 91866,
    153144, 40945, 153548, 214368, 206084, 236679, 83132, 34233, 131717, 63911, 236698, 41242,
    160534, 236618, 37619, 23125, 219999, 236637, 236584, 181494, 57032, 25452, 98890, 105280,
    176891, 131419, 148008, 137013, 29328, 32087, 112509, 236718, 236647, 8074, 231869, 194121,
    218421, 236726]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [22278, 27447, 126989, 29853, 54805, 48150, 9272, 54846, 119853, 33836, 38301, 63210, 49504,
    88721, 109550, 86262, 10961, 52735, 9394, 34233, 219475, 203521, 31109, 23125, 9390, 225998,
    222162, 104508, 146862, 54901, 209110, 109642, 170518, 155527, 122584, 32087, 131717, 10207,
    88929, 111150, 80802, 23294, 206084, 10288, 236569, 137359, 236637, 162528, 236750, 236584,
    231743, 203671, 57032, 147335, 25400, 25579, 114517, 215853, 226624, 29328, 124455, 72770,
    228833, 8074, 231869, 236664, 230333, 228897, 231879, 218374, 218421, 236726, 175052, 230524]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [75390, 75413, 235625, 27481, 40257, 127020, 54805, 9150, 27555, 100656, 27589, 129946, 83132,
    164, 134806, 50852, 103389, 153144, 214803, 82104, 127084, 63381, 119853, 158871, 111536,
    129874, 164260, 219449, 22526, 34767, 366, 54882, 158923, 54873, 235650, 27649, 235932,
    127165, 91354, 219439, 37854, 75751, 224837, 27934, 27676, 37254, 22856, 127142, 34883, 40945,
    236756, 153548, 214992, 196774, 885, 120, 221441, 235644, 9439, 181290, 54385, 86648, 31162,
    83557, 31356, 38325, 34437, 164473, 64707, 234824, 1570, 85391, 127334, 185215, 23348, 117883,
    145709, 206929, 38187, 91866, 234848, 214848, 99542, 22717, 34798, 369, 235951, 690, 63283,
    127546, 1565, 91771, 131771, 152019, 80802, 64250, 226125, 112452, 31295, 56124, 37608, 41242,
    30190, 31330, 23125, 28754, 170518, 10706, 232027, 236779, 163587, 105280, 224970, 104921,
    34452, 80400, 10150, 10838, 129562, 75888, 64487, 134145, 80793, 136917, 98536, 215098,
    219725, 89753, 215684, 121034, 235682, 236679, 39283, 235768, 42309, 197744, 101236, 165567,
    92851, 90127, 25452, 58032, 102707, 105243, 77529, 122153, 147896, 138507, 101274, 92379,
    138130, 176954, 112697, 148008, 156305, 236795, 32087, 102552, 57553, 211851, 50739, 234834,
    28142, 63911, 22893, 127415, 28408, 22842, 171009, 175460, 1443, 56013, 88923, 160534, 37950,
    55657, 64506, 56062, 28788, 236810, 114284, 49614, 236828, 234969, 164868, 138381, 65186,
    2298, 235024, 219999, 81164, 56717, 236836, 65762, 30360, 221961, 210079, 236211, 83777,
    236855, 77317, 12332, 83652, 102865, 65776, 234981, 170683, 31872, 65870, 12339, 53116,
    226380, 159119, 236875, 222538, 224429, 166216, 109832, 57086, 197766, 215340, 33940, 215366,
    43246, 235006, 235707, 236887, 36011, 104896, 57199, 39354, 37377, 77492, 92299, 114470,
    112590, 144993, 85476, 186207, 207447, 66824, 4443, 58201, 236304, 235119, 176623, 235796,
    236896, 185772, 58369, 131419, 98745, 54176, 198303, 68799, 52091, 66260, 195390, 66279,
    147431, 90356, 4756, 132197, 4272, 202737, 235855, 67516, 112509, 192464, 15660, 184707,
    184727, 235153, 78936, 43908, 236914, 149555, 190703, 224266, 157680, 193658, 236939, 144815,
    193673, 236718, 208629, 236950, 167924, 193704, 137048, 72477, 79416, 235317, 162494, 235856,
    104078, 235574, 236038, 236054, 236960, 212967, 158757, 152692, 8919, 218553, 145343, 236988,
    236998, 225005, 237018, 237036, 117212, 229469, 235392, 231089, 237045, 21415, 129177, 47635,
    237062, 219112, 21538, 231974, 237073, 199858, 237098, 210598, 63033, 98380]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [75429, 214795, 49460, 235477, 127267, 75582, 10895, 144749, 214368, 27788, 31052, 63470,
    183139, 460, 215033, 50712, 219475, 155203, 120302, 181298, 237112, 23294, 56176, 145978,
    164701, 120593, 80426, 56174, 1786, 215648, 103973, 173787, 136698, 136705, 127828, 118167,
    76744, 25579, 115124, 235010, 66770, 237133, 92408, 153373, 143437, 94518, 237136, 218374,
    218495, 224749, 218777, 237152]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [14, 38271, 82041, 33537, 22336, 163388, 460, 214368, 22399, 37301, 29876, 160451, 75992,
    155203, 120302, 75797, 31004, 9394, 34769, 236603, 27644, 236164, 131717, 63874, 75879,
    111552, 55794, 236637, 121342, 83677, 57984, 102969, 153612, 176891, 4574, 68073, 112829,
    137013, 236346, 114974, 237178, 218374, 224749]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [49460, 75582, 22399, 27616, 10895, 31052, 75787, 34769, 163388, 817, 27788, 136150, 460,
    214368, 223546, 120302, 29876, 75984, 63470, 155203, 236603, 50712, 181298, 111552, 1427,
    23294, 190070, 78183, 121487, 4574, 163063, 131717, 56174, 236618, 81059, 202245, 100276,
    51386, 1900, 136698, 183548, 136705, 127828, 12002, 236245, 76744, 98890, 235011, 66770,
    176891, 227017, 237199, 213754, 80726, 92408, 153373, 118362, 207700, 177872, 237211, 237226,
    236464, 218374, 237238, 224749, 218777, 237254]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [214795, 82041, 75582, 22336, 22399, 222133, 31052, 144749, 817, 31004, 214368, 223546, 9394,
    322, 219475, 460, 55794, 175416, 50712, 75797, 160451, 75992, 155203, 120302, 29876, 181298,
    54636, 237112, 23294, 10288, 190070, 1786, 76752, 120593, 130293, 100276, 236197, 1953,
    173787, 136698, 136705, 127828, 236245, 102969, 25579, 92408, 145978, 68073, 153373, 112829,
    222489, 177872, 115892, 235211, 237136, 218374, 218421, 188279]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [22307, 214795, 27447, 22336, 22399, 60, 63163, 83115, 164260, 222133, 54882, 22526, 214803,
    52735, 31004, 75797, 423, 86262, 31109, 9272, 63210, 104158, 75992, 75751, 38301, 209083,
    160451, 49586, 63268, 9791, 99592, 109627, 80454, 109584, 99542, 31162, 219479, 214917,
    120157, 769, 9862, 181290, 215065, 104508, 628, 460, 34437, 83557, 33686, 222121, 91535, 9908,
    472, 55794, 80802, 86892, 214870, 215033, 55174, 23348, 37608, 875, 237266, 38616, 214992,
    80756, 64506, 63837, 64046, 226045, 23493, 109684, 146829, 54636, 75888, 51068, 104404,
    145709, 127378, 184885, 127588, 10802, 88867, 2130, 215178, 120587, 100945, 127984, 152019,
    230652, 10739, 196726, 80304, 120593, 130293, 28054, 1417, 41363, 38765, 82356, 170518, 41164,
    175416, 219725, 1137, 222222, 175462, 103519, 111150, 23914, 23125, 23294, 23447, 92607,
    206720, 102865, 173787, 77444, 1406, 170989, 37893, 63977, 85559, 10404, 64793, 173691,
    165143, 219748, 147231, 237281, 101479, 12128, 57668, 1949, 162528, 120694, 41698, 11249,
    112279, 65603, 58887, 106215, 222476, 138620, 13575, 177607, 68073, 186100, 28695, 76752,
    135059, 171009, 1085, 92519, 159369, 89712, 1739, 35735, 112320, 85586, 104583, 226261,
    226521, 236569, 137417, 28866, 56717, 166057, 161601, 102849, 56335, 120926, 143291, 222507,
    226541, 215502, 13065, 222538, 226735, 188717, 135097, 211059, 237299, 13203, 122889, 222386,
    25579, 105243, 137843, 32314, 112452, 114517, 237318, 105330, 81451, 92408, 185781, 145976,
    211081, 32045, 221806, 93842, 191938, 224360, 87551, 57459, 166835, 162421, 215853, 68038,
    230110, 165728, 156329, 66978, 221864, 32087, 201002, 29371, 24912, 53002, 237333, 42009,
    12951, 14171, 3210, 100276, 2272, 224331, 133709, 98661, 81189, 173381, 226325, 1900, 56796,
    1953, 215684, 2009, 76954, 171218, 128086, 161631, 50663, 152051, 226380, 41682, 166216,
    109832, 183625, 87238, 33940, 11941, 127828, 48574, 25410, 118167, 37377, 128196, 102969,
    136271, 115042, 25528, 14296, 12586, 144993, 159467, 33961, 223663, 68497, 223665, 143230,
    143374, 105416, 147998, 58369, 216185, 32398, 32418, 234948, 224100, 219827, 223696, 25666,
    93907, 159574, 112829, 222489, 91127, 146020, 68799, 87569, 90297, 42824, 209208, 165889,
    58594, 143437, 89903, 43023, 195539, 25965, 236113, 156774, 237349, 183930, 69281, 139218,
    107014, 235188, 115892, 15770, 35438, 216358, 216375, 223835, 222745, 237371, 190444, 237379,
    139434, 212053, 139561, 237398, 223847, 237411, 237437, 69971, 44219, 16306, 216609, 227424,
    204272, 87869, 149021, 237455, 157194, 149417, 94769, 167798, 17278, 32879, 222864, 222937,
    6840, 223003, 123911, 184047, 223945, 45715, 228441, 230253, 230257, 237464, 144057, 236446,
    60717, 198902, 237476, 8074, 96518, 223102, 230333, 224150, 236484, 46585, 37506, 125319,
    218374, 218421, 237493, 237508, 135830, 237524, 218565, 169293, 237543, 229288, 213242, 73886,
    235382, 229469, 231089, 230504, 218787, 229494, 230524, 237565, 223278, 180621, 202049,
    237581, 117346, 237597, 37046, 47561, 235420, 219045, 108771, 21390, 229688, 229732, 237615,
    223335, 224169, 219113, 237624, 47748, 126706, 137132, 136071, 136091]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [26, 40257, 111536, 129405, 153144, 50712, 82104, 75582, 27589, 31052, 134126, 50852, 27653,
    214892, 109532, 214905, 369, 22717, 158971, 63536, 175635, 161551, 161254, 201529, 27676,
    31151, 152865, 196774, 111278, 224023, 219922, 85893, 690, 214848, 22590, 53932, 34254,
    234834, 76038, 1443, 144749, 23621, 144386, 234877, 51280, 104929, 55657, 1325, 55582, 83481,
    219552, 55412, 235024, 39283, 219447, 40945, 9708, 146668, 209110, 56124, 164670, 136960,
    221776, 215162, 53032, 10706, 40348, 91825, 224057, 3252, 154230, 99996, 120685, 162674,
    232027, 101274, 138130, 112689, 102257, 52091, 15106, 1570, 127415, 215141, 28408, 10838,
    55993, 10469, 160534, 31330, 219638, 48327, 35709, 92024, 11136, 28788, 197001, 105088, 85451,
    23967, 65186, 42082, 101004, 137680, 92136, 11632, 3486, 121034, 29048, 215521, 222272,
    172895, 136705, 101236, 197884, 186207, 66752, 192296, 215786, 13414, 209310, 185772, 131419,
    112748, 215868, 37451, 171401, 166914, 67396, 224473, 224910, 160701, 107068, 216347, 202771,
    94518, 237645, 216448, 224932, 216606, 53579, 222820, 237649, 216964, 163836, 217137, 217242,
    26384, 217343, 220821, 217468, 237679, 7680, 194121, 168633, 61747, 235406, 21101, 108554,
    88206, 27169, 184976, 62768, 221368, 219332]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [38271, 29853, 40257, 131342, 91354, 48150, 82041, 134126, 82104, 9346, 54846, 29876, 27577,
    75463, 164277, 170271, 9390, 164, 85344, 225998, 31275, 219439, 33537, 63256, 129874, 40311,
    161254, 86693, 54827, 161551, 31316, 27613, 223546, 27653, 34883, 222162, 226055, 230844,
    64171, 23621, 134055, 86819, 83481, 76683, 39283, 232027, 127086, 201529, 53932, 91591,
    146668, 144386, 1570, 164670, 10838, 88929, 224446, 25400, 237687, 78746, 127165, 158923,
    129423, 209110, 131717, 38570, 82329, 127546, 10150, 54543, 10207, 129562, 134145, 223595,
    222336, 83777, 165317, 165021, 203671, 57032, 171273, 235768, 38679, 39399, 143331, 88491,
    66752, 186222, 235067, 110139, 106155, 223631, 48779, 39525, 215874, 3108, 106811, 93444,
    236427, 124455, 124474, 228833, 237709, 236726, 237715, 205280, 229300, 223972, 223243, 74140,
    231073, 231107, 229636, 229747, 200710, 195224]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [127020, 82041, 40257, 120, 111536, 50712, 164, 153144, 82104, 83132, 91354, 75582, 27589,
    54873, 235644, 134126, 22856, 27649, 55049, 119853, 127084, 75692, 85344, 214905, 9439,
    219439, 170271, 129874, 63283, 27676, 34798, 369, 161254, 33537, 63381, 163407, 196774, 34883,
    111278, 226024, 175635, 226055, 111093, 31295, 41242, 144749, 160903, 181298, 224970, 76038,
    234880, 40945, 144386, 55184, 54385, 104921, 234877, 10838, 55582, 690, 223546, 86693, 39283,
    232027, 234916, 230844, 34452, 127546, 56124, 1570, 51703, 64483, 215162, 38724, 100974,
    223595, 64171, 10706, 28788, 65186, 235024, 215521, 235768, 222272, 136705, 101274, 138130,
    112697, 147431, 214848, 53932, 89916, 10150, 63874, 234834, 87372, 127415, 134145, 131771,
    80793, 1443, 160534, 127467, 237728, 48327, 164545, 40348, 91825, 235742, 224057, 65013,
    11136, 190070, 164868, 89753, 81164, 236211, 12332, 155199, 162674, 121034, 121506, 77479,
    78256, 163587, 226884, 85476, 186207, 138507, 4426, 13414, 209310, 185772, 131419, 90248,
    112726, 37451, 88774, 67396, 224473, 160701, 201498, 93444, 237758, 184727, 235153, 35066,
    237773, 184367, 53579, 174323, 149555, 217335, 235574, 231847, 194121, 61596, 208732, 195970,
    231073, 235392, 108554, 229636, 229747, 126870]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [29853, 82041, 50712, 102355, 75609, 129405, 48150, 22432, 75582, 235644, 22569, 27653, 85344,
    214892, 33537, 9390, 54846, 222149, 369, 22590, 40456, 85893, 11095, 86675, 119983, 27613,
    75650, 158971, 226024, 111093, 34498, 161254, 54827, 201529, 215185, 111278, 31437, 31259,
    226055, 10838, 76038, 223595, 10469, 83481, 223546, 129423, 160903, 50839, 111952, 10207,
    223604, 86693, 134126, 183139, 222162, 38570, 32166, 53036, 144248, 39525, 214848, 34237,
    9708, 134055, 146668, 40415, 56221, 104929, 48370, 10682, 65186, 51423, 36149, 39283, 222272,
    197884, 222309, 39399, 222403, 101274, 67716, 223623, 216120, 224910, 67593, 219447, 209110,
    1570, 160937, 80778, 215162, 55657, 35709, 109652, 223576, 65013, 160595, 92028, 215605,
    226229, 85449, 1751, 101460, 147057, 222336, 215452, 170669, 165317, 230697, 66562, 165021,
    57032, 215523, 48555, 136705, 38679, 183892, 203690, 143331, 164056, 15296, 237785, 112631,
    226890, 88491, 186207, 66752, 230066, 215792, 213754, 176598, 14605, 106153, 122323, 224095,
    112748, 215868, 220197, 37451, 137893, 13735, 78746, 84384, 24948, 43755, 113012, 77898,
    115671, 216242, 223777, 107068, 107111, 237645, 139533, 211489, 216606, 222820, 223896,
    237649, 237801, 237820, 163836, 216987, 217137, 26384, 217468, 124474, 228833, 79641, 236726,
    237839, 237715, 223972, 110824, 74140, 237848, 108554, 229636, 229747, 184976, 126870, 219332]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [221761, 40284, 22307, 22336, 37566, 102355, 9169, 83086, 63163, 54846, 131569, 129405, 222149,
    232522, 214816, 100697, 40918, 22590, 83143, 31012, 219447, 222113, 52735, 277, 63256, 75667,
    158870, 9390, 55064, 119983, 37249, 52558, 113779, 225686, 27953, 23092, 387, 34237, 38301,
    91464, 129921, 88721, 154038, 214917, 158971, 111646, 225670, 100743, 146668, 209110, 232370,
    215006, 111093, 222162, 214932, 230668, 9754, 50839, 183157, 237857, 172719, 170044, 170176,
    173130, 104343, 103519, 100877, 85557, 35690, 50945, 226045, 183195, 215187, 34483, 184606,
    55452, 222191, 161051, 219526, 114105, 23177, 35588, 120248, 170989, 120593, 10207, 10848,
    41219, 10733, 237886, 222192, 23447, 223576, 49908, 64707, 56221, 104948, 222020, 1145, 98578,
    104508, 10682, 83573, 237901, 51309, 136222, 160937, 28054, 37893, 38757, 23483, 64506,
    226130, 28147, 91048, 223595, 48370, 53036, 85542, 64307, 175580, 237910, 10517, 237929,
    30141, 170301, 237112, 213685, 22981, 40415, 80304, 28384, 104404, 1406, 130301, 87374,
    215176, 170518, 54005, 10783, 80778, 221776, 215166, 10214, 1512, 215141, 56176, 197799,
    215258, 147034, 41528, 28832, 215270, 135007, 221612, 38998, 147789, 51265, 57942, 92028,
    30337, 35735, 219979, 154111, 221533, 234967, 41508, 184669, 237947, 2274, 101460, 159181,
    33906, 237281, 215970, 57668, 31704, 183264, 77330, 1949, 66562, 51867, 65489, 147486, 185581,
    65521, 29115, 207167, 222549, 51962, 215792, 237964, 235124, 105382, 128375, 14605, 58793,
    176933, 58809, 105426, 237981, 39536, 78504, 225163, 237984, 135321, 24787, 166508, 36101,
    173691, 155784, 89588, 238005, 225712, 164838, 64895, 238031, 65659, 238035, 51744, 28857,
    4360, 80853, 147057, 36149, 222336, 23633, 41614, 192107, 84141, 11609, 28214, 170669, 195414,
    144480, 101528, 215684, 203859, 76943, 65844, 171218, 200305, 238057, 190200, 147131, 226546,
    11734, 203671, 51845, 132286, 165448, 42342, 53145, 234998, 121210, 170752, 137401, 12030,
    202514, 215733, 93657, 238075, 92887, 58724, 135124, 192129, 238081, 85487, 66828, 192340,
    100412, 77573, 238100, 203788, 110118, 67712, 36047, 67801, 83884, 102249, 238113, 25638,
    58865, 93898, 195360, 138236, 215874, 42550, 87301, 147654, 128502, 42669, 52851, 24685,
    219865, 145570, 238141, 136290, 238144, 232177, 137899, 171521, 223749, 177060, 13753, 224179,
    78636, 13853, 225935, 170856, 175477, 230751, 152090, 176701, 78701, 138822, 215605, 181463,
    238173, 238184, 109906, 238196, 238221, 133709, 220008, 166057, 91948, 185249, 82272, 176468,
    165358, 131758, 144349, 230898, 80471, 171233, 35766, 200903, 56913, 56444, 78182, 173787,
    197884, 77450, 102692, 198166, 98855, 128204, 81360, 181690, 184174, 58020, 114418, 227007,
    102989, 122899, 67656, 147382, 111211, 164058, 147883, 13288, 236269, 15298, 112613, 112631,
    185658, 135198, 78296, 213805, 216162, 66877, 15405, 2846, 118293, 223425, 32410, 223685,
    39517, 58887, 112744, 223631, 138246, 58482, 135277, 221846, 128495, 58528, 112801, 156273,
    230106, 132106, 198313, 119762, 238238, 3046, 220276, 52090, 122494, 93241, 100053, 198077,
    238246, 238265, 222077, 77744, 238276, 147251, 144325, 1927, 77355, 2106, 235754, 92909,
    185635, 85639, 222431, 226890, 185999, 238294, 82652, 236305, 147984, 122336, 221824, 67937,
    223723, 4714, 222593, 222335, 4137, 200966, 238305, 192403, 238323, 238336, 139017, 238360,
    222630, 238370, 233020, 154497, 238384, 192533, 238406, 238429, 238435, 223777, 94382, 233044]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [238454, 238479, 238480, 139130, 159839, 139184, 238504, 233097, 238524, 233106, 222698, 190394,
    103032, 223819, 222728, 235215, 69473, 238536, 227258, 223835, 233143, 238553, 111383, 139505,
    118535, 189292, 238562, 223865, 233246, 212085, 238579, 225222, 171807, 87784, 233307, 192745,
    116205, 116226, 238594, 238619, 116258, 238630, 160808, 216609, 238644, 148892, 201798,
    233337, 216682, 5622, 220472, 238658, 101937, 227703, 208169, 149133, 238680, 238699, 238705,
    238732, 238737, 238760, 225269, 238772, 116875, 238798, 82824, 204397, 222864, 238812, 222894,
    157355, 204414, 217088, 128731, 233537, 193277, 233567, 71142, 32943, 238824, 238847, 238852,
    238876, 95287, 238891, 157407, 238897, 238923, 238942, 238944, 197118, 238967, 238982, 238996,
    71454, 239013, 239034, 239041, 146525, 146530, 153654, 211234, 239056, 145080, 209714, 17863,
    239078, 71883, 239098, 7267, 239114, 239129, 72068, 239147, 232262, 239153, 239183, 18111,
    239194, 239214, 153693, 217652, 239226, 239238, 232295, 239260, 95724, 99332, 239267, 239294,
    239303, 7879, 234118, 234128, 198986, 61084, 61090, 239321, 18987, 200587, 19067, 19151,
    220994, 223115, 53694, 239343, 239356, 50505, 239373, 194206, 162636, 239391, 146301, 194230,
    228981, 218076, 239395, 239414, 174751, 239439, 239453, 225525, 53712, 239461, 239477, 239490,
    239505, 239525, 239549, 230352, 133059, 239564, 230381, 130797, 239570, 179853, 214738, 53781,
    125558, 218214, 153426, 125752, 179992, 230422, 239597, 239609, 239620, 213257, 230797,
    239646, 191069, 223972, 229317, 73886, 218718, 218720, 20347, 141941, 239656, 239669, 130879,
    239692, 229384, 239703, 130888, 180275, 239727, 237038, 205370, 239729, 239751, 239766,
    239790, 206760, 97587, 239792, 188211, 239818, 239824, 223278, 142120, 232325, 231613, 239844,
    239857, 239883, 20910, 231001, 21016, 231014, 175075, 239896, 85094, 202051, 74428, 218915,
    102086, 97834, 62564, 225552, 239919, 239925, 142321, 239938, 239953, 47561, 108612, 151384,
    126399, 239980, 239999, 206777, 229704, 219092, 223350, 237624, 27227, 180967, 240012, 223524,
    229795, 240030, 225976, 213631, 240032, 240063, 240076, 172656, 229854, 240086, 240104,
    240118, 240137]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [34151, 37310, 27589, 60, 27459, 214795, 80346, 98399, 54882, 40879, 31004, 48195, 30987, 75609,
    48150, 48186, 40861, 22569, 222133, 31569, 9534, 75797, 146654, 27787, 151919, 53973, 80536,
    219479, 9205, 28105, 206056, 75558, 48174, 214892, 83115, 164305, 40891, 175, 75984, 22461,
    82095, 48238, 34273, 38382, 240148, 10982, 31088, 134055, 120113, 215074, 134126, 240169,
    114078, 80454, 164364, 63628, 85893, 22785, 9503, 196714, 153538, 27819, 31437, 119956,
    225893, 623, 170127, 63610, 10166, 240187, 85907, 201529, 127393, 120330, 100860, 24288,
    50303, 75620, 214905, 54536, 48455, 51156, 41275, 10706, 240194, 55144, 120627, 1666, 76218,
    23469, 224197, 10902, 51054, 215215, 10765, 240208, 29990, 23203, 31109, 32166, 64521, 240237,
    103954, 240248, 89390, 109652, 80521, 225851, 104929, 23839, 100949, 41252, 219683, 129963,
    93126, 32373, 147732, 109582, 154158, 40456, 23864, 55993, 164719, 1441, 64206, 87097, 104467,
    30057, 63837, 33672, 64783, 48495, 67600, 31543, 120885, 120797, 225768, 93639, 215508,
    215549, 48555, 114329, 215366, 220157, 104749, 102937, 138411, 215757, 12584, 122207, 155334,
    144723, 68799, 25820, 24767, 240261, 99940, 63774, 50273, 55640, 64024, 131771, 1085, 23898,
    41200, 219640, 221474, 76817, 91729, 55397, 80614, 51723, 159369, 232576, 92607, 89979,
    161068, 81168, 78056, 225077, 11626, 40439, 197958, 145823, 153176, 240273, 197706, 51479,
    112144, 165490, 50386, 112383, 42323, 104705, 25385, 105929, 115027, 183892, 37391, 189056,
    200912, 176518, 105243, 132400, 186203, 235075, 215786, 14498, 93729, 240289, 92412, 106153,
    105416, 110152, 221806, 138677, 171441, 123023, 225055, 121802, 215905, 67040, 36442, 93282,
    30280, 41946, 67327, 231225, 104387, 88867, 101413, 23259, 64046, 170389, 1325, 88676, 214610,
    219738, 35713, 1751, 206720, 171058, 215285, 2383, 225863, 215648, 240312, 220025, 240321,
    154273, 1953, 147277, 173396, 42160, 48527, 231454, 136990, 164964, 50663, 164998, 215702,
    223415, 225115, 155595, 236679, 188717, 28240, 240349, 215351, 240361, 13089, 12502, 66604,
    13135, 12529, 14238, 237299, 159217, 240380, 66664, 132382, 128227, 222358, 185965, 138451,
    25577, 66078, 105209, 240395, 185975, 222411, 98906, 138093, 13357, 84184, 66752, 192296,
    31976, 240401, 161745, 215990, 240429, 93840, 191938, 87537, 2911, 209315, 215853, 49713,
    36389, 87322, 37465, 171401, 171414, 209356, 220251, 156329, 222489, 224223, 166914, 221865,
    67116, 68195, 216085, 240435, 200950, 93311, 172737, 138781, 154414, 240458, 154482, 216242,
    78856, 162793, 69213, 69265, 216347, 240471, 240487, 240511, 240526, 171758, 167017, 192756,
    212171, 202815, 240530, 167254, 208057, 216695, 225956, 149098, 167479, 216822, 240550,
    240567, 240585, 240595, 240610, 217105, 59592, 95422, 240626, 59762, 225366, 230223, 157676,
    224267, 225396, 167909, 39819, 140510, 71925, 95620, 45734, 225813, 79316, 72063, 217543,
    240647, 217600, 217616, 220907, 45864, 95697, 240662, 240677, 240691, 19560, 175528, 230403,
    179954, 218653, 73836, 210971, 240708, 240734, 240750, 240765, 21101, 240781, 225551, 108719,
    133345, 133923, 219060, 225595, 21595, 219124, 109023, 240792, 175187, 21760, 221743, 219278,
    109213]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [54780, 22264, 75385, 27447, 91433, 100663, 9194, 86820, 188627, 30001, 158901, 83753, 75692,
    9272, 49484, 154030, 76185, 211734, 54878, 240809, 10542, 118167, 38331, 51668, 1271, 111150,
    225912, 12272, 240819, 38694, 105170, 12602, 128282, 115124, 123060, 2130, 63877, 89522,
    51129, 120587, 80418, 63977, 1463, 152029, 76140, 92519, 215223, 33893, 101136, 215236, 65109,
    11562, 171083, 12195, 131098, 170644, 92729, 225103, 2060, 121044, 28532, 215523, 206378,
    57984, 240846, 14304, 14330, 14354, 106049, 112652, 240859, 143411, 123257, 93349, 225192,
    138992, 178680, 172121, 193809, 179095, 225501, 124282, 218635, 129060, 219286]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [27515, 22327, 29853, 22863, 235474, 50758, 9250, 30001, 31070, 214870, 104108, 89200, 109567,
    9301, 9272, 22663, 152982, 40817, 54925, 38337, 31162, 230845, 143038, 27534, 231179, 184808,
    146699, 63381, 75751, 63738, 203203, 81039, 164386, 127382, 119530, 38331, 49594, 99592,
    55588, 111952, 11095, 82625, 119929, 22607, 89522, 51129, 10018, 80418, 1280, 86659, 35708,
    111075, 86355, 121337, 240875, 114393, 105170, 12602, 143331, 148290, 42756, 161824, 51005,
    120726, 240882, 197349, 135059, 120587, 51068, 86867, 1219, 76624, 114128, 104583, 81127,
    184678, 56721, 170638, 137359, 232984, 120694, 11699, 185311, 65514, 127650, 203740, 121654,
    147599, 4450, 122323, 210893, 138264, 144759, 118399, 93349, 42977, 192613, 225936, 222857,
    178680, 240898, 143673, 240914, 214559, 168078, 240932, 223159, 47098, 240947, 73823, 240965,
    218983, 240987, 113611]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [22264, 27447, 91433, 100663, 50758, 152982, 35519, 63210, 9272, 104158, 27534, 30001, 214870,
    49484, 188627, 231179, 158901, 215022, 184808, 63381, 49594, 127378, 2130, 76185, 135059,
    80418, 23493, 211734, 10542, 38331, 101439, 1271, 173146, 86659, 101136, 65134, 38694, 101236,
    128282, 230092, 201696, 203701, 86320, 63877, 240882, 89522, 136960, 1038, 120587, 41363,
    51068, 86867, 175462, 152029, 111150, 111914, 92519, 215223, 215236, 104583, 2009, 120694,
    120991, 197823, 215523, 185311, 131516, 57984, 106049, 25666, 175762, 13575, 144759, 143263,
    241004, 240859, 143411, 123257, 201407, 93349, 225192, 192464, 216476, 178138, 16316, 139710,
    241022, 227517, 241027, 178680, 217569, 189950, 46694, 218164, 223159, 218203, 218635, 73823,
    218983, 219006, 133362, 219286]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [54780, 75385, 27515, 37835, 75463, 22863, 235474, 100663, 109567, 75751, 152982, 38337, 86820,
    231179, 104108, 54990, 164386, 184808, 241042, 83753, 9194, 63381, 109619, 211734, 31070,
    31087, 99592, 146833, 104135, 55588, 51129, 10018, 1271, 11095, 225103, 240819, 240875, 12602,
    148290, 63877, 120726, 81025, 76140, 23914, 41401, 65688, 184678, 56721, 170638, 162719,
    121337, 2060, 152900, 185311, 82625, 65514, 206378, 127797, 42390, 114393, 203740, 190147,
    110012, 14354, 147599, 203701, 42977, 115471, 225192, 241066, 241079, 241096, 178680, 241112,
    59485, 240932, 241135, 241141, 240947, 218635, 118737, 119041]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [38269, 27447, 82043, 37310, 27459, 63106, 127015, 29853, 34172, 164283, 131342, 9194, 9250,
    48150, 31569, 89200, 85297, 54882, 113755, 152982, 127046, 160451, 22461, 143036, 48186,
    109563, 22432, 222133, 22663, 53973, 82154, 75751, 33537, 54351, 201529, 129423, 49594, 31162,
    54925, 111535, 75984, 230845, 22863, 134055, 134064, 99592, 231179, 203203, 134126, 83115,
    63381, 22975, 55159, 230818, 109584, 38616, 120102, 76683, 225998, 38337, 145364, 27534,
    63264, 38361, 137213, 38918, 241155, 10802, 114128, 33641, 1013, 120627, 241168, 127382,
    86693, 41164, 31088, 55631, 51156, 241193, 230892, 56013, 41327, 170317, 34498, 226125,
    146833, 82185, 29990, 86320, 226158, 24288, 120422, 1085, 28755, 232138, 56717, 28491, 82625,
    114329, 65514, 220157, 241213, 241226, 224973, 224316, 54536, 75879, 154158, 63947, 197349,
    91671, 111952, 51068, 104418, 55794, 1432, 1219, 55993, 215624, 56335, 215452, 81231, 225768,
    1953, 120694, 220059, 56871, 133985, 13065, 57032, 130337, 48555, 11859, 241234, 129641,
    66105, 4450, 147951, 138539, 43483, 114548, 203438, 114612, 121802, 29242, 12843, 55588,
    225851, 101413, 86867, 63827, 88688, 41405, 80877, 65296, 155743, 232972, 226325, 241248,
    98845, 66514, 144907, 231454, 2615, 241264, 197823, 144946, 215502, 39276, 147299, 129587,
    232426, 130478, 197840, 170718, 153176, 222538, 181494, 87415, 197706, 41698, 109832, 38802,
    185311, 100332, 12502, 176828, 177239, 147515, 226803, 25577, 241287, 39399, 13254, 77517,
    241304, 240395, 66690, 241315, 241330, 231499, 122207, 31976, 222459, 122307, 211081, 203162,
    221806, 3799, 58447, 215853, 166363, 36389, 241358, 156252, 37465, 210893, 226624, 209356,
    123023, 225055, 131865, 241375, 13726, 4147, 118399, 111348, 226659, 113900, 93282, 170901,
    231225, 114906, 106750, 25891, 232201, 178680, 232392, 241387, 59592, 241394, 95376, 240626,
    240898, 143673, 241414, 214559, 232272, 179480, 241432, 125037, 61053, 241453, 241465, 228998,
    229030, 125447, 179815, 130777, 229092, 146393, 241484, 231297, 241502, 73823, 73826, 133219,
    231347, 230944, 231619, 108274, 232346, 229543, 240781, 229636, 176161, 241517, 74640, 21374,
    229747, 180918, 142584, 201518, 113611, 27315, 219278, 200044, 241530]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [27589, 49471, 60, 27787, 214870, 214795, 40817, 80536, 75776, 40861, 9272, 22607, 206056,
    151919, 31216, 22417, 38382, 31105, 10982, 235474, 219479, 9489, 120006, 240148, 64206, 40879,
    119956, 27819, 27722, 160499, 240248, 10755, 104705, 40891, 23203, 99940, 23469, 103954, 960,
    240194, 129963, 215508, 112144, 41749, 148074, 25820, 147732, 30987, 51005, 120726, 63774,
    222222, 23864, 23259, 87097, 76817, 91729, 240237, 64937, 241539, 144931, 25229, 90055,
    155595, 57040, 240380, 105209, 12602, 222411, 132007, 93126, 32373, 93840, 154414, 240595,
    217105, 228330, 224267, 79316, 217543, 95697, 218653, 187922, 117282, 241557, 21595, 219124]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [12, 37187, 230813, 27501, 75463, 63210, 85344, 49471, 214795, 103804, 151919, 22399, 235474,
    35568, 40904, 9272, 30972, 75776, 22607, 240237, 155512, 75593, 23203, 35519, 22731, 27722,
    143094, 103954, 240248, 30987, 40879, 1543, 127450, 76429, 86833, 112069, 91729, 232400,
    57740, 226346, 25229, 241583, 155589, 132007, 110088, 25787, 226679, 175830, 232443, 241590,
    232218, 228330, 232229, 232460, 232315, 158736, 88096]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [230813, 60, 49471, 22399, 75463, 164260, 63210, 103804, 151919, 75646, 35519, 9272, 127090,
    63299, 75593, 206056, 76499, 40861, 75776, 31105, 22731, 231395, 219479, 64206, 30972, 27644,
    50821, 10983, 102220, 75854, 134593, 23469, 104561, 10917, 93962, 25820, 1543, 109709, 127450,
    63977, 85893, 87097, 143094, 103954, 89769, 241539, 101517, 57740, 226346, 90055, 226541,
    241583, 155589, 57040, 137562, 226791, 106153, 106215, 68799, 226679, 32879, 241590, 217105,
    232218, 241609, 228330, 230223, 232229, 212701, 79316, 217543, 228590, 88096, 187922]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [12, 37187, 75463, 63210, 40817, 49471, 80536, 214795, 75646, 76499, 151919, 75558, 235474,
    119929, 9211, 75776, 82357, 10755, 40891, 38382, 22607, 35568, 240237, 240248, 76658, 40879,
    23203, 134846, 241042, 143094, 77317, 30987, 22731, 1543, 10116, 49893, 23864, 86833, 232148,
    64206, 91729, 241539, 226346, 83677, 25229, 241583, 241616, 105209, 12602, 132007, 110088,
    148290, 25787, 226679, 25820, 177155, 217105, 232218, 224267, 212701, 217543, 241644, 158736]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [9105, 27589, 60, 63106, 29853, 27447, 91401, 31004, 48150, 54882, 222133, 22569, 31569, 83115,
    40861, 134126, 53973, 206056, 219479, 63210, 9272, 214892, 49594, 63381, 35519, 201529, 33537,
    75984, 214870, 226001, 31162, 31216, 472, 226055, 75620, 99592, 31109, 114078, 120006, 86659,
    151940, 184808, 215074, 10983, 117798, 134055, 231179, 11095, 223604, 27534, 117773, 80454,
    214975, 111952, 85893, 86862, 63268, 27819, 63704, 10166, 120330, 23493, 114092, 223546,
    55159, 32166, 175462, 55657, 202454, 76817, 875, 10902, 10739, 226158, 10018, 222222, 160499,
    127382, 10755, 127584, 82185, 41164, 76752, 104440, 127393, 1417, 41363, 80418, 88676, 146829,
    31346, 31380, 104387, 89522, 91671, 127428, 120587, 100945, 23469, 28755, 64742, 10802,
    119530, 64783, 226163, 51068, 1085, 63977, 64206, 87097, 63837, 41252, 80521, 100276, 224331,
    153178, 112144, 28566, 64012, 51663, 136679, 111150, 55397, 29990, 64843, 65625, 226229,
    48495, 161286, 161068, 241661, 56717, 221810, 39251, 197958, 155595, 183625, 11859, 104749,
    215381, 230092, 221806, 201696, 226624, 148155, 91127, 216085, 68250, 94041, 2130, 104929,
    86867, 23914, 92519, 1712, 159369, 165200, 1751, 104805, 112320, 104583, 81127, 163442,
    137417, 137359, 215452, 28491, 1953, 2009, 120694, 137498, 90055, 222507, 166150, 25259,
    39276, 165021, 34553, 197706, 109832, 48555, 226791, 147812, 222309, 176518, 39399, 12586,
    105243, 237785, 159492, 40516, 106089, 93729, 222459, 93126, 226440, 106153, 161745, 211081,
    93186, 93840, 223696, 37450, 171414, 68073, 156329, 222489, 225055, 138948, 207284, 215905,
    226487, 68799, 42756, 14860, 203701, 25820, 165025, 240859, 24813, 13890, 176674, 147732,
    231225, 93349, 92607, 207024, 206720, 132208, 28864, 207389, 30225, 127729, 215648, 13012,
    170638, 56796, 48527, 65870, 241671, 2615, 51783, 137518, 41682, 215702, 222538, 226735,
    41698, 121460, 185311, 112383, 38679, 215366, 100332, 57984, 147515, 159219, 181708, 25528,
    190250, 226860, 203690, 185975, 143331, 66700, 66752, 192298, 115173, 223663, 147925, 4450,
    57343, 191373, 213754, 145976, 122323, 240429, 191938, 58447, 138620, 209315, 215853, 93907,
    166363, 216058, 148074, 171401, 223449, 144723, 224223, 214436, 66978, 67040, 87569, 215599,
    113900, 200950, 165044, 170916, 84344, 201407, 25891, 240458, 241690, 241696, 154477, 94308,
    216280, 113081, 69213, 94366, 203975, 223804, 139218, 241717, 241730, 241757, 241771, 241784,
    241796, 5066, 222745, 223845, 216442, 84498, 222815, 49807, 44226, 49069, 171821, 16316,
    32745, 164129, 16506, 198669, 227517, 216843, 241027, 99197, 240595, 241816, 217105, 17325,
    241839, 230223, 157676, 224276, 241414, 71925, 217468, 240914, 190771, 95570, 81837, 79316,
    217543, 241855, 140693, 228570, 18120, 189950, 228614, 141088, 228833, 223070, 61161, 241864,
    199166, 241873, 228955, 223159, 39958, 125549, 230399, 230403, 241899, 146393, 241914, 230442,
    218653, 229300, 187922, 223189, 73823, 133219, 20326, 241935, 143852, 240708, 218939, 241937,
    229610, 223305, 224295, 240781, 151312, 37046, 218983, 234643, 205539, 229688, 47635, 21455,
    184540, 126563, 223374, 21595, 21760, 241957, 88254, 219241]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [22264, 27459, 9534, 98426, 40879, 48195, 152982, 75609, 214795, 48174, 75797, 75558, 48190,
    104158, 34766, 38331, 9503, 82095, 158901, 215022, 185092, 54573, 30324, 209083, 38382,
    241972, 623, 240148, 9708, 164421, 64521, 80802, 960, 48238, 49484, 109582, 164364, 24288,
    40456, 219640, 85907, 55515, 241989, 120627, 1666, 135059, 215098, 64046, 10706, 240208,
    91819, 211734, 171058, 82625, 9205, 23203, 111278, 23342, 134593, 28704, 63774, 1038, 23362,
    64024, 164719, 219552, 89390, 111075, 64475, 92547, 224077, 242010, 225077, 173454, 114329,
    200912, 215757, 222403, 37465, 68195, 30517, 86320, 101413, 48455, 76218, 51156, 131771, 1441,
    221474, 91729, 170389, 224197, 120303, 214610, 80614, 51723, 219738, 215223, 101136, 119117,
    67600, 225743, 23767, 220025, 225768, 42160, 219790, 223415, 215508, 215551, 165490, 240349,
    42323, 12502, 222302, 118167, 183892, 37391, 66664, 189056, 185965, 66078, 105209, 32398,
    215868, 4110, 166914, 221865, 36442, 93282, 225792, 92467, 216242, 192464, 78856, 90502,
    69265, 216476, 167017, 167114, 242022, 212171, 167254, 216820, 193175, 224267, 39819, 217569,
    221019, 125319, 46694, 218164, 218203, 19560, 47012, 179954, 73836, 225551, 219006, 133923,
    219060, 40661, 74834, 221263, 219286]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [38269, 22399, 27459, 164277, 85297, 164260, 82043, 75797, 152982, 29952, 127046, 103804,
    113755, 54805, 131342, 54925, 30972, 22863, 9250, 27644, 229957, 22461, 82154, 160451, 89200,
    134064, 30324, 76683, 22432, 54573, 31126, 129423, 38616, 48190, 34273, 50821, 230818, 109584,
    76624, 55515, 460, 145364, 91819, 86693, 82625, 114329, 143036, 209083, 109582, 38361, 23342,
    241989, 86320, 28704, 51156, 127450, 41717, 137562, 42876, 66305, 54351, 33641, 27613, 134593,
    55588, 99940, 224973, 1543, 3224, 63947, 1432, 109709, 1219, 88688, 56335, 57740, 226346,
    162523, 232426, 87415, 38802, 65514, 11941, 57973, 226736, 118167, 240380, 25577, 66105,
    185781, 58369, 122477, 121833, 35408, 13735, 156428, 242047, 114906, 32879, 178934, 212701,
    182449, 241484, 88096, 26925, 231297, 231331, 117282, 229494, 20671, 229543, 21001, 229636,
    133341, 229747, 241530]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [22399, 82043, 48195, 22353, 75582, 98426, 164260, 54827, 75609, 31070, 22526, 48190, 9250,
    104158, 160451, 30972, 103804, 119911, 9503, 49484, 76038, 80802, 83557, 82241, 98461, 129423,
    229980, 158901, 23018, 215051, 30324, 131148, 22432, 209083, 215215, 9708, 183139, 170105,
    109584, 40456, 51156, 88688, 221474, 91819, 38616, 27613, 50988, 143068, 55794, 109709, 33686,
    76683, 75797, 31437, 50821, 80756, 3224, 164715, 121050, 13735, 48238, 22735, 111278, 460,
    23342, 41117, 203231, 135059, 114149, 11000, 226279, 67600, 31853, 82625, 165490, 222302,
    215757, 230054, 105330, 185781, 112689, 122469, 81007, 216103, 225792, 9205, 134593, 86320,
    77176, 55611, 64024, 64046, 120303, 215114, 223558, 165143, 64807, 11441, 219742, 64855,
    89712, 101150, 215395, 11542, 171150, 92693, 56335, 226346, 162523, 215502, 226202, 87415,
    215508, 135097, 42323, 11941, 226736, 118167, 183892, 112544, 14296, 106027, 25579, 144993,
    226868, 138111, 186207, 93104, 190293, 226916, 81451, 105416, 58369, 105450, 39525, 3961,
    153812, 4110, 166914, 221865, 66279, 66305, 29307, 230128, 242051, 115428, 48906, 216242,
    211481, 227139, 90502, 107068, 156953, 190454, 216476, 167114, 5226, 242022, 171830, 242075,
    216848, 16907, 193175, 32879, 228055, 212701, 242093, 182449, 125319, 46694, 218203, 26925,
    107839, 20671, 229543, 230538, 229636, 219006, 219060, 229747, 242104, 219286]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [37310, 82043, 27459, 80346, 9534, 48195, 22863, 40879, 152982, 30987, 85297, 75609, 214795,
    27787, 31070, 75797, 175, 48186, 22663, 151919, 143036, 146654, 9250, 38331, 38337, 22461,
    54925, 89200, 22785, 38382, 9503, 31088, 30324, 160451, 75751, 50872, 240148, 34273, 9708,
    23018, 185092, 215051, 109584, 51005, 23864, 85907, 50988, 63628, 54536, 40456, 51054, 23203,
    241989, 146699, 203203, 225851, 120627, 51156, 960, 240208, 38616, 76683, 82625, 114329,
    155334, 230818, 55588, 86320, 120726, 63774, 197349, 50273, 64024, 120422, 88688, 31589,
    76624, 219552, 80614, 171058, 67600, 215508, 65514, 165490, 42323, 200912, 215757, 222411,
    36389, 48238, 109582, 99940, 224316, 154158, 101413, 24288, 54044, 1219, 55993, 23259, 230892,
    219640, 91729, 176366, 224197, 175427, 89390, 111075, 64475, 114128, 214610, 137588, 64807,
    184678, 30360, 225077, 225768, 220059, 231454, 133985, 130478, 28240, 242112, 12529, 115027,
    183892, 189056, 185965, 66078, 105209, 132400, 242140, 240401, 226916, 114612, 171441, 123023,
    221865, 36442, 93282, 114906, 92467, 138804, 242145, 148435, 242160, 240511, 192613, 167017,
    201821, 225956, 232201, 178680, 224267, 168078, 242184, 19552, 231331, 73836, 240734, 242192,
    229636, 219060, 229747, 242104]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [54780, 22327, 27515, 37835, 27459, 37310, 75463, 34172, 98385, 235474, 214795, 40817, 30987,
    22863, 22417, 75558, 109567, 40879, 31569, 152982, 143036, 75751, 151919, 28105, 9534, 89200,
    48150, 9211, 22569, 109533, 28016, 222133, 33641, 27787, 119929, 48186, 54990, 54351, 85297,
    22461, 104108, 63381, 40891, 22828, 38382, 119956, 175, 80536, 23203, 34273, 203302, 134846,
    55159, 240148, 240185, 80346, 9194, 31070, 38337, 184808, 203203, 196714, 99592, 11095,
    230642, 214905, 231179, 164386, 41133, 63610, 86320, 240237, 137213, 81025, 10166, 241168,
    240248, 10755, 241155, 131689, 240194, 48238, 75620, 82095, 9489, 31088, 146833, 960, 22785,
    55588, 10015, 51129, 55993, 85893, 88676, 231716, 197439, 93126, 51005, 63774, 120330, 23864,
    23469, 64206, 82357, 1305, 170389, 219552, 114329, 127520, 240401, 148290, 99940, 54536,
    225851, 120726, 38914, 10018, 50277, 51156, 1432, 1219, 23259, 41200, 104467, 1325, 64783,
    77317, 225768, 121337, 220059, 215702, 82625, 65514, 50386, 220157, 104705, 240875, 12502,
    242112, 190147, 200912, 215757, 110012, 241304, 12602, 222411, 132007, 31976, 14498, 138539,
    43483, 240289, 211081, 154179, 41920, 25820, 165827, 105670, 240261, 164305, 101413, 100860,
    24288, 49893, 55631, 76218, 55640, 86867, 242213, 23898, 91932, 63837, 219640, 64046, 76817,
    91729, 41401, 80614, 104792, 23751, 232578, 51189, 105003, 242232, 171058, 242255, 184678,
    67600, 65266, 242257, 81168, 173381, 170638, 120910, 225103, 120797, 121305, 1953, 120694,
    155199, 25229, 231454, 136990, 175686, 241264, 164964, 133985, 232426, 56880, 130478, 40439,
    145823, 153176, 163243, 236679, 226735, 131957, 30417, 185311, 215351, 112383, 127828, 242284,
    12409, 240361, 242290, 241213, 25385, 114393, 242316, 242320, 14238, 177239, 115027, 183892,
    226803, 66078, 105209, 240395, 143331, 121654, 242338, 138093, 34925, 192296, 242353, 147599,
    14644, 51993, 242380, 122323, 195469, 3799, 215853, 220197, 36389, 210218, 177596, 37465,
    226659, 24767, 38130, 177155, 42977, 154414, 115471, 177650, 242399, 241066, 69129, 216347,
    242407, 240511, 192613, 113133, 241096, 178680, 241112, 242430, 212377, 212508, 240626,
    240898, 242441, 225813, 172134, 217600, 217616, 242456, 45864, 242471, 193940, 242184, 240932,
    194120, 242482, 242509, 242523, 160309, 241644, 241453, 242540, 172212, 179686, 242550,
    241135, 50063, 47098, 73823, 73836, 133219, 142007, 242568, 206574, 240750, 237581, 242576,
    194722, 218982, 88168, 242597, 176161, 199676, 242623, 111496, 113611, 219278, 109213]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [34151, 27589, 126982, 100663, 144817, 75609, 99953, 85907, 241042, 54878, 48160, 240169,
    134055, 27819, 31437, 48195, 31105, 55144, 35708, 63628, 41391, 1271, 87097, 12584, 104387,
    101439, 127992, 30057, 104616, 50663, 37906, 240273, 112144, 42323, 215366, 102937, 77466,
    105929, 176518, 66752, 14547, 106153, 215990, 2911, 200950, 69265, 95620, 79316, 124282,
    72942, 218635, 242638]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [12, 38269, 82043, 160451, 63106, 103774, 134055, 241042, 29853, 127015, 127046, 33537, 49594,
    55144, 35708, 134126, 83115, 75776, 111535, 35568, 225998, 120102, 224316, 1013, 1543, 111952,
    104418, 241583, 235689, 181494, 241616, 114460, 159467, 4450, 210635, 221806, 58447, 111348,
    25787, 170901, 242641, 79316, 124282]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [27589, 82043, 75609, 63106, 29853, 54882, 48174, 85907, 104335, 83115, 241042, 38616, 75776,
    85872, 31105, 134055, 111952, 119530, 48195, 134126, 33537, 49594, 55144, 35708, 127046,
    63628, 226158, 41391, 87097, 103954, 137588, 104616, 104387, 2130, 91671, 92607, 56871,
    222538, 240273, 112144, 42323, 215366, 241234, 176518, 12584, 4450, 106153, 221806, 191938,
    2911, 58447, 241690, 242663, 162793, 79316, 217543, 72942, 240965]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [126982, 75609, 29853, 242674, 99953, 48160, 9401, 111535, 103774, 104335, 54878, 50792, 134055,
    241042, 38616, 35708, 127046, 49586, 240169, 55144, 35568, 48195, 63628, 129553, 104418,
    87097, 137588, 209173, 105053, 114460, 242697, 1543, 30164, 86833, 30057, 33879, 92607,
    154173, 137518, 240273, 143166, 42323, 215366, 121193, 241234, 241616, 102937, 176830, 105928,
    58749, 14296, 242708, 176518, 14547, 110088, 2911, 90280, 242663, 205712, 242730, 241387,
    79316, 242749, 124282, 47048, 218635, 242760]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,7,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,5,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,7,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,5,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (0,4,4) (4,3,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,3,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,1,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,3,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,1,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (0,4,4) (4,1,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,7,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,5,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,7,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,5,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (0,4,4) (4,3,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,3,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,1,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,3,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,1,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (0,4,4) (4,1,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (0,4,4) (2,1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-1,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-3,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-1,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-3,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (0,4,4) (4,-1,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-5,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-7,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-5,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-7,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (0,4,4) (4,-3,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-1,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-3,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-1,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-3,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (0,4,4) (4,-1,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-5,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-7,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-5,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-7,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (0,4,4) (4,-3,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (0,4,4) (2,-1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,7,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,5,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,7,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,5,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (0,4,4) (4,3,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,3,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,1,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,3,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,1,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (0,4,4) (4,1,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,7,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,5,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,7,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,5,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (0,4,4) (4,3,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,3,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,1,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,3,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,1,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (0,4,4) (4,1,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (0,4,4) (2,1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-1,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-3,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-1,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-3,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (0,4,4) (4,-1,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-5,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-7,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-5,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-7,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (0,4,4) (4,-3,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-1,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-3,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-1,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-3,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (0,4,4) (4,-1,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-5,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-7,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-5,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (0,4,4) (8,-7,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (0,4,4) (4,-3,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (0,4,4) (2,-1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,0,0) (0,1,1) R01.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (0,4,4) (1,0,0) (0,1,1) R01.union 0 :=
  done0

end Sun273568.Quad.Geo6.R01.PosX
