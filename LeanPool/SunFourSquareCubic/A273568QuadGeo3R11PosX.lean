/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R11Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R11.PosX
/-- Packed bitset 0 in the quad geo3r11pos x certificate. -/
noncomputable def certificateQuadGeo3R11PosXMask0 : Nat := sunMask% [
  "ff2406ffffff4f24f447f545f22f065f2c0402fc948aac8c41ac84ffffff00240426e626ffffff2024ff04",
  "244e31759562bf2g15/24604ff46040af29f2242f12ac28723f32fffffff3a420c8aca8002420ffffff646",
  "e640424ff1537392024e2ffffff46fdf41ff41ff42450cfac9804a790fef4105f3ff1043c10062c1855a41",
  "f55b59114241066a632ff6cf4042ffff464102424106eaf325efc548fae8af1b6404ff60041af01f7a6001",
  "bbef089be8947ef4cffe664c1a7c00da600ffffff65ee4c81a6ffffffff23a60463af3257ff552f2403f12",
  "ff1ef2f0120a501faac89332cf1207c09333d19f3f51f60a481212401ffa62f666c4520f4ff2424012f260",
  "1e3af23e6fc458fac02f1a4f0eff72681a720f7f44693fd04a3be63g12/c1f4809fb511b7b733e5ec4491b",
  "5ffa5a401a1a400ffffffc7ffc61f6d02f8ecc87f6c0098ed98f26f00ff6e2612fc101a7c0ad1ed0f72fea",
  "2b06c0036eea2ffffff186cff546c20ffffff73ff3356fc452f26a2ff26fa6f26afafa7b2ff37bf7f6fe77",
  "f7ee72f2fbaffffff6fa7b22f26f22fa6aa7f7ff72f26ff3f37b32f26a3fffff76ffee61f2c0ff8ac407f2",
  "f625ced56fe7f64ffffff187c041a2f0859bf20fffffff93d113eae227d7d55193dff1c2c003c2c107aff6",
  "affffffff64cff4644cff75fdf7e77ef664fcfffffffc7c4df67c4df7f67ef4f4cdf4644ff7f77ff46cccf",
  "464fff4645cf5755df6ef6effff7f8f240fffffffef26a2cfe544ff2400ffffff803c01c32c0fe9a400eaa",
  "7a2802400a6a62ae46c5f8224ffc664c4a0f400e2af22ffffff4f64c6f16f404f240001a5f0f22420f36e2",
  "2003c00222e2a41a4085fb5f10fa40066a622646c44202cff04248f64f44462af22g13/824f0ff240008a5",
  "10fe644c9e2c00fa3e22ce7c4cffffff5aa4f00824002ea6f36c6cc44824ff0c2f006a262affffff4efc44",
  "4f6e46f466ce4f67444fe7f4fef644566e446c7e64476e4f45f7445ff6c554664466e666646ec6f466ff46",
  "665566664467ef66ffffff1ff602f2266a4f240400a500f22400122c80103c0ff33d1f5fe64444e4c4f02c",
  "0026a622666c4404a4ff262f222024f8ffffff46fc440f6c02ff6c404ffc1408ed00f26c88126e00017c00",
  "036c084fec00f5ec908aec88a6ee22666f44157dff546f4c606cf4eaffaa46fcf42f66eaf2e662ef6f22a6",
  "e726f27622327f22f27e2ff36f3a63e62272e6f223662226e66a666e662f66ff666622626633ffffff76fe",
  "66ffa602f0a6404fa68810a700f2af21f2ae0080be003fae0941e60050a680c8ae8866f6226cee4431b7ff",
  "06a62f23f6a262af2fceffcc2f2406f424454f24040fa504fbbddd3f2c0f103d44022f0c4fa40444f4c408",
  "260427f626e4fc4f88acff84240c64644462ff266ffe76efeefeff66f66f66666ff766fff6667fee667fff",
  "77efeeeeffffff6fe7e77f6666ffe666ffee667f77ff6f6666ffffff6fef66effeef2f2432f42460dfbdbb",
  "01b522f22420f22c20f03c20222f2af5a4f040f4a08064202eaff2746f6488acff2626222824a0f6ef6746",
  "ff64ff6556f474f45f6c5454f755ff645456fc54547c5c566e5cffffff56e5f5f66454f7e67e747c5454f4",
  "ff546cd67564567fff7f56fc54ff666ffeeeefff6f66f7ff77f66666fffffff67f66f67e7ef7ee66feeeee",
  "f76666ffee66ff6e66f777fffffffff66666feeffef6fe66g108/2f272fff3663ff262323a7a3f3a623fff",
  "fff237f33633e3f63af2363e6a36f262327a7237f6ee7232fff37266323a66b63af23f7fff7g108/0f2417",
  "f224544f2f14f1b515f22414133d15f03d14133f9d41f41440a4945f241426f676ffffff0026ff06243f20",
  "663462af3646ff544f2423f024714f24210fb521f2f421122f211f3d31022c2951b53151f5b9f32421ffff",
  "ff646f670064ff0466256024f562ff2346fc65afac8af9accf4f2f02fffffff3260f132d02213c22032e0a",
  "ffffff7fa4c2012f0a27a622ffffff012ffff526a231248273af2357fc469facfafcacc85f64f014a544f2",
  "f440g13/72c4a51b44050e4c010f4c0ffffff746c4410f4ff1524483f644c73af6257fc54"]

/-- Packed bitset 1 in the quad geo3r11pos x certificate. -/
noncomputable def certificateQuadGeo3R11PosXMask1 : Nat := sunMask% [
  "ff2406ffffff4f24f444e544f22f041f2c0400fc048aac8c41a404ffffff00240426a626ffffff0024ff04",
  "240431351562af2g15/24604ff42000af20f2242f122c20223e22fffffff1a420c8aca8002420ffffff646",
  "c640024ff153531202420ffffff46fcf40ff41ff42450cfac9804a510f6f410173df1043c10062c1845a41",
  "f55b59104241026a632ff6cf4042ffff4241024241066af3246fc548fae8af1a6404ff60001a700f3a6001",
  "3aef089be8847ee4cffe64441a68001a600ffffff65ee4401a6ffffffff21a60063af2257ff552f2403f02",
  "ff16f2f0120a501faac89322cf1203c01333d1971b51f60a481202401ffa62f646c4520f4ff2424012f240",
  "162af2366fc458fa402f1a4f0eff62281a500f7e44493fc00a3be22g12/c1f4809fb511b7b733e5ec4491b",
  "5ff85a400a1a400ffffffc7fc441f6c02f8ecc85f6c0098ed88f26f00ff6e22107c00126c0851ec0f72eea",
  "2106c0036ee22ffffff106cff146c00ffffff73ff3356fc442f26a2ff26f26f26af2fa7a2ff37bf7f6ee66",
  "f7ee62f2eaaffffff6fa6a22f26f22fa6a27f7ff72f26ff3f37b32f26a27ffff76ffee61f2c0ff82c407f2",
  "e225ced44fe6f44ffffff183c001a2f0859af00fffffff93d113eae227d7d55193dff1c2c00382c007aaf2",
  "2ffffffff644ff4644cff75fdf6e76ef664fcfffffff47c4cf66c4cf7e66ef4e4ccf4644ff7f77ff46c4cf",
  "464fff4644cf5755df6ef6ef7ff7f8f240fffffffef2622cfe544ff2400ffffff803c00822c0fc1a400e2a",
  "6a2802400a6a622e46c4f8024ffc46444a0f400e2af22ffffff4f6446f02f404f240000a5f0f22400f22e2",
  "2003c00222e2a41a4005fb5f10f240026a622646c440024ff04240f64f44462af22g13/824f0ff240008a5",
  "00fe64441a2c00fa3e224e6c4cffffff48a4f00824002ea6f26c6c440824ff0c2f002a2622ffffff4efc44",
  "4f6646f466444f66444fe7f4f6f644566e44447e44466e4f45e6444fe6c444664466e666646e44f466ff44",
  "664464664466ef66ffffff0ff402f226624f240000a500f22400122c00003c0ff33d1f4fe44444e4c4f024",
  "0026a622646c440024ff262f222024f0ffffff46fc440f6c02ff6c404ffc0000ed00f26c00126c00007c00",
  "026c084fec00f0ec8088ec8826ee22646f44117dff446f44206cf0eaefaa46fcf42f6622f266626f6f2222",
  "e722f26622326e22f27e2ff26f2a63e62262e6f222662226e622666e662f66ff266622226622ffffff66fe",
  "66ffa602f0a6404fa60000a700f2af00f2ae0000be000fae0841a60040a68088ae8826f62264ee4411b7ff",
  "04a60f22f62262af2fceffcc0f2406f024444f24040fa504fbbd9d1f2c0f003c04022f0c4fa40444e4c400",
  "240426f62664fc4f88acff04240464644462ff266ffe66efeefeff66f66f66666fe766fff6667f6e667f7f",
  "77efeeeeffffff6fe6e66f6666ffe666ff6e667f77ff6f6666ffffff6fef66effeef0f2422f02460dfbdb9",
  "00a520f22420f22c20f03c20222f2af1a4f040f4a000242026aff2646f6488acff262622202420f6ef6646",
  "ff64ff6456f464f45f645454e554ff645456fc54547c54566c5cffffff54e4f4f4645476e676746c5454f4",
  "ff5464547464547fef7f56fc54ff666ffeeeefff6f66f7f777f66666fffffff67e66f66e6ef7e666feeeee",
  "f66666ffe666ff6e66f777fffffffff66666feeffef6fe66g108/2f262fff2663ff262323a723f32623fff",
  "fff233e23232e2f63af2363a6a32f262327a623676e67232fff27262323262363af23f7fef7g108/0f2416",
  "f024544f2f14f1b515f22414133d15f03c14133f1d41f41440a4940f241426f636ffffff0024ff04241f20",
  "241462af3646ff540f2423f024614f24210fa521f2f421122f211f3d31022c2951b53151b5b1f02421ffff",
  "ff646f650024ff0424212024f162ff2346fc658fac8af9accf4f2f02fffffff3240f132c02013c02032c0a",
  "ffffff4fa482012f0227a622ffffff012ffff5240221240263af2247fc469facfaf8acc85f24f010a540f2",
  "f440g13/22c4851a44050a4c010f440ffffff746c4410f4ff1424403f244072af6256fc44"]

/-- Packed bitset 2 in the quad geo3r11pos x certificate. -/
noncomputable def certificateQuadGeo3R11PosXMask2 : Nat := sunMask% [
  "ff2406ffffff4f24f447f545f22f065f2c0402fc948aac8c41ac84ffffff00240426e626ffffff2024ff04",
  "244e31759562bf2g15/24604ff46040af29f2242f12ac28723f32fffffff3a420c8aca8002420ffffff646",
  "e640424ff1537392024e2ffffff46fdf41ff41ff42450cfac9804a790fef4105f3ff1043c10062c1855a41",
  "f55b59114241066a632ff6cf4042ffff464102424106eaf325efc548fae8af1b6404ff60041af01f7a6001",
  "bbef089be8947ef4cffe664c1a7c00da600ffffff65ee4c81a6ffffffff23a60463af3257ff552f2403f12",
  "ff16f2f0120a501faac89332cf1207c09333d19f3f51f60a481212401ffa62f666c4520f4ff2424012f260",
  "1e3af23e6fc458fac02f1a4f0eff72681a720f7f44693fd04a3be63g12/c1f4809fb511b7b733e5ec4491b",
  "5ffa5a401a1a400ffffffc7ffc61f6d02f8ecc87f6c0098ed98f26f00ff6e2612fc101a7c0ad1ed0f72fea",
  "2b06c0036eea2ffffff186cff546c20ffffff73ff3356fc452f26a2ff26fa6f26af2fa7b2ff37bf7f6fe77",
  "f7ee72f2fbaffffff6fa7b22f26f22fa6aa7f7ff72f26ff3f37b32f26a3fffff76ffee61f2c0ff8ac407f2",
  "f625ced56fe7f64ffffff187c041a2f0859bf20fffffff93d113eae227d7d55193dff1c2c003c2c107aff6",
  "affffffff64cff4644cff75fdf7e77ef664fcfffffffc7c4df67c4df7f67ef4f4cdf4644ff7f77ff46cccf",
  "464fff4645cf5755df6ef6effff7f8f240fffffffef26a2cfe544ff2400ffffff803c01c32c0fe9a400eaa",
  "7a2802400a6a62ae46c5f8224ffc664c4a0f400e2af22ffffff4f64c6f16f404f240001a5f0f22420f36e2",
  "2003c00222e2a41a4085fb5f10fa40066a622646c44202cff04248f64f44462af22g13/824f0ff240008a5",
  "10fe644c1e2c00fa3e22ce7c4cffffff5aa4f00824002ea6f36c6cc44824ff0c2f006a262affffff4efc44",
  "4f6e46f466ce4f67444fe7f4fef644566e446c7e64476e4f45f7445ff6c554664466e666646ec6f466ff46",
  "665566664467ef66ffffff1ff602f2266a4f240400a500f22400122c80103c0ff33d1f5fe64444e4c4f02c",
  "0026a622666c4404a4ff262f222024f8ffffff46fc440f6c02ff6c404ffc1408ed00f26c88126e00017c00",
  "036c084fec00f5ec908aec88a6ee22666f44157dff546f4c606cf4eaffaa46fcf42f66eaf2e6626f6f2226",
  "e726f27622327f22f27e2ff36f3a63e62272e6f223662226e66a666e662f66ff666622626633ffffff76fe",
  "66ffa602f0a6404fa68810a700f2af21f2ae0000be003fae0941e60050a680c8ae8866f6226cee4431b7ff",
  "06a62f23f6a262af2fceffcc2f2406f424454f24040fa504fbbddd3f2c0f103d44022f0c4fa40444f4c408",
  "260427f626e4fc4f88acff84240c64644462ff266ffe76efeefeff66f66f66666ff766fff6667fee667fff",
  "77efeeeeffffff6fe7e77f6666ffe666ffee667f77ff6f6666ffffff6fef66effeef2f2432f42460dfbdbb",
  "01b522f22420f22c20f03c20222f2af5a4f040f4a08064202eaff2746f6488acff2626222824a0f6ef6746",
  "ff64ff6556f474f45f6c5454f755ff645456fc54547c5c566e5cffffff56e5f5f66454f7e67e747c5454f4",
  "ff546cd67564567fff7f56fc54ff666ffeeeefff6f66f7ff77f66666fffffff67f66f67e7ef7ee66feeeee",
  "f76666ffee66ff6e66f777fffffffff66666feeffef6fe66g108/2f272fff3663ff262323a7a3f3a623fff",
  "fff237f33633e3f63af2363e6a36f262327a7237f6ee7232fff37266323a66b63af23f7fff7g108/0f2417",
  "f224544f2f14f1b515f22414133d15f03d14133f9d41f41440a4945f241426f676ffffff0026ff06243f20",
  "663462af3646ff544f2423f024714f24210fb521f2f421122f211f3d31022c2951b53151f5b9f32421ffff",
  "ff646f670064ff0466256024f562ff2346fc65afac8af9accf4f2f02fffffff3260f132d02213c22032e0a",
  "ffffff7fa4c2012f0a27a622ffffff012ffff526a231248273af2357fc469facfafcacc85f64f014a544f2",
  "f440g13/72c4a51b44050e4c010f4c0ffffff746c4410f4ff1524483f644c73af6257fc54"]

/-- Packed bitset 3 in the quad geo3r11pos x certificate. -/
noncomputable def certificateQuadGeo3R11PosXMask3 : Nat := sunMask% [
  "ff37bfffffffffbffdfff7g12/bdbfffffbffffdffffbg16/7g10/77fffff7ffff7fbg21/75fdfffffffdf",
  "ffffffdbffffffdff7g13/bdfdffbg15/7fffff77fffff7fdff7g123/9fbfffffbfffffff9fdfbffffff7g",
  "14/dg13/bfdg17/dfffb7g12/9g121/cfecdffbbefbffffff89efbffffddg39/bffbefecdf9bbdffffffdd",
  "g21/dfff9fdffff7g14/9fffffffbfdfffffdfbfffffffbg15/bffffffff7dfffffff9g18/afbeg10/bebf",
  "efbg26/bg10/bbg18/bfbeg26/dfeddffaaefbffbffbg18/98fefdg25/eaefbfffddfd9bdg12/bbg19/ced",
  "g16/edfdfffffffefdffffffddg10/dg20/dedg142/6ffbff7fd9ffffffff7ffdfffffbeffffdfffffff9f",
  "fd9ffbffbfffffffeaffbff7fdfffafffffffdffdffddg122/6edfffefdfff77fdffe7g17/effffffdffff",
  "7fdffffdg15/7effff6ffffff7fdff7g18/6dg10/7bffeffbffff79b9fff9bfffffffffddfffffdg16/7fb",
  "effcdffffcffbfffbbfffffbg20/7cfffffc9fffffffff7f9fffff9g20/dffdffffffffeffffff7fdfbd7d",
  "ffffffdffc7g18/efbffe6fbffffffffefffff77bfff7fbfff7efffffffbg11/bffffffffe7g11/6fffff7",
  "ffff7fbg15/a7g11/7f9ffffffffaff9g12/bffffbfffff9g15/7fbefffffbdb7ffaff7fffffffbg26/3ff",
  "fdfedffffffffbf3dbfb93dff9fffdfffbd9g16/efffffedf99bdfffffffffcg142/9db5fffff5ffffbdf9",
  "fbbefffffffffdb5fdf9fffbffffffffeffbffefff99bdffag31/7ffffffdffdg27/dg28/ddfdffdffffff",
  "dfff7fdg232/7g22/bg10/bg21/bffffffffbffbfffffffbbffffff7fbfffffbg120/afacbffafcdffffff",
  "ffbbfbfffbdffdffddff8bfffbfffdffdffdffdg13/effffffffbfaeffbfffbffdg16/cfaffbfcacfdffbd",
  "ff8ffdffffffffbffffbdffdfdbffffffbbffbfdfffbg14/effffdecffbffffffdfffdg228/"]

/-- Packed bitset 4 in the quad geo3r11pos x certificate. -/
noncomputable def certificateQuadGeo3R11PosXMask4 : Nat := sunMask% [
  "ffbfbg47/bg64/dfdg23/dg180/dfffffffbfffffffffdfbffffff7g48/dg17/dg123/efdffbbffbffffff",
  "fbg51/bffeg13/dg22/dfffbffffff7g22/bfdg31/bg17/bg18/efbeg11/effffbg87/dffddffffefbg24/",
  "dg32/effffffdg18/bg19/eedg16/eg12/dg184/6ffbfffffdffffffff7g22/bfffbg13/eaffbff7g20/dg",
  "128/efdfff77fdffe7g52/7g36/6dg10/7g12/bfdfffdg34/7ffeffcdg11/bg28/cg16/7fbg38/efffffff",
  "fdffdffffffffdffcg19/efbg20/77bfffffffff7eg29/7g40/ag12/7fdg53/befffffbfffffag10/bg26/",
  "7fffdfeg11/7dffff7dg36/dg14/cg144/b7fffff7fffffffffbfeg10/b7g19/bg12/ag111/dfffffdg318",
  "/bfffffbg120/effcfffafcfffffffffbg10/dffdfff8g40/bfffffbffffffdg16/cfaffffeafffffffff8",
  "g17/dg12/bbg28/dffffbffffffdg232/"]

/-- Packed bitset 5 in the quad geo3r11pos x certificate. -/
noncomputable def certificateQuadGeo3R11PosXMask5 : Nat := sunMask% [
  "fff7bg12/dfff7g25/dffffbg16/7g10/77fffff7ffff7fbg21/7ffdg16/bffffffdff7g19/bg15/7fffff",
  "77fffff7fdff7g123/dg15/dfffbg21/dg33/dfffb7g12/dg125/dffbbffbfffffffbeg50/bffefdfffbff",
  "ffffffdg25/bg21/bfffffffffdg15/bg15/bffffffff7dfffffffbg18/affeg11/effefbg26/bg10/bbg1",
  "8/bfbg27/dffddffffffbg24/dffeg29/efbffffdffffdg12/bg20/ceg17/eg10/efdffffffddg10/dg20/",
  "dfdg151/dg17/beffffdfffffff9fff9ffbffbffffffffbffbff7fffffag138/edfffefdfff77fdffe7g17",
  "/effffffdffffffdg20/7effff6ffffff7fdff7g34/effbfffffbf9fff9g10/ddfffffdg16/7fffffddfff",
  "fcg54/bfffff9g20/dffdffffffffeffffff7fdfbd7dffffffdffc7g18/efbffeffbffffffffefffff77bf",
  "ffffbfff7eg19/bffffffffe7g11/6fffff7ffff7fbg30/dg24/bffffbfffff9g15/7fbefffffbdb7ffaff",
  "7fffffffbg26/7fffffedg10/7dffff7dffdfffdffffddg16/efffffeg15/cg144/b7fffff7ffffbffbffb",
  "eg10/b7fffbfffbffffffffefffffefffffffffag31/7g37/dg41/dfff7fdg232/7g55/bg27/7fbfffffbg",
  "120/affefffag11/bg22/bffffffdfffffdg13/effffffffbffeffbffffffdg16/cffffffceg21/bfffffd",
  "fffffbg12/dg18/effffdefffbffffffdg232/"]

/-- Packed bitset 6 in the quad geo3r11pos x certificate. -/
noncomputable def certificateQuadGeo3R11PosXMask6 : Nat := sunMask% [
  "ff37bg16/7g30/bg16/7g17/7ffffffbg24/dg16/bffffffdg16/bg163/dg17/dfbg21/dg33/dg17/9g125",
  "/dffbfffbfffffff9ffffffffdg42/bffffdg34/dfffbffffff7g14/bg15/dfbg23/bg17/bg18/bfbeg11/",
  "effffbg90/ddffabffbg25/cfffdg25/efeffffffdg17/bbg19/eeg17/edfdfffffffeg186/effbfffffdg",
  "17/bg13/bg18/bffbff7g144/effffefdfff77fdffe7g52/7eg11/7g35/7g11/79b9fff9bfffffffffddg2",
  "2/7fbeffcdfffffffbfffbbfffffbg79/eg10/bg32/efbfffffbg14/77bfffffffff7g30/7g17/7ffffffb",
  "g15/a7g11/7fdffffffffaff9g17/bfffffbg15/7fbefffffbg16/bg26/7g17/7fffff7g30/eg166/b7fff",
  "ff7ffffbffbffbg11/bg20/bg12/ag38/dg30/dg28/ddfdfffffffffdfffffdg232/7g83/7fbfffffbg120",
  "/bffcfffag11/bfffffffdg14/bg35/bfffffbffffffdg16/dffffffeafffffffff8g11/bfffffdfffffbf",
  "fffffbbg23/efffffffffbffffffdg232/"]

/-- Packed bitset 7 in the quad geo3r11pos x certificate. -/
noncomputable def certificateQuadGeo3R11PosXMask7 : Nat := sunMask% [
  "ffffbg12/dg17/dg16/bg63/75fdg23/dff7g35/7g14/dff7g123/dfffffffbfffffffdg10/7g28/bfdg17",
  "/dg17/dg121/cffddfffbffbffffffafffbg48/befeg13/ddg25/bg29/bfdg15/bg15/bg17/9g18/effeg1",
  "0/bebfeg89/dfffdffffffbfffffbg18/9g34/bffffdg38/dedg16/eg12/dg190/7fd9ffffffff7g22/9ff",
  "d9ffbffbfffffffeaffbff7fdg11/dffdffddg124/dfffefdfff77fdfff7g52/7g14/dff7g18/edg23/bfd",
  "g21/dg16/7fffffddg39/7cfffffc9fffffffff7fbfffffdg23/dffffffffeffffff7fdffdffffffffdg22",
  "/efbffeg17/77bfffffffff7eg28/e7g22/7g87/effffffdg42/7ffffffdg11/dffff7dg11/ddg23/dg14/",
  "cg145/7fffff7g23/7g22/eg41/7g79/dfff7fdg255/bg32/bffffffffbffbfffffffbfffffffffbfffffb",
  "g120/effcfffbg11/bg10/dffdfff8g11/dfffffdg13/eg14/bffffffdg16/cffffffdafffffbg21/dg18/",
  "dg23/dffffbffffffdg232/"]

/-- Packed bitset 8 in the quad geo3r11pos x certificate. -/
noncomputable def certificateQuadGeo3R11PosXMask8 : Nat := sunMask% [
  "ffffaeffffff6ffffcffffefffffaeffffac2ffffcafffec6fffafffffff2fffac3fffeg13/2fffffffffb",
  "f6fffag17/ecffffecf4ffaff6ffaff6fffcfffffeg10/acfcffaef4ffacfffffff5fffeg11/df4g11/6ff",
  "fc1fff9ff4fff8cffff8f4ff9ffeffb8g11/8feffd857ff9fddff9bf6ff9a67ffbbg16/98f4ffdc6fffbaf",
  "effdc8fffaaffffd8cfff88ffff8fffffbb9ffff88ffff9dfffddfffffccfffca2fff88ffffff6fffccg16",
  "/9dfffffaffffdd2fff8ff1fff9efff8dffff8ffaff8f73fff92ffff9bbffd9ffffffefff8b6fffc9fffff",
  "f76ffddffffff2fffabffff89efffabf6ffcdefffcef9fff9fffffffbffafffffffdfffccaffffbg18/9ff",
  "f99bfffbbfdffceffffffafff89g22/8bf8ffccffffddf8ff9ffaff88ffffaffffff8faffcaf9ff8ffbffb",
  "bf4ff88f6ffaag16/b9g10/bbffffcfbfffaaffffff7fffafffffbfffffff7fffefffffffbffffag10/bb3",
  "ffffeffffbb7g21/abg11/e9fff9ffeffeafffffffcffdg13/dffffcfffffffbffaafffffff9ff99bfffea",
  "fdffddg13/cff98g19/dffccg13/7fffcg11/dffffddf7fffefdffcff5ffeff7ffffffffddg10/dcg10/eg",
  "115/efffeeffffffefffbefbfffff3ffaafbffba6ffffaeaffea63ffbaffffff6fffaa77ffbb66ffeeg18/",
  "6ffffeg124/de4fffdcg12/5fffdc6fffffcfffdf4fffdcdg11/effffe6ffffeffffff4ffffdffffddefff",
  "feg13/effee5fffccf6ffcffeffed56ffcddg11/dfffcdceffcef6ffcc66ffee77ffddg25/6ffef1fff9ff",
  "fffdd5fffddfbffbffbff9d17ff9d7fffff9bfffddfffddfdffdf9bffddb7ffff77ffdfffffff5fffddf5f",
  "ffdffffbff7fffdffffebg13/6fffff2ffabf2ffabfffffffbfffff3ffabfafffbfffffff6ffeffeffeg11",
  "/bbf2ffbffffffffeffefffffbbf1fff9dfffb9f7fffff3ffbbfbffbbdffffdbffffb71ffb9d9ffbfd9ffb",
  "b77fffb7dg10/3fffbff3ffbb7fffbffffffdffffeff4ffcf4fffdfffffcfffffdf7fffef5fffffceffcf5",
  "fffdfffffffcfffcff7ffffeeffeg14/4ffff6fffefffffffeffffefffffe6fffeeg10/ef7fffff7fffffe",
  "fffeeg12/7fffffffffeeffffeeg10/eeffffff6fffefffffff2ffffafffffefffffbf3fffff2fffbf3fff",
  "bfffffafffffff7fffeeafffafafffaeefffe7g11/2g18/6fffefffffff5ffff5ffffff4ffdfffffdfffff",
  "ffdffffffeffdffffffffefffff6ffdff7ffff74ffdfffffff5fffdfffffff7ffffffeffdfffffeffeffef",
  "fffffef7fffff6ffeeg19/7fffffeffeef7ffffffffeeffffeeg16/eefffffff6fffeg108/3g16/bfbffff",
  "f3g10/2ffffbeg11/effffb6ffffb27fffb7g18/3fffbeffffbf7g112/afffffffffdcg10/9ffffffcg12/",
  "dfffddefff9ccfffffdfff9ceffffeg12/afffffffffbcffffbffffffcffffabfcffffffffag14/effa9ff",
  "fff9fag11/bffbbfbffa9fffffffeffeg11/adfcffffffffaffffffdg216/"]

/-- Packed bitset 9 in the quad geo3r11pos x certificate. -/
noncomputable def certificateQuadGeo3R11PosXMask9 : Nat := sunMask% [
  "ffffag12/dg18/affffeafffecg12/effffeffffeg13/afffffffffbg24/cfffffffcffefffffbg26/cffa",
  "efeffeg12/eg11/dfcg124/9fffbg11/9g19/bfffffdfffdg29/dg17/9g121/efffcef9fff9fffffffbffa",
  "g43/bfffbffdffceffffffeffffdg25/9fffdfffffffdfffffffff9g25/bfffbg11/bg17/9g18/bffffag1",
  "0/eg30/ag10/bbfffffeg28/abg12/9fff9ffeffeag24/dffffcg24/bfffeafdfffdg13/effbg20/dffcg1",
  "8/eg16/ddg10/cfffffeg23/dcg155/bfffffbeffffag29/bg154/defffffdg28/dg30/eg11/dg34/dffef",
  "fcg29/dg23/dg31/bfff9ffffffdg16/9dbg24/dffdfffffffbfffffffffdg11/ddfdfffdg16/ebg22/bg3",
  "0/bg10/eg23/bg17/bffdfff9ffffb9g24/bffffbfdg21/bfdg10/bfffbfffffbbg34/cg13/dfffffcfffd",
  "fffffdfffffffefffeffffffffeffeg14/cg143/bg15/bfffffag13/afffbfefffeeffffeg12/ag45/dfff",
  "ffdfffffffdfffffffffdg41/dg252/bfbg21/bg17/bg35/bg120/ag21/bg23/dfffffdg13/eg17/ag30/c",
  "g27/bfffffdg17/bg13/eg17/cg232/"]

/-- Packed bitset 10 in the quad geo3r11pos x certificate. -/
noncomputable def certificateQuadGeo3R11PosXMask10 : Nat := sunMask% [
  "ffbcag10/dfdeffdffffafaeffffffaffcbcbffceceffceefffffffffdfdffffbfffffffafacffaffdfeff",
  "fdbdg20/afecfffdfff8ffefffacafffbdfdffbfbg11/eef8bfacfeefeffffffffdeefeffadfffdfffdfca",
  "dg122/dfbe8g10/ecfcfaf8fffafaf9fbfffcffecfdfffdg13/cfefcfffffffefeecfafag13/8g121/dfff",
  "cff9fff8ffffff89g10/9fffdg20/9fffbdfffdfbffffbfdfedcbfffffedfffdg18/bffdfff9fffffffdff",
  "bffdfffffffbfffffffffdffbbfdfbfffffffbfffbfdfffffffffbffffffbffdfffffdfbg18/bfbeag10/e",
  "efffbfbg24/effffffffbfbbfffffeg12/bfbeg10/bfabg12/bfbf9fffffc8ffffeffdfddffffffcffffff",
  "fcfeecg19/dffddbebeeafdfffdbfbdfffffffffcfd99g19/cefcffffffdffffffffedfcfffffffcfdcffe",
  "ffeffffffeffffcdfcfdcfffffffffefeefffdfffcfddcfdfdddg127/9eff8fffffdffffffffbffffffffb",
  "fffffffeefffedfffeffbff9fffffdffbffbfdfffdffag34/affffffeeefaaafbffffeefbfbfbffebeag14",
  "/eg10/aebeffefeeefefeg10/eafag21/efdeffeffddfefffffffdddfffddfffeffdfeedffffffeg15/eff",
  "fffffeffeffffffffdg32/efcdfaaf8fffbf999fbf99g12/dfeeeffeffddffffffffbfbbefeccfffafffbf",
  "ffbbffbdf9g12/bfffaffffffeg14/eeaabfffbbbfffbbbbeefaffeeeeffffffeeefeeaefefaefffeebfff",
  "fffefffefeeg18/eebfeefebffffffeeeffffffeafffffbbfffeafffffffeffeeffefffbefffefeeefffef",
  "eeeffffeffeefffffeefbbg14/beaffcffe8ffefed9fffafffafa9ffffffcdbeafffeee9cdfffefdbfbdcc",
  "efeeeefeeaedeffcbfbfffaeffbfffffabg15/eaffeafefffefeg13/bfffbfbebfefbaefffffeefeffffee",
  "efffeefffeeefffeefafaefffffffffeg131/eg10/bbbffffffefeffbffbffbeg11/efffbfffbfffffeafb",
  "ffafffffeffffffaeg37/dddffffdffffddfdffddfdffdddffffddg11/dfffddg10/ddffffdffffffdffff",
  "ddg17/effeefefffeg11/eefeg11/efefefefffffffeffeeffefefffeeeeffeffeg193/bfffbg29/bfffff",
  "bg120/9fbcfffaffffffffdff9bf9ffffcg14/9bffdfcdfcdffeffffdfefffeefeffffffffafaeffafffff",
  "fdeg15/dfbcfbf8affdffefff8g11/9fbff9dffdfddeecf9g11/9ffedfffffffffdefffafefffecfffdfca",
  "dfdg228/"]

/-- Packed bitset 11 in the quad geo3r11pos x certificate. -/
noncomputable def certificateQuadGeo3R11PosXMask11 : Nat := sunMask% [
  "ffbg33/bfffffbg41/bg34/dg16/bffffffdg45/dfffffffdg126/dfbfbg13/cfag21/dg33/dg143/dffbf",
  "ffafffffff9g14/dg36/bffffdg12/dg21/dfff9g21/bg12/bffdfbg23/bffffffbffdfffffffbg18/bfbe",
  "g16/bfbg24/eg30/bffeg30/dfffffd9g25/cfffcg24/bebg12/dg33/ceffffffffdffffffffedfcffffff",
  "feg43/dfffffddg134/beffafffffdffffffffbffffffffbg35/bg152/efdeffffffffeg68/dg37/afffff",
  "fff9bdfff9bg35/bfffddg11/bbg84/eeg10/bg32/efbfffffbffffffeffffffffebg52/effeg25/befffe",
  "fff8fffffdffffffffaff9g17/9g23/bffffffbg37/ag25/bg36/eg163/bfffffffefefffffbg35/ag12/a",
  "g138/eeg32/eg26/effeg233/bg126/bffcfffag11/bfffffffcg14/bg23/eg11/affeffbg23/dffcfbfca",
  "ffdffffff8g11/bffffbdffffddffcfbg30/ag245/"]

/-- Packed bitset 12 in the quad geo3r11pos x certificate. -/
noncomputable def certificateQuadGeo3R11PosXMask12 : Nat := sunMask% [
  "fffcaeffffffffacfcfffdfdffbfffffffee8ffffe8ffdacffbdbfffffffeffefebfeeefffffffffbcffaf",
  "bcffbfffbg21/adfcfffcecfcafadffbfbffeafeefebg16/dafaeffbfbg12/dfcacffffbfbdfcbfeg121/9",
  "ffffffdbfffffffdfffbfffffbg10/dbfffdfffdfffffffddbfdfbg15/dffdbg11/bfdg125/8afdfdf9fff",
  "fafafefaefffffeffffffbfbffbg18/bfffbbbfffbfededcefdbdffafbf99g25/bedf8fffcfcfaeffaffef",
  "fafffffffafcf8fffffff9fdfffbfffbfafefafeeefafffffffcfcfffffff8g18/affefaffffffffbeafaf",
  "bffaffffbfffffeg11/baffffffeffffeafbffafffeeeffffffffbfffbfbfbbafbfabg12/9fff8ffbfffag",
  "24/98ffff9fffdff9fffbfffffffbfffbbfefabfdffdffdg10/beffbg20/dedfcg14/effefffffffffdfdf",
  "ffdddg10/efffffeg14/dedfffffddcg18/cg13/effeefedfcffeefeffffffccfcfdeffffffdfdfdg13/ee",
  "efeecedfffefeffeffcfcg33/d99fffffffffebafbeefecffcf8efffbbf9fd99g13/eaefafffdddfffcfff",
  "fbd9ffdffddg120/effedeffefdeffeffcffeffcfffffffeeffeeefeffefffdfffffddfffffffefffefeee",
  "feeefeffffefffeffeddeeg16/9ffe8g10/dg12/bfbeffeg10/d9fffffdfeffeffffffbfbfffbffffddfff",
  "fcg26/afff8effedfcfffc9cbaedfcfffebebaffeff9fffcbffdbdffffffffee9eaafeeebefeafeeefcefd",
  "fdffffffdcecfffdg15/eebg10/bbffeffffffebfffffeffbfefffffffffbffbbfbeefbg10/efffeffffff",
  "eg12/bg17/effdfffcffeeccfdffddffffffffeeeeg13/dffddddeecfeefeeefeffeeecefcffdffffeffef",
  "fefffeg13/eg13/efefffedg10/efffddfdffdfffdffffddg11/efffffeffcfdcg13/ecg16/effefefffff",
  "effeeefffffeffffeg14/efffeeffffffefefeffffefefffeefffeeeeg30/effcfeffeffcffffffedfdfef",
  "ffefeffeeeg11/eefdfffdcdfefffeffeeffeffeffefeefcecffeg65/dfffdg41/dfffffdg243/bffbfbbf",
  "bbffbfbbg11/bffffbffbbffbffffbbffbffbffbffbffffffffbfffffbffbfffffbg120/8ffcbffbaddfff",
  "fffffbbfbffffefffffffff8ffffffff9ff9fd9febae9fffbeffbffefffffffffcfeffafbcbfaeffbg13/c",
  "ffffff9adffffag14/bbaaffb9ffdf9eg11/d9fffbfbfeffffffffeeeffffcecffbffefffcg232/"]

/-- Packed bitset 13 in the quad geo3r11pos x certificate. -/
noncomputable def certificateQuadGeo3R11PosXMask13 : Nat := sunMask% [
  "ffffbg12/dg34/bg27/bg13/bg22/dfffffffffdg35/dg35/dg124/9fffffffbfffffffdg38/dbfdg17/df",
  "fdbg13/dg125/9bfffffbffffffafffag49/edfdffffbg34/bfdfdg25/afcg15/bg15/bg36/affeg10/bea",
  "fefffffffffbg51/bg11/bffbg12/dfffcffffffbg24/9g16/bg17/bffffdg17/bg20/dedg29/dfdg16/eg",
  "20/deg151/d9g18/cg12/bffd9g14/bffbffffdg17/ddg124/dfffefdfffeffdg19/eg42/eg10/eg16/dff",
  "ecg10/dg12/bg23/dg23/dg31/efff8fffedfffffc9g11/bg29/9g17/dffdg31/eebg33/eg54/bg85/eeff",
  "fffdg42/efeg19/dg15/dg23/cg14/cg16/effeg18/eg52/eeg34/cg49/dg22/eg125/dg445/affcbffbaf",
  "dffffffffbffbg14/8g11/dffdffbafdg20/cg28/cffffffdafffffag21/dg18/dg17/efffffceg10/dg23",
  "2/"]

/-- Packed bitset 14 in the quad geo3r11pos x certificate. -/
noncomputable def certificateQuadGeo3R11PosXMask14 : Nat := sunMask% [
  "1fff351fff153ffff3ffff5fffff559fff9dfffff11fff3f9fffff5ffff5ffffff9fff999fffd9ffff113f",
  "ff119fff131fff151fff31f1ff31f1ff35ffff33ffff1ff5ff5ff9fffffffff3f3ff3ff9ffb9f1fff5ffff",
  "fff9ff9bf9ff99ffff11f9ff51f5ff11f1ff15f1ff3111fff313fff7ffffff5fff3f5fff5799fffff3fff3",
  "17ff3f99ffbbd1fff7f3g10/9fff9bffff1319ff13ffffff17ff1f11ff7fdffffd5ffff57ffff75fffffdf",
  "fff5dg11/5fffffdffffd5ffff57fffffdffffddffffdfffff55ffff5dffff55ffff5dffff551ff7f11ff5",
  "ff3ff735fff5fffffff99ffddf3fff51bff7f99ffff71fff55ffffff9ffd9g10/51ffffff91ff5111fff77",
  "1fff1ffffff11ff1533ff333fff3ff5ff5f99ff9df3fff357ff7f99ffb951fff51fffff99ff9999ff99fff",
  "f1399ff99ffffff33ff3791ff31f3ff3ffbffbffbff3ffffffff7ff7ffbffbff3fffff3ff3ffbfffff3fff",
  "ff7fffffbffbffbffbfffff3ffbff3ff3ff3ffbff3ff3ff3f99ffbb31ff1533ff331fff3fddffddf9ff9ff",
  "1fff11fffff99ffb9ffffff91ffff99ff99b9fffdffff1119ff9191ff9111ff1513ff3111ff31ffffff3ff",
  "ff35fff5f55ff5599ff9df5fff513ff3f99ffb973fff7f1ffff99ff9999ff99ffff51ffffff99ff9919ff1",
  "555ff7515ff3199ffddbbffbb1fff1f55ff5599ff9df1fff5ffffff9ffff9f1ffff19ffff9dffbf99ff99f",
  "fff1119ff1991ff1951ff1511ff3111fff511fff7f3fff71fffff77fff799fffdf3fff79bffff9bfffdf3f",
  "ff799ffff99fffd99fffdfffff519fffd91fff511fff511fff73fff313ffff53fff333fff1f7fff55bfff9",
  "dfffff13fff7ffffff9ffffff3fffffbfff9bbfffd9ffff113fff1fbfff113fff573fff3111ff7f11ff3f7",
  "7ff7f5fff7f5fff7fd9ffbff1ffff5fff7f99ffbfd9ffff99ffff99ffbf99ffbfffff3f19ff3f91ffbf11f",
  "f7f11ff3f11ff311fff15f3fff31fff1f55ff55fdffddf1fff153ff3f99ffff51fff531ffffbbfffbg10/9",
  "999ff919fff1911ff3713ff31f5ff3ff5ff15f7ff33ffff1ff5ff55ffff9ff5fff1fffffffdffb9f5fff7f",
  "5fffffdff9bfdffd9ffff11fdff11f5fff1f5ff15f5ff73g109/1ff3111ff1533ff331fff1f5fff5f99fff",
  "ff1fff113ff3fbfffbb53fff515g10/ddffdfffff99f9ff9199ff1951ff1511ff75g109/3ff31f3ff1533f",
  "f3b1fff5f57fff59bff9ff3fff313ff3f9bffb95ffffdfbffff9bffd9g10/119bff1193ff1113ff1513ff3",
  "19fff311fff153fff7f1fff1f5fff559fff9dfffff11fff3g12/51fffff9fffb99fff99fffff15fff119ff",
  "f111fff151fff315fff315fff1573ff3f5fff5f55ffd5d9ff9df1fff3f3ffbfd9fff951fff5dg11/d9ff9b",
  "ffff1159ff11d9ff1151ff1551ff31f5ff75g16/5ff5ff55fdffddf7fff5ffff7ffdfffdfdfff5fdfffffd",
  "ffddfffffdffff55ffff55ffff55f5ff55f5ff77f1ff31f9ff15f3ff33ffff1ff5fff7fffffff1fff1ffff",
  "3ff9ffb9f1fff5f1fffff9ff99f9ff9dffff1ff9ff11f3ff11f1ff15f1ff31fdfffdffffff77ff777fff5f",
  "75ffd5fdffdff5fff577ff7ffdfffdfdfffd75fffffdffddfdffddffff557dffddf5ff5575ffd575ff7fff",
  "ffff3fff373fff337fff3fffffffbfffbffffff3bfff3fbfffbbfffff7bfffffffffbfbfffbbffff33ffff",
  "33ffff333fff773fff33ffffffbfffbf37ff3b3fff3f77ff77bfffbff7fff3bfffbfbffffb77fff737ffff",
  "bfffbbbfffbbffff333fff33b7ffbb37fff737ff3b39ff3119ffd5ffffff5fff3ffdff55fffffff9fff15b",
  "ffbf99fff959fff539ffff99fff9g10/1119ff1f99ff1939fff51dffb191ff3b95ff15bfff339fff1fffff",
  "ff99ff9ff3fff593ff3fffffffd3fffd95g10/99ff9fffff1199ff9191fff1b1ff1d95ff3f3bff3f39ff1d",
  "3bff3b1fff1fffffff99ff9ff9fff91bff3fffffff59fffd1bffff99ff99f9ff99ffff191bff1999ff1999",
  "ff1d99ffb995ffb1d5fff5ffffff9fff9fd5ffd5fffffff1fff193ffbf99fff9d1fff5d1ffff9fff9999ff",
  "99ffff9199ff91d1ff9199ff9d99ffb1"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R11PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R11PosXMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo3R11PosXMask2
private noncomputable def m2 : Nat := certificateQuadGeo3R11PosXMask3
private noncomputable def m3 : Nat := certificateQuadGeo3R11PosXMask4
private noncomputable def m4 : Nat := certificateQuadGeo3R11PosXMask5
private noncomputable def m5 : Nat := certificateQuadGeo3R11PosXMask6
private noncomputable def m6 : Nat := certificateQuadGeo3R11PosXMask7
private noncomputable def m7 : Nat := certificateQuadGeo3R11PosXMask8
private noncomputable def m8 : Nat := certificateQuadGeo3R11PosXMask9
private noncomputable def m9 : Nat := (sunMask% ["g3240/"])
private noncomputable def m10 : Nat := (sunMask% ["g3240/"])
private noncomputable def m11 : Nat := (sunMask% ["g3240/"])
private noncomputable def m12 : Nat := certificateQuadGeo3R11PosXMask10
private noncomputable def m13 : Nat := certificateQuadGeo3R11PosXMask11
private noncomputable def m14 : Nat := (sunMask% ["g3240/"])
private noncomputable def m15 : Nat := (sunMask% ["g3240/"])
private noncomputable def m16 : Nat := (sunMask% ["g3240/"])
private noncomputable def m17 : Nat := certificateQuadGeo3R11PosXMask12
private noncomputable def m18 : Nat := certificateQuadGeo3R11PosXMask13
private noncomputable def m19 : Nat := (sunMask% ["g3240/"])
private noncomputable def m20 : Nat := (sunMask% ["g3240/"])
private noncomputable def m21 : Nat := (sunMask% ["g3240/"])
private noncomputable def m22 : Nat := certificateQuadGeo3R11PosXMask14
private noncomputable def m23 : Nat := (sunMask% ["g3240/"])
private noncomputable def m24 : Nat := (sunMask% ["g3240/"])
private noncomputable def m25 : Nat := (sunMask% ["g3240/"])
private noncomputable def m26 : Nat := (sunMask% ["g3240/"])
private noncomputable def m27 : Nat := (sunMask% ["g3240/"])
private noncomputable def m28 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [69911, 32213, 25348, 58966, 58979, 59014, 8177, 8212, 35133, 49443, 198009, 8268, 359, 28382,
    59100, 252, 59104, 75860, 76712, 31730, 8382, 8398, 59062, 38858, 59206, 206548, 59199, 51841,
    59232, 750, 217559, 39493, 214129, 52067, 28534, 240087, 213069, 154505, 85239, 100280, 59497,
    59507, 59529, 49803, 59429, 231911, 20674, 9026, 59664, 109896, 74673, 59484, 33472, 52034,
    31818, 283507, 8813, 59443, 25679, 70369, 9527, 60373, 1342, 59600, 59693, 59696, 70929,
    27680, 59724, 59599, 234898, 52723, 203490, 70958, 116813, 9014, 28611, 39508, 85464, 32804,
    313928, 60134, 60042, 854, 60058, 60239, 79649, 110036, 60304, 38930, 1410, 47713, 244798,
    59760, 49523, 60124, 145345, 59807, 120037, 228248, 60074, 163239, 59930, 181716, 29138,
    52272, 9234, 52688, 75928, 59898, 261502, 9292, 59987, 151041, 32769, 60467, 217982, 59756,
    60153, 263672, 25879, 9354, 110237, 60271, 59823, 33189, 9297, 198647, 144326, 228212, 287165,
    59955, 9937, 60019, 52932, 59734, 60390, 213080, 39655, 28971, 60361, 59977, 120354, 38768,
    70814, 52748, 72418, 61168, 308523, 60857, 124167, 60725, 60757, 77415, 60533, 284615, 265278,
    60812, 189273, 3182, 83451, 60876, 60922, 3224, 136294, 1796, 61286, 135418, 54342, 136084,
    54474, 151272, 2440, 110788, 212580, 61130, 45912, 61585, 180778, 288707, 60671, 230926,
    240241, 61148, 74973, 23299, 60698, 60714, 240200, 108904, 4782, 61196, 137226, 61216, 41179,
    137187, 82468, 107614, 198942, 197033, 60589, 191180, 29181, 60949, 197082, 60995, 77086,
    54358, 123944, 241250, 60623, 91542, 198058, 110651, 3380, 50975, 122504, 61413, 61468, 61978,
    245904, 151517, 219361, 163380, 61497, 214200, 232036, 63078, 152123, 61545, 122514, 53056,
    61562, 60648, 33745, 146995, 55834, 26728, 129927, 26757, 199826, 132063, 131628, 53746,
    61621, 53803, 96477, 63200, 95662, 91664, 86621, 83809, 169444, 11509, 172120, 37733, 204206,
    11567, 62883, 63583, 22090, 23675, 183782, 3003, 61852, 317841, 124190, 61884, 100737, 61203,
    235720, 51186, 61301, 61946, 61392, 261639, 30151, 61525, 166695, 61573, 11313, 62064, 100786,
    13109, 172452, 254082, 86414, 212146, 173999, 23448, 75476, 63145, 138629, 137011, 86050,
    62208, 138651, 63168, 54992, 55030, 62250, 62256, 34301, 62278, 248715, 3879, 119905, 146331,
    83700, 80932, 235073, 180474, 166786, 217187, 54085, 13413, 61651, 61669, 61686, 32538,
    102136, 39024, 105297, 186115, 204951, 22743, 12639, 41460, 62768, 97563, 62790, 62800,
    175815, 151730, 11549, 86094, 138806, 112587, 112626, 61781, 13581, 61792, 73025, 146586,
    41566, 62947, 190632, 63653, 63676, 2965, 147416, 37806, 54163, 34414, 41577, 62972, 260736,
    12955, 278018, 63103, 240567, 63756, 12011, 62119, 63123, 62159, 289053, 157992, 136816,
    180973, 63765, 117150, 63797, 63193, 191473, 63231, 63242, 111533, 199074, 144680, 111026,
    63286, 208551, 136813, 105176, 111581, 63849, 23502, 111058, 62362, 182199, 129805, 63340,
    62396, 158610, 62442, 13916, 13351, 40784, 62458, 62492, 124456, 62549, 179147, 50109, 63398,
    13459, 206664, 62581, 50303, 144552, 61724, 62608, 72974, 62629, 108030, 100990, 188496,
    246273, 263703, 169435, 173527, 62738, 62767, 63535, 37074, 41037, 104929, 22853, 63551,
    62921, 63980, 63621, 232321, 3057, 63680, 208659, 63715, 63733, 23396, 112209, 72045, 103207,
    63782, 12239, 63251, 63814, 62343, 63865, 26812]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [282763, 223080, 131519, 55993, 248840, 175547, 63887, 63897, 239444, 197109, 41451, 272366,
    63433, 63450, 249803, 63914, 63465, 232509, 229451, 155309, 147645, 203636, 199371, 55491,
    63610, 199397, 64037, 273779, 296926, 319337, 231849, 64099, 300530, 125033, 139189, 181068,
    87466, 132197, 34475, 64275, 199977, 298678, 175898, 280526, 103586, 64298, 73147, 254157,
    242306, 64346, 64358, 64377, 92628, 259101, 87552, 41883, 132257, 91804, 184151, 231367,
    30791, 281669, 176029, 223736, 87771, 308530, 42004, 143691, 159171, 238028, 298004, 240612,
    142599, 125252, 64560, 316536, 64588, 296085, 225370, 186327, 132376, 64662, 64691, 254246,
    64806, 64816, 5383, 245176, 280605, 64890, 191656, 205266, 186429, 259104, 287555, 64931,
    64966, 308546, 109143, 200360, 65027, 322914, 65055, 65094, 108168, 176285, 42228, 308577,
    232916, 141860, 225634, 65225, 65242, 65263, 205304, 196522, 65296, 65322, 65333, 205312,
    65359, 273794, 176353, 65392, 274529, 152925, 176413, 65445, 65466, 65481, 259411, 266884,
    297979, 257952, 276618, 302218, 65606, 65628, 174770, 65641, 65657, 65690, 305000, 65706,
    256969, 103693, 207533, 106362, 79502, 264201, 65737, 65759, 102495, 65779, 200679, 235256,
    189787, 275875, 65833, 273953, 42582, 272578, 257224, 308644, 5864, 132994, 24124, 5883,
    65930, 308680, 235304, 65945, 65983, 31048, 91963, 88092, 280779, 191931, 190125, 66029,
    323309, 27025, 37876, 88204, 160190, 322484, 117475, 198179, 66143, 220205, 66262, 66342,
    308705, 66378, 56338, 313767, 303127, 308749, 6050, 197775, 56374, 112975, 95409, 133300,
    133338, 320483, 66512, 140071, 250488, 278420, 257096, 66531, 66550, 43186, 130066, 43271,
    66565, 193641, 66618, 215137, 66671, 66675, 66691, 215212, 84424, 209560, 326333, 88633,
    67029, 197819, 263503, 197167, 263505, 197824, 67052, 67068, 67075, 67100, 304263, 67119,
    67130, 67136, 292164, 309923, 213758, 280125, 113457, 78622, 321036, 277332, 67263, 43895,
    28143, 67276, 67280, 94959, 67301, 140575, 190895, 56863, 170709, 308232, 272923, 67488,
    319248, 133917, 113764, 308253, 175071, 113910, 67638, 67651, 271128, 299953, 166018, 235909,
    252490, 67754, 67770, 299709, 220722, 195488, 57213, 324993, 67843, 184248, 114132, 16860,
    57337, 228692, 304787, 67961, 67974, 67996, 241148, 68009, 304813, 258392, 308955, 313735,
    44356, 201777, 241229, 7741, 290598, 210166, 187699, 220943, 221006, 198359, 149558, 210221,
    68277, 89997, 256238, 308999, 303517, 149746, 266189, 114807, 227181, 255645, 317018, 260290,
    258457, 90205, 68399, 179917, 217426, 136923, 68405, 309022, 268206, 266257, 261246, 68469,
    44765, 149896, 328146, 301446, 58012, 301457, 68508, 142799, 68579, 317790, 326570, 231678,
    165026, 215849, 161953, 68613, 119965, 273246, 98977, 185261, 195973, 68629, 68646, 31448,
    68668, 68681, 58237, 299507, 282278, 102499, 289682, 18193, 305811, 211681, 58351, 134866,
    68752, 68777, 74206, 106792, 251495, 68815, 68828, 312815, 68835, 68848, 68876, 221191, 68895,
    264903, 287444, 31494, 247518, 253639, 103959, 68928, 68959, 211731, 297569, 180749, 289752,
    173377, 58559, 18701, 68988, 313426, 69008, 95463, 69071, 181653, 109739, 69130, 69141, 69164,
    162594, 265006, 69269, 162657, 299627, 69349, 323380, 178439, 307670, 69404, 69408, 273703,
    248122, 150198, 298842, 180158, 304923, 271191, 171613, 69510, 190451, 19613, 315668, 302964,
    234723, 69561, 127943, 285841, 227982, 255972, 248088, 58680, 69664, 69701, 293961, 69727,
    231172, 69750, 252107, 36125]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (2, 1, 1) (0, 1, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat := [163072,69795,69814,234849,306677,319987]
private theorem eq1c900 : m1c450 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (2, 1, 1) (0, 1, 1)
  c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (2, 1, 1) (0, 1, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat :=
  [25265, 20123, 39161, 75779, 228157, 74533, 240039, 32247, 69957, 51, 49809, 69930, 8152, 25250,
    74544, 76661, 184423, 234882, 25376, 224023, 82185, 35161, 35563, 25486, 168016, 74622, 51676,
    184056, 69974, 49915, 74649, 76677, 204107, 33433, 165415, 224059, 76937, 20638, 25596, 20589,
    25519, 228200, 76730, 206334, 76700, 80407, 82789, 93267, 154321, 26031, 25607, 369, 51945,
    70425, 39355, 48435, 166065, 121675, 39401, 198811, 9145, 76761, 100621, 74739, 1559, 70025,
    31671, 211192, 70086, 82213, 219223, 59460, 129302, 116360, 9190, 77017, 235543, 214116,
    51910, 1346, 38880, 71036, 236942, 33444, 70262, 70117, 411, 48399, 290301, 35894, 151076,
    70060, 31886, 35230, 20444, 153997, 35615, 84808, 129818, 50881, 52398, 28675, 70764, 82957,
    76031, 80522, 80472, 76789, 178971, 36544, 31710, 74828, 71103, 39550, 145469, 123886, 75084,
    76970, 145684, 131020, 9590, 71048, 60459, 35961, 74872, 181584, 205998, 138333, 71919, 76774,
    181796, 1142, 102404, 70799, 145393, 74848, 36607, 207725, 52482, 82419, 151325, 52646,
    102846, 92709, 70822, 91476, 168348, 50135, 1588, 76953, 77124, 71703, 76862, 77445, 92838,
    13018, 240215, 135395, 135946, 29543, 36773, 71864, 246087, 138260, 51345, 80501, 146872,
    30137, 137799, 147284, 27002, 46200, 71226, 85441, 85587, 77839, 75133, 77395, 10065, 49997,
    75184, 32495, 181970, 77930, 77939, 180270, 135861, 129893, 257714, 137303, 29241, 197066,
    71316, 120061, 2300, 46055, 131328, 110901, 236587, 223384, 186007, 22469, 166567, 181898,
    230248, 277937, 12063, 214340, 72783, 191357, 37510, 214461, 55262, 40718, 37066, 147579,
    77663, 26908, 138776, 81116, 77721, 297726, 12644, 71600, 87118, 26337, 144179, 131107, 52342,
    141217, 240180, 77840, 46240, 143050, 263444, 3134, 219320, 269234, 77174, 131382, 81985,
    84932, 86803, 259510, 198037, 72572, 36211, 85801, 129119, 120407, 48756, 74946, 206769,
    76267, 169549, 110852, 136758, 29067, 185090, 71481, 53108, 71980, 191254, 109449, 179243,
    86371, 95538, 136778, 116523, 108915, 54755, 172052, 124889, 12019, 111451, 232222, 53730,
    83600, 53772, 29354, 144520, 71561, 184577, 313488, 54934, 83177, 12161, 55041, 241739,
    122609, 86588, 30412, 158782, 37048, 224482, 131881, 117214, 55160, 197632, 30466, 77583,
    93736, 30511, 261659, 124936, 81012, 109469, 77622, 224812, 40772, 158628, 78191, 22699,
    72172, 123650, 123242, 75546, 4252, 206577, 136840, 83766, 186068, 2893, 224878, 224886,
    308150, 185961, 128369, 117421, 11495, 260798, 73005, 62830, 188520, 147694, 108649, 136272,
    72339, 91744, 87174, 71660, 78393, 50381, 208986, 298027, 329671, 274479, 30935, 78427,
    209080, 81385, 78437, 254381, 300631, 137537, 78453, 133105, 136851, 139865, 303927, 140038,
    42978, 140105, 82567, 133461, 78518, 206865, 136874, 43389, 246798, 246830, 140423, 78591,
    258226, 78661, 78677, 135591, 135611, 56930, 73792, 123300, 277013, 16635, 73925, 309437,
    95099, 197387, 68143, 273112, 114624, 220964, 267519, 195756, 295959, 294215, 327097, 212425,
    121184, 46805, 271661, 68544]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [8100, 28294, 20278, 212, 25370, 115816, 173486, 168000, 49503, 513, 70207, 317, 211163, 79589,
    20529, 79299, 115933, 79247, 59159, 33269, 175181, 39315, 82259, 59137, 145236, 35878, 8958,
    168076, 48064, 193249, 84770, 79923, 236033, 184931, 79214, 45932, 20834, 32784, 230402,
    82928, 77049, 137784, 165479, 79350, 29889, 77315, 102653, 79843, 79644, 145186, 50919, 25967,
    70445, 70693, 21062, 10036, 77206, 221726, 52994, 168100, 11135, 77970, 172276, 74780, 135340,
    130774, 77532, 152109, 10160, 10210, 55873, 86431, 79971, 212653, 229421, 55363, 13432, 22651,
    79907, 111729, 120778, 83257, 135487, 151704, 147677, 199726, 203650, 4497, 49110, 79747,
    77792, 203676, 81321, 132578, 318155, 328352, 126423, 121141, 167916, 329442]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [194, 28432, 70207, 317, 173486, 168000, 49503, 513, 20529, 79299, 59159, 33269, 115933, 79247,
    8816, 136050, 70556, 150894, 8958, 168076, 120634, 21428, 77049, 137784, 165479, 79350, 59833,
    9319, 79210, 45928, 39851, 8930, 76118, 35641, 1465, 39788, 39604, 21403, 193249, 79923,
    21062, 10036, 26436, 71254, 32374, 219240, 221726, 10322, 52994, 71273, 74780, 71376, 135340,
    137099, 241413, 154983, 245435, 120104, 123977, 156970, 175321, 182039, 241394, 86431, 83664,
    212653, 229421, 232570, 104815, 79907, 111192, 237565, 199726, 77792, 104287, 139469, 120122,
    126315, 197508, 129673, 202753, 202895]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [8100, 20278, 212, 25370, 194, 168000, 47596, 144384, 317, 513, 51700, 70207, 49925, 20529,
    79299, 79589, 79247, 70540, 136050, 70222, 33269, 175181, 236033, 82822, 145236, 9228, 21428,
    84770, 79923, 137784, 80293, 47163, 51610, 115933, 59833, 1465, 20834, 39788, 70445, 151214,
    193249, 82928, 165479, 10036, 71254, 245682, 152109, 26927, 77315, 79214, 21361, 84873, 70693,
    39604, 168076, 32374, 21062, 207833, 218726, 168100, 77970, 172276, 74780, 77263, 135340,
    10160, 156970, 168857, 55873, 241394, 83594, 199650, 212653, 229421, 232570, 120778, 83257,
    237565, 79747, 77792, 203676, 81321, 120122, 282710, 215413, 68103, 136207, 202895]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [28294, 20278, 212, 115816, 28432, 173486, 25394, 70207, 95474, 49503, 25542, 317, 109783,
    20529, 79299, 211163, 115933, 47150, 8816, 28348, 59161, 39315, 184931, 253908, 35878, 203342,
    120634, 48064, 193249, 79350, 75943, 32265, 45688, 79247, 9319, 8930, 25967, 21403, 32784,
    25756, 230402, 79923, 77049, 21062, 26436, 11135, 79888, 78173, 29889, 45932, 52467, 70923,
    50919, 76118, 8958, 219240, 10036, 207179, 173812, 77206, 221726, 193693, 52994, 130774,
    77532, 10210, 120104, 199019, 131488, 86431, 79971, 83664, 278136, 13432, 22651, 104815,
    79907, 111192, 147677, 199726, 203650, 318155, 220347, 133477, 155725, 197508, 291220, 202753]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [69884, 51550, 20123, 39161, 51, 49809, 69930, 8152, 91133, 69987, 47596, 25394, 92312, 70106,
    184056, 69974, 74622, 51676, 35850, 277972, 70037, 115783, 51455, 143021, 70166, 153976,
    70060, 31886, 70117, 411, 70207, 317, 211192, 35230, 70086, 20444, 25607, 51945, 70479, 793,
    70425, 39355, 110194, 70480, 52398, 70764, 71103, 145469, 71036, 236942, 93267, 154321, 33444,
    70262, 60459, 35961, 46200, 71226, 52646, 91476, 70993, 70579, 96241, 70883, 1528, 70778,
    8930, 70799, 39788, 207725, 109982, 120634, 21428, 70960, 50881, 59833, 70870, 28675, 9319,
    109956, 71683, 116065, 52342, 240180, 26436, 71254, 151297, 257199, 70822, 82253, 1588, 85583,
    71050, 74872, 151854, 138384, 205015, 138333, 53541, 71919, 71164, 71578, 163778, 22932,
    168275, 25633, 1465, 21403, 77120, 76862, 22199, 71717, 72389, 266631, 248776, 83418, 151810,
    72448, 108809, 21703, 72486, 71791, 72516, 232193, 145997, 124063, 269357, 40023, 26473,
    10322, 230437, 80866, 72597, 71273, 71855, 206411, 71125, 71376, 213127, 189895, 228396,
    137099, 116523, 54755, 172052, 105010, 71551, 277937, 71561, 54934, 55041, 72783, 72800,
    237741, 130005, 260541, 104875, 147217, 122179, 246161, 174011, 12815, 71621, 72367, 231357,
    55699, 52842, 21256, 144179, 141217, 76953, 71703, 83122, 77856, 217243, 4844, 10889, 75230,
    304507, 198037, 135344, 21844, 72572, 36211, 168957, 52994, 224440, 94617, 120407, 152034,
    71366, 74946, 206769, 135340, 72634, 212563, 204756, 53654, 40578, 29067, 192803, 185090,
    184073, 72672, 71481, 146977, 245435, 120104, 71980, 230471, 123977, 156970, 205961, 108854,
    80651, 100580, 194108, 230750, 26739, 86369, 93629, 95538, 71987, 37348, 241394, 11412, 72024,
    54777, 232222, 12046, 135878, 112232, 230844, 119185, 117118, 2529, 184577, 313488, 72751,
    83664, 199640, 12139, 72084, 72790, 212556, 86588, 172570, 230708, 72249, 40349, 292574,
    277927, 55555, 73040, 30694, 158877, 257019, 218617, 214591, 309124, 75607, 158922, 125069,
    235965, 218756, 327868, 221850, 105699, 139333, 218584, 159079, 84042, 87669, 49665, 73279,
    169740, 105871, 87802, 194514, 216548, 299079, 274031, 200599, 182621, 73429, 106533, 88191,
    262014, 170232, 81456, 265614, 73523, 305388, 73577, 133284, 238246, 42978, 92935, 125809,
    125883, 281956, 43707, 276927, 260831, 73690, 92190, 292858, 38099, 78677, 305515, 318278,
    242996, 73792, 95029, 228643, 113977, 144022, 296689, 311846, 73888, 223870, 95040, 322381,
    16786, 7335, 114732, 294215, 171064, 44609, 316857, 260953, 168637, 240392, 277917, 74303,
    74304, 19540, 74323, 211839, 282508, 294317, 185024, 82726, 45505, 156397, 115774]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [32247, 69957, 74533, 240039, 80353, 74563, 80407, 82789, 25250, 74544, 35161, 35563, 224023,
    82185, 75801, 48299, 25486, 168016, 20638, 25596, 214116, 51910, 33433, 165415, 26031, 369,
    36544, 31710, 8771, 222349, 217101, 75827, 100621, 74739, 77838, 75132, 75184, 181970, 123886,
    75084, 76970, 145684, 131020, 9590, 29155, 1985, 92838, 138260, 59460, 129302, 1142, 102404,
    74828, 39550, 198811, 8958, 9145, 168076, 77930, 71316, 12019, 83600, 122609, 224482, 108769,
    8655, 121675, 39401, 39851, 74848, 36607, 35641, 35894, 52482, 151325, 92709, 151076, 50135,
    246219, 81985, 10082, 75209, 86803, 10864, 221726, 284787, 257714, 29241, 74780, 131328,
    236587, 300993, 136778, 124889, 111451, 53730, 12063, 167205, 116570, 86458, 53772, 29354,
    242033, 144520, 83177, 191357, 80695, 241739, 30412, 263800, 158782, 37048, 103299, 29864,
    298632, 73005, 48180, 62830, 72339, 146598, 37834, 91744, 81262, 101091, 240604, 241038,
    35765, 75632, 232685, 237995, 244832, 78304, 136851, 120122, 194878, 140038, 78661, 265824,
    197508, 89072, 123300, 309437, 295959, 279874]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat := [8088]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [8090]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [8088]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [15, 32247, 69959, 49809, 69930, 8152, 25250, 74544, 74567, 82185, 144384, 49925, 20638, 35563,
    224059, 47596, 82751, 48299, 76937, 168000, 74622, 70207, 184423, 25486, 80407, 33269, 69976,
    194, 168016, 49915, 234882, 214116, 411, 165415, 82791, 95179, 51910, 82755, 39464, 33511,
    136050, 39401, 211192, 20444, 8771, 70764, 145469, 785, 70540, 108769, 82803, 27514, 82822,
    129302, 110194, 35230, 48435, 181796, 35615, 70309, 35894, 71036, 25607, 39355, 102404, 20834,
    70471, 82928, 8655, 217101, 121675, 70556, 137784, 9145, 151076, 76970, 21428, 80522, 80472,
    165479, 31886, 36544, 52398, 1465, 39788, 92418, 32374, 60459, 236942, 110116, 181970, 28675,
    70778, 71226, 123886, 79923, 28793, 883, 76161, 82927, 70883, 79210, 22946, 110000, 82957,
    52482, 39604, 52646, 82253, 74739, 71048, 71254, 29155, 144306, 274199, 92737, 86189, 59833,
    109956, 39851, 26337, 21256, 145409, 77120, 70960, 70579, 36613, 80293, 75132, 83023, 83407,
    219320, 75184, 1985, 72501, 207833, 137241, 240215, 245682, 138260, 51345, 131328, 110901,
    146872, 71919, 137848, 83594, 86505, 83322, 27002, 36607, 144179, 85441, 1588, 71703, 74874,
    46240, 131252, 138384, 246219, 246045, 10864, 302958, 75230, 77930, 26513, 83052, 71316,
    206769, 54443, 77263, 135340, 236587, 119135, 116523, 230886, 141402, 112158, 105010, 83600,
    72783, 72800, 212653, 37048, 230708, 53991, 3946, 40718, 37588, 123242, 191490, 5053, 266674,
    77721, 30550, 83279, 62830, 26979, 188520, 71600, 71621, 92709, 168076, 240180, 76953, 83114,
    83122, 83141, 81985, 84932, 77874, 190570, 198037, 72572, 80866, 135961, 27796, 110705, 74780,
    74946, 186007, 251895, 246382, 11954, 11983, 116983, 137000, 143631, 296887, 241394, 111425,
    112162, 124889, 12019, 204793, 232222, 53730, 167205, 116570, 53772, 29354, 144520, 71561,
    2529, 184577, 131648, 29372, 94252, 54934, 83664, 30361, 251933, 83177, 3800, 55041, 53857,
    245138, 83680, 212556, 30412, 263800, 158782, 72137, 131881, 214461, 204308, 30466, 97298,
    229421, 260427, 111049, 123218, 30511, 124936, 232570, 188353, 194425, 37066, 87340, 224812,
    137259, 107700, 72172, 206171, 123650, 77663, 204926, 4252, 206577, 186093, 50117, 111685,
    158664, 79463, 136842, 213721, 83774, 83801, 152482, 111729, 83257, 237565, 175716, 46423,
    121801, 73005, 122179, 271918, 292574, 22822, 124985, 94715, 136272, 72339, 55555, 4567,
    146598, 224679, 75577, 79747, 55699, 81262, 241038, 303017, 35765, 82142, 214708, 87669,
    64468, 237995, 244832, 257822, 182435, 181139, 64732, 78385, 298027, 137478, 139469, 220011,
    311513, 84185, 84201, 184673, 191794, 256136, 137539, 24062, 198172, 125460, 88048, 289280,
    265614, 229697, 73523, 84278, 130054, 66314, 137584, 120122, 194878, 56459, 137606, 327392,
    136874, 246798, 6702, 43444, 43723, 276927, 326707, 78677, 242996, 123300, 277013, 144022,
    260472, 16635, 296689, 57231, 311846, 73888, 223870, 78732, 308295, 309437, 304049, 130858,
    155918, 84636, 295959, 134582, 114737, 260350, 74098, 137905, 136207, 301633, 135752, 68544,
    129673]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [228157, 25310, 25265, 8100, 84764, 51, 224023, 25435, 212, 25519, 236033, 184056, 228200,
    51700, 33433, 513, 25370, 51676, 35543, 25376, 76677, 74649, 59137, 219223, 70025, 79299,
    76730, 50738, 198811, 118198, 20589, 26031, 369, 84812, 151325, 151214, 84780, 131020, 28926,
    32493, 102876, 137799, 79247, 79644, 9228, 39550, 84873, 70445, 70693, 82419, 70822, 52342,
    38880, 1559, 9190, 188957, 85479, 31961, 10065, 129893, 29543, 36773, 84988, 55873, 308150,
    87118, 101032, 87174, 1346, 75084, 145618, 76761, 110247, 21062, 35961, 3134, 257714, 197066,
    11099, 168100, 2300, 280322, 26618, 136778, 12161, 191357, 199650, 122609, 224482, 55162,
    120748, 81012, 40772, 5008, 26927, 260798, 77792, 26300, 36250, 230314, 85039, 78453, 297025,
    133207, 140105, 281964, 282710, 246830, 258226, 78661, 56930, 80131, 134485, 273112, 121184,
    46805, 127234]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [8090]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat := [8090]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [8090]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13, 32245, 69957, 51, 69930, 8152, 74544, 25250, 80357, 224023, 95474, 109783, 25596, 35161,
    76937, 25394, 118525, 75801, 224059, 173486, 51676, 317, 76661, 168016, 59161, 82789, 184056,
    28432, 25486, 74649, 25376, 70117, 51910, 33433, 80405, 51929, 214116, 108741, 47297, 189802,
    8816, 121675, 35230, 70086, 222349, 52398, 71103, 70479, 47150, 8655, 231197, 253908, 50776,
    59460, 70480, 20444, 76774, 166065, 153997, 94151, 151076, 236942, 51945, 70425, 1142, 32784,
    793, 230402, 108769, 75827, 39401, 150894, 79350, 198811, 35894, 120634, 145684, 80522, 80472,
    77049, 70060, 31710, 70764, 8930, 21403, 241872, 71036, 75958, 219240, 35961, 75184, 50881,
    1528, 46200, 75084, 193249, 80273, 154347, 1971, 96241, 80269, 45928, 31792, 74848, 76118,
    76130, 76031, 91476, 85583, 100621, 74872, 26436, 1985, 51328, 76201, 91267, 75343, 70870,
    9319, 52842, 47427, 35641, 131107, 109982, 76862, 70993, 77838, 38925, 33319, 75943, 143050,
    96221, 181970, 29155, 151239, 207179, 92838, 135395, 135946, 257714, 137303, 138333, 243995,
    79888, 80501, 297707, 80730, 278136, 147284, 75016, 151325, 70822, 141217, 85587, 76953,
    71048, 269234, 151854, 91414, 80844, 10082, 75209, 189743, 4844, 77930, 193693, 36211, 224537,
    52994, 29241, 95741, 71316, 71875, 219550, 105010, 86431, 277937, 135878, 29354, 71561, 29784,
    297992, 30396, 72800, 224482, 55160, 185823, 246112, 87340, 147579, 107700, 4157, 72853,
    21976, 81116, 218710, 297726, 104875, 91744, 103069, 87174, 8958, 52342, 50135, 71703, 3192,
    77856, 72535, 131382, 143776, 137208, 86803, 95307, 75254, 77059, 221726, 72572, 135861,
    71829, 120407, 74946, 228396, 86371, 136778, 116523, 71987, 212594, 306450, 11954, 199818,
    54755, 172052, 241394, 191330, 172475, 111451, 194463, 12046, 53730, 54851, 13168, 193835,
    86458, 53772, 116620, 94252, 232397, 103221, 83664, 13867, 86518, 208541, 87237, 80693, 76275,
    80704, 241739, 122609, 86588, 30412, 158782, 37048, 29864, 117214, 206137, 197632, 214461,
    30466, 77583, 80924, 205091, 2763, 80955, 194314, 124936, 80997, 81020, 213163, 87036, 55363,
    107899, 117270, 22651, 104815, 22699, 77663, 77670, 72908, 4252, 79907, 22709, 81077, 165548,
    136840, 33915, 193507, 138776, 2893, 191490, 224878, 111192, 78233, 30550, 283541, 86073,
    298632, 260798, 73005, 40349, 147677, 81161, 169463, 246161, 120809, 4487, 72339, 231357,
    73040, 86796, 13720, 208423, 64170, 81232, 219738, 75609, 240594, 35765, 64304, 75632, 296071,
    237995, 78304, 104273, 319499, 214841, 291931, 232779, 98413, 65149, 78419, 318174, 81385,
    148132, 65550, 301226, 76354, 184383, 172816, 274086, 133105, 81436, 88191, 317921, 262014,
    170232, 194770, 81456, 142633, 136851, 140038, 238246, 277322, 140105, 82567, 281956, 306031,
    265700, 176848, 311042, 88716, 250732, 326707, 155725, 258226, 67219, 81574, 126315, 7060,
    197171, 78661, 197508, 89072, 76473, 161236, 302142, 95040, 89347, 322381, 201592, 258292,
    228680, 289534, 308974, 81648, 220964, 195756, 221018, 294215, 44793, 137905, 168637]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [75779, 74524, 25265, 28294, 94, 49809, 82185, 35865, 20278, 20589, 184931, 69974, 76730, 25542,
    165415, 49503, 115816, 74622, 49461, 234882, 204107, 49915, 82259, 82213, 31671, 20529,
    228200, 94160, 9145, 121736, 25519, 26031, 369, 129822, 36607, 25756, 48064, 211904, 9586,
    49997, 124046, 36773, 115933, 145186, 203342, 74828, 70923, 50919, 145393, 25967, 1346, 1588,
    240180, 76761, 116360, 82911, 81925, 36747, 77395, 46055, 30137, 137799, 277310, 79971, 40772,
    12640, 46438, 188520, 123886, 52752, 38880, 1559, 60459, 82677, 10036, 77840, 180270, 26000,
    92584, 131328, 29001, 223384, 130774, 108915, 131488, 12019, 12063, 83600, 144520, 40654,
    78173, 123240, 77702, 83766, 308150, 199726, 37102, 136272, 176004, 159300, 179517, 300631,
    23987, 288413, 78518, 264327, 140423, 133712, 56930, 144030, 16635, 270185, 114624, 291220,
    295959, 121184, 68544]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [8088]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat := [8088]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [8088]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [36309, 69874, 51536, 94359, 20181, 51578, 136, 51590, 38708, 51610, 45688, 51616, 51801, 74622,
    32306, 70139, 51676, 47596, 47609, 25394, 203191, 51731, 59096, 198488, 20545, 8378, 59082,
    59232, 25563, 35216, 750, 51829, 20434, 95179, 51929, 8532, 25607, 52138, 51945, 20952, 92346,
    168672, 552, 171828, 51987, 95710, 52102, 52122, 28705, 293037, 47267, 59664, 52034, 118258,
    36613, 75104, 33319, 308139, 26394, 52149, 142856, 52399, 70765, 52876, 1650, 131035, 52569,
    93083, 80553, 52265, 108795, 52412, 29438, 52436, 52326, 9234, 35617, 52688, 52579, 52505,
    96059, 21361, 102366, 52467, 25692, 52848, 70929, 8930, 53132, 52723, 39788, 52646, 91476,
    28577, 52831, 52629, 27735, 204130, 52668, 70814, 52748, 53152, 2109, 246066, 53023, 10760,
    54634, 54646, 108854, 35988, 100580, 52604, 116350, 52842, 21256, 52425, 212523, 1796, 52960,
    53337, 53391, 54368, 54474, 136110, 244459, 189905, 29266, 107548, 96126, 54586, 10696, 53690,
    62078, 26753, 71502, 29339, 112232, 158008, 86060, 53807, 53824, 77561, 172570, 72988, 137288,
    62768, 71164, 222990, 246161, 169479, 253845, 207010, 55574, 41566, 163778, 54224, 259159,
    55699, 55717, 54307, 54342, 53002, 135332, 40193, 110788, 54534, 30168, 53615, 77277, 11262,
    55772, 45892, 55782, 55834, 26728, 53702, 216401, 55850, 54691, 54732, 54748, 172452, 54759,
    112189, 53731, 214331, 53750, 54844, 54849, 184962, 2500, 54899, 244001, 3684, 163902, 107662,
    55030, 55045, 53857, 30382, 55071, 30413, 55081, 91668, 55104, 72249, 41460, 93774, 271918,
    147272, 86729, 154763, 104922, 174743, 158732, 105389, 41081, 145922, 277927, 55520, 146586,
    232583, 235093, 86796, 54198, 11627, 278167, 55660, 56092, 56105, 249714, 180627, 53270,
    54358, 32513, 123892, 232036, 204756, 53654, 55866, 212146, 158519, 54793, 86484, 54992,
    165861, 34235, 120599, 154143, 207465, 235585, 112494, 93254, 55513, 12849, 55599, 56048,
    37144, 56069, 56112, 56137, 190788, 56149, 133180, 200829, 279579, 79518, 317921, 164513,
    15464, 181778, 56233, 197255, 229730, 282971, 56271, 112849, 246681, 56278, 194823, 88340,
    250372, 56358, 262079, 296747, 56415, 269650, 56447, 172984, 56492, 56508, 267200, 274774,
    92016, 195166, 201282, 292666, 317619, 309618, 276927, 156602, 88783, 269909, 173071, 213941,
    148993, 140519, 31160, 149068, 142021, 24530, 56831, 56835, 43935, 279271, 133844, 56923,
    56931, 56953, 250960, 238669, 76445, 57000, 57008, 300350, 189490, 16660, 126731, 134066,
    201555, 217790, 140694, 308279, 57109, 57136, 323254, 57183, 57184, 57231, 57269, 161329,
    57295, 57301, 95064, 290185, 57321, 57356, 57369, 57398, 308312, 184977, 57430, 312011,
    244270, 306118, 155920, 161757, 155937, 161773, 263381, 121185, 134646, 153673, 202124,
    286930, 142124, 122941, 308372, 57952, 168637, 321880, 251373, 144967, 204045, 58047, 190295,
    44885, 58089, 238952, 98945, 58122, 255751, 165062, 308411, 58149, 58176, 127327, 273969,
    58229, 162077, 58320, 99138, 300141, 243546, 308051, 128827, 171458, 272077, 58403, 300372,
    58421, 58437, 238984, 297659, 68951, 58465, 127522, 58512, 300399, 322000, 90863, 308481,
    298842, 153775, 227873, 99878, 234674, 101553, 178730, 69609, 320125, 162899, 292530, 58680,
    185517, 58771, 163012, 58803, 91072, 318584, 107435]
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (2, -1, -1) (0, 1, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat := [8088]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [8088]
private theorem eq24 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (4, -3, -3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [8088]
private theorem eq25 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (4, -1, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [8088]
private theorem eq26 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (4, -3, -1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [8090]
private theorem eq27 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (2, 1, -1) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat := [8088]
private theorem eq28 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (2, -1, 1) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 18 30 m28 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (5,3,3) (8,7,7) (0,1,1) R11.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (5,3,3) (8,5,5) (0,1,1) R11.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (5,3,3) (8,7,5) (0,1,1) R11.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (5,3,3) (8,5,7) (0,1,1) R11.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (5,3,3) (4,3,3) (0,1,1) R11.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (5,3,3) (8,3,3) (0,1,1) R11.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (5,3,3) (8,1,1) (0,1,1) R11.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (5,3,3) (8,3,1) (0,1,1) R11.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (5,3,3) (8,1,3) (0,1,1) R11.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (5,3,3) (4,1,1) (0,1,1) R11.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (5,3,3) (8,7,3) (0,1,1) R11.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (5,3,3) (8,5,1) (0,1,1) R11.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (5,3,3) (8,7,1) (0,1,1) R11.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (5,3,3) (8,5,3) (0,1,1) R11.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (5,3,3) (4,3,1) (0,1,1) R11.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (5,3,3) (8,3,7) (0,1,1) R11.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (5,3,3) (8,1,5) (0,1,1) R11.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (5,3,3) (8,3,5) (0,1,1) R11.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (5,3,3) (8,1,7) (0,1,1) R11.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (5,3,3) (4,1,3) (0,1,1) R11.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (5,3,3) (2,1,1) (0,1,1) R11.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done23 : Certified 17 29 dirs17 dirs29 (5,3,3) (4,-1,-1) (0,1,1) R11.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (5,3,3) (4,-3,-3) (0,1,1) R11.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (5,3,3) (4,-1,-3) (0,1,1) R11.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (5,3,3) (4,-3,-1) (0,1,1) R11.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 29 dirs17 dirs29 (5,3,3) (2,-1,-1) (0,1,1) R11.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done27 : Certified 17 29 dirs17 dirs29 (5,3,3) (2,1,-1) (0,1,1) R11.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 29 dirs17 dirs29 (5,3,3) (2,-1,1) (0,1,1) R11.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq28
    sp28
private theorem done0 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,0,0) (0,1,1) R11.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done27 done28

theorem complete : Certified 17 29 dirs17 dirs29 (5,3,3) (1,0,0) (0,1,1) R11.union 0 :=
  done0

end Sun273568.Quad.Geo3.R11.PosX
