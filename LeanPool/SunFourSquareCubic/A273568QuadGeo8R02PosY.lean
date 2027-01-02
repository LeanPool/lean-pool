/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R02Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R02.PosY
/-- Packed bitset 0 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask0 : Nat := sunMask% [
  "ffffffeeefef6fe66f66e66ffeffeg13/66e66f66e76feeeeef66f66f6eeffff6f7ff6ff67f6fe66fe6e6f",
  "f66e6ef7ff77f66e66ffefeeffeeeef66e7ff66f7ef6ef6ef80f2ff100f5ffffffff0005f999fdf53f15ff",
  "fffff22327fffffff88c8df40025f4444ff00915f6fc45f04407fffffff3333ff00145ffffffff6227f88f",
  "8df0020df8899dff8705f44f6cf644f4f5d557f55775fcccccf5f55dfffffff66f66ff4f54fdccccf5557f",
  "f4f444f44554f6fee7ff5555fc644ff6e6fef44544f44f44fffc4cfcceccf4444cf54556f4c5c4faffbef8",
  "f8fcf9f89cf8f8dcf8f89dg13/bfbbffcfefcf8fcfcfcf8bcf8f89cf8f99cfefcddf8f89cf8f89ffffffff",
  "9ff9cf9f99dfffafef9ff9dfcfcdcf8f99cf9f9fcf11f1df119f5f33bf7f11995f9f9bdf1f915fffffff73",
  "f37f77f77f9bf9ff1593ff11915f11915ffff55f1f9f5f9999ff7ff7ff15915f11915ff5915g13/55d55f9",
  "999df11f1df400f5f00005f33337ffcccff13915ffffffff222ffcecddf88c8df22025ff4445f00315f4fc",
  "4ff0f045f8000ff2222ff0010fff0005ffcf8df88e8df88a9df0f115f4810ff00f2df00ff6fffffffbafae",
  "f99fbdf13ff5fffffffaafaffffffffaafaef10f34fffffff22f36f4ff65ffff24f9ff7ffa2f2ff00f24f1",
  "ff35ffff24f88facf00f2cf10f3ffa8facf99f1dfd1ffff91f15f91f55ffdf9df9bfbdfffffffb3f37ff5f",
  "f5fbbfbff93f35fdff55fd7f55fdff55ffdf15f91f1ffb3f3ff9ff1fff1ff5ff5f15fffffff91f1df91f15",
  "f99ffdf22f2ef000f4f000f4f01004f9f99ff37135fffffff22267f44f54fcccccfffffff88f8cf00514ff",
  "ff45f04404f8000ff6666ef80104f11115ff4204fccefdf0400cf0011ffffffff2ffaef2f1f4f2f00ffaf0",
  "05fef88cf3f315fffffff2f22ffffffffafc8cg13/2ff1ff6fc47f2f084fef45ffffffff2f1f4faf88cfff",
  "ffffffb8cfffffffaf114faf98cffff0cff4ff4ff0f05ffcfccffaf8cff3f3fffffffff2f26ffff54ffcfc",
  "fff0f64ff0f0cff0ff4ffff4fff4f04ff4f0fff2f2eff2f26ff0f06ff6fa6ff8f8cff2f2eff0fffff8facf",
  "ffffff6a2fef2222ef2222efffffff3b33ffffffff226fef66efefaaeeef2222ef32b2ff22f3efffeeffff",
  "ffffb322ff22a2ef6232ef26f2ffff22efeeefef2223ef3273ef2a32ef02f0cffa8fcff2004f9b135fceac",
  "df1311dfffffff2aa26f47ffcfaac8cf0202cf02004f8f114f5ff45f57555f8f0fff3223ef22326f1208cf",
  "f6c55fceecef9f88cf13f15f8ad8df4ff0cf600f4f4008cf44f04fcfcccg19/44c54fccdccf402f4f42004",
  "f44554f5ff55f44004fc000ff6222ff40f24f44006ff5004fc8bcdf51f1ff48114f48504f0ff4ff88cfff0",
  "f28fff000ff8988ff5755fffffffff622ff44c5ff88f8ff1113fff222ffffffff4fd4ff0f04fff000ff776",
  "6ffffffff2000fff402ff88a8ff0808ff105ffffafaff00f4cf020f4ff0f46f888cff999ddf13157ffffff",
  "f22266f44e54f88fccf0206cf81044f01156f4fc45f04044fffffff2226ef205f4ffff55ff4064f8cfcdf2",
  "0ffcf889dcf08144f22f2ff2fff6fffffff22a26feaaeef33b37fffffff62226f66ef6faefaef222aff222",
  "26f66f76f6fe6ff26226fa222ffffffff2236efaaaaeff6266ffbbbff2222ef22336ffa326f02f5ff000f4",
  "f00044f51555f999ddf13155fffffff22266ff4c55f88cccf30064f0404ff00154f4fc4df2726efa226ff2",
  "226ef80144f04044ff62e6fc8fcef5444cf22b7effcf44f80f0cf00ffcf11f15f00f44f8ffecf1ff15ffff",
  "fff62f26f44f54faafaef00f34f06f05fffffff4ff45f04f04fffffff22f6ef04f06f11f17ff4f04f88f8c",
  "f44f4cf44ffcf88f8cf88f8cf8affcfffffff0002cf8888cf13115fffffff66666f44c74f88caef88facf1",
  "3515fffffff4fc45f0f004f9f31ff2a22ef00904f0410cff4f04f89a8cf000fcf00114f889fcg145/44f4c",
  "fccffcf44f44f54f4fffffffff7f55fffffff6ef66f45f54fccfcffccfeefffffff44f54ffff45f66f66fd",
  "5f5ff77f7ff44f44f44f44ff4f45fdcfccf44f4cf44ff4f4ef44f06f0ef0f0f4f0200ff83004f8aa8cff31",
  "5dfffffff33337fc6c54f8ac8cf03024f024f4f02114f4fc45f0e014fa622ff2232ef03d04ffffffff6404",
  "f8aeacf1b11df02114f8af8eff0f0ff222fff1100ff4008ff8c88ff1711ffffffff3333ff44c5ffbaeaff1",
  "113ff0008ff0813ff4fc5ff0580ff83c0fff232ff0010ff0000fffcf8ff8cb8ff00c0ff0f1g15/6f0f4fff",
  "ffff6f005ffaaaeffb99dfffffff73337fffe76ff8cbcfe0924f60004f64554fefc47f64804fe021ffffff",
  "ff60504ff0004ff4004fe8a8cf6222ef603f4f6830ff08f0ff0fffff8ff8ff88f8ff99f9ff3bf1ffffffff",
  "2ff2fff6f5ff8cf8ff02f3fff2f2ff02f3ff5ff5ff2ef2ffcff4ff26f2ff8cf8ff10f0fff4f0ff8cf8ff00",
  "f0ff00f1ff08f4ff44f4cf8f9fcf00144f22366f889ccf5755dfffffff22366f45d54f88ddcf0f16ff8f9c",
  "cf00154f4fd4ff2f144fd115ff2f36ff009f4f08146ffc165fffffff1014cf11f55f2ab76f66f6ef2a2f6f",
  "22226f2f266fafaaef33337fffffff2aa26f66e77feeeeef22a26fffffff22736f6fe67f26227ff222ffa2",
  "f2ef22366f222f6fff2f6faaaeef2222ef2af36f2a366fffffff4fcfcfff644f4f544fcffccf5f555fffff",
  "ff7f777f6fc54fcfcccf4f464f4f44cfffffff5fd5df4f444fcfe5ffffffff4f544f4f444fff444fcfeecf",
  "ffffff4f554fffffff65f4ff44ff6f04004f0d016f8c88cf17115g13/44c75f8cc8cf14f2cf06004f04114",
  "f6fc45f44004f8400ffe667ff44744f04004ff4004f8ca8cf0400cfaebbef0c104f"]

/-- Packed bitset 1 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask1 : Nat := sunMask% [
  "ffffffeeefef66e66f66e66feeeeeg13/66e66f66e76feeeeef66e66f66efff66f7ff6fe67f66e66fe6e6f",
  "f66e6ef77f77f66e66ffeeeefeeeeef66e6ef66f76f6ef66f00f0df000f5ffffffff0005f999fdf13f15ff",
  "fffff22227fffffff88c8df00025f4444ff00115f4fc45f04005fffffff3333ff00105ffffffff6227f88f",
  "8df0000df8899dff8105f44f4cf444f4f55555f55555fcccccf57555fffffff66666ff4c54fcccccf5557f",
  "f4f444f44554f6fe67f55555fc444ff666fef44544f44f44fff444fcceccf4444cf44554f4c544faffbef8",
  "f8fcf8f89cf8f89cf8f89cg13/bfbbffcfcdcf8fcfcf8f8bcf8f89cf8f99cfcfcddf8f89cf8f89ffffffff",
  "8ff9cf9f99dfffabef9fb9dfcfcdcf8f99cf8f9fcf11f1df119f5f33bf7f11915f9999df13915fffffff33",
  "b37f77f77f99d9df1193ff11915f11915f5fd55f159f5f9999ff77f7ff11915f11915ff5915g13/55d55f9",
  "999df11f1df000f5f00005f33337fccccdf13115ffffffff2227fcccddf88c8df00025ff4445f00115f4fc",
  "4ff0f005f8000ff2222ff0010fff0005ffcf8df88a8df8888df0f115f0810ff00f2cf00ff4fffffffaafae",
  "f99fbdf13ff5fffffffaafaefffffffaafaef00f24fffffff22f36f4ff65ffff24f9ff3ff22f2ef00f24f1",
  "ff35ffff24f88facf00f2cf00f3ff88facf91f1df91ffff91f15f91f15f99f9df9bf9dfffffffb3f37fd5f",
  "f5fbbfbff91f35fd5f55fd5f55fdff55f95f15f91f1ffb3f3ff9ff1ff91ff5ff5f15fffffff91f1df91f15",
  "f99ff5f22f2ef000f4f000f4f00004f9999df13115fffffff22226f44c54fcccccfffffff88f8cf00114ff",
  "ff45f04004f8000ff6666ef00104f11115ff4004fccefcf0000cf0011ffffffff2ff2ef2f0f4f2f00ff2f0",
  "04faf88cf3f115fffffff2f22ffffffffafc8cg13/2ff1ff6fc45f2f004fef44ffffffff2f1f4faf88cfff",
  "ffffafa8cfffffff2f114faf98cffff0cff0ff4ff0f04ffcfccff8f8cff3f1fffffffff2f26ffff54ff8f8",
  "fff0f24ff0f04ff0ff4ffff4fff4f04ff0f0fff2f2eff2f26ff0f04ff6f26ff8f8cff2f2eff0fffff8f8cf",
  "ffffff222fef2222ef2222efffffff3333ffffffff222fef66e7efaaeaef2222ef2222ef22f3efefeeffff",
  "ffffa222ff2222ef2232ef22f2eff622efeeeeef2222ef2233ef2a32ef02f0cffa8fcff2004f13115f8a88",
  "cf13115fffffff22226f46ff4f8ac8cf02024f02004f0f114f4ff45f57555f8f0fff2222ef22326f02004f",
  "f6444fceeccf8a88cf13f15f8a98cf4ff0cf400f4f40004f40f04fcccccg19/44c54fcccccf400f4f40004",
  "f44554f5fd55f44004fc000ff6222ef40f04f40004ff4004fc8a8cf51f1df40114f48104f0ff0ff888fff0",
  "f00fff000ff8888ff5755fffffffff222ff44c5ff88f8ff1113fff222ffffffff4fc4ff0f00fff000ff666",
  "6ffffffff0000fff400ff88a8ff0000ff001ffffaf2ff00f4cf000f4ff0f44f888cff999ddf13155ffffff",
  "f22266f44c54f88fccf00064f00044f00154f4fc45f04044fffffff2226ef001f4ffff55ff4044f88fccf0",
  "0ffcf889dcf08144f22f2ef2fff6fffffff22226faaaaef33337fffffff22226f66e76faaeaef2222ff222",
  "26f66776f6fe67f26226fa222ffffffff22326faaaaeff6226fbbbbff2222ef22336ffa326f00f4ff000f4",
  "f00044f11155f999ddf13155fffffff22266ff4c54f88cccf00064f0004ff00154f4fc45f26266fa226ff2",
  "226ef00144f00044ff6266f88fccf4444cf22376ff8f44f00f0cf00ff4f11f15f00f04f8ff8cf13f15ffff",
  "fff22f26f44f54faafaef00f24f00f04fffffff4ff45f04f04fffffff22f2ef00f04f11f15ff4f04f88f8c",
  "f44f4cf44ff4f88f8cf88f8cf88ffcfffffff00004f8888cf13115fffffff66666f44c54f88c8cf88facf1",
  "1115fffffff4fc45f0f004f9f11ff2222ef00104f00004ff4f04f88a8cf000fcf00114f889fcg145/44f4c",
  "fccffcf44f44f44f4ffffffff57f55fffffff66f66f44f54fccfcffccfecfffffff44f54ffff45f66f66fd",
  "5f5ff77f7ff44f44f44f44ff4f44fccfccf44f4cf44ff4f4cf44f02f0cf0f0f4f0200ff02004f8a88cff31",
  "15fffffff33337f46c54f8ac8cf02024f020f4f02114f4fc45f06004fa222ff2222ef02104ffffffff6004",
  "f8aa8cf1311df02114f8af8cff0f0ff222fff0000ff0000ff8888ff1311ffffffff3333ff44c5ffaaeaff1",
  "113ff0000ff0011ff4fc4ff0400ff8000fff222ff0010ff0000fff4f0ff88a8ff0000ff0f1g15/6f0f4fff",
  "ffff6f004feaaaeffb99dfffffff73337f66e76fe8c8cf60024f60004f64554f6fc45f64004fe000ffffff",
  "ff60104f60004ff4004fe8a8cf6222ef601f4f6810ff00f0ff0fffff8ff8ff88f8ff99f9ff13f1ffffffff",
  "2ff2fff4f5ff88f8ff00f2fff2f2ff00f1ff4ff4ff26f2ffcff4ff22f2ff88f8ff00f0fff4f0ff88f8ff00",
  "f0ff00f1ff08f0ff44f4cf8f9fcf00144f22366f889ccf57555fffffff22366f44d54f88dccf0f16ff8f9c",
  "cf00154f4fd4ff0f144f9115ff2f36ef001f4f00144ff4144fffffff0014cf11f55f2a366f66f6ef222f6f",
  "22226f2f226faaaaef33337fffffff22226f66e76feeeeef22226fffffff22336f6fe67f26226fa222ff22",
  "f2ef22326f222f6ff62f6faaaaef2222ef22f36f2a326fffffff4f4f4fff444f4f444fcfcccf5f555fffff",
  "ff7f777f4fc54fcfcccf4f464f4f444fffffff5fd55f4f444fcf44ffffffff4f544f4f444fff444fcfeccf",
  "ffffff4f554fffffff44f4ff04ff4f04004f04004f8c88cf17115g13/44c54f8cc8cf04f24f04004f04114",
  "f4fc45f04004f8400ff6666ef44544f04004ff4004f8ca8cf0400cfaebbef0c104f"]

/-- Packed bitset 2 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask2 : Nat := sunMask% [
  "ffffffeeefef6fe66f66e66ffeffeg13/66e66f66e76feeeeef66f66f66effff6f7ff6ff67f6fe66fe6e6f",
  "f66e6ef7ff77f66e66ffefeeffeeeef66e7ff66f7ef6ef6ef00f2ff100f5ffffffff0005f999fdf53f15ff",
  "fffff22327fffffff88c8df40025f4444ff00915f6fc45f04407fffffff3333ff00145ffffffff6227f88f",
  "8df0020df8899dff8705f44f6cf644f4f55557f55775fcccccf5f55dfffffff66f66ff4f54fdccccf5557f",
  "f4f444f44554f6fee7ff5555fc644ff6e6fef44544f44f44fffc4cfcceccf4444cf54556f4c5c4faffbef8",
  "f8fcf9f89cf8f8dcf8f89dg13/bfbbffcfefcf8fcfcfcf8bcf8f89cf8f99cfefcddf8f89cf8f89ffffffff",
  "9ff9cf9f99dfffafef9ff9dfcfcdcf8f99cf9f9fcf11f1df119f5f33bf7f11995f9f9bdf1f915fffffff73",
  "f37f77f77f9bf9ff1593ff11915f11915ffff55f1f9f5f9999ff7ff7ff15915f11915ff5915g13/55d55f9",
  "999df11f1df400f5f00005f33337ffcccff13915ffffffff222ffcecddf88c8df22025ff4445f00315f4fc",
  "4ff0f045f8000ff2222ff0010fff0005ffcf8df88e8df88a9df0f115f4810ff00f2df00ff6fffffffbafae",
  "f99fbdf13ff5fffffffaafaffffffffaafaef10f34fffffff22f36f4ff65ffff24f9ff7ff22f2ff00f24f1",
  "ff35ffff24f88facf00f2cf10f3ffa8facf91f1dfd1ffff91f15f91f55ffdf9df9bfbdfffffffb3f37ff5f",
  "f5fbbfbff93f35fdff55fd7f55fdff55ffdf15f91f1ffb3f3ff9ff1fff1ff5ff5f15fffffff91f1df91f15",
  "f99ffdf22f2ef000f4f000f4f01004f9f99ff37135fffffff22267f44f54fcccccfffffff88f8cf00514ff",
  "ff45f04404f8000ff6666ef00104f11115ff4204fccefdf0400cf0011ffffffff2ffaef2f1f4f2f00ff2f0",
  "05fef88cf3f315fffffff2f22ffffffffafc8cg13/2ff1ff6fc47f2f084fef45ffffffff2f1f4faf88cfff",
  "ffffffb8cfffffff2f114faf98cffff0cff4ff4ff0f05ffcfccffaf8cff3f3fffffffff2f26ffff54ffcfc",
  "fff0f64ff0f0cff0ff4ffff4fff4f04ff4f0fff2f2eff2f26ff0f06ff6fa6ff8f8cff2f2eff0fffff8facf",
  "ffffff622fef2222ef2222efffffff3333ffffffff226fef66efefaaeeef2222ef32b2ff22f3efffeeffff",
  "ffffb322ff22a2ef6232ef26f2ffff22efeeefef2223ef3273ef2a32ef02f0cffa8fcff2004f13135fceac",
  "df1311dfffffff22a26f47ffcfaac8cf0202cf02004f0f114f5ff45f57555f8f0fff3223ef22326f1208cf",
  "f6c55fceecef9f88cf13f15f8ad8df4ff0cf600f4f4008cf44f04fcfcccg19/44c54fccdccf402f4f42004",
  "f44554f5ff55f44004fc000ff6222ff40f24f44006ff5004fc8bcdf51f1ff48114f48504f0ff4ff88cfff0",
  "f28fff000ff8988ff5755fffffffff622ff44c5ff88f8ff1113fff222ffffffff4fd4ff0f04fff000ff776",
  "6ffffffff2000fff402ff88a8ff0808ff105ffffafaff00f4cf020f4ff0f46f888cff999ddf13157ffffff",
  "f22266f44e54f88fccf0206cf01044f01156f4fc45f04044fffffff2226ef205f4ffff55ff4064f8cfcdf2",
  "0ffcf889dcf08144f22f2ff2fff6fffffff22a26feaaeef33b37fffffff62226f66ef6faefaef222aff222",
  "26f66f76f6fe6ff26226fa222ffffffff2236efaaaaeff6266ffbbbff2222ef22336ffa326f02f5ff000f4",
  "f00044f51555f999ddf13155fffffff22266ff4c55f88cccf30064f0404ff00154f4fc4df2726efa226ff2",
  "226ef00144f04044ff62e6fc8fcef5444cf22b7effcf44f00f0cf00ffcf11f15f00f44f8ffecf1ff15ffff",
  "fff62f26f44f54faafaef00f34f06f05fffffff4ff45f04f04fffffff22f6ef04f06f11f17ff4f04f88f8c",
  "f44f4cf44ffcf88f8cf88f8cf8affcfffffff0002cf8888cf13115fffffff66666f44c74f88caef88facf1",
  "3515fffffff4fc45f0f004f9f31ff2a22ef00904f0410cff4f04f89a8cf000fcf00114f889fcg145/44f4c",
  "fccffcf44f44f54f4fffffffff7f55fffffff66f66f45f54fccfcffccfeefffffff44f54ffff45f66f66fd",
  "5f5ff77f7ff44f44f44f44ff4f45fdcfccf44f4cf44ff4f4ef44f06f0ef0f0f4f0200ff03004f8aa8cff31",
  "5dfffffff33337f46c54f8ac8cf03024f024f4f02114f4fc45f0e014fa622ff2232ef03d04ffffffff6404",
  "f8aeacf1b11df02114f8af8eff0f0ff222fff1100ff4008ff8c88ff1711ffffffff3333ff44c5ffbaeaff1",
  "113ff0008ff0013ff4fc5ff0580ff83c0fff232ff0010ff0000fffcf8ff8cb8ff00c0ff0f1g15/6f0f4fff",
  "ffff6f005ffaaaeffb99dfffffff73337fffe76ff8cbcf60924f60004f64554f6fc47f64804fe021ffffff",
  "ff60504ff0004ff4004fe8a8cf6222ef603f4f6830ff00f0ff0fffff8ff8ff88f8ff99f9ff33f1ffffffff",
  "2ff2fff6f5ff8cf8ff02f3fff2f2ff02f3ff5ff5ff2ef2ffcff4ff26f2ff8cf8ff10f0fff4f0ff8cf8ff00",
  "f0ff00f1ff08f4ff44f4cf8f9fcf00144f22366f889ccf5755dfffffff22366f45d54f88ddcf0f16ff8f9c",
  "cf00154f4fd4ff2f144fd115ff2f36ff009f4f08146ffc165fffffff1014cf11f55f2ab76f66f6ef222f6f",
  "22226f2f266fafaaef33337fffffff22a26f66e77feeeeef22a26fffffff22736f6fe67f26227ff222ff22",
  "f2ef22366f222f6fff2f6faaaeef2222ef2af36f2a366fffffff4fcfcfff644f4f544fcffccf5f555fffff",
  "ff7f777f6fc54fcfcccf4f464f4f44cfffffff5fd5df4f444fcfe5ffffffff4f544f4f444fff444fcfeecf",
  "ffffff4f554fffffff65f4ff44ff6f04004f05016f8c88cf17115g13/44c75f8cc8cf14f2cf06004f04114",
  "f6fc45f44004f8400ff6667ff44744f04004ff4004f8ca8cf0400cfaebbef0c104f"]

/-- Packed bitset 3 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask3 : Nat := sunMask% [
  "g154/dfffffffffbdg11/dg10/bg17/bg18/ddg22/dg10/bffffffdffffffdffffddffffdg166/bffffffb",
  "g17/bg16/bfffffbg24/bg11/bg10/bg17/bg12/9g23/bdffffdg11/bg11/9g24/dg10/bg11/dg11/9g17/",
  "ddffffdfffffbg16/bbg11/bg10/bbg11/bffffbg11/bg18/bg29/bg10/bg37/dg28/bg47/bdg10/bg317/",
  "bg17/9g35/9dg47/dg28/9fffffdg293/dffffffdfffffffffbffffffddg16/bg11/9dfffffffffbfffffb",
  "ffffffddg22/bg11/dfffffdg12/dg17/dg10/bg36/dfffbfffffbfffffffdfffffdg10/bg12/dffffffff",
  "fbbg18/dg27/bg23/bg17/bfffffbg240/bg22/bbg11/bffffbg30/bg22/bg30/dffffffdg10/dfffffddg",
  "15/bg12/ddfffbfffffbfffffbffffffddg22/ddfffffffffbg13/dfffbffffffddffffdg24/dffffdg48/",
  "dg22/dg30/dg10/dg29/dg47/ddg22/ddfffffdffffdg12/dffffddg184/dg17/dg29/ddg22/ddfffffdg1",
  "7/dfffffdffffddg322/9g24/dg17/dffffdg11/bg11/dffffffdffff9g18/dffffdfffffbg17/9fffff9g",
  "17/bfffffdg53/9g11/9fffff9g11/9g245/bg60/dg22/dg23/ddg23/dg22/ddfffffdffffdg170/"]

/-- Packed bitset 4 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask4 : Nat := sunMask% [
  "g154/dfffffffffbg12/dg10/bg17/bg18/ddg33/bg18/ddffffdg166/bffffffbg17/bg16/bg30/bg11/b",
  "g10/bg54/bg17/bg11/bg24/dg10/bg23/bg18/dg10/bg16/bg12/bg10/bbg11/bg114/dg28/bg47/bdg32",
  "8/bg53/9g77/9fffffdg300/dfffffffffbffffffddg28/9dfffffffffbg12/ddg22/bg11/dg18/dg69/bg",
  "30/bg22/bbg46/bg23/bg17/bfffffbg276/bffffbg30/bg22/bg30/dg23/ddg15/bg12/ddfffbg18/ddg2",
  "2/ddfffffffffbg24/ddg29/dffffdg48/dg53/dg10/dg77/ddg22/ddg10/dg17/ddg184/dg17/dg30/dg2",
  "2/ddg29/dffffddg347/dg17/dg16/bg11/dg11/bg18/dffffdfffffbg41/bfffffdg53/bg11/9g17/dg24",
  "5/bg338/"]

/-- Packed bitset 5 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask5 : Nat := sunMask% [
  "g154/dfffffffffbg12/dg10/bg37/dg52/ddffffdg166/bffffffbg17/bg22/bg24/bg22/bg54/bg17/bg",
  "11/bg35/bg23/bg18/dg10/bg16/bbg11/bg10/bbg11/bg35/bg40/bg37/dg28/bg59/bg317/bg17/dg35/",
  "9g83/dg310/bffffffddg28/9dg22/ddg34/dg18/dg100/bg23/bg46/bg23/bg23/bg240/bg35/bg35/bg2",
  "2/bg30/dg17/dfffffddg15/bg12/ddfffffffffbg12/dg34/bg17/bg42/dg48/dg53/dg10/dg77/ddg34/",
  "dg17/ddg184/dg17/dg30/dg53/dg353/dg17/dffffdg11/bg23/9g18/dffffdg47/bg71/9g17/dg306/dg",
  "47/dg229/"]

/-- Packed bitset 6 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask6 : Nat := sunMask% [
  "g154/dfffffffffbg12/dg10/bg17/bg19/dg52/ddffffdg166/bffffffbg17/bg16/bfffffbg24/bg22/b",
  "g54/bg17/bg11/bg24/dg10/bg23/bg18/dg10/bg16/bg12/bg10/bbg11/bg16/bg59/bg444/bg53/9g83/",
  "dg310/bffffffddg28/bg10/bg12/dg35/dg18/dg100/bg22/bbg46/bg23/bg17/bfffffbg276/bffffbg3",
  "0/bg22/bg30/dg23/ddg15/bg12/ddfffbg18/ddg33/bg17/bg37/dffffdg48/dg53/dg10/dg29/dg47/dd",
  "g29/dffffdg17/ddg184/dg17/dg29/ddg29/dg23/dg328/9g42/dffffdg11/bg23/9g18/dffffdg29/9g1",
  "7/bg71/9g17/dg329/dg23/dg59/dg170/"]

/-- Packed bitset 7 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask7 : Nat := sunMask% [
  "g154/dg125/dg377/dg53/dg27/bg23/bg29/bg953/bfffffffdg39/bfffffbg61/dg171/bg23/bg17/bff",
  "fffbg263/bg17/bg125/bg13/dfffbg19/dg23/dg65/dg53/dg53/dg89/dg23/dfffffdg23/dg233/dg53/",
  "dg353/dg17/dg35/dg23/dg727/"]

/-- Packed bitset 8 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask8 : Nat := sunMask% [
  "g147/bffffff5fffffffffbbg11/95fffffffffbf7g27/bd7fffff5g40/bffffffdffff9dffffdg161/bff",
  "ffbfffffbbg16/bbg22/bffffffdfffffdffffbffffffbg22/bg18/dg18/dffbff7ff9fffffffbfffff55f",
  "fffffffbfbfffff7fffffbg15/df5fffff77ffffffff9fbg15/9ff5ffdf15g14/dfddffffdfff9f3dfffff",
  "dffffffffb33fffffffffbfbdffffffffb33fffffffff9fbdffffffffd77fffd3f5fffffffff3ffff9fbg1",
  "5/9bfdffffffffbfbfff9ffdffffbdffff7fff9fbdfffff7g14/dffdfffff5g10/bfffffffffbfbg17/b7f",
  "ffff7g29/5ffffbg15/9g11/bfbg11/37ffbf7fffffbfffbfbfffffffffbg11/bfbg17/77ffff77fffffff",
  "fbg35/bfffffffbg18/7fff7f7fff33ffffbbffff377ffffffffb3ffffff7g15/bfbffff7g16/bfbg23/37",
  "g14/bbbg11/bffffff7g10/9fffffbfffff97g22/bg17/bffffff7g40/bg17/dfffff3g23/bfffbf3g17/7",
  "g17/3g11/7g11/bg15/bfffffffbfffbfbfffbg186/bfdfff7fdg11/7g11/dfffffffff7g13/dfff7g23/7",
  "fdfffff5g17/dfffffdffff1dg16/7fffffddg40/3fffff55g16/bg23/3g24/7g20/bbffff9bg17/3g10/9",
  "g11/b3g17/3ffff9g17/97ffffd3ffffbg11/bg157/7g17/3fffbbg17/777g10/bg17/77ffff7ffffbffff",
  "bfbg15/bffffff377ffbfbfffbfffffbbffffff7fffffdg17/dffffbddg15/bffffffdfffffddfffffffff",
  "bfffffffdffffdffffbg25/dfffbg13/dfffbg10/dg19/7g11/15g10/37ffdg19/3g11/55ffdg23/dff7ff",
  "df15g14/dffdffffddffdfddg14/dfffffffdfffffdg21/dg25/ddg26/dffdg17/dffdfddg154/7g17/5g1",
  "1/55g10/77ffdf5fffdg25/55ffffffffdg20/5ffff5dg14/dffdffff77ffff5g10/77ffff77g10/75g10/",
  "77g11/dg16/75g10/7g30/7g17/dg162/5g22/9dg22/bg16/775ffff57ffffffffbfbg22/715ffbg11/bff",
  "dffffdg17/bfffffffffbf9fffbg13/bg21/bfbfffffbg39/df9fffffbfffbfffffbf9fffffdg15/bf77ff",
  "ffffffbfffffff7g17/7g23/7fffff7fffffffffbg17/bff7ffff77ffffffffbfffffbfffffff7fffff7ff",
  "ffff7fffffffff77fffffbg15/bbf7g27/73g10/7g22/b3f7ffffffffbg19/77g11/dfff7f7fff7g11/7f5",
  "fffffffff7f7g11/dfffffffff7g17/7g25/5g23/dg17/7fffff7g17/5g23/dg17/7fffff5g35/7g23/5f"]

/-- Packed bitset 9 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask9 : Nat := sunMask% [
  "g154/dfffffffffbg12/dg48/dg47/dffffddg171/bffffffbg40/bg24/bg77/bg17/bg11/bg35/bg42/dg",
  "10/bffffffdfffffffffbbg11/bg11/bg11/bg18/dg16/bg18/dg10/bffffffdg16/bg24/dg28/bg54/dg3",
  "22/bg53/bg89/bg23/bfffffbg89/bg192/dg53/dg53/dg83/dg16/bg118/bg240/bg35/bg35/bg29/bg10",
  "/bg12/dg17/dffffffdg28/dg10/bg12/dg48/dfffbg145/dg10/dg77/ddg29/dg17/dffffddg172/dg11/",
  "dg17/dg30/dg29/dg23/dg328/9g23/bg18/dffffdg11/bg42/dg52/bg77/bg11/dg306/dg101/dg23/dg8",
  "9/dg59/df"]

/-- Packed bitset 10 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask10 : Nat := sunMask% [
  "g147/bffffffdfffffffffbbg11/9g40/bdg47/bffffffdffffbdg171/bffffffbg40/bg17/bg67/dffbff",
  "fffdfffffffbfffffddg10/bg27/dfdg15/bfbg15/9g23/dffdffffffff9ffdg15/bg13/dg20/dg17/dffd",
  "g14/9g17/9bfdffffffffbg23/bfbg41/bfffffffffbfbg17/bg232/bbg10/bg34/bfbg21/bfbg40/bbg11",
  "/bg23/bg95/bg336/dfffffdg107/dg29/dg47/dg92/bg29/dg35/9g17/9g203/bg31/bg33/bfbg15/bg11",
  "/bfbg23/dg17/dffffffdg22/dg16/bg17/bg43/dfffbg43/dg112/ddg50/dg74/dfffffdg172/dg11/ddg",
  "16/dfffdg77/dffdg10/dg29/dg23/dg17/dg245/ddg22/bg18/dg16/bg42/dg164/bg77/bg17/bg109/bg",
  "33/bbg10/bg32/dg23/dg101/dg149/df"]

/-- Packed bitset 11 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask11 : Nat := sunMask% [
  "g147/bg16/bbg11/9g40/bg48/bffffffdffffddffffdg161/bffffbfffffbbg17/bg22/bg17/bg48/dg35",
  "/bfffffdg11/bg11/bg35/bg18/dg22/ddffffdfffffbdg15/bbg52/bfdg16/bg16/bfdg10/bg328/bbfff",
  "fbg42/bg23/bg40/bg12/bg23/bfffff9g89/bg17/dg318/dg83/dg23/dfffffdffff9dg22/ddg40/bffff",
  "ffdg412/bg35/bg29/bg23/dg17/dffffffdg22/dg16/bg17/bg25/dg17/dg149/dg10/ddg22/dfffffdg9",
  "6/dffffddg172/dg29/dg60/dg23/dg328/9g23/bg18/dg16/bg42/dg405/bg145/dg23/dg149/df"]

/-- Packed bitset 12 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask12 : Nat := sunMask% [
  "g154/dfffffffffbg12/dg10/bg37/dg47/dffffddffffdg166/bffffffbg16/bbg22/bg12/dffffbg29/b",
  "g18/dg35/bfffffdg11/bg11/bg35/bg23/9g17/ddffffdfffffbg16/bbg11/bg10/bg12/bg35/bg29/bg4",
  "55/bg17/9fffffbg29/bg83/dg318/dg29/dg23/dg53/dg76/bffffffdg40/bg46/bg23/bg23/bg17/bg29",
  "/bg192/bg35/bg28/bffffffbg22/bg17/bg12/dg17/dfffffddg15/bg12/ddfffffffffbg12/dffffbg29",
  "/bg13/dfffbg42/dg48/dg53/dg10/ddg28/dg47/ddg29/dg17/dffffddg172/dg11/dg17/dg30/dg29/df",
  "fffdg18/dg328/9g42/dffffdg11/bg23/9g18/dffffdg29/9g17/bg23/bg47/9fffffbg11/dg179/bg16/",
  "bg65/bg43/dg47/dg53/dg89/dg23/dg59/df"]

/-- Packed bitset 13 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask13 : Nat := sunMask% [
  "g12/7g29/7fff7f7g11/7fff7f7g15/7f7fff7g37/7g20/bffff3f5fffffffff19ffff9fdffff95fffffff",
  "3f3b7fffffffbfdfdf5f1f5f5fdfffff9f7fffdf5f9f5b7g10/bg20/9ff9df5fffdfff9ddffff95ffdffdf",
  "7f7fdffffffffd7ffffddfdfffdddg20/dddff5f5fff5fdfdfdd5fdffffffffd5fdfdfddg15/dfdg14/5df",
  "fdf7ddfffdffddfffffffdfffff9f9bffbf9fffff9bg14/bfbbffdfffff9fdfffdf9fff9f9bffbfffffffd",
  "dff9f9bg22/9dffffffffbffbffffffffbffdff9f9ffffff9dfdfffff7fff7ffdfffffffbdf5ff95ffffff",
  "ffbfbfffffffffbfbff5dffff59fbffd9fffffffd5f7fff5fd9f9g15/9fd5ffdf95g13/7dfd5fd9f9dff9f",
  "bff5fbfffffffffbf3bfffddfff1b9bg20/bbfbfffb1fffffffff993fffdfffff3fffffbbfbfffbfbfffff",
  "ffff95fffffffff9dfbff99ffff7f1ffffb3bfff9ffff1fff7g14/bffff1bff7g20/bffff19ff7fffffffb",
  "fff7fdfff7g29/7fffffff99ffff19ffff39ffffb9g149/bfbffffffff3f3f7fbf3bffffbbff7fff7fffff",
  "ff3b3g21/bbfbffbb7f7fffff7fbfff7fbbfbg22/7f7fffffffbffffffb3g12/bff3f3f7f3f1dffbf59fff",
  "fbbff7fff7fffffff3f3bffffffffbff9dg13/bfffffffdd7f3f1f5fffddg17/ddg10/ddfffffffbf9fdfb",
  "f99dg290/bg11/b7f5fbf1fffffbfdf1bbfdfffffff3bg10/bbg10/1b9f5fff9fdfdfffdf5f5f5fffdffff",
  "bg12/5fdfffff5fffffffbfffff3bff5f9bffdffff9ffffffff5ff9fffffbffffdfdg37/5f9bdfdf5f5fff",
  "fd5fdf9bdfdfdffffffbg10/9dffff7f7fdfbddfdg11/5f595fffffff9fffff1f3fffff9ffff99fff7g13/",
  "7fff7ddfff99ffff391g15/dfdfffbf3ffff9dg16/91fffff7fff9bbfff5fffff7d5g156/bffffff7fffff",
  "ffbffbg21/b3b7fffffffbffbg18/7fffffff3f3bfffbfbg15/bbfffff7f7ffbffffbbffff3b3f7ffffb7f",
  "fffdff9fbfdf9f9ddfffddffff9fdg13/bfbfffffdfff9fdfdfbf9fdfbfbfffffffffdfdddfbfbfffbg19/",
  "9fdfffffffdffdffdfffdfffbg10/bffdf3fffff5ffddffffdffffffdf1ff95ffffffffbfbff5ffdffffff",
  "ff3bff7f1ffb5fffffffdffddf9ffbdg20/bfd7ffffb5f9bffff5fffdf7fffdffffffffdfddg14/d5ffffd",
  "dfff5fdd5fffffff7f7f7f5ddfffdddfffddffdf5fdf5fffffffdfdd5f5g24/d5ddffdfd5fdffddf5dffdf",
  "7d5d5fdddfdg160/d5ffffdg11/d5fffffff7fff7f5ffdffdfffffdg20/d5f7fff7fdg20/d5ffffddfdffd",
  "dfffffff7fffdg13/5fff5f5f5fffff5g11/dfdfffffffff7f7fdfdfffdfdfdf7fff7fdfdf5fff5f5fdfdf",
  "ff5fff5g27/7f7fdfffdf5fffdf7f5f5g10/9ffbg19/dbff1fd9ffffffffbf7bff5fddffbffbff1f5fff9f",
  "dbffbfffffdfffff1fdbffdfddfffffbg10/ddfffff9ff9fffff5fffff3f5g15/7fbf5g14/bbffffb9ddff",
  "fffff7f3f7ffffffffddffffb9fdffffffffd5f5fffdd7f7d9f5ffffdg15/b7f7fff7d5ff9fddf7fffff79",
  "3fdff93dffffffff9fffff9ff9ffbdf9fffffbffbbfbg11/bffffffffddfdff9ffffffbfbfffbffffdg30/",
  "dfdfffdf9ff9df9ff9dffffbbfdff9bfdffffffffbfbfff7f3f7fffffffffbfff7g23/bfffff3f3fffffff",
  "ffbfff7fffffff3f3f7g21/3fffff7f7fffffff3fffff3fff7f3fbf7fffffff3fbf7f3b3b7fbf3ffffffbf",
  "fbfbbffffffff3bbf7f7g11/3fbf7ffffffffb7fffffff7f7f7f7ffffffffbfbfffffffffb3f7fffff7fbb",
  "bfffffffff3fff7f3b3f7fffffff5fffdfff7f5ffffdffffffffdfdd5fffffff7f7f7ffffdffdfdddf5fdf",
  "5g13/dfdfff5f5f5fdffdg17/d5fff5d5fdfffdfffffff7f5d5ffffffffdffffffff7f1d5f5ffdfffffddf",
  "df1fdf5g13/ddffff9fffdfffffffbfffff9d5f5fffdf5f5d5f5g20/d5f5ffd5f7f9dffdf5dffdfffffff5",
  "dff5f"]

/-- Packed bitset 14 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask14 : Nat := sunMask% [
  "g152/7f5g23/7fffffff3f3f7g13/7f3g13/7fffff7f9f7g33/bfffff7fffffffffdfffff5g187/bfbffff",
  "fffff9fffffffbfff9fbg15/9fbg33/bg17/bfbfffffffffdg65/dfffffffffdfffffffdg27/dg17/dg13/",
  "dg47/bfffffffbfffffffff9fbfffffffffbg41/bg13/bfffffffff7fff7g23/7g25/3g11/bfff7fffff7g",
  "29/7g25/bg161/7f7f7g17/7fffffff3f3g21/bfffffbfff7g41/7fffffffbg27/7g23/7g19/bg17/bffff",
  "fffff7fbg53/bg321/dfffbfffffffff3g11/bg11/1fbfffffffffdfffffdf7g31/5fffffffbfffffffffd",
  "fbg71/5fbfffdf7f5fffff5fdfbfffdg19/bfffff7f7fffbg15/7fff5fffffffdfffff7g31/7fffffffff9",
  "fffff7f3g15/dfffffbf3g23/7fffff7fffbg211/7f7fffffffbg21/7fffffffbfbg29/7f7fffffffbffff",
  "fff3f7fffff7g29/dg15/bfffffffffbfffdfbfbfffbg17/bfbg25/dg21/bg21/7g15/dfffff7g25/bffff",
  "f1fff7fffffffdfffdf9g27/7fffff7fffffff7fffffffffdg49/7f7f7f7g17/5fff7fffffffdfff5g27/7",
  "fdfffff5fffffff7fffffff7f5g167/7g17/7fffffff7fff7f5fffffdg27/5fffffffdg21/5fffffdg17/d",
  "g19/7f7g29/7fffdfffffdfffdfffffffdfffffff7fffffffffdg41/7fffffffffdg51/7fff5g11/7g17/d",
  "g11/dg35/7g93/5fffff7g29/7fffff5g17/dg13/dg47/dfffffbg17/dg41/bg17/bg17/7fff7g43/3g23/",
  "bg33/7fffffff3fffffffff7f3g47/3fbf7f7g11/3g13/7g11/7g23/3f7fffff7g19/3fbf7fffffff5ffff",
  "fff7g27/7f7g15/7g23/df7fffdg63/7fffff7g17/7g13/dfffff9fffdfffffffbfffffdfff7fffff5fdg3",
  "3/7fbg21/5f"]

/-- Packed bitset 15 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask15 : Nat := sunMask% [
  "g147/bg16/bg12/9dfffffffbfbg15/dfbfdfdfffffffbg48/bffdfffdg10/ddg160/bffbfbffffffbg14/",
  "bfbbg14/dfbfff9fbg54/bg14/dg17/7fff7ffdfffffffbdffffd5ffffffffbfbg14/dfffff59fbfffdg16",
  "/d9f9g15/9ff5g25/dffdfff9fbg14/bf3g41/bg10/d3g16/bfbg29/bff99g17/9g32/7g25/5g15/7g223/",
  "7f7f7fbf3fffffbbffffff7fffffff3f3g21/bffbffff7g18/bg32/bg20/bffffffff7ffffffffdfffffbf",
  "fffff7g58/dg47/dg318/dfffffdg31/5fff7g39/7fdg25/dfffdffff9ffffffff7ffbg12/dg37/5ffbg20",
  "/dg35/dg29/7g12/dg34/7g30/9g17/9g10/bfffffdg179/bg25/7f7g29/7g14/bfbg15/bg11/bffffbbg1",
  "9/dg17/dg20/bfbg17/bfdfbfbg21/bg21/dg17/dg14/bg31/d5g34/b7g50/bffffffffdg322/dg12/7fff",
  "ffff7fff7f7g11/dg29/dg21/5g43/7g35/dg11/7fffffdg59/7g192/bffdg29/dg11/5g16/dg15/bg11/b",
  "g182/7g43/7g65/3g11/7g17/7bfbffff7g21/bbbfff7g11/7fbf7fffffffff7g34/b7g27/7fff7g15/7f7",
  "ffffdg11/d5fffffffff7f7g13/dfff5g47/5g65/5g13/dg27/7g43/bg17/5fff5f"]

/-- Packed bitset 16 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask16 : Nat := sunMask% [
  "g42/7fffff7g11/7g65/7g51/dg25/dfbg11/9g51/dfffdg11/dffdffdg27/dfdg31/5fdg21/dfdg16/dg1",
  "6/ddffdg11/dg49/dg11/df9fffdfbg41/bg29/9g31/dfdfffdffffffffbg22/d9ffffd9g16/d9g17/dffd",
  "g26/bfffff9g23/dg46/d9g17/bfffffbg28/d9g12/bffffdg28/dbff7g25/5fff7g47/7ffffffffbffff5",
  "9g194/7fffffff7f7g191/dg367/dfdfffdg31/5fdg41/dfdg29/dg29/dg37/5fdg21/dfdg17/dfffff7ff",
  "fffffffdg13/dg337/7g63/bg83/dg11/9g47/9fdg13/dfffdg14/bg26/dfdfffdg13/5g17/5fff7g38/bf",
  "f7ffffffffbffff5fffdg335/5fffffff7fff7g13/dg29/dg21/5g65/dg11/7fdg11/7fff7fdfff7g55/5g",
  "43/dfffdfdg11/7fff5g11/5f5fffffdg21/dfdg17/dg15/5g48/b9fdfffffff7g19/9g10/ddfdg32/bfff",
  "fff7ffffbg17/9bg207/7g77/7fff7g14/bg18/bg10/bffff7g24/bg23/bg14/7g25/7bbf7g33/dg11/7g1",
  "5/dfdg82/dg23/dffdfdfff5g13/dg66/dg23/dffdf"]

/-- Packed bitset 17 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask17 : Nat := sunMask% [
  "g154/dg131/dg151/dg41/dg17/dg83/dg21/dg38/9ffffd9ffffffffdfffffffd9g41/dffdg13/5fbg16/",
  "dg36/5fffffffffd9ffffdg12/bg17/9g10/ddfffff9ffffff1g15/7fff7g23/7g25/7g15/7fffff7g29/7",
  "g13/7g173/7f3f7g17/7fffffffff7g31/7fffff7g69/7fffff7g71/7fffffdg41/dfffffdg304/b7g13/d",
  "fffbfffffffff7bg22/5bg18/7fffffdg40/bffdg81/5f5fffff5fffbfffffdg17/bfffff7fffffbg17/5f",
  "5fffffffdg18/dg24/dg11/dg15/dg12/ddg16/dg10/dg13/dg196/b7f7g29/7fffffffff3ffffbg18/bff",
  "fff7g10/bfffffb3f7g15/bfdg51/dg17/dfdfffbg23/bfdg43/7g15/dg14/bg16/7fff7f5fff7fffffffd",
  "g30/bff7ffffffffbffff7fffffffffdg311/7g17/7fffffff7fff7g35/5fffffffdg21/5g23/dg13/dfff",
  "df7g31/7f7fdg11/7fff7fdfff7g49/dfffff7fffffffffdg39/dg11/7g15/7g29/dfdg27/dfffff7g23/7",
  "fff5g20/bg44/5fffff7g26/bg11/9g11/dffdg211/7f7g23/3g23/bfffff7fffffffff7fffffffff7f7fb",
  "g153/dfffffff7g17/dg29/dg15/dfdfffff7fffdg29/dg33/7fffff7g17/7g13/dg23/dfff5g35/5fffff",
  "ffdfffff7g15/5f"]

/-- Packed bitset 18 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask18 : Nat := sunMask% [
  "g144/cffffff77f5ffffffff77f7ffffffff7ff7fffffffe7ff7fffffffdfffdff77g10/7ff5fffff7fcfe",
  "g15/dg12/77f7fcfffffff6fffffffdfffff5g151/dfffdfbg29/bfffffdfffdf9g11/9fffdf9fffdfffff",
  "df9fffff9g11/dg17/bg15/dfbg11/dffffffbg10/dfffdg25/dbg11/bffdfdbffdfffffdfdfffdfdg45/d",
  "fffffff9bffffdfbfffffffffbfbg10/bg22/9bfffffbbfffffffff9bbfffffffff9fffffbbg10/9bbg15/",
  "dffffffbffffffbfffffffff9fffffffff7fffffffbfffef9g33/efffffefffffffbfff6fdfff7fffffeg2",
  "3/7g11/eg163/abg10/ab7f7fbfafff9fffffffff7ffffffffbaf7g19/8bffff9bff5fffffffafefdfab6g",
  "10/bffdfff7f5fffef7fcfeg10/bg10/afffffafffffbfffffefffffeg17/ag11/ag17/afffffefffffaff",
  "fffeg11/bg35/bg155/efafffab3fffefafeffffffffb3g21/abefefffffffb3bfffafffffffeg10/77g11",
  "/bffff7g10/efffeff36ffff3g10/93g11/b3f7fbf3f7fcfffdfff3fffffffffabef6fdfffdfabefefffff",
  "ff833fff8fbfcfdfffffdfffdf8f6g16/7ffeff7ff7fffefeffffffffbffdfbg12/76f7fffbg43/cffffff",
  "ff76fffffff4fffff5fffafcff36g13/dfff7f6ff76f6ffbbffffbg12/7f5fffffff9fffffaffffff72fff",
  "8bfffff77g11/efffdfffff8bfffff33ffff32fffffffffcfffffafaffff36g16/76fffff7ffffbaffffbe",
  "g159/a7g16/afbf6fefffeg13/e3af7fffffffbffffff33fffefffefe7ff6fefefffafafeffbg10/bfffff",
  "ffefeff76f6ffffffff36ffff73f7fff7f7fa3ffffaf2f5fef7f7ff77fffbbffdff77f7fffffffffbfffff",
  "ffffabffcfff2f6fafffffe7ff6fffffdfafag19/dffffffff76f6feffffff76ffffbbfeffffffff7ffefb",
  "fffdfffff7fffffff9fffcg14/3ff6fffffffbbffeff3ff6f97ff5fffffffdfff5f9fffcg13/dffffff7ff",
  "7ff7ff7fbbffeff7fffff7ffcg26/73ffffbfffff33g10/7ff7fffffffbbfffffbffffb37f5g11/5fffffd",
  "fbg11/bbbfdff77fdfffff7fbfbffff77ffff33f7g155/efefffdfffff7g14/7ff7fffffffefff6fdfffff",
  "cfffffffffeg17/5fffffffd7g20/4ff7g11/7fffff7ff5fffffffcfffffcfefffefffffe77g11/7g10/7f",
  "fffdfffffcfffffff6fffc7g16/cfeg28/7ffffcfffffff7g21/af2fffffffffefafff8fffffff3fffffff",
  "ffbfbg21/8f2fffafbfffcfffffffefffcfefffffffff9fbfffff6fffffffffcfffffffeg25/5g14/bffef",
  "fbg23/bffcffbffeffffffff7ff4fffff7fffffeffbg11/bfffff7ff4fffff6ffbffeffbffffffffcg13/9",
  "g11/bfffff9g17/bg11/9ffffffbfffffbffffdbffffdfffffbg17/9g17/9ffffffbfffffbg10/e7ffeg19",
  "/bbffeg14/7ff6fffffdfag11/efffcg13/afffcff3g11/bffdg11/7ffffffff3fffff3ff5fbffffff7ffe",
  "fafefffebffffaf2f6faffffff33f7fffffffabaf6fffffffefefeg13/e3ffffefefffffeffff3g10/bbbf",
  "fff7ff7fffff6ffffffff37fffffffffbf3f7fffffffcfefffff7fffefffffcg31/efffff7g15/dfffffdf",
  "efffcfefffffffffdfffffff6fffff6fffdfeg21/e7ffffffff7fef7f7fffff7f9ffffff77f7g13/dfffdf",
  "8fffdfffffffafefffd7ff5fefff5fcfefdg20/77f5ff76f7f9ffffff77g13/5f"]

/-- Packed bitset 19 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask19 : Nat := sunMask% [
  "g154/dg109/eg15/dg199/dfffffdg17/dg17/dg59/dg17/dfffdg43/dfffffffffdg53/dg13/dg11/bfbg",
  "33/dg17/9g29/9fbg15/dg47/9g47/bg51/eg313/efffffbfffffeg59/eg11/eg47/bg311/bfbfffdfffdg",
  "13/afefefffffffefefefffffffcfffff8fbfdfdg11/8g31/efeg11/dg15/eg107/efffffbg41/eg23/eff",
  "fdfffffcg23/cg227/afffeg21/ag21/eg11/efeg21/bg13/eg37/dg13/bg19/bg13/dg23/dg23/dg27/bg",
  "19/dg13/9fffdg17/eg11/efffffefdg15/dg19/dg33/cg89/dg23/dg229/dfffffdg27/dg53/dg19/efff",
  "ffeg29/dfffffcg11/eg53/cg29/efeg11/eg45/efffffefffffeg11/efeg27/eg81/cfffffeg11/dg59/c",
  "g13/dg11/bfffffbg17/bg11/dg47/9g17/9g27/eg19/bg81/dg41/efefefffefffffafafefbg17/afafeg",
  "11/eg43/bfbg33/bfbfffffffffcfefffffffffefffffdg31/eg33/cfefffffffffdg17/dfeg165/"]

/-- Packed bitset 20 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask20 : Nat := sunMask% [
  "g154/dg73/dg35/dg15/dfffffdg199/dg11/dg23/dg59/dg17/dfffdg43/dfffffffffdfdg51/dg13/dg4",
  "7/9g17/9fbfffffffffbg49/bg33/9g47/bg401/bg11/bg29/bg53/bg317/dfffdg13/bg11/bg11/9fbfff",
  "ffffffdfffffdfffff9g45/dfbg63/dg17/dfffffdfffbg35/bg19/dg25/bg29/9fffffffbg15/dfffffbg",
  "247/bfffffffffbfffffffbg21/bfbg67/dg13/bfffdg15/bfffffffffbfffdfffbfffbg15/dfbfbg47/bg",
  "33/9fffdg37/9g11/dfffdf9g51/dg89/dg29/dg223/dfffffdg27/dfffffffdg21/dg23/dg13/dg41/dff",
  "fffdg11/dg17/dg35/dg89/dg11/dg11/dg29/dg99/dg59/dg13/dg17/bg29/dg23/dg41/9g47/bg59/bg5",
  "3/bg29/bg17/bfbg93/bfbfffffffffdg77/dfffffdg29/dg167/"]

/-- Packed bitset 21 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask21 : Nat := sunMask% [
  "g438/dg41/dg17/dg17/dg65/dg21/dg41/dfdbffdfffffdfdfffdfdg45/dg13/dfbg22/bg29/bg10/dbg1",
  "0/dffffffbg28/dffffffbffffffbfffffffffdfffffffff7g65/7fffff7g219/7g57/dg19/7g27/dg455/",
  "dg12/b3f7g11/dfffbg10/bg22/dbffffffbfdfffffffdfffdfff7g40/bffdg15/7f7fffbg61/5fffff5ff",
  "fbfdffb7g23/7ffffbbg17/7f5fffffffdg71/dg252/bbf7g29/7fffffffffbg29/7g10/bffffff3f7ffff",
  "f7fffffffffbfdg33/bg37/dfffbg46/bbg25/7g11/dg14/bg17/bff7fffff5fffffffdfffffdfffdg47/d",
  "g77/dg11/dfffffdg215/7g17/7g11/7g35/5fffffffdg45/5fffffffdg47/dg17/dg17/dg35/dg55/bg11",
  "/bg29/bg100/bg44/5fffff7g44/bffffffffdg197/7fffffdg17/dg17/dg47/5g165/7g63/dfffffdffff",
  "fdg25/7fffdg33/7fff7g19/7g13/dfffdg19/dfff5fffffffdfffdg27/7fffdg21/5f"]

/-- Packed bitset 22 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask22 : Nat := sunMask% [
  "g152/7f7g23/7fffffffefff7g15/7g13/7fffff7fefeg31/7fefffffffeg165/dfffdfbg29/bfffffdfff",
  "ffdg11/dfffff9fffdfffffdf9fffff9g29/bg17/bg11/dg17/dfffdg41/dfdfffdfffffdfdfffdg47/dg1",
  "3/dg47/dg17/9g11/9fffffbg29/dg23/dfffffffff7g13/dg51/6g47/eg175/eg11/dg19/eg27/dg17/ef",
  "6g27/cfeg21/bfffffafffffbg29/ag35/efffffafffffeg47/bg161/bg59/bg71/dg13/3f7fffffffdfff",
  "dg13/afefefdfffdg13/cfffff8fbfcg13/cf7g29/efeg11/dfbg13/6fffffbg61/7fffff7fffbfffff6g2",
  "9/bg17/7f7g49/dfffffdg23/cg49/eg159/bg43/af7g19/efffefffff6fefefffafag31/6fffffffffeff",
  "fff7f7fff7f7fbfffffef6f5fef7f7fffffffbfffffffff7fffffffffbg13/dfff6fefefffffffff6fffff",
  "dfbfbg31/6fffffffffefffffbfeg23/7fffffff9fffdg17/6g23/5fffffffdg39/7g17/cg77/5g11/5fff",
  "ffffbg27/7fbfbg11/bg157/efefffffffff7g25/efff7g89/5g217/efffffefffffeg11/efeg27/efffff",
  "ffeg73/dfffffeg11/cg11/eg29/eg17/cg155/eg19/bg21/6g37/afffcg29/7g17/dg165/7fffffffffdg",
  "53/dfffffdfffffcfeg27/dg167/"]

/-- Packed bitset 23 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask23 : Nat := sunMask% [
  "3fff3bg12/3bfff33bfff3bbffbb3bff333bffff7ffff7fbfff33fffb33bff33g12/3bff33bbfff3fbff3b",
  "3bff33fbff33ffffffbbff3f3bff33ffffff3bffb319911fffffff5dd557fbb3f3ffffff19f1131b9f3339",
  "b11ffddff7f9df939f911f1d91f3f99933ffffff99dbbb99d1f3f99f13199113f9bf13ffffff3bfb331ff5",
  "97ffffff79911339959fffffff1995f71995f719b517f995971f9f3f39b51ffddffff9ddd73fb7b719973f",
  "999d1fffffff1d97179bdff7f99f171995175d9717ffffffbbbfbf19f517ffffff999d9f7d55f7ffffff1f",
  "11331d11f39dfbbbfdf9bb1f5f3f3d313f7d55f7fd59f31f153f9d9573dd1fb3ffffff1d13f7fffffffd5f",
  "771d11335d33b3ffffffff3b337ff733ffffff1f1133g12/593113593ff35f31135931135b7ff379391f5d",
  "75f7fb79935f311359b3f3d93d3fffffff793b13d9f1fbf93ff35f311359331ffffffffb3bf359f553ffff",
  "ff593113191313ffffff1913131d13f39933135df7571b1f73393fff5d57fff9db931f9b1319f3fb991b1b",
  "ffffff5f135399d3f3ff9f13195313d91f13ffffff7b3bbb99ff9fffffffff1393199137ffffff1911333b",
  "33f31b31331931331b1f37fffdff5df5f7f959f31f11335dd5f79f1933g12/9951f3ff1f339d5133dfdbbb",
  "ffffff7fff779fffbfffffffbb333319f913ffffff1df11ff9f1f319f11319ff1b3bff3339f11ffffffffb",
  "fd931ff11399f9fbddfd57ffffff19f31399f5f3f9ff1f99f117g12/3fff3319f553ffffff3ff1133b3333",
  "ffffff3b33733f33f33b3f377b37333b7f333b3f3ffffffffb7bb33ff3bf3bf333bb7fb3ffffffff7f77bb",
  "7bfffb3f77bf3333g12/7f7f773bff33ffffff3b33335d1133ffffff59153379f1f35933335911335b1f3b",
  "79313f5d5ff7ffffff7f3333f9f9bfd919b3ffffff591733d951f3ffffff595333d9fbbbffffff7b7b7359",
  "f533ffffff593133g144/1f11f7ffffff1f1fd31f11f31fb1131f53131f1f33ffffffdfddffffd99b3f333",
  "31f91b39f999bffffff1fff939f51f3ff5f571f113f7ff31bffffff3f3b333ff733ffffff1f11133b3337f",
  "fffff99b99f9df9ff1931171bf1171b1f3739f19ffffffff95997ff3337199f3fdd5d57ffffff199357fff",
  "ffff99f173b33375d575fffffff3f3b3719f517ffffff9911971ff153ffffff3ff1533ffbf35ff5531ff15",
  "31fff73ffffff5ffdf7fffddf1ff1531ff1f3g12/9ffbdbdfffffffff531ff153dff3f3ffffffbffb731ff",
  "573ffffff9ff9fb199ff3ffffff1f9ffb999ffb19fff3fffffffb9ff7fffffffddffffdfff31f9ff3fffff",
  "f9fdff7ffffff199ff399dff3f99ff3199ff3799ff3ffffff3ffff319fff7ffffff199ffb5f557g13/5d55",
  "ff5d75f75d55775f5f77fd757f5d55f7fd5df77f777f5dd577ddddf7ffffff5f5777dfd5f7fd5ff75d5577",
  "5d5777ffffff7f7f777df577ffffffddddff7f77f7ffffffbb33333b33f37b3333bb33333b3f337b333f7f",
  "77f7fbfbb33f3bf3ffffffbb3b37ffffff3b3733bf73f3fb3ff73b3f33fbbbbbffffff3bfb333bf733ffff",
  "ffbf33f39f999bffffffdff99b9f99fb9ff99b9f9dff9f9ffbbfbbbfdfddffffdf9b9f999b9f99bbg12/9f",
  "bb9b9ff9fbff9f9b9f9d9bdf9b9bffffffbfbbbb9ffddbg12/1b1f37ffffff19171719f3f31937f3191713",
  "fb9fbbffffff5d57f7fffbbb3ff33719f333991b33ffffff19131ffffffff91f13991317791317ffffff3b",
  "3b3319f713ffffff19531f791113g12/7f5ff3dbb9fbd9f1135b1f33f9711f5d75f7f95f935f1117599933",
  "d91913ffffff591317d951f3f99f9b591553591313ffffff7f7f775ff557ffffff591f13ffdf57ffffffff",
  "5557ff75f7ff7557ff5f57ff5f7fff755fff55ffff5dd7ff5557fff777ff5d57ffffffffdfdfff55f7ff5f",
  "57ff5557ff77f7g11/7fff557ffffffff55f77ff77fffffffdfd55f5dd5ff5df55f7ff77fffff7f7dfd5f7",
  "ff7fffddfdf5fd5ffffffffdffd7fffffff7dd75ffff7fffddf5f5dd55f5dd75fffffff7fff7g13/5df55f",
  "9df113ffffff1bf31f19f1f399fb9b19f1131bff3739f13f5ff7f7fffddf3ff11b19f133d9f913ffffff19",
  "f313g10/53fdfd57g12/7bfb3319f513ffffff9ff9fb395f37g18/7b7f3719ff37fb5f37397f3f5d5ff7ff",
  "5ff71f5f3719df37b9ffb7ffffff195f37995ff7fb5ff73b7f3f5d5f37ffffffff7f7719ff37ffffff197f",
  "f7191113ffffff991313ffffff19311b99999b9f9fbb39311f5f55f7f95b9b1f111b199133dd5f57ffffff",
  "191713d951f3f9ff1319191b591313ffffffbbbbfb3bf733fffffff91113g157/9f51f3bf7f399fdbb5df5",
  "5f1bff33fffffffdf5f7fbffb31ffd131ff53399fd13fffffffdf71399f5f3f9ff1399ff5359ff13ffffff",
  "3bffb319fd13ffffff1ff5535d5557ffffff19f11f1f13f7ffffff1f3b17ffffff3b3f1f5d55f7f95b971f",
  "111719913fbb7bf7ffffff1913179f51f7f99f9fdf5557591317ffffff3b3f37g12/1b1137g12/99115f99",
  "11ff99311ff9111f9b9fbfb9311fddf5fff9d99f9f911f9ff13f991f1fffffffdd575fbb73fff91fffdddd",
  "dffd575fffffffbbbfbg19/5dd557ffffff99f99b1991f319bf931991133f9f3379b11f5dfff7fbf9931f9",
  "193ffffffbbbb33ffffff19931b99f9fbf99f1319951f7fb3bfffffff3bbb7359f513ffffff19f113"]

/-- Packed bitset 24 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask24 : Nat := sunMask% [
  "3bff33g12/3bfff33bfff3bbffbb3bff333bffff7ffff7fbfff33fff333bff33g12/3bff33bbfff3fbff33",
  "3bff337bff33ffffff3bff3f3bff33ffffff3bff3319911fffffff5dd557fbb3f3ffffff19f1131b9f3339",
  "b11ffddff7f9df931f911f1991f3f99933ffffff999bbb99d1f3f99f13199113f99f13ffffff3bfb331ff5",
  "13ffffff19911319951fffffff1995f71995f719b517f995171f9f3739b51ffddffff9dd973fb73719973f",
  "999d1fffffff19971799dff7f99f17199517599717ffffffbbbfbf19f517ffffff999d9f5d55f7ffffff1f",
  "11331d11f39df9bbfdf9bb1f1f3f3d313f5d55f7fd59b31f113f1d91339d1f33ffffff1d13f3fffffffd5f",
  "771d11335d1333ffffffff3b333ff733ffffff1d1133g12/593113593ff35f31135931135b3ff379311f5d",
  "75f7f979935f311359b3f3d9393fffffff593313d971f3f93ff35f311359331ffffffffb3bf359f513ffff",
  "ff593113191313ffffff1913131913f31933135df7571b1f33393fff5d57f7f95b931f131319f3f3991b13",
  "ffffff1f13139953f3f91f13191313591f13ffffff3b3b3399ff9bffffffff1313191133ffffff1911333b",
  "33f31931331911331b1f33fffdff5df5f7f959f31f11335dd5779f1933g12/9951f3ff1f33191133df9bbb",
  "ffffff7f7f779fffbfffffff3b333319f113ffffff19f11ff9f1f319f11319ff133bff3339f11ffffffff9",
  "f9931ff11399f9fbddfd57ffffff19f31399f1f3f9ff1f19f113g12/3fff3319f513ffffff1ff1133b3333",
  "ffffff3b33333f33f33b3f333b33333b3f333b3f3ffffffffb7bb33ff33f3bf333bb3f33ffffff7f7777bb",
  "73fffb3f333f3333g12/7f7f773bf733ffffff3b3333591133ffffff59113359f1f35931335911335b1f33",
  "79313f5d5ff7ffffff7f3333f9f9bfd91933ffffff591333d951f3ffffff591333d9fbbbffffff7b3b3359",
  "f533ffffff591133g144/1f11f3ffffff1f1f131f11f31f31131f11131f1f33ffffffdfddffffd99b3f333",
  "31f91339f999bffffff1ff3139f51f3ff5f571f113f5ff313ffffff3f3b333ff733ffffff1f11133b3337f",
  "fffff99999f99f9ff19311719f1171b1f3739f11ffffffff95997ff3337199f37dd5d57ffffff191317fff",
  "ffff91f173b33375d575fffffff3b3b3719f517ffffff1911171ff153ffffff1ff1533ff3f31ff1531ff15",
  "31fff73ffffff5ff5f7fffdd71ff1531ff173g12/9ffbdbdfffffffff531ff1535ff3f3ffffff3ffb731ff",
  "573ffffff9ff9fb199ff3ffffff1f9ff3999ffb19bff3fffffffb9ff3ffffffdddffff9fff31f9ff3fffff",
  "f9f9ff3ffffff199ff399dff3f99ff3199ff3599ff3ffffff3bbff319fff3ffffff199ff35d557g13/5d55",
  "f75d75775d55775f5f777d757f5d55f7fd5df77f777f5dd577dd5df7ffffff5d5777df55f7fd5f775d5577",
  "5d5777ffffff7f7f775df577ffffffddddff7f77f7ffffff3b33333b33f33b33333b33333b3f333b333f7f",
  "77f7fbfbb33f33f3ffffffbb3b33ffffff3b3333bf73f3fb3ff33b3f33fbbbbbffffff3bfb333bf733ffff",
  "ff3b33f39f999bffffff9ff99b9f99fb9fb99b9f99ff9f9ffbbfbbbfdfddffffdf9b9f999b9f99bbg12/9f",
  "9b9b9fd9fbff9f9b9f999bdf9b9bffffffbfbbbb9ffd9bg12/191f33ffffff19131319f3f31933f3191313",
  "fb9fbbffffff5d57f7fbfbbb3ff33319f333991b33ffffff19131ffffffff91f13191313591313ffffff3b",
  "3b3319f713ffffff19131f591113g12/5f1ff3d9b9fb59f1135b1f33f9311f5d55f7f95f935f1113599133",
  "d91913ffffff591313d951f3f99f9b591113591313ffffff7f7f775ff557ffffff591f13ff5f57ffffffff",
  "5557ff55f7ff7557ff5f57ff5f77ff755fff55f7ff5dd7ff5557ffd777ff5d57ffffffffdfdfff55f7ff5f",
  "57ff5557ff77f7g11/7fff557ffffffff55f77ff77fffffff5dd55f5dd5ff5df55f7ff77fffff7f7df55f7",
  "ff7fffddfdf5fd5ffffffffdffd7fffffff5dd75ffff7fffddf5f5dd55f5dd75fffffff7fff7g13/5dd55f",
  "19f113ffffff19f11f19f1f399f99b19f1131bff3339f13f5df5f7fffddf1ff11319f13399f913ffffff19",
  "f313g10/13fdf557g12/3bfb3319f513ffffff9ff9fb195f37g18/3b7f3719ff37fb5f37397f3f5d5ff7ff",
  "5ff71f5f3719df3799ff37ffffff195f37995ff7f95ff73b7f3f595f37ffffffff7f7719ff37ffffff195f",
  "f7191113ffffff191113ffffff19311399999b9b9fbb39311f5d55f7f959931f1113199133dd5f57ffffff",
  "1913139951f3f9ff13191113591313ffffffbbbbbb3bf733fffffff91113g157/9f51f3bf7f399fdbb5df5",
  "571bff33fffffffdf5f7fbffb31ff5131ff53399fd13fffffff9f71399f5f3f9ff1319ff1359ff13ffffff",
  "3bff3319f513ffffff1ff5135d5557ffffff19f11f1f11f7ffffff1f1117ffffff393f1f5d55f7f95b971f",
  "1117199137bb3bf7ffffff1913179f51f7f99f9f5d5557591317ffffff3b3f37g12/191137g12/99111f99",
  "11ff99311ff9111f9b9fbfb9311fddf5fff9599f9f111f9ff13f991f1fffffffdd575fbb73fff91fffdddd",
  "dfdd575fffffffbbbfbg19/5dd557ffffff99f99b1991f319bf131991131f9f3339b11f5ddff7f9f9931f9",
  "113ffffffbbbb33ffffff19931399d9fbf99f131991137bb33fffffff3bbb3319f513ffffff19f113"]

/-- Packed bitset 25 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask25 : Nat := sunMask% [
  "g146/bbg16/bbffffffff9ff9dfbfff7fbffbffffdg15/dfddffff997fffffffdfdg23/bf5fffffffbffbf",
  "f9ffddg11/5fffb7g16/b7g10/d5ffdf9g17/ddffffffffdf977fffbf7fffffffdd9fffdg17/dff77fffff",
  "ffffbfffddf5ffffffffdffffffdfdg14/dd9ffffdfbffffffff9fdfffbffbfffdfdfffddfffffffff9dbd",
  "fffd9fffffffffdd9g21/ddbg12/bg14/dfdg16/bff7ffbffffffff7fffff7g41/7g32/bff7g32/93bdg11",
  "/7fff13ffdf7f7fdfffdfdfdf7fbg12/ddfffffffff9dfffffd7f5fffffffff5ffffffbg14/d99fdffffff",
  "ffbfbffbg13/dfdff9fbg20/9fff7fffffffdfff7g14/9fbg17/b7g31/dffbg33/bfbg12/7ff9f1fffffb5",
  "f9bffdfffff7fbffbg20/dffdfffdfd5ffffffffdffff9ffdg33/df5g30/7fff33ffbf3ffffb377fbg29/b",
  "bff7fff7g18/bg32/bg20/bg20/dffbfffff97g40/dffffffffdg38/bg14/dg295/3g15/dfffffdf7f5fdf",
  "ffdg21/dfffffffffdfdf7g13/dfdg21/df5fdfffffffffbfffdg11/dfdfdffff7dg19/dff55fffffffdff",
  "f7g25/dff5g20/dg17/dffbg14/dff5g15/dg23/dg29/dg28/d9g23/9g10/bfffff9g19/ddg14/ddfdfffd",
  "75ffdf557fffdg16/dg10/dfd57fffddg10/dg22/df77g14/df5fffffffffddfffff77fffffffffbff7fff",
  "ffffff7f7fbbf37fbfff7g16/bg17/b7g13/bffbg15/bfbffffffffbbfbffbg19/dfdg13/dfddff9fffdff",
  "fffffbfdfffbfffffffddffffdfffffffff9fddg20/9ffdg14/dfffdfffffffbffffffffddg14/bdg16/9g",
  "12/dfdfffdg10/dg35/9dg34/bffffffffdffffffffddfdfffdddg15/dffffffdfffffddg20/ddg11/ddg1",
  "6/dg42/ddfffffffffdfffffdfdg11/7g21/dg11/d5ffffddg28/dffffffdg35/ddg16/7g14/dfd5ffddf5",
  "5ffff77fffff7g10/7fffddg28/ddg21/ddd75g29/7ffdf1fffffffffbfffffbf3g11/5g11/bg11/dfffff",
  "fffb9f5fffdf9ffffffffddg35/bfbffbff5g16/7g23/7g11/7g71/7g65/99dg10/bffffd5ffffdbg10/91",
  "ffff5fdfffffffff5ffffff9g16/1fdg10/bfffff7g171/bff7g19/bfff7g10/7fffbg10/bff77g38/bff7",
  "ffffffffbffffbg15/7ffff7fffffffffbffffff77ffffffffbffbg40/7bg10/7g22/b3fffffffffbbbg19",
  "/7g14/bffffd91fffff7ffffb1f5fdfbfffffffffddfffff9dfffffffffdg17/dd5g25/5g32/df5g14/d9f",
  "5ffddffdf9bf55fbfff7ffffffffdfffffbg20/7fffffffdfffffdffdg27/bg16/ddff5f"]

/-- Packed bitset 26 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask26 : Nat := sunMask% [
  "g165/bg11/9dg40/dg47/bfffffddg16/7g17/7g11/dg23/dg27/dg41/dfdg17/dg16/bffffffbg23/dg34",
  "/bg70/bff7g17/7g74/bff7g32/97fdg11/7fff37ffff7f7fffffdg20/dg53/bbg10/bg20/dff9g26/7g47",
  "/7g70/bg17/7fffffb7g16/bg30/7g52/7g30/7fff33ffff3fffff3f7g39/7g18/bg53/bg23/bfffff97g8",
  "8/bg310/7g23/7f5fffffdg107/dffff7dg22/55g100/5g69/dg53/bg37/dg15/dfffffff5ffff7dg41/dg",
  "51/df5g16/77g12/7fffffffff7f7ffffbg23/bg18/7g16/bg15/bg11/bfbg48/dg22/dg78/dg47/dg14/d",
  "g35/dg61/ddg22/dfffffddg95/dg17/dg11/7g34/5g77/ddg34/5g12/7g16/7fffdg86/7g322/ddg22/bg",
  "16/7fdg16/bg35/7g174/7g92/bff7g34/7g16/77g52/7bg33/b3g10/bg20/7g21/7fffff7fffffff5g51/",
  "7g201/"]

/-- Packed bitset 27 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask27 : Nat := sunMask% [
  "g165/bg11/bdg40/9g47/bfffffddg15/bg17/b7g11/dg51/dbg25/7fffffffffbg24/dg23/bg23/dg22/b",
  "g11/bg36/bg33/bg20/7g77/7g32/9bfdg11/7fff37ffff7f7g80/bbg34/9g145/bg17/1fffffb5g16/bg8",
  "3/5g34/33ffff3fffffff7g58/bg53/bg23/bfffff97g40/dg47/bg342/dg107/dfffffdg22/55g100/5g1",
  "5/dg83/bg23/bg37/dg15/dfffffff5g47/dg35/7g15/df5fffffffffdg20/7fffffffff7f7ffffb7g40/b",
  "g17/bg213/dg14/dg112/dg23/dfffffdg95/dg18/dg46/5g77/ddg34/7g12/7g16/7g33/dg56/7ffdg71/",
  "dg11/dg35/bg199/dg11/bfffff5g34/7ffffffbg16/bg12/bfffff7g174/7g95/7g29/7g22/7g88/3g11/",
  "bg34/bfffffd7fffff7g58/d7g201/"]

/-- Packed bitset 28 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask28 : Nat := sunMask% [
  "g147/bg26/dff9dfffffffbffbffffdg15/dfddffffd9ffffffffdg38/bfffffddg11/dfffb7g16/bg11/d",
  "dg32/df9g15/dd9fffdg20/77fffffffffbg15/dg32/bffffffffdfdg12/dg14/9fbdffff9fffffffffdf9",
  "g36/bg14/dfdg22/bffffffff7fffff7g77/7g32/93fdg11/7fff1fffff7f7fdfffdfdfffffbg43/5g58/b",
  "g26/7g142/bdf9g11/bffbg20/dg23/9ffdg66/7fff3fffff3fffffff7g31/bg26/bg77/bg47/dg47/bg31",
  "0/7g15/dg11/dfffdg31/dfdg15/dfdg51/dfdfdffff7dg22/55g37/dffdg20/dg38/5g160/ddg14/ddfff",
  "ffff5g10/dg29/dfffffddg10/dg24/7g15/df5fffffffffddfffff77g12/7g11/7fbffbg56/bffbg86/bf",
  "ffffbg23/bg23/bg29/bg42/9g14/dg14/dg35/bg35/bffffffffdg159/dfdg33/dg11/ddg34/dffffffdg",
  "35/ddg31/dfdg13/7g16/7g33/ddg24/7g33/df9fffffffffbfffffbg13/dg11/bg21/9fdfffdf9fffffff",
  "fddg35/bg198/9bg11/bffffd5g16/99ffffdg11/dffffff9g16/7g12/bfffff7g174/7g125/7ffff7ffff",
  "fffffbg16/bffbg75/b3fffffffffbbbg39/df7fffff7fffffdf5fdg11/ddg34/dd5g201/"]

/-- Packed bitset 29 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask29 : Nat := sunMask% [
  "g147/bg16/bg12/9dfffff7g28/dffffbf7g46/bfffffddg11/5ffff7g17/7g11/5g35/7g15/dg26/7g14/",
  "df5g34/bffffffbg23/dg16/bdg16/bg36/bg36/7ffbg14/7g74/bff7g32/97bdg11/7fff37ffff7f7ffff",
  "fdfffff7g32/d7f5g16/bg15/9bfdg10/bg21/9g26/7g47/7g68/bg17/bfffffffbg17/bg114/7fff37fff",
  "f3ffffff77g39/7g18/bg53/bg23/bfffff97g88/bg310/7g31/dg35/7g39/7fdg29/dffff7dg22/55g40/",
  "5g59/5g123/9g37/dg15/dfffffff5fffff5g36/7g41/7g14/df5fffffffffdffffff77g12/7fffffffff7",
  "f7ffffbffffff7g35/7g16/bg71/dffffffdg22/dg60/dg17/dg14/bg17/9g14/dg14/dg35/dg35/bg25/d",
  "dg22/dfffffddg34/dg60/dg17/dg11/7g34/dg77/ddg34/5g11/77fffff7g10/7g33/dg61/7g17/7g11/7",
  "g95/7g209/5g22/7g18/bg16/7g12/bfffff7g174/7g130/7g16/77g11/bg40/7g11/7g22/b3g10/bbg41/",
  "7fffff7fffffff5g51/7g58/dg17/9g14/5g14/dg26/7g62/dff5f"]

/-- Packed bitset 30 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask30 : Nat := sunMask% [
  "g165/bffffffff9fffdfffffffbff9ffffdg11/dddf9fd9ffffd9ffffffffdffbffbff9g29/bffffffdg26",
  "/dffffffb7g10/ddfffffffffdbdg20/dfbg15/dd9f7g21/b7g10/bg15/dg17/bfff7g10/bg10/5ffffffd",
  "ffff57g10/dfffbf9dffff9g11/9bg22/3g11/bbg16/df7g14/bfffffbffffff7fffffff7g15/7g34/bbf7",
  "g21/3f7fffffffffbg33/ddff5ffd97ffffffffdfffffdfdffffdbffffd57g12/7g21/575ffff7g15/bbg1",
  "0/bg34/dfff7g32/dg12/5fffdddfffffdg67/7g22/3fffff35f9fffffbfffffbff9g17/d5fdg20/3fffff",
  "dg26/bffffffffdg12/5g17/7fffbfffff3fffffff7fff7g47/7f7ffffbg76/7fffdf9f7g27/7f7fffffff",
  "ffdg63/dg165/dffffbfffff9dfffffffdg38/9dg11/dffff9g29/bg18/dg19/dg11/dg53/dfd77g40/7ff",
  "ffffffdfdg30/57g35/7fdffdg17/bg41/5g176/ddfffffd75g10/dg10/dfdg10/7fffdfdfffffddg10/dg",
  "23/777g14/df5fffffffffdg16/bfff7g10/37fbffb7g15/77g23/bg10/777fbff3g86/bfffffbg23/bg23",
  "/bg29/bg42/9fffffd3fffffbfdg39/bg10/b3fdg32/bfffffdffdg11/dg21/dfffffbdffdg31/ddffd99d",
  "fffb9dfffffffff9bg42/dffffffffdfdg41/dffffffdffffd5g10/dddg10/dg10/dffffff5g35/ddg25/d",
  "fffdfdfd7fffff55fffff7g10/dfffff7g23/dfffffffffdd77ffff7g17/7g51/bf3ffffffffbffbffffff",
  "fffdf9g17/dffd9fdfff9f9ffffffffd9f3g33/bg48/7f7fffff7fff7g11/7g35/7f7g21/7f7g63/99g10/",
  "bbffffddg10/ddffff9dffffdg11/dffffffbg16/bg12/bg180/7g34/7g12/7fbg20/77ffff7g18/7g29/7",
  "g21/d7ffffffffbffbdfffffffffbffffff5g10/5ddfbfbbg16/9bdfbff1g16/37ffffffffbfbg33/dbffd",
  "fd9dfffff7fffffffffdfdg10/dg16/dffffff9dfffffffffdd5f5g67/ddffdfd99ffffdffdf9f9d5fbfbf",
  "fffdfdfffdg13/dg20/df97fffffdg16/bg11/bffffdfddg13/"]

/-- Packed bitset 31 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask31 : Nat := sunMask% [
  "g174/9fffdfffffffbff9g23/dfffff9ffffffffdg38/bffffffdg26/dfffffff7g11/dfffffffffdfdg20",
  "/dg17/ddbg23/b7g10/bg15/dg32/bg10/7g29/bfffffbg11/bg36/bg54/7g77/7g44/dff5ffff7fffffff",
  "fdg12/dg65/bbg49/7g50/dg97/7fffff35f9g11/bff9g20/dg26/dg35/dg40/3fffffff7g58/bg84/7g41",
  "5/dg11/dg53/dg86/57g37/dffdg59/5g176/ddfffffff5g38/dffffffffdg34/77g15/df5fffffffffdg2",
  "0/7g11/7fbffb7g15/77g23/bg10/7fffbffbg213/dffffffbfffffbfdg50/bbg34/bffffffffdg40/dg41",
  "/dg15/dg43/dg65/5g23/dg53/ddg31/dff7fffff57fffff7g16/7g135/dg22/d9fffffdg10/ddg35/bg48",
  "/7f7fffff7fff7g11/7g59/7f7g63/b9g11/bfffffdg17/dg23/bg16/bg12/bg180/7g95/7g29/7g22/7ff",
  "ffffffbg55/bfffbg19/3fffffffffbfbg34/bffdfdfffffff7fffffffffdg12/dg16/dg17/dd7g201/"]

/-- Packed bitset 32 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask32 : Nat := sunMask% [
  "g194/dg17/ddffffd9ffffffffdffbg69/dg29/dfdg38/dd9g23/bg11/bg15/dg43/5g29/9fffff9g11/9g",
  "23/3g29/dg160/dffffffdg22/dffffff77g34/d7g21/bbg10/bg90/dfffffdg96/3ffffffffbg29/dg20/",
  "3fffffdg26/bffffffffdg40/3g11/7g420/dffffffffdg56/dg68/dg65/dg44/7g41/5g38/dffdg17/bg4",
  "1/5g184/75g10/dg27/dfdfffffddg10/dg23/7g18/5fffffffffdg54/77g23/bg10/77ffbg223/3g58/b3",
  "g34/bg42/dfffffbg58/9bg51/dfdg53/dg35/dg69/dfffffdffffffff5g23/7g23/dg10/d7g23/7g98/db",
  "g16/dbg35/bg48/7g11/7g11/7g35/7g23/7g408/7g76/dg65/9bfffffdg16/37g70/dg10/dg238/"]

/-- Packed bitset 33 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask33 : Nat := sunMask% [
  "g194/dg15/9fddffffd9g14/bg66/dg29/dg94/dg43/dg29/9fffff9g35/3g29/dg29/7g83/3g53/dg172/",
  "dg18/dfffffdg96/3ffffffffbfffffbg23/dg26/dg76/3g66/bg76/7g288/bg47/bg17/bg68/dg152/5g1",
  "01/5g176/ddfffffdf5g10/dg10/dfdg14/dfdfffffddg53/5fffffffffdg190/bg23/bg23/bg79/bg137/",
  "dfffffbg39/d99g69/dfdg41/dg11/ddg23/dg17/dg35/dg26/dfffffdfdffffff5g47/dg35/7g98/dbfff",
  "ffbfbg94/7g83/7g77/bfffffdg42/bg16/bg341/dg23/bg137/dg10/dg23/ddg105/bfbg71/bg33/"]

/-- Packed bitset 34 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask34 : Nat := sunMask% [
  "g174/9fffdg15/dg11/dddfdfddffffd9g14/bff9g29/bg33/dffffffbg11/ddfffffffffdbg21/dfbg41/",
  "b7g10/bg15/dg32/bg10/5g23/dfffbf9dffff9g35/3g12/bg16/df7g35/7g77/7g43/ddffdfff9fffffff",
  "ffdfffffdg123/7g154/bdf9g11/bg20/ddfdg26/dg26/bg39/7fffffffff3fffffff7g58/bg114/7g385/",
  "dg11/dg107/dg32/57g35/7fdffdg59/5g176/ddfffffdf5g10/dg27/dfdfffffddg35/77g16/5ffffffff",
  "fdg20/7g11/7fbffbg17/7g38/bffbg86/bfffffbg23/bg23/bg29/bg42/9ffffffbfffffbfdg86/bfffff",
  "fffdg195/dg11/ddg10/dddg10/dg17/dg35/ddg25/dfffdfdfdffffff55fffff7g16/7g23/dg35/7g51/b",
  "g13/bfffffffffdg19/dffd9fdfffdf9g45/bg48/7f7fffff7fff7g11/7g59/7g65/99g10/bfffffddg10/",
  "ddffff9dffffdg18/bg29/bg180/7g49/bg75/7g21/dg12/bg10/bg65/3g11/bg33/dfffdg19/dfdg10/dg",
  "238/"]

/-- Packed bitset 35 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask35 : Nat := sunMask% [
  "bg18/bg16/bbffffbg23/bg23/bg18/bg10/bbfffffbg11/bffffbffbffffffffdg23/bbg11/ddg11/d9ff",
  "9fddfff9d9g14/bfd9g15/bg13/bg22/b7fffffffff9fffffbbffffdb7ffffffffdf9ffffdbffffdg18/bg",
  "23/dg17/bg10/bbg15/dg25/dffffffbg10/dfffbfbfffff5dg10/5fffbf9dffff9g35/33g10/bbg14/bfd",
  "7g28/7g40/bbffffbbg35/3g10/bbffffbg12/bfffd91fffffffffddffffff9ffffdg24/77g20/d99g16/d",
  "dg29/bffffbg19/7fffffffffdg35/dg12/5dffffddffffdg17/ddg47/7ffbg18/9fffffff3fffffffffbf",
  "fffbg20/5ffddfdg20/bffdg26/bffffff9g10/bff3ffbffbffffffffbg13/3g36/3ffbffbffbg20/bg44/",
  "bff3ffff1fffffffffdg13/7fffffffffdg25/3g11/bg17/dg47/bg210/bffbffbffbffbg17/bg44/bffbf",
  "fff7g15/dg47/dfdfffdg37/7g27/dffffffff5g23/5g35/3ff9ff9g50/bffffffff5ffffffffbffbg146/",
  "dfddg14/ddfffffff5g10/dffffdfffffdd5g11/7ffffdfffdfddg16/dg18/7g17/5ffffffffddffffff7f",
  "ffffffffbg23/bg53/bg89/bfffffbg23/bffbg20/bffbg17/bffffffffbffbg20/bf3fffffffff9fffffd",
  "9ffffffbg22/dg16/99ffff9g36/bbfffffffffbbbffff9g17/99g17/dfffffbg10/bbg11/7g11/5ffff99",
  "ffff99g17/dg47/dfffffdg35/dg11/5dg10/75g10/ddg17/dg16/77g17/dg10/dffffff7ffffffffdffff",
  "fdfdffffdf5g23/7g20/dffdg35/7g29/7fffff1ffffffffbffffffbfffffffbffffffffdg14/7g11/1ff9",
  "bf9ffdbf9g45/bfffffffdg11/bffbbg35/bffffbfffffff7g21/bg37/7g59/bbg10/9fffffbfffffdg11/",
  "bbffff9bffffdg17/dbg28/bbg191/dg23/dg11/dffdffdffdffdg53/dffffffff9ffffffdd7g16/dg28/d",
  "f7g15/bbbfffbfbg16/dg16/b33fffffffffbg34/dg14/bffffffffdbdg10/df5g10/d1ffffffffb9dg15/",
  "bffbg26/bbg23/dd5ffffffff99ffffd99ffffdbfffffffffbfbffffdbffffdg12/b9g26/bdf9g16/b7g10",
  "/bbg20/"]

/-- Packed bitset 36 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask36 : Nat := sunMask% [
  "g19/bg16/bg29/bg23/bg29/bbg72/dg11/ddff9fddffffd9g14/bff9g29/bg33/dffffffbg23/bg23/bg4",
  "1/bg11/bg15/dg32/bg10/dfffbfbg17/dfffbf9dffff9g35/3g11/bbg16/d7g69/bg53/bg34/ddffffff9",
  "ffffdg281/9fffffffbg14/bg20/dffdg26/dg26/bffffffdg42/3g66/bg47/7g28/7g35/7g387/dg47/df",
  "dg69/dg32/5g38/dffdg59/5g176/ddfffffff5g10/dg29/dfffdfddg53/5fffffffffdg40/bg53/bg89/b",
  "fffffbg23/bg23/bg29/bg42/9ffffffbg22/dg71/bfffffdg198/dg11/ddg11/dg10/ddg17/dg35/dg26/",
  "dfffffdfdffffff5g23/7g20/dffdg65/7g21/bfffffffbg35/dff9bf9ffdff9g45/bfffffffdg64/7g59/",
  "7g77/bfffffdg17/9bffffdg18/bg29/bg328/dg30/7g58/3g45/dg23/dfdg10/dg106/ddfffffbbffffdg",
  "10/bfffffffbffffdg41/dfdg16/bg11/bg21/"]

/-- Packed bitset 37 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask37 : Nat := sunMask% [
  "g19/bg16/bg29/bg23/bg103/dg15/9fddffffd9g14/bg66/dg35/dg132/dfffbfbfffffdg15/bf9fffff9",
  "g35/3g59/7g40/bg42/3g53/9g286/9fffffff3fffffffffbffffbg23/dg60/dg42/3g66/bg76/7g333/bf",
  "fbg17/bg68/dg53/dg98/5g101/5g176/ddfffffff5g21/dfdg20/dfddg53/5g104/bg95/bg23/bffbg20/",
  "bffbg69/bffffffbg40/bg96/dfffffbg10/bbg28/99ffffb9g107/dg11/ddg22/ddg53/dg26/dfffffdfd",
  "g90/7g51/bfffffffbg38/dbfbffdbfbg178/7g348/dg23/dg14/dffdffdffdg53/dg34/dg47/bbg86/dg2",
  "3/dbdg10/dg22/bddg88/bg16/bfbg71/bg33/"]

/-- Packed bitset 38 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask38 : Nat := sunMask% [
  "g19/bg22/bg23/bg23/bg18/bg17/bg11/bg16/dg36/ddg15/9fddffffd9g14/bfdg16/bg47/dg11/dg23/",
  "dg42/dg101/dg17/dfffffdg95/7g83/3g29/bg310/9fffffff3g38/ddg59/9g10/bg31/bg66/bg190/bg2",
  "16/bffbffbg17/bg44/bg23/dg91/7g60/5g38/bffbg59/5ffffffffbg167/ddfffffff5g21/dfdg20/dfd",
  "dg16/dg36/5g104/bg95/bg23/bffbg20/bffbg214/dfffffbg41/9fffff9g17/dg101/ddg22/ddg53/dg2",
  "6/dfffffdfdffffdg46/dg90/bfffffffbg38/dff9ffdbf9g53/dg56/bg416/dg23/dg14/dffdffdffdg53",
  "/dffffffffbg25/dg48/bg22/dg63/dg36/dg23/ddg88/bffffffbg63/bffbg16/bg33/"]

/-- Packed bitset 39 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask39 : Nat := sunMask% [
  "bg18/bg22/bg23/bg23/bg36/bg19/bg46/dg11/ddff9fddffffd9g14/bfdg54/7fffffffffdg35/dg42/d",
  "g45/dg32/bg34/dfffbf9dffffdg63/bfdg70/bfffffbg53/bg18/7g71/9g213/bg18/9fffffff3g14/bg2",
  "3/ddfdg20/bg36/9g10/bffffffffbg22/3g42/bg23/bg52/9fffffffffdg49/7g29/dg47/bg293/7g15/d",
  "g47/dfdg41/7g27/dffffffffdg23/5g35/3ff9ff9g59/5ffffffffbg149/dfddg14/ddfffffff5g23/7g1",
  "1/7ffffffffdfddg16/dg36/5ffffffffddg190/bg23/bg23/bg53/bg11/9fffffddg29/dg16/9dffffbg5",
  "4/dg162/dg47/5dg10/75g10/ddg53/dg10/dffffff7ffffffffdfffffdfdffffdg25/7g20/dg74/1g15/b",
  "fffffffbg35/bffdff9ffdbf9g53/dg14/bbg40/bg29/bg497/bg25/dg30/7g15/bfbfffbfbg16/dg63/dg",
  "36/dfdg10/d5fffffffffddg81/d9fffffbfffffdbg22/dg41/dg18/bg33/"]

/-- Packed bitset 40 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask40 : Nat := sunMask% [
  "3g17/3bg10/bfffffbfff3f3bffff7g17/3bff3g19/bffffffbff3g19/bbffff3bffbg11/bfbf9bdg15/bg",
  "12/9dfffffffbfbbffffdg11/9f9f9f9fffff99bg13/9fd9ffffff9g22/bff9ffd9g10/99f7d979fffffff",
  "d9fdff3bb7g10/d5df3fff3f7bb77ffdg16/5f9f3g19/dfdffff9ff1fffffff7g11/bbbffff9f79fffffff",
  "9ffd9g13/dffbff9f9ffffffbfffff9ffffffffbfbbfffffdg10/9fff9f9fffffbg35/bbg10/bbg14/9fdg",
  "18/bbf7bfffffffb3f7ff37f7ffffffbfbff7ff7g14/7bfbfffbffbg16/bfffbg10/7bfb3ffffffffbfbg1",
  "4/7ffb3f1937ffffffffddffff3f37fffd7fff5ff7ff3g35/993g15/bg29/7f3fffbbg12/b7ff19ffbg13/",
  "3bffffffff3f1fff7g29/3g11/3g23/7g11/bfffffff7fff7f9fffbfffffffbfffbf99fd9fffffffdffd9f",
  "f9fffffdf99f9fffdfffffbfbbfbg17/99f9dg22/9dfdfff9ff9g19/bfffffd9g10/bfffbf3f33g11/bff3",
  "f37ffff3f3f7ff77fffffff3f3g21/3ffb3fbf7fbg13/bffbg26/7f7f7f3fffbfffffff3fb33f7d9fbffff",
  "fffd9fdfff9ffffff733fffffff7f7fbg21/333ff9fbffd999bg13/ddd9g15/9fbbfffffff7ffb7g14/9b9",
  "bg289/7f7fffffffffdfffdfdg11/5fffdg31/5fdf7g29/7fffffff7f5f5fffffff7f7f7fdfffdfffffffd",
  "fdfdf5ff1dg13/7ffffffff55fffffdfffff7g22/77f5ffbg20/dg20/bg12/7f5ff5ffffffffdffdg146/5",
  "fddg14/dddffffff5ffdfddffff7f7fff777f7f77g10/77ffffdf7fddddg21/dg11/dff7fffffffff7f7f7",
  "df5ffffffffddddff7f77g11/bbf3fb7ffff777fbfbbff3f7f3fff777f7g27/7g13/bg19/bbbg13/bfffbg",
  "13/bfbbg11/bbg13/bfffffbfffffbfbg17/bbbfbfbbg20/bffbg16/bbbg31/1bffbfffffffdfffff19f7f",
  "ffff7ff1ff7dfffffbfffffff5df7g12/bf19fbbfbffbbg23/dfffffff7bfb9fffffffbbfbff5df7dg159/",
  "dfdg22/55fffff7fffff7fffffffffddg10/d55fffff7fffddg16/ddffffff5g28/ddfffffffffddfffff7",
  "ffffffffdffddf5dd7fffdf55ffff77fffff7f7fff7f7ff7g10/d5g33/dff5fffffff7ddfffffffff7fff7",
  "g20/df19ffffffffbfbff3bf7fffffbbffff55f7ffffffbf37f5g14/91f9dfbbfd9f95g43/7bfb7f1ffd9g",
  "10/9ffb9ffbg25/9fff7fff7f3f3b7fff5d7g11/7f3f79ff3fb9ffbg13/9ffffffbg10/7d7f3fffffffff7",
  "f7f59g10/19g30/b33fff9bdfffffbffb33ffff55g10/9d9ff99b3ffd5f5g15/d9fffdff1ffffffffb7bbf",
  "fffffffbfbfffff7bffffffff9911g161/bg11/bf7ff77f3fff3g10/7g12/bf7fff7fbfff3g23/3fffffff",
  "7g17/3fffbfffffff3ff77f7f77fffffffffbfbff7ff7ffffffffbfbbffffffffbbbfff7ff7g10/b37ffff",
  "fffbb7bg14/bffffffbg10/7b3fffffffff3b3g15/3bb77g13/ddffdfdff7ffff777fffd55fffffffff777",
  "fddfdg10/d55g32/dg46/7dd5ffffffffddfd9f5997fffdbf9f1f955fffffff7bb77f5dg40/ddfdfffdff5",
  "fffffff7fbfbfffffff3bbf7ffbffbfffffff19ff1f"]

/-- Packed bitset 41 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask41 : Nat := sunMask% [
  "g147/bg16/bg12/9dfffffffbfbbg16/9fdfdfdfffff9g48/bff9ffddg10/ddffff7g17/7g10/d5g32/dfd",
  "g21/dg36/df7ffffffffdffdg17/bffbf9ffffffbg14/bfbbfffffdg10/9fff9fbg41/bg12/bg14/dfdg22",
  "/bffffffff7fffff7g74/bff7g32/97g15/bf37ffffffffdfffffbg36/d7g51/bbg13/7fff9g26/7fbfff7",
  "g41/7g213/73g14/bf37ffff3ffffff77fffffffbfbg21/bffbffff7g18/bg32/bg14/7g29/b7g64/dg29/",
  "bg17/dg292/7g27/dfffdg31/dfdf7g39/5fdg25/dfdfdffff1dg22/55g37/dffbg20/dg20/bg14/dff5g1",
  "60/ddg15/dfffffff5ffdfddffff7f7g21/7fffffdf7fffdg37/7g14/df5fffffffffdddffff77g22/777f",
  "bffbffbf7f7g35/7g13/bg20/bg14/bg53/bfffffbg23/bg23/bg54/bg17/9g14/dg14/dg71/bfffffdffd",
  "g304/7g16/d7g11/77fffff7g69/dg36/7g17/7g11/7g14/dg17/dg253/9bdfffffffffbbffffd5g10/9fd",
  "fffffffff5f5g16/9g16/7bg11/bfffff7g10/dg181/7g16/7g74/bg14/77fff77fffffffffbfbfffff7ff",
  "ffffffbfbbffffffffbbbffffff7g22/7g34/b3fffffffffbbbg18/77g22/7ffff77ffffd55g16/dg93/df",
  "5g15/9f7fffdffdf9ff55ffffffffbfffffdg40/ddfdg27/bg16/ddff5f"]

/-- Packed bitset 42 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask42 : Nat := sunMask% [
  "g147/bg29/9dg15/dg11/df9fdfdfffffd9bg13/bff9g29/bffffffbg11/dfffb7bg15/bg11/d5g10/bg21",
  "/dfbf3g51/bffffdf7bfffffffdg23/df9ffffffbg14/bfbffffffdg10/dfff9f9fffffbg35/bg12/bg14/",
  "dfdg22/bffffffff3fffff7g109/d93g22/dffffdg42/dg16/bg36/bg44/7fffff7g113/bg11/bff9fffff",
  "ffb9f9fffdfffffffbg20/d9fddg25/dg33/9g18/bbg16/bfffff3fbffff77g31/bfff3fffffbg16/bg36/",
  "bg10/7ffffffbg23/bg35/3g369/7g15/dg11/dfffdg31/dfdf7g67/dfffdfdff7dg22/55fffffdg29/7fd",
  "ffbg59/5g158/dfddg14/ddfffffff5g40/df7fffddg51/df5fffffffffddfffff77g23/77fbffbffbf7g5",
  "1/bg83/bfffffbfffffbg23/bg23/bg57/bg14/9g14/dg14/dg26/bg44/bfffffdffdg159/dfdg45/ddg10",
  "/dddfffffffffddg17/dg35/ddg16/7g14/dfdffffdf55ffff77g16/7g93/df1bffffffffbfffffbg13/7g",
  "29/9bf9dfbbffdf9g45/bfffffffdbg47/7fff7g11/7g19/7g39/7g65/9g11/bfffff55g10/9dffff9bfff",
  "fdg18/9g16/7g12/bfffff7g174/bg47/bg65/bg16/7fffffffffbg19/bg10/bffffff7g23/bg33/b3g10/",
  "bbg39/dfffffff7fffffdf5g13/ddg95/df5g14/d9fffffdff9f9ff55g14/dg41/dfdg27/bg22/"]

/-- Packed bitset 43 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask43 : Nat := sunMask% [
  "bg18/bg22/bg23/bfffbg19/bfffffffffbg19/bbfffffbffbg11/bfbf9bdg28/9dg15/dg11/9f9f9f9fff",
  "ffd9bg13/bfd9g29/bffffffbg10/99ffff7fffffffffdg18/d5dg31/dg25/dffffdffdg26/df7dfffffff",
  "dffddg19/9f9g12/9g17/dg10/dfff9f9g41/bbg10/bbg14/9fdg31/7fffff7ffffffffbg23/bfffffbffb",
  "g44/bg20/bf993g10/dg11/dffffdg41/99bg15/bg31/bffffbg304/bf73g11/bffbfffffff7f7g13/bf7g",
  "21/bffbbfbfffbg16/bg36/bfffffffbff3bfff9g23/777g33/7f7fffffffffbbg16/dg47/bbg292/7g13/",
  "dg13/dfffdg31/dfdg41/5g19/dfffffffdfffdfdff5g23/55fffffdg29/7fdffbg59/5ffffffffdffdg14",
  "6/dffdg14/dddffffff5ffdfddg12/7ffff7g16/dfffddddg21/dg11/dg19/5ffffffffddddg30/7g117/b",
  "g27/bg11/bg19/bfbfbfbg21/bg53/bg17/9dg14/dg13/ddg14/bf9dffbfbfffbg43/bffffffdffdg161/d",
  "g45/ddg10/dfdfffffffffddg17/dffffffdg28/dg10/dffffff7g11/ddffffffffdf57ffff77g11/7g50/",
  "dff5ffffffffddg34/df3fffffffffbfbffbbg13/77g13/dg15/3f9dfbbfd9fbg45/bffffffffbg10/bffb",
  "bg28/bg11/bb7g19/bfffffffbfffbg99/9fdfffffffff7fffff57g10/bf9fff9fbfffdfdg15/dfffffff1",
  "g28/7bfffffffff9f1g161/bg47/bg65/bfffffffbg18/bfbg16/bbfffffffffbfffffff7g21/bfbg33/b3",
  "g10/bbg17/b7g15/dffdg15/d5g10/7f7fddfdg10/df5g32/dg47/dd5fffffffffdfdffd9fffffdffff9f9",
  "5fffffffffbfffffdg41/dfdg16/bg10/bbg21/"]

/-- Packed bitset 44 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask44 : Nat := sunMask% [
  "g42/3fffff7g17/3bg22/bg36/bg18/9bg16/bg12/9dg27/9fdfdfdg21/9ff9g29/bg17/9dffdf7dg13/7g",
  "13/d5dg10/7g20/7fdg23/dg15/7g18/df7dg10/ddg16/bff9f9g21/bffffffffdg10/9fff9f9g41/bg12/",
  "bg14/9fdg21/7fffffffff7f7ff37ffffffffbfffffff7g14/7bfbfffbg19/bg15/bfbg29/bfff93g22/df",
  "fff5g41/99g16/bg36/bg306/33g14/3f3fffff7f7f7ff77fffffff3f7g21/bffbffbg65/7fb3ffffdg12/",
  "dg11/77g63/ddg17/bg11/bg16/b9g320/5fffdg31/5fdf7g37/7fdg27/dfffdffff1g14/7ffffffff55g3",
  "7/5ffbg20/dg38/5ffffffffdffdg149/dg14/ddfffffff5ffdfddg10/777g15/7fffffdf7fddg53/df5ff",
  "ffffffdddffffff7g23/77ffffbg11/77g64/bg34/bg27/bg11/bg19/bfffbfbg21/bg19/bg51/5g11/9ff",
  "fdg13/5ff7g14/1ffbffbg36/bfbffffffffbbfffffff7dg304/7g11/ddg16/77fffffff7fff7g15/dg45/",
  "7ddg34/df3dffffffffbfbffbg14/7dffffffffbff7fdg15/7f9dfbg51/bfbffffffdg10/bfff9g28/9g11",
  "/bb7fff5g13/7ffff9ffffbg17/dg18/dg17/bg10/19g31/77fff9fdfffffffff77ffffd5g10/9fdffffff",
  "ffdffdg16/dg15/bg11/bfffffff7fffffffff995g218/bg65/bg18/bfbg14/bfbbffffffffbbffff7ff7g",
  "21/bg34/7bg10/bbbg15/3bb77g17/dfdfffffff777fffd5g10/777ffffdg10/df5g80/dfdg11/dff5dfff",
  "ffdffff1g11/7bffff5g59/7g11/bbg22/"]

/-- Packed bitset 45 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask45 : Nat := sunMask% [
  "33b33f33f33fffffff77fffff7f3ffffb3bfffffff33f3bf33f3fffbfbbfbbb7ffbbbbbfffffffbbbbbfff",
  "ffffbfbbffbbbbbff3ff3f33b3ff7ff7ff3bbb3f33b3bff3b33fb3b33f9f999fddffdf9bfddfdddffffd99",
  "9f99f99g13/99999ff9d99ff9999f999d9f99d99g13/9d99ff99999ff9999fffffffdfdfff99b99f99999f",
  "fb9b9f99999f5555df5ffddffdffff777ffff5d5df5555dfffffff77f7ff5577dffddddfdfd5dfdddg10/d",
  "dddfffffff5757ff5d55fff5dddf7555g14/55d5dff55ddf55d5dfffffff11f1ff99f9ffdf5ffff5f1ff11",
  "91ffffffff3373ff1111fff9d9ff9f13ff9999ff99dg15/3ff3ff9111fff119ff3151ff5ff5ff9931ff555",
  "5fff159ff1199ff51111f19f11f9ff99ffffffff5531f11113fffffff33fb3f93915ffddddfdd555f999b9",
  "ff99f9f999d9fffffff15f1ff1111fff11d1f3115ff5f55ff19b1ff1111dff1111f15911f111f3f9fff3fd",
  "dg14/bf111f3g14/31f3ffbffbf99ff3fddffff99ffbfbbbfbfffffff373fff151f3ff11fbfffffff5f7ff",
  "f1f3f3f999fbff11f3g151/11f5ff11f1ff99f9fff5fffff5f1ff9bf9ffffffffbbfbff55f5fff9f9ff99f",
  "1ff9df9ffffffff99g10/15f1ff15f1fffff9ff33f1g14/51fffff1f3ff1ff1ff13111f13f1ff9bf9df575",
  "fdff7111f9b999fffffff33733f33511ffbfbbfffffff9bd99f9bd9bf9b9b9fffffff1731fff7777fff191",
  "f3333ff5ff5ff1b791f9b999fffffff33911f3fb3ffffffff9ff9dg10/35f9f99ffffffff7f777f1f135ff",
  "fdfffff555fffffff9f99dfff99dfffffffff1fff1f115fff5d7f3ff1ffffffff1f315f7f77ffff195fff9",
  "15f33333f33f33fbbffbfff7fffffffff333f3g13/33f33fffffffbb33g10/bbbfbbbfffffffff37bfff37",
  "333ff33f3fb333ff7f77ff7f777f7777ffffffff33b33g145/575f5f57ff5fdfffdf575fdff75f5f57ff5f",
  "fffffff77f7fffdfdfffdfdfffffffdfdfdfdfdfdfdfdfdfffffff575fff57ff5ff75f5f775fff5f5fff7f",
  "7f7f5f5fdff75f5fd7ff5f11311f11f11f99ffdf55ffdff5f55f19111fffffff73733f11151ffddf9fbb33",
  "3f99999f9999g14/5555ff11955ff1391ff555ff5f55ff19311f11f19ff9131f1191g146/53993ff9f9bff",
  "fffff55dffff791ffd999bffffffff3f37f51b33ff9d9bfdf91ffffffffd999bfd999bfffffff5f91ff519",
  "13ff199bf79f1ffdfddff59bf3f5991bff1913f51913f15911fffffffddfddf55dffff5b13f95911ffffff",
  "f37f33f37f11ffdd99f9df51f9d99ff9d999f9dfb9fffffff5ff5ff37b33ff7993f3591ffffddff5fb19f5",
  "5919ffd9f1f15911f7f373fbfffbfbfffbf7g11/3f37bfffffff3f77ff3ff73fffffbfbfb73fbfbfffbfbf",
  "bfbfbfbfffffff3f37g10/3f3f3fffff7ff7ff3f373f3f37bfff373ffff73f15131f15f31f9fff9fd5ffdf",
  "ff1f1f15171g13/15131ffddbffbf3f1f9d9b9fbffbbf9dbb9fffffff1513ff37333ff51b3f3713ff5f57f",
  "f9d331f1d539ff5f39f15f31g145/11159f11f59fffffff555fdff5119f19f19g13/1111dffffbbf9911df",
  "9999ff9fd99f9999ffffffff9511ff11519ff919bf3733ffff55ffffffff31f1bff9119f139f9ff1933f11",
  "f31f99f99ffffffff5911f31b11fffffff3bf33f11911fffd9df9d911f99999f99999ff9999fffffff37b3",
  "ff11911ff5ddff31d1ffdfddff99bf1f1f9f9fff999f51f3fff1991f51f95ff9f99f55dffff7bb3f199d1g",
  "13/11991ff9df9fbbbb3f99999f99999f99999g13/9199fff1991f3fbbff7fffff99b99ff5999ff59d1ffd",
  "999f11353f11f51f99fddf55g10/99bd9fffffff3377ff31f51ffbfd9fbb373fbbbfbf99bdbfbbbfbfffff",
  "ff5575ff57755fffffffb9bfff5f75fff9351f13359ff9351f11b51ff11f1fb9fbdfffffff555fdff7911f",
  "199f1fffffff33f33f91115ff9d99f99111f9f999f99d99f99d99fffffff5f11ff11111ff9d99ffbbbff7f",
  "55ff19311f3333bff1111f51911ffff5ff55f5ffffffff55fffffff5ff55f5ffffffff77f7fff5f5fffdff",
  "ffdff5ffdffdffffffffddg10/dff5ff55f5fff7fdff75f5ff5ff5ff5df5fff5fdfff5f5ffffffff93111f",
  "13f31f9bf99f577fdff733bf13111fffffff33733ff3111ffbd99f9b999fdfdddf9f999f9bd9bfffffff37",
  "3fff9b9f9ff3991f3311ffffffff1b311f13199ff3131f1f911f31f19f3ff11fb9f99ff55fdfffffff3f3b",
  "3fffffff33f33f31f31ffdd99fb9911fb9d99ff999ffb99dffffffff3511ff31111ff55d5f3191ffffffff",
  "3b311f3111fff1f11ff1911f55557f55f57fddffdf7ffffff5555f55555fffffff77777f55555ffddddffd",
  "555ffffffffdddffdddddfffffff7777ff555d5ff55d5f7555ffffd5ffddfddf5555dff5fd5f5dd5df1111",
  "ff11f3ff99f9ff555ffff511ff1111ffffffff3373ff1111fffff9ffffffffb9f9ffffffff999bffffffff",
  "1519ff1f51fff11bff3111ff5f55ff19b1fffffffff111ff9d9fff"]

/-- Packed bitset 46 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask46 : Nat := sunMask% [
  "33b33f33f33fffffff77fffff7f3ffffb33fffffff33f33f33f3fffbfbbfbbb3ffbbbbbfffffffbbbbbfff",
  "ffffbfbbffbbbbbff3bf3f33b3ff7ff7ff3bb33f33b3bff3b33f33b33f9f999fddffdf99f99fdddffffd99",
  "9f99f99g13/99999ff9d99ff9999f99999f99999g13/9d99ff99999ff9999fffffffdfdfff99b99f99999f",
  "f99b9f99999f5555df5ff5dffdffff777ffff555df5555dfffffff7777ff5557dffddddfdd55dfdddg10/d",
  "dddfffffff5557ff5555fff55ddf7555g14/5555dff555df55d5dfffffff11f1ff99f9ff5f5ffff5f1ff11",
  "11ffffffff3373ff1111fff9d9ff9f13ff9999ff999g15/3ff3ff1111fff119ff3111ff5ff5ff1931ff555",
  "5fff111ff1191ff11111f11f11f9ff99ffffffff5131f11113fffffff33f33f11111ffddddfdd555f999b9",
  "ff99f9f99999fffffff15f1ff1111fff1191f3111ff5f55ff1931ff11119ff1111f11911f111f3f1fff3fd",
  "dg11/dffbf111f3g14/11f3ffbffbf99ff3fddffff99ffbfbbbfbfffffff373fff111f3ff11f3fffffff5f",
  "7fff1f3f3f999fbff11f3g151/11f1ff11f1ff99f9fff5fffff5f1ff99f9ffffffffbbfbff55f5fff9f9ff",
  "99f1ff99f9ffffffff99g10/15f1ff11f1fffff9ff31f1g14/11fffff1f3ff1ff1ff13111f13f1ff9bf99f",
  "575fdff7111f9b999fffffff33733f13111ffbfbbfffffff9b999f9b99bf9b9b9fffffff1731ff77777fff",
  "191f3333ff5ff5ff1b311f9b999fffffff13911f3f33ffffffff9ff9dg10/35f9f99ffffffff7f777f1f13",
  "5fffdfffdf555fffffff9f99dfff99dfffffffff1fff1f115fff5d7f3ff1ffffffff1f315f7f77ffff115f",
  "ff915f33333f33f33fbbffbf777fffffffff333f3g13/33333fffffffbb33fffffffffbbbbfbbbbbffffff",
  "f373fff33333ff33b3f3333ff7f77ff7f777f7777ffffffff33b33g145/575f5f57ff5fdfffdf575fdff75",
  "f5f57ff5ffffffff77f7fffdfdfffdfdfffffffdfdfdfdfdfdfdfdfdfffffff575fff57ff5ff75f5f775ff",
  "f5f5fff7f7f7f5f5fdff75f5f57ff5f11111f11f11f99ff9f55ffdff5f55f11111fffffff33733f11111ff",
  "9df9fbb333f99999f9999g14/5555ff11111ff1391ff555ff5f55ff19311f11f19ff1131f1191g146/5191",
  "3ff9f9bfffffff55dffff591ffd999bfffffff73f33f51b33ff9d9bfd991ffffffffd999bfd999bfffffff",
  "5f91ff51913ff1993f71f1ffdfddff59bf3f5191bff1913f51913f15911fffffffddfddf55dffff5913f15",
  "911fffffff37f33f15f11ffdd99f9df11f9d99ff9d999f9dfb9fffffff5ff5ff37b33ff5993f3591ffffdd",
  "ff1fb11f15919ff59f1f15911f3f373fbfffbfbfffbf7g11/3f373fffffff3f77ff3ff73fffffbfbf373fb",
  "fbfffbfbfbfbfbfbfffffff3f37g10/3f3f3ff7ff7ff7ff3f373f3f37bfff373ffff73f15131f15f31f9df",
  "b9f55ffdfff1f1f15131g13/15131ffddbff9d3f1f9d9b9fbfbbbf9dbb9fffffff1513ff37333ff51b3f35",
  "13ff5f57ff1d331f15139ff5f31f15f31g145/11119f11f19fffffff555fdff5119f11f19g13/11119ffbf",
  "bbf99119f9999ff9f999f9999ffffffff1511ff11119ff119bf3333ffff55ffffffff11f1bff1119f119f9",
  "ff1933f11f31f99f99ffffffff5911f11911fffffff33f33f11911fffd99f99911f99999f99999ff9999ff",
  "fffff37b3ff11911ff5ddff3191ffdfddff19bf1f1f9f9fff999f11f3fff1991f11f91ff9f99f55dffff7b",
  "b3f11991g13/11991ff9df9fbbbb3f99999f99999f99999g13/1199fff1991f3fbbff7fffff99b99ff1999",
  "ff1991ff9999f11353f11f51f99fd9f55g10/99bd9fffffff3377ff11f51ff9fd9fbb373fbbbfbf99bdbfb",
  "bbfbfffffff5575ff55755fffffffb9bfff5f75fff9351f11359ff1351f11b51ff11f1f99fb9fffffff555",
  "fdff5111f111f1fffffff33f33f11111ff9d99f99111f9f999f99999f99999fffffff1f11ff11111ff9999",
  "ffbbbff5f55ff19311f3333bff1111f11911ffff5ff55f5ffffffff55fffffff5ff55f5ffffffff77f7fff",
  "5f5fffdffffdff5ffddfdffffffffddg10/5ff5ff55f5fff5fdff75f5ff5ff5ff5df5fff5f5fff5f5fffff",
  "fff13111f13f31f9bf99f575fdff7333f13111fffffff33733ff3111ffbd99f9b999fdfdddf9f999f9b99b",
  "fffffff373fff9b9f9ff3191f3311ffffffff1b311f13119ff3131f1f911f31f11f3ff11fb9f99ff55fdff",
  "fffff3f333fffffff33f33f31f31ff9d99fb9111fb9999fb999ffb999ffffffff3511ff31111ff55d5f311",
  "1ffffffff39311f3111fff1f11ff1911f55557f55f57fddffdf7ffffff5555f55555fffffff77777f55555",
  "ffddddfdd555ffffffffdddffdddddfffffff7777ff55555ff55d5f7555ffff55ffddfddf5555dff5f55f5",
  "5d55f1111ff11f3ff99f9ff555ffff511ff1111ffffffff3373ff1111fffff9ffffffff99f9ffffffff999",
  "bffffffff1511ff1f11fff11bff3111ff5f55ff1931fffffffff111ff999fff"]

/-- Packed bitset 47 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask47 : Nat := sunMask% [
  "3bf3g14/7g13/bbffffffff3bf3bf3ff7ffffffffbfb7ffbbbfbg19/bfbbfffbbfbg13/7fffff3bbbfffbb",
  "3bfffffffffb33f9f9b9fffffdffbfddfdddffffddddffdf99g27/9b9f999dffb9f9bg14/df9fff9bf9g13",
  "/dfffffd9b9dg13/99f99f7df5df7fffdfffffff7f7ffffddddffdd5dg10/7g22/dg23/dffffd7ffffffff",
  "f7dddg15/df7dfffffff7ff5dfffffff9ff9ffbffbffdfdfffffffff9ff9g11/bff9ffdffffffff9f9fff9",
  "f9dffbg38/bffdfffffffb9ffffddffffffff9f9fffffffffbbfbffbffbg11/7ff3ff3ffffffff3bfbffbf",
  "f7g11/7ffbbfbfffbg16/bffbg15/bffff7fffffbbfbg14/3ffbff193fff9g23/5dg18/bg21/99g16/bfbf",
  "fffd7g21/1f3ffff99g305/3fdf1fffffbfffdf5f5fffff5f7fdfff9fffffff3f7fffffff3g13/bfffbf9f",
  "ffbg13/bfbfffff7f7g13/dfffff5f7f5fff9f9fffffff3f9f1ffff3g11/9g11/77g15/777fff9g11/5d5f",
  "ffffffffb9dg15/9fffff7f5g10/9g16/77g10/915g289/5f7fffdfffdfffffffffdfffffffff5fff5ffff",
  "fffff7g21/dfdfffffffdg23/7fffffff7fdfff5f5fff7f7f7fff5fdfffffffdfffdf1f35ff1ffdffbfffd",
  "f7ffffffff55f3fb59g25/bf373f9fbdbg19/dfffffffbg12/dffff7g12/59fffffff1fb5g146/5bb9bg14",
  "/dffffffd5ffd999bffffffffbffff7fb73fffffffffb3ffffffffd9g34/79fdffdfdfff7fbf7ff991bfff",
  "ffff599f3ffdd5dg10/ddffddffffff77fff999g11/bffff73g10/ddffffffffdfdg17/dg15/d99ffffdff",
  "ffffbfffd99bg15/bfffbfffbfffffbg13/bfffbfffffffbfffffbg13/bfbfbfbg21/bfbg49/bf9fff9fff",
  "fbbfbfff9ffdffffffff5f9dff9g13/1ff77fffffffbfff7fbdfbbfbffbbg14/dffffffffbg10/bff5ffff",
  "f9dfb5ffdf7dg302/bb7ff5bff5fbbfddffffffffdf5ff39f55fffffff3bff7g13/9f955g25/bfbffffdff",
  "5fffffff7dddffffffff99bf5fffffdg14/9fb9ffbfbdffbfbfffdg11/bff9g13/bfffbfffffffbfffbfbd",
  "ffbg26/9g13/bfffffffff9fbdffdfb9ffffffffdfb9f19b7bf9bffbg19/9fbfbfffffffbb77ff3ff73g14",
  "/bbfbfbfffbg13/ddffffff7f7ffffffffdffffdffffff93f7ffb77ffffffff19bg13/dfffffffff5fffff",
  "f77ff99f1ffffffffbf7ffff157fffffffff9d9fff9dbffdfddg16/dfffdg11/bffffff7ffff9bddfff37b",
  "ffffffff9951g151/bfffbffffd9g13/dfdddfffffffbfffbfffddbfffffff9f9dffffddg22/bfffffbfbf",
  "ffffffff9dg10/bfffffdddfffffff9f9d9fffffff7ff7g38/7ff77g55/7g11/7f7ffffff7g11/77fdd55f",
  "fdff5ffffffdfffffffff777ffdd5g10/777fdf557fffffffffd55g32/d7f5g19/ddffdffddddg13/19f5f",
  "ffbf3ffbbf9ff5dfffffdf5ff19f1ffffffff3bf3ff1g41/9df9g14/79f9ff7fffff19f9g20/"]

/-- Packed bitset 48 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask48 : Nat := sunMask% [
  "7bg40/7bffff7g18/bg53/bfffffbffbg11/bfff9b9fffffdg14/ddfdffdf99g27/9f9fd99ffff9ffbg14/",
  "df9fffbff9g20/bfbg15/9f99f7df7df7fffdg14/ddfdffdf7dg10/7g22/dg23/dg15/7ddg16/df7dg11/d",
  "fffffffdffdfffffbg32/dffdffffffffdfffffdg44/bg11/bg29/bg23/bfffffffffbg29/bg19/bg15/bg",
  "31/bff59g28/5dg40/d9g53/9g306/7g23/7f7fffffbfffffffff7g25/bfffffbg53/bfffffffffbf3g16/",
  "dg11/7g64/dg18/9g17/7g10/b9g290/7f7g27/5fff5fffffffff7g21/dfdfffffffdg31/7fdg19/dg11/d",
  "f5ff5ffdfffffffffdg10/55g37/dfffbg40/dg17/59g10/dg146/dbb9bg21/d5fff999bffffffffbg18/b",
  "fffffffffd9g53/9f5bffffffff99fbffdf7g23/77fff9b9g16/7g21/dg35/d9bg15/dffbg15/bfffffffb",
  "fffffbg45/bfbfffbg79/bffffbbfffffdg11/5fdfff9g13/5ff7g12/7ffffbbfffffbg23/bg10/bg11/bf",
  "ffff7dg302/bb7fffffffffbfddffffffffdf5fff9f55fffffff7bff7g13/df9g37/dfffffff7ddg10/bbg",
  "22/dfb9ffffbdffbfbg15/bff9g29/bffdffbg26/bg23/bfbffffffbffffffffdfb9fd9ffbfdfffbg19/df",
  "ffbffffffffb77ff7ff7g15/bffbfffffbg13/ddg17/dg17/bf7ffffffff79g14/dg16/77ff99f9fffffff",
  "fbf7g16/9f9ffffffffdffdg32/bg11/bfffffff7bffffffff9979g161/bg45/bg37/bfffffffffbg29/bf",
  "bg151/dfffffffffdfffffffff77fffdd5g10/77g16/dfdg79/7dfdfffffbfffbf9fffffffffdffff5bfbf",
  "fffffff7bffff5g59/7df9fffffffffbfbg20/"]

/-- Packed bitset 49 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask49 : Nat := sunMask% [
  "3bg40/3fffff7g17/bfffbg19/bffffffbffbg41/bfff9bdg10/ddffffffffdfddg33/9fdf9f9dfffdfdg1",
  "5/dfbg44/d9fbdf7df5g14/7g73/dg15/7ddg16/df7g11/dg20/dg29/dffdg10/dfff9f9dg41/bg26/9fdg",
  "18/bg11/7g15/bfffffff7g11/7fffbfbfffbg67/bfffd3g70/dg360/7fffffffffbg15/7g13/bf7g21/bf",
  "ffbfbfffbg13/bfffffffff7g29/bfffffffffbfbg28/77g15/7f7g15/7f7fffffffffbbg16/dfffffff7g",
  "10/bg17/7g10/bb7g291/7g41/7g21/dfdfffffffdg23/7fffffffffdg19/dfffffffdfffdf9ffdg14/7ff",
  "ffffff55g34/73f9ffdbg40/dg17/59fffffff9ffdg146/5ffdg15/dfffffff5g20/7ff7g11/7ffffffffd",
  "dg37/dg17/5ffffffffddfffffdg26/7g44/dg35/ddg16/dg18/bg39/bg23/bfbg21/bg53/bg11/bfffbff",
  "dg28/dg17/bdfbbfbffbbg14/dg19/bg15/dffdg302/bb7g12/dffffffffdf7g14/7bff7g15/b7g36/5fff",
  "ffff7ddg36/bfffffffffbfbfffdg44/bfbdffbg59/bffffffffdfbbf39g40/bb7fff7g18/bffbfbfffbg1",
  "4/dg17/dg28/19g308/bg83/bg37/bfffbg52/7g89/7g18/dg27/7f7g15/d55g80/df5ffffffffbff9ff5d",
  "fffffdg16/7bffff5g41/bdfbg14/7dfdg32/"]

/-- Packed bitset 50 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask50 : Nat := sunMask% [
  "g146/bbg63/bbg24/bg53/7g94/7g30/7g11/7g17/bg35/dg17/dg41/bg17/dg21/bfbg17/7g15/bg19/7g",
  "130/bg22/dg18/bfffff7g29/bg305/7g41/7g47/bg35/bg11/bg30/7g16/7fffffbg11/5dg10/bbg16/dg",
  "18/9g17/7g10/b5g334/7g23/dg41/dg17/7g18/dg23/5g35/7g47/dg17/5g11/5g172/d5g15/bg18/b3ff",
  "fffffff9g55/5fffffffff9bg113/dg16/dg18/bg59/bg29/bg60/bg59/bfffffbg357/bf7fffbg17/df7g",
  "15/bg18/9g29/bg16/ddg34/bfbfffbfbfffbfbg81/bg31/bg81/bbg40/dg17/b7g10/9bg342/dg10/9dff",
  "fffdg22/bg17/9dg17/dg10/9dg11/7g131/7ffff7ffffff5g34/7g18/5g34/7g52/bfffffbfbfffffffff",
  "dg17/bg65/dfdg32/"]

/-- Packed bitset 51 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask51 : Nat := sunMask% [
  "fbf3g28/bbfffffffffbfffffff7g11/7fffbbg23/bbg35/7g10/b77fff9bdfffffdffbg11/ddfdffdf9dg",
  "32/99dfffdfdg15/dfbg27/9f9dg14/dfddffdf7dfffffdg14/ddfdffdf7dg33/dg23/dg16/ddg16/df7g1",
  "2/dg10/dfffffbg35/dg17/dg41/bg11/9fffffdg21/bg35/bg65/bg107/9g18/bg34/9dg305/7fdg21/df",
  "ffffffdfffffffff7g47/bg31/dfffdg11/9fdg16/bg11/7g34/5g11/bbg16/9g18/9g17/7g10/9dg292/7",
  "g31/dfffffffff7g23/dfffffffdg33/dfffff5g11/5g13/dfffbdg23/55ffff7g77/dffff7g12/5g11/5g",
  "172/d5fff999g29/7fffffffff9g42/dfffffff7ffff5fffffffff9bf7ffdd7g23/77fff9bdg16/7g21/dg",
  "36/dfffffdffffffbfffddg17/bg89/bg60/bg24/dg34/bfffffbg35/bg321/bb7fffbffdffbg11/df7fff",
  "df7fffffffffbff7g15/d75g27/bfffffffdffffffffddg10/9bfdg20/bfbfffbfbdffbfbg15/bffdg62/b",
  "g13/bfffffffff9fbdffdfbg12/dff9bg29/bg18/7g15/bbg40/dg11/dbffffb7g10/9g324/ddg17/dg10/",
  "ddfffffdg40/9dg10/bfffffddg10/ddg155/5g16/77fffdf7g16/77g11/5dg35/dg20/dffdffffdg15/df",
  "dg21/dfdfffdg77/dfdfffffffffdfdg20/"]

/-- Packed bitset 52 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask52 : Nat := sunMask% [
  "3bb3g14/7g23/3bffff3g14/7ffbg23/bffbfffbbffffbffffbbbbg17/7fffffffffbbfffff99ffffffffd",
  "ffdfffdfffffdf9g20/dddg15/9f9dfffdfdg14/bd9bfffffffff9fbg22/bg15/7ff7fffffffffdffff7ff",
  "ffffdf5g21/dg42/dfff5fdfffffffff7ddg27/5g25/dg23/7fff3f5g11/5fffbf9g21/bfffffff1ffffff",
  "fff7g19/7fffffffff3fdg15/bg13/73g15/bffffbg13/77ffbbbbfffbbg15/bfffff7f3fffffffffbf3g1",
  "6/bb7ffffffff3fbfffff5g47/5g41/bfffff1g29/9g159/bg18/dfffffdg40/ddfdg20/bdffff5dffffff",
  "f9fffbg17/9g10/3fffffff73ffffffffbffbg10/bg15/bf7fffbg17/bffbffbg17/bfbbffff7g29/bg15/",
  "7fbg39/7f7fffdf5g11/5g11/bg17/dfff7f5g41/bfffff3g10/bg48/37g11/bg16/bfffff3g10/b3g17/7",
  "7fffffffffbg150/7g15/dfdg23/7fffffdg15/dfdg27/dg13/5g17/5fffffffffdfffff9ff9g14/7fffff",
  "fff5g35/3ff9ff9g26/5ffffffffdfffffdg17/5ffffffff9g149/5fddg15/dfffffff5g20/5dg12/d5fff",
  "fffffddfdg16/dfffdddffffdfdfffdfdg17/5ffffffffddffff5dg10/ddffff7ffffffdg16/bfffffbg23",
  "/ddg53/ddg17/bg39/bg23/bfbg21/bfbg35/bg15/bfbfffffffff9fffffddg29/dg16/9d9bffbffbg14/b",
  "d9bffffbffffffbffbf9g16/dg10/dg151/7g17/dfffff7g23/5dg10/75g11/dg16/dfffff7ffffffdffff",
  "7g18/5g10/dffffbb3ffffffffdffbfffffffffdb3g14/7bffff7g13/9fffffffffdbbbg16/bbff5ddffff",
  "fffff79dbg26/5bfffffffbfffffffffbfbffdffffffffbg20/1ffdg11/bff9ff9ffdbf9g20/dffffffbf9",
  "g23/dg14/7g41/3b7fff3g23/bg35/bbg18/3fffffffff3bbg306/9g10/bbg22/ddg10/99ffdfddffdffdg",
  "16/bg12/bffff9g17/9dffffffffbf9ffff9f3fffffffff9fbfffddg22/bg23/9dbfffbbbg15/d9g10/dg3",
  "6/bfffdd55ffffffffddg30/7fffddfdg10/55fffffffffdg22/dd5ffffdg52/99f9ff7ffffffdbg15/3bf",
  "fffdddg39/bdbbff5fdffffdffff3d9dg32/"]

/-- Packed bitset 53 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask53 : Nat := sunMask% [
  "g146/bfffffffffdg36/dg16/9fbffffdg16/bdg36/bg18/7g202/5fffffdg59/7g42/7g41/bg59/7g16/7",
  "g95/bg29/bg178/dfffffdg43/dg21/dfffffdg29/9g19/bffffffffbffbg50/bffbffbg17/bfbbffff7g2",
  "9/bg59/7fffffdg11/7g11/bg17/dfffff7g41/bg293/7g15/dg25/7g21/dfdg41/5g36/dg23/5g35/3ff9",
  "ff9g59/5ffffffffbg149/dffdg15/dfffffff5g21/dg13/7ffffffffddfdg16/dg16/dfdg17/5g15/dg11",
  "/dg59/dg53/dg58/bg23/bg23/bg53/bg11/9fffffddg29/dg16/bdffffbg54/dg210/5dg10/75g11/dg22",
  "/7g46/bb3ffffffffdffbfffffffffdf7g15/bg31/bg16/bbfffdg11/ddbg35/bg11/bg50/bff9fffbf9g5",
  "3/dg56/bb7g27/bg497/bg25/dg22/bg23/9dbfffbfbg16/9g63/ddg30/7g17/d5fffffffffdg23/d7g57/",
  "99f9fffffffffdg17/bfffffddg39/bdbbg15/d9dg32/"]

/-- Packed bitset 54 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask54 : Nat := sunMask% [
  "g156/dg36/dg16/9g23/bdg55/7fffffffffdg11/df7g21/dg42/dg101/dg17/dg29/7g29/7g27/bg53/bf",
  "bg21/bg19/bg17/bfffffffffbfbfffff5g95/bg29/bg159/bg24/dg64/bffffffdg11/bg17/9g10/bffff",
  "ffffbg11/bg10/bg42/bg22/bbffff7g29/bg17/bg41/7g29/bg65/bg293/7g41/7g83/7g18/dg23/5g38/",
  "bffbg59/5ffffffffbg149/dfddg23/5g21/dg22/ddfdg16/dffffdg31/5g15/dg11/dg11/dg47/dg53/dg",
  "58/bg23/bg23/bg53/bfbfffffffffbg36/dg16/9dg30/bg11/bg16/dg162/7g48/dg46/7g30/5g17/7fff",
  "fffffdffbfffffffffdbbg44/dbfbg16/bbfffdg11/bfbg27/bfffffffbg11/bg11/bg38/dff9ffdbf9g53",
  "/dg58/7g83/bg318/dg34/ddg14/dfffffdffdg62/bffffffdf7g65/bfffbfbg16/9g51/dd5fffffffffdg",
  "31/7ffffdfdg21/dg23/dg58/99f9fffffffffdbg22/ddg39/bdbbg16/bg33/"]

/-- Packed bitset 55 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask55 : Nat := sunMask% [
  "g210/bg36/bg43/7g23/7g166/5g17/dg59/7g27/bg35/bg49/3fffffffffbfbg17/b7g16/5g47/5g47/9g",
  "29/9g250/dg13/9fffbg17/dg28/bg35/bg17/bfffffbg19/bfffff7g29/bg59/7fffff5g23/bg23/dg47/",
  "3g89/bfffff3g11/bg17/77fffffffffbg192/7g21/dg29/dg31/7g18/dg23/5g38/9g29/dg32/5fffffff",
  "fbg149/dg26/5g21/dg22/ddfdg16/dg16/dfdg17/5g39/dg16/bfffffbg78/ddg57/bg23/bg77/bg11/bg",
  "36/dg16/bdg23/dg16/bg18/dg162/7g23/7g71/7g48/7g11/bfffffffffdf7g45/bbbg16/bbffffdg10/b",
  "fbg105/bg29/bg83/b7g64/bg18/3g318/bg34/ddg14/dfffffdffdg62/bg48/bg29/bbg17/9g10/dg40/d",
  "f7g41/7g51/df7g57/bbfbfffffffffdg16/bg48/dfbffdffffffdffffbdfdg32/"]

/-- Packed bitset 56 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask56 : Nat := sunMask% [
  "g247/bg43/7g23/7g286/77g35/7g34/3g11/bg17/b7g112/7g29/bg305/7g41/7g47/bfffff7g29/bg59/",
  "7fffffdg11/5g11/bg17/dfffff7g47/3g59/37g11/bg33/bbg17/77fffffffffbg192/7fffffdg17/dg41",
  "/dg17/7g18/dg23/5g35/7g47/dg17/5g161/dg23/5g35/7fffffffffdfdg16/dg16/dfdg17/5fffffffff",
  "dg131/dg18/bg89/bg118/dg23/dg35/dg186/7g23/7g11/75g28/dfffff7ffffffdg39/bf7g11/bffffff",
  "fffdf7g15/bg18/9g10/bbbg16/bbg17/bg35/bfffffffffbfbg57/bf9g29/dg23/dg57/b7g64/bg18/3g1",
  "0/bg342/ddg10/9dg28/bg17/9g100/ddg23/dg10/dg42/7g41/7g18/5g34/7g58/bfbfffffffffdg17/bg",
  "47/dfbfffffffffdfffffdfdg32/"]

/-- Packed bitset 57 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask57 : Nat := sunMask% [
  "g291/7g23/7g64/77ffff7g70/dg17/bg11/9g11/9fffffbg23/bfffffdfffff9g17/dg11/dg30/7g30/df",
  "ffff5g34/3bfffffdffffbdg16/37g64/1g47/1g29/9g160/9f5g51/bg13/bg21/dg13/9fffbg17/dg18/7",
  "g10/bg30/7g22/bfffffbg18/3fffff7fffff7ffffbg17/bbg10/bg48/7fffff1g23/bg23/1fffff5g40/b",
  "33g57/bf3g11/bg16/bg16/bbbg16/77fffffffffbg192/7fffffdg17/dg41/dg17/5g18/dg23/5g22/7g1",
  "2/7g28/77g16/ddg17/5g184/d5g35/5fffffffffdfdg16/d7g15/dfdg17/5fffffffffdg102/bfffffbff",
  "fffdg17/dg17/3g60/7g28/37g10/3g23/b7g81/dg23/dg35/dg11/dg151/5g22/75g22/7g12/5g27/d57f",
  "fff7ffffdddg21/dg17/bf7g11/bfffffffffdd7g15/bg17/dg11/9bbg16/b3ffffdg10/bfbg33/bbbffff",
  "fffffbfbg34/9ffffbfffffbfbfffffffffbb9g21/bbg29/9dg27/bg29/b7g10/bg11/bbfffffbg34/bg17",
  "/b3g10/bg203/dfffffff5g29/7g11/dfffdfdg15/dfdg64/dg12/9g28/bg17/99g45/bg29/bg24/dffff9",
  "bg17/17fffffffffddg22/d5g17/7g54/dfffff5g34/7g12/dg16/75g29/bfffffffffdfdg29/dg33/dfbf",
  "ffffbfffdfffffdfdg32/"]

/-- Packed bitset 58 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask58 : Nat := sunMask% [
  "g291/7g23/7g70/7g70/dg17/bg29/bg23/bg11/bg17/dg42/7g36/7g34/3g11/bg17/37g64/3g47/5g335",
  "/7g41/7g47/bg35/bg59/7fffff3g23/bg23/7g47/33g59/3g11/bg33/bbg17/77g202/7g23/dg41/dg36/",
  "dg23/5g83/dg17/5g184/d5g35/7fffffffffdfdg33/dfdg17/5g124/dg17/dg17/3g60/7g28/bg36/7g44",
  "7/bf7g11/bfffffffffdf7g15/bg29/bbbg16/bbffffdg12/bg33/bfbfffffffffbfbg81/bg31/dg81/bbg",
  "40/bg17/b3g366/dg28/bg17/9dg100/dg23/dg10/dg23/ddg17/7g60/5g34/7g60/bfffffffffdfdg63/d",
  "fbfffffffffdfffffdfdg32/"]

/-- Packed bitset 59 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask59 : Nat := sunMask% [
  "g291/7g23/7g70/7g172/dg79/7g34/3g11/bg17/b7g64/1g47/1g192/7g87/dg13/9fffbg17/dg108/bff",
  "fff7g29/bg59/7fffff1g23/bg23/1g47/3g60/7g28/bg16/bbg17/77fffffffffbg295/dg23/5g35/7g65",
  "/5g185/5g35/5fffffffffdfdg16/dg16/dfdg17/5g142/dg226/dg59/dg163/5g22/7g36/5g27/ddfffff",
  "7ffffdg23/dg19/7g11/bfffffffffdf7g45/9bbg16/bbffffdg10/bfbg33/bg11/bg59/bg113/b7g64/bg",
  "18/3g10/bg342/dg12/bg28/bg18/9g45/bg29/bg24/dffffbbg17/9g10/dg42/7g60/5g34/7g60/bg77/b",
  "g17/dg32/"]

/-- Packed bitset 60 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask60 : Nat := sunMask% [
  "g291/7g23/7g70/7g70/dg29/dg47/dfffffdg17/dg79/7g34/3bg10/bg17/37g64/bg47/7g335/7g10/bg",
  "59/bg18/bfffff7g10/bg17/bbg59/7fffffbg23/bg23/3g46/b7g60/7g28/bg16/bbg17/77g305/dg23/5",
  "g83/dg17/5g184/d5g35/5g11/dg16/dg18/dg17/5g124/dg17/dg78/7g65/7g81/dg59/dg163/7g59/7g8",
  "3/7g11/bfffffffffdd7g45/9bbg22/dg10/bfbg33/bfbfffffffffbg41/bfffffffbfffffffffbf9g21/b",
  "g31/dg27/bg29/b7g29/bg34/bg17/bbg214/dfffffff5g41/dfffffdg95/bg47/9g45/bg29/bg29/9bg17",
  "/dg10/dg97/dfffff5g34/7g12/dg16/77g29/bg11/dg29/dg35/bfffffbg11/dg32/"]

/-- Packed bitset 61 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask61 : Nat := sunMask% [
  "g291/7g23/7g70/7g70/dg17/bg11/9g11/9fffffbg29/dfffff9g17/dg79/7g34/7g11/bg17/37g64/bg4",
  "7/7g335/7g41/7g47/bg11/7g23/bg59/7fffffbg23/bg23/7g46/b77g57/bf7g28/bg16/bbbg16/77g329",
  "/5g82/ddg17/5g184/d5g47/dg35/dg17/5g118/bfffffdg17/dg17/3g60/7g65/7g447/bf7g11/bffffff",
  "fffdd7g15/bg29/9bbg33/bfbg33/bbbfffffffffbg36/bffffbfffffbfbg33/bg30/9dg69/bg11/bbffff",
  "fbg34/bg17/bbg414/dg233/dfffffdg47/dg17/dg29/bfffffffffdfdg29/dg33/dfbfffffffffdfffffd",
  "fdg32/"]

/-- Packed bitset 62 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask62 : Nat := sunMask% [
  "g291/7g21/7f7g15/7g48/77ffff7g10/7g17/7f7g11/7fffffffff1f5fffffbfffffffff5g17/3fffffff",
  "5g11/bfffffdfffbg23/bg11/3fbg11/1fff5f5g21/bf7g16/57g15/3fffffff5fffffffffd75fffddffff",
  "dbffffbbg10/df7g15/19dffff5g10/337g10/95g12/7g39/3f7g14/dfffff9fffffbbg11/3ffff75f7g15",
  "/7g10/99g305/3f5g23/7g15/7fffff7g29/bfdfffffffff3g17/bg13/dfffbg11/bfdg16/bg11/7g16/7f",
  "ffff37g10/5g11/b9g22/5g12/9g17/7g10/9dfffbbbfff3f37g41/7ffffffffb7g12/bfffbbg16/7ff7ff",
  "ffffff3bg13/7fff77g10/bf7g147/dfffffffdg41/dg15/dfffffffdfffffdg17/dfffffffffdfffffdg2",
  "5/dg10/7g17/55g17/7fff777g17/dffffdg16/57ffffff5fffffffffddffff5g12/5g10/d5g172/d5g15/",
  "bffffffb77g10/3fffffffffbfdfffbbg28/bfdffffdffffbbf7ffff5g10/bf7fffb37g20/7f77g22/7fff",
  "ffffffdfdfffdddfffffbfffdffdg14/7ff7ffffffff7ddffffdffffffdfff5d5g10/955fff377g46/77g1",
  "1/7fffffffffbg17/37g34/77g17/bfffffbdg41/dg16/bdffffbg17/bg17/bg17/bg12/dg290/9937ff9f",
  "bdffbfbfffffffffdd75g14/bff7g15/d35ffbfbfff9bbdffbbg11/b3fff7df5ffffffffddg10/9bfdfffd",
  "g16/b99fff9f9fffbfbg34/bdfffffffffbg35/bg13/bfffffffffbfbfffd99g10/ddg53/55g14/bbfffff",
  "bffffbbg19/5ffffffffbffffff7ffff9b55ffb3g11/b57fff5f5ffdffdg39/755ffffffffd555ffffffff",
  "dfddg15/57ffffdg17/5ffffdf55g15/dddg147/9dg47/dg10/ddfffffdffffbg35/9dg10/bdffffddg10/",
  "ddg155/dg54/dg17/dg17/dg10/dg17/dg11/ddffff9fffdfffffffbfffffffffdfdg41/dfffffffffdg11",
  "/dfbg15/5fdfffffffffdf9g20/"]

/-- Packed bitset 63 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask63 : Nat := sunMask% [
  "g331/7g54/7g52/dg17/dg17/bg29/bg23/bg11/bg41/bg35/bg30/bg34/bbg106/bg18/bffff77g335/3f",
  "5g39/7g47/bg17/bg31/dg63/5g11/bg23/7g41/dg359/dfffffffdg39/dg25/dg29/5g17/7g23/dg45/5g",
  "197/dg23/bg22/bg42/dffffbff7g17/7g26/7ff7g32/dfffffddg47/dg29/3g61/7fffffffffbg139/dg3",
  "62/d9f7ffdffdg14/dg20/7g15/dg29/bffff7g11/dg12/bfdg20/b9ffffdfffffbg36/bg46/bg23/bg18/",
  "dg55/7g56/bg11/9bf5g21/dffffdffdg41/7ffffffffddfdffffffffdffdg39/dffffdffdg15/dfdg147/",
  "bg59/dg11/bg35/bg11/bg17/dg211/dg77/dg110/7g34/"]

/-- Packed bitset 64 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask64 : Nat := sunMask% [
  "g291/7g23/7g70/7g52/bfffffffbfffffffffdg17/bg25/dfffbg23/bg11/bfbg15/dfdg21/bg35/bg19/",
  "7g10/bg35/bg16/bb7g64/bg22/bg18/bfffff5g335/7g41/7g47/bg35/bg30/bg11/7g16/7fffff3g11/5",
  "g11/bbg22/5g12/bg17/7g16/bbfffbf3g52/7g12/bg33/bbg17/77g226/dg41/dg60/5g47/dg35/dg17/5",
  "g184/d5g15/bg19/3fffffffffbg35/bfdg17/5g17/7g23/7g35/dg46/ddg16/d5g16/37g70/bg17/bg35/",
  "77g447/bf7fffbfffffffbfffffffffdf7g15/bg18/dg29/bbffffdg10/ddg34/bfbfffffbfffbfbg81/bg",
  "31/9g81/bbg40/bg17/b3g365/ddfffffdg40/9dg185/dg101/dg17/dg29/bg128/"]

/-- Packed bitset 65 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask65 : Nat := sunMask% [
  "g380/7fffff7g52/9f5fffffbfffffffffdg17/bg25/dfffbg23/bg11/bfbg15/df5g21/bg35/bg17/df5f",
  "ffdfffffdbfffffbg28/9bdg15/bb7g11/dg69/dfffffbffffffbg17/7g17/7g317/3g41/7g47/3g35/bg3",
  "0/bg34/bg23/bbg22/7g12/bg17/7g15/bfffffbf3g51/bg13/bg33/bbg245/dg47/dg54/5g47/dg35/dff",
  "ff5g12/5g11/dg172/d5g22/bg22/bfdffffbg28/bfdffffdg12/5g17/7g23/7g35/dg64/d7g16/37g70/b",
  "g18/7g483/dd7fffdfffffffbfffffffffdd7g35/7fffffffffdbbffffbg28/dg35/b9bfffdfdfffbfbg34",
  "/bg46/bg29/d99g11/dg76/bfffffbg28/bffffff7g10/bbg305/9dg59/dg10/bg35/bg30/dg155/dg101/",
  "dg17/dg17/bg11/bg77/bg50/"]

/-- Packed bitset 66 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask66 : Nat := sunMask% [
  "g380/7fffff7g52/9g17/dg17/bg29/bg23/bg11/bg41/bg18/dg16/3g23/ddffffdbfffffbg10/dg17/9b",
  "fffffdg100/bffffffbg16/77g17/7g317/3g41/7g47/3g17/bg83/bg23/bg23/7g52/7g89/7g258/dg47/",
  "dg143/dg197/dg23/bg22/bffffffbg35/dffffbg24/bg65/dg28/7g48/3g71/bg502/ddffffdg17/ddg53",
  "/bg16/7g11/dg12/bg23/9ffffdfffffbg36/bg46/bg23/bg96/bfffffbg28/bffffff7ffff9bg311/9g71",
  "/bg47/bg453/"]

/-- Packed bitset 67 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask67 : Nat := sunMask% [
  "f31f15f33fa4ff0f0ffffffff3ef04f31ff4fffffff30f0fff1ff5fffffff36ffcf31f1fffffffff0f04ff",
  "4f44ff0f2ffffffff70f24f3ff15f7cf6cfb8ff4f34f04ff4f8ff30f04f54f4cf57f44f74f4ffffffff54f",
  "44f55f46fffffff76f6g14/56f4cfffffff54f45ff6f66f54f4cfdffeff54fc4f55f44f7ef66f56f64f5cf",
  "44ff4f44f54f4fffff44f10f81ff3f80g13/9df99f15f80fffffff10f8fff1f99fffffff54fccf15f8ff10",
  "f80ff0f80f11f80fb0fa4f95fb1f54fc4f9aff0g14/4f81f10f8ff10f80f9ff99f9ff99fbff9ffffffff9f",
  "f99fdff9ffffffffbff9fffffddfffffffbff9fffff9bf9ff99ffff99f9ff99fbffb9f9fff9f9ff99fbffb",
  "bfffffff9ff9ff9ff99fbff9ff9fffbfb9f99f9bff9fbbf9ffffffffddf99ff9f99fffffff9ff9g20/ddfd",
  "ff99f99ff9f99f99f9df9dfbdf9ff99f99fb9f9bf99fddffdfffffff9df99f99f9fffbfbbfffffff13ff1f",
  "3g11/15ff1f11ff1g14/9g10/15ff9fd9ffbf1fff9ff1ff1f19ff3f91ff3f15ff9f11ff5f1bff1fd5ff5f5",
  "dff5f97ff1ff1ffff55ff5f1ff30f3ff22g13/3ff31ffff20g16/b3fffffff1ff3ff3ff2ffbff26ffff24g",
  "10/a0f1fff1f5ff64f3ff21fffffff9ff22f1ff20f1ff3ffbffa8f9cffff9bff9ff9g10/9cff9ff9ff9fff",
  "ffff98fffff9ff9fffffffbcff9f9bffbfdcffdff8ff9f98ff9f98ff9f9fff9f98ff9fffffffdcfffff8ff",
  "9f9cffdf98ffff98ff9ffaf08fffffff70f0fffffffff4f08f99f08fffffff32f2fff1g10/1ff0ff11f1bf",
  "10f0fff0f08f7ff4cfb2f2af9cfa8f14f0cf1af08f5ff6cf1cf1cf9cf88f15f0ff10f08ff0ff0ff3ff2ff0",
  "g14/0ff3ff2ffffffff0fffff1ff1ffffffff4ff8ffffffff0ff0ff0ff0ff0ff0ff0fffff5fffff4ff2ffb",
  "ff1g14/5ff0ff0fffff0ff0f53ff0f13f00f30g10/14f00f11f10g10/1fff5f91fffffff34f08f11f03f10",
  "f00ff8f40f10f00f96f2ff5ff90f32f22f1af02ffcfecf5cf00f14f00f50f0ff90f00g10/89g16/0fffff0",
  "9g16/b9g16/1bg10/09ffff09ffff39ffffcdffff09ffff89g10/29fffff9ffff1fffff09f10ff0f13f48f",
  "30f0ffffffff54f6cf91f40fffffff10f8fff3fb1fffffff1ff0af11f0bf10f88ff0f01f10f00f90fa0f14",
  "faffffffff1af00f54f64f18f20f54f00f1ff0ff9af88ff4ff4f33ff2f32f0ffffffff3ff00ff1f00fffff",
  "fff2f2fff1fd1g13/35f07ff0f14fffffffb8f88fb2f32f74fccf30fa1f3af02f74f74f3fff0fffffff30f",
  "0ff34f80ffeffefdfffcffcg10/dcffcfddffcg14/dg11/cffcfffffffdcffcffcffcfdcffcfddffdfdcff",
  "cfddffdfdfffcfdfffcffcffcffcffdfdcffffdcffcf98fa8ffbf20ff0f2fffffffff4f20f99fb9fffffff",
  "98fafff3fb3fffffff94fa8f91ff7f90f60ff4f65fb0f20fffffff95fb1f90fa0fffffffdcf74f9ff20f94",
  "f20f90f2ff90f2ff10ff8g19/16f00f31f10fffffff10f1fff3fb3fffffff14f0ff55f47f10f40ff0f00f1",
  "0ff0f90f20f1fff0f16f00f9af00f74f64f5df10f14f08f33f3ff90f00f10ff0f13f00f30f0ffffffff14f",
  "00f37f22fffffff1ff1fff1fd5fffffff14f08f13f83f54f45ff1f11f31f91f90f20f14f8ff1ff00f1af00",
  "f54f64f1ff00f56f44f10f0ffffffff3af2ef9bf88f7df5ffffffff1df08ff9f88fffffff18f1fff9fdbff",
  "fffff3cf48f5ff0bf18f4aff9ffaf98f88f98f28f3efa8f18f08f1af08fddf7df18f68f5cf4ff18f0ff18f",
  "08g13/b8fcffffffff9ef89f99f89fffffffdcfcfff9f99fffffff9cf88fb9f8bf98f88ff9f9df98fa8ff9",
  "fa8f9cfacfdffccf9bf99fdcfecf98f8cf9cf88ffafafffffccf54fc4f5ffc4f74fcffffffff54fccg20/5",
  "fd5fffffff54fccf55fc7f54fc4ff6ff6fdcfccfd5ff5ff4fc4f5cfd4f5efcff54feff5fff5f54fc4f5cfc",
  "ff76ff4f10f04f9bf88f30f0ffffffff14ff0f11f10fffffff9ff0g14/14f08f1ff0fffffffff0f08f32f2",
  "2f90f20f55fd4f54ff4f1af00f54f64f18f00f14f00f11f1ff3ffa2f30ff0f1ff00f38f0ffffffff16f48f",
  "b1f00fffffff9cf8fff1f99fffffff36f2af51f0bffffffff0f02f9ff00ff0f2ff14f90f18f00f1ff00f54",
  "f64f18f00f14f20f98f8ff14f08f98f88g20/4f0ff51f00ffffffff1f1fff1f95fffffff14f09f11f03f32",
  "fafff2f2af5ff00fd4f64f14f80f10f00f9ef98f54f66f1af00f94ff0f12f2ff11f00ff8ffcf1bf0fff9g1",
  "0/5cf04f99f8cfffffff18f0fffdfd5fffffff1cf0cfffffff18f04ffcff4f18f86f9ff24f1cfa4f18f04f",
  "1af06ffcf64f19f04f9ef2cf98f8ff98f84g146/1f00ffffffff0f0fffffffffefaaff1f48ffffffff0f0f",
  "ffff91ffffffffcff8ffffcfff2f22ff0f01ff1f00ff1f73ff4fb4ff0f04ffbff1ff4f64ffffffff4fcfff",
  "ff0fff0f00g145/90ff0f13ff0f74g10/14ff4f11ff8fffffff1ffffff1g10/d4ff8fddg11/0ff0f1fff0f",
  "9aff8f14ff0f10ff0f1aff1fd5ff5f19ff0ff4ff8f11ffff10ff0f1ff1ff9ff10f3ff5ffffffff1ff10f1f",
  "f18fffffff1ff1fffff91fffffff9fff8f9ff9ff1ff11fffff2f1ff10fffffff5ff90f1ff10f1ff1ff5ff7",
  "4f5ff54f5ff55f9ff9fffffff"]

/-- Packed bitset 68 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask68 : Nat := sunMask% [
  "f31f15f33f04ff0f0ffffffff34f04f31ff4fffffff30f0fff1ff5fffffff34ffcf31f1fffffffff0f04f7",
  "4f44fb0f2ffffffff30f04f3ff15f74f64f38ff4f34f04ff0f0ff30f04f54f44f57f44f74f4ffffffff54f",
  "44f55f44fffffff76f6g14/54f4cfffffff54f45ff6f66f54f44fdffeff54fc4f54f44f7ef66f54f64f5cf",
  "44ff4f44f54f4fffff44f10f81ff3f80g13/9df99f11f80fffffff10f8fff1f91fffffff54fccf11f8ff10",
  "f80ff0f80f10f80f90fa0f15f91f54fc4f1aff0g14/4f81f10f8ff10f80f9ff99f9ff99fbff9ffffffff9f",
  "f99f9ff9ffffffff9ff9fffff99fffffff9ff9fffff9bf9ff99ffff99f9ff99f9ffb9f9fff9f9ff99fbffb",
  "bfffffff9ff9ff9ff99f9ff9ff9fff9f99f99f9bff9fb9f9ffffffff9df99ff9f99fffffff9ff9g20/ddfd",
  "ff99f99ff9f99f99f99f99fb9f9ff99f99f99f9bf99fddffdfffffff9df99f99f9ffbbfbbfffffff13ff1f",
  "3g11/15ff1f11ff1g14/1g10/15ff9f99ffbf1fff1ff1ff1f11ff1f91ff1f15ff1f11ff1f1bff1f55ff5f5",
  "dff5f15ff1ff1ffff55ff5f1ff30f3ff22g13/1ff31ffff20g16/b3fffffff1ff3ff1ff2ff3ff22ffff20g",
  "10/20f1ffb1f5ff64f1ff21fffffff1ff20f1ff20f1ff3ff9ffa8f98ffff9bff9fb9g10/9cff9ff9ff9fff",
  "ffff98fffff9ff9fffffff9cff9f99ffbfdcffdff8ff9f98ff9f98ff9f9fff9f98ff9fffffffdcffdff8ff",
  "9f9cff9f98ffff98ff9ff0f08fffffff30f0fffffffff4f08f11f08fffffff32f2fff1g10/1ff0ff11f1bf",
  "10f0fff0f08f5ff4cfb2f2af9cf88f10f08f1af08f5ff6cf18f18f9cf88f10f0ff10f08ff0ff0ff3ff2ff0",
  "g14/0ff3ff2ffffffff0fffff1ff1ffffffff4ff8ffffffff0ff0ff0ff0ff0ff0ff0fffff4fffff0ff0ffb",
  "ff1g14/4ff0ff0fffff0ff0f10ff0f13f00f30g10/14f00f11f10g10/1fff1f91fffffff14f08f11f03f10",
  "f00ff0f00f10f00f90f2ff1ff90f32f22f1af00fdcfecf18f00f14f00f10f0ff10f00g10/89g16/0fffff0",
  "9g16/99g16/1bg10/09ffff09ffff39ffffcdffff09ffff09g10/09fffff9ffff1fffff09f10ff0f13f00f",
  "30f0ffffffff54f44f11f00fffffff10f0fff1f91fffffff1ff08f11f03f10f00ff0f01f10f00f90f20f14",
  "f8ffffffff1af00f54f64f18f00f14f00f1ff0ff98f88ff4ff4f33ff0f30f0ffffffff3ff00ff1f00fffff",
  "fff2f2fff1f91g13/31f03ff0f10fffffffb8f88fb2f32f74fc4f30f01f3af00f74f74f3fff0fffffff30f",
  "0ff30f00ffeffefdfffcffcg10/dcffcfddffcg14/dg10/dcffcfffffffdcffcffcffcfdcffcfddffdfdcf",
  "fcfddffdfdeffcfdcffcfdcffcffcffdfdcffffdcffcf98fa8ff3f20ff0f2fffffffff4f20f99fb9ffffff",
  "f98fafff3fb3fffffff94f28f91ff3f90f20ff4f65f90f20fffffff95fb1f90f20fffffffd4f74f9ff20f9",
  "4f20f90f2ff90f2ff10ff0g19/14f00f11f10fffffff10f1fff3fb3fffffff14f0ff55f47f10f00ff0f00f",
  "10ff0f90f20f1fff0f10f00f1af00f54f64f18f10f14f00f33f3ff10f00f10ff0f13f00f30f0ffffffff14",
  "f00f33f22fffffff1ff1fff1f91fffffff14f08f11f03f54f45ff1f11f11f11f90f20f14f8ff1ff00f1af0",
  "0f54f64f1ff00f54f44f10f0ffffffff3af2af9bf88f7df5ffffffff1cf08ff9f88fffffff18f1fff9f99f",
  "ffffff1cf08f1ff0bf18f08ff8ff8f98f88f98f28f1cf88f18f08f1af08f5df7df18f08f5cf4ff18f0ff18",
  "f08g13/b8f8ffffffff9cf89f99f89fffffffdcfcfff9f99fffffff9cf88f99f8bf98f88ff9f99f98f88ff",
  "8fa8f9cf88fdffccf9bf99fdcfecf98f88f9cf88ffafafffffccf54fc4f5ffc4f74fcffffffff54fc4g20/",
  "5fd5fffffff54fccf55fc7f54fc4ff6ff6fdcfccfd4ff5ff4fc4f54fd4f5efcff54feff5fff5f54fc4f54f",
  "cff54ff4f10f00f9bf88f30f0ffffffff14ff0f11f10fffffff1ff0g14/14f08f1ff0fffffffff0f00f32f",
  "22f90f20f54fd4f54ff4f1af00f54f64f18f00f14f00f11f1ff3ff22f10ff0f1ff00f30f0ffffffff14f00",
  "f11f00fffffff98f8fff1f91fffffff36f2af11f03ffffffff0f00f1ff00ff0f2ff14f90f10f00f1ff00f5",
  "4f64f18f00f14f00f98f8ff10f00f98f88g20/4f0ff11f00ffffffff1f1fff1f91fffffff14f09f11f03f3",
  "2f2fff2f22f1ff00fd4f64f14f80f10f00f9af98f54f64f18f00f14ff0f10f0ff11f00ff8ff4f1bf0fff9g",
  "10/1cf04f99f8cfffffff18f0fffdfd5fffffff1cf0cfffffff18f04ff8ff4f18f04f9ff24f1cf84f18f04",
  "f1af04ffcf64f18f04f1cf04f18f0ff18f04g146/0f00ffffffff0f0fffffffffefaaff1f00ffffffff0f0",
  "fffff91ffffffffcff8ffffcfff2f22ff0f01ff0f00ff1f31ff4f90ff0f00ffbff1ff4f64ffffffff4f4ff",
  "fff0fff0f00g145/10ff0f13ff0f74g10/14ff0f11ff0fffffff1ffffff1g10/14ff8fddg11/0ff0f1fff0",
  "f98ff8f14ff0f10ff0f1aff1f55ff5f18ff0ff4ff0f11ffff10ff0f1ff1ff1ff10f3ff1ffffffff1ff10f1",
  "ff10fffffff1ff1fffff91fffffff9fff8f9ff9ff1ff11fffff0f1ff10fffffff1ff90f1ff10f1ff1ff5ff",
  "74f5ff54f5ff55f9ff9fffffff"]

/-- Packed bitset 69 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask69 : Nat := sunMask% [
  "fffffff7ffffff8f2ffffffffbffag14/78fefff9g10/3g20/6fffcf6fffcg25/effbag11/dfefff9f2fff",
  "fffff77f7g20/7ff7ffffffff7ff7g14/76g10/7ff7fff6f7ff76f7g26/77f7g23/7fffffefff7g34/7eg1",
  "6/76ffff7ffefffefeffffffff77fefff6g49/efffffbg11/bg11/bg35/bg11/bg71/bffdfffffbffbg11/",
  "bfffffbg32/dfffff9ffbg11/bg26/dg20/bfffffbffffffff53g16/dfffff1dg28/35ffffdfffff1fffff",
  "f5g10/b7g41/1g19/7g65/6fffff6g41/eg17/eg149/bfffffffff0f3g11/bfffdf3ffffffffbaf7g14/df",
  "f7ff9fffff90f3g14/b6g22/dff7fffeg10/97fffffff3fffffffff3fffff1g71/2fffffcg41/1fffff1g1",
  "57/bg23/6g17/bg17/7g11/6fffff6g35/eg11/3fffff2g14/b8g28/bcfffffffbffffffffbffbffbfffff",
  "b8fbfffcfffffeffffbcg23/dfffffeg10/bffbfffbfbffffffff77ffff32f2g33/9g16/7ffffff2f3ffff",
  "fffff9fbffb6g22/74f7g14/31f2fff5fag32/ddg17/dg22/ddg11/efffffdg41/dg17/bfffff5g17/dg11",
  "/8fffffbg23/1fffff4fffff0g47/dg10/5g23/dffeg14/18f7fff3fbffffffff1ff3ff5ff6ffdff6fff5f",
  "fff50fffff4g22/74f6g15/3f3fff5f2ff7fffff53f3ff74f7g11/bff7ff6ffffffff5ff7fffbg10/54f3f",
  "fdfffff54f6fff7ffff73fbg26/7ff6ffdg12/9fbffffffff7ffefffffffffdf7g11/afffdfbfffffffff9",
  "g16/3dffff7ff7ffbbfffffdfffffbfafffdg23/df7fffbfeffffffff79f3g20/b9g10/bfffff9dfbfffff",
  "fffdffffffbg10/dffbffbfffffddfffffdffffd9fbfffdg22/ddfffffbg11/bfbg152/7ffeffffffff7ff",
  "6g29/6g38/7ff6g26/7g17/7ff7g20/7g36/5g11/6f7ff7g12/4fffffff7g26/75g23/5f7ffdg30/dg11/9",
  "g16/54g10/76fffff6g10/ddg22/5fffffdbg28/dg20/effdffeg26/dg11/7ff6ffffffff7ffeffdg26/6g",
  "14/dffeg155/ag23/afffdfeg11/6fffffbfffffffffdfffffffefff2f2fffdfffff1f2fff5g23/4f6g17/",
  "afff1fag159/4g17/dg17/1g11/dg17/5g11/eg23/5fffffbg22/7ffffffff3ff7g14/bff7ff7g17/bg20/",
  "7ff3g38/7ff7g17/bfffffff"]

/-- Packed bitset 70 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask70 : Nat := sunMask% [
  "g152/7f7g35/7g15/7g13/7fff6f7fff6f7g29/7g326/bg59/bg101/bg41/bg17/bg62/7g65/7fffff6g41",
  "/eg17/eg189/eg47/6g29/eg391/eg41/eg32/bg30/eg22/bg18/efffffeg29/eg10/bg485/bff7g14/bg1",
  "4/7fff7fffff7g31/7g15/7f7fff7f7fffffffff7f7fff7f7g45/6f7g11/7fffffffff7g31/6g29/eg11/7",
  "g11/eg32/bffffffff7g17/eg29/7fffffeg32/bg17/bg35/bg224/eg11/6g29/6g89/7g323/eg47/7g11/",
  "eg29/6g17/eg155/eg23/eg17/6g23/efffff7g11/6g29/6g183/7g35/7g237/"]

/-- Packed bitset 71 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask71 : Nat := sunMask% [
  "g14/efeg11/eg15/efeg45/eg25/efffeg13/efffffefffffffff7f7g23/7g11/7g15/7g13/7fff6f7fff6",
  "f7g27/7f7g23/7g302/bg59/bg78/3g22/bg29/b5g10/bffffff5g10/b7g41/1g311/0f7g17/7fffffffff",
  "eg31/7g15/6g25/7fffeg29/7fffff5g71/6fffffcg41/dfffffdg304/b8g28/beg22/bffffff8g11/efff",
  "ffcg29/eg10/bffffffbg11/7fffffafeg57/6f7fffffffffbffffb6g23/4g16/b7f6fff5feg51/dg35/ef",
  "ffffdg41/dg53/efffffbg23/1fffff4fffff2g47/dg37/eg14/bef7fff3g19/7fffff6fffffffff2fffff",
  "6g23/6f6g15/3f7fff7f7g15/cg35/bg11/cg11/cfefffffffffbg31/eg15/bg13/eg11/7g11/eg32/bfff",
  "fffff7g17/eg29/7fffffeg311/eg11/6g29/6g41/6g47/7g57/5g11/6f7g15/6fffffff7g53/7g63/5g11",
  "/6g17/dg79/eg47/6g11/eg29/6g17/eg155/eg23/eg17/6g29/6g11/6g29/eg23/eg159/6g35/5g29/5g1",
  "1/eg23/5g37/7g23/7g41/7g41/7g25/"]

/-- Packed bitset 72 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask72 : Nat := sunMask% [
  "fffffff7g35/7g17/3g59/bbg11/dfffff9f3ffffffff77f7g20/7ff7ffffffff7ff7g14/7g11/7ff7fff7",
  "f7fff7g28/7ff7g185/bg47/bg146/dfffffdg41/dg36/3g22/1g29/3g11/5ffffff5g11/7g41/1g301/bf",
  "ffffffff3f3g17/3g57/7g49/3fffffffff7fffff7g71/3fffffdg41/9fffff9g304/bbg37/bg14/bfffff",
  "fdfffffdg11/dg40/bffffffbfbg303/7g35/bg23/7fffff7fffff3g58/7g41/3ff7fff3fbg14/7fffffff",
  "f7fffffffff3fffff7g22/7ff7g15/3fffff7g17/7f7g17/7g29/3fffffffff7f7fffffffffbg31/7g15/9",
  "g10/7g14/7g44/7fffff7ff7g47/7g14/7g299/7g11/7g32/7g68/7g173/dg72/7fffff7g40/dg29/dg23/",
  "dg41/7g44/7g14/dg158/bg41/7fffffbg27/dfffff3fffff5g47/7g161/7g35/1g71/bg22/7ffffffff7f",
  "f7g17/7ff7g38/7ff7g38/7ff7g25/"]

/-- Packed bitset 73 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask73 : Nat := sunMask% [
  "g16/bffffffffbffbg15/dfffffdg70/bg12/dfffffdg10/77f7g32/7ff7g14/7g11/7ff7g38/7ff7g185/",
  "bg11/bg35/bg92/bg53/dfffffdg78/7g16/dfffffbg29/7fffffdfffff5g18/7g41/5g301/bg23/bfffff",
  "bffffffffbff7g17/7g27/7g49/bg93/dg41/dfffffdg199/bg89/bg14/bg30/dg16/bfffffbffffffdfff",
  "ffdg52/bffffffffbg434/5g41/5df7fff7fbffffffff7ff3ff5ff7ffdff7fffffffffdfffff5g22/7ff7g",
  "15/7fffff5g17/7f7g11/bg35/3fffffffffdf7fff7g37/7g15/dg10/7g59/7fffff7ff7g47/7g14/7g23/",
  "bg20/bffffffffdg20/bffbfffffdffffffdfffffdfffffdg208/7g101/7g252/7g136/7g44/7g14/dg158",
  "/bg23/bg17/7g29/7g225/7g35/5g94/7ffffffff7ff7g14/bg23/bg20/7ff7g38/7ff7g25/"]

/-- Packed bitset 74 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask74 : Nat := sunMask% [
  "fffffffb3fbfff9f9g11/dffbbg10/b7f7fff9g10/b7ffffb1g11/5f5fffffffffdg28/bbg17/1f1fffdfd",
  "ffdffdg14/ddfdffddfdg26/dg11/ddg16/dffffffffdg14/dfffffdffdg17/dffdffdfff7fdg14/ddfdff",
  "ddfdfffffffff7g17/5fffff5ffffddfdfffffdfffffffff5g16/dg32/dg152/9g17/dg17/bg23/dfffff9",
  "g17/9fffffbg11/9fffffdg35/9bffffbg11/dfffff99g28/95g10/9ffffff5g10/b7g16/9ffffffdg22/d",
  "g294/bfdfffffffff9f9fffffffffdfffffff1fffffffff7g29/9f9fff5f5fffffffff7g17/bg13/dg15/1",
  "f1fffffffff7fffff9g29/7g47/5g17/bg29/9g292/d1g10/bg11/d7f7ff9bf5ffffffffb7fffff3fbg14/",
  "b1ffff99f9fffdfdffffffff95ffffbffbffffffff9fffffd5ffffdg17/dbf9fff5fffff3fffffbfdg11/5",
  "fffbg13/7g21/5fffff9f9g15/7g17/bfffff5g23/5g148/dbfbg21/5f7ff99fbg15/bfbffffffffb7ffff",
  "91ffff99fffff5g16/bffbg38/91f3ffd1g23/7f7ffb9f9ffffffffb7f7fff3fbffffffffdfffffd5f5ff9",
  "g17/95g17/bfffffdffffdffdg14/91f1fff1ffffbbf9ffb9f9g14/bg14/7fffffdffffffffbdf3fff3fff",
  "ffdfdfff5f5ffffffffb7g17/bg37/bfffffbfffffdg11/5fffff9g17/dg11/7fffff1g29/bg338/9ffdff",
  "bffdg14/9ff5ffffffffbff7g14/dff7ff9ff5g11/dffffffffbffffffffdffffffffdfffffdfffff9ffdg",
  "21/9fffffffdffb9f9g14/b9f9g15/9f9ffffffffbffbffd9f9fffffffffdfdg14/bff9g14/ddffff9bfdg",
  "14/9df9ffd9g23/5fffff9g11/7g22/91ffffbbfffff7g10/d5ffffbg11/9g11/dbg16/91fffff9ffff9bf",
  "1g17/7ff99f9ffffffffbg17/9dfbffffffff99f9fffdg16/bg11/bg11/9bfdg14/99g149/1f9fffffffff",
  "9f9g15/9f5g11/7fffff9fffffffffdfffffffdfffbfbfff5g11/5fffffffbfffffffffbfffff5g23/1f1g",
  "147/7fffff7fffffdg11/7ffffddg17/5g10/ddg17/5g10/dg17/dfffffd5ffffdg29/bff3fffffdg11/5f",
  "fbff1g11/7fffff9g14/bffbg29/dffffffffbg14/dg19/"]

/-- Packed bitset 75 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask75 : Nat := sunMask% [
  "g14/dfdg11/dg17/7fffdg31/7fffffffffdg47/dfdg146/dffffffffdg20/ddfdg27/5g10/ddfdg15/dg1",
  "6/dg32/dg212/dfffff9g17/9g23/dg53/dfffffddg28/b5g10/9ffffff7g10/bg17/9g336/9fdg17/5fff",
  "ffffff7g29/dfdg33/bg31/5g15/dg77/dg47/dg365/dfdg15/dg23/5g25/dg17/dg11/dg45/dfdg33/bff",
  "fff5g23/5g148/dg29/9dg17/bg10/bfffff9fffff99fffff5g106/b7f7g23/7g20/bg18/bg43/dfffdfdg",
  "45/dg17/dfdffffffffbg18/bg49/dg11/dfffffdg35/5g377/dg17/5g11/7g35/dg93/dg17/dg19/dffff",
  "fffffdfdg33/dfffffffdg51/dg11/7g29/bfffff7g11/dg29/bg31/dg20/9ffdffffffffbg32/dg32/bg1",
  "94/dg15/dfdg11/7fffffdfffffffffdfffffffdfffbfffffdg29/bfffff5g23/7f7g177/dg17/dg11/dg1",
  "7/5g35/5g37/7fffffdg17/5g17/dg91/"]

/-- Packed bitset 76 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask76 : Nat := sunMask% [
  "g67/bg53/bg32/dg14/dffdffdffdg38/ddg16/dffffffffdg20/dffdg17/dffdffffffffdg14/dffdffdd",
  "fdg57/dg16/dg32/dg170/dg17/bg23/dfffff9g17/9fffffbg11/9fffffdg53/dfffffddg40/9g17/bg35",
  "6/dg17/5fffffffff7g29/dg49/dg15/9f5g93/dg47/9g325/dg39/dfdg65/dg17/dg11/dg87/7g23/dg14",
  "8/dg29/99g29/7ffff9fffff9dg64/99g35/bg77/bg43/dfffffdg45/dg47/bg49/dg11/dfffffdg29/7ff",
  "fff7g374/bffdg14/9ff5ffffffffbff7g44/bffffffffdffffffffdg11/9ffdg29/dffbg17/bbfdg32/dg",
  "29/bg23/9bfdg14/9ffdffdg30/bg11/7g22/9g23/dfffffbg11/dg11/dbg16/9g14/5g20/99fdffffffff",
  "bg18/dg10/ddfdg32/bg11/9ffdg14/99g193/7g27/bg35/bfffff7g25/7g176/ddg29/dg46/dg11/dg32/",
  "7fffffdg11/dfffff5g74/bg14/dg19/"]

/-- Packed bitset 77 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask77 : Nat := sunMask% [
  "fffffffbg35/b7g17/7ffffb9g23/dg28/bbg17/9f7fffdffffdg17/ddffffddg40/dg47/dg23/dg23/ddf",
  "fffdg12/7g23/dg23/dg16/dg185/bg35/bg23/dfffffdg17/dfffffbg11/9fffffdg59/ddg40/9g360/bg",
  "23/dg17/7g65/bg29/9f7g141/9g292/dg23/dfffffdg36/dffffdg17/ddg16/dffffffdg59/bg281/df7f",
  "f99g17/bg22/9g68/7ffd9g25/7ffb9g10/bg23/ddffffdg17/dg18/bfffffdg29/3g59/df7g107/7g410/",
  "dg23/dg14/7g62/dg36/9g10/bg17/b9g17/bg46/bg23/9bg17/dffffdbg29/bg76/dg11/dbg17/bfffffd",
  "ffffdg20/7ffddg29/dg10/dg66/dg149/3g29/9f7g11/7g15/dg11/bg35/bg29/df7g147/7g23/7g23/7g",
  "58/dfffffdfffffdg32/7g23/7g11/7g97/"]

/-- Packed bitset 78 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask78 : Nat := sunMask% [
  "g61/bg30/dg28/bbg17/9f3g146/dg29/dg12/7g17/dg29/5g262/dfffffdg17/dfffffbg17/dg59/9dg28",
  "/95g10/9ffffff5g11/7g353/bfbg17/3fffffffff7g29/dfbg15/7g49/3g93/dg47/9g304/bg36/bfbg14",
  "/bffffff9fbfffdg11/dffffbffbg15/dg23/bfbg75/9fbg39/dg203/dg17/bg23/dfffff5g64/dg30/dg1",
  "0/bffffffbfbffffffffdfffffdfffff9g17/ddg23/dg23/9g13/bg35/7g15/df3g15/5g133/7g407/7g23",
  "/7g86/bbfbg14/bdfbg15/bfbffffffffbffbffdg12/dg16/bg17/ddffff9g20/bffdg30/dg11/7g35/7g1",
  "0/dfffffbg23/dbg17/9g10/dffbg20/9ffbffffffffbg17/dg11/bffbg227/bg15/dg13/7fffffbffffff",
  "fffdg11/bfbfffdg11/5g47/5g179/dg17/7g11/dg17/5g35/5g37/7g23/7g109/"]

/-- Packed bitset 79 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask79 : Nat := sunMask% [
  "f75f7ff3bg16/7ff7g14/37fbg14/37ffff75f7fffffffffbg11/9g16/bfffff7dffffbbg17/1f3ff75f7f",
  "f57f7g14/55f7ff55f7ffffffff77f7g14/77f7ffffffffddfffff7f7g33/7f7ffdff7g17/7ff5ffffff7g",
  "16/ddffff7g11/57g16/7dffff55g23/5g16/dg30/5ffffdfffff9fffffbffbffffffffdg17/bffbg26/bf",
  "fbfffffbg14/bg11/bg11/9g24/9ffffbbfffffbg11/dg16/9g23/ddffffd9fffffbg10/ddffffbg11/9bf",
  "fffddg23/bg11/3g22/5g29/55g10/bffffff3g10/d5ffff7g11/9fffffd7g317/bf7g11/bfffffffffdg1",
  "7/7fffff3g23/dfbfff7f3fffffffff3g17/bfffffff7g21/1f3fffffffff7g41/3g23/9g65/9g10/77f7g",
  "15/7f7fff7g28/77f7g17/7fffffffff7ffff7g26/7g15/7f7g147/9g23/dfffffdg10/bffbfffbfbfffff",
  "fffbffffffdfffff9fbfffbg11/9ffffbffbffffffffbbfffffdffffbg18/bg71/dfffffdg41/dg181/bg1",
  "5/df7fffdg17/bfbg20/bg42/df7ffbff7g17/3ff59g22/7ff7ff7df7ffffffff9ffbfffbfbffffffffdff",
  "fff5dffff9ffffffff7ffffffffddffff3g12/bg13/7g15/9fffff3fffffbfbfffbfbg15/7g13/3g15/df3",
  "g15/7f7g41/7g20/7ff7g56/7fffff7ff7g26/7g20/7g314/59ffffdbfbg14/ddffffddg13/bg14/ddffff",
  "7g12/bg10/d9ffff7g11/dfffff7ffffffbg23/9ffffdfffffbbg10/dffffffdg17/bfbg11/bg17/bg14/b",
  "g17/ddffff9g18/dffffdbg71/bfbfff3f3ffffffffdfffffbffbffffffffbffffff7f7ff9bf7g15/bg10/",
  "dg23/dg11/7g17/5ff7ffffffffdg23/7g192/1f7g27/5f7g11/3fffffbfffffffffdg11/bfbg23/bfffff",
  "ffffbg29/5g148/dbfffff3g17/7fffff7g10/dffffff3g11/7ffffdg12/3g10/dbffffbg11/9bffffdfff",
  "ff9bg17/bffff7ff7fffff7g20/7ff7g11/7g68/7ff7g25/"]

/-- Packed bitset 80 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask80 : Nat := sunMask% [
  "fffffffbg35/b7g16/bg30/dg23/dffffbbg17/1f3fff7ffff7ff7g14/77ffff7ff7ffffffff77f7g14/7g",
  "18/7f7g33/7g25/7g32/7g11/77g16/7fffff7g24/7g52/dfffffdfffffbffbffffffffdg17/bg32/bg32/",
  "bg11/9g29/bg59/dfffffdg17/dfffffbg11/9fffffdg59/5g29/5g11/bffffff7g11/7g16/bg324/bg13/",
  "bfffffffffdg17/7fffff3g29/7f7fffffffff7g17/bg31/3g141/9g293/9g23/dg23/bfbg21/9fbg15/df",
  "fffbffbffffffffbffffffdg23/bg317/dfffffdg17/bg94/d9g29/dg10/bffffffbfbffffffffdfffff5f",
  "ffff9g17/ddffff3g12/bg29/9fffff3g11/bfbg45/df3g15/7g124/7fffff7ff7g26/7g341/dg23/dg29/",
  "dfffff7g41/dfffff7g30/9g10/bg18/dg17/bfbg11/bg32/bg17/ddffff9g18/dffffdg78/7g10/dfffff",
  "bg11/bg11/dbg17/bg10/dg35/7g17/dg11/dg23/7g192/9g29/dg13/7fffffbfffffffffdg11/bfbg23/b",
  "g39/5g148/dg41/dffffff7g29/7g10/dg17/dfffffdfffffdg32/7g20/7ff7g11/7g68/7g28/"]

/-- Packed bitset 81 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask81 : Nat := sunMask% [
  "fffffff3g17/7ff7g14/3g17/3ffffffdg23/9g22/7g24/9f7fffdffffdg17/ddffffddg40/dg47/dg23/d",
  "g24/dffff7g11/77g23/dg23/dg16/dg41/dg17/dg17/bg65/bg11/9g29/bg18/dg16/bg23/ddffffdbg16",
  "/dfffffbg11/9bfffffdg23/bg34/7g41/bg23/7g11/bg324/bf7g21/dg17/7fffff3g41/bg17/bg29/1g1",
  "43/9g293/dg23/dg41/dg23/dg23/dg143/dg197/df7fffdg17/bg22/bg42/dffffbg20/7ffd9g22/7ff7f",
  "f7df7ffffffffbffffffbg10/dfffffddffff9g17/dg48/9fffff3g59/df7g140/7g35/7g335/d9ffffdg1",
  "8/dffffdg29/ddg29/9ffff7g11/dg12/bg23/9ffffdfffffbg18/dg17/bg46/bg23/9g18/dffffdbg106/",
  "bg11/9bg17/bg10/dg53/dg11/dg216/bf7g27/df7g11/7g15/dg11/bg35/bg29/5g148/dg24/7g23/7g58",
  "/dg11/dg53/7g83/7g28/"]

/-- Packed bitset 82 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask82 : Nat := sunMask% [
  "fffffff3g17/7g17/3g17/3g18/bg11/9g16/bfffff7dg215/7g22/77g23/7g47/7g10/9g17/dg17/bg53/",
  "bg11/bg11/9g29/bg18/dg40/ddffffdbfffffbg16/bg11/9bfffffdg58/7g41/bffffffbg11/7ffff7g11",
  "/bffffff7g317/bg23/dg17/7fffffbg41/3g17/bg29/dg77/bg65/dg10/7g18/7fffff7g59/7ffff7g42/",
  "7g149/bg23/dg23/bg17/dg11/bg11/9ffffbg11/bbfffffdg341/dfffffdg17/bg22/bg42/dffffbg24/b",
  "g28/7dg10/bffffffbg16/7dffffbg23/3g42/dfffff3g580/dg18/dg40/7g23/ddg16/dg36/bffffdffff",
  "fbg36/bg46/bg23/bg18/dg77/bfffffbg28/bffffff7ffff9bg28/dg53/dg11/dg216/3g29/5g29/dg11/",
  "bg65/5g322/7g83/7g28/"]

/-- Packed bitset 83 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask83 : Nat := sunMask% [
  "fffffffbg35/b7g47/9g16/bffffffdg23/3f3g153/7g35/7g16/7fffff7g24/7g47/7g10/bffffffffbff",
  "ffffffdg17/bg65/bg11/9g29/bbg17/dg40/dfffffdg18/dffffbg11/9bfffffdg23/bg11/7g22/7g29/7",
  "g18/7g11/7g16/bg324/bg13/bfffffffffdg17/7fffff3g29/7f3fffffffff3g17/bg29/bfbfffffffff7",
  "g131/9g293/bg23/dg34/bg30/9fffffffbffffffffbffffffdg325/bg41/bg89/bfffbg28/7df7fffffff",
  "fdffffffbfbg14/5fffffdg18/dg47/9fffff3g13/bg47/3g15/7g124/7fffff7ff7g26/7g20/7g320/dg5",
  "9/7g23/dg17/dfffff7g30/bg10/bg11/dg24/bfbg11/bg17/bg14/bg18/dffff9g18/dfffffbg77/7g16/",
  "bg11/bg11/9g18/bg10/dg35/7g17/7ff7ffffffffdg23/7g192/bg29/5f7g11/7fffffbg47/bg39/5g190",
  "/dg23/dg23/dbffffbg11/9bg10/9bg17/bg34/7ff7g11/7g97/"]

/-- Packed bitset 84 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask84 : Nat := sunMask% [
  "fffffffbfff7g16/bffffff5fffffffbg48/dg11/dffffbfffdfffffdfbdg11/dfffffdf3fff7ffff77f7f",
  "f7ff7ffffffff77ff7f7ff77fffffff7ff7g14/7g11/77f77ff7f77ff7g14/7g13/7ff77g13/77g17/7g34",
  "/37fffffffbbfffffff7fffff7fffffffff7ffffb3ff7fffff7ff7fbfff3fffffffbfffbg20/7fffff7fbf",
  "fdfffbfdfffffbffbffffffffdffbg14/bg17/bffbg38/dfffffbfffbfffffff9g11/bg15/9fbfffffbg12",
  "/dffbfffffdg31/dfffffddffdfffffbffdg10/bfffbfbfffff9fff9fdfffdg14/dg17/7ff7g13/77ff3f5",
  "fff5g25/7fffffdfffff7fffdff7ff1ffffffff7ff3fffffff9fffdfbfffbfffff5g14/7g154/dg33/dfff",
  "ffffbfffffffffdfffffffbfffbfffffffdfffdfffffdfffffffdfffbfffffbf9fffdfffffffdg17/9g14/",
  "b9g10/3fffffffffdfbbffff7dffffffff7fffff5g13/7g15/7f3bffffffff7ffbg17/9ffffffffdg19/3f",
  "ffffffff7fffff7g14/7fffff7g50/7fffffdg14/bfffffdg20/dfffffdg181/7dg16/bg17/7g11/39g29/",
  "9g28/3fffdffdg20/dg34/bg15/dfffffdffffffffdffffbg11/bfffdfffffffbg11/bg309/7g17/3fffff",
  "dg17/bg17/7fffff5fffff7g17/3fffff9g11/7g25/5dg22/7fff7fffff7fffffff5ff7fffffb3fffffff7",
  "ff3ff5ff7ffdff77fffffbffdfffffdff7fffffbffffbffffffbf7ff77ffdg17/dfffff5ff1ff7f77ff7f3",
  "fffffffff7fb3fffff7g17/7g10/3bfffff7ff7f7fff7g14/7g22/77g14/dg10/7g23/7g35/7fffff7ff7f",
  "f7g23/7g20/7dg13/7ffffffff7g75/dffffffffdffdfffffdg20/dfffffdg169/5fffffdfffff7g15/7fd",
  "g11/dg23/5g15/dfffffffdfff7fffffffdfffdfdfffdf7fff7g169/ddg28/dfffdg29/bfffffff77fffff",
  "7ffbfffffffdfffff7g11/bfff9f5fffff9g18/dg10/dg17/7fff7g13/7g17/7ff7ffffffff5fff5fffff5",
  "fffffffdfffff7fff7fdfffdfdg23/dg158/b1g22/bbfffffdg10/7fffffb3g11/bg11/7ffffbfff5fffff",
  "5ff3fffff7g17/dg20/5g148/d7ff9ffffffff7g10/dg17/9ffffff7g14/bfdg15/9fffffffdfffffbfffb",
  "f9fff9f9fff9fdfffff9g18/7ffff7ffffffff77f7g15/3f7ff7dg10/7ffffff3g11/bfffffff7ff7fffff",
  "f3g13/7g46/"]

/-- Packed bitset 85 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask85 : Nat := sunMask% [
  "g43/bg60/dg29/dfffffdg46/7ff7g14/7g11/7ff7g38/7ff7g176/dffffffffbg47/bg38/dg17/dg35/bg",
  "53/dfffffdg23/bfffffbg11/dg89/7fffffdfffff7g29/9g332/bg45/7g13/7g27/7g49/3g93/dg41/dff",
  "fffdg199/bg17/7g11/7g59/7g62/bg71/bg443/5g41/5ff7fffffbffffffff7ff3ff5ff7ffdff7fffffff",
  "ffdfffffdg13/bffffffff7ff7g21/dg17/7f7g47/3g15/7g37/7g15/dg70/7g56/7g14/7ffffffff7g75/",
  "dg11/dfffffdg208/7g101/7g173/dg71/7ffffff7g34/5g24/dg76/7g29/dg29/dg200/7g255/7g35/7g9",
  "4/7ffffffff7ff7g59/7ff7g67/"]

/-- Packed bitset 86 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask86 : Nat := sunMask% [
  "g92/dg28/bg18/df3ffffffff77f7g20/7ff7ffffffff7ff7g14/7g20/7g32/7ff7g33/7g34/7g17/7ffff",
  "f7g18/7fffff7g58/dffffffffbg47/bg56/dg89/dfffffdg23/bg17/dg36/7g22/5g29/7g18/7g11/7g35",
  "5/3g33/7g41/7g49/3fffffffff7fffff7g71/7fffffdg47/dg181/7g17/bg17/7g11/7g59/3g62/bg30/d",
  "ffffbg479/5g41/dffffffffbg14/5fffffdg12/dfffffdg47/dg19/3g47/3g15/7g64/7g59/7fffff7ff7",
  "g47/7g314/7g11/7g101/7g173/dg78/7g40/dg18/dg10/dg35/7g290/7fffffbg33/5fffff5g47/5g197/",
  "7g94/7ffffffff7ff7g17/7ff7g109/"]

/-- Packed bitset 87 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask87 : Nat := sunMask% [
  "fffffffbg35/bg48/dg11/dg35/df3g14/7ff7fffffffff7ffff7ff7ffffffff7ff7g14/7g20/7g32/7ff7",
  "g33/7g35/7g16/7fffff7g14/bfffffffff7g47/7fbg14/bffbg26/bg17/bg41/dg17/9g29/bg18/dg40/d",
  "fffffdg23/bfffffbg11/dg59/5g29/7g41/bg344/3fffffffffdg17/7fffff7g29/7f3fffffffff7g49/3",
  "fffffffff7fffff7g125/dg181/7g17/bg17/7g11/3g59/7g27/dg34/bg30/dg28/bg497/dffffffffbg14",
  "/5fffffdg18/dg13/bg39/7g13/3g47/3g15/7g124/7fffff7ff7g26/7g20/7g320/dfffff7g17/dg35/7g",
  "35/dg11/7g252/7g16/7g42/dg10/dg35/7g17/7ff7ffffffffdg23/7fffffdg230/7fffffbg29/bg57/5g",
  "197/7g16/dg29/bfffffdg11/dfffff9g32/7ff7g17/7ff7g11/7g97/"]

/-- Packed bitset 88 in the quad geo8r02pos y certificate. -/
noncomputable def certificateQuadGeo8R02PosYMask88 : Nat := sunMask% [
  "fffffffbfff7g31/bg48/dg11/dg14/dffdg11/dfffffdg16/7ff7g18/7fffffff7ff7g14/7g11/7ff77g3",
  "7/7ff77g32/7g43/bbfffffff7fffff7g15/7ffffffff7ff7fffffbg38/7fbffffffbg10/bg86/dg17/dg2",
  "7/bfbg18/dffbfffffdg31/dfffffdg12/dg10/bfffffbg11/dfffdg14/dg38/bfdg29/7fffffdfffff7g2",
  "1/bfffffffbg219/dg25/bfffbfffffffdg21/bfffffbfbg11/dg17/9g15/bg20/dffbfffffdg14/7g41/7",
  "ffbg46/3g93/dg14/bg26/dfffffdg199/bg17/7g11/7dg58/7g27/dg34/bg21/dg37/bg11/bg309/7g23/",
  "dg17/bg17/7g29/bfffff9g11/7g67/dffffffffbffffffff7ff3ff5ff7g15/dfffffdg13/bffffffff7ff",
  "7fffdg23/7ff3ffffffff7f3g18/7g17/7g10/3bg14/7g14/7g38/dg70/7g11/7g44/7g23/7g84/dffdfff",
  "ffdg26/dg181/7g17/dg11/dg51/7fffffffdfffdfffffff7fff7g199/dfffdg37/7ffffff7g34/5fffffb",
  "g18/dg32/7g13/7g17/7ff7ffffffff7fffffffff7g23/dg25/dg159/3g23/bg16/7g18/bg11/7ffffffff",
  "5ffffffff3g206/7g35/7g14/bg41/bg13/bg18/7g13/7ff7g15/7g16/7ffffff3g11/bg17/7g60/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R02PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R02PosYMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R02PosYMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R02PosYMask3
private noncomputable def m3 : Nat := certificateQuadGeo8R02PosYMask4
private noncomputable def m4 : Nat := certificateQuadGeo8R02PosYMask5
private noncomputable def m5 : Nat := certificateQuadGeo8R02PosYMask6
private noncomputable def m6 : Nat := certificateQuadGeo8R02PosYMask7
private noncomputable def m7 : Nat := certificateQuadGeo8R02PosYMask8
private noncomputable def m8 : Nat := certificateQuadGeo8R02PosYMask9
private noncomputable def m9 : Nat := certificateQuadGeo8R02PosYMask10
private noncomputable def m10 : Nat := certificateQuadGeo8R02PosYMask11
private noncomputable def m11 : Nat := certificateQuadGeo8R02PosYMask12
private noncomputable def m12 : Nat := certificateQuadGeo8R02PosYMask13
private noncomputable def m13 : Nat := certificateQuadGeo8R02PosYMask14
private noncomputable def m14 : Nat := certificateQuadGeo8R02PosYMask15
private noncomputable def m15 : Nat := certificateQuadGeo8R02PosYMask16
private noncomputable def m16 : Nat := certificateQuadGeo8R02PosYMask17
private noncomputable def m17 : Nat := certificateQuadGeo8R02PosYMask18
private noncomputable def m18 : Nat := certificateQuadGeo8R02PosYMask19
private noncomputable def m19 : Nat := certificateQuadGeo8R02PosYMask20
private noncomputable def m20 : Nat := certificateQuadGeo8R02PosYMask21
private noncomputable def m21 : Nat := certificateQuadGeo8R02PosYMask22
private noncomputable def m22 : Nat := certificateQuadGeo8R02PosYMask23
private noncomputable def m22c0 : Nat := certificateQuadGeo8R02PosYMask24
private noncomputable def m23 : Nat := certificateQuadGeo8R02PosYMask25
private noncomputable def m24 : Nat := certificateQuadGeo8R02PosYMask26
private noncomputable def m25 : Nat := certificateQuadGeo8R02PosYMask27
private noncomputable def m26 : Nat := certificateQuadGeo8R02PosYMask28
private noncomputable def m27 : Nat := certificateQuadGeo8R02PosYMask29
private noncomputable def m28 : Nat := certificateQuadGeo8R02PosYMask30
private noncomputable def m29 : Nat := certificateQuadGeo8R02PosYMask31
private noncomputable def m30 : Nat := certificateQuadGeo8R02PosYMask32
private noncomputable def m31 : Nat := certificateQuadGeo8R02PosYMask33
private noncomputable def m32 : Nat := certificateQuadGeo8R02PosYMask34
private noncomputable def m33 : Nat := certificateQuadGeo8R02PosYMask35
private noncomputable def m34 : Nat := certificateQuadGeo8R02PosYMask36
private noncomputable def m35 : Nat := certificateQuadGeo8R02PosYMask37
private noncomputable def m36 : Nat := certificateQuadGeo8R02PosYMask38
private noncomputable def m37 : Nat := certificateQuadGeo8R02PosYMask39
private noncomputable def m38 : Nat := certificateQuadGeo8R02PosYMask40
private noncomputable def m39 : Nat := certificateQuadGeo8R02PosYMask41
private noncomputable def m40 : Nat := certificateQuadGeo8R02PosYMask42
private noncomputable def m41 : Nat := certificateQuadGeo8R02PosYMask43
private noncomputable def m42 : Nat := certificateQuadGeo8R02PosYMask44
private noncomputable def m43 : Nat := certificateQuadGeo8R02PosYMask45
private noncomputable def m43c0 : Nat := certificateQuadGeo8R02PosYMask46
private noncomputable def m44 : Nat := certificateQuadGeo8R02PosYMask47
private noncomputable def m45 : Nat := certificateQuadGeo8R02PosYMask48
private noncomputable def m46 : Nat := certificateQuadGeo8R02PosYMask49
private noncomputable def m47 : Nat := certificateQuadGeo8R02PosYMask50
private noncomputable def m48 : Nat := certificateQuadGeo8R02PosYMask51
private noncomputable def m49 : Nat := certificateQuadGeo8R02PosYMask52
private noncomputable def m50 : Nat := certificateQuadGeo8R02PosYMask53
private noncomputable def m51 : Nat := certificateQuadGeo8R02PosYMask54
private noncomputable def m52 : Nat := certificateQuadGeo8R02PosYMask55
private noncomputable def m53 : Nat := certificateQuadGeo8R02PosYMask56
private noncomputable def m54 : Nat := certificateQuadGeo8R02PosYMask57
private noncomputable def m55 : Nat := certificateQuadGeo8R02PosYMask58
private noncomputable def m56 : Nat := certificateQuadGeo8R02PosYMask59
private noncomputable def m57 : Nat := certificateQuadGeo8R02PosYMask60
private noncomputable def m58 : Nat := certificateQuadGeo8R02PosYMask61
private noncomputable def m59 : Nat := certificateQuadGeo8R02PosYMask62
private noncomputable def m60 : Nat := certificateQuadGeo8R02PosYMask63
private noncomputable def m61 : Nat := certificateQuadGeo8R02PosYMask64
private noncomputable def m62 : Nat := certificateQuadGeo8R02PosYMask65
private noncomputable def m63 : Nat := certificateQuadGeo8R02PosYMask66
private noncomputable def m64 : Nat := certificateQuadGeo8R02PosYMask67
private noncomputable def m64c0 : Nat := certificateQuadGeo8R02PosYMask68
private noncomputable def m65 : Nat := certificateQuadGeo8R02PosYMask69
private noncomputable def m66 : Nat := certificateQuadGeo8R02PosYMask70
private noncomputable def m67 : Nat := certificateQuadGeo8R02PosYMask71
private noncomputable def m68 : Nat := certificateQuadGeo8R02PosYMask72
private noncomputable def m69 : Nat := certificateQuadGeo8R02PosYMask73
private noncomputable def m70 : Nat := certificateQuadGeo8R02PosYMask74
private noncomputable def m71 : Nat := certificateQuadGeo8R02PosYMask75
private noncomputable def m72 : Nat := certificateQuadGeo8R02PosYMask76
private noncomputable def m73 : Nat := certificateQuadGeo8R02PosYMask77
private noncomputable def m74 : Nat := certificateQuadGeo8R02PosYMask78
private noncomputable def m75 : Nat := certificateQuadGeo8R02PosYMask79
private noncomputable def m76 : Nat := certificateQuadGeo8R02PosYMask80
private noncomputable def m77 : Nat := certificateQuadGeo8R02PosYMask81
private noncomputable def m78 : Nat := certificateQuadGeo8R02PosYMask82
private noncomputable def m79 : Nat := certificateQuadGeo8R02PosYMask83
private noncomputable def m80 : Nat := certificateQuadGeo8R02PosYMask84
private noncomputable def m81 : Nat := certificateQuadGeo8R02PosYMask85
private noncomputable def m82 : Nat := certificateQuadGeo8R02PosYMask86
private noncomputable def m83 : Nat := certificateQuadGeo8R02PosYMask87
private noncomputable def m84 : Nat := certificateQuadGeo8R02PosYMask88

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [16, 114800, 45163, 10001, 42621, 127364, 78847, 128468, 27276, 10088, 205400, 188, 125509,
    68234, 94175, 199442, 38819, 161391, 103090, 69360, 311023, 298914, 66344, 49304, 10212,
    157780, 280290, 235276, 27194, 34564, 34583, 48228, 64144, 125120, 34779, 195236, 66374,
    163747, 43704, 452, 34690, 53642, 104116, 139921, 136273, 217490, 267949, 239556, 280774,
    52795, 293187, 79787, 199503, 104204, 68343, 136256, 311029, 79611, 330953, 94531, 39495,
    104454, 310697, 45257, 222500, 898, 185738, 938, 150648, 11806, 258431, 282188, 11532, 166973,
    208698, 11780, 30709, 46694, 29299, 247813, 27450, 103342, 53979, 310441, 44796, 111535,
    142789, 229286, 70290, 103510, 28336, 139033, 49915, 28368, 70836, 158252, 150892, 28679,
    167019, 44105, 12219, 129926, 1159, 299085, 293874, 35027, 12148, 71060, 150962, 205837,
    48946, 161375, 79683, 70686, 196015, 254480, 1396, 70788, 108810, 161337, 27965, 169597,
    199782, 49579, 105261, 185753, 150715, 290991, 36023, 1234, 115856, 149038, 260171, 200812,
    211577, 260087, 266887, 344211, 294050, 239764, 54203, 308911, 236477, 206286, 229380, 220467,
    194022, 206303, 327246, 211660, 158435, 357357, 13658, 3933, 340938, 163116, 209476, 136679,
    162075, 54519, 14193, 205751, 95906, 46103, 291590, 81560, 103316, 116616, 337169, 124555,
    13502, 312626, 29371, 61848, 63743, 101686, 197561, 169886, 13540, 285502, 269662, 104807,
    261320, 344032, 96301, 311119, 280904, 52956, 158473, 123593, 29611, 67381, 327255, 161551,
    344048, 178099, 71795, 48969, 322225, 169673, 211846, 169726, 209140, 115028, 166267, 199892,
    337849, 44200, 109726, 82321, 201167, 351880, 250146, 221392, 326892, 272826, 136484, 158645,
    14258, 270108, 73144, 200353, 151598, 72176, 66807, 239714, 130936, 304828, 111609, 181489,
    196233, 15593, 241396, 3532, 344095, 49011, 46604, 218432, 208536, 312755, 83969, 250737,
    237217, 31799, 267741, 201423, 31837, 261883, 187547, 137600, 65759, 103855, 152053, 136917,
    17753, 152118, 3690, 140591, 168964, 243321, 80904, 369131, 189641, 147268, 195367, 198647,
    304152, 228175, 206269, 301881, 266949, 96274, 180482, 72858, 348507, 353862, 113019, 228341,
    46339, 43994, 35564, 331624, 82916, 71299, 236504, 2828, 201029, 270911, 13049, 189336,
    255636, 96459, 72968, 48342, 293513, 117980, 14051, 71914, 217953, 170179, 383512, 38039,
    136727, 139438, 201719, 250308, 209214, 103759, 229499, 116454, 107424, 97850, 102091, 304334,
    112789, 84666, 55814, 170361, 130802, 107479, 310239, 109598, 41045, 4336, 344117, 107228,
    383528, 180659, 15296, 159344, 255343, 140435, 201277, 46484, 170443, 84894, 344153, 304836,
    63416, 170974, 317462, 295049, 45561, 319499, 268692, 304518, 291705, 164671, 273231, 151984,
    312210, 36703, 273544, 322644, 178194, 229841, 344188, 132425, 36782, 131252, 209352, 294938,
    117180, 171033, 372501, 40437, 294663, 279412, 144447, 227835, 208547, 208954, 109952, 206136,
    31818, 4928, 241082, 313052, 139168, 259288, 153004, 85480, 367116, 141054, 63492, 101514,
    206180, 181230, 138867, 16347, 194366, 112894, 13527, 250232, 2030, 209133, 308979, 243611,
    200277, 270765, 116728, 136476, 140159, 108974, 13384, 170024, 131870, 288299, 319477, 65104,
    236686, 96911, 3116, 181401, 72457, 66552, 130792, 340664, 262381, 374600, 164588, 302653,
    73685, 16809, 65153, 68699, 16871, 36481, 260297, 273137, 73808, 53133, 31436, 338266, 143426,
    221224, 35738, 209249, 280527, 48932, 284888, 378157, 167224, 229756, 152664, 255844, 370680,
    108081, 132238, 82740]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [132309, 158820, 190252, 187145, 267144, 267719, 211148, 45572, 206761, 262214, 250728, 330360,
    117207, 85375, 304628, 226707, 236964, 97163, 304358, 382988, 260635, 348153, 346788, 340064,
    132756, 143718, 278253, 322827, 72754, 50094, 56309, 211969, 268685, 74412, 194182, 300346,
    17960, 4259, 16861, 72504, 53109, 54629, 268199, 72616, 85749, 288362, 17211, 344250, 131140,
    338277, 85111, 83914, 273604, 113513, 73991, 74071, 287258, 244451, 230184, 367453, 213010,
    315769, 343477, 248681, 237277, 383547, 383566, 118478, 343779, 383580, 383588, 237402,
    341413, 256194, 230259, 287053, 86467, 315165, 312278, 310778, 344358, 110457, 258585, 253018,
    344398, 293100, 365690, 368372, 268930, 383601, 383630, 251128, 221649, 313329, 86590, 262803,
    244742, 341540, 19200, 310659, 383642, 218803, 312333, 237640, 19345, 368404, 344505, 383656,
    368437, 383678, 171832, 344586, 182425, 202236, 372692, 349048, 19846, 202252, 242542, 383687,
    383707, 383721, 255435, 383739, 344761, 323190, 148255, 142509, 118703, 344825, 242036,
    274619, 47335, 63866, 227894, 383746, 383772, 20237, 182639, 335091, 323276, 383776, 383793,
    274643, 372722, 383821, 118819, 118865, 256603, 6713, 110602, 352479, 383828, 254585, 141402,
    379034, 197937, 332229, 383848, 383866, 354794, 253131, 325671, 20483, 20502, 228580, 352621,
    153891, 354454, 318163, 196340, 163481, 313572, 344860, 362872, 288964, 311357, 306224,
    344918, 191774, 176276, 318204, 99040, 219232, 369038, 301027, 383885, 344012, 214449, 289070,
    315861, 278305, 383895, 177659, 345017, 245378, 75373, 323773, 165008, 275159, 21268, 367668,
    267423, 370888, 231268, 256848, 119647, 75585, 231319, 369323, 301083, 345109, 325405, 251939,
    196947, 220649, 7590, 177125, 339917, 289095, 291838, 58419, 58458, 267455, 7697, 306437,
    345206, 281180, 361501, 154527, 275349, 345244, 328088, 280569, 333979, 345261, 172815,
    275410, 383908, 312533, 383921, 214697, 345296, 119870, 345321, 383938, 345337, 383955,
    383969, 271877, 343542, 345344, 345375, 365272, 203196, 165197, 364756, 326965, 183773,
    347145, 347212, 363135, 383985, 22382, 162635, 324056, 356782, 225063, 75910, 306799, 283738,
    8150, 183922, 384006, 348246, 183941, 173927, 120907, 248134, 367981, 336513, 368533, 384018,
    281818, 375713, 276223, 318569, 343270, 155778, 384039, 369218, 371758, 41934, 318639, 281843,
    257424, 155951, 155966, 199330, 234425, 121143, 345482, 345500, 60027, 345507, 186280, 68024,
    9057, 257461, 90720, 9152, 177215, 90769, 198122, 184474, 316512, 373790, 291979, 197148,
    90844, 156148, 215883, 384055, 337592, 384072, 345555, 343913, 345568, 246275, 47708, 384089,
    303453, 384109, 53250, 203994, 318751, 384117, 204027, 342416, 99780, 207739, 384139, 204128,
    307519, 60420, 342464, 373796, 384148, 384167, 307593, 345653, 324475, 363865, 353367, 9649,
    174588, 156538, 384176, 384199, 232558, 373268, 384208, 384235, 384242, 384263, 257717,
    284183, 24514, 307871, 384284, 384291, 165538, 384315, 238644, 374563, 281311, 342729, 345676,
    345689, 345708, 384331, 227591, 238713, 345722, 238723, 292042, 25111, 216729, 175039, 92356,
    314552, 298107, 373700, 373716, 78219, 226038, 326257, 279728, 345801, 342860, 25300, 60826,
    342883, 160316, 142590, 359010, 60933, 345833, 25539, 326610, 238985, 384337, 92829, 345923,
    66141, 277334, 61098, 175184, 33964, 239070, 157195, 233080, 234814, 384356, 384381, 384390,
    160416, 384415, 315536, 384421, 160456, 176725, 308493, 93028, 157316, 163335, 384438, 64350,
    241905, 329381, 321973, 25960, 377199, 175392, 384456, 279103, 242736, 384477, 207895, 26034]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 2, 1) (1, 0, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [277572, 204895, 208432, 100396, 384483, 124314, 135866, 337967, 343103, 319273, 384499, 357677,
    205082, 52511, 138660, 384522, 106891, 26285, 359550, 210678, 356693, 220076, 136092, 185613,
    138673, 160625, 353793, 384536, 227802, 384549]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 2, 1) (1, 0, 1)
  c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 2, 1) (1, 0, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat :=
  [49200, 3, 267835, 35, 93949, 100643, 93932, 105, 78788, 26628, 37536, 267995, 93981, 42540,
    205588, 48163, 252741, 10230, 248, 34656, 115380, 66902, 150245, 220107, 94353, 52555, 107829,
    106965, 147108, 12102, 129708, 486, 189124, 53502, 189275, 80269, 10473, 70036, 34491, 499,
    211463, 312841, 161243, 189514, 34631, 199, 129693, 53422, 34471, 220378, 180223, 180242,
    34518, 208157, 264, 112131, 300220, 10271, 160800, 95678, 53966, 108358, 299060, 79631,
    150899, 39143, 11252, 266647, 299127, 180451, 179449, 279332, 15277, 68716, 273170, 181037,
    73859, 66479, 272043, 293943, 115757, 35185, 39504, 35056, 39126, 70780, 107070, 150958,
    196106, 150875, 158260, 1198, 163898, 28544, 28569, 70738, 39632, 39662, 12079, 129916, 12269,
    229412, 266941, 116193, 95726, 163982, 101160, 200157, 222617, 67120, 310193, 97540, 288166,
    252855, 325028, 178127, 312180, 261169, 101198, 46826, 367341, 200232, 81360, 13144, 188444,
    196443, 304426, 317770, 243344, 131828, 188348, 73498, 335601, 304469, 294578, 40957, 243910,
    15258, 84767, 111652, 166345, 16890, 153284, 62311, 126015, 300541, 117026, 4624, 73928,
    218363, 108436, 179598, 171212, 108859, 368471, 311338, 384571, 330197, 119491, 384581,
    119572, 164996, 347891, 367740, 338717, 322282, 346199, 367992, 162697, 155985, 269297,
    384603, 366300, 203822]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [227, 368301, 94454, 193350, 268008, 412, 69629, 149, 52613, 303814, 222539, 300426, 41100,
    4655, 136446, 112532, 123236, 193461, 28703, 268140, 28434, 286201, 29539, 13689, 107211,
    223594, 209510, 163576, 188498, 201253, 132012, 167214, 190417, 132196, 320940, 32710, 366207]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [157737, 63079, 368301, 94454, 69629, 94955, 149, 412, 10423, 603, 303814, 103491, 158930,
    108898, 300426, 41100, 4655, 260914, 254340, 112532, 193461, 28703, 115727, 127421, 268140,
    28434, 222539, 107211, 127637, 250671, 40940, 163576, 132012, 55123, 5482, 85696, 167214,
    247207, 190417, 346899, 320940, 346669, 355087, 240190, 369234]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [157737, 227, 368301, 94454, 268008, 193350, 149, 43712, 603, 303814, 53948, 103491, 346245,
    300426, 260914, 254340, 12322, 112532, 268107, 115727, 127421, 28434, 222539, 226507, 326669,
    28930, 223594, 209510, 140397, 163576, 201253, 167214, 247207, 132196, 384613, 320940, 340584,
    355087, 155882, 384637]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [93899, 94454, 193350, 27206, 242107, 268008, 45362, 52613, 123061, 226507, 53948, 103491, 1264,
    12322, 115727, 217943, 346245, 223594, 209510, 140397, 163576, 132196, 191692, 275087, 320940,
    384637]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [49200, 267835, 100621, 93951, 157737, 63079, 26628, 78788, 93981, 52555, 38896, 48163, 267995,
    34656, 149, 66902, 38844, 34518, 217, 34706, 104048, 10172, 42540, 42762, 252741, 37603,
    10230, 53422, 272227, 150245, 27308, 208157, 312790, 129693, 140003, 293640, 106965, 260685,
    412, 277818, 272256, 10423, 300220, 10473, 26872, 70036, 189120, 260653, 220129, 486, 157807,
    124454, 148655, 291327, 53677, 279844, 34471, 180223, 195803, 103196, 112131, 222539, 27695,
    351558, 139825, 69957, 11481, 28434, 11400, 196106, 150875, 158260, 11252, 151050, 271379,
    79672, 211438, 79718, 291505, 112532, 12010, 158930, 299127, 127421, 39433, 38085, 35185,
    70937, 112272, 70780, 254340, 79631, 150899, 70594, 140332, 39143, 52910, 95428, 286829,
    13900, 300426, 117425, 67474, 167214, 103491, 293943, 260914, 268209, 115757, 52858, 261044,
    63706, 28569, 70738, 79973, 39662, 311100, 108898, 229412, 101299, 71254, 300604, 312180,
    367341, 2903, 188444, 101855, 29000, 373563, 31045, 169958, 239638, 168561, 243344, 335601,
    137266, 105040, 15420, 206021, 206648, 117026, 164640, 273168, 73859, 15527, 201348, 189922,
    85206, 95468, 43895, 123181, 44018, 300358, 101069, 205697, 1809, 1198, 269917, 5310, 260851,
    12079, 280357, 115727, 81803, 266941, 198178, 39709, 14753, 326669, 101160, 200157, 226764,
    50444, 344100, 2659, 168494, 103618, 113052, 54322, 252855, 28930, 2091, 299432, 62222, 68676,
    17760, 12453, 302599, 13144, 38289, 196443, 261383, 301833, 107380, 50609, 116787, 31093,
    107454, 317770, 176141, 279630, 127637, 347841, 250671, 190116, 242375, 223020, 166859, 16757,
    159294, 105505, 40940, 163576, 278170, 241307, 84767, 68716, 117752, 180712, 62311, 170892,
    304511, 229563, 300541, 312200, 5482, 229582, 236890, 5579, 247207, 218363, 272955, 105090,
    209286, 131050, 190417, 295068, 179598, 171214, 108859, 131187, 17306, 152887, 226525, 140976,
    288267, 101500, 30391, 55485, 325303, 368471, 291094, 315343, 346899, 293701, 384613, 320940,
    163499, 164996, 340584, 306331, 7508, 318324, 367715, 115297, 384650, 384656, 319757, 312521,
    372945, 384675, 197006, 275566, 281777, 22252, 192309, 371333, 322282, 346199, 355087, 173987,
    76871, 368802, 373134, 155983, 238517, 269297, 384696, 312673, 384712, 369234, 271917, 384722,
    215922, 290555, 24045, 297536, 384750, 165483, 227943, 240649, 384756, 370353, 384783, 371469,
    134672, 384792, 60757, 92539, 92598, 373876, 370484, 298474, 384804, 25895, 217061]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [3, 35, 48123, 105, 53502, 220107, 37536, 108743, 26853, 100643, 136225, 264, 189514, 115380,
    220378, 189275, 34631, 205588, 199, 248, 603, 150638, 12269, 368301, 200138, 177261, 181037,
    4655, 53966, 299060, 107070, 163898, 28410, 28703, 267665, 266647, 95678, 1709, 180451,
    310193, 107211, 243910, 15258, 132012, 368568, 364517, 88087, 57911, 330197, 32872, 335190,
    384816]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [3, 48123, 34368, 37536, 34365, 66783, 205662, 26853, 264, 175758, 136225, 108743, 79008,
    104274, 126931, 64552, 226507, 100845, 312131, 277867, 12269, 10434, 308885, 80546, 80269,
    107919, 158316, 181037, 181059, 248, 53966, 53829, 1264, 107070, 1112, 12322, 95622, 52867,
    49932, 28410, 44759, 28703, 267665, 70857, 266647, 205841, 357330, 312060, 29556, 211810,
    209499, 107211, 223585, 240417, 62253, 187611, 117442, 384846, 243910, 49832, 118090, 200425,
    325044, 36745, 196653, 144405, 206801, 16087, 364517, 57911, 309818, 32872, 334000, 99114,
    306643, 373871, 312660]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [3, 35, 48123, 34365, 34368, 53502, 220107, 26853, 66783, 37536, 108708, 136225, 126931, 100845,
    189275, 43712, 603, 226507, 107919, 181059, 53966, 80546, 1112, 12322, 49932, 267665, 205841,
    74298, 209499, 240417, 117442, 40077, 268376, 49832, 200425, 200498, 325044, 144111, 139123,
    320719, 364517, 214308, 32872]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [3, 35, 105, 53502, 220107, 66783, 107829, 37536, 499, 264, 189514, 199, 43712, 189275, 12269,
    226507, 248, 603, 53966, 181037, 108358, 107070, 150958, 1112, 12322, 266647, 80269, 180437,
    180451, 116193, 310193, 279332, 355303, 107211, 40957, 243910, 15258, 49832, 132012, 126015,
    131098, 344170, 119491, 119572, 384856, 90760]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [49200, 266308, 100621, 157737, 26628, 37536, 48163, 66781, 252741, 10172, 42540, 10230, 340523,
    10411, 37603, 42756, 53430, 300220, 100732, 272227, 53422, 140003, 293640, 27308, 486, 247950,
    277818, 175716, 107829, 34656, 220107, 178925, 45754, 10578, 27515, 53589, 189120, 34706,
    124454, 161293, 103212, 43712, 286893, 34905, 157977, 944, 335509, 39198, 272156, 189275,
    94103, 195795, 205493, 226507, 49151, 10700, 27880, 45360, 46073, 129708, 43635, 603, 277866,
    271379, 157807, 64571, 140110, 38085, 12004, 158427, 11481, 53966, 150875, 35128, 39143,
    11254, 61774, 53948, 1112, 12322, 28251, 70594, 222184, 242857, 79718, 142163, 123192, 63706,
    161525, 299127, 39619, 127421, 326669, 71254, 44018, 268209, 254340, 196106, 205697, 79973,
    101299, 348628, 222798, 127533, 179338, 81288, 68676, 293233, 2964, 242166, 279900, 304302,
    131098, 164688, 62067, 103491, 70780, 95359, 158237, 44052, 163823, 52867, 158124, 61734,
    95636, 169227, 163898, 129916, 115727, 266941, 198178, 104821, 373829, 35512, 294183, 209063,
    346245, 2659, 362080, 223583, 72939, 252853, 13900, 95744, 355303, 62222, 384877, 2886,
    228180, 71872, 178000, 300610, 223271, 261383, 116016, 152184, 14239, 280089, 292473, 31045,
    67474, 272978, 50609, 170078, 335601, 338249, 284868, 49832, 3260, 73867, 167214, 218057,
    108071, 247207, 131050, 3316, 151899, 151927, 301979, 212375, 15717, 3516, 85206, 290060,
    327352, 137616, 62511, 357840, 43296, 201479, 201505, 337915, 68808, 84258, 123514, 74241,
    103285, 45236, 35242, 268107, 2294, 61796, 28121, 5310, 39662, 340035, 252771, 115003, 253645,
    103618, 113052, 325028, 28930, 39972, 166831, 248217, 13021, 2091, 384882, 177403, 167283,
    196443, 143074, 236405, 151500, 158181, 39781, 101886, 107380, 346259, 3070, 241334, 44261,
    127637, 190116, 4160, 223020, 105507, 40997, 317776, 15258, 66562, 190156, 84775, 305025,
    40340, 343862, 125950, 377568, 62311, 300531, 200425, 117026, 236890, 201338, 233791, 346554,
    105090, 206042, 211130, 267110, 4870, 313005, 56429, 148788, 304565, 179598, 139123, 108859,
    132360, 361646, 362001, 38471, 346079, 152887, 166438, 62418, 153515, 16010, 331419, 17488,
    144474, 131351, 69248, 270827, 124907, 256024, 128944, 181193, 223490, 85561, 227878, 137694,
    5131, 150117, 340528, 341702, 291094, 214365, 293703, 384613, 253252, 384902, 179252, 119491,
    32762, 340584, 368494, 75632, 58303, 88670, 384914, 58401, 367764, 384930, 384949, 180084,
    219266, 321717, 341802, 115297, 257038, 224887, 207482, 267512, 275569, 177726, 179757,
    186182, 159929, 249864, 279445, 384970, 347254, 367959, 318538, 355087, 8927, 373134, 238517,
    187335, 90760, 315417, 271917, 207675, 278624, 367210, 174317, 384990, 215922, 121170, 384750,
    121360, 165483, 227943, 216119, 91384, 121529, 236227, 385005, 248493, 307758, 340387, 385021,
    9868, 121984, 287735, 384756, 385030, 125097, 371469, 92333, 142568, 241045, 78279, 314666,
    329288, 384804, 25895, 217061, 359237, 38727, 53374, 239433, 385052, 382652, 185571, 266205,
    324990, 385070, 371874]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [93899, 35, 93951, 64038, 93981, 100668, 100638, 149, 217, 208157, 193350, 160701, 34518,
    147108, 79419, 106965, 10473, 260653, 205447, 53502, 279877, 370642, 27263, 222480, 79672,
    94400, 268008, 264, 312790, 193443, 112139, 327117, 222539, 42676, 220378, 124537, 49562,
    200340, 211438, 35185, 150788, 129940, 112532, 206228, 150899, 311100, 35546, 123644, 14960,
    243910, 385079, 108358, 293943, 28475, 123181, 39504, 150800, 150958, 300358, 95121, 261044,
    101069, 158260, 1198, 70738, 260851, 180451, 96268, 39709, 116193, 200157, 217943, 327164,
    67120, 43048, 312180, 159091, 82112, 367341, 300426, 117425, 16445, 286176, 50107, 142284,
    169805, 181309, 49709, 151377, 239656, 212333, 347841, 250671, 140397, 299557, 131929, 159294,
    40957, 163576, 83544, 334858, 5579, 218363, 209286, 201348, 4809, 144120, 167563, 344170,
    132196, 164363, 36629, 171212, 228424, 327281, 16197, 218481, 152032, 302563, 131509, 56233,
    334918, 368471, 358226, 358310, 320940, 330222, 89512, 33341, 317184, 8105, 306810, 89655,
    384696, 312673, 384712, 307733, 347748, 384783, 134672, 285304, 363578, 373876, 298474,
    378730]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [93951, 100648, 166778, 108708, 48451, 37522, 48123, 34365, 149, 34368, 78788, 93981, 66902,
    64038, 34518, 45198, 94368, 94048, 44554, 100845, 260653, 37676, 147108, 26872, 267995,
    106965, 370642, 52555, 10473, 10734, 10423, 66328, 10775, 35185, 26724, 193443, 112139, 79672,
    139833, 312790, 103196, 49445, 123181, 12254, 1198, 28434, 291327, 229412, 30887, 300426,
    117442, 42676, 211438, 268253, 35988, 67002, 80432, 70738, 311100, 222539, 139900, 271512,
    186365, 74298, 312180, 117425, 38289, 240970, 322582, 130251, 260845, 300358, 112532, 150831,
    158260, 267665, 53673, 124537, 107919, 312822, 39709, 226764, 222617, 67120, 300604, 54322,
    302599, 13144, 50107, 151529, 123644, 164213, 181309, 239638, 317770, 167465, 242375, 159294,
    40940, 166370, 4809, 313121, 189922, 300709, 55510, 16197, 218481, 208967, 74145, 163499,
    385095, 172616, 384675, 281777, 51493, 306810, 342271, 368802, 155889, 269297, 260384, 373871,
    385118, 60532, 240649, 384783, 134544, 384792, 285304, 122102, 356619]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [93899, 63951, 100648, 166778, 48451, 108708, 157770, 34365, 37520, 52570, 149, 100638, 34518,
    497, 49519, 45198, 34368, 94368, 168405, 266334, 163357, 193350, 312791, 106965, 37676, 26724,
    222480, 280, 66328, 193443, 112163, 205447, 211438, 52683, 123181, 293034, 112547, 123061,
    327117, 12254, 28361, 35988, 11064, 158924, 15617, 150800, 112532, 206228, 1832, 1198, 80436,
    70738, 95286, 139900, 96268, 39709, 30887, 117442, 66492, 240970, 123644, 322582, 61595,
    260845, 35211, 95240, 67002, 28434, 385135, 123313, 271512, 189145, 280451, 2808, 82312,
    380997, 247756, 31073, 73374, 316153, 299557, 223438, 102144, 201348, 294866, 132196, 30247,
    162322, 171214, 255956, 152792, 313121, 343872, 302562, 208967, 287000, 346973, 7772, 385148,
    245593, 368730, 192489, 385152, 260384, 339248, 368009, 361079, 345617, 384783, 134544,
    363593, 247017, 38751]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [93899, 63951, 48451, 93981, 78783, 208503, 37520, 100638, 34518, 64038, 147108, 497, 94368,
    264, 34368, 79147, 100668, 193350, 160701, 27206, 136208, 260653, 196404, 312791, 79419,
    205447, 330902, 34447, 123061, 359, 53502, 279877, 280330, 139833, 66328, 211463, 34877,
    385121, 242107, 268008, 37676, 196030, 193443, 222480, 327117, 317038, 163357, 64579, 52683,
    150958, 95240, 112532, 136611, 124537, 139900, 49562, 140275, 52555, 220378, 104738, 108358,
    28475, 150800, 1832, 158260, 254911, 217943, 117442, 16445, 151377, 126166, 385079, 294866,
    36629, 266334, 61595, 260845, 129940, 206228, 80432, 70738, 205869, 150933, 180451, 96268,
    30844, 180809, 116193, 300325, 163995, 101160, 200157, 67120, 310193, 43048, 279332, 35630,
    286176, 247756, 169805, 31073, 212726, 140397, 299557, 40957, 140423, 83544, 144111, 209286,
    201348, 144168, 167563, 344170, 212613, 209670, 171214, 83809, 113411, 343446, 65713, 228424,
    294381, 73972, 220447, 302562, 55554, 74232, 385168, 385148, 384650, 368730, 377538, 33341,
    114645, 381174, 240649, 134544, 285304, 378730]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [93899, 34310, 315669, 126913, 93949, 26628, 93981, 52555, 37536, 66781, 260653, 100668, 124424,
    340024, 108735, 34631, 69696, 310123, 42540, 94353, 43603, 193350, 147108, 34787, 34644,
    242107, 94400, 64038, 359, 10475, 340523, 123061, 205447, 268008, 106965, 247950, 94129,
    260667, 34518, 10129, 79147, 264, 61595, 139833, 107829, 109256, 205493, 53502, 277866,
    129886, 150701, 49137, 340876, 486, 27206, 311429, 272303, 64571, 247078, 944, 211463, 327117,
    53617, 210891, 95044, 48248, 101220, 222480, 124537, 42676, 95088, 220378, 266380, 94603,
    222184, 157807, 45362, 129940, 35128, 11540, 11329, 38085, 150788, 107070, 142173, 95121,
    196106, 140110, 79941, 112569, 226507, 12004, 206228, 79973, 168461, 123192, 12025, 11252,
    39632, 64940, 293943, 80102, 287234, 261044, 95240, 158260, 158419, 271379, 205869, 115727,
    127421, 260907, 12707, 187436, 178055, 175880, 35630, 14239, 181280, 299284, 299557, 132196,
    302677, 152032, 53948, 53966, 103491, 28467, 158207, 39390, 44052, 294032, 101570, 61796,
    161525, 5310, 70738, 129916, 169235, 242835, 268484, 290805, 136536, 147284, 199832, 130395,
    320450, 140235, 127533, 67120, 249730, 48287, 279332, 159091, 29689, 68676, 82086, 223594,
    303163, 242166, 82996, 16445, 300083, 286176, 61934, 39787, 56298, 302615, 164241, 200340,
    14960, 346259, 3070, 140397, 190118, 198610, 40957, 187206, 385079, 206042, 209286, 144120,
    295070, 164357, 36629, 139123, 31606, 346294, 144368, 179104, 65713, 47143, 294381, 54735,
    171127, 201479, 131509, 5647, 55554, 267214, 123514, 74241, 66479, 272043, 104738, 108358,
    150958, 300358, 95359, 28251, 136611, 63706, 95636, 163898, 284660, 12269, 46137, 127493,
    136519, 301871, 266872, 220406, 193939, 382680, 209004, 143012, 112414, 288087, 294145,
    193550, 103568, 180451, 96268, 35313, 180809, 116193, 45469, 222798, 206363, 373831, 217943,
    14787, 346245, 310193, 97521, 43048, 13900, 280451, 95744, 325730, 29645, 236531, 46826,
    384877, 151140, 2886, 177403, 71872, 81399, 346186, 178000, 35637, 247756, 236405, 151500,
    83054, 152184, 36321, 31073, 259251, 105348, 137029, 151377, 239656, 280378, 170831, 364426,
    147743, 188348, 181387, 347841, 312696, 84678, 131929, 293274, 118057, 273413, 241258, 83511,
    16757, 159280, 16775, 105505, 254718, 97997, 98013, 164634, 83544, 15258, 233791, 362169,
    31506, 201739, 168650, 271611, 169285, 385192, 131102, 15610, 4870, 171212, 15717, 113411,
    281626, 361646, 362001, 249785, 17306, 17327, 236949, 62418, 294706, 136892, 294356, 84048,
    290060, 30391, 117236, 317730, 212123, 205816, 327352, 16108, 228424, 211043, 256024, 48585,
    334918, 161647, 243361, 153597, 84258, 273284, 340682, 144825, 102425, 144892, 133225, 182277,
    32171, 86903, 368422, 295731, 32219, 367486, 47262, 385209, 360325, 348982, 209907, 274436,
    213610, 374291, 354439, 47350, 373994, 242552, 172091, 385231, 385246, 368471, 311338, 376471,
    384571, 330197, 253252, 179757, 306710, 7957, 219344, 168747, 99252, 33341, 385258, 358563,
    356244, 385271, 111013, 197534, 346527, 68052, 264803, 260451, 367210, 114645, 179289, 91122,
    328998, 297536, 174431, 227943, 276719, 24279, 307733, 248493, 307744, 204319, 204338, 385295,
    385311, 24541, 376918, 259552, 385325, 240649, 121984, 384756, 285304, 363578, 385334, 364278,
    234794, 269828, 93016, 385346, 61169, 373379, 142627, 350782, 126902, 377239]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [3, 35, 100643, 105, 48163, 93932, 10411, 124464, 27263, 69629, 78803, 310732, 10230, 208157,
    94454, 129693, 45405, 104191, 196404, 160746, 124454, 300220, 34447, 217531, 499, 317038,
    10765, 3723, 222246, 53422, 161230, 39504, 163794, 95622, 1198, 39662, 199714, 104425, 35858,
    39126, 150899, 61734, 70594, 260851, 311100, 124959, 112612, 303913, 12774, 29556, 200157,
    114995, 253915, 2663, 201642, 206460, 243344, 335601, 222993, 243910, 294866, 108859, 113499,
    85452, 31888, 218481, 82778, 29235, 200687, 143704, 56233, 97191, 5125, 348738, 385370,
    362655, 202094, 267329, 213526, 305494, 374334, 293703, 275087, 363162, 89512, 8037, 385390,
    328334, 259331, 89655, 366300, 366307]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [3, 49200, 35, 157737, 93932, 105, 100638, 208157, 10411, 45405, 27263, 48163, 10230, 217,
    124454, 129693, 112532, 252741, 112131, 370642, 150899, 61734, 39504, 39126, 163823, 52867,
    205697, 28544, 160800, 326669, 29556, 364393, 200157, 115003, 2659, 103618, 201642, 206460,
    252853, 209510, 228180, 335601, 243910, 218481, 132721, 84179, 56233, 227878, 293703, 384613,
    108112, 186182, 89512, 347254, 306810, 328334, 173309, 259331, 89655, 366300, 385398]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [49200, 63951, 100621, 157737, 37520, 100638, 69629, 78783, 48163, 37603, 94368, 34368, 196404,
    260684, 100722, 10230, 205427, 497, 243484, 34447, 161313, 124454, 272156, 94103, 128575,
    136208, 300220, 317038, 64579, 266334, 61734, 1716, 127399, 126166, 212726, 35834, 35858,
    39504, 161504, 1112, 1832, 176012, 3723, 150933, 200157, 35512, 222828, 252853, 384882, 2908,
    127792, 293233, 142284, 280089, 292473, 40309, 317776, 108071, 294866, 144474, 357840, 220447,
    43296, 38666, 361782, 347254, 142568, 329288]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [35, 100638, 93932, 78783, 69629, 157737, 48219, 63111, 34368, 34447, 111549, 310732, 78803,
    161230, 243484, 27255, 205427, 79044, 196404, 161313, 385418, 10765, 161795, 160746, 52638,
    270034, 177863, 123115, 69808, 317038, 176012, 127399, 136208, 39504, 95622, 150933, 36097,
    40620, 124959, 127758, 104922, 329631, 55804, 212726, 83477, 132780, 199714, 35858, 35056,
    39124, 72776, 112513, 279583, 35242, 39543, 198147, 189545, 1832, 80600, 44805, 1716, 288067,
    12774, 36207, 200159, 222828, 201642, 206460, 252853, 167308, 294110, 220820, 44261, 65450,
    83466, 138813, 140903, 36613, 294866, 170502, 36653, 162365, 195451, 220447, 385439, 200687,
    85525, 5131, 196794, 274034, 65802, 244829, 213526, 63548, 348964, 358115, 341759, 365353,
    362906, 363162, 38666, 259331, 366300, 366307, 330101, 91711, 354149, 385455, 385469, 175012,
    385483, 142568, 238854]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [49200, 111281, 100621, 166778, 48123, 34365, 108708, 34368, 66783, 188, 149, 10212, 129139,
    49228, 37603, 103100, 10172, 311023, 235266, 53430, 205386, 26900, 300220, 175716, 45169,
    106965, 26724, 10423, 34690, 128483, 53422, 69903, 27308, 37676, 43708, 69917, 157831, 140003,
    277818, 34604, 111559, 68306, 115630, 136273, 10588, 10736, 193443, 298944, 346677, 37863,
    28304, 10527, 27662, 10700, 125570, 266428, 286893, 281612, 346688, 205493, 39495, 93987,
    303869, 247957, 247976, 361410, 208513, 161350, 139939, 377300, 319333, 351558, 243495,
    282355, 11532, 28434, 908, 199618, 335509, 312822, 139900, 35242, 125664, 189120, 27667,
    108798, 49151, 150831, 267665, 70738, 198446, 289952, 222539, 150460, 79683, 299127, 185753,
    226507, 266605, 44018, 282190, 52858, 67002, 79718, 1398, 35211, 1112, 150875, 112573, 188393,
    158419, 103491, 70686, 70788, 168461, 12322, 52867, 49932, 70594, 269917, 150912, 35988,
    61734, 39619, 268209, 150962, 293874, 37911, 70540, 123528, 169673, 312186, 82114, 189336,
    198567, 117442, 128821, 270765, 187107, 80600, 311119, 226764, 46335, 74298, 13900, 28940,
    316123, 112692, 178955, 96423, 82076, 44839, 96459, 113086, 71912, 196443, 209549, 14193,
    136484, 151529, 291590, 110081, 72131, 236447, 304090, 61796, 81803, 261320, 39709, 271512,
    114969, 346714, 320633, 67113, 186365, 46347, 54322, 247098, 62222, 290132, 117980, 82321,
    240970, 300610, 71979, 326894, 71995, 322009, 279900, 140175, 170735, 301833, 95932, 270108,
    80851, 223643, 143120, 73107, 209595, 130251, 29532, 252771, 193673, 209063, 12866, 320651,
    285688, 67381, 340938, 325730, 48287, 206489, 12438, 229446, 29785, 169747, 243777, 43102,
    320034, 261297, 12586, 211996, 46193, 4263, 40940, 170374, 322774, 310239, 31368, 117026,
    50995, 4622, 255948, 73859, 163247, 45561, 179566, 294858, 43277, 209313, 309185, 209343,
    300709, 131351, 137616, 5043, 67333, 63517, 337915, 354845, 74145, 2562, 151292, 321359,
    201015, 113052, 243611, 351894, 136739, 331057, 50151, 201711, 181309, 103740, 107380, 372228,
    317829, 124682, 36441, 14351, 254952, 16502, 130644, 316141, 190032, 292480, 221388, 143236,
    143263, 15146, 31225, 137204, 3043, 302627, 82580, 107454, 338113, 302162, 249765, 143349,
    181387, 190118, 222954, 338249, 3116, 83467, 72457, 102144, 195877, 280817, 105507, 236849,
    111594, 4415, 255329, 285753, 50181, 125963, 118090, 175956, 200425, 3260, 132053, 291611,
    65591, 229582, 200498, 117830, 325044, 3281, 167214, 218057, 105090, 3316, 212375, 137483,
    65639, 98118, 85787, 67564, 109033, 304565, 304902, 179598, 149290, 171214, 56461, 151984,
    189922, 14565, 255004, 110280, 229974, 259725, 343872, 65689, 281630, 229841, 152867, 290097,
    346079, 152887, 372501, 31718, 166438, 153499, 294663, 63785, 331419, 226707, 208952, 206801,
    31799, 55510, 194319, 140558, 201479, 17715, 62020, 62046, 337381, 287000, 38564, 152126,
    331651, 81503, 278062, 170782, 294752, 151634, 194135, 130697, 131724, 303256, 300457, 164551,
    228372, 73366, 300126, 127470, 143365, 189849, 3164, 162194, 181411, 281032, 16851, 212069,
    195902, 185990, 186009, 15293, 117776, 49832, 105040, 300531, 68729, 105083, 167226, 159481,
    164671, 56429, 131140, 132238, 313121, 360539, 29105, 233807, 343460, 14632, 17413, 369272,
    140976, 46651, 38492, 55485, 117258, 286286, 363955, 200719, 206180, 30603, 50374, 228571,
    153891, 274972, 288964, 360580, 288997, 172424, 293701, 162552, 385490, 163499, 296518,
    306329, 385511, 278372, 7419, 75511]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [21268, 271821, 189215, 88560, 251864, 7508, 318324, 165053, 385524, 251920, 385550, 385553,
    346973, 44450, 385581, 385598, 385602, 377524, 347023, 384930, 221308, 154575, 385623, 347024,
    180084, 361714, 336266, 267784, 119780, 361748, 383925, 231619, 89128, 203096, 345344, 377362,
    385645, 385652, 296788, 275566, 275569, 192364, 289271, 119984, 311004, 347933, 275691,
    347145, 120108, 347189, 347212, 347221, 161666, 159929, 249864, 178521, 347254, 306810,
    129577, 374357, 385664, 385682, 385697, 120270, 59334, 357046, 22646, 329785, 385714, 173478,
    347295, 385728, 22715, 215210, 385745, 128168, 320978, 302053, 352989, 89903, 379578, 385768,
    347337, 215272, 347363, 311897, 381088, 351268, 173657, 66708, 110944, 106578, 349437, 342016,
    307008, 22940, 90228, 369960, 347404, 293596, 348285, 160009, 51675, 8644, 385784, 292751,
    177168, 347494, 245989, 347514, 241729, 381115, 173987, 8906, 203469, 347529, 8927, 375731,
    342271, 249195, 347551, 155889, 347580, 373134, 318639, 343616, 197369, 238517, 347610,
    384696, 314252, 347647, 192972, 90789, 380048, 316512, 373790, 347658, 291977, 9354, 106620,
    189056, 321100, 156172, 311566, 269326, 165366, 174317, 373871, 312575, 343819, 62723, 340572,
    23978, 257594, 174356, 62756, 225451, 385800, 312660, 197184, 385810, 307622, 342509, 324475,
    208426, 91371, 340613, 347721, 250091, 314290, 385118, 361581, 385832, 366444, 234598, 77248,
    373268, 340387, 347802, 384246, 358901, 347827, 385852, 385862, 91818, 385874, 156698, 24718,
    174761, 284247, 377463, 385892, 342569, 138247, 77711, 385914, 301298, 104000, 156798, 307952,
    342585, 259147, 383273, 342607, 111124, 168200, 277002, 269378, 77932, 129627, 373672, 238644,
    318923, 385931, 174945, 384783, 291440, 219783, 42274, 246654, 321928, 384792, 122078, 92333,
    299913, 238746, 25111, 238763, 314523, 363593, 142570, 373716, 298123, 368204, 134779, 353500,
    221895, 258031, 247631, 134848, 146618, 134939, 336984, 64308, 319014, 240303, 25539, 385936,
    317251, 385956, 385969, 314612, 308308, 141693, 233019, 385999, 320000, 386014, 359139,
    277424, 345994, 319077, 329288, 356619, 135382, 386026, 308522, 160536, 165794, 208010,
    386046, 150233, 353659, 386055, 106877, 146998, 233412, 34268, 100505, 379402, 106891, 357685,
    34277, 239433, 359859, 157530, 136153, 142025, 78668, 240414, 271309, 26540, 136187, 229014]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [30, 315666, 114800, 157737, 63079, 52555, 48163, 34518, 66902, 64503, 78847, 217, 101045, 248,
    161391, 108743, 38896, 260653, 252741, 128468, 94048, 10411, 68984, 10230, 34706, 49308, 280,
    260685, 10473, 10432, 293640, 298914, 48228, 412, 486, 148655, 272227, 42677, 52795, 27263,
    44554, 239556, 293814, 136225, 293781, 312790, 100845, 370642, 126931, 49445, 312803, 107876,
    79611, 312131, 103196, 26853, 63986, 64552, 150701, 211438, 94531, 158924, 166973, 235421,
    185738, 348600, 199648, 27276, 34471, 48946, 28569, 161374, 107919, 299136, 39332, 37758,
    268253, 108810, 158252, 284660, 197543, 166002, 199552, 111828, 163747, 123181, 68517, 112330,
    5306, 95428, 123115, 79672, 127278, 11400, 39433, 279844, 63719, 28336, 70510, 310441, 112532,
    95636, 39143, 104618, 205841, 291327, 11806, 250295, 80546, 44052, 158140, 1709, 108898,
    158316, 286959, 103618, 294300, 49764, 317644, 2036, 72968, 199892, 109712, 100899, 12219,
    35185, 12230, 49915, 196106, 28368, 147420, 300278, 150892, 28679, 35262, 63706, 161337,
    169227, 125788, 36023, 79973, 39662, 44105, 104807, 310181, 168494, 69457, 189728, 68676,
    107209, 48342, 293513, 240417, 107349, 38289, 373563, 130052, 67474, 169958, 81560, 317658,
    15296, 43199, 150109, 181487, 53133, 244106, 170956, 181059, 236890, 131050, 295049, 319499,
    68759, 85253, 170566, 259288, 218481, 16347, 5276, 322827, 267214, 95468, 136321, 71516,
    150715, 69441, 158237, 150899, 2294, 169597, 1198, 158401, 260851, 29299, 229412, 175870,
    71254, 28846, 168884, 127429, 2030, 71299, 270911, 54400, 116313, 209499, 200193, 223585,
    2903, 62253, 300426, 226811, 13144, 201135, 40077, 81404, 242166, 163140, 351644, 250146,
    170179, 143074, 261383, 54547, 335592, 239638, 107424, 304768, 348079, 167465, 242375, 131957,
    17975, 212033, 294578, 107479, 16809, 36512, 244081, 312200, 206021, 159412, 85696, 198254,
    55209, 233790, 346554, 105109, 85749, 4809, 344248, 108081, 313023, 167238, 152752, 167595,
    309217, 319354, 85194, 144293, 85206, 47054, 294938, 211148, 143620, 206761, 279412, 181152,
    250728, 208547, 320732, 84078, 239932, 16087, 54707, 158859, 105172, 313052, 260635, 16197,
    235504, 348153, 340803, 101514, 50397, 313137, 368471, 369030, 296569, 32872, 154380, 283467,
    220649, 386066, 345206, 7772, 386087, 386100, 172877, 348438, 119772, 345321, 374347, 173094,
    183700, 51493, 371208, 173257, 186182, 385390, 183898, 188885, 108134, 355087, 370050, 41934,
    184456, 369234, 260411, 386126, 373213, 276604, 318771, 225428, 204128, 318828, 165483, 91336,
    249262, 174588, 77264, 297774, 350657, 216271, 307827, 355106, 216550, 345700, 238723, 373700,
    253485, 240915, 232812, 259012, 78228, 122102, 386139, 157005, 138947, 373819, 373749, 321616,
    160416, 373876, 370484, 291243, 351455, 93028, 302136]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [267835, 93951, 38763, 93932, 157875, 301759, 104048, 64490, 66344, 34779, 267995, 112121,
    28032, 105261, 78788, 199, 107956, 205662, 310164, 195236, 42540, 26847, 43713, 180223, 27450,
    139825, 38871, 79035, 308885, 764, 220129, 299034, 243344, 117180, 277867, 115757, 196015,
    28509, 53829, 1264, 11689, 300358, 30709, 95622, 129899, 158260, 28410, 303711, 151050, 71119,
    228341, 300604, 115028, 367341, 187611, 239591, 29000, 159137, 46385, 142154, 335601, 304469,
    163576, 65153, 66807, 68716, 115122, 151823, 118115, 200538, 272955, 268449, 15963, 31780,
    31837, 251697, 172586, 183293, 319780, 346199, 76871, 368802, 203568, 199330, 297536, 346420,
    174454, 240649, 308140, 333376, 373319, 329336]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, 8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [267835, 93951, 38763, 93932, 37522, 157875, 301759, 49505, 314906, 64490, 157851, 79035, 34779,
    28032, 150755, 105261, 199, 205662, 310164, 112163, 78788, 43713, 34912, 180223, 277867,
    80541, 280392, 42868, 198476, 45198, 94368, 42834, 308885, 27881, 1264, 288041, 107956,
    109401, 71119, 187611, 139123, 26847, 272092, 104739, 115757, 196015, 53829, 11689, 293034,
    28410, 299012, 37982, 124623, 235424, 299034, 373829, 222617, 279338, 299412, 29000, 159137,
    315606, 243344, 166299, 163576, 41020, 30120, 115122, 151823, 200538, 168658, 304913, 361428,
    152929, 374190, 372899, 312498, 58815, 368802, 203568, 174454, 193202, 122134, 386144, 373319,
    329336, 298441]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, 8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [93932, 37522, 301759, 157851, 228, 48451, 340031, 49505, 279246, 100732, 64490, 157770, 79035,
    34779, 195236, 28032, 34564, 280392, 105261, 78788, 310164, 112163, 104074, 43713, 94103,
    80541, 158124, 299012, 123219, 42868, 37982, 205662, 45198, 94368, 42834, 66328, 27881,
    272156, 53966, 104739, 12254, 288041, 107958, 365071, 279338, 169737, 308885, 272092, 53948,
    53829, 11689, 124600, 293034, 123184, 1784, 28260, 235424, 299034, 165844, 158327, 35564,
    115028, 322312, 242150, 29739, 159137, 142154, 158338, 3070, 178289, 41020, 30120, 181470,
    115122, 118115, 73917, 168658, 85068, 139123, 294907, 304913, 361428, 55468, 144474, 132694,
    228067, 31949, 374190, 254806, 172556, 172616, 338740, 259859, 58815, 336494, 156021, 187335,
    207799, 60532, 340347, 384235, 314571, 378608, 384390, 329336, 298441]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, 8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [267835, 93951, 37522, 104048, 42540, 220107, 34779, 157780, 42762, 195236, 104074, 267995,
    105261, 78788, 26847, 10734, 12004, 189275, 27450, 42834, 66344, 94103, 180223, 308885, 764,
    272156, 30709, 42868, 112163, 199503, 53966, 53829, 187611, 205751, 142154, 178289, 181466,
    45198, 43713, 66328, 272092, 53948, 115757, 35043, 300358, 293034, 158124, 158260, 28410,
    226548, 28260, 151050, 260907, 373829, 294183, 35564, 279338, 367341, 167357, 95906, 170024,
    3070, 335601, 320665, 109010, 159294, 163576, 65161, 66807, 115122, 151823, 118115, 131098,
    139123, 304913, 17306, 178194, 144474, 251711, 172616, 368802, 156021, 187335, 240649, 345756,
    386168, 378608, 384390, 329336]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, 8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [16, 315666, 114800, 157737, 38773, 52555, 37522, 66902, 301759, 27080, 248, 157770, 64503,
    101045, 280, 100732, 108743, 26847, 279246, 340031, 128468, 49505, 252741, 157851, 94048,
    45198, 34471, 49293, 49308, 260653, 69808, 260685, 412, 68984, 37644, 64490, 79045, 10432,
    79035, 239556, 104359, 293640, 28032, 42677, 293814, 27263, 293781, 126931, 43713, 44554,
    259226, 211438, 108728, 34912, 373543, 79437, 312803, 43658, 49445, 272156, 322198, 107876,
    148655, 27881, 312131, 64552, 94368, 94479, 63986, 107919, 42834, 34779, 291327, 70364,
    235421, 912, 185738, 205662, 109401, 293034, 158924, 198476, 80284, 150665, 220117, 310164,
    112163, 166002, 199552, 129832, 127278, 94103, 124600, 107958, 104618, 169506, 115903, 11806,
    220752, 49537, 70290, 160711, 37758, 70767, 80541, 49644, 125788, 280392, 37982, 124623,
    299136, 79672, 111828, 66328, 268253, 11689, 158124, 229064, 112330, 299012, 150755, 158140,
    28571, 42868, 197543, 108898, 250295, 169737, 54547, 142984, 104739, 80344, 53829, 80546,
    49915, 28359, 288041, 300278, 52883, 29280, 169227, 158277, 272342, 1784, 284660, 36023, 5306,
    205841, 151050, 29299, 235424, 165844, 158316, 13749, 168494, 127429, 69457, 186896, 261160,
    103618, 294300, 186389, 279338, 17760, 72968, 2903, 38289, 81404, 373563, 159137, 66496,
    48543, 49816, 164213, 38369, 222259, 315606, 50777, 142352, 166299, 309108, 321296, 241148,
    132281, 132302, 68759, 310271, 85253, 227971, 309251, 165890, 272092, 95468, 136321, 71516,
    69441, 158237, 112532, 1198, 158401, 115915, 272418, 108379, 39143, 79973, 311100, 229412,
    175870, 261543, 180595, 168884, 2739, 151109, 189728, 54400, 209499, 200193, 223585, 343402,
    300426, 109522, 226805, 2951, 194075, 107349, 242150, 29739, 13144, 82245, 109712, 242166,
    163140, 261383, 142969, 280089, 130052, 109747, 81560, 130517, 239638, 137029, 304426, 244246,
    348079, 178289, 338149, 131905, 84696, 294578, 163576, 41020, 229519, 36512, 68457, 30120,
    181470, 150109, 248045, 206021, 72616, 139507, 41120, 170956, 85696, 55209, 346554, 105109,
    241396, 15617, 313023, 338279, 200582, 139123, 294907, 348528, 309217, 319510, 319354, 117125,
    361428, 143620, 98267, 279412, 152929, 123434, 97100, 84078, 239932, 54707, 211043, 158859,
    105172, 84172, 41299, 235504, 386185, 348155, 137694, 50397, 31949, 16326, 16356, 325326,
    74204, 369822, 166498, 119259, 374190, 369030, 373844, 167843, 172556, 352800, 231267, 286333,
    281519, 154380, 220649, 289078, 386066, 21605, 338740, 306453, 386196, 154525, 386100, 58815,
    37124, 336296, 176428, 290496, 186182, 108134, 336494, 192875, 370050, 386221, 234505, 215858,
    195144, 373213, 193202, 156496, 60532, 249262, 174588, 386237, 340347, 77272, 386255, 342700,
    374415, 216733, 285304, 373700, 253485, 232812, 259012, 374391, 60803, 314571, 386139, 25321,
    232849, 157005, 322185, 351455]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [93951, 93932, 63079, 217, 48163, 38896, 44732, 10230, 157875, 34706, 488, 39421, 26853, 70080,
    161391, 158252, 95636, 150701, 124454, 10473, 308885, 103196, 370642, 100899, 68517, 300268,
    63719, 291531, 199892, 244106, 168658, 272227, 103036, 64769, 272042, 150715, 1264, 108810,
    196106, 310439, 28368, 161337, 28410, 1675, 103207, 40574, 299034, 71119, 209468, 2700,
    116313, 15296, 137388, 229567, 312200, 115122, 367384, 85749, 335648, 167238, 152752, 144293,
    304913, 211148, 294944, 55468, 132694, 38067, 16347, 183700, 328302, 188885, 355087, 203568,
    9287, 347696, 350657, 122134, 345859, 160416, 370484, 373319, 329336]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, 8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [26577, 195200, 93932, 63079, 48806, 44732, 157875, 160763, 150283, 486, 71091, 34706, 27889,
    160774, 259163, 39421, 310439, 27441, 198424, 37652, 26853, 208116, 150836, 108810, 64921,
    107179, 10473, 547, 370642, 64769, 158252, 68517, 266554, 40574, 158496, 104879, 199892,
    312200, 164651, 244106, 167238, 79093, 103036, 308885, 103196, 28368, 196119, 161337, 66984,
    1675, 103207, 2700, 291531, 112719, 101914, 248951, 273444, 247128, 273163, 115122, 85749,
    55997, 320126, 211148, 132694, 38067, 36842, 220941, 119713, 346467, 183700, 328302, 203622,
    347696, 386266, 370484, 373321]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, 8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [26577, 100648, 195200, 63079, 63060, 44732, 123053, 42571, 64479, 34706, 228, 10451, 69360,
    107179, 42632, 259163, 198424, 157786, 300228, 1261, 310439, 158252, 27441, 150283, 547,
    64769, 266554, 125688, 255599, 189264, 40574, 823, 235144, 13771, 273163, 335648, 272227,
    208116, 12254, 196093, 161533, 64921, 63719, 50439, 158496, 112719, 14068, 101914, 84796,
    273444, 247128, 190221, 167238, 85068, 132694, 38067, 36842, 74102, 119713, 346467, 355087,
    293365, 166676, 347696, 99965]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, 8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [100648, 93932, 48451, 48163, 64479, 228, 34706, 10473, 486, 104074, 48236, 208116, 95636,
    266554, 108810, 125688, 235144, 370642, 12254, 158252, 68517, 161533, 123219, 40574, 136427,
    71656, 199892, 244106, 167238, 272227, 103196, 53966, 100899, 28368, 123184, 161337, 64921,
    63719, 82860, 50016, 115028, 112478, 112719, 142154, 101914, 3070, 15296, 312200, 115122,
    85749, 98135, 152752, 85068, 164677, 144293, 304913, 208547, 144474, 132694, 16347, 254806,
    88670, 119713, 346467, 183700, 355087, 187335, 350657, 77968, 43498, 386281, 92495, 378608,
    345859, 384421]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, 8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [26577, 16, 315666, 157737, 195200, 100648, 37522, 52555, 157770, 248, 228, 301759, 64479, 280,
    108728, 100732, 340031, 45198, 69808, 34706, 69360, 101047, 49308, 157851, 107179, 49293,
    68984, 10432, 27929, 37644, 79045, 94103, 208116, 310152, 64552, 293814, 49505, 293781, 42677,
    211438, 64503, 126931, 42632, 49445, 300228, 128468, 259226, 63986, 322198, 79437, 272227,
    310164, 199552, 94479, 208702, 205662, 107919, 66328, 34779, 27441, 109401, 112163, 49537,
    70767, 293034, 255599, 220117, 160711, 272092, 53966, 80344, 125688, 40574, 235144, 80541,
    28359, 123192, 266554, 158958, 150703, 2036, 94368, 104739, 80546, 12254, 288041, 158124,
    29280, 115915, 104618, 124623, 161374, 250295, 49766, 158327, 317644, 72968, 208467, 139033,
    72776, 53829, 112547, 158401, 161533, 64921, 112330, 151050, 108906, 50439, 13749, 158496,
    69457, 280451, 272772, 340643, 107349, 112478, 112719, 351644, 82283, 101914, 142984, 209217,
    72515, 84796, 107519, 248045, 200465, 159412, 268437, 201338, 190223, 15617, 132281, 313023,
    132302, 98150, 309217, 319354, 85171, 227971, 279412, 16055, 126372, 31949, 113562, 260845,
    64888, 158273, 272418, 115838, 80432, 42868, 311100, 229412, 158316, 82860, 12839, 71656,
    197627, 222808, 168494, 261543, 180595, 127429, 54135, 294300, 292399, 279338, 384877, 14908,
    115028, 329636, 288183, 194075, 242150, 109712, 360445, 163140, 14068, 158631, 80840, 48543,
    164213, 123371, 268376, 43199, 273123, 247128, 4440, 359344, 181470, 4684, 198254, 137446,
    82699, 36653, 113405, 98135, 158820, 304587, 338279, 85068, 294907, 164677, 369550, 116529,
    85194, 304913, 361428, 36780, 281706, 143622, 98267, 229863, 205764, 123432, 196656, 208547,
    117877, 320732, 239932, 222691, 144474, 327341, 139542, 16108, 132694, 69262, 158859, 105172,
    16197, 228067, 36842, 137694, 271432, 165890, 74205, 74581, 170613, 347891, 154380, 251884,
    289078, 88670, 192064, 386196, 358480, 252075, 386100, 119713, 22053, 348197, 110787, 346467,
    336296, 347909, 386292, 176428, 125059, 275850, 225120, 107644, 386308, 343716, 336494,
    367977, 59739, 355087, 293365, 289471, 156021, 364901, 210353, 203622, 187335, 386326, 318678,
    215858, 195144, 260418, 348572, 302083, 386336, 386367, 48391, 193202, 207799, 380930, 60532,
    174588, 386237, 99965, 340367, 361172, 349864, 386381, 24478, 350657, 315646, 386394, 314571,
    386139, 232849, 78384, 146659, 378608, 345859, 61070, 321616, 384421, 386415, 350872, 302136,
    239179, 34104]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [38773, 48451, 66902, 27080, 252741, 195236, 34471, 44554, 104359, 486, 150057, 48163, 34912,
    293640, 312131, 107958, 43712, 48236, 370642, 185738, 78847, 27263, 412, 195991, 158924,
    299136, 111828, 280437, 161451, 104074, 107876, 27881, 103196, 268253, 108810, 158252, 300278,
    95636, 299012, 28571, 235421, 11806, 220752, 167238, 11689, 45236, 112532, 28251, 229064,
    161337, 169227, 70610, 125780, 37982, 29299, 222798, 168884, 200193, 223585, 29739, 81404,
    222259, 150109, 206021, 346554, 105111, 68759, 97100, 84172, 325326, 172556, 231267, 386426,
    386447, 290496, 231728, 192855, 386221, 234505, 249262, 298380]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [38773, 63079, 63060, 66902, 48806, 123053, 42571, 93962, 111811, 198424, 157780, 34473, 150283,
    10451, 293640, 1261, 312131, 27263, 108743, 412, 34912, 44548, 180212, 107958, 189264, 220752,
    78847, 69441, 268253, 52883, 49644, 299012, 158924, 104134, 315599, 13771, 17760, 223585,
    81404, 555, 27881, 11689, 45236, 104444, 123213, 70610, 1784, 53756, 125780, 37982, 29299,
    235421, 168884, 200193, 29739, 239824, 273444, 273163, 150109, 56444, 144463, 97100, 84172,
    131421, 74102, 325326, 172556, 154525, 37124, 386447, 192855, 386452, 234505, 168813, 166676,
    249262, 166753, 157005]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [38773, 63079, 63060, 45163, 123053, 48806, 42571, 108743, 78921, 111811, 93962, 157780, 44548,
    10451, 150057, 195236, 34912, 79129, 34910, 27688, 220752, 10332, 180212, 1261, 107958, 78847,
    150281, 104134, 315599, 13771, 38236, 81404, 206719, 317628, 412, 555, 27881, 163357, 268253,
    95195, 123213, 198637, 37982, 310181, 223173, 303141, 200193, 161907, 158181, 107372, 239824,
    273163, 150109, 17027, 168661, 256099, 84172, 325326, 172556, 154525, 90824, 386464, 386452,
    168813, 197171, 248508, 210466, 166753, 108682]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [63056, 45163, 48451, 48806, 93962, 252741, 108743, 157780, 10451, 48163, 195236, 486, 150057,
    220752, 34564, 293640, 180212, 1261, 1217, 27688, 78847, 555, 28251, 49590, 185736, 280437,
    161451, 94015, 163357, 46694, 158103, 95636, 158924, 227849, 104134, 315599, 168661, 167238,
    27881, 69441, 45236, 123213, 37982, 29299, 10969, 235421, 95286, 222798, 277928, 223173,
    179338, 200193, 236556, 158181, 101886, 239824, 151603, 273163, 206021, 30247, 256099, 178169,
    179132, 163961, 231267, 172877, 386490, 315417, 386464, 168813, 207702, 197171, 249262,
    204378, 386506, 298380, 100328]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [16, 157737, 100648, 48451, 48163, 37522, 157770, 52570, 108728, 45198, 100732, 195236, 78847,
    101047, 161383, 157851, 298914, 252741, 178925, 26847, 107829, 43712, 94368, 205416, 104074,
    48236, 34564, 486, 42677, 34706, 293640, 280, 308861, 239556, 272227, 52795, 64595, 49445,
    10734, 27929, 107876, 63986, 370642, 150305, 150057, 43658, 303047, 53966, 293034, 161374,
    111828, 148655, 195795, 123219, 235421, 205662, 124454, 66328, 34779, 195991, 211438, 112163,
    11806, 94103, 53948, 12219, 158252, 1198, 158924, 127278, 108810, 28251, 95636, 258386,
    272156, 53829, 12254, 28359, 112532, 158124, 169597, 161525, 70998, 44796, 369469, 260845,
    288041, 226548, 28260, 44105, 266915, 280437, 115028, 35027, 30709, 45236, 49915, 44052,
    196106, 28679, 46694, 112547, 63706, 161337, 112330, 115838, 79973, 29299, 326669, 222798,
    103618, 344048, 163116, 250295, 82916, 29645, 71872, 39781, 322582, 142289, 81560, 241334,
    309108, 73917, 163275, 16347, 123192, 140110, 80412, 80432, 211072, 158316, 35512, 222808,
    82870, 126075, 294296, 292399, 151105, 35564, 279338, 201029, 169694, 2886, 293233, 329636,
    300426, 29739, 38289, 151474, 143074, 167357, 164213, 31045, 67474, 142154, 271422, 3070,
    178289, 319378, 74412, 131905, 190139, 189868, 278170, 117712, 68699, 370716, 110177, 380024,
    201338, 295049, 319499, 15617, 3516, 319354, 85194, 227971, 279412, 16055, 126372, 132692,
    69248, 105172, 233969, 228067, 137694, 16356, 68808, 113562, 72939, 71299, 177373, 242150,
    109712, 163140, 280089, 101886, 40214, 348079, 362048, 304463, 311627, 167465, 128926, 222970,
    126186, 223439, 223020, 130802, 40997, 107477, 16809, 65161, 311169, 109598, 15296, 248045,
    206021, 268199, 170956, 243962, 346554, 351657, 344248, 132281, 98135, 167238, 158820, 85068,
    139123, 189915, 178169, 187128, 326871, 304913, 47054, 38471, 226949, 98267, 208547, 117877,
    55468, 325303, 144474, 113513, 313052, 5131, 208967, 50397, 31949, 278253, 149403, 119174,
    254806, 231145, 172616, 58303, 251939, 196955, 384914, 7590, 345206, 172877, 381473, 312533,
    275771, 328282, 183941, 386308, 59358, 59468, 186977, 386513, 347441, 360897, 363916, 173927,
    386535, 367977, 355087, 386558, 386574, 293365, 188977, 386578, 307221, 41934, 342306, 156021,
    210353, 60027, 187335, 297407, 386126, 215858, 215883, 361079, 386603, 225333, 197171, 361883,
    297642, 380930, 236227, 339523, 60532, 249262, 174578, 348335, 366450, 297748, 386611, 386381,
    350657, 385021, 24514, 386635, 234677, 77968, 134544, 216707, 386281, 386651, 252359, 241984,
    373700, 386394, 92552, 60786, 314571, 386139, 386506, 378608, 373749, 204666, 61070, 217024,
    384421, 298420, 329336, 298441, 163335, 239179, 25909, 100328, 66271, 281363, 175535, 386666,
    286661, 241955]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [315666, 114800, 37536, 78788, 52555, 10001, 34518, 66902, 64503, 260653, 42540, 128468, 157780,
    129708, 49304, 44554, 293781, 10411, 126931, 312790, 10473, 94048, 220107, 10432, 161293,
    28336, 105261, 291327, 185738, 199648, 12004, 28569, 197543, 189275, 764, 103196, 229064,
    205841, 27450, 79672, 94531, 35185, 268253, 300278, 11064, 36023, 39662, 107919, 46073,
    229412, 266941, 317644, 2036, 199892, 107424, 268376, 136321, 123181, 49579, 12230, 150892,
    29280, 35128, 1159, 1832, 68517, 169227, 205837, 39143, 48946, 167019, 222500, 11400, 270911,
    107209, 2903, 205751, 95906, 169958, 242375, 294578, 36512, 111609, 105109, 85749, 152792,
    17306, 178194, 143620, 136891, 84078, 239932, 54707, 158859, 260635, 16197, 218481, 340803,
    62053, 267455, 348429, 7772, 386100, 348026, 51493, 306799, 231805, 315417, 216550, 345708,
    285304, 345756, 386168, 259012, 138947, 321616]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [315666, 52555, 66902, 34518, 64503, 260653, 128468, 27263, 64490, 340031, 100793, 42834, 49293,
    49308, 68984, 44554, 69808, 228, 293781, 312790, 10473, 49505, 94048, 126931, 10432, 310152,
    208467, 248, 412, 259226, 64552, 293814, 310164, 27881, 235445, 338032, 104359, 291327,
    199648, 301759, 34471, 208116, 103196, 70767, 104618, 197543, 185738, 299136, 49764, 300278,
    229064, 280392, 28571, 107919, 235424, 235144, 322198, 272092, 123181, 29280, 158401, 36023,
    5306, 40574, 260993, 199552, 79672, 82860, 317644, 2036, 340643, 48543, 209217, 104739,
    136321, 150715, 268253, 11689, 11039, 64888, 68517, 169227, 64921, 227849, 129832, 229412,
    28846, 186896, 158327, 200193, 107209, 17760, 72968, 2903, 199892, 107349, 81404, 35625,
    351644, 169958, 244246, 304768, 242375, 294578, 105502, 41020, 268376, 150109, 41099, 105111,
    85749, 200578, 294907, 152792, 361428, 143620, 320732, 239932, 139542, 54707, 158859, 16197,
    84172, 340803, 154380, 283467, 220649, 386426, 88670, 386196, 386100, 22053, 336494, 289471,
    318678, 373213, 207799, 349864, 285304, 232812, 259012, 321616, 302136]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [315666, 37536, 45163, 93962, 157780, 129708, 266334, 128468, 100793, 49308, 340031, 64479,
    286002, 68984, 228, 279246, 293781, 10432, 70091, 49505, 126931, 163357, 208467, 208116,
    157977, 42632, 259226, 291327, 189275, 185736, 27688, 277841, 248562, 70767, 104618, 109390,
    49248, 94015, 74285, 227849, 255599, 180268, 107919, 235424, 95286, 235144, 317644, 101914,
    139033, 11979, 11064, 115821, 49590, 260993, 46073, 82860, 50439, 14908, 272772, 48543,
    123681, 143147, 102189, 15717, 164677, 152069, 104739, 123180, 12230, 150888, 29280, 1832,
    169227, 64921, 103316, 1805, 129832, 300392, 97541, 280451, 355302, 61901, 384877, 236556,
    35625, 14068, 351644, 28995, 158181, 256049, 229370, 116431, 55785, 41020, 66562, 268376,
    259392, 316552, 243178, 137446, 4808, 30247, 152792, 351677, 117106, 116529, 361428, 47067,
    281706, 205764, 112840, 158859, 16197, 340803, 179132, 282712, 206214, 254133, 323695, 88670,
    192064, 386196, 386678, 183568, 363115, 119713, 336494, 315417, 384823, 318678, 302083,
    315646, 216551, 92183, 371255]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [114800, 37536, 45163, 10411, 10001, 128468, 340031, 93962, 157780, 129708, 49304, 127364,
    208467, 228, 220107, 312791, 70091, 286002, 157977, 49505, 266334, 100793, 163357, 61595,
    94015, 277866, 280774, 70759, 12004, 105261, 185736, 104342, 381646, 235445, 248562, 52683,
    74285, 227849, 189275, 163747, 49248, 94531, 142163, 1159, 34905, 282345, 107919, 11375,
    95286, 327154, 49579, 161411, 11064, 1832, 36023, 49590, 222500, 46073, 82860, 199892, 383512,
    95906, 222258, 31073, 107424, 102189, 281706, 206214, 104739, 123180, 150888, 35128, 205837,
    64921, 103316, 167023, 61774, 266941, 179338, 61901, 384877, 270911, 167283, 158181, 158631,
    142984, 181401, 343413, 140423, 66562, 72506, 262103, 117752, 36512, 84860, 151794, 111609,
    35738, 85749, 152617, 309034, 291705, 294866, 152809, 61981, 178194, 140949, 112840, 260635,
    302563, 150117, 206194, 282712, 119627, 88670, 363115, 347078, 306799, 380833, 257461, 260384,
    315417, 384823, 203920, 342416, 121360, 207799, 204192, 246399, 248493, 216550, 298107,
    146828, 375824, 372156, 138673, 386689, 385070, 160625]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [49200, 30, 100648, 45163, 48451, 157770, 48163, 93962, 78847, 69686, 44733, 160727, 49505,
    279246, 27272, 52570, 157851, 150241, 311023, 195236, 157815, 45198, 157780, 94368, 100793,
    235276, 94290, 100660, 34419, 100732, 49248, 49308, 34694, 286002, 260746, 124454, 228,
    199386, 45169, 280, 497, 272227, 140003, 27194, 66374, 37761, 303047, 316923, 211438, 37710,
    109290, 258427, 39495, 163357, 239558, 272256, 63986, 49445, 125664, 80177, 208702, 199710,
    266561, 185736, 289952, 289989, 258386, 180268, 27688, 112163, 150669, 112062, 11389, 180312,
    139939, 95286, 235144, 229287, 112500, 123180, 46694, 158958, 46073, 12309, 267665, 280357,
    235424, 104739, 291510, 28251, 115933, 168457, 140332, 115838, 43895, 150715, 12254, 80366,
    28361, 123213, 80412, 67002, 44796, 79539, 266483, 242861, 30717, 1591, 150888, 115821,
    161533, 272170, 1805, 66468, 100998, 254484, 266585, 288041, 74285, 227849, 150912, 70937,
    293034, 70540, 123192, 61791, 140110, 80432, 150633, 261320, 179385, 217943, 179338, 222808,
    12973, 338073, 169722, 2179, 2886, 329636, 71437, 116431, 123681, 112272, 37911, 176860,
    300392, 258461, 271512, 114969, 109511, 300325, 277928, 194032, 272121, 180357, 50016, 126075,
    97541, 250295, 2031, 236504, 61901, 178955, 294260, 279602, 166267, 71395, 3028, 151500,
    351894, 28995, 158181, 256049, 350454, 142289, 330795, 128685, 105360, 198182, 326669, 161848,
    2562, 12839, 222798, 13712, 114995, 125799, 97521, 383294, 313163, 96440, 229446, 236556,
    13112, 62253, 101384, 14051, 287803, 163140, 66492, 82321, 160916, 326894, 43072, 378079,
    270814, 13355, 139438, 142984, 71473, 386706, 73374, 338113, 319378, 46193, 117699, 259392,
    84767, 147760, 84796, 166344, 55115, 316552, 41099, 73876, 48933, 83656, 250513, 170974, 3316,
    29072, 15617, 132273, 143583, 256099, 313121, 164709, 259725, 30331, 344188, 47067, 140529,
    331342, 132692, 39812, 286286, 3620, 62022, 200752, 97272, 113562, 149403, 116168, 250211,
    81290, 2099, 384877, 288181, 158581, 201194, 72033, 327310, 53064, 147743, 347846, 54997,
    190116, 73483, 74446, 3101, 222970, 222986, 126186, 82610, 4217, 72488, 83504, 116956, 236851,
    117712, 170417, 304814, 137403, 142395, 41082, 118090, 370718, 15464, 63387, 143395, 65614,
    151794, 380024, 113382, 131018, 132097, 201348, 260313, 4808, 295047, 31541, 55950, 46996,
    294866, 65620, 36653, 30247, 236921, 98135, 209313, 151984, 255956, 152792, 309185, 3532,
    110280, 153398, 304913, 97000, 233807, 208536, 226949, 343460, 14632, 253994, 132478, 255992,
    16010, 117188, 331419, 250551, 290060, 208555, 273251, 144474, 30432, 56199, 16108, 3551,
    126372, 137600, 327281, 228305, 316177, 153004, 338201, 16215, 338217, 63492, 178239, 354845,
    309250, 62082, 338149, 84670, 320658, 111935, 241287, 162237, 73609, 170376, 262090, 84814,
    61938, 326682, 62311, 15445, 243962, 311460, 243178, 344153, 28625, 69060, 304587, 162330,
    338277, 85110, 3516, 181109, 159534, 187145, 299982, 164391, 149321, 153515, 55468, 45596,
    304358, 249752, 315134, 248620, 46225, 208804, 208967, 206194, 74205, 124567, 254133, 386733,
    362872, 176895, 153972, 338422, 191697, 348165, 88169, 344973, 338506, 386749, 293331, 224778,
    291416, 172491, 338531, 338549, 271182, 7266, 255215, 110716, 253277, 263824, 338591, 338617,
    119597, 278372, 7419, 21252, 197312, 338627, 283418, 338650, 7508, 369323, 7537, 258819,
    325726, 114369, 340155, 338719, 88670, 381064, 172714, 58464, 267456, 7739, 356009, 253692,
    88836, 154527]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [338761, 386754, 154587, 259886, 380117, 172885, 58745, 347078, 119735, 381473, 22002, 289190,
    166579, 119780, 383921, 183641, 386776, 383969, 267512, 203081, 228684, 365272, 365138,
    338883, 126730, 386791, 281782, 264138, 386813, 311004, 316440, 260136, 360743, 386827,
    338954, 124836, 313910, 22437, 203337, 220676, 339004, 339071, 349437, 51617, 379622, 76541,
    286419, 339223, 343222, 173835, 343327, 386838, 386853, 245989, 386878, 287622, 173896,
    155625, 291920, 76818, 162690, 8893, 48373, 184292, 155701, 293365, 335447, 360955, 360971,
    41934, 155889, 197369, 278606, 386882, 189039, 156021, 297288, 358775, 169055, 99680, 360086,
    9153, 367262, 289562, 257472, 319828, 187350, 215823, 386907, 381430, 291977, 315417, 384823,
    386464, 90848, 90874, 292259, 195146, 339359, 289603, 386603, 246213, 215951, 339381, 276549,
    339414, 257594, 99765, 361883, 293621, 91226, 33673, 121316, 47736, 107720, 386926, 339500,
    339523, 339536, 361581, 248493, 349854, 24568, 315646, 60729, 216519, 374563, 358912, 134590,
    386941, 386952, 329265, 176669, 345763, 386966, 292089, 265536, 156943, 325643, 386979,
    221895, 33832, 210512, 161164, 52148, 146584, 270553, 385969, 314612, 269502, 61070, 135279,
    386998, 100214, 258164, 25679, 239070, 330128, 387009, 290730, 384421, 314696, 265831, 160494,
    386415, 138523, 160503, 148543, 298420, 378698, 100328, 387030, 337344, 387050, 300062,
    241905, 387061, 359558, 303577, 252635, 242740, 100396, 205013, 126902, 125105, 226217,
    100455, 138645, 386046, 387080, 277689, 281363, 157459, 383019, 302909, 387101, 387117,
    329926, 234975, 26440, 386689, 136153, 78668, 100598, 326418, 387133, 326361, 175681]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [100621, 166778, 10001, 157737, 34365, 37520, 37536, 66783, 101047, 239548, 34368, 34706,
    175716, 161383, 340031, 205386, 63151, 266334, 208467, 34564, 277818, 37603, 312791, 94015,
    298914, 61595, 42677, 34779, 26724, 486, 34685, 69880, 107829, 94266, 303885, 37676, 150305,
    161398, 39084, 104342, 70091, 150057, 66328, 178034, 10736, 52795, 176846, 908, 291474, 71511,
    63706, 163696, 189275, 157977, 94103, 193443, 11485, 53966, 260845, 233571, 381646, 37863,
    1832, 282345, 139900, 95240, 196106, 150962, 189563, 266605, 161374, 198446, 53430, 79683,
    299060, 63684, 205837, 280349, 272410, 52683, 272156, 53948, 125704, 49915, 150831, 150875,
    293874, 45236, 35988, 112547, 123219, 42870, 49651, 82860, 103618, 166831, 70759, 35027,
    70780, 53829, 129926, 12322, 169227, 39619, 250650, 12866, 344048, 14908, 115028, 117980,
    117442, 187107, 39781, 152206, 322582, 31073, 272976, 239656, 279376, 137266, 262103, 123514,
    178428, 79714, 11156, 35203, 1112, 158124, 11064, 158427, 49590, 206314, 116190, 123313,
    104844, 14787, 116228, 2721, 96347, 252853, 13900, 104696, 82916, 71307, 29645, 340054,
    189336, 269665, 71995, 35657, 280089, 229370, 67474, 142154, 209595, 72176, 50609, 130536,
    3043, 74412, 55814, 223439, 223020, 102189, 311157, 130802, 66562, 68699, 132053, 4535,
    167214, 233791, 55227, 179558, 152617, 309028, 132309, 167238, 139123, 56461, 61981, 242918,
    105172, 55510, 387147, 223480, 201505, 103479, 68808, 350928, 150800, 61734, 101309, 377326,
    35512, 209063, 220783, 280437, 158496, 72939, 113052, 169673, 50057, 13954, 293233, 143074,
    158627, 14258, 12578, 161948, 40214, 362048, 304463, 311627, 143365, 3116, 304494, 140423,
    107477, 131982, 65161, 73722, 311169, 130854, 185988, 170413, 30027, 49832, 304828, 339903,
    248045, 242180, 41108, 152562, 44909, 151876, 201338, 131078, 259769, 83795, 171214, 152809,
    187128, 247144, 281706, 279412, 330360, 250737, 201423, 327352, 69248, 43296, 302562, 273270,
    179132, 150117, 287000, 16347, 337915, 16378, 262275, 282712, 128989, 74232, 62067, 355026,
    75066, 75084, 119174, 191712, 293703, 219232, 231145, 315878, 154331, 58256, 58303, 196947,
    263918, 58401, 387164, 33011, 363115, 172854, 306501, 172877, 341802, 318439, 220946, 119984,
    167908, 340217, 275781, 38666, 387174, 342049, 342073, 342086, 360897, 378216, 387199, 342271,
    241749, 360989, 59970, 68024, 387214, 187335, 23663, 198136, 381251, 297405, 203920, 197383,
    387228, 345568, 62723, 387236, 225333, 197171, 387261, 314300, 60532, 174578, 340395, 9868,
    347827, 340405, 129627, 284313, 92398, 142568, 241984, 326257, 60786, 359047, 385956, 138340,
    350094, 329288, 298441, 239179, 387269, 387285, 308736, 372156, 385070, 227796]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [63951, 149, 100638, 252741, 48123, 128468, 300220, 53422, 129708, 111559, 10172, 178925,
    123061, 78783, 220107, 10423, 27214, 175731, 205493, 205447, 222480, 185753, 35151, 157831,
    64571, 280774, 1817, 169580, 335509, 11375, 195795, 53846, 142163, 34905, 188, 64595, 266428,
    235445, 70686, 12004, 36023, 29299, 115692, 64726, 222622, 49579, 27936, 35128, 1159, 1196,
    115727, 112373, 255599, 280451, 2908, 209539, 240970, 101886, 222258, 54601, 83467, 343413,
    317776, 309108, 152552, 17268, 340528, 375998, 103491, 196007, 282188, 167023, 205869, 252771,
    112994, 211810, 28930, 48287, 279338, 159091, 242166, 178000, 270765, 291590, 304302, 317658,
    211996, 181401, 72457, 280817, 16861, 144004, 4622, 221224, 346554, 378157, 167224, 291705,
    31575, 85194, 278253, 16356, 162496, 129256, 332413, 119627, 380617, 346973, 33070, 183648,
    387309, 183941, 59358, 238517, 381421, 302083, 343811, 324475, 277040, 238644, 92552, 205156]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [195200, 63056, 108708, 48806, 252741, 49228, 48123, 188, 300220, 42632, 111559, 178925, 10172,
    108728, 64479, 53422, 205493, 10423, 555, 175731, 185753, 180179, 109390, 272367, 49151,
    158924, 222539, 104134, 69903, 106965, 157831, 259226, 64595, 277841, 70686, 291327, 197543,
    335509, 103308, 303891, 64726, 222622, 54322, 200227, 101914, 74581, 208116, 180212, 346688,
    322198, 11979, 260850, 210725, 28202, 267955, 321396, 280451, 12987, 186919, 14068, 209539,
    240970, 300610, 101886, 151603, 211996, 4622, 73917, 163961, 266428, 103491, 44018, 282188,
    169597, 70594, 167019, 129832, 252771, 320651, 28940, 280115, 96405, 45503, 169694, 35625,
    128821, 270765, 249765, 83467, 72457, 40940, 16851, 247128, 3211, 110177, 189922, 116529,
    85194, 361428, 205764, 112840, 212100, 313053, 206214, 129256, 362947, 75280, 289086, 346973,
    386196, 338774, 33070, 119713, 125014, 340707, 210193, 22265, 385697, 59739, 238517, 210353,
    318678, 302083, 343811, 225443, 297642, 324475, 204192, 340613, 234598, 77248, 216551, 238644,
    92552, 108682]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [267836, 26577, 195200, 63056, 48806, 260646, 243485, 10179, 42632, 100638, 64479, 10423, 10879,
    27214, 115584, 27441, 48123, 34525, 242121, 1217, 12092, 158150, 150935, 66339, 375998, 53846,
    142163, 104134, 34905, 54358, 175731, 301768, 163882, 68528, 112373, 272370, 199693, 103308,
    11375, 197264, 200227, 2908, 101912, 372516, 180179, 69903, 70686, 282190, 46122, 11979, 1093,
    96318, 50439, 222622, 293605, 280119, 96405, 270904, 103655, 128821, 151603, 301923, 3211,
    365511, 267887, 4622, 159454, 170981, 315102, 300679, 304565, 15805, 361428, 212102, 153536,
    380617, 289086, 346973, 119713, 125014, 323921, 59739, 387323, 238517, 381421, 381128, 174239,
    381144, 302083, 339804, 343811, 91174, 175200, 108682]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [267836, 114802, 48806, 34525, 100638, 64479, 178925, 268006, 123061, 27214, 78783, 317038,
    35151, 45949, 11780, 180179, 175731, 266380, 280774, 247078, 185753, 169580, 34905, 205447,
    242121, 34729, 158150, 150935, 104134, 272370, 11375, 53846, 142163, 35128, 163882, 115692,
    255902, 375998, 39511, 11979, 68528, 36023, 112373, 220338, 217573, 170168, 12987, 96405,
    200227, 164473, 151603, 50927, 181700, 180212, 189107, 12131, 49579, 27940, 1093, 49608,
    169597, 95636, 1196, 198637, 127395, 115727, 129840, 50439, 222622, 255521, 280451, 268284,
    280119, 2779, 2908, 103655, 44186, 81399, 14094, 178000, 105336, 222258, 72117, 209214, 54601,
    73705, 16861, 144004, 365511, 221224, 170452, 181489, 170981, 378157, 167224, 300679, 181519,
    31575, 143592, 387330, 387359, 119625, 108576, 380617, 289086, 119710, 323921, 22265, 23328,
    59739, 345482, 215745, 174239, 368009, 302083, 339804, 343913, 91174, 378370, 156335, 216551,
    326252, 92552, 25290]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [26577, 100621, 195200, 63056, 108708, 48806, 166778, 34365, 48123, 37522, 34706, 108743,
    205386, 340031, 10271, 101047, 129139, 34368, 49220, 42632, 64479, 277818, 10172, 108728,
    68984, 150281, 10423, 34779, 26724, 115584, 37676, 49293, 199524, 180179, 208467, 68306,
    150057, 10451, 208116, 37603, 104342, 161398, 100879, 1217, 64144, 555, 27441, 243495, 346688,
    259226, 266428, 66951, 125688, 66328, 322198, 150962, 94103, 104134, 220117, 139900, 180212,
    260845, 80344, 44018, 124623, 266605, 28434, 303891, 64726, 70767, 70686, 1261, 40541, 11156,
    11979, 150831, 150875, 312822, 161350, 80541, 53829, 79714, 35988, 163882, 123528, 319333,
    210725, 317644, 69903, 79683, 282190, 158103, 112547, 82860, 186365, 161451, 321396, 280451,
    49766, 14908, 200227, 272772, 268559, 4622, 197701, 364119, 53968, 268209, 129926, 12322,
    63686, 158419, 260850, 266721, 13900, 28940, 12987, 2828, 340054, 115028, 72968, 340643,
    161907, 128829, 187107, 101914, 151603, 31093, 117776, 159344, 267887, 261639, 325044, 41108,
    3281, 15567, 168661, 273498, 304565, 117106, 212100, 382988, 149090, 206180, 228125, 179132,
    350928, 74145, 163961, 107071, 1496, 35203, 70594, 293874, 198637, 42870, 39619, 311101,
    252771, 193654, 46335, 223173, 50439, 71656, 261542, 340932, 292399, 36269, 206478, 280115,
    46827, 350432, 101807, 45503, 50057, 270904, 186919, 55671, 313071, 71872, 35625, 14068,
    209539, 240970, 136484, 244014, 229370, 206581, 107155, 247128, 3211, 105040, 164303, 132053,
    65591, 167214, 198750, 181489, 248648, 212375, 291687, 63445, 67564, 387370, 313023, 132309,
    282255, 351677, 319510, 319354, 116529, 281630, 361428, 152867, 247144, 281706, 279412,
    205764, 187547, 139542, 69262, 313053, 209722, 201479, 36842, 101515, 152126, 325326, 75406,
    387380, 110740, 385511, 347891, 346928, 289086, 346973, 386070, 7678, 385598, 347023, 386196,
    252075, 386100, 183568, 33070, 383908, 119713, 347089, 319763, 387398, 210193, 328157, 386292,
    106390, 347933, 347936, 275894, 59739, 387323, 355087, 173987, 241749, 155778, 381421, 270326,
    210353, 367274, 318678, 302083, 207702, 343811, 197171, 225443, 324475, 9611, 179043, 174588,
    366444, 234598, 387411, 350374, 359638, 175200, 108682, 239179, 372156, 233412, 26290, 217357,
    266202, 227753, 160629]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [315666, 260646, 157729, 66783, 252741, 10179, 486, 266334, 111811, 175716, 34564, 10296,
    178034, 188, 79437, 185753, 78921, 106965, 49151, 94479, 10332, 94015, 10347, 49590, 281579,
    126931, 10879, 10736, 139033, 151050, 272410, 1398, 29280, 158401, 908, 12866, 222622, 351644,
    209217, 67209, 167238, 272092, 53948, 69441, 52858, 125704, 95195, 61734, 104618, 158924,
    70738, 335509, 71644, 320651, 158496, 2721, 54322, 71454, 176055, 164215, 152206, 14258,
    107519, 309028, 159481, 189922, 152887, 17413, 206766, 208952, 170613, 271821, 192064, 347024,
    338774, 363115, 172877, 38660, 339824, 373790, 203920, 62723, 387236, 193202, 77248, 61098,
    366794, 329288, 360278, 160536]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [315666, 63079, 260646, 157729, 66783, 301759, 100638, 111811, 175716, 10296, 79064, 178034,
    188, 79437, 78921, 64552, 1398, 268075, 220752, 123053, 293781, 94479, 128575, 10879, 103016,
    10332, 10736, 151050, 35304, 299406, 195303, 126931, 139033, 34857, 27545, 908, 13771, 71912,
    351644, 209217, 372516, 65639, 272092, 321879, 95195, 158401, 104618, 70738, 315599, 258439,
    38236, 28846, 158496, 186389, 125809, 71454, 239824, 126264, 159481, 140932, 132302, 152024,
    152887, 317628, 82799, 5131, 170613, 381213, 251884, 192064, 58534, 192104, 22053, 58854,
    176428, 373790, 90824, 62723, 340853, 193202, 77248, 61098, 135323, 360278]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [315666, 63079, 260646, 243485, 34525, 100638, 157875, 111811, 266334, 10179, 34564, 68268,
    78921, 272135, 63151, 312791, 66339, 128575, 79437, 103016, 126931, 94479, 79064, 10332,
    10347, 49590, 27545, 10296, 175731, 272410, 49470, 268075, 2908, 195303, 70209, 125704,
    158401, 272370, 315599, 258439, 103596, 261531, 96318, 299406, 304209, 197264, 351644, 67209,
    365511, 372516, 131078, 166454, 139033, 53948, 1477, 80622, 321879, 95195, 115943, 71085,
    151050, 52910, 299354, 222622, 199840, 311519, 101818, 71454, 209217, 107519, 126264, 31495,
    113372, 67533, 140932, 152024, 15805, 48660, 152887, 139136, 82799, 170613, 381213, 192064,
    58534, 192104, 363115, 38660, 90824, 203920, 33595, 193202, 319999, 360278]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [267836, 260646, 243485, 27214, 239548, 37536, 266334, 10179, 34564, 100638, 34525, 272135,
    178034, 63151, 66339, 103016, 126931, 312791, 79064, 10332, 10879, 61599, 10296, 908, 233571,
    175731, 49590, 150935, 272370, 103596, 261531, 12866, 304209, 96423, 2908, 67209, 304828,
    372516, 212757, 53948, 95195, 52910, 258439, 28789, 96318, 222622, 158496, 2721, 197264,
    104696, 71307, 13954, 152206, 14258, 105590, 126264, 365511, 300679, 15636, 15805, 152883,
    381213, 271821, 363115, 339824, 198093, 375069, 90824, 174239, 381144, 203920, 387236, 329288,
    160536]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [267836, 26577, 100621, 195204, 166778, 63056, 48806, 34365, 108708, 34510, 139064, 108743,
    48123, 260646, 49220, 103016, 10179, 100638, 64517, 42632, 129143, 272135, 61599, 63151,
    150281, 34564, 277818, 312791, 10332, 34525, 64479, 27214, 49283, 126931, 10451, 104342,
    270735, 39237, 266334, 26938, 68984, 66339, 49470, 94099, 125688, 112209, 208467, 175731,
    27677, 180212, 104134, 272370, 27441, 199693, 233571, 169522, 11780, 128714, 49608, 150962,
    158103, 28434, 69903, 331595, 1261, 1477, 11156, 1217, 266605, 266428, 96096, 321879, 11064,
    71085, 49590, 12092, 150935, 261531, 123580, 340054, 272092, 53948, 268209, 282190, 260954,
    1496, 80622, 287234, 35203, 95195, 279572, 150875, 1832, 104596, 42870, 124623, 127421,
    258439, 103596, 299406, 12885, 327257, 36269, 13900, 12952, 350432, 14908, 2908, 110060,
    101912, 151603, 67209, 159344, 322785, 212560, 267887, 372516, 273498, 212757, 15805, 166454,
    70767, 125704, 1093, 63684, 205705, 169227, 293874, 52910, 112373, 261151, 71594, 250648,
    14807, 35512, 45484, 285688, 304209, 261542, 103618, 280451, 197264, 248886, 104696, 280115,
    96405, 2828, 101807, 247160, 115028, 201084, 293513, 161907, 379771, 14068, 187107, 239591,
    288281, 40708, 130463, 266783, 301923, 377890, 381022, 288307, 125963, 126264, 365511, 48992,
    31495, 198254, 113372, 181489, 170981, 248648, 140865, 280153, 190417, 291687, 300679, 132309,
    144214, 212613, 273515, 152883, 281706, 17472, 212102, 17531, 381213, 345033, 374920, 7678,
    358448, 291859, 255267, 183568, 363119, 119713, 347089, 119870, 186134, 387437, 387446, 59739,
    381421, 198093, 90824, 381251, 381144, 302083, 33595, 121186, 387469, 370460, 175200, 138960,
    108682, 160536, 175342]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [10001, 34706, 37536, 37522, 34368, 10271, 26724, 139833, 239548, 66328, 375998, 101047, 37676,
    95240, 34905, 205386, 10423, 195835, 68528, 898, 269665, 31506, 17442, 53829, 80630, 129926,
    46122, 49915, 271490, 123313, 71644, 12866, 71307, 50057, 13954, 14917, 272874, 107155,
    212375, 187547, 252006, 33011, 186482, 339824, 375069, 387236, 350094]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [34706, 37522, 10271, 34368, 26724, 157875, 266458, 66328, 78921, 94479, 330897, 111811, 101045,
    37676, 70686, 44018, 205386, 10423, 346688, 195835, 27579, 49766, 272772, 261639, 15567,
    67533, 53829, 40541, 80630, 129926, 70571, 123313, 81909, 45503, 311519, 72968, 101818,
    195303, 381188, 268176, 209217, 107519, 107153, 67230, 4622, 212375, 116529, 271580, 17442,
    187547, 186482, 231710, 155778, 387474, 387500, 359638]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [34706, 37536, 94394, 10271, 26724, 78921, 139833, 266458, 123053, 101045, 94479, 330897, 37676,
    375998, 44018, 195835, 28208, 53682, 111829, 250202, 272772, 15567, 67533, 10423, 28102,
    158247, 300571, 48899, 185746, 271490, 81909, 13954, 40040, 101818, 195303, 236185, 272874,
    381188, 268176, 107153, 261639, 113301, 40379, 189883, 271580, 17442, 252006, 387505, 326026,
    155776, 351597]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [10001, 78783, 37536, 34706, 34368, 139833, 266458, 248206, 66328, 301768, 101045, 375998,
    95240, 127365, 123053, 34905, 205386, 195835, 101206, 28208, 53799, 68528, 53682, 898, 67533,
    286856, 46122, 115867, 49915, 28102, 12269, 81909, 71307, 14917, 236185, 272874, 268176,
    113301, 189883, 28647, 380279, 155776, 184404, 351597]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [267836, 114802, 166778, 195200, 157737, 78783, 10001, 34510, 37520, 37536, 260646, 100638,
    61599, 205386, 10179, 10207, 248206, 63151, 180179, 34368, 277818, 34525, 208467, 139833,
    312791, 26771, 27214, 64479, 34685, 34564, 94266, 66328, 78901, 69804, 266334, 123061, 104342,
    375998, 161398, 64064, 268006, 66339, 150356, 242121, 150057, 334908, 39084, 301768, 220338,
    34729, 28434, 291327, 272370, 898, 11780, 180212, 175731, 317038, 281552, 127395, 12092,
    34905, 49579, 49608, 158150, 150935, 104134, 53682, 52683, 95240, 12269, 199693, 45949, 11375,
    71511, 299060, 125704, 49915, 63684, 1832, 123150, 197264, 1093, 321879, 12004, 95386, 68528,
    49651, 112373, 261151, 96318, 12851, 344048, 54358, 272874, 209214, 81610, 39511, 12131,
    46122, 1112, 169227, 42870, 205518, 377560, 123313, 54274, 14787, 12866, 222622, 220783,
    261542, 103618, 2721, 28920, 280119, 279338, 96405, 175884, 2908, 211715, 209532, 247746,
    72027, 280089, 229368, 147396, 143147, 279376, 212028, 137266, 262103, 31423, 242180, 170470,
    175971, 247144, 17442, 226711, 53948, 108810, 300571, 112547, 198637, 158427, 52910, 116190,
    71594, 39947, 250648, 35512, 209063, 280451, 268284, 185762, 104696, 71307, 29645, 340054,
    64995, 14094, 250147, 272812, 105336, 82363, 292310, 136695, 176055, 266783, 158694, 233768,
    212726, 299557, 72456, 223020, 73722, 262115, 68699, 185988, 107155, 365511, 339903, 132053,
    16997, 372516, 181489, 31506, 170981, 201733, 248648, 55919, 218073, 280153, 212757, 189883,
    188555, 312983, 344248, 259769, 291689, 300679, 170084, 229768, 144214, 273515, 152729, 61981,
    271654, 281706, 380279, 117877, 117258, 149331, 128075, 75047, 119112, 219232, 256775, 58255,
    387359, 380617, 289086, 254197, 291859, 245543, 360686, 323921, 360701, 192234, 289230,
    119870, 186153, 22265, 59739, 187012, 378216, 387199, 289429, 342271, 381128, 387524, 375069,
    174239, 387236, 321564, 91174, 318952, 148439, 25290, 260515, 387544, 248531, 221908, 359049,
    42384, 277420, 108682, 242092, 308674]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [93899, 50, 34365, 66783, 101047, 127365, 94559, 34706, 186584, 42572, 205447, 34873, 280776,
    298914, 303885, 233591, 260845, 196106, 107829, 1141, 63706, 169597, 83466, 311157, 16828,
    313035, 53966, 70780, 53846, 129926, 1423, 158124, 123252, 1196, 115727, 252853, 339655,
    292370, 178000, 187107, 71994, 35657, 39781, 222258, 164473, 161948, 3043, 116494, 65161,
    16861, 3299, 378157, 152617, 28647, 132309, 236941, 33011, 172854, 275481, 198136, 354337,
    378370, 337031, 175435]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [26577, 63056, 100621, 48806, 34365, 101047, 108743, 139064, 272135, 34706, 48123, 42572,
    126931, 26724, 195835, 196106, 37676, 11485, 150875, 266605, 142789, 298914, 150962, 109376,
    280349, 49122, 258439, 13900, 267887, 268209, 282190, 142163, 158124, 63706, 1217, 27441,
    112209, 293605, 36269, 14908, 103655, 187107, 239591, 14258, 50609, 248045, 31495, 152562,
    140865, 132309, 15805, 361428, 212102, 187539, 154331, 338688, 33011, 275481, 198093, 198136,
    381144, 302083, 387564, 138340]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [26577, 63056, 100621, 48806, 139064, 272135, 42572, 204, 125122, 64517, 34873, 94559, 61575,
    123053, 70059, 195835, 127365, 189107, 28208, 1423, 150875, 109376, 27677, 142785, 44598,
    42725, 95199, 279572, 1141, 112209, 49122, 258439, 292370, 28647, 68984, 268209, 282190,
    53799, 1196, 200082, 12793, 95797, 187107, 236185, 268176, 339680, 268393, 152562, 50202,
    140865, 313035, 15805, 119484, 263752, 381213, 188826, 183392, 275481, 198093, 184404, 184500,
    174192, 381144, 351597, 354337, 378370, 138340]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [93899, 26577, 50, 272135, 147108, 161247, 94559, 103016, 42572, 64517, 34873, 125120, 123053,
    78939, 127365, 298914, 27159, 69854, 95199, 196106, 112209, 142789, 28647, 64579, 61706,
    53846, 28222, 1423, 158124, 1196, 208193, 189145, 292370, 206581, 161948, 378157, 217902,
    313035, 15805, 236941, 55422, 275481, 174192, 381144, 378370]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [93899, 267836, 34310, 37520, 45163, 100638, 78783, 34368, 69686, 78960, 128483, 157949, 310123,
    125120, 61595, 193350, 43704, 123061, 260746, 107829, 312791, 79045, 48236, 27214, 260684,
    205447, 129143, 242107, 136208, 104074, 298914, 38819, 94103, 34604, 49304, 196404, 10129,
    34787, 49426, 27382, 381646, 34873, 39198, 272289, 53485, 52742, 66970, 27630, 28453, 266380,
    301768, 317038, 79521, 235424, 46073, 233591, 63719, 281552, 129886, 289966, 226507, 280774,
    247078, 34729, 52683, 108776, 37717, 199679, 187497, 79849, 39592, 52727, 80052, 28291,
    129820, 103491, 287234, 95240, 196106, 35834, 242857, 49915, 70540, 127395, 280357, 291510,
    35128, 222184, 196007, 53846, 27936, 108810, 169235, 70767, 35242, 12004, 158419, 167023,
    205869, 266583, 158140, 61774, 129916, 150933, 49579, 142163, 206228, 1832, 299060, 80501,
    80402, 254480, 52858, 196121, 79940, 28121, 163898, 161525, 150888, 205837, 108906, 96268,
    72858, 52956, 14787, 179338, 189145, 72896, 280451, 249730, 294262, 55639, 239788, 384877,
    82114, 178055, 175884, 2908, 351643, 351880, 292310, 279896, 209214, 54601, 97670, 14332,
    124682, 131661, 14358, 223353, 194114, 153122, 162122, 355320, 220559, 40214, 211962, 222913,
    311627, 3070, 44261, 233768, 212726, 55814, 126190, 16751, 304494, 311157, 74502, 73643,
    149231, 137266, 16828, 73705, 65161, 16861, 73722, 322770, 212538, 304836, 63416, 286856,
    140903, 3390, 151899, 212613, 170516, 273515, 101482, 80102, 80600, 266872, 260215, 116040,
    357761, 236429, 147270, 36097, 109674, 136536, 267697, 142881, 35317, 177009, 123313, 152134,
    377326, 300325, 81859, 217943, 250650, 220783, 163852, 14843, 97521, 71784, 81341, 39972,
    82916, 71307, 2779, 159091, 46839, 340054, 40030, 235696, 67399, 96459, 116343, 2886, 329636,
    340959, 337849, 40079, 242166, 170179, 16445, 151500, 158181, 136762, 322009, 14239, 54933,
    205751, 164192, 140263, 291590, 142289, 143120, 161948, 317658, 280476, 83079, 40803, 218285,
    117563, 143861, 190032, 341119, 239689, 329991, 29977, 241334, 147743, 143349, 126166, 97909,
    84696, 73649, 66562, 113382, 233791, 284888, 378157, 108435, 201344, 40368, 212757, 152617,
    267110, 294866, 170084, 113405, 109033, 229768, 255958, 256099, 187516, 218432, 143592,
    330370, 177480, 123862, 250728, 147856, 380296, 304628, 30432, 261865, 17531, 1570, 52867,
    272528, 189627, 254890, 109620, 235153, 288067, 197561, 169886, 269662, 112994, 113019,
    280437, 2712, 223583, 43048, 206489, 103352, 112719, 136679, 129337, 110060, 116016, 147396,
    239656, 168444, 223341, 340979, 189745, 282552, 130697, 292480, 126114, 270026, 45340, 327207,
    341132, 82580, 170831, 300126, 131903, 212028, 4217, 15258, 68747, 105083, 55919, 280534,
    250693, 309034, 65639, 338279, 53158, 229986, 15849, 281626, 29105, 362001, 252924, 85238,
    36780, 312755, 236949, 17442, 98296, 14668, 132655, 330360, 117877, 341043, 30424, 236964,
    322240, 46137, 82800, 127493, 143012, 288087, 255870, 240491, 65290, 112342, 148769, 158480,
    325028, 104696, 80840, 270814, 31073, 280378, 212225, 36468, 312973, 262353, 30201, 170470,
    300679, 229834, 309222, 36745, 85206, 126360, 261883, 190600, 137724, 387578, 355393, 113600,
    288378, 181841, 125300, 341193, 341215, 319571, 362338, 41398, 137820, 341221, 171446, 137850,
    144829, 102425, 233990, 213014, 341286, 196794, 387592, 249625, 237277, 268852, 352148,
    226985, 237291, 244500, 274034, 341338, 341350, 5789, 171653, 133227, 341398, 309355, 213191,
    108483, 315155, 6264, 387608, 86816, 67660]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [379532, 365756, 244829, 274342, 387626, 32171, 309516, 6393, 317953, 145438, 313378, 57068,
    376316, 350405, 387642, 387657, 387664, 387681, 387698, 387720, 74678, 167708, 306046, 98913,
    41604, 162418, 350564, 352545, 219124, 74745, 380439, 327836, 234296, 377349, 387739, 306066,
    196893, 341660, 6941, 341676, 162496, 341702, 318167, 323556, 387747, 7008, 368715, 75084,
    344879, 75100, 57954, 119174, 341727, 338422, 341759, 318237, 341781, 245278, 387774, 386417,
    88670, 41720, 387778, 165069, 339917, 333956, 387802, 387164, 374920, 172723, 58458, 234352,
    387816, 332625, 385148, 378307, 231478, 280569, 177671, 154587, 166562, 387826, 51452, 7925,
    306501, 172885, 245593, 154661, 257038, 341845, 358520, 41800, 119806, 338865, 383921, 172997,
    231619, 224917, 345321, 346467, 386776, 110805, 289249, 271877, 58885, 332737, 318439, 220946,
    275573, 22265, 275638, 341925, 120328, 155190, 99300, 249908, 237912, 225182, 215194, 387851,
    378511, 377390, 341952, 286395, 225193, 341980, 215237, 306896, 339154, 89957, 387857, 238045,
    215332, 381088, 387874, 59468, 23061, 379622, 128286, 387902, 215467, 342063, 342073, 342086,
    370959, 173841, 342111, 90511, 281807, 342150, 173885, 246019, 234436, 345482, 334110, 177184,
    387214, 192943, 169055, 23663, 111013, 192972, 380889, 375069, 51746, 187350, 368009, 9292,
    90874, 276460, 297405, 386126, 387915, 386603, 178666, 342378, 297458, 247791, 232261, 339395,
    276549, 33633, 62747, 197181, 342416, 225428, 339446, 342464, 342490, 99822, 219556, 165483,
    342508, 91348, 289710, 216375, 281940, 236268, 377453, 387928, 138236, 342524, 302408, 91834,
    286562, 377463, 342553, 342569, 276896, 324560, 134477, 242885, 342607, 100172, 381611,
    185140, 342634, 342646, 342662, 342675, 277044, 342700, 387940, 121984, 342729, 25002, 280056,
    134590, 302866, 387954, 342761, 330246, 227591, 246654, 387970, 308073, 216729, 142568,
    342828, 111178, 25657, 185381, 157195, 265751, 373321, 291213, 265896, 387991, 282058, 135466,
    363711, 377179, 135545, 342975, 175354, 61169, 135608, 388004, 342998, 321683, 343013, 93227,
    122522, 377508, 337031, 175435, 242736, 207893, 26049, 334832, 204897, 100396, 126902, 135843,
    210606, 377239, 122768]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [16, 9980, 157737, 50, 69629, 52555, 66781, 68234, 10001, 37536, 235266, 10088, 139833, 163747,
    303758, 452, 26775, 34447, 147108, 157780, 42540, 66344, 205400, 264, 128468, 34644, 10179,
    10207, 69808, 142059, 34779, 243484, 486, 376020, 310697, 104204, 271471, 39024, 208698,
    64605, 205493, 272156, 11540, 330902, 94559, 101035, 68343, 70138, 103212, 11780, 258427,
    34905, 229286, 79147, 176846, 109256, 52795, 53617, 27450, 340876, 150305, 199503, 64940,
    79206, 64571, 64579, 287455, 53966, 28467, 11254, 101570, 95622, 158260, 293874, 48946, 29299,
    150557, 344250, 79681, 139033, 108358, 168457, 34887, 1441, 150962, 196139, 1159, 136611,
    169597, 61796, 103316, 101366, 35637, 54519, 4723, 137453, 196233, 28625, 28646, 36653,
    153347, 235556, 209670, 104738, 35858, 279583, 28679, 95636, 299085, 284660, 199790, 44805,
    271379, 176012, 3723, 1238, 40620, 112414, 222798, 373831, 48969, 13049, 55650, 71872, 35630,
    167308, 38039, 123624, 242339, 217694, 39787, 292471, 294110, 128685, 102091, 55804, 194182,
    299284, 40957, 317462, 288362, 131102, 144168, 30235, 344170, 209653, 113411, 55318, 361646,
    343459, 15947, 372503, 132486, 136892, 242918, 55447, 103285, 158207, 39124, 39543, 36023,
    115727, 147600, 29312, 40590, 169810, 220406, 193939, 198647, 333738, 308911, 40643, 55596,
    236477, 314970, 193550, 344046, 111894, 104821, 280904, 206363, 127758, 221485, 277928,
    168495, 67120, 310193, 222828, 201642, 280406, 169673, 52990, 2862, 115028, 223594, 236567,
    44186, 303163, 109726, 178000, 270765, 82996, 162075, 36321, 95906, 222258, 96597, 107424,
    386706, 304334, 364426, 181387, 351912, 198698, 84666, 83466, 83477, 241258, 40309, 140423,
    110169, 201338, 201739, 167224, 158820, 197511, 137494, 273523, 30306, 190478, 31661, 304913,
    171011, 211148, 65727, 208547, 85373, 226711, 16063, 278230, 212121, 16108, 320747, 343477,
    352189, 118478, 341386, 5828, 310659, 242514, 202136, 344505, 388018, 244887, 19434, 383678,
    388045, 383139, 21626, 377524, 283551, 315367, 365992, 21736, 231501, 384949, 384650, 114419,
    192176, 326941, 257118, 377538, 343542, 126730, 275557, 326965, 173725, 173730, 329861,
    238339, 385271, 198134, 388056, 346527, 388071, 367210, 278649, 318709, 368037, 382303,
    343632, 343648, 307567, 240649, 385455, 388082, 384756, 255491, 385030, 345722, 363578,
    386952, 314552, 298107, 388100, 314666, 384381, 388120, 329288, 388135, 388148, 350782,
    354374, 135889, 324892]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [93949, 114800, 100621, 48143, 126913, 157752, 260653, 93981, 48219, 48887, 26636, 161313,
    106965, 10475, 70290, 205427, 94400, 93932, 42621, 217532, 311029, 311429, 111549, 94603,
    129455, 294033, 4870, 36629, 199714, 12309, 161504, 71060, 28368, 140110, 270567, 285714,
    243321, 209510, 112352, 261213, 181280, 244009, 220820, 72457, 83511, 36613, 131113, 152664,
    131252, 40437, 367486, 354149, 374563, 25742]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [114800, 100621, 126913, 106965, 48451, 93981, 37603, 34564, 48163, 280290, 93962, 311023,
    103090, 161230, 66328, 385121, 38808, 163357, 167563, 42621, 78847, 208503, 195236, 53613,
    63706, 137029, 209249, 209286, 4870, 152664, 344095, 293187, 112513, 28368, 140110, 46694,
    49651, 105288, 243321, 61848, 357357, 163995, 255636, 293233, 104922, 250146, 223271, 254512,
    280089, 279628, 223020, 385079, 311192, 46996, 98102, 170502, 131252, 40437, 117236, 388161,
    251275, 367486, 281163, 172815, 314182, 216550, 374563]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [49200, 157752, 48451, 48479, 48219, 140001, 103090, 10487, 34564, 266334, 210, 66328, 93971,
    157770, 48163, 34491, 34525, 111549, 161230, 163357, 258412, 208647, 63963, 94266, 48204,
    93962, 281612, 37911, 205518, 208503, 204, 140110, 280969, 268284, 293233, 104926, 280089,
    71487, 107445, 131113, 167557, 69062, 331342, 12309, 158903, 158124, 46694, 49651, 211656,
    28920, 112352, 223271, 254512, 376126, 130203, 96885, 3101, 223020, 212069, 311192, 55923,
    193807, 46996, 236921, 153398, 117841, 283593, 281782, 264787, 373198, 347696, 354151, 128428,
    277123, 258013, 175173, 161195, 25742, 221935]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [49200, 48143, 157752, 48219, 140001, 10487, 106965, 48479, 34491, 210, 34525, 93981, 111549,
    161230, 247950, 10159, 38808, 63963, 270368, 94266, 129455, 258412, 66939, 208647, 34560,
    48204, 199710, 93962, 204, 79603, 94603, 247666, 70290, 12309, 101069, 112168, 142087, 46416,
    220820, 71487, 107445, 131113, 46996, 331342, 199714, 300571, 189545, 208197, 1716, 11095,
    28920, 209510, 2256, 325266, 112352, 261213, 14094, 104926, 272813, 254512, 376126, 29826,
    124656, 130203, 277884, 113155, 255912, 278173, 212069, 55923, 153337, 193807, 3408, 144182,
    167557, 50231, 153398, 249787, 344206, 58498, 368730, 245986, 354149, 277123, 161195]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [16, 49200, 100621, 166778, 100648, 157737, 50, 66781, 48451, 100793, 37536, 10001, 78847,
    93962, 157780, 163747, 178925, 205400, 266334, 235276, 452, 52570, 49519, 34564, 124454,
    157770, 48163, 39084, 66328, 34779, 94368, 195236, 94266, 486, 175731, 64605, 497, 64579,
    272156, 205493, 163357, 330902, 150565, 128468, 327117, 258427, 34905, 27688, 150305, 277818,
    176846, 52795, 300571, 115727, 1234, 63684, 140110, 63706, 80436, 79683, 53966, 1591, 28361,
    158124, 136611, 169597, 61796, 169227, 150912, 49651, 112373, 344048, 299284, 299557, 181401,
    343413, 236921, 1441, 123192, 1159, 46694, 1817, 95636, 44796, 29299, 111894, 222798, 12866,
    103618, 126075, 2721, 164026, 13900, 48969, 293233, 280089, 164473, 71487, 107426, 73366,
    319479, 194182, 84670, 140423, 16809, 201338, 196233, 28625, 46996, 30235, 344248, 291705,
    139123, 152792, 61981, 97000, 343446, 206136, 53948, 45236, 129926, 46122, 168457, 28251,
    115821, 206314, 326669, 280904, 277928, 127533, 170168, 252853, 29645, 201029, 13954, 384882,
    343402, 2964, 81399, 221180, 72033, 378079, 96576, 39787, 222258, 142154, 279376, 74412,
    195429, 320658, 222970, 223438, 50832, 223020, 288362, 144122, 309121, 36653, 235556, 152729,
    304913, 117841, 171011, 303280, 279412, 179104, 242918, 97099, 144474, 199983, 16108, 354452,
    191712, 293703, 219232, 214449, 384914, 58401, 384949, 166545, 333979, 180084, 363115, 341802,
    224887, 99114, 356109, 267512, 128323, 386853, 173896, 360897, 187335, 278624, 373198, 215909,
    387228, 343913, 345568, 387236, 99780, 293621, 378370, 371469, 329265, 219850, 175173, 265740,
    284461, 329288, 314696, 34034, 359237]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [114800, 68234, 34447, 243484, 103090, 10088, 45198, 280290, 139833, 34706, 147108, 42540,
    247950, 94290, 208698, 103212, 94559, 52555, 66344, 271471, 64571, 37603, 264, 101570, 229286,
    220378, 11481, 94531, 139033, 260845, 35858, 27450, 385121, 11780, 4723, 137453, 150958,
    12322, 150962, 158925, 211660, 221485, 35630, 40280, 83809, 303758, 35044, 158207, 70780,
    299085, 293874, 11254, 271379, 3723, 12839, 158473, 67120, 310193, 268284, 189336, 115028,
    255636, 127792, 303163, 117442, 123624, 128685, 116492, 140397, 83466, 83477, 130802, 317776,
    209249, 152664, 153347, 98135, 209670, 190252, 113411, 164688, 136892, 226711, 228580, 167796,
    343978, 385168, 367770, 172815, 377538, 207482, 343542, 291979, 106650, 238644, 314552,
    308493]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [114800, 34365, 68234, 34447, 103090, 280, 10088, 45198, 252741, 37676, 34706, 94290, 208698,
    64571, 211438, 311023, 264, 11481, 112163, 188, 53422, 150962, 196030, 140003, 220378, 94531,
    150800, 35988, 293034, 258386, 108312, 37603, 193443, 260845, 12254, 12322, 112547, 229286,
    189336, 117442, 229368, 211130, 15617, 303758, 375998, 70780, 254340, 79718, 12148, 35203,
    150831, 150875, 299085, 293874, 48946, 103316, 271379, 198178, 116190, 101309, 271512, 268284,
    44186, 117980, 268685, 319378, 83467, 130802, 317776, 170452, 346554, 3316, 212375, 190252,
    151984, 343872, 51113, 281706, 88169, 339248, 90810, 291977, 62723, 307567, 238644, 386952,
    314552, 373700, 308493, 149781]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [9980, 114800, 34365, 10207, 45198, 280, 279246, 139825, 37676, 34706, 94290, 104342, 26771,
    211438, 94559, 258384, 69854, 140001, 123213, 272370, 280349, 11780, 95286, 63986, 260845,
    1141, 49608, 375998, 100998, 12254, 112547, 158150, 235146, 198182, 117442, 4723, 15617,
    331342, 35858, 70780, 107071, 125704, 1093, 321879, 28336, 35988, 293034, 68528, 1196, 115838,
    116168, 116190, 271512, 12839, 12851, 28920, 339655, 268284, 61901, 279602, 115028, 229368,
    123681, 128685, 83466, 83477, 83504, 50927, 3316, 259769, 98135, 69060, 31575, 144227, 236941,
    282133, 281706, 250551, 226711, 141003, 58464, 361966, 172854, 192176, 341865, 203156, 281782,
    198136, 291977, 174239, 62723, 91174, 386952, 298123, 258164]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [9980, 68234, 34447, 69629, 10088, 139833, 243484, 94290, 271471, 142059, 147108, 34525, 64571,
    208698, 303758, 63986, 103212, 204, 26775, 66344, 94559, 69854, 264, 280969, 95286, 229286,
    140001, 375998, 101570, 4723, 137453, 35858, 100998, 1141, 37911, 11780, 286952, 268284,
    127792, 167001, 35630, 107445, 55923, 70138, 277855, 196139, 53799, 299085, 1196, 103316,
    158925, 271379, 221481, 28920, 12428, 112352, 360445, 140347, 376073, 229368, 294110, 128685,
    319378, 3101, 83466, 83477, 110169, 209249, 3299, 201733, 317462, 28646, 69060, 31575, 83809,
    136892, 65727, 226711, 331342, 283593, 192176, 377538, 281782, 198134, 90810, 291977, 264787,
    225333, 388188, 376872, 91174, 307567, 240649, 345722, 386952, 314552, 282234, 287191, 265831]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [30, 49200, 9980, 166778, 157737, 100648, 50, 27045, 48451, 10001, 93962, 37536, 139833, 52570,
    49519, 127365, 27159, 140001, 39084, 26775, 266334, 100793, 235276, 204, 10207, 157780, 69854,
    161247, 150241, 66328, 157770, 78901, 150356, 34525, 375998, 208702, 48163, 258427, 281612,
    64579, 330902, 95286, 147215, 37710, 103016, 150305, 277855, 34905, 163357, 258384, 53682,
    142087, 147108, 34564, 63986, 272370, 139943, 94266, 63684, 11780, 94559, 235146, 280969,
    125172, 1141, 100998, 321879, 61791, 300571, 53799, 68528, 115821, 80436, 311101, 112373,
    205518, 189883, 28647, 331342, 104738, 35858, 125704, 168457, 1441, 49608, 158124, 115838,
    64930, 150912, 37911, 115727, 158150, 28421, 116190, 286952, 268284, 64995, 293233, 292370,
    72033, 376073, 280089, 229368, 116431, 143147, 123371, 164473, 142984, 128685, 71473, 3042,
    107445, 319479, 55832, 223020, 4723, 28625, 344248, 259769, 212600, 30247, 236921, 69060,
    171212, 31575, 144227, 61981, 282133, 97000, 199983, 53948, 35044, 39511, 107071, 1599, 46122,
    28336, 123213, 169227, 140332, 1196, 12269, 326669, 35512, 12851, 272614, 170160, 82887,
    103618, 344048, 2721, 28920, 185762, 13954, 96440, 209510, 103666, 229336, 217953, 250147,
    158642, 294110, 123681, 105360, 72205, 116492, 84601, 129357, 319378, 55804, 195429, 3101,
    83466, 83477, 255912, 198716, 50832, 164588, 44306, 110169, 3299, 201733, 217902, 3316,
    309121, 55923, 188555, 46996, 36653, 331722, 313035, 98185, 152792, 15731, 301847, 4921,
    236941, 304913, 117841, 47067, 212665, 226949, 281706, 206782, 255992, 65696, 140519, 242918,
    97068, 200625, 101496, 226711, 141003, 381064, 283593, 245568, 361966, 192176, 360686, 323921,
    275481, 267512, 376580, 336296, 343180, 281782, 275655, 245856, 376754, 378363, 358619,
    240134, 343327, 276105, 339973, 307266, 99680, 376818, 319824, 174192, 291977, 264787, 373198,
    197383, 289631, 376872, 91174, 354337, 378370, 347696, 240649, 235231, 148439, 386952, 329265,
    298123, 282234, 258164, 281444, 287191, 66178, 367216, 314696, 265831, 377500, 111197, 165780,
    242092, 210621, 308674]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [66781, 486, 195236, 10179, 452, 243484, 205400, 94290, 303758, 64605, 64064, 34447, 52795,
    248814, 497, 128468, 48204, 272156, 163747, 205493, 375975, 137453, 157752, 142059, 95622,
    169597, 1238, 360383, 39787, 136892, 61706, 45236, 28543, 115856, 123192, 196139, 140110,
    79967, 208193, 3723, 11076, 176846, 111894, 166019, 222798, 13778, 126075, 13900, 48969,
    112352, 178000, 35657, 130203, 96885, 166034, 201338, 144122, 167557, 171011, 179951, 230023,
    97099, 384949, 99114, 198134, 301208, 207691, 343913, 345722, 388198, 363578, 314552, 265740,
    377161, 93105, 141792]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, 8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [114802, 94368, 66781, 45198, 195236, 160727, 279246, 94290, 104342, 64064, 205400, 497, 78847,
    128468, 286002, 11241, 95386, 229287, 34706, 280, 272156, 123150, 129926, 112547, 169597,
    28434, 1234, 222798, 255902, 201338, 158373, 45236, 115856, 1093, 95622, 123192, 79967,
    166019, 271512, 255521, 126075, 339655, 35564, 96405, 279602, 178000, 35657, 201194, 39787,
    83504, 4318, 288362, 179951, 97099, 117258, 58464, 21599, 291859, 386754, 384949, 99114,
    296746, 203205, 198136, 216551, 265740, 329288, 93105]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, 8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [53384, 114802, 34510, 78852, 195236, 94290, 10179, 186584, 66339, 64064, 160727, 104342,
    112209, 229287, 10213, 248206, 95386, 180179, 280, 11241, 123150, 157752, 123053, 196139,
    29281, 222798, 74298, 255902, 209570, 136892, 158373, 61706, 28539, 1093, 140110, 112547,
    79967, 208193, 12092, 28434, 377560, 166019, 221147, 255521, 126075, 96405, 279602, 116355,
    272812, 201194, 82688, 273523, 280163, 96060, 179951, 337892, 273593, 273615, 117258, 278393,
    58464, 21599, 378162, 208389, 280716]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, 8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [34510, 66781, 48479, 78852, 34491, 10179, 452, 34447, 64605, 248814, 248206, 315703, 163747,
    104342, 52795, 64064, 68278, 11241, 299025, 280, 128468, 69790, 48204, 158008, 169597, 11076,
    112168, 222798, 255902, 325266, 272812, 136892, 157752, 10213, 142063, 61706, 28543, 115856,
    1093, 196139, 79967, 208193, 176012, 3723, 185746, 28434, 1238, 166019, 74298, 221147, 255521,
    270797, 96405, 2165, 112352, 376126, 286877, 46412, 130203, 158694, 311192, 144122, 273523,
    144273, 280163, 96060, 273593, 273615, 97099, 117258, 263882, 278393, 264060, 126739, 365396,
    156233, 225374, 377432, 345722, 377111, 265740, 280716, 93105, 141792]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, 8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [49200, 9980, 48143, 50, 66781, 48219, 157752, 93962, 10001, 127365, 27008, 124424, 26775,
    34491, 27045, 169396, 63963, 48502, 140001, 204, 48479, 10179, 139833, 157770, 27159, 103016,
    10213, 161230, 10487, 243484, 66328, 111549, 163747, 68278, 303758, 10207, 235266, 128468,
    452, 94929, 210, 142063, 34447, 79129, 150356, 222460, 168391, 34694, 103173, 330902, 208702,
    147108, 34560, 34905, 95286, 229286, 100793, 64605, 64579, 375975, 34525, 279276, 63986,
    49445, 147215, 360383, 142087, 248814, 281612, 150305, 48204, 220390, 272368, 11780, 125172,
    94266, 52795, 247977, 112168, 107076, 49493, 115933, 169597, 112373, 42799, 259579, 280969,
    39273, 28467, 158008, 1441, 158903, 95622, 1238, 80578, 136611, 64940, 176012, 28802, 272467,
    123624, 300102, 331342, 12309, 61706, 39390, 28543, 115856, 279583, 1141, 1817, 80393, 79967,
    208816, 115838, 71075, 158925, 37911, 116190, 166019, 193662, 378290, 310193, 112660, 272751,
    187436, 279605, 13954, 2165, 209510, 71872, 178000, 261233, 254512, 286877, 46412, 292471,
    294110, 201245, 128685, 84444, 164501, 113121, 151619, 176111, 278086, 72404, 117675, 164551,
    107445, 137453, 55923, 28646, 167557, 62379, 178373, 153398, 341025, 190478, 47077, 136892,
    97099, 141003, 137569, 104738, 35858, 158207, 35900, 46122, 1112, 300571, 196139, 29281,
    53799, 1196, 48618, 160814, 199790, 115727, 11095, 161375, 344046, 111894, 151277, 43028,
    344233, 222798, 127758, 376040, 71630, 299406, 365075, 300414, 82887, 344048, 222828, 2721,
    28920, 268284, 198556, 101807, 164061, 201029, 96440, 29689, 64995, 55650, 325266, 101384,
    112352, 104926, 250147, 35637, 223271, 376126, 38039, 140347, 222258, 261297, 130502, 130203,
    116431, 164473, 304306, 375278, 17854, 46892, 365488, 73259, 273363, 247182, 131679, 153165,
    273042, 124717, 50700, 84571, 162169, 31254, 228371, 84601, 140397, 242374, 351912, 96885,
    83477, 255912, 223438, 223020, 166034, 40309, 140423, 110169, 212069, 236285, 131113, 30235,
    82688, 167573, 236921, 137494, 301847, 61981, 55318, 304913, 171011, 343446, 212665, 343459,
    179951, 30357, 230023, 200625, 226711, 82758, 210787, 16108, 274860, 153755, 377328, 286705,
    224447, 286351, 377524, 58498, 283593, 379124, 388209, 192176, 360686, 275481, 376580, 347908,
    281782, 296993, 22715, 366109, 388237, 339210, 377401, 76423, 245856, 376754, 90575, 339421,
    377432, 141435, 293400, 277017, 240649, 354151, 345722, 277123, 363578, 386952, 314552,
    329265, 282234, 298303, 161195, 221935, 377500, 377161, 388241, 141792, 388148, 242092]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [30, 93971, 66344, 37536, 69629, 68234, 103212, 264, 38924, 106965, 69788, 208513, 26958, 94837,
    129455, 205400, 270368, 486, 258427, 94603, 247666, 68384, 208647, 79603, 64571, 101570,
    29299, 54519, 46416, 53011, 39787, 71487, 113155, 53617, 79681, 12325, 150962, 189545, 299085,
    158260, 1716, 28733, 150557, 71282, 48969, 35630, 242339, 220820, 277884, 153337, 193807,
    3408, 15886, 85384, 328128, 377538, 351287, 245986, 90582, 225374]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, 8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [30, 166778, 66344, 49519, 69629, 157737, 68234, 37536, 264, 38924, 103212, 266334, 157780,
    26958, 208513, 48451, 205400, 258427, 208647, 486, 277855, 64571, 53617, 101570, 29299, 11076,
    72033, 39787, 280089, 229368, 117841, 375998, 53966, 163827, 150962, 158124, 299085, 48969,
    293233, 229336, 123681, 3101, 201338, 200569, 242918, 377538, 59058, 343913, 307567, 347696,
    235231, 238755, 233175, 319112]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, 8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [30, 166778, 49519, 69629, 78852, 100648, 37536, 38924, 266334, 208647, 94837, 64064, 258427,
    68384, 48451, 277855, 112302, 11076, 72033, 280089, 229368, 189883, 117841, 273593, 104342,
    375998, 260842, 321879, 158124, 169227, 80436, 185746, 151414, 12851, 293233, 229336, 217953,
    123681, 3101, 200569, 5609, 15886, 47067, 242918, 328128, 336296, 126739, 351287, 240134,
    343913, 328971, 225374, 276564, 347696, 235231, 238755, 233175, 319112]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, 8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [69629, 78852, 205400, 26958, 252726, 38924, 222018, 104155, 49526, 38844, 270368, 69788,
    208513, 208647, 94837, 129455, 64078, 221987, 107766, 94603, 247674, 189545, 80436, 11076,
    68384, 46416, 104342, 277855, 53617, 199714, 290991, 101570, 28361, 150962, 103316, 80450,
    70738, 185746, 299101, 2576, 53011, 229368, 113155, 189883, 273593, 42572, 375998, 260842,
    70916, 100998, 163827, 1627, 12325, 293037, 63684, 112302, 105261, 151414, 96318, 71692,
    261155, 161905, 130486, 36321, 220820, 53027, 29911, 147676, 168614, 82531, 123738, 153337,
    3405, 5609, 15886, 291739, 230923, 328128, 325168, 377538, 360774, 247446, 351287, 240134,
    245986, 328971, 225374, 276564, 347696, 232675, 235231, 238755]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, 8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,8,7) (1,0,1) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,8,5) (1,0,1) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,8,5) (1,0,1) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,8,7) (1,0,1) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,4,3) (1,0,1) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,8,3) (1,0,1) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,8,1) (1,0,1) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,8,1) (1,0,1) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,8,3) (1,0,1) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,4,1) (1,0,1) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,8,3) (1,0,1) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,8,1) (1,0,1) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,8,1) (1,0,1) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,8,3) (1,0,1) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,4,1) (1,0,1) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,8,7) (1,0,1) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,8,5) (1,0,1) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,8,5) (1,0,1) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,8,7) (1,0,1) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,4,3) (1,0,1) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,2,1) (1,0,1) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,8,-1) (1,0,1) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,8,-3) (1,0,1) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,8,-3) (1,0,1) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,8,-1) (1,0,1) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,4,-1) (1,0,1) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,8,-5) (1,0,1) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,8,-7) (1,0,1) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,8,-7) (1,0,1) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,8,-5) (1,0,1) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,4,-3) (1,0,1) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,8,-5) (1,0,1) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,8,-7) (1,0,1) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,8,-7) (1,0,1) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,8,-5) (1,0,1) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,4,-3) (1,0,1) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,8,-1) (1,0,1) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,8,-3) (1,0,1) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,8,-3) (1,0,1) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,8,-1) (1,0,1) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,4,-1) (1,0,1) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,2,-1) (1,0,1) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,8,-1) (1,0,1) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,8,-3) (1,0,1) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,8,-3) (1,0,1) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,8,-1) (1,0,1) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,4,-1) (1,0,1) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,8,-5) (1,0,1) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,8,-7) (1,0,1) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,8,-7) (1,0,1) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,8,-5) (1,0,1) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,4,-3) (1,0,1) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,8,-5) (1,0,1) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,8,-7) (1,0,1) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,8,-7) (1,0,1) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,8,-5) (1,0,1) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,4,-3) (1,0,1) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,8,-1) (1,0,1) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,8,-3) (1,0,1) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,8,-3) (1,0,1) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,8,-1) (1,0,1) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,4,-1) (1,0,1) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,2,-1) (1,0,1) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,8,7) (1,0,1) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,8,5) (1,0,1) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,8,5) (1,0,1) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,8,7) (1,0,1) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,4,3) (1,0,1) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,8,3) (1,0,1) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,8,1) (1,0,1) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,8,1) (1,0,1) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,8,3) (1,0,1) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,4,1) (1,0,1) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,8,3) (1,0,1) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,8,1) (1,0,1) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,8,1) (1,0,1) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,8,3) (1,0,1) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,4,1) (1,0,1) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,8,7) (1,0,1) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,8,5) (1,0,1) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,8,5) (1,0,1) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,8,7) (1,0,1) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,4,3) (1,0,1) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,2,1) (1,0,1) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (1,0,3) (0,1,0) (1,0,1) R02.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (1,0,3) (0,1,0) (1,0,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo8.R02.PosY
