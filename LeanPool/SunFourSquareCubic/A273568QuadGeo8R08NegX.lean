/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R08Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R08.NegX
/-- Packed bitset 0 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask0 : Nat := sunMask% [
  "f052405df11545101fc4f448ccfccc4410004090894c56f4d55575g12/42500f72f22f5d5555599b5162f4",
  "c05810f06232224210f04f90f0df1191ffffff4f54f4623222ff5f5f101fff8c9f9f803f5ffffffff11f1f",
  "809f9f4c5fff755f5fffffff003f9f405f1fa2ff3f155f1f57df5f001f1f18ffff011f9f421fffffffff93",
  "1f9fffffff445fff33bf7ffff04f0af10f8cfcdfe0f44fcefccf02f00fffffff4cf4ff44f66fffffff00f9",
  "ffffffff62f2ff15f11f11f35f1fff1f18f0ff00f00f02f1ff4ff1fff3f7dffffffff4f4ff23f22g146/35",
  "151221000a61210a23448eedccc2210006f54ce6e76f66655c4ffffff22f9826272a236f32f3fb33f33935",
  "32314013a10f02214202210f0ffdcfcb3f191ffffff6e5cf4223262g145/551512410012510519535d9ccd",
  "cff043101f410cd6e76f7g12/4455cf44d00126f22f1515311f9f59151511bfbafb0510050610f10f90f19",
  "71191ffffffccdcff373bb3g146/72732ff2f2ef7676af367aeffeff2f333a6f32fa7f76f6effefeffffff",
  "ff3fb26f72326ff6ff7f3333ffffff2f36323f36ff6f7232af32f23fb3ffff77f7g12/6f7676f9f9d91bf1",
  "191fff5999ff59ddfdddfff1193bf3bb7ff7ff5df55dfffffff9ff9f59f1193bf33f1df1191ff35999f51d",
  "ffffff19f119ffffff1ff1f9fbff99ffffff5ff5fdbbfbbbf05460445464ffffff803668ccfcecf0f42000",
  "14a84c54g14/2017a6465420f2f6ffffffff159771101f203814ff44546f4214f01f95f1g12/5555f5ffff",
  "fff67362ffffff273332a63f6afeffeebfbbbb2633aa6e77f6677767ffffff2633b266733226f32f3737f3",
  "b7b373363f223ef3f22637f22633f26fb3f2f733b3ffffff7677f6363322f0f040901f04341010903448dd",
  "dddd1010403a32eadcdffcg13/2118250500fb2f22f5755d555df551015f31810f0503f00ffffff5fdcfff",
  "311b1ffffff545ff6323222ffffffc4f45455f511ffffffccfcfdfff0106ff0985dfdf544f654ffffff44f",
  "dd7f0f030eafabf77ff3375f351ffffff58f0f040f4106ff0f04ff0f0d3f191ffffff46f4f466f676f556c",
  "44f5544445554c4744cccdccc46744444f5ec4c54f4445544ffffff4455c645544466f66fff5f55ffffffc",
  "cddccff77f74454445654f44fd4f4d755f5g12/667f66f0d04fffffff04929f89fccfccdccf00381f12f0c",
  "f4c54ffc4544fffffff2233af40500f22f22f1f111f51935f081f0f1850ff88988f2232ff0f90g14/4c56f",
  "ff2362ff8705fffffff8cf8df887c4fccfccg13/6d76ff4c744ffffffff8398f48740f2af22f3f333f19b3",
  "5f283f0f3b32g14/0fb0g14/5c74fffe7e6ffc5040ffffff041110803448ccdccc041c000112884c54f544",
  "5464ffffff8c9f8b41500222f22f159331119351001404ffffff2232220212ff0f90ff9315f5ffffff4456",
  "f42f3222f153510116004ff014853448dffccc001000041288ecddfc445454g12/515111aaff2fffffff11",
  "93590014001810f00030221a18f0ffffff9b99f9ffffff4554f4223222ff544833111d6454fca0364cfefe",
  "ee6010f8323faa6d54fce4544cffffff20318a645f0822ff2f35131933b3592014483f1ff8f050082610g1",
  "1/199ffffffeddcfc623a2efc5445ffffffccfddcc474cfccdccddfdddd4c56cc4fd4ff447444ffffff6c5",
  "fc6445f4466f66fdddddf55d755445f645c54f4445c444f74f44fd4f4d755d5g12/e67666f3f362059f20c",
  "593f0a9b568cdddef01912001b9a86ff7f645d56cffffff0191a2c1d1a023f32g13/8f95207991f1ffffff",
  "8ff1f00f91f0g12/47d7fc33b323fb71510850000f501fa87448ccdccef8d00018d08f4ff4f46e76f6ffff",
  "fff85f824850002af22f1d51191dd3514c54f41958f0285008ffffff0fd0ff9b5199fffffffcdcfc2a7322",
  "ffffff529f104fdf54f2bf7feg17/cedffccedffcffffff4abf9242df30eaffbfffffff57df5d42ff10fa9",
  "ff0fffffff29ff2ffbff8d39ff1ffffff46dff4e2bf32fcdcfc00101004ff10813478eefefe041090fffff",
  "fcc54f5c45654ffffff001392fffffffefabf37333311935100f4145890ff44dff40b10f41f91f5931191f",
  "fffff4f54f4227a32ff515d0f18448f989caff44ccfdcdcffffff0f508def7ef6cf5464ffffff0f1186cfd",
  "88c2ff2ff1f1115ffb3750f14045f10f50f5004ff3af6g18/4f54f42f3226ff70400f300f1f3011afb548e",
  "ffccc2f322a8f32884f74f64f7444ffffff0f31f64f7080affbff5f39155ff755ffffff1f30f00ff100fff",
  "fffcffcfc9f3591ffffff4f74f43f3733f6d454f2f6a226b73686b44acffcfc02940042f48a4ed4f4cedcc",
  "cg12/42d42032ff2f77f733139759039400ffffff9a9dc8139ff10f94f0979591ffffff46d4f4b3b733g14",
  "5/450f044566405f03084f468ccdcfc04f0200451a86f76f74f5664ffffff0f11af445020aef22f951131f",
  "fffff0614f01c10f0445f64061ff00ff0f09719b1ffffff44d4f4f63226"]

/-- Packed bitset 1 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask1 : Nat := sunMask% [
  "f0504051f11144101fc0f448ccdccc4010004010884c54f4555555g12/40500f62f22f55555551935140f4",
  "005810f06232224210f04f90f0df1191ffffff4f54f4623222ff5f5f001fff8c9f9f803f5ffffffff01f1f",
  "001f9f4c5fff555f5fffffff001f9f405f1f22ff3f151f1f55df5f001f1f18ffff001f1f021fffffffff93",
  "1f9fffffff445fff333f3ffff04f00f00f8cf89f80f44fccfccf00f00fffffff4cf4ff44f44fffffff00f1",
  "ffffffff22f2ff15f11f11f35f1fff1f18f0ff00f00f02f0ff0ff0ff93f19ffffffff4f4ff22f22g146/35",
  "151221000261010a23448eedccc2210006f54cc6e76f6665444ffffff22f18262722222f22f37333f33935",
  "12214003a10f02210002210f0efdcfcb3f191ffffff6654f4223222g145/55151041001041011953559ccd",
  "cfd041001f410896e76f7g12/4455c744500126f22f1511111f9f51151511bebafb0410010610f10f90f19",
  "71191ffffffccdcfd373333g146/72722ff2f26f7676af367aeffefe2f32322f32ba6f76f6effefeffffff",
  "ff3fb26f72326ff67f3f3333ffffff2f36323f32ff2f32322f32f23fb3ffff77f7g12/6f7676f9f9d919f1",
  "191dff1999ff59ddfdddfff1193bf3bb7ff7ff5df55dfffffff9ff9b59f1193bf33f1df1191ff35919f519",
  "ffffff19f119ffffff1ff1f99bff99ffffff5df5fdbbfbbbf05460445464ffffff803468ccdcecf0f42000",
  "14a84c54g14/0015a2405420f2f6ffffffff119771001f201814ff44546f0214f01f95f1g12/5555f5ffff",
  "fff67362ffffff263332a6376aeeffeebfbbbb2633aa6e77f6667766ffffff2633a266732226f32f3733f3",
  "37b3732637223ef3f22633f22633f22fb3f2b733b3ffffff6677f6263322f0f040101f00141010903448dd",
  "dddd1010003232aadcdffcg13/0118250500f32f22f55555555d7551014f01810f0101f00ffffff5fd4ff9",
  "31191ffffff545ff4323222ffffff44f45455f111ffffffccfcdcfff0104ff0985df5f544f454ffffff44f",
  "5d6f0f010eafabf77ff3351f351ffffff58f0f040f0104ff0f04ff0f0d3f191ffffff44f4f466f676f4544",
  "44f5444445454c4744cccdccc44544444f4cc4c54f4445444ffffff4455c644544466f66f5f5f55ffffffc",
  "cdccc7f77f74454444654f44fd4f4d755d5g12/667f66f0504fffffff04101f88bccfccdccf00100f00f08",
  "f4c54ff44544fffffff2233af40500f22f22f1f111f11935f001f0f1810ff88988f2232ff0f90g14/4454f",
  "ff2322ff8704fffffff8cb89f88344fccfccg13/4c74ff4c744ffffffff8318f48700f2af22f3f333f19b3",
  "5f083f0f3a32g14/0fb0g14/4c74ff6e766ff05040ffffff041010803448ccdccc0010000010884c54f444",
  "5444ffffff889f8a40500022f22f151111119351001400ffffff2232220210ff0f90ff9311f1ffffff4454",
  "f42f3222f151510010000ff010803448ccdccc001000001088ccdcfc445444g12/51511122ff2fffffff11",
  "93510014001810f00010000210f0ffffff9b99f9ffffff4454f4223222ff50483111196454fca03448eefe",
  "ee2010f8223faa6c54fc64544cffffff20118a605f0822ff2f3511193193592014083f1ff8f010082210ff",
  "ffffffbff199ffffffecdcfc22322af45444ffffffccdcdcc4744fccdcccdddddd4454cc4f54ff445444ff",
  "ffff445fc6445f4466f66fdddddd55d755445f445c54f44454444f54f44fd4f4d755d5g12/667666f3f362",
  "019f200591f081b568cdddec0191200191a86ff7f645d564ffffff0191a241d12023f32g13/0f95201991f",
  "0ffffff0ff1f00f91f0g12/45d5f423b322f951510850000c501f887448ccdcccf8500008508f4ff4f46e7",
  "6f6fffffff85f824850002af22f1d511119d3514c54f41850f0085000ffffff0fd0ff9b5191ffffffccdcf",
  "c2a7222ffffff429f1046df54e2bf7feefffeg12/cedffccedfdcffffff429f9242df10eaffbfffffff57d",
  "f5542ff105a9ff0fffffff29ff0ff9ff0d39ff1ffffff46dff462bf32fcdcdc00101004ff10803458eefef",
  "e001010ffffff4c54f4445454ffffff001192ffffffaafabf37333311935100f4101810ff445ff40210f01",
  "f91f1931191ffffff4f54f4223232ff51550f10048f989c8ff44ccfdcccffffff0f108c6f76f64f5444fff",
  "fff0f1186cfd88c2ff2ff1f1115ff93550f14041f10f40f1004ff32f6g18/4f54f42f3226ff70400f300f0",
  "f30108f3448cffccc2f32220f30884f74f44f7444ffffff0f31f24f7000affaff1f31115ff755ffffff1f3",
  "0f00ff000ffffffcffcfc9f3191ffffff4f74f43f3333f6d444f2b62226b63282b448cedcfc02940002f48",
  "84ed4f4cedcccg12/42d40022ff2f37b733139751029400ffffff8a9c88139ff10f94f0939591ffffff46d",
  "4f433b733g145/450f044546404f03084f468ccdcec04f0200410a86e76f64f5464ffffff0f11af4450202",
  "6f22f151131ffffff0414f01c10f0445f64061ff00ff0f09711b1ffffff4454f4f63222"]

/-- Packed bitset 2 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask2 : Nat := sunMask% [
  "f052405df11545101fc4f448ccfccc4410004090894c56f4555575g12/42500f72f22f5d5555599b5162f4",
  "c05810f06232224210f04f90f0df1191ffffff4f54f4623222ff5f5f101fff8c9f9f803f5ffffffff11f1f",
  "009f9f4c5fff755f5fffffff003f9f405f1f22ff3f155f1f57df5f001f1f18ffff011f9f421fffffffff93",
  "1f9fffffff445fff33bf7ffff04f0af10f8cfcdfe0f44fcefccf02f00fffffff4cf4ff44f66fffffff00f9",
  "ffffffff62f2ff15f11f11f35f1fff1f18f0ff00f00f02f1ff4ff1fff3f7dffffffff4f4ff23f22g146/35",
  "151221000261210a23448eedccc2210006f54ce6e76f66655c4ffffff22f9826272a236f32f3fb33f33935",
  "32314013a10f02214202210f0ffdcfcb3f191ffffff6e5cf4223262g145/551512410012510519535d9ccd",
  "cff043101f410cd6e76f7g12/4455cf44d00126f22f1515311f9f59151511bfbafb0510050610f10f90f19",
  "71191ffffffccdcff373bb3g146/72732ff2f26f7676af367aeffeff2f333a6f32fa7f76f6effefeffffff",
  "ff3fb26f72326ff6ff7f3333ffffff2f36323f36ff6f7232af32f23fb3ffff77f7g12/6f7676f9f9d91bf1",
  "191fff5999ff59ddfdddfff1193bf3bb7ff7ff5df55dfffffff9ff9f59f1193bf33f1df1191ff35919f51d",
  "ffffff19f119ffffff1ff1f9fbff99ffffff5ff5fdbbfbbbf05460445464ffffff803668ccfcecf0f42000",
  "14a84c54g14/2017a6465420f2f6ffffffff159771101f203814ff44546f4214f01f95f1g12/5555f5ffff",
  "fff67362ffffff273332a63f6afeffeebfbbbb2633aa6e77f6677767ffffff2633b266733226f32f3737f3",
  "37b373363f223ef3f22637f22633f26fb3f2f733b3ffffff7677f6363322f0f040101f04341010903448dd",
  "dddd1010403a32eadcdffcg13/2118250500f32f22f5755d555df551015f31810f0503f00ffffff5fdcfff",
  "311b1ffffff545ff6323222ffffff44f45455f511ffffffccfcfdfff0106ff0985dfdf544f654ffffff44f",
  "dd7f0f030eafabf77ff3375f351ffffff58f0f040f4106ff0f04ff0f0d3f191ffffff46f4f466f676f556c",
  "44f5544445554c4744cccdccc46744444f5ec4c54f4445544ffffff4455c645544466f66fff5f55ffffffc",
  "cddccff77f74454445654f44fd4f4d755f5g12/667f66f0d04fffffff04929f89fccfccdccf00381f12f0c",
  "f4c54ff44544fffffff2233af40500f22f22f1f111f51935f081f0f1850ff88988f2232ff0f90g14/4c56f",
  "ff2362ff8705fffffff8cf8df887c4fccfccg13/6d76ff4c744ffffffff8398f48740f2af22f3f333f19b3",
  "5f283f0f3b32g14/0fb0g14/5c74fffe7e6ffc5040ffffff041110803448ccdccc041c000112884c54f544",
  "5464ffffff8c9f8b41500222f22f159331119351001404ffffff2232220212ff0f90ff9315f5ffffff4456",
  "f42f3222f153510116004ff014853448dffccc001000041288ecddfc445454g12/5151112aff2fffffff11",
  "93590014001810f00030221a18f0ffffff9b99f9ffffff4554f4223222ff544833111d6454fca0364cfefe",
  "ee6010f8323faa6d54fc64544cffffff20318a645f0822ff2f35131933b3592014483f1ff8f050082610g1",
  "1/199ffffffeddcfc623a2efc5445ffffffccfddcc474cfccdccddfdddd4c56cc4fd4ff447444ffffff6c5",
  "fc6445f4466f66fdddddf55d755445f645c54f4445c444f74f44fd4f4d755d5g12/e67666f3f362059f204",
  "593f0a9b568cdddef01912001b9a86ff7f645d56cffffff0191a241d1a023f32g13/0f95207991f1ffffff",
  "8ff1f00f91f0g12/47d7fc33b323fb71510850000f501fa87448ccdccef8d00018d08f4ff4f46e76f6ffff",
  "fff85f824850002af22f1d51191dd3514c54f41958f0285008ffffff0fd0ff9b5199fffffffcdcfc2a7322",
  "ffffff529f104fdf54f2bf7feg17/cedffccedffcffffff4abf9242df30eaffbfffffff57df5d42ff107a9",
  "ff0fffffff29ff2ffbff8d39ff1ffffff46dff4e2bf32fcdcfc00101004ff10813478eefefe041090fffff",
  "f4c54f5445654ffffff001392fffffffefabf37333311935100f4145890ff44dff40b10f41f91f5931191f",
  "fffff4f54f4227a32ff515d0f18448f989caff44ccfdcdcffffff0f508d6f7ef64f5464ffffff0f1186cfd",
  "88c2ff2ff1f1115ffb3750f14045f10f50f5004ff3af6g18/4f54f42f3226ff70400f300f1f3011afb548e",
  "ffccc2f322a0f32884f74f64f7444ffffff0f31f64f7080affbff5f39155ff755ffffff1f30f00ff100fff",
  "fffcffcfc9f3591ffffff4f74f43f3733f6d454f2f6a226b73686b44acffcfc02940042f48a4ed4f4cedcc",
  "cg12/42d42032ff2f77f733139759039400ffffff9a9dc8139ff10f94f0979591ffffff46d4f4b3b733g14",
  "5/450f044566405f03084f468ccdcfc04f0200451a86f76f74f5664ffffff0f11af4450202ef22f151131f",
  "fffff0614f01c10f0445f64061ff00ff0f09719b1ffffff44d4f4f63226"]

/-- Packed bitset 3 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask3 : Nat := sunMask% [
  "fddffdfff99dfd9bffffffddffffddfffffffdg30/d9fffbfbfffddfddf99bf9fbfff9g10/bbffffffff9f",
  "ffff999dg165/dffbffdff9g14/dg32/bg11/eg11/dg17/9g11/dg195/effffeefffffffefffeg20/effef",
  "effefffeffeg29/efeefeg20/eefeg153/dfdfffdb9dfbdbbdg20/dffcg25/efffffaffbafbg12/dfddfbf",
  "baffffffffeffeffag17/efffffbffbg455/eedddfdfdffffff8dffag19/bfffag20/dfffffdffa9bffeff",
  "dfffffeffeffdg41/bfbbfffffffffeg10/efffeg20/eg10/efffefffbfffffbbfffeffefbefffbffbffbe",
  "effffffbffbffbbfbg13/efbfbffffddffffddg49/eg11/effffdfdfdddddffdfcffffdcdffddg19/dffdg",
  "13/eg13/ddffffffbffffffeffffdg10/9g28/9g19/9fffffffff8fdffffdfeffeffeffffbfffbbbffffff",
  "effeg10/dfcfffffdfddffdfffffcfceffcg32/eg29/cffcg11/efffffffefdg21/eg17/9d9fdffffcefcd",
  "dfcg32/bbfffcfddffeffeefdfdfffd99fffffffcffffcff9f9fefefffffcfdg15/effeg20/dffbfffffdf",
  "feg39/afeffcg24/8fffbbg14/cg20/efffffeg292/ddfdffb9fdfddffdfffffdg12/bbbg22/bbfffffdff",
  "fbbffffbd9ffdbbbffbf9fdf9bfdff9ffdg34/bfbg150/efffffffdf9ffbffffefefdfefffffff8fbfag19",
  "/bfbfffcfffffefffag31/efffffcf9ffbg31/9f9dg10/ccfccdccfffffff9dffdg20/affefefdcffaffae",
  "ffddbff9fdfffffffffb9daffbfdfcfffffffbfdfffffddg27/bff9dffdfdfffffffeg37/bfbfffffffeaf",
  "fbg20/a9ff9g14/bffbdfdffdffffffeg32/dfdeffeg34/bfbg10/ebfffffffffbff9fffeffffbefffffff",
  "feffeg23/efffffafbg290/dcdfffffbfbfffbfffffffcffcffffffffcfff8g25/dfddg14/bfbffffffccf",
  "ffffff9f9fcfffffffcf9g15/efffffbg150/dfdffffffff9dfbbdffffffdcddfdffffffcdffeg23/efeff",
  "9f9aefbef9dfbfdfffffffffdf9fd9ffbg12/8ffffb9fffb9g13/efbff"]

/-- Packed bitset 4 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask4 : Nat := sunMask% [
  "ffdffdfffd9dg10/ddffffddg38/ddfffbfffffddffdf9fffffbfffdg20/dfffffddddg165/dg56/bg11/e",
  "g11/dg17/9g11/dg473/bg24/dffcg25/efffffafffeg31/efffffag483/eddg11/cfffeg19/bfffag29/a",
  "dg12/eg47/bg23/efffeg31/efffeg17/eg53/dfffffdg50/eg11/effffffdffdddfffdfcfffffdfffdg20",
  "/dffdg27/dg19/dg10/dg48/dfffffffffdfdffffdfeffeffeg17/eg13/dg21/ceg35/eg29/cg22/efdg39",
  "/bffffffffcefedffcg39/dfffeffeeffffffff9ffffffffcffffcffffffffeg56/dg42/affffdg24/8g19",
  "/cg319/dffdfffffdg11/dg44/dfffbffffffddffdbbfffff9fffdffdfffffdg187/eg17/efefffeffffff",
  "feg29/efffffefffeg31/efffffeg65/ddg23/bffffffddffbffffffdffff9g13/dfffbg13/dg124/afffd",
  "g18/dffffdg41/dfffeg36/bg10/eg13/dfffefffffeg11/eg322/dcdfffffbfbfffbg10/dffffffffcfff",
  "cg25/dfddg14/bffffffffcg20/cfdg187/bffffffffeg10/efffeg25/efffffafffeg37/ag29/"]

/-- Packed bitset 5 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask5 : Nat := sunMask% [
  "fddffdffff9dg10/ddffffddfffffffdg35/bfffffddffdf9fffffbg24/dfffffdf9g166/dfffffdg306/e",
  "g32/eg11/effeg29/effefeg21/efeg153/dfdffffbbfffffbg59/bag16/ddfffbag501/dg11/dffag23/a",
  "g20/dffffffffag16/eg47/bg24/eg35/efffbg13/efffffffffbg11/bfffffbbg17/bffffffddffffddg4",
  "9/eg11/effffffdffdfdfffdfefffffcfffdg20/dg16/eg13/dg19/dg10/9g28/bg19/dfffffffff9fdfff",
  "fdffffeg11/bbg10/eg10/dfcfffffdg11/cffeffcg32/eg29/effcg11/efffffffffdg41/bffffffceffd",
  "ffcg40/dfffffeefffdg13/cffffcg59/bfffffdg42/affffdg24/8fffbbg35/efffffeg292/ddfdffb9fd",
  "g25/bbg22/bbg10/bfffffd9ffdfbfffffbfdfdffdffdffdg34/bfbg150/efffffffffbfffffffefffffef",
  "ffffffffbfag21/bg13/ag39/bg48/ccffcdccffffffffdffdg20/effeg14/dg24/dfcfffffffffdg34/bg",
  "54/bfbffffffffaffbg20/a9g17/bfffffdg44/dfffeg34/bfbg10/ebg12/dfffeffffbeg334/dedfffffb",
  "g16/cg12/cg28/dg23/cg10/9fdfffffffff9g186/bg24/eg32/effeffffbg16/bg40/efbff"]

/-- Packed bitset 6 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask6 : Nat := sunMask% [
  "ffdffffffdbfff9g54/dfffbg11/bg20/bfffffffffdfffffbfbg166/dfffffdffdg59/eg29/9g11/dg473",
  "/bdg58/bfffbg14/dffdfffbg15/eg485/ddg34/bfffag26/dffafbfffffdfffffefffffdg41/bg59/efff",
  "ffffbg15/bfffffffbg17/bg25/dfffffdg50/eg11/effffffdfffddfffffdfffffddfffdg50/dg14/eg74",
  "/cffffffdfeffeffefffffffffbfffffffeffeg12/dfffffdfddffffffffdfceffdg32/eg29/cffdg19/ef",
  "dg39/bddffffffcefedffcg40/dffeffeeffffffff9ffffffffcffffcffffffffeg47/dffffffffdg42/af",
  "fffdg24/afffbg36/eg298/dfffffbffffddg57/bbffffff9fffbbfffff9ffffbfdfffffdg197/bfffffff",
  "ffefffeg33/bfffffffffefffag31/eg42/bg53/bg10/bg11/bg11/bfffffbg11/bg36/bff9fffdfffffff",
  "ffeg47/eaffbg20/a9g69/effeg34/bfbg10/ebg16/effffbeffffffffeg325/dddfffffbfbg14/dg41/dg",
  "14/bg17/9f9fffffffffdfdg196/eg38/efffffffag25/bg15/ag29/"]

/-- Packed bitset 7 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask7 : Nat := sunMask% [
  "fffffffffd9g11/dfffffdffffffffdg31/dfffbfffffdffdff9fffffbfffbg11/bg15/ddg166/dffbg20/",
  "dg32/bg11/eg11/dg17/9g207/efffffeg11/eg32/effeg29/effefeg179/dg11/bg50/efffffaffbefbg2",
  "0/affffffffeffeffag23/bffbg455/eedfdfdfdffffffadffag19/bfffag20/dfffffdffa9g12/effeg47",
  "/bg20/efffeg31/efffeg17/eg13/eg14/bg17/bg12/dg50/eg11/effffdfdfddddfffdfcfffffdg24/dg1",
  "6/eg13/ddffffffbg11/dg10/9g28/dg19/9fffffffff9fdffffdfeffeffeffffbfffbfbg20/dg21/ceg35",
  "/eg29/cg22/efdg21/eg26/eefcddfeg37/dfdfffeffeefdfffffdfffffffffeffffcffffffffefffffdg5",
  "0/dffeg39/affffdg24/8ffffbg14/cg26/eg292/ddfffff9g27/bg23/bffffffdg10/ddffffbfffff9fdf",
  "fffdfffffdg34/bfbg150/eg17/efefdfefffffff8fffbg19/bfffffcfffffefffeg39/dg63/ddg30/ddff",
  "fffffffdffffdg13/dfffffdg11/dg34/bfffdg12/eg47/eag23/afff9g17/bdg46/dfffeg36/bg10/eg13",
  "/dfffefffffeg11/eg29/bfbg290/dcdfffffbg16/dffffffffcfffcg25/dfddg14/bffffffffccg19/cfd",
  "g21/bg164/bfffffffffeg10/efffeg31/efffeffffbg32/eg24/efbff"]

/-- Packed bitset 8 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask8 : Nat := sunMask% [
  "fd5f67fffff7fddffffcfffffcffcefddffffcffcfff5ff7ffdf77g19/aff2ffd5f57f9fffffafffeg10/2",
  "7g11/6ff5f97ffffffff5ff7fefff6ffdf7g17/7fffffffffdffffb9fbfffdfffffdf7ffffffffbbg10/bf",
  "fbfffdfbg11/3ffbffffffdfbffb9g10/bdfbfffffffffdffffbff7g296/efbf6fff3g12/cefeffeeffffd",
  "g10/5e6fffffffaff96fefef7feff2ffffffffbf3fffbff57fff9feffff27fbfff6fffcfefbff9g10/df7g",
  "151/d5d5ffe33fffff1fffd7ffffcddfffdffefffffffff77g15/e75cffcfcfffefeafff9dbfff9fffff15",
  "5fffbaffff9f0fffffffff98ffff139g16/bg443/7g15/dfffffdfdfff9ffbffff5g15/bffaffffeg15/df",
  "7ffffff2ffbg11/bfffffff7g15/df5g23/3ffff7f6ffeffeffffffffebfafff7ff7ff7feffffffffe7ff6",
  "fefffffefb2fff37ffffb3fffe7f26fefffeffbff7fefff6ffb7f6ff33b7g13/ef326fdff57fffffffddff",
  "7ff7g10/ddfffff7ffffddg22/dg12/5fd7fddffffffff7fdffffffff7g15/5ff7g14/7f77fffffffefffe",
  "fff7fffffffffeg14/bffffff7fff7f6fffffffefff7fefff7faffbfffffb7fffbg18/b7fffffffff7fefb",
  "f3bg12/7fef7f6ff5fd7g13/c7f5ffedfdffffffffefffffdfff7g13/e7fdffdfff7ffff7fffdfdfffffff",
  "feffdfffffffffdf5ffe5ff7ffdfffff5ff7g13/e7f77fddd7ffffffffd93fffdffeffddceffdfcffffffe",
  "ffd77ffffdfeg14/dfdfffbfb3fff15ffff9bfffb1f2ffbd9fffffffffb3ffffff5g15/dfffffbff2g14/d",
  "f9fffcff6ffcfcg17/7fffff4fffffffffaf98ffdfdfffbfb3ffff33ffffbfffaff8ffbfag17/1g15/df7f",
  "ffefe6ffc5df6ffffffffd5f7fc7ffffcdefefcdceeff5fcfffffffff7c76fffffffeffcffffcf7fefffff",
  "fff77fdd7fffe5c46g10/67fffffffff4ffff77f7fffffffd57f7ff7666ffffffff77f6fff1fffd7f4ffff",
  "ccefcdceefcdfcffdddffffd45eg13/dfff7feg11/d9bfffe1f06fd99ffffbf27ff1ff6ffffffffbbfffff",
  "ffffd5df7fe7226ffdcffff33fffdd5fffffffffefefffffffffa3fffff55ffffd4fefffffffa31fefffff",
  "ffafffffd13fffbb3fffb15ffff9ffefffffffe1g12/3fffffffffdddfffe7afefdff47fffffffffdffff7",
  "fcfffdccfffddfffcdfcfffffffff74g10/7fd7fcfff7ffff7ffdddg10/5f67fcdcffffdf4fff7ff7fff4f",
  "fff77f7g13/ef667ffff66ffbfffffbfffffff6ffdffeffdfffffbbfaffffff7ffdffefffffffbbffefdff",
  "f7fbg42/bff6g19/bff2fffff57fe73f6fff9fffc7f4ffcdecefcdceefedf8ffff5f7fffefefffffffaff8",
  "7fffffffbfbfffdf13ffdd7fffe5ff6ffffffffdf0g10/4ffff77g15/e7b26g11/7ffdff7g55/bffbg17/b",
  "7fb9g10/b9ff7ffbffffb9ff7ffffffffdffffbffb7fcdcfeff3ffffdfff7fd7f7ffffffffcdcfefffffff",
  "fdg16/a3f96g10/bfff7777f99ffffbfcfff898fffffffffb1ff6fff5fffb1397g13/b7b37ff5dffff3ff6",
  "ff9dg10/dcfeffffffff5fffff7ff7ff54f6ffffffff75f6fffcfffffeffff15f7ffbfffff14f6ffffffff",
  "dff7g26/5ff7ff77fffffdf7fff3fffff1f7fffffffffcfefffefeg11/7fffff6fffffffff1f6fffffffff",
  "bfffff9f7fff7g11/bg17/cfffff7f7fffffffffdfffff7f7fede5fffffffffb7g11/efffffffffaff8fff",
  "d5ffffdccg14/efcfffaff2ffff73ffb97fffb940fffffffff9fcfffffffff94ffffb7bg10/5fffbf73g15",
  "8/df1f7fffffffddffefdfceeff5fefff7ff7ff56f6g13/dfdf7ffff2ffd1f3fffffffff54f6fd99ffffdf",
  "67ff1ff6fff0f6ff1bb7fffffffddff7fff22f"]

/-- Packed bitset 9 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask9 : Nat := sunMask% [
  "fd5f67fffff7fddffffcfffffcffcefddffffcffcfff5ff7ffdf77g19/aff2ffd5f57f9fffffafffeg10/2",
  "7g11/6ff5f97ffffffff5ff7fefff6ffdf7g17/7fffffffffdffffb9fbfffdfffffdf7ffffffffbbg10/bf",
  "fbfffdfbg11/3ffbffffffdfbffb9g10/bdfbfffffffffdffffbff7g296/efbf6fff3g12/cefeffeeffffd",
  "g10/5e6fffffffaff96fefef7feff2ffffffffbf3fffbff57fff9feffff27fbfff6fffcfefbff9g10/df7g",
  "151/d5d5ffe33fffff1fffd7ffffcddfffdffefffffffff77g15/e75cffcfcfffefeafff9dbfff9fffff15",
  "5fffbaffff9f0fffffffff98ffff139g16/bg443/7g15/dfffffdfdfff9ffbffff5g15/bffaffffeg15/df",
  "7ffffff2ffbg11/bfffffff7g15/df5g23/3ffff7f6ffeffeffffffffebfafff7ff7ff7feffffffffe7ff6",
  "fefffffefb2fff37ffffb3fffe7f26fefffeffbff7fefff6ffb7f6ff33b7g13/ef326fdff57fffffffddff",
  "7ff7g10/ddfffff7ffffddg22/dg12/5fd7fddffffffff7fdffffffff7g15/5ff7g14/7f77fffffffefffe",
  "fff7fffffffffeg14/bffffff7fff7f6fffffffefff7fefff7faffbfffffb7fffbg18/b7fffffffff7fefb",
  "f3bg12/7fef7f6ff5fd7ff7g10/c7f5ffedfdffffffffefffffdfff7g13/e7fdffdfff7ffff7fffdfdffff",
  "ffffeffdfffffffffdf5ffe5ff7ffdfffff5ff7g13/e7f77fddd7ffffffffd93fffdffeffddceffdfcffff",
  "ffeffd77ffffdfeg14/dfdfffbfb3fff15ffff9bfffb1f2ffbd9fffffffffb3ffffff5g15/dfffffbff2g1",
  "4/df9fffcff6ffcfcg17/7fffff4fffffffffaf98ffdfdfffbfb3ffff33ffffbfffaff8ffbfag17/1g15/d",
  "f7fffefe6ffc5df6ffffffffd5f7fc7ffffcdefefcdceeff5fcfffffffff7c76fffffffeffcffffcf7feff",
  "ffffff77fdd7fffe5c46g10/67fffffffff4ffff77f7fffffffd57f7ff7666ffffffff77f6fff1fffd7f4f",
  "fffccefcdceefcdfcffdddffffd45eg13/dfff7feg11/d9bfffe1f06fd99ffffbf27ff1ff6ffffffffbbff",
  "fffffffd5df7fe7226ff5cffff33fffdd5fffffffffefefffffffffa3fffff55ffffd4fefffffffa31feff",
  "fffffafffffd13fffbb3fffb15ffff9ffefffffffe1g12/3fffffffffdddfffe7afefdff47fffffffffdff",
  "ff7fcfffdccfffddfffcdfcfffffffff74g10/7fd7fcfff7ffff7ffdddg10/5f67fcdcffffdf4fff7ff7ff",
  "f4ffff77f7g13/ef667ffff66ffbfffffbfffffff6ffdffeffdfffffbbfaffffff7ffdffefffffffbbffef",
  "dfff7fbg42/bff6g19/bff2fffff57fe73f6fff9fffc7f4ffcdecefcdceefedf8ffff5f7fffefefffffffa",
  "ff87fffffffbfbfffdf13ffdd7fffe5ff6ffffffffdf0g10/4ffff77g15/e7b26g11/7ffdff7g55/bffbg1",
  "7/b7fb9g10/b9ff7ffbffffb9ff7ffffffffdffffbffb7fcdcfeff3ffffdfff7fd7f7ffffffffcdcfeffff",
  "ffffdg16/a3f96g10/bfff7777f99ffffbfcfff898fffffffffb1ff6fff5fffb1397g13/b7b37ff5dffff3",
  "ff6ff9dg10/dcfeffffffff5fffff7ff7ff54f6ffffffff75f6fffcfffffeffff15f7ffbfffff14f6fffff",
  "fffdff7g26/5ff7ff77fffffdf7fff3fffff1f7fffffffffcfefffefeg11/7fffff6fffffffff1f6ffffff",
  "fffbfffff9f7fff7g11/bg17/cfffff7f7fffffffffdfffff7f7fede5fffffffffb7g11/efffffffffaff8",
  "fffd5ffffdccg14/efcfffaff2ffff73ffb97fffb940fffffffff9fcfffffffff94ffffb7bg10/5fffbf73",
  "g158/df1f7fffffffddffefdfceeff5fefff7ff7ff56f6g13/dfdf7ffff2ffd1f3fffffffff54f6fd99fff",
  "fdf67ff1ff6fff0f6ff1bb7fffffffddff7fff22f"]

/-- Packed bitset 10 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask10 : Nat := sunMask% [
  "fdg17/dg11/dfffffdg35/bfffffdfffff9g38/9g460/bg21/effeg26/affbffefefffeffaffffffffbfbf",
  "ffbg14/ag14/bffbg164/dfdffffbbfffffbfffdg11/dffeg29/eg15/bg12/ddfffbaffffffeg15/bbbg16",
  "/bg471/dffbg23/affffeg15/dffffffffag64/bffffffeg17/eg34/befffbfffffbbffffffefffffffffb",
  "g11/bfffffbbg17/bfffdffdg26/ddg47/dffffddg10/dg24/dg61/bg35/bg46/bbg21/dfdg14/cffdg38/",
  "eg29/effdg14/effffffdfffffdg35/bbfffdffeffffffffdfcffffffeg28/dfffffbffffdfffff9bfffff",
  "feffff9g39/bg68/affffdg11/bfffffbffffff8ffffbg41/eg292/ddffffbbg28/bg22/bg11/bfffffd9f",
  "fffbbffffbfdffff9g42/bffffffcg17/cfffffffffdffffdg29/eg11/ddg13/effcdfffffdfcg32/effff",
  "ffffefffffffffbfffffffeg15/bfag20/bbg10/bg42/bg22/bg13/bfffffffffeffeffffffffeffeg26/a",
  "ffag10/bfffffbg24/ag110/bffbg17/bffb9g17/bfffff9g16/bg12/bg24/cg42/bg16/effffbag197/bg",
  "65/bfffffbg17/bg46/dedfffffffffbg25/cg45/bffffffc9fffffffff9fdfffffffff9g186/bg15/dffe",
  "fffffeg28/dfffffffffdg13/dfffd99ffffdfeg15/bg18/bff"]

/-- Packed bitset 11 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask11 : Nat := sunMask% [
  "fdffe7fffff7g25/cffcg12/7g25/dffd7fdfffffffffeg11/7g17/7g11/7fefff6ffdg41/dfffffdf7fff",
  "ffffffbg17/dg13/3fffffffffdfbg35/7g296/efbf6fffbg15/effeeg15/5e7g10/96fffff7g15/bfffff",
  "f5ffffffeffff77fffffffffcfeffffbg164/dffdffeb3fffffbfffdg14/eg10/7g18/cg16/dbfffffffff",
  "b55fffbeffffbfbfffffffffbcffffb3bg515/affffeg15/dffffffff2g22/7g15/dfdg23/bg22/bfbg24/",
  "7g14/bffffffbffffff3fffffffffbff7ffffffffb7f7ffb3b7g15/337fdff57g79/ddg10/dg44/77fffff",
  "ffefffeg39/7feg11/7feg39/7fffffffff7fefff3g17/7f6ffdff7g65/7g32/df5fffffffffdg28/ddg10",
  "/dffffffffeg10/cfffffffffdffffffffeg27/9dffffdfffffdfffffddg17/dg24/eg14/dfdfffdffeg22",
  "/7g18/8g29/ag38/dfffffeff6ffcdff7ffffffffddfffeg11/edceeffdfcg10/df6g10/cffffef7g10/7f",
  "fffffffedc4eg21/4fffff7f7g15/6e6fffffffff7f7g10/dfffffffffdcffffdfdg11/dg18/7g22/5g12/",
  "7g14/bbg13/7fff6ffffdg41/dfffffd5g10/b1g16/9bg16/9g42/bfffdff47fffffffffdffffffcg10/df",
  "ffcdfcg10/4g12/d7fefff7g20/df6ffcfcffffdf5g10/6fffff7f7g13/ef667g22/eg17/eg78/7g22/eff",
  "ffff7fff3f6g20/ddg31/7g15/9ffffdfffffdffeffffffffdg12/5g25/6g14/dg101/bg25/bffcdfffffb",
  "ffffdfffffdg11/efefeffffffffdg17/bf96g16/77fddg10/c9dg22/b3b7g15/bb7g11/7g39/5f7g27/df",
  "7fffffffff7g13/7g29/7g11/7fff3fffff9g17/efeg17/6fffffffff1f7g15/9f7g33/cg23/7f7feff7ff",
  "fffffffbg25/cfffdfffffdfcg29/3fffffffffbfbfffffffff9fdfffffffff9fffffbfbg17/3g160/9g18",
  "/eeffdfeg10/6f6g25/d9f3fffffffffd4fefdfdffffdf77fffffffff4f6ffbbf7g11/7fff23f"]

/-- Packed bitset 12 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask12 : Nat := sunMask% [
  "fddf67fffff7ffdffffeg11/ddffffcfffffffff7fffff7g19/affaffddf77f9fffffffffeg10/37g16/b7",
  "g13/efff7g441/bg24/eg16/7eg11/bffffeffffffeffffffffbf3fffbff7g11/3g185/7fffbbfffffbfff",
  "dg11/dffeg10/7g18/eg17/bg10/55fffbaffffbf3g15/bbbg16/bg498/affffeg15/df7ffffff2g38/df5",
  "g46/bffffffff7g17/eg14/bffffff3fffffffefffffeffbffffffff6fffff7ffb3g17/3f6fdff57g25/dg",
  "11/dg36/dfd7fddffffffff7fdffffffff7g18/7g17/7fffffffeg39/7g17/7fffffffaffbg29/b7g13/bf",
  "fbg12/7fff7f7fffff7g16/dg24/7g23/7g10/dg11/dg11/7ffffff7g29/7fddg10/dfffffdffeffffffff",
  "dfcg39/bffbfff9fffffdfffffffbfffddg33/dfffffbg17/dfffffcg31/4g11/baffffffffbfbbffffb3g",
  "11/8ffbfag33/dfffffefeg155/7f7fffbg35/77g41/37g10/3ffffff7fffffffffbg13/7fff3ffffdffff",
  "fb3fffddg22/ebg11/d4fefffffffff3fffffffffafffffd9ffffbf7g10/9ffefffffffeg23/dfdfffffaf",
  "effff47g16/cg14/cg27/7fefff7fffffffddg13/67fcffffffdf5g18/7g13/efff7ffff66ffffffffbfff",
  "ffffeg24/7g14/bffefffffffbg45/7g19/bfffffffff7fffffeg41/eg11/7g29/7g47/6g14/dg58/bffbg",
  "20/b9g22/bbg16/bffffffdfffffbg23/dcfeg50/dffffffdffffbag13/6ffffffffb3g19/7g149/7fff3f",
  "ffffbg31/7fffff7fffffffff3f7fffffffffbfffffbf7fff7g11/bg41/7f7feff7fffffffffbg30/5ffff",
  "dccg29/3ffffffffbf51fffffffff9fdg15/b7bg10/5fffbf7g159/dfbg15/dffeg12/7fff7f6g25/dff3g",
  "10/5f6fd9fffffdf77fffff7fffff7ffbff7g11/7fff3ff"]

/-- Packed bitset 13 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask13 : Nat := sunMask% [
  "fdff77fffff7fffffffdg11/dfffffdffdg38/dff57f9fffffbg14/77g16/97g17/7ffdg35/dg41/dg23/d",
  "g334/efbfffff3g15/effefffffdg23/bg20/bf3fffbff5g11/7g10/efffbff9g164/dfffffebbfffffbff",
  "fdg11/dffeg32/cfeg10/bg12/55fffbeg17/8ffffbb9g491/bg23/affffeg15/df7ffffff2g14/bg49/3g",
  "22/bfbg39/bfffffb3ffffff37ffffffffbff7ffffffffbfffffbbg17/bf7fdff57g11/7g13/ddg47/dfd7",
  "fddffffffff7fdffffffff7g15/dg28/eg32/bg30/7g10/b7fffbg19/7g11/efbfbbg14/efff6ffdfd7g31",
  "/eg29/dfff7g19/effdg11/7fffffffffdffffffff7g13/effffffdf7fffffffffb7g15/dfcg33/dg12/d7",
  "ffff9fffffff7ffbg19/dg45/dg44/affdfdg11/33ffffbfffaff8ffbg41/eg159/efff7g15/efeeefeffe",
  "g50/eff6effbfffffbg17/bbg17/6ffffdffffffbg52/b3g16/9bfffbb3fffbf5ffff9g24/bg17/bffffff",
  "47g31/cdfcg26/cfff7g22/67fcdfffffdf5g18/7g13/efff7g40/eg30/7g76/57fefff6fffffffcg11/cd",
  "ceefedf9g23/ag14/df7fffddffffffff6ffffffffdf1g10/cg37/7fffff7g76/b7fbg11/bffffffbffffb",
  "9ff7g13/bfffffffffeg27/efeg26/bfbg33/bg23/bb9g168/7fffbfffff3g47/3g17/bf7fff7g29/cg23/",
  "7f7ffff7fffffffffbg25/cg41/3fff9ffffff7afffffffff9fdfffffffff9g24/7g161/3f7g13/dfdefff",
  "dfeg26/dfdf7g10/3g10/5f6fdffffffdf7g10/8feffbbb7g15/2ff"]

/-- Packed bitset 14 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask14 : Nat := sunMask% [
  "ffdef7fff937ff9bffffff6fffffeeffddg13/eg19/bf8fffbfa2fffdffffbfbffffffeeff1ffffbbf26ff",
  "ffffffdfffffbbb7ffffffffdefeg153/d6ffff50g17/dffffddg38/af7g11/75ffffffff9fdfffbff9ffe",
  "g11/bf7fffffffffcf5g159/abbafffbg10/efeefffffffff7ffffefeg15/bffbffafaeffeff2ffffbfffb",
  "fb7ffbff7ffffffffbff2fff7eg21/e7g155/7f7fff3f6ffdfffffd7g10/dffdffdg24/7feg11/afffbg11",
  "/bf1fffbffffdbf0g326/dffdffbff1ffffffffdff5ffdffdfffffdg10/7g27/bfbbg10/37ffbff5ffffff",
  "ff9ff9g14/bg13/7g27/ef66ffdfdfffdfffffcfffffff4g15/effaffefceg14/df77ffeff2ffef7fffdff",
  "6ffffeg21/df5g12/66fffffffffbffff7f7g22/7f6g27/76fffbfffffb37fffbfeefffffeffbffffffff6",
  "ffffffff33g21/eff56fedfdeg19/ddffffe7ffffcfffeg13/efffffefffffeff7fffdffffddf5ffefff7f",
  "c7ffefdff5g15/7ff7g43/eg21/7g21/bfffafbbg20/afbfffbffb7fffff7fffffffbf3bffffffffef7f7f",
  "ffffffdffc6ff5746fdfffffcf64ffedeceffffdffffffffe76f7g13/e77fffffee7ffff7g14/effceff77",
  "ffffff66fe7ef6ffdfffff77f7g19/efe6ffffffffdfffffdfccffdffcffdfddffffffffe7eg15/e77effa",
  "f9effaf22fffdffff9935fffff0fff71fff99faffefeg21/cd6g10/7c7g10/bfffffcfffffeg16/7eg17/b",
  "affffcfffff6efffbbfffff35fffbf2fff33g35/4g298/5ffffb1ffffddg16/ddfffffbfffff7g16/b7g10",
  "/bfffffd9ffffbfffffbbfffff1ffffbdg28/ddg13/47g13/c7fcffeffefffdfdffcg24/7ffffeffe7ffff",
  "fffddfffffff5ffeff66fcdffefddf46ffffffffdfffff7ff7g22/66ffffffffbfffffff6fffffefffffff",
  "ffbffffffff6g14/bfffffffeg42/6g23/effffffff7f77fefbaefffffffe7eeffefeeefffffffefffffff",
  "ef6g13/a7faffffffffbfb3ffffbffffff7ffffff7fbfafffbff2eg14/7g10/efeg16/df5fffdg46/bbfbf",
  "fffffffbffbg11/7ffffffffb9g35/dg11/dcfeff1f1efffffffffdg10/ddg11/cg29/ebfffffffff97dff",
  "ff4f6ffbeg13/7g183/5g11/5g41/7fffffeg17/7g11/7g35/6fffffffffede5ffaffafffbffffff77ffff",
  "cg15/ef4g21/afceg14/bb77g14/b9fcg15/bfbfffffffffddg165/dfbfffffffffcdffefdfffffcffffff",
  "7ff7g14/33affefdeffef3fffdfbfffffffffef7f6fd1ffffddf66ff7ff7ffffffff3ff7g18/"]

/-- Packed bitset 15 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask15 : Nat := sunMask% [
  "ffdffffffbbfff9bg51/bfbg15/bfbg15/bg12/dfffffbbbg518/efeg63/eg162/bg85/9fffbg334/dffdf",
  "fbg14/dg68/bffdffffffff9g17/bg44/eg41/afffffeg23/ag129/bfffffbbg16/bg17/bg25/dfffffdg5",
  "0/eg18/dffffddg10/cg115/bg29/bg23/bbg20/dffdfffffdffdfffffeffdg38/eg29/effdg14/effffff",
  "dg48/eeg41/efffffeg14/bfbffffffeg64/bfffffeg42/affffeg17/bffffffafffbbg35/eg298/dfffff",
  "bffffddg46/bg18/9ffffbfffffbffffffdfffffdg43/eg14/effcg44/effeffffffffddg10/efffffefff",
  "ffddg11/dg41/bg47/bg235/dfffdg82/b9g131/9ffffffeffffbeg323/eg10/dfdfffffbg75/bg17/9g17",
  "/bg180/bg48/effeg23/effffffbg23/bg21/"]

/-- Packed bitset 16 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask16 : Nat := sunMask% [
  "ffdff7ffff37ffdfffffff6fffffffffdg34/bffffffffeffffffffbfffffffffefffffffbff27g16/b7g1",
  "1/eg445/afbag50/bffbffafefffeffaffffffffbfb7ffbff7ffffffffbff2g26/eg156/7fffff7f6fffff",
  "fffd7g10/dg30/7feg29/1fffffffffbf0g332/bff3ffffffffdff5g22/7g27/bffbg10/37ffbff7ffffff",
  "ff9ff9g14/bg13/7g53/7g18/affffeg17/77fffff2g40/7g55/7g27/7ffffbffffff3g13/effbffffffff",
  "6ffffffff3g25/d7g37/dg36/dffffddf5ffffff7fdfffffdff7g15/7ff7g65/7g25/afbbg20/efffffbff",
  "b7fffff7fffffffbffbg12/7g11/7fff767g10/4g24/7g14/77fffffff7g22/cg11/6fff7ff7ffffffff77",
  "g21/efeeg17/eg21/7g16/e77effefffffaf2affffffffbfbffffff3ffffffffbfffffeg23/efeg71/bag1",
  "6/bffffffdfffff2g40/eg304/3ffffddg29/7g16/b7g10/bfffffd9ffffbg12/dg34/dg14/c7g13/cffcf",
  "ffffffffdg29/7ffffefff7fffffffddg10/eff66fcdffefddfc7ffffffffdg32/7g16/6g24/7g65/6g23/",
  "eg223/bffbg21/dg53/3g23/dg53/dffffff7f6fffeg13/7g183/7g53/7g23/7g57/efefffaffefffbg30/",
  "7g21/bfeg15/bg18/9fcg15/bfbg176/dfbg15/dg12/7g17/33bg10/3fffdg15/7fddffffddf77fffff7ff",
  "ffffff3ff7g18/"]

/-- Packed bitset 17 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask17 : Nat := sunMask% [
  "fffffffffb37ff9bffffff6g44/bfbg15/bfbffffffeeff5ffffbbff7ffffffffdfffffbbb7fffffffffef",
  "eg445/bfbbg50/bfffffbfbg11/bfffbfbfffbff7ffffffffbg186/7fffff7g10/d7g73/1fffffffffbg32",
  "8/dffdg17/5g22/7g45/bff7ffffffff9g17/bg41/eff6g22/7g15/effaffefeeg16/7fffeff2ffeg37/7g",
  "28/7g26/6g32/bfffffbfffffbg11/bffffffff6ffffffff3g25/dfffffdg32/dg36/dffffddg10/d7g92/",
  "7g49/efffffbfff7fffff7g23/7g11/efff7d7g10/5g21/77f7g14/77g30/dfff77fffffff7fffff7fffff",
  "fff77f7g19/efeeg17/eg21/7g16/e77effaffeg14/bf3ffffff6fff7g10/eg36/7g41/7g18/bag22/7fff",
  "fbf2fff77g334/7ffffb3ffffddg29/7g16/b7g17/9ffffbfffffbbfffff5fffffdg28/dg14/e7g13/cffc",
  "g39/7g16/ddg10/efffffcdffefddff7ffffffffdg32/7g41/6g65/eg23/eg160/5g87/dg53/3g77/9ffff",
  "ffff6fffeg339/bffbg34/7g21/bg17/bbg17/9g17/bg309/"]

/-- Packed bitset 18 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask18 : Nat := sunMask% [
  "ffdfffffffbg56/bfffffbffbffffffffbg20/bfffffffffdfffffffbg458/bfbg18/eg32/bfffffafafff",
  "effaffffbfffbfbfffbg14/ag26/eg162/bg55/eg11/ag17/dfffbg502/dfdfffffffffdg26/affffeg15/",
  "dffffffffag64/bg60/efffbfffffbbffffffefffffffffbg17/bg25/dfffffdg69/dffffddg10/dg115/b",
  "g29/bg23/bbg29/dffffffffeffcffeffcg32/eg29/effcg11/effeg55/ceffdffcg35/effffdfffffeeff",
  "fdffff99bffffffcffffdg35/eg23/bfffffdg42/affffcfffffeeg10/bffffffafffbbg35/eg298/dffff",
  "fbg29/bg22/bg11/bfffffd9ffffbfffffbffffff9fffffdg43/cg14/effcfffffeffffffffdg29/eg11/d",
  "dg13/effeffffffdfcfffffffffdg31/efffffffffbfffffffefffffefffffffffbg23/bg90/bbffffffff",
  "efeeffefeeg32/affag10/bbffffbg15/bffffffffag47/dg51/bg10/bffbg20/b9g53/bf9g10/dg54/bff",
  "fffffff9ffffffeffffbeg197/dg11/dg113/eg10/dedfffffbfffbg12/cg41/dg16/bg17/9fcg15/bg180",
  "/bfffffffffddg10/dg26/effffdfffefffffdg11/efffffd9g23/bg21/"]

/-- Packed bitset 19 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask19 : Nat := sunMask% [
  "fdg17/dg11/dfffffdff9g32/bfffffdffdff9fffffbg17/bg14/9g14/bffffffdg15/cfffdg13/cg29/cf",
  "dfffefffffffdfdfffdfffffffdfffffffffdfdg13/dfffdg22/8ef9ffffffffeffecfccfffffffcefceg2",
  "5/bffbffffffffeag10/99fbg14/9ffacffbfbfffff9fffbffdg16/eg148/dfffbb99fffebafffffddffff",
  "fffffdcefeffccg19/bafbbfeefeffbeffafffffffbbdbfffbfddfff99fffffeafbbbbffffdefffbff9g16",
  "4/df9dffdb9fdffbbg14/cdfdedg25/effefccfefdaefeafbdbfbdfffffffdfdddffbaffdffeedffffff8f",
  "f8ffbfbbbg16/bg149/ag11/effeffeffffffffeffffffffbg26/effefffffeffffffbg10/ebg10/abffff",
  "bg183/dfdfdffffffedfeedfffffffffcedb9ffbdg18/bfffag20/dffffffffadg18/bg43/bbffefffeg13",
  "/efbbag31/affbafffbfffffbbffffffaffffbffffbfffbffbffffbfffffbbg14/bffbfffcffdd9f9ffdfe",
  "bffffeffefffffffdddffdbabfeg20/abfafffffffbaffafffdfdddddffdf8fffff8bfffffbfag14/b9fbg",
  "13/bag10/dffdg23/cfdfff99g28/cfdefffbfffffbffffbfdfffffffff9fdfffedffffbffcff8fffffbbg",
  "13/effeffffdfcdffdffdffffffccffcfffffffcfffedccfffdg19/effeg26/cffcdg10/efffffffcfdfff",
  "dfdg15/eeffffffd9g10/baffeffeefffffffcdfcff9bf8eg25/dfdcffaffaefffdfffdf9bffffffeffbf8",
  "ff9ffaffbbffffcffcg23/eg20/dffdg40/bbafdffdg12/bg11/8fffbbg14/cffdg316/ddffff99g21/ddd",
  "fffbbg22/bbbffffdffffbffffff9ffffbbbfff9fdffff9g40/bfbg150/ef9d9ffdfffbffeffdedffffffd",
  "dfdfd8bb9ag19/bbbfffcdfdfdabfbag21/99g16/99g41/effecfccdfffffffcdfeddcfcdg20/effefecdc",
  "fdfffeeffdfffddfdffdfffffffddffdffdecdffffffefdcg33/bfffdg50/bfbfffffffeaffbfffffffdfd",
  "ffdffff9dfa9ffdfffffffbbfffffbfffdf9g15/eag25/efdfffffffffcfdg26/bbbg10/abg12/dfffcdff",
  "fb8fffffffdffbbg29/bg149/dff9ffdg13/dg12/8ffeg32/ag10/ddffffdfffffffffdfd9ffffdffffffc",
  "ffcff9g17/bfffffffdedfffffffffbfffcfffeg13/cffccg25/effeffbfffafffffbfbf9ffffffccfffff",
  "ff9f9fdfbfffff8f9g21/bg150/cd8ffdddffdfffag14/ccfcfdcefdeg25/ddfdffeeffeffd9bbdfffffff",
  "ffdfdfc9ffddfdfefffbfffcff8ffdfbfbg14/efaff"]

/-- Packed bitset 20 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask20 : Nat := sunMask% [
  "g85/bfffffbg32/bg169/bg53/bg11/eg11/bg17/bg192/bfbfffffbg24/eg20/affbffffffffeffefffff",
  "fffbg20/eg17/bg178/bg48/efffffffefffefbg20/ag14/afffffbffbg17/bg455/eeg41/ag29/ag64/bg",
  "20/efffag31/efffeg17/ag28/bg14/bffbg63/eg11/eg17/eg47/eg44/bg31/efffffffffbg16/bg11/bf",
  "feffffffffbbg55/eg24/eg29/eg22/eg23/eeg25/eeg17/eg31/effeeg17/effffeffbfffffbbffffeg93",
  "/ag17/bg11/affffbg14/eg326/bg27/bg47/bfffffbg47/bfbg152/bffffffffbffffffeg13/abffbg19/",
  "bbg10/efffeg218/bg56/bfffffffeeg23/ag11/bg98/bg10/eg17/efffffag11/bg29/bg293/eg32/efff",
  "eg41/bg10/eeg19/eg174/eg13/bg20/efffeg31/efffeffffbbg31/efffffffffbg14/efbff"]

/-- Packed bitset 21 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask21 : Nat := sunMask% [
  "g85/bfffffbg47/bg442/bffbfffffbg18/effffeeg19/bfffbg19/bbfbfffbfffffffbffffffefbbfffff",
  "ffefffbffbg172/bfffffbg14/efffeg31/effeg29/ag14/bffafffffbg17/bg474/bg23/ag29/ag194/eg",
  "35/effeg23/eg26/efffffeffffffffeg32/eg43/bbg28/eg12/bffffbg29/afffffbbg13/effeg39/eg10",
  "1/eg19/bg14/effeffbffbg29/eg17/bfffffffffbfaffbg38/eg66/ag17/bg11/affffbg341/bg53/bg21",
  "/bfbfffbg49/bg152/bg11/eg17/abffeg19/bg324/ag11/bg28/eag37/eg29/bbg28/efffffag41/bg152",
  "/bg29/bffeg62/bg14/effbg17/bg23/eg17/efffeg25/eg15/bfbg17/bg35/bg150/efeg11/bg15/effff",
  "feg59/eg19/ag21/efaff"]

/-- Packed bitset 22 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask22 : Nat := sunMask% [
  "fdg35/dg35/bfffffdffdff9fffffbg32/9g236/ag32/cg14/bffdg170/bbbffffbbg24/dg20/affbffffe",
  "fffeffaffffffffbfffffbffdg11/ag14/bff9g164/dfdffffbbfffffbg48/eg14/dffbg10/ddfffbaffff",
  "ffeg15/bbbg16/bg471/9ffbg23/ag20/dffffffffag63/bbffffffeg17/ag34/bafffbg13/afffffffffb",
  "g11/bfffffbbg17/bfffdffddg34/eg20/effeffffffffeffefffdfddfdfffdfefffffcg24/dg16/eg44/9",
  "g28/effffffbfffffbffffffdfffffffff9fdffffdg16/bbg21/dfcg56/eg29/effcg11/efffffffffdg41",
  "/bbfffffeeg17/eg27/ddg10/dg13/effff8g65/dg40/bfaffffdg12/bg11/8fffbbg334/ddffffbbg27/b",
  "bg22/bbfffffdffffbffffff9ffffbfffffbfdffff9g40/bfbg154/bg13/eg14/bbfag20/bbg10/bffag39",
  "/bg48/ccdg13/dffdg20/effeg14/dfffdfffffdg14/dfcdffffffffdg34/bg54/bfbffffffffaffbg20/a",
  "9ffdg14/bfffff9g42/efdg38/bfbg11/bg12/dfffeffffbag41/bg292/dedfffffffffbg25/cg41/bg10/",
  "ccfffffffff9fdfffffffff9g186/bg24/eg28/dfffeffeffdffbdfffffffffdfdfdg24/bfbg14/efaff"]

/-- Packed bitset 23 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask23 : Nat := sunMask% [
  "g85/bg23/bg29/bg22/eg17/eg29/eg80/aeg16/eg63/bg19/aeffbfbfffffbfffbg19/eg155/bfffffbg1",
  "7/efffffeg21/affbg20/bg19/eeg10/efffbffbg166/bg11/bg18/eg29/efeg11/bg20/eg14/bffafffff",
  "bg17/bg149/ag14/effeffffffffeffffffffbg26/eg15/bg22/abffffbg240/ag29/ag229/bbg23/bffbg",
  "56/bffbg13/bbg43/bg42/bg22/efffffbfffffafffffbg14/effeg32/efffffeg24/eg76/eeg25/efffff",
  "fffeffefffbfeg59/efffffeg11/eg23/eg65/bag17/bg11/ag346/bg27/bg47/bg53/bfbg152/bg11/eg1",
  "7/abg22/bbg290/bg32/eg11/bg28/eag439/eg35/eg42/bg10/eg338/"]

/-- Packed bitset 24 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask24 : Nat := sunMask% [
  "g144/9ff88a3fbbf3g12/3ffc00dfcccc3f8840ff991f7fce551f88209f8f003ffa2fffffff1f99119ffc8",
  "f9f88083f9c565f8a14bfffbfffaef23feaa2ffffff1f9d111f890ffffa8ffffbfffffdcfffff9ffffccff",
  "ff8cffff89ffff99ffffecffff8fffff88ffffaag10/99ffff88ffff88ffffcdffffa9ffffaaffffefffff",
  "aag10/c8fffffff5fcc47ffffff5fcd56dfdfdd5ffc4fdfeccc7fec44ffdd5fffffff7fcf64dfccc45fff4",
  "7ffffff5fdd55dfcccfdfddfddfcf54dfcedc7ffe6effffff7feee6ffffff5fcc65dfcdcc1ff80a3ffbfb9",
  "ff94affffff9ffc8cfff8cc7ff81cfff91ffffe6e3ffa2adffc4c1ffc0bffffff3ffb3b9ff8ff9fff091ff",
  "c1d9ffa987ffe6efffefa3ffeaaffffff1ffc081ff9593faa32ffffff3fab22bfafba3fff73ffaaea3fab2",
  "27fbbffffee66ffffffbfaa22fffa23ffffff7fbb3fbfeaafbfaa2a3fafb6ffffffbffbbb3faef2ffafa2f",
  "fffffffae22bfab629f888fbfbfff9f99afff9f9f9ffc8fffffffffcccfdf9f9fffffff9f8fafdfcfcf9ff",
  "ccfffffff9fd99f9fc98f9fa88f9f8c9fbfaabfbffaffbffeffbfafafffffff9f8ccfdfdddfffffff7ffff",
  "f1f9902bf9f981ffcf0ffffff3f981f5f991f5fdef41ff8f09f98101ff80bffffff1fb9199fd88f9f9a081",
  "f9c541f9a10bffeaa7ffff63fbaa2ffffffff9d001f9f00g144/bfbfaa3fbff35fef469f8f9f3fff22ffaf",
  "ea3fcf017f9f9f5fcff49f8faaffffff1fff03g12/9fcfafbfaf2f1f9f9f5fcf54bfefaag18/9f8fff1f8f",
  "081f8c4f3fbfff5fedcf9f8f9f5ffc4fffffff3f9d1f5f9f1f5fce4f1f8c2fff8c0g19/dfcccf9f8c0f1f8",
  "c1f1f8e9f3ffe2f3fbg15/df8eff1f8d0f9f889bffbbfb9f899fbfffbb9fff99df88ddbf8899dfb99fdfce",
  "dfdfccfd9f8a999ff89bffffff9f99f9dfccdf9fcab9ffffff9f9b99bfeabbffaefbbfbbbbffffff9f8c9f",
  "df999bfff917fffff7ff9f0fffcf98fffc00ff89c8ff8801ff9f1fffff7fff8820ff8c88ffff23g14/cccf",
  "ffff09ff8c17ff8af0ffee2fffaff2ffbaa2ffffffff8d00ff89001faa023fbff31f8d029fff981ffc00ff",
  "9fd9bf8a087fbbffffce441f88a19f88f41ff803ffffff1f9911bfcf8f9f98085f8c141f8a123fee2a3fef",
  "ff3faab2ffffff1f8e081f99047fdd5f7fffffffdddfffffdd7ffd57ffdddd7fdd55ffffff7fdf557fdd75",
  "ffdd557ffd57g14/dddfffffff7fff557fdf577fff7g19/7fdd557fdf55df8c8fbffffb9f8d8adfcfdc9ff",
  "c88df8cc8ff9c88df9d9fdfcecfbfacab9fff9fffffabffffff9f9f999fce8f9fdff89f8c9cffffffbfeea",
  "abfaefag12/9f8c889f8d893ffb2f3ffff31ff9029fffbc1ffd80ffffc8ffffff5ff91fffffff5ffd749ff",
  "9009ff99g13/9ff9ff9fff091ffd94fffb10bffbaaffffffbfffaaffffff1ffd00ffffff5fccc6ffbbff5f",
  "894adf8ff85ffd51df89c87f884f5fdd5fffcef47f8864ff88405ff843ffffff5fdd59dfffdfdf8a48ffff",
  "ff5f9a52ffea6a7feeff7faaf2ffffff5f8e40df89c83fa8f2bffbf3ffffffdf8ffa1ffef0dfecfc3f99f1",
  "5f99ff5fcef43fe8f29f8cf01ffff3ffffff1f99f3dffcg11/df41ffbf17feafa3faef33faaf2ffffffffa",
  "ef29f89f89f8c8affffff1ffd029f8f98fffc00df9fd97fcc445f9d1f5fcf441f9c209f8c8cfffc83fffff",
  "f1f9d11bfeeafffffff1f8c141f8ef13fee2a3fbef23faea2ffffff1f8e005f8d20bf8ff7bffbf7dfcdff9",
  "f8ff89ffcf0df99f9bf88f8dff9ffdfcef49fa8f49f98f19ff8f3ffffffbfbbf3ffffff9f88f89facf49f8",
  "af0bfeafbffffffbffaf3ffffff9fccf09f89ffdffc46fffff7dffdf6ffffdedffc46dffeeefffc4edfffd",
  "g10/e66dffc46dffddg13/dffccfdffcfefffd57g15/ef6fffee7ffffffdffc46dffdc65f99133fbbf3g18",
  "/df99d9bf9911ffffff5fdf551f99719f9911fff9bfffffff1fd9119fdf9ffffd5d1ffd1f1f9f1f3ffb3bb",
  "fbff37ffbf3ffffff1f9d111f99159ffc8f3fbff35fcd4f9f9f99bffc89df8ccf3f9c015f9d1f5fce451f8",
  "ef5dfcc4g13/1f9f11bfeeaf9facfbffffff9f8e113fee2b3faefb3faee3ffffff5f8c313fbf23bfc8caff",
  "ffff1fcb4affdfdc1ffd40dfcaf83fc86fdfd95fffffff1fcce09fcc4f1ff84fffffff1fd95f9fcccf9fc8",
  "581fdd541fca507fee6effffff3feae2ffffff5fcc443feb629fa8f63fbbf73fabffbfaffebffff6ffffff",
  "ffa8f45fb9ff5feff61faff4ffffff9ff8f7ffffff3fb9f5bfeaff9fe8fcdfecf49feafc7ffefe3faef7bf",
  "aff6ffffff1faff51fa9fc5fcf667ffff7dfcd46dfcfde5ffc44dfccfc7ffc44ffdddf5fcf445fcc64dfcc",
  "455ffcc7ffffffffdd5dffffffdfcc4cg15/efe7feef67feee7ffffff5fce455fcd441fff26ffffff1fff0",
  "6ffffff5fff14dfffcc3fff047fff1fffffc41ffff49fff141fff87ffffff3fff37ffffffdfff4c3fff141",
  "fff9dffffffbffffebfffaeffffff9fffacffff043fff2e7ffffbbfffaabffffa3ffffaffffff7fff2afff",
  "fbf7fff6e3fff3abfffaebffffbffffff3fff3bbfffafbfff2a3fffbe3fff3a3fff2a7ffffe3fffaffffff",
  "fbfffaa3fff3affffffbffbfb1fc902ffffff1fff33ffcaea3fc902ffffff5fcec61fc8f2bfea221ff803f",
  "fffff1fd913bfc88f9fc81b1fcc3f5fce563fea2a3feef2ffeee6ffffff5fcf231fcd1a"]

/-- Packed bitset 25 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask25 : Nat := sunMask% [
  "g144/9ff88a3fbbf3g12/1ffc00dfcccc3f88005f991f5fce441f88209f8f003ffa2fffffff1f99119ff88",
  "f9f88081f8c141f8a10bffbbfffaef23faaa2ffffff1f9d111f890ffff88ffffbfffff98fffff9ffffccff",
  "ff8cffff88ffff99ffffecffff8fffff88ffff88g10/99ffff88ffff88ffffc9ffffa9ffffaaffffefffff",
  "aag10/c8fffffff5fcc46ffffff5fcd46dfdfdd5ffc4fdfcccc7fcc44ffdd5fffffff5fcf64dfcc445fff4",
  "7ffffff5fdd55dfcccfdfddfd5fcf54dfcedc7fee6effffff7feee6ffffff5fcc44dfcdcc1ff80a3ffbfb1",
  "ff90affffff9ffc88dff8c83ff808fff91f7ffe6e3ffa2adffc4c1ff80bffffff3ffb3b9ff8ff9fff081ff",
  "c1c9ffa987ffe6efffefa3ffaaaffffff1ffc081ff9193faa22ffffff3fab22bfafba3fff33ffaaea3faa2",
  "27fbbff7fee66ffffffbfaa22fffa23ffffff3fbb3fbfeaafbfaa2a3fae36ffffffbffbbb3faef2ffafa2f",
  "fffffffae223fab229f888fbfbbff9f898fff8f9f9ffc8fffffffffcccfdf9f9fffffff9f8fafdfcfcf9ff",
  "88fffffff9f999f9fc88f9f888f9f8c9fbfaabfbfeaffbffeffbfafafffffff9f8c8fdfdddfffffff7ffff",
  "71f99029f9f981ffcf0ffffff3f980f5f991f5fdef41ff8f09f98001ff803ffffff1f99119fd88f9f98081",
  "f9c141f9a10bffaaa7ffef63fbaa2ffffffff9c001f9f00g144/3faf223fbff35fcf469f8f9f3fff22ffaf",
  "ea3f8f005f9f1f5fcff49f8fa8ffffff1fff03g12/9fcf8fbfaf2f1f9f1f5fcf54bfefaag18/9f8fff1f8f",
  "001f8c0f3fbfff5fcd4f9f8f9f5ffc4fffffff3f9d1f5f9d1f5fce4f1f8c2fff8c0g19/dfcccf9f8c0f1f8",
  "c1f1f8e1f3fee2f3fbg15/9f8cff1f8d0f9f889bbfbbfb9f899fbfffbb9fff99df88d9bf8899df999fdfce",
  "dddfccfd9f88999ff89bffffff9f99f9dfccdf9f8899ffffff9f9b99bfeabbbfaefbbfbbbbffffff9f8c9f",
  "9f8999fff913fffff7ff8f0fff8f98fffc00ff88c8ff8800ff9f1fffff77ff8820ff8888ffff03g14/cccf",
  "ffff08ff8c14ff8af0ffea2fffaff2ffaaa2ffffffff8c00ff89001f88023fbbf31f89029fff981ffc00df",
  "9fd93f88007fbbffffce441f88209f88f01ff803ffffff1f99119fcf8f9f88081f8c141f8a103fea2a3faf",
  "ff3faaa2ffffff1f8c001f89007fdd5f7ffff7ffdddfffdfdd7ffd55ffdddd7fdd55ffffff7fdf557fdd75",
  "ffdd557ffd57g14/dddfffffff7fdd557fdf557fff7fffffff7g11/7fdd557fdf559f8c8fbfbffb9f8d8ad",
  "fcfdc9ffc88df8cc8bf8c88df9d9fdfcecf9f8ca89ffd9fbffeabffffff9f9d999fcc8f9f8ff89f8c9cfff",
  "fffbfeeaabfaefag12/9f8c889f8d883ffb2f3ffbf31ff9029fff981ffd00dfffc8ffffff5ff91fffffff5",
  "ffd649ff9009ff98bg12/9ff9ff9fff081ffd14fffb10bffbaaffffffbfffaaffffff1ffd00ffffff5fcc4",
  "6ffbbff5f8942df8ff85ffd51df88c87f884f5fdd5fffcef45f8860df88405ff843ffffff5f9951dfdfdfd",
  "f8848ffffff5f8a507fea6a7feeff7faaf2ffffff5f8c40df89c81f88f23fbbf3ffffff9f8ff81ffcf0dfc",
  "cfc3f99f15f99ff5fcef41f88f09f88f01ffff3ffffff1f99f1dffcg11/cf41ffbf13feafa3faef23faaf2",
  "ffffffffaef29f89f89f8c8affffff1ffd029f8f98fffc00df9dd97fcc445f9d1f5fce441f8c209f8c88ff",
  "fc03ffffff1f9d11bfeeafffffff1f8c141f8ef03fee2a3faef23faea2ffffff1f8c001f8d009f8ff2bfbb",
  "f3dfcdff9f8ff89ffcf0df99f9bf88f0dff9ffdfcef49f88f09f88f09ff8f3ffffffbfbbf3ffffff9f88f8",
  "9f8cf49f8af0bfeafaffffffbfaaf2ffffff9f8cf09f89ffdffc46fffff7dffdf6dfffdedffc46dffcceff",
  "fc46dffddg10/e66dffc46dffddg13/dffccfdffcfedffd57g15/ef6fffee6ffffffdffc46dffd461f9913",
  "3fbbf3g18/df99d93f9911ffffff5fdf551f99319f9911fff99fffffff1f99119fdf9fdfdd5d1ffd1f1f9b",
  "1f3ffb3b3fbff33fbbb3ffffff1f9d111f99119ffc8f3fbff35fcd479f8f999ffc89df8ccf3f8c015f9d1f",
  "5fce451f8cf1dfcc4g13/1f9d11bfeeaf9f8cf9ffffff1f8e113fee2b3faef33faea3ffffff1f8c013faf2",
  "39fc8caffffff1fc942dfcfdc1ffc40dfc8f83fc84f5fd95fffffff1fc8609fc84f1ff84fffffff1fd95f9",
  "fc8cf9fc8481fcc541fca507fee6effffff3feae2ffffff5fcc443feb621fa8f63fbbf71fa9ffbfaffe3ff",
  "ef6ffffffffa8f45fb9ff5feef41faff4ffffff1ff8f7ffffff1fb9f5bfeaff9fa8fc5fecf49faafc7feef",
  "e3faef63faff6ffffff1faff41fa9f45fcf467ffff75fcd46dfcfdc5ffc44dfccfc7ffc44ffdd5f5fce445",
  "fcc64dfcc445ffc47ffffffffdd55ffffffdfcc4cg14/eefe7feef67feee6ffffff5fcc445fcd441fff06f",
  "fffff1fff06ffffff1fff04dfffcc3fff045fff1fffff441ffff49fff041fff07ffffff3fff37ffffffdff",
  "f4c1fff141fff15ffffffbffffebfffaeffffff9fff8cffff043fff2a3ffffbbfffaabfffba3ffffafffff",
  "f3fff2a7fff3f7fff6e3fff2abfffaa3ffffbffffff3fff3bbfffafbfff2a3fff3e3fff3a3fff2a7ffffe3",
  "fffafffffff3fff2a3fff2affffffbffbfb1fc902ffffff1ffd13dfc8ca3fc802ffffff5fce461fc8f2bfe",
  "a221ff803ffffff1fd9139fc88f9fc80a1fcc1f5fce563fea2a3feef27feee6ffffff1fcf021fc902"]

/-- Packed bitset 26 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask26 : Nat := sunMask% [
  "g576/5fffcefffbff9ff9feg10/eefff8cefffb5g10/e6fffffffdfff6e3ffe2g23/1f9fffff9fff9f7fff",
  "fefffeff3fffafffffff5ffd9f5fffff7fff77ffffff3ffbffbfffbf3fff77fffaee3ffb277ffffffffe76",
  "fffffffffb37fffa37fffffffffbffffffeffffa6fbffffeffffffbfffbffffffefffff6g10/b7fffff6df",
  "dfcfffbfffdf99ffff9f9ffffeafffffffffdddfffdfffffffffdfffffdfdfefdffcg10/d99fdfdb8fffbf",
  "cfdf9cg17/effffbfafffffffdffddg439/7fdf4fffffff5g11/7fff6fffffff3f9d1f5fdf7f7ffe6f5ffc",
  "6fffff2g19/dfdecfff9c0fff9dff9f9f9f3fffaf7g17/dg11/dfdfdfffbfff9ff9ffffffffbfffffdf99f",
  "fff999fdffdffdfdfdfdffdff9f9bbf9ff99fffffffff9bffdfdfdffffbbfffffffbf9fffbg11/bfbbbg23",
  "/d7g14/dffffffff7fff9dfffdfd7g15/9g13/7g16/dfffffdfffddffffdff7g11/7fffbg13/7fffff77ff",
  "ff77fbff77fbffeffffbf7fff26ffffffffbf2f7g10/67ffbaffffff77ffb27fffffffffb37ffffag13/7f",
  "ff377fffff7fffff7fbbbeffffff7fffbffffffe7fdfff7g21/77ffdddfffdd57g12/7ffd7fffdf777ffd5",
  "7g14/dfdg13/7fdf5g25/7fffd77ffff7dfdfffffffffdfffffdfdfffbffebedfbffeff9dbfffddffdffef",
  "fbffcbg11/bfffffffff9fff9fdebfffdfffbfbg33/dfffffbg11/3fffff5ffdff9fffbf3fffbfffffefff",
  "ffff5ffd7fffffff5ffd7fbffb2f9ff99g23/af9g39/9fffffff5fdff6ffffff5fddfedfdfff7fff77dfdd",
  "ce7fdc4g10/ef67ffc6fffdfef5ffc47g12/dfffdfffde4effffff5fff57fffffffffeff7ffef6ffffff5f",
  "ffd7fffffefffffffffbf7ffffffdf9fff3ffef6dffcfe7fddf7ffffff5ffefe3ffcffffffff9ffff7g15/",
  "eg11/dfe3ffff77fffff7ffef73fbaf6g11/79ffffedfdffeffffff3ffdfe9f9ffffffef6ffffff7ffcf75",
  "fddffffdff61ffcff9f9g17/9df7bg13/9efe7ffff7bffffe7ffef6g12/1ffff75ffff6fffff7g23/7ffbf",
  "ffff9g14/7ffffffff9ff7fffff7ffffffffbff7ffffffffdfffffbfffffdg20/7g22/66ffffffdg15/67d",
  "fffeeffffefdg15/6fffffffdg21/effffffeg23/effffe7ffffffdfffffdffff65fff573fbbg20/df99df",
  "bf9917g12/1ff97f9ffb3ffff9bg10/b379fdf9fffff5fffffff1fdf1fffff3fffffff7ffbf7g12/3ffff7",
  "g12/7fdfffffffffbfffafffdfcf3f9fag13/3g29/bfffefffbfffffffffbf9f9f7fffafffffff3g15/bf3",
  "fffffffdfcfffffffffdbfeffdfdfffff76fffafefff86fffdf7g10/cffffdf6ffff95g10/95fffdfcffff",
  "fffffddg12/6efffffffffae6g11/7fffff6dfffff3fbff73fbfffbfbfffbffff6ffffffffbcf75ffdff5f",
  "fff61g11/9ffdg10/bdf7bffffffffcfeffffffbfffff7ffffefffef7g17/71fffff5fdf777ffff7dfddfe",
  "dfdfdf7ffe66ffdcfefffc4fffddff5fdf467fffffdfdff7dffccfffffffffddg35/ef67ffeeg13/dffff7",
  "7fff76ffffff9ffffeg10/76dfffee7fff07g10/ce1fffff9fff3g17/37g10/4effffff1fffdg12/ebfffa",
  "effffff9fffbg157/bffbff5fd9ffffffff3fff3ffffbee3fd94fffffff5fdefe1ff8ffbffbae1ffd1ffff",
  "fffffdf1fbffaafffd8ff9ffcff5fdfdffffffefffefefffeeeffffff5fffbf5ffffe"]

/-- Packed bitset 27 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask27 : Nat := sunMask% [
  "g580/cefffbfffff9g17/ceeg15/e6g11/7eg28/3g11/dffffffefffeg17/dg156/cfffbfffffbbffffbg4",
  "8/eg11/d9ffffbffffbfeffffeg17/effffbfbg515/ag29/2g51/dfdg10/9g16/dfffff9d9ffffdg16/bbb",
  "g15/9bffffdfffffffbfffffffffdg17/bbbg23/d7g27/dffffdfdg58/dffffdff7g11/7g23/7g14/bg23/",
  "bfeg12/6g11/7fffff7fffffffffbg25/7g14/bg23/dg29/dfffffdg25/7ffffff7g32/df7g39/dg32/eff",
  "9dg11/eg28/bfffffdfffffdg73/bg41/2g29/ag54/eg28/eefffeeg10/efeg10/eg28/eeeg47/eg11/7ff",
  "ffffff9g12/cffffdg32/7g35/7g11/7ffbbf7g11/7g50/ddffffdg29/ddg16/deg17/eg31/7g32/9g23/b",
  "ff7fffff7ffffffffbg23/dg20/7g22/67g29/effffeg108/7fffbg22/ddfffffdg23/bg17/bffffdg17/d",
  "g38/7g14/dg25/bg63/9f9g39/dg17/dfdg10/efefffeffffdg19/7g16/95fffdg11/ddg12/7efffffffff",
  "bf7g11/7fffff7g11/7g27/cg13/6g27/df7fffffffffefeg41/7ffffffffdff7ffffffffddffffdfdffff",
  "fffffdefefffccfffdfffffffc6g11/7g14/ddg35/ef6g23/7ffff76g28/eeffffcg11/cg11/3g17/37g22",
  "/dg12/effffbg178/bg18/eeffddeg10/efeg26/df3fffffffffdcfffffcffffdffffffffefffefeg24/"]

/-- Packed bitset 28 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask28 : Nat := sunMask% [
  "g585/bg23/cfefffbg11/e6g11/6effff2g23/bg40/dg12/7g17/bg16/b27fffffffffe76g10/77fffaf7f",
  "ffffffffbffffffeffffaeffffffeg10/bffffffeg17/7ffffffffdg17/9f9g21/dg17/dffffffdg10/dfd",
  "fffdbafffbfefffdcg22/bfag10/dg442/df7g33/bf3fffdf7ffffe6g11/ag27/beafffddffffbfffffffb",
  "g39/bg29/bbbffffdg11/dffffffbg15/9bffffdfdffffbbg54/7g27/dfffffff7g15/9g30/dfffffffffd",
  "dffffdg14/7g29/7fffff7g26/bf7g12/6fffbfffffff7fffb67fffffffffbg25/7g14/bffeg20/dg59/df",
  "77ffff77g32/dg32/7ffffffffdg17/dg14/effffffffddg11/dg28/dfffffdg85/eg29/affff99g23/ag8",
  "8/eeg10/efeg10/eg28/eeeg27/efeg27/bg10/9g12/cg23/dg13/7g35/7fffffffffef7ffbaf7g11/7g29",
  "8/77g34/eg54/eg28/eg27/bbg22/dffffffbg17/9fffffbg17/bffffdg17/dg53/dg17/dfefffbfag51/b",
  "g11/dfffffffbg33/dg11/dfffffdfdg10/efefffeffffdf7g10/dffffdf6ffffd5g10/d5fffdfcfffffff",
  "ffddg12/7g10/efeg11/7g152/dff7fffff7ffdfffffdfdg12/efffeefffddffffffc6ffffffffdff7g51/",
  "ef6fffeg24/77g28/eeffff27g10/ceg70/aeg171/bg30/7g16/dfffffbbffffd3fffffffffdf1ffffffff",
  "fd9fffffdffffdg39/"]

/-- Packed bitset 29 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask29 : Nat := sunMask% [
  "g581/efffbg23/eeeffff7g10/e6g11/7efffe2g23/bg18/eg194/bf9g17/dg23/effffeg12/dffffb9fff",
  "bfcffffeg22/bfbg11/dg467/7g17/7g17/ag28/eag17/eg46/bg17/bg29/bbg15/9bffffdfdfffffbffff",
  "fffff9g44/7g32/dfd7g29/7g16/dfffffdg12/7g11/7g23/7g53/6g11/7fffbf7fffffffffbg25/7g14/b",
  "ffeg20/dg35/dg25/7fffff7g33/dg32/7fffff7ffdg17/dg11/bffeffdg12/eg28/9fffffdfffffdg114/",
  "b2ffffbbg23/ag54/6g22/7g10/e7g10/ef6g10/efffff77g21/eeeg27/ef6g29/7ffffffff9g12/effffd",
  "ff7fffffffffeg19/7g35/7fffffffffef7ffbaf7g11/7g45/eg22/bg17/dg17/deg17/eg31/7g32/dg23/",
  "bffffffff7ffffffffbg23/dg20/7g23/6g29/eg89/7g17/7fffffffffbg22/dg30/bg17/bffffdg17/dg1",
  "8/bg48/bfffdfffffdg53/bg11/9g41/dg11/dfffffdg12/efefffeffffdg41/dg11/dg14/eg23/7g45/ef",
  "7g11/7g39/eg23/ef7g26/dff7fffff7ffdfffffdfffffff7ffffeffffff5fffdfffffff47g11/7g51/ef7",
  "fffeg19/7fffff6g28/eeffff57g10/ceg10/3g17/3g11/cg29/bg177/dbg12/3ffffbffffdf5g22/bbg15",
  "/df1fffffffffdg11/dg39/"]

/-- Packed bitset 30 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask30 : Nat := sunMask% [
  "g580/ceg28/eeg16/6g11/7effff7g23/bg13/7g11/7fffbfffffff7g157/dfcfffbg11/9g23/dg17/dfff",
  "fffcg16/dbffffbfefff9cg22/bfbg487/bfffbf7fffff7ffeeffffeefffff2g28/eag13/3fffbf7g33/dg",
  "28/dffffbbbffffdffffdfdffffdffbffbbffffddg10/bffffdfffffffbfffffffbfffffbg11/bfbbbg23/",
  "dg15/dg12/dg23/9g41/dffffdg14/7g24/7fffff7ffff7g10/bg15/bfaf7g10/6ffffeffffff77ffff7ff",
  "fffffffbg20/7fffb77g11/7fbbffffffff7g11/7fffff7g25/dg29/df7f7fff57g32/dg27/7ffff7fffff",
  "fffdg17/dg14/effffffffddffffffffbffeg28/dfffffdfffbg92/dg18/affffddg23/ag51/dffeffffff",
  "ffdfffffdg11/ddfefffeg11/efefffdg11/cg22/defeg57/bg10/9g12/cfeg35/7g15/eg11/dfefffff7g",
  "11/7ffbbf7g11/7g298/77g34/eg17/eg36/eg48/7fff773fbbg22/dfffbfbbbg13/bfffffbffbbg16/b3f",
  "bfdg17/dfbfffff3g12/7g32/dg21/bfffag13/bg29/bfffffffbfffffffffbf9fbfffffbg33/dfcg15/df",
  "dg10/efefffeefffdg12/cffffdf6ffffd5g10/d5fffdg11/ddg12/7g12/7g11/7g14/bff7ffffffbg19/b",
  "fff7fffff7ffff6bg25/bg38/7g17/7ffffff7fdff77ffff7ffdfffffdg11/dffefffeefffdfff7fffc6ff",
  "ffffffdff7g15/dg35/ef67g27/76g28/eeffffeg11/cg29/3g19/bg29/bg164/bg41/efffffcg11/d5fff",
  "ffffffdf1ffffaffffdcfffffcffffdg12/eg26/"]

/-- Packed bitset 31 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask31 : Nat := sunMask% [
  "g177/cfffffffbfffbbffffffdfff9b9ffffabfffaag16/c8ffffff9fffddg22/babg10/dbg28/dg11/dg1",
  "7/effff9fffffbffffffeg10/bfffffccffff8cffffcdg10/aeg23/dg160/bfbffff7g12/efffcfdffffff",
  "fffb3fffff7fffff6efffe6ffffe2g10/b3g11/2ffffefffffffbfffe6g11/bbg11/bg22/bfffbfbbg14/b",
  "fa3g10/77g10/77fffa27fffffffffbffffffeffffa2g16/bbbg20/bffbg26/dfdffffeg16/dg11/dg12/e",
  "g12/dfffdfcffffecfffdedg23/efffffffffdfdg23/7fffbffbfffdfbffffffffbfbfffb93ffffff7fff9",
  "f1ffff77fff95bffffffffbdg10/db19ffdd5fff9ff9ffffbfffffffffbbb3ffffffff9f5g159/bg11/bfb",
  "g17/bfffbg11/bg13/9g21/bfbg71/dg15/bfbg11/6fff9f2fffffag27/bf2fffdf5g11/2g21/9g17/bbff",
  "ffffbfffffbg15/bfbfffb9bfffffdfffddfdffffbffff89g10/9ffffdddffffabdg15/abg23/dg18/7fff",
  "fffffdf99fffff3ffddccffbfa7g14/dfb3ffffaaffffbg16/cdfffffd9ffdcf7ff9ffffffeg10/bfaafff",
  "fffffdfd3g14/bff3ffff7g12/7g15/bffffffefffbbfffffff7fffb63ffffffffbbg25/bfffffbfffffff",
  "fbff7ffffffffbffbg29/dfffff7ffdffdg16/75ffdf75ffff77ffff77g28/75ffdg29/df77g179/bffffc",
  "cfffffffff9bg10/dfeffffaafff99g23/a9fffdfffffff9fffbabg50/dffefffdf3ffdffdg17/6ffddf4f",
  "ffff2g26/dff8g11/bg17/3ffffffffdg20/bffffffffdffffffff3fffcfcffbffbg11/5fffffaffbef2ff",
  "fff3ffffffffbg18/dfffffffbfffffafffeffffbefag11/3g22/bfffbfbffffeg12/eg11/efffbfafffbe",
  "ag39/bffffffeg11/eeg185/defffcf6fffeffffffeg17/66g10/dg16/dcffffcfeffff77g21/ee7g26/bb",
  "g28/bfbbg10/5dff997g22/bbfffdf9ffffd5dffffdfff9fffffff3bg22/7bg28/bffffeffffdccfffbfaf",
  "ffdfbfffffffffbg25/bffffeffffbg11/dfffffffeg10/eefffffffffdg31/dcg20/df7g10/df4fffffff",
  "ffd5fffffffffdfdfffdcdfffdf5dffdd74fffffdfffe6efffffffffefeffffffffdf77g14/bg11/bffeff",
  "fffeg23/efffffcg20/bg14/dg11/dfffffeg41/7ffffffffdfdffffdg16/ddffffff55ffddf5fffff7fff",
  "dd7g10/5fffffffffdd5dg23/7fffff7g47/effffccffffe7g11/6g40/4cffff74g22/eeg178/7g12/7fff",
  "feeffffe7g11/6fffdf6fffe66fffd77ffffffffdd5ffffeffffdf5ffffd7fffdffffffefefffffffffefe",
  "g10/7fffffff"]

/-- Packed bitset 32 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask32 : Nat := sunMask% [
  "g585/bfbg21/eg18/7g10/e6ffffe2g10/b3g11/bg12/bffff7g24/bg28/bbg28/77g10/77fffa27ffffff",
  "fffbffffffeffffaeg42/bg28/dffffeg54/dfffffefffffeffffeg24/eg11/dg53/7ffffff7fffff7ffff",
  "77fffb5bffffffffbg11/dbbfffff7fff9ffbffffbg23/5g347/efffdf7fffffag27/bfafffdfdg11/7g39",
  "/bg47/dfffffffbg16/bffffdffffffbbg16/bg24/dg18/7ffffffffdffbg32/dff7fffffbg32/dff7ffdg",
  "50/bg40/eg16/bebfffffffffbg25/bg14/bg53/dg19/77ffff77ffff7fffff77g29/7ffdg31/77g214/af",
  "fffbdg23/ag16/bbg51/dg11/dg20/6ffdff7fffff6g26/dffeg29/7g38/dg12/efeg27/ef6fffff3fffff",
  "fffbg26/bfffffbfffeffffbefag11/3g327/eg24/77g33/efeffff77g21/eeg27/bbg46/dg24/bffffdg1",
  "7/9ffffffffbg23/bg28/bfffffffffdfefffffffffdg47/bg11/dg83/df7g23/5fffffffffdfdfffdeg10",
  "/df7g11/7g10/eg12/7g60/eg101/7ffffffffdfdg21/dfffffff57g11/7ffffdg21/dg26/7g58/eeg17/e",
  "g46/7g23/eeg306/"]

/-- Packed bitset 33 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask33 : Nat := sunMask% [
  "g189/bbg40/eag11/dg22/bag11/dbg28/dg29/eg10/bffffffeg10/bfffffeeffffafffffedg10/bg24/d",
  "g160/bfbffff7g35/7fffff6efffe6ffffeeg10/b7g11/effffefffffffbffff7g24/bg22/bg35/7g12/7f",
  "ffab7fffffffffbg11/ag43/bg28/dffffeg54/dg16/eg24/eg11/dg23/7fffbg43/7ffffb5fffffffffbg",
  "12/bbfffdfdg33/9f5g159/bg11/bfbg21/bg25/dg23/bg101/efffff6fffffag29/afffff7g11/7g39/bf",
  "ffffffbg27/bbg10/dg12/b9g10/bffffdg77/dffbg32/dff7fffffag33/eg22/bg498/bbg12/effffaaff",
  "fbdg23/ag12/bfffbbg51/dg35/dff6g65/7ffffffffdg29/dg38/efffef6fffff3ffffffffbg26/bfffff",
  "ffffeffffbg14/3g321/eg30/66g33/efeffff77g21/ee7g26/bg95/bg32/bg50/dg143/df7g23/5ffffff",
  "fffdfdffffeg10/df7g11/7g21/df7g15/bg71/bg83/dfdg21/dfffffff7ffffff7fffff7ffffd7g10/5g3",
  "6/7fffff7g118/76g22/eg307/"]

/-- Packed bitset 34 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask34 : Nat := sunMask% [
  "g310/dg29/eg34/ecg10/edg10/eeg184/bfbffff7g16/eg12/7fffff7g10/e6ffffeeg11/7g11/eg12/bf",
  "ffe6g24/bg22/bfffffbbg16/ag11/7g12/7fffaa7fffffffffbffffffeffffaeg16/bbg24/bg28/dffffe",
  "g54/dfffffcffffecffffeg24/eg11/dg23/7g23/bg23/7ffffb5g21/db9g28/bg12/5g333/bfbg17/7fff",
  "ffag27/bfafffdf5g11/3g39/bbffffffbg21/bfbg15/dg24/bffffdfdg22/bg43/7ffffffffdf9bg10/ee",
  "ffbfag15/dfffffffeaffffbg16/edfffffdfffdeg11/eg10/bfebg214/7fffdf77ffff77ffff7g65/77g1",
  "85/eg28/aafffbdg23/ag12/bffffag51/dg11/dg23/dff7fffffeg26/dg32/7g38/dg12/effffbffbg21/",
  "ef7fffff3ffffffffbg26/bfffffffffeffffbffbg11/3g22/bfffffbffffeg12/eg22/eeg46/eg199/eff",
  "fffffffeffffffeg17/77g28/effffefeffff7g22/eeg27/bbg28/bffbg39/bg22/bg32/bg33/eg10/bfff",
  "ffdg42/effffbg30/eg43/eg20/df7g12/7g10/5fffffffffdfdfffdedfffdfdfffdf7g10/e6g10/eg12/7",
  "7g29/eg140/dfdg21/dfffffff5g17/dg21/dfdg83/eeffffeg53/cfffff7eg22/eg307/"]

/-- Packed bitset 35 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask35 : Nat := sunMask% [
  "g177/eg11/bbg17/abfffaag16/eeffffff9g28/eg318/bffff7g35/7g11/6fffffag11/3g11/ag12/bg16",
  "/bbg11/bg22/bg35/7g11/77fffab7fffffffffbg11/ag40/bffbg105/eg24/eg35/7ffffffbg20/bf3g17",
  "/77fff97bffffffffbg12/bbdffddffffbff9g26/9f7g173/bg47/bg23/bg101/eg11/ag29/ag17/7g39/b",
  "fffffffbg27/b9bg17/bffff9bg10/bffffddfffffbbg16/bg52/dff9ffffffffddfdg29/bg29/bfffdfff",
  "f9g29/dff7g17/bg33/bffffffeg16/bebfffffffffbg25/bg14/bg56/dg286/eg10/9g18/affff9bg23/a",
  "g16/bbg51/dg14/dg29/2g29/8g11/bg17/7ffffffffdg20/bffffffffdg12/cfcg26/bef2fffff3ffffff",
  "ffbg18/dfffffffbfffffffffeffffbefag11/3g387/cfeffff77g21/eeg27/bg43/7g29/bg10/dfdfffff",
  "fff9fffffff3g23/7bg28/bg21/dfbg57/dg19/efffffffffdg53/df7g23/7fffffffffdffffffcg10/dd7",
  "g11/7g21/df7g15/bg71/bg14/dg11/dg56/dg23/ddg19/7fffdf7g21/dfdg23/7fffff7g52/ecg64/7g23",
  "/eeg306/"]

/-- Packed bitset 36 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask36 : Nat := sunMask% [
  "g304/dfffff9g10/eefffffbg10/ecg29/dffffe8g10/eg11/eaffffefffffeag11/dg160/bfbffff7g16/",
  "eeefffb7fffff7fffff7g10/e6efffe2bg15/bffffffbg12/bfffe6eg22/7g23/bfffefbbg15/b27ffffff",
  "fffe77ffffffffebf3fffa23fffffffffbffffeaafffeaefffeg12/bbbg22/77g22/bfffbf9ffffeg12/df",
  "ffffdg17/eg17/dfffeb8fffaa8fffeeffffbg17/afag11/dg23/7g10/eg10/9a9fffff5ffffefffffbf3f",
  "ffa33fffa4bffffffffbb5fffdf9fff9a9ffffeffff9ff3fffeabffffffffbbf3g10/5g303/bfffffffdff",
  "fcg17/9f1g15/bf7fffeeag22/eefffaeafffdeffffbffffffe3g39/bbffffdb9g15/9bffffbbbfffffdff",
  "fffffffdffffffbg16/9bffffdfdffffbbfffffffff9ffffffbg24/dg21/dfdg21/dfd7ffdfdfffffffffd",
  "ff7g28/dfffffdfffdfffffdg14/7g32/bff3ffff7ffffffeg14/ab7bg10/e6ffbbffffeff7fffb63fffff",
  "ffffb7g24/3fffffbffffffffaff6g20/dg13/dfffffdg15/dfdg11/77ffdf77ffff77ffff5g17/dg15/dg",
  "31/57ffffffffdg17/cffefffeffff9ffaff9g12/effffbffbg20/9fffffcfffffdfffffcffeg65/eg10/e",
  "ag28/aafffb9g23/ag12/bfffbaag22/dfffffffffdg11/df7fffdffeffffffffdfffffdf6g10/ef6ffff7",
  "7fffeefffff77g20/deeg22/efffffef6g10/7g18/7ffffffff9ffffffeffffeeffff9ffbffdffffffef7f",
  "ffffffffef7fffff3ffffffffbg26/3fffffffffef7ffaef3g11/7g22/bfffbfbffffeg10/eeeg11/efffb",
  "fbfffeeeg45/eeg10/eeeg186/efffffffffefefffe6g17/77fffeeg23/eg34/ee7g26/bbg22/9bfbff9bf",
  "bg14/9bfbg21/bffffdg17/9ffffffbfbg38/bfffffdfdg10/effffceefff9eafffdfdg39/eeefffaeg10/",
  "dfffffefafffffffffaeg22/dg11/dfdfffdfdeffffffffdfffffee6fffdf5fffffffffdff7g10/5ffffff",
  "fffdfdfffcfdfffdfdfffdg11/ee6effffffffeefeg10/57g29/eg29/eg59/eg32/dffffffff7ffdfffffc",
  "fdg10/effffff4fffdfdfffff47fffff7ffefe7ffffdg21/decg22/ef7ffeeg36/9g17/eeffff07g11/eff",
  "fff7g22/3g11/cg29/aeg171/bffffdb9g16/bffffdb17g11/7fffbf7fffb37g14/db1fffffffffdf9fffd",
  "fffffdff7g28/7fffffff"]

/-- Packed bitset 37 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask37 : Nat := sunMask% [
  "g585/bfbg22/eeffff7fffff7fffff7g10/e6efffe2bg22/bg12/bffff6eg22/7g29/bbg16/77fffffffff",
  "e7g10/bf3fffa33fffffffffbffffffeffffaeg18/bg22/7g27/bf9g17/dg23/eg17/dffffb8fffbfcffff",
  "eg22/bg13/dg45/dfdg22/bbbfffbfbffffffffbbdfffdf9fff9bg19/bffffffffbbfbg10/dg359/ag22/e",
  "efffbfag64/bg16/bbg29/bg16/9bffffdfdffffbbfffffffffbg31/dg45/dfd7g46/dfffffdfffdg53/bf",
  "fbg41/6g11/7fffbf3fffffffffbg25/3fffffbffffffffbffeg20/dg35/dg25/7fffff7g65/77ffffffff",
  "dg17/dg11/bffaffdg12/eg28/9fffffdfffffdg86/ag28/aafffbbg23/ag12/bfffffbg70/7g10/ef6fff",
  "ffffffeefffff77g21/eg23/efffffff7g10/7g18/7ffffffff9g17/dg14/7g11/7fffff7g35/7g11/7ffb",
  "ff7g11/7g26/bg18/eg23/eg257/efefffeg48/eg34/ef7g26/bg23/dg143/dfffffdg53/bg29/bg23/dg1",
  "1/dfffffdg11/dffffffeffffdg35/dfffffdg11/dg14/efffffffffefeg11/7g119/eg32/dffffffff7ff",
  "ffffffdg19/5fffdfffffff47g11/7g26/decg22/ef7fffeg54/efffff5g41/3g11/cg29/bg177/dbg17/b",
  "ffffdf57g11/7fffffffffb37g14/df1fffffffffdf9g12/7g28/7fffffff"]

/-- Packed bitset 38 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask38 : Nat := sunMask% [
  "g310/dg29/cg34/edg10/eg11/eeg184/bfbffff7g18/eg10/7fffff7g10/e6ffffe6bg39/e6eg46/bfffe",
  "fbbg16/ag11/77g11/7fffaa7g14/efafffeaefffeg12/bfbg52/dffffeg54/dfffefdfffeedffffeg22/e",
  "g13/dg23/7g23/9fffff7g10/bffffff7ffffb5g15/dfffffdbg29/bg12/5g303/bg29/9f9g15/bf7fffff",
  "ag27/afafffdg53/bbffffffbg21/bfbg15/dg23/9fffffdfdg22/bg72/dg15/dg31/dfffffdfffdg227/d",
  "g14/7ffdf77ffff77ffff7g65/77g185/eg28/aafffbdg23/ag17/ebg46/7fffdg11/dfffffdg14/6ffff7",
  "7ffffefffff77g20/dg32/7g10/7g18/7ffffffffdg17/9ffbg11/7g11/7fffff3ffffffffbg38/7ffbffb",
  "g11/7g22/bfffffbffffeg10/eg13/efffbfbffffeeg45/eeg10/eeeg186/efffffffffeffffffeg17/77g",
  "28/eg34/ee7g26/bbg28/bffbg14/bbg55/bg68/9fffffdg42/effffag17/eg11/aeg43/eg14/efefffdf7",
  "g12/7g10/5fffffffffdfdfffcfffffdfdfffdg13/6fffffffffeffeg10/57g29/eg89/eg50/dfdg17/dff",
  "fdfffffff5g17/dg21/dfdg83/eeffffcg12/eg28/7g11/cg29/eeg202/dg12/7fffff7ffff77g16/5g11/",
  "dg41/7fffffff"]

/-- Packed bitset 39 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask39 : Nat := sunMask% [
  "g585/bfbg23/eg10/7fffff7g10/e6efffe6bg40/6eg22/7g27/efbbg28/77g11/7ffff63g14/eabfffeae",
  "g18/bg52/dg23/dg35/dfffefdfffffdfffeeg22/eg13/dg70/abbfffaebg10/dfffdf9fffdeg18/ebffff",
  "fffffbfbg10/dg315/eg43/ag27/afag63/dbg16/9bg46/9fffffdfdg99/dfdg41/dfffffdfffdg253/77f",
  "fff7g65/77g214/aafffbbg23/ag17/ebg83/6g16/77g53/7g29/7ffffffff9g23/dffffffff7g11/7ffff",
  "f3ffffffffbg38/7ffbffbg11/7g26/bg42/eg46/eg210/efeg27/eg59/ef7g284/bg35/dg17/dg11/dg35",
  "/dfffffcfffffdfffffdg14/effffffffeffeg11/7g119/eg50/dfdg23/dfffff4g11/eg27/dedg22/efff",
  "ffeg102/7g11/dg208/bg17/bg29/b37g16/1g11/bg41/7fffffff"]

/-- Packed bitset 40 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask40 : Nat := sunMask% [
  "g310/dg29/eg34/ecg10/eg12/eg184/bfbg21/efeg10/7fffff7g10/e6ffffe2bg22/bg12/bffff6eg52/",
  "bbg15/b27g10/77g11/7fffa37fffffffffbffffffeffffaeg18/bg22/77g28/dffffeg36/eg17/dfffffc",
  "fffffcffffeg24/eg11/dg45/bbbfffff7g10/bf3fffb33fffb5bffffffffbf5fffffffff9b9fffffffffd",
  "g17/bbf3g10/5g333/bf3g17/7fffffag27/bfafffdfffffbg47/bg29/bbbg15/dg23/9bffffdfdffffbbg",
  "41/dg48/7g14/dff7g28/dfffffdfffdfffffdg47/bff3g11/eg14/bf7bg11/6ffbbfffffff7fffb63ffff",
  "fffffb7g24/bg14/bffeg74/df77ffff77ffff7g33/dg31/77g184/eeg28/aafffb9g23/ag12/bffffebg7",
  "0/6g12/6ffff77ffffefffff77g22/eg30/7g10/7g18/7ffffffff9ffffffefffffeffffbffbg21/ef7fff",
  "ff3g35/bfffffffffef7ffbefbg11/7g26/bffffffeg11/eg23/eg247/efffffffffefffffeeg17/77g28/",
  "eg34/eeg27/bbg22/dfffffbbfbg14/9bg23/bffffdg17/9ffffffffbg62/dfffffbfbfffdg47/bg11/dg5",
  "9/dfdeg15/e6fffdf7g12/7g10/5fffffffffdfdfffdfdfffffffffdg13/6efffffffffefeg10/57g29/eg",
  "29/eg59/eg41/7ffffffffdfdg10/effffff6fffdfffffff47fffff7fffff7ffffdg21/dedg22/ef7fffeg",
  "54/eeffff67g11/eg40/cg29/eeg171/bg30/77g11/7fffbf7fffb37g15/b1g11/9g41/7fffffff"]

/-- Packed bitset 41 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask41 : Nat := sunMask% [
  "g148/8bfffff7g20/decfffffffffbbbg10/bbdffbfaffffaafffffffff9b9ffffeefffffffff9fd7ffdbb",
  "7ffffbffffef7fffee7g166/4g17/dg10/ccg10/d5g11/effffdffffffcg10/d5g10/dg18/7g10/eeg10/d",
  "g12/2afffffbg23/cg16/6eg10/6effff2bg10/3g11/b9ffffbdfffffdg16/aag10/3bg10/36g11/3ffbfb",
  "bg27/e66g10/77fffaf7fffffffffbbfffffeffffaefffbfb6g15/efeffbffaffffffffbf33g10/cg17/dg",
  "23/dg17/dffffccg16/defffffeffffeg24/eg10/ddg299/bg17/9g65/afffffbfffff9g11/bg33/bf7g46",
  "/e4ffffeafff9d8g28/eafffffffff9fbfffff7g21/dg13/9fffbg35/b99fffffdffffdfdffff9ffff99g1",
  "0/bffffddfffffbbg10/bbg41/9g15/df99ffffffffddddg22/bbffdf9bg21/dfffffff9ffdd97ffdbffff",
  "ffbffffff7g14/dd91g10/8bfffffbfffffbffff9g22/bfffffefdfff9afff9ffffff88bffffffffd9dfff",
  "ffaffff9b9ffffffff9bbbffffbbffffffffbag10/9f99ffffffffdf5g27/dfddg16/75fffffdffdf5ffff",
  "f57g28/77ffdf7g29/55ffffffffdg14/bffdffdfffffffffcfcffffffffddg11/cfbg35/9g38/dg13/ag2",
  "9/cg10/dg18/8ffff99g16/bffffffag17/bg11/bg21/dffeg11/bff9g11/dffcg15/efcfffdfdfffffaff",
  "fcfbg21/efaffffffffdffbg15/eg10/9g18/bfbffffffffdg12/cfcg17/5fff9fbff9df2fffff3fffffff",
  "fbbg17/df4fffbf1fffffbfffeffffbaf2g11/3g298/d7g11/7ffffdg23/dg10/eeg11/dg16/cfffffcfef",
  "ffd57g46/33ffbbf7g40/55fff9fffff9f7g15/b3fffdfbffffdfdffff1fff9fbfffff3bfffff7fffff7ff",
  "fffffffd71g26/9fbfffffffffdfcfffffffff9f9fffffeg27/bf9g12/bffffffffdffffffffbg10/effff",
  "fffff9fbbffffffffdfcg15/dfdg10/eg10/df5g10/cffffdd4ffffc5fffffffffdddffffcefffffffffdd",
  "7g11/7g10/eg12/7fffffffffbff7ffbg11/bg32/6fffffdg20/bg14/dfffff4fffffdg11/7ffbff7fffff",
  "fffbff5ffffffffdfe6fffff7ffffffffdg11/dffcffffffffdddfffffc4fffcffffdff7fffdc7ffffffff",
  "fdg11/cecg21/ef7fffeg13/dg10/36g28/ccg10/5fffffceg16/ag29/1ffffffdg16/eeg10/bg160/bg41",
  "/edffffefffffb3ffff91g10/b1ffff8bffff9bffffd3g16/efffffeg12/7fffffff"]

/-- Packed bitset 42 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask42 : Nat := sunMask% [
  "g580/6eg29/eg17/eg10/6fffff7g23/bdffffbdfffffdg184/cg64/cdg17/efffffeffffeg35/dg491/eg",
  "12/ag28/eag53/dg40/dg11/dffffffbffffddg10/bffffdfffffffbg53/dg15/dffdfffffffffdddg26/d",
  "fbg30/dffdd9fffdfffffffbg76/bfffffefffffbag10/eg11/bffffffeg17/bg41/7g27/dffdg17/5ffff",
  "ffffdfffffff77g32/df7g30/dffffffffdg17/dffdg11/cffffffffddg11/eg37/dg38/dg54/dg18/afff",
  "fddg23/ag51/dffeg14/9g14/cg15/efefffdfffffffefffdg23/efeffffffffdg29/9g18/bg10/dg12/cf",
  "cg21/bffff9ffffffff7g29/cfffff7g17/7g311/7g52/eg36/eg52/77ffbg44/7g32/dfbffffffdffffff",
  "ffdfbfffff3g12/7g38/9g23/bg35/bfbg21/dg29/9g11/dfcg15/dg12/eg10/dg12/cffffdf6ffffc5g10",
  "/ddffffeefffffffffddg12/7g39/bg44/6g26/bg14/dfffffcg17/7fffff7ffffffffbffdffffffffdff7",
  "fffff7ffffffffdg11/dffcffffffffddg11/cffffdff7g15/dg11/cecg21/ef7g28/76g28/ccg64/9ffff",
  "ffdg189/bg41/efffffeg11/dg17/afffffdfffffdg17/eg26/"]

/-- Packed bitset 43 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask43 : Nat := sunMask% [
  "g176/deg10/bbg16/bfaffffabfffffffffdffffffeefffffffffdfffffdfffffffbffffeffffffeg318/b",
  "g52/6fffffbg11/3g11/b9fffffdg93/eg12/77fffbg11/bffffffeffffaeffffff7g32/bf7bg94/eg10/e",
  "g24/eg395/afffffbg17/bg93/bfag29/afffffffffbfbg45/bg36/dg18/bffff9bg10/bffffddfffffbbg",
  "11/bg57/dff9ffffffffddg31/bg29/bfffdffffdg29/dg20/bg39/eg10/bffffff8fbffffffffd9g22/bf",
  "fbfffffbg194/dffdg11/dffffffffddg49/9g38/dg43/eg10/dg18/affff9bg23/ag17/bg51/9g14/dg29",
  "/ag29/affffffffdffbg26/9g18/bfbg21/cfcg26/bff2fffff3ffffffffbbg17/dfffffffbfffffbfffef",
  "ffffefeg11/bg381/dfffffcfefffd77g50/bg73/bg12/dffffffff9fbfffff3g65/eg11/bg35/bg12/bff",
  "ffffffdffffffffbg10/efffffffff9g29/dg23/df7g22/c7fffffffffddfffffcefffffffffdd7g11/7g1",
  "0/eg12/7g15/bg86/dfffff7g17/7g14/bg74/7fffff7g47/7g124/7ffffffdg16/eeg306/"]

/-- Packed bitset 44 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask44 : Nat := sunMask% [
  "g587/bg23/eg16/7g11/6fffff2g23/bbg28/bbg11/bg28/bbg27/e77g10/77fffaf7fffffffffbffffffe",
  "ffffaeg41/73g28/dg23/dg22/ecg17/efffffeffffeg24/eg11/dg491/6g11/ag29/afffffffff9ffffff",
  "f7g21/dg17/bg35/b99fffffdffffdffffffbffff99g10/bffffddfffffbbg69/df9bfffffffffddg29/bb",
  "g21/dfffffffbffddffffdg14/7g17/3g17/bg33/bg12/eg10/bebfffffffffbg22/bffbg14/bbg10/bffb",
  "g38/dg19/77g10/7fffff77g32/dg31/77g26/dg23/ddg11/dg76/dg43/cg10/dg18/affff99g23/ag17/b",
  "g51/dg11/dg20/efffdfffffffeg29/effffffffdg29/dg18/bg10/dg12/cfeg21/dfffffff6fffff7ffff",
  "ffffbbg17/dg17/effffbafeg11/7g352/eg34/cfefffdg52/bbg42/5ffffdfffffbg17/bbfffdfbg11/df",
  "ff9fffffff3bg52/bfffffffffdfcfffffffffdf9fffffeg29/bg21/dg29/9g29/dfdg21/df5g10/dg11/d",
  "5fffffffffdddffffcefffffffffddg12/7g10/eg12/7g15/bg44/eg26/bg38/7g14/bff7g17/7ffffffff",
  "dg14/effffffffdddfffffc6g11/7g27/ceeg21/ef7fffeg54/ceg17/eg46/dg23/eeg306/"]

/-- Packed bitset 45 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask45 : Nat := sunMask% [
  "g148/eg27/decfffffffffbbg16/bfaffffeg10/9b9ffffeefffffffffdfd7ffdbffffffbffffef7fffff7",
  "g166/6g28/cg11/dg24/dg10/d5g29/7g35/6efffffbg52/6fffff7g11/3g11/b9ffffbdfffffdg184/eg6",
  "5/dg17/eg47/dg383/afffffbfffff9g11/bg35/7g59/ag29/ag11/bg201/dffbfffffffffddg29/bbg29/",
  "bffddb7ffdg29/dfdg11/effffffbg39/eg17/cdg10/9g11/9f9fffffffffbfbg40/7g29/dg18/7g16/77g",
  "28/77ffff7g29/5fffffffffdg17/dg23/ddg88/dg54/dg18/affffddg16/bffffffag17/bg33/dffeg11/",
  "bff9g14/cg17/eg11/ag27/efaffffffffdffbg26/9g18/bg23/cfcg26/bff6fffff7ffffffffbbg19/4ff",
  "fbg19/7g311/7g64/dg29/57g46/77ffbg44/7g11/7g29/dffffffffdfbfffff3g12/7g10/7bg26/bg61/9",
  "g12/bffffffffdffffffffbg20/9g11/dfeg15/dg23/dg19/6ffffc5fffffffffdddffffcefffffffffdd7",
  "g11/7g84/6g41/dfffff4g17/7g28/e6g29/eg29/7g27/eeeg21/ef7g28/76g28/ecg64/1ffffffdg324/"]

/-- Packed bitset 46 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask46 : Nat := sunMask% [
  "f51a42fc9356ff8bfafeffeffffffffc8aabf4f602f44746f44646fffffff62202f6f32ff40282fd5b53fc",
  "fa8ff60f02fccefef6a22g14/73333fc030ffff646fc0212g289/51f53f4ff66fffffffeafabg13/42f02f",
  "6fff2g13/eff8af6ffa3f6afa2f51ff3f4cf0ffffffffccffefeafaef6ff62f59f1bffafbafc8f8ffdff66",
  "fc4f03fefaeaf6f362fefbfffefafffffffffeffaaf7f777f6f332f6f667fffffff6f22af6f623f6ffa2ff",
  "fffff6f33ff7ff33fefffef6f222ffff66f6f6a6fffffff6f32ff7ff66fff333f40a46f41356fd9ffffeab",
  "affffffffc8aaef40f06ff0706f4664efffffff62a06f6f227f402fff51bf7f4e20ff60246fdg11/e2f66f",
  "48606fffffff403fff5f646fcf246f62a6ff4734fffabfffdbb9ffffffffcabaff4665ff4230ffceecffff",
  "ffff66f0ff6f2fffcaa8fffbb9ff4e30ff7331ffceefff4a20ffffffff6a61fff323ff6332ffff64ffd324",
  "ffffffffc9feafc8bfafeeeefffffffff8faafe8e9aff8b8afdfecefffffffeaa8afefaabffffffff9b9bf",
  "fca8ffe8a8afffffffc8acafeafeafc8e8affaabafccfdffdfefefc8e8afffa6ffff37ffffbfffffaag10/",
  "aag10/32ffff66g10/22ffff22ffff2fffffb3ffffaaffff22ffffefffffa2fffff6ffff73ffff23ffff33",
  "ffff66ffff26ff73b73f71f53fffffffdbb9ffffffffd9bbbf73733f55393f55757fffffff777f7f7f333f",
  "d1f93fffffff5df1ff71333fffffff5d313f77f77f59753f7333bf5f31ffff757fd131bff0e4ff4176ffff",
  "ffffeaeaffffffffeafaffffffff4070g14/66f0ff6f6fff517dffffffff6f66ff6060ffccffffcfe8ff63",
  "feff4860fff2f3ff4072ff5f64ffffffff58a56fffffffdfbfbffaa9bfffffffd8afaf72632f50b12f5675",
  "7fffffff72a12f7ff7ffd1292ff1bf3f5c21fff0212fffefef59333f72ff2f5a612f72632f5475ff5f757f",
  "df212fddf57fd5f5ffffffffdffdg14/d5f57fd5757g21/777fd57d7fd5f57fdd75fff5757fdfffffdf757",
  "ff7f7ffff777ff7777fdd75ffffffffd5757fffffff63362feabfafeababg13/66722f62322f66f66fffff",
  "ff62ff7f6fb23fee3aaf7fb33ffefaff6ff6ffeeffff7f322f73f73f6a722f72332f6232ff7f766ff2326f",
  "f0af2ffd342ff8ffafffb8bffffffff8aaeff0602ff0702g14/6f0ffff333ff0282ffffdfffcf8fff2322f",
  "fdfffffd64fff2f63ffff06ff2632ff030fffff46ff4202f48a42f51342fcfffbfcab8bfffffffc8aeaf41",
  "606f42b02f44646fffffff62206feff23f442a2ff1b13f4c20ff612f2fccffef48a0af62f6ff48702ff6f7",
  "6f4030ffdfefefe2a02f4fb62f4f342fcfffefcfb8g14/4f702f7fbf2g13/6f302f7f333f4f382f5fb13ff",
  "fffffff302fcfffef4f312f6ff62f5f73bfffffff5f31ff5ff46fcf746f66e66ffffffffebfafeeaebffff",
  "fffeeeeef7e666f6f362f666f6fffffff66ae3f7f373f773f3f7fb73f6e26ff66a62ffeefef6e262feefef",
  "f6f662f77272f66f6ff7f66efe6262f40a53f41757fffffffdbb9bfffffffc8abbfc8e9bf51313f4f657ff",
  "fffff62253f6f333f403b3fffffff4f21ff6f313fffffffea233ff3f77f4ae13f72af3f4071ff7f657fcf2",
  "93f63afbf713fbfcdbfafdbbfffffffffe9ffaf436faf45ffafc56fefffffff632fbfefafbf41ffaf59ffb",
  "f6d2fffffffffcdefef692fafebffafcfefafffffffe9ffff5f6feff12faf4ff46f4f74ffecffefceecfff",
  "fffffdcefff45646f44746f44647ffffffff775ff6ff67f446d6f55f57fff6eff64646fccefef5c646g13/",
  "76676g13/e4646f64b42fffffffcebfafceb8bfffffffccbbafccf8ef543c2f44f46fffffff6e3fafefbab",
  "f45bf2f55b13fffffff7f313fccffef6f32ff66f66f5f713f7f332fe632ff5f746fc4306f60af2f613faff",
  "fffffeeafbfffffffecafff6f6f2f603f3fecefefffffff622f2fffffff612faf71bf3f6c2fff642f6fede",
  "fffedff2f62ff2f7f7f3f766f6f603fff7f6fffe22f2ffffffffd75fff9bg16/dbbff7973ff7931g14/7b3",
  "fff7f33fff9b9ffffffff7f77ff7931fffdffff7931fffbf7ff797fff7bbbff7931ff7ff7fffb31ff44eff",
  "ff17fffccbfafdaafbfffffffc8afaf626f2ff8bfaf4c6f6g13/7f3fffc82fbf51bf3f4cffff603f2fecef",
  "ffc82faf7aff2fffffff733fbf40bfff5f6f6fc46f6f44bf2f41342fc8bfefcab8bfffffffc8baaf50782f",
  "40b02f44746g13/efbabf40386f51f13ffc32ff63322fffffff6a322f62f62f4870ff76f76ff030ff5f746",
  "fd1313f59b53f4f3c3fc8bfbfcaa8bffffffff9bbbf4a743f5cf83f4c647fffffff6e243fef223f482f3f5",
  "9b33f4c20ffe8a8bfeeeg15/48603ffaab3f4cfcffffffffc8603f47f6ffc1f4ffebg16/ebfafff1f0ff63",
  "faffcdfcffffffff73f1ffffffff41fffff1f3ff4df2ff61f4ffffffff49f8ffffffff49f0ff73f3ff51f4",
  "ffdff4ffc1f0ffcafcffcbfeffdbffffcaf8ffffffffcffaffcafcffeafaffcefcffffffffeaf8ffeffaff",
  "cafcffdbf9ffeeffffebfaffdeffffcbf8ffeaffffeafaffffffffcafffffffeffdaf8g14/d9bfbffbbfff",
  "ffffffddbbbf51713f55b13ff7757fffffff73313fffffff51393f51f13f5d33ff75313fddffff59f93f7b",
  "f73f79713f733f3f5131ffff777fd131f"]

/-- Packed bitset 47 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask47 : Nat := sunMask% [
  "f40a42f41342ff8bfafeeeeffffffffc8aaaf4f602f44746f44646fffffff62202f6f22ff40282f51b13fc",
  "fa8ff60f02fccefef6a22g14/73333f4030ff5f646fc0202g289/51f53f4ff46fffffffeafabg13/40f02f",
  "6fff2g13/eff8af6ff23f62fa2f51ff3f4cf0ffffffffccffefc8f8af6ff62f59f13ffafbafc8f8ff5ff46",
  "fc0f02fefaeaf6f362fefbfffefafffffffffeffaaf7f777f6f322f6f666fffffff6f222f6f223f6ffa2ff",
  "fffff6f22ff7ff33fefefef6f222ffff62f6f622fffffff6f32ff7ff66fff333f40a46f41346fd9bfffeaa",
  "affffffffc8aaef40f06ff0306f44646fffffff62206f6f227f402fff51bf7f4c20ff60206fddg10/62f66",
  "f48606fffffff403fff5f646fcf206f62a6ff4334fffabfffdbb9ffffffffcaaaff4664ff4230ffceecfff",
  "fffff62f0ff6f2fffcaa8ffdbb9ff4e20ff7331ffceefff4a20ffffffff4a60ff7223ff6232ffff64ffc22",
  "0ffffffffc9bcafc8bfafeeeefffffffff8faafc8e8aff8b8afcfecefffffffeaa8afefaabfffffffd9b9b",
  "ffca8ffe8a8afffffffc8a8afeafeafc8e8affaabafccfcffdfefefc8a8afffa6ffff36ffffbfffffaag10",
  "/aag10/32ffff66g10/22ffff22ffff2fffffb3ffff22ffff22ffffefffff22fffff6ffff62ffff23ffff3",
  "3ffff66ffff22ff73b73f51f53fffffffdbb9ffffffffd9bbbf73733f51313f55757fffffff777f7f7f333",
  "f51f93fffffff5df1ff71313fffffff59313f77f77f59713f73333f5f31ffff757fd1313ff0e4ff4174fff",
  "fffffeaeaffffffffeaeaffffffff4070g14/62f0ff6f6fff5179ffffffff6e62ff6060ffccefffcfe8ff6",
  "2f6ff4860ff72f3ff4070ff5f64ffffffff50a52fffffffdfbfbfdaa9bfffffffd8afaf72632f50312f546",
  "56fffffff72212f7ff7ff50292ff1bf3f5c21ff70212ffeefef59313f72ff2f58612f72232f5475ff5f757",
  "fdf212fd5f57fd5757fffffffdffdffffffffddffffd5757fd5757g21/777fd57d7fd5f57fdd75fff5757f",
  "ddffffdd757ff7f7ffff777ff7777fd575ffffffffd5757fffffff63362feabfafeababg13/62722f62322",
  "f66766fffffff62ff2f6f323f623a2f7fb33feebaff6f76ffeeffff6f322f73f73f6a722f72332f6232ff7",
  "f766fe2322ff0af2ff1342ff8bfafffa8bffffffff8aaaff0602ff0302g14/2f0ffff333ff0282ffdfdfff",
  "cf0fff2222ffdfffffc64fff2f62ffff02ff2232ff030fffff46ff0202f40a42f41342fcfbfafcaa8bffff",
  "fffc8aaaf40602f40302f44646fffffff62202f6ff23f40282ff1b13f4c20ff602f2fccefef48202f62f6f",
  "f48602f76f76f4030ffdfefefc0202f4fb42f4f342fcfffefcfb8g14/4f702f6f3f2g13/6f302f7f333f4f",
  "382f5fb13fffffffff302fcfffef4f302f6ff62f5f713fffffff5f31ff5f746fcf746f66e66fffffffeebf",
  "afeeaebfffffffeeeeef66662f6f362f666f6fffffff66262f7f373f773f3f77b73f6e26ff66262feeefef",
  "6e262feefeff6e662f76272f66f6ff7f666fe6262f40a53f41353fffffffdbb9bfffffffc8abbfc8e9bf51",
  "313f4f657fffffff62213f6f233f40293fffffff4f21ff6f213fffffff6a233f73f73f48613f722f3f4031",
  "ff5f657fcf213f63afaf513fbfc9bfafdbbfffffffffc9ffaf416faf41ffaf456fefffffff632fafefafbf",
  "41ffaf51bfbf4d2fffffffffcdefef492fafebffaf4f6fafffffffc9bfff5f6feff12faf4fe46f4f74ffcc",
  "ffefceecffffffffcceeef44646f44746f44646fffffff7775ff6ff67f446c6f55f57ffe66ff64646fccef",
  "ef4c646g13/76676g13/c4646f44b42fffffffccbfafceb8bfffffffccbaafccf8af44302f44746fffffff",
  "663f2fefbabf443f2f55b13fffffff7f313fccffef6e32ff66f62f5d713f7f332f6632ff5f746fc4302f60",
  "af2f613f2fffffffeaafbfffffffe8afaf6f6f2f603f2fecefefffffff622f2fffffff602f2f71bf3f6c2f",
  "ff602f2fecefff68ff2f62ff2f7f7f3f766f6f603fff7f6fffe02f2fffffff7d75fff9bg16/9bbff7971ff",
  "7931g14/7b3fff7f33fff9b9ffffffff7f77ff7931fffdffff7931ff7bf7ff797fff7b33ff7931ff7f77ff",
  "f931ff44effff13fffc8bfafcaafbfffffffc8afaf626f2ff8bfaf446f6g13/7f3fff402f2f51bf3f4cfff",
  "f602f2fccefff482f2f62ff2fffffff733f3f403fff5f6f6fc46f6f40bf2f41342fc8bfafcab8bfffffffc",
  "8baaf40702f40302f44746g13/efbabf40382f51b13ffc30ff62322fffffff6a322f62f62f4870ff76776f",
  "f030ff5f746fd1313f59b53f4f343fc8bfbfcaa8bfffffffd9bbbf48603f48f03f4c647fffffff6a203f6f",
  "223f482f3f59b13f4c20ffe8a8bfeeeg15/48603f7a233f4c74ffffffffc8203f45f4ff41f4ffebg16/ebf",
  "afff1f0ff63f2ffcdfcffffffff73f1ffffffff41fffff1f1ff4df0ff61f0ffffffff49f0ffffffff49f0f",
  "f73f3ff41f0ff5ff4ffc1f0ffcafcffcbfcffdbffffcaf8ffffffffcffaffcaf8ffcaf8ffcefcffffffffe",
  "af8ffeffaffcaf8ffdbf9ffceffffeafaffceffffcaf8ffeafeffeafaffffffffcaffffdffcffcaf8g14/d",
  "9bfbffbbfffffffffd9bbbf51713f51313ff5757fffffff73313fffffff51393f51b13f5d31ff71313fddf",
  "fff59f13f73f73f59713f733f3f5131ffff757fd131f"]

/-- Packed bitset 48 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask48 : Nat := sunMask% [
  "ffdee7ffdf76ffdbffffffefffffffffdbbg16/e66g15/bbfff7eeg10/aafffffaeffdfffffef2g16/b37f",
  "ffffffffeeeg304/6g11/eg41/efffffag35/efffff6g40/bg24/bg10/77g17/bffff7bg16/33fffff7g11",
  "/3fffff7g23/7g153/7fffff7feg21/afafffffffffefcfffffcfffffffff6feg15/bf9fffef8fffbf9fff",
  "efffffaf8g15/3g29/9feeffbbg16/affeffffffffcfcefffeeg10/abfffffbfffffffff9b9fffdaffffdf",
  "dfffffffff9fcfffefeeffcg193/dg10/bbg10/7fffff75g10/7g12/bg11/3ffff7g12/1fffff7g10/33g1",
  "0/75g29/eg11/eg29/affffeg17/66fffff2g11/ag17/3g10/7g10/eff7g27/bg13/6g14/abg10/77ffff3",
  "bffffe3ffffag11/bff7fffff6ffefffff3ff7g22/d7ffdfdg33/5f5g27/7fffff5fdfffdf5fffff57g10/",
  "57g14/7f77g65/7g14/6g11/e3g31/7ff7ff7ffefffff33g11/7f7fffffffffef7ffd767ffdfffffffeg21",
  "/4767g14/6ffffff7ffffefeg15/ef67g10/6fff6f67ffffffff7777g20/eee6g14/efeg10/afeffffffff",
  "6f66fff677ffffffff66efffffaffff6afff7bffffe22ffffff6ffefffffef2fffff6fffeg18/eg12/e6g1",
  "6/dg24/7g15/bag10/baffffb1g10/726g10/deg39/eeg46/eg11/eeffff7f7ff77ffffff7ffff66fffff6",
  "ffffffeffff6g28/66eg15/7d7g10/dg10/bg12/dffff777g15/3bffff3g11/35ffff717g10/37ffff77ff",
  "fffffffbg12/57ffffffff7fffff1fffffdg17/dffeffffffff5ffefffffeffffffff7g11/7fffff9g20/e",
  "ffdffefffffeg34/e6ffff4fffdfffffefcfffffffffdg11/47dffffecfffffffff77ffffffe7fff6ffff5",
  "f5fffffffffd6ffffdefeffcfcg42/7g14/eg13/bfffffffffefe6ffff6effffffffeg19/bg29/e6g10/37",
  "g10/66g158/d75g51/b3fffff3fffffbbg11/7g15/df7fffff7fffdg19/7fffffffff4effff17fffffbfff",
  "feg11/8afeffffffffcffffffefeg20/e6ffff5fffffcfffff87f6ffeeg13/7ffffffff33g173/7cffffbg",
  "17/bg12/dffffe4g10/6effff2effffbfffffb7ffff64ffffecffffeg46/7fffffff4g21/bfbg11/eg33/b",
  "f3fffffag15/9fcg15/3f3g11/5g165/dbg17/bg10/7ffffff7g10/33bg10/3ffff1f3fffd73fffdff7ffd",
  "fffff9fb7fffff7ffffffff3ff7fffffffff777ffffff"]

/-- Packed bitset 49 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask49 : Nat := sunMask% [
  "fffef7ffdf77ffdbffffffefffffffffdg18/e66g15/bbg16/bffffffaeg10/bg16/b37fffffffffefeg30",
  "4/6g11/eg41/efffffag119/7g23/bg17/7g17/bg183/7fffff7feg41/cfffffffff6feg23/dfffff9fffe",
  "fffffbf9g347/dg28/75g35/7g17/9g16/3g11/7g30/eg41/affffeg17/77fffffag40/7g10/eff7g41/6g",
  "14/abg16/bg11/ag11/bff7fffff6ffefffff3g25/dfffdfdg35/5g33/dfffffdfdg17/dg17/7g66/7g59/",
  "7fffff7g21/7f7g11/7ffd7e7g34/77g14/eg29/efeg15/eff7fffffffff77g21/eeg47/6g10/66g17/bff",
  "fff37fffffffffefffffffbg41/eg59/ag29/ag11/dg190/7d7g10/dg28/777g15/3bg16/35fffff9g11/b",
  "7fffff7g23/7g14/1fffffdg47/7g17/9g67/e7g16/cfffffffffdg11/efdg15/7g17/dg11/dffffffffef",
  "fdfdg42/7g14/eg26/6ffff6fffffffffeg50/eg182/df5g77/7g15/dg42/effff1g23/dg18/efeg32/dff",
  "fff9ffefffeg22/33g310/7fffffff4g93/9fdg15/3fbg177/dbg46/bbbg27/dg11/9fbg15/bg21/"]

/-- Packed bitset 50 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask50 : Nat := sunMask% [
  "g585/bg24/bg11/7g17/bfffffbg16/b3g23/7g23/7g183/efefffffffffeg17/efeg17/dfffff8fffff9f",
  "ffeg23/bg65/cfdffffeg11/abfffffbfffffffffdbdfffdaffffdfdg15/efeg341/eg41/ag22/66fffffa",
  "g29/3g10/7g13/7g41/7g14/bg12/7ffffbg11/bg20/7g11/7g23/7g38/dfdg33/dfdfffdfdfffffdg30/7",
  "g65/7g27/7g37/7g21/7f7g11/7fff7f7ffdg29/cg17/effffff7g22/efeg15/ef67fffffffff77g21/eff",
  "eg27/efeffffffffeffefffeg24/bfffffffffeebfffffffffeg36/eg13/6g16/dg24/7g16/ag17/9g11/a",
  "g100/eg11/eeffff7f7fff7ffffff7ffff66fffffeffffffeg33/66eg15/7f7g10/dg10/bg12/dffff777g",
  "15/3bffff7g11/75g23/77g22/57g20/dg29/dffefffffeg26/bg20/eg47/6ffff7fffffffffefcg28/eeg",
  "17/e7fff7ffffff5g10/efffffefeg47/7g41/6ffffeg29/bg29/eg11/37g10/67g159/7g52/b3g12/bg76",
  "/7fffffbg16/bafeffffffffdffffffefeg21/7g10/dfffff9ffffffeg13/7ffffffffb3g318/7g21/bfbg",
  "45/bg41/bf3g177/dbg17/bg28/b3bg15/9f3fffffffffdfffffdg14/7ffffffffbg12/777ffffff"]

/-- Packed bitset 51 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask51 : Nat := sunMask% [
  "fffff7fffff7fffbffffffeg11/bg18/7g15/bbg16/aefffffaeg27/bf7fffffffffefeg316/eg41/effff",
  "fag82/bg24/bg35/bg225/7g43/cfffffffff6feg23/efffff9fffeg53/dg35/efdefffeg11/abfffffbg1",
  "0/bfffffeffffdfdg359/eg41/ag22/6efffffag29/bg10/7g10/eff7g41/6g14/ag29/ag20/6ffffffff7",
  "g212/7g14/6g47/7ff7ffffffff7g12/7f7g11/7fff7g37/7g14/eg29/eg17/6ff7fffffffff7f7g20/eff",
  "eg14/eg30/6f7g27/bffffe2fffffffeffeg49/eeg58/ag29/aeg52/eg46/eg11/eeffff7f7g15/6efffff",
  "effffffeg33/7g17/7d7g10/dg10/bg12/dffff7f7g15/3bg16/3dg24/7g22/d7g14/dfffffdg32/eg14/7",
  "g38/eg46/e6g16/cg29/efffffffff7g38/eg47/7g14/eg13/bg12/6ffffefffffffffeg61/bg11/eg159/",
  "d7dg51/b3fffff7g76/effffff7fffffbffffeg11/bbg10/effffffefeg32/cfffff8ffeffeeg22/33g310",
  "/7fffffffdg21/bfbg267/dg71/dfffffdg51/"]

/-- Packed bitset 52 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask52 : Nat := sunMask% [
  "g585/bg35/7g18/bfffffbg16/37g17/3g183/7fffff7feg51/7feg15/bfffffffdfffff9fffffffffbf9g",
  "15/bg517/ag22/77fffffag40/7g13/7g41/6g14/bbg11/7ffffbbfffff7ffffbg11/bff7fffff6fffffff",
  "f3g25/d7g38/7g35/5fffffdfdffffff7g10/dg15/7ff7g65/7g14/7g12/bg31/7ff7ff7ffffffff3g12/7",
  "f7g11/7fff767g10/eg39/7g31/e7g10/7fff7ff7ffffffff777g23/eg46/eg18/bffffeaffffbfffffbg4",
  "7/eg71/bag16/bg12/ag100/eg12/effffff7fff7g11/77fffffeg11/7g28/7g17/7f7g10/dg28/77g16/b",
  "bffff3g11/35fffff97g10/37fffff7fffffffffbg13/7g14/3fffffdg17/dg11/7ffefffffeffffffff7g",
  "17/9g20/eg46/e7g16/cfffffffffdg29/7fffffffe7ffffffffdg20/effdfdg42/7g41/6ffffeeg59/6g2",
  "3/eg212/bg13/bg27/dg41/dfffff3g23/dg42/eg10/dffffffff6fffeg13/7ffffffff33g173/7fffffbg",
  "47/7fffffafffffbfffffbfffff7g11/eg46/7fffffff6g93/9fdg15/3f3g177/dbg35/7g10/33bg10/3g1",
  "6/dff7ffdfffffdff7fffff7ffffffff3ff7fffffffff7f7ffffff"]

/-- Packed bitset 53 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask53 : Nat := sunMask% [
  "g581/efffbfbg22/aag10/7fffff7g10/a2afffe2bg22/bg17/6effffeg10/bffffff7fffff7fffcff6fff",
  "bg10/ebafffffffffcefeg10/5ffffe5efffffffffa66ffff67ffcefffffbffffea1fffcacg23/dg10/bff",
  "ffff5ffffa66ffeg17/bb9g23/dg17/effffeg12/dfffeb8fffbb9fffeeg18/dfffbbbg11/dffffedg12/b",
  "ffffffffeeeg21/dfdffffeg11/abbfffaabffffffffdbdfffca8fffcefbg14/efebffffeg21/de8g10/bf",
  "ffffbfffffbag10/bag11/7fffff7g16/b2g10/b3g29/6fffff7ffffbbg17/eg147/eg17/aeag23/7g17/a",
  "g22/e6fffafag15/bg11/afbg34/bg16/9bg12/dg16/bb7ffffffffdfdfff9bffffdfdffffbbg12/7ffbff",
  "7ffffd7fffff7g16/97fffff7g38/df5g23/7fffdfd7ffdfdfffff5fffdfdg12/7ffff7fffff7g23/77fff",
  "fffffbff3g41/6g11/7fffff3ffeffefffbg25/7ffbff3ffffffffaff6fffbg13/6fffff7fffff7ffdg49/",
  "7fffff7fffdff7g40/77g16/77ffdf77ffcg17/eg11/9ffag15/edg22/efeff9fbfffce9fffdffbffcffef",
  "fffffffbfffffffdg21/eedafffffefffbf7fffffffffbcg40/baafffbbfffffdeg15/babfffffeg11/3ff",
  "ff7g23/46fffff6g15/eg24/7ffffef6fffffffffeefffff77fffff7g15/efffffefeg15/e67fffef6g10/",
  "7ffffeeeg11/7ffffffffbb9bffffffffbbfbffffffffdf5fffff77g10/77ffff73ffdff7g10/5g18/7ffb",
  "f77ffff77fffff7g10/57fffb9bg20/bg59/bg29/bg38/6g14/eeg29/eg19/7ffeef6g21/efeg20/eef6g1",
  "4/eef6fffff7g16/abfffffffffbfag27/bfafffbbbg29/eg16/77fffbb3fffbffffff77fffba6g176/dbb",
  "g35/bfffdfdg16/bbg15/bg11/bbg17/b9fffcg11/dbg16/cbfaffffffffdffffffffeg26/dbffffcfffff",
  "dbffffdg14/6fffffffffbfbfffbfffffff7ffeff6g21/bfbfffffffffbbbg40/eeffffbg10/bbbg16/eef",
  "fffeg10/bg11/bbbffdff7fffff7g34/dffffe47g10/67ffffffffdeffffdg11/decffffeg17/e67fffeg1",
  "6/de47g32/bfag17/cg11/3fffffffffdfffffbg37/6fffbfbg15/df0g159/dbg17/bfbg27/b37ffffffff",
  "dfffffdf1fffff7fffdfbbffdffffffff7ffff73fffff7fffbg12/77ffff1f"]

/-- Packed bitset 54 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask54 : Nat := sunMask% [
  "g585/bg24/bg11/7fffff7g11/3fffff3g23/bg17/7g16/bg19/7g26/cefeg10/5fffff5efffffffffe66f",
  "fffffffceg10/ee5fffcecg41/dffffeeeffeg17/bf9g41/eg17/dfffeb8ffffb9fffeeg22/bbg12/dg27/",
  "eg23/dfdffffeg11/abfffffbfffffffffdfdfffdacfffdg17/efeg27/de8g10/bg12/bg46/b3g11/bg29/",
  "7g177/eg17/efbg41/ag22/e6fffafag27/bfbg51/dg13/dg17/bfffffffffdfdfff9fffffdfdfffffbg47",
  "/9ffffff7g38/dfdg27/dfd7g10/dfffdfdg198/7fffff7g52/7fffff7fffdff7g62/dfffffeg29/bffeg1",
  "5/edg22/efeff9fffffce9fffdfffffcffeffffffffbg29/efdefffffefffff7g52/aeg10/dg17/ag47/ce",
  "g46/7ffffef6fffffffffeefffff77fffff7g23/eg39/eeeg11/7ffffffffbf9fffffffffbbg10/df5ffff",
  "f77g16/77ffdg13/5g21/bf77g22/d7fffb9g21/bg59/bg29/bg38/6g14/eg30/eg19/7fffef6g21/efeg2",
  "3/7g14/eefefffff7g59/eg59/7g11/7ffffeeg177/bbg35/bfffdfdg33/bg12/bg17/bbfffeg11/dbg16/",
  "ebfeffffffffdg41/cfffffdbffffdg14/6fffffffffbfffffbg10/effeg93/bg19/eg15/bg11/bg48/dff",
  "ffe4g11/6fffffffffdeffffdg11/decffffeg40/dfdg33/bfbg29/3g15/bg41/bfbg15/df9g159/dbg17/",
  "bg29/b77ffffffffdfffffdf1fffff7fffdfffffdg13/77fffffffffbg13/7ffff9f"]

/-- Packed bitset 55 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask55 : Nat := sunMask% [
  "g585/bfbg23/bg10/7fffff7g11/7fffff7bg40/7g23/7g27/efbfffffffffeeg12/7fffff7g10/bf7ffff",
  "67g14/eabfffeaeg69/bf9g23/dg35/dfffeb9fffbb9fffeeg22/bg13/dg27/eg42/abbfffaebffffffffd",
  "fdfffcf9fffdg17/efebg338/efbg41/ag22/eefffafag81/dg47/9fffffdfdg99/dfdg41/dfffdfdg204/",
  "7g52/7fffff7g65/77g214/aag28/ag18/bg83/6g16/77g45/ef7fffef6g29/7ffffffffbg11/bffbfffff",
  "fffdffffffff7g11/7fffff3g47/7fffff7g11/7g26/bg302/eg284/dbg59/bg28/bbg34/dg17/effeffff",
  "ffffdffffffffeg26/dfffffcfffffdfffffdg14/6g23/7g29/bg69/bg19/eg76/dfffff4g11/eg27/decg",
  "22/efffffeg72/dg11/7g238/bg17/bg29/b77g16/1g11/bg17/77g22/7fffffff"]

/-- Packed bitset 56 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask56 : Nat := sunMask% [
  "g585/bg25/bg10/7fffff7g10/b7bffff7bg40/7g16/bg47/eg12/5g16/ef7fffff7fffeg11/e5fffffdg2",
  "3/dg17/dfffff6g21/bb9g59/dfffeb9ffffb9fffeeg18/dfffbg13/dg18/bffffffffeeg41/abbffffabf",
  "fffffffdfdfffdaafffdg17/efebffffeg23/ag10/bg11/bbg46/b7g11/3g29/7g195/efbg41/ag22/e7ff",
  "fafag27/bg53/dg13/dg18/7ffffffffdfdfff9fffffdfdfffffbg18/7ffffdffffff7g17/7g44/dfdg27/",
  "dfd7ffdfffffffdfffdfdg48/7g155/7g52/7fffff7ffffff7g64/7g156/7g52/aag10/deg16/affffffeg",
  "40/66g21/eg31/6g16/77fffff7g21/efeg16/eg23/eeg11/7g10/9fffffffffbffbffffffffdf5fffff77",
  "g10/77fffff3ffdg13/5g21/bg25/d7ffffbbg20/bg89/bg53/eg54/efeg21/efeg38/effeg23/bfffffff",
  "ffbfag29/afffbg67/7fffff6g176/dbbg35/bfffdfdg33/bg12/bg18/bg15/dg17/effeffffffffdfffff",
  "fffeg26/dfffffcfffffdfffffdg14/7g26/eff6g21/bfbfffffffffbbbg40/eeffffbg10/bbg17/efffff",
  "eg10/bg13/bg46/dfffff5g11/7fffffffffdfffffdg11/dfdg47/7g33/bfbg17/dg11/3g15/bg41/bfbg1",
  "7/3g209/77g16/5fffff7g23/77g23/7ffff7f"]

/-- Packed bitset 57 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask57 : Nat := sunMask% [
  "g585/bg25/eg10/7fffff7g11/3efffe2g23/bg17/6eg28/7g21/eg11/eefeg10/7ffffe7efffffffffef6",
  "ffff67g14/eeffffeeeg47/77ffeg17/bf9g23/dg17/eg17/dfffeb8fffbb9fffeeg22/bfbg11/dfffffdg",
  "21/eg25/dffffeg11/abfffffbg10/bdfffcacfffceg16/efeg27/dfdg291/eg17/eg43/ag22/eefffafag",
  "27/ag36/bg16/dg13/dg16/bg16/9bffffdfdffffbbg47/dg45/dfdg41/dfffffdg12/7g35/7g53/6g11/7",
  "fffff7fffffffffbg25/7fffff7ffffffffaffeg17/7g11/7g52/7fffff7g69/df77ffcg17/eg11/bffeg1",
  "5/eg28/9fffffceffffdfffffeffeg106/aefffbbg23/ag54/eg40/7ffffef6fffffffffeefffff77g21/e",
  "g23/efffffefeg29/7ffffffffbg11/bbg10/dffffffff7g17/7g35/7fffff7fffff7fffff7g11/7fffbg2",
  "2/bg224/eg23/7g53/eg29/eg59/7g17/7g176/dbg36/bg51/bbg17/bffffdg11/dg17/dffeffffffffdg3",
  "5/dfffffdfffffdfffffdg14/6g29/7g93/bg19/eg27/bffffdg43/dfffff47g10/67g14/dg11/decg22/e",
  "f7fffeg16/df57g34/eg17/cg11/3g59/bg17/5g159/dbg17/bg29/b37g14/df1fffffffffdfffffdfffff",
  "fff7fffff7g23/7ffff5f"]

/-- Packed bitset 58 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask58 : Nat := sunMask% [
  "fffffffff77g21/eeafffffffffef7g15/6ffffff32fff66efff7ffffffaafffefag28/3g11/eefffeg355",
  "/eeg11/eg10/6g12/eg10/eeg23/effffeg10/b77g22/bg11/77ffff7g10/b3fffff37fffff7fffffffffb",
  "g24/77g15/bfffffff7ffffffff6ff6fff757g10/efffffffffceeeg10/56fff7feffffffff6e47fffffff",
  "f46ffffdfffffe65fffdfdg15/effeffffdfffffffffe7fffff6ceffffeeffeffffffbg11/b9fffffffffe",
  "fefffffffffeffffffecg11/8fffffffffbf9fffffdffffb8ffffb9fffeeg18/dfff73ffffbffffffecg27",
  "/eeeg21/effefffeg11/a8fffffbfffffffffdfdfffda8fffdfdg15/efeeffffeg21/cfaefffffffff37g1",
  "0/abg23/7ffffeg11/23ffff33ffff6ffffffbfffffbffffeg18/7g11/7g165/6ffffff7g10/eeag39/6fa",
  "fffffffffb7g11/66fffafag27/3f3fffeffffff6efffffffffeg29/cg14/7g14/2ff7ffffffff17f7ff9g",
  "11/8g17/bff7ffffffff7ff7ffc7g19/7ff5fdg33/dfd7g26/5fd7ff5fdfffdfdfffdfdg15/7g11/7ff7ff",
  "dg164/6ffd3f7fffffffffbg10/afaeffffffffcf77g14/6f7ffff37fffcfe7g10/efffafafffdg11/6f67",
  "ffffffff3737ffcg11/dfaeffeg17/eg11/dffeffffffffeffefffefeg21/efeffffbfffce9fffdfffffcf",
  "feg16/dfffffffffdffffffeg18/57g10/8g24/6g16/8eg10/86ffff9g11/ag17/7g29/eeg21/aeg23/7ff",
  "ff6g10/7aeffff777ff77f7ffff7ffff26fffffeffffefeg10/efffffeg16/6eeffffeeff7fffff17d7fff",
  "fffffbb9fffffffffbbg10/dfd7ffff77ffffffff7f57fff377ff17g11/75g21/3f7g23/d7ffffffff7g17",
  "/bg32/effffffff7g11/3fffffbg20/effffffffbffeg14/bg20/6ffff7fffffffffefcg21/efdffffeeff",
  "fffffff775fffff67fff6d6ff7f5g16/efeg38/efeefffff7g16/bg10/bbg12/7ffffeg12/efffbfffffff",
  "eg34/eg10/337fffbffffffe7ffffaeg152/dfdg21/dbbg27/b3fffff73fff9f9g11/7g21/bf7g10/bffff",
  "93g12/bfffeffffff7fffffbffffag11/abfeffffffffcffffffffeg20/afffff5fffffcfffff8bfeffeg1",
  "4/7ffffffff33ffffcg11/effefffffeg15/bg11/bbg41/aeffffbg10/baeg16/eeffffeg10/bg12/bffff",
  "ff7fff7dfffffffffbbg10/bbg12/dffff757g10/57fffbffff97ffff9fffffd7dfff9b9g23/dfffbfbfff",
  "dg11/dfbfffffffff1fdg21/bfbg27/3f1g15/9g41/3f3fffbg11/dfbg159/dg17/dg19/5fffffffff7757",
  "ffffffff57f7ff5f5fffd77fffdfffffdg13/77g15/7fffff7f7ffffff"]

/-- Packed bitset 59 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask59 : Nat := sunMask% [
  "g34/bg27/6ffffffbbg16/aafffefag28/bg11/eeg359/eg23/eg23/eg40/bg24/bg111/6ffefff7f7g34/",
  "d6fffffeffffffff7eeg21/e6dfffdfdg15/efffffffdg17/ceffffffffeg29/efefffffffffefffffffcg",
  "11/ag17/dfffffafffff9fffeg19/dg69/effefffeg11/ag18/dfffdaefffdfdg23/eg334/eeg41/ag22/6",
  "efffffag29/bg10/6g10/eg29/dg14/7g14/2g29/8g20/7ffffffff7g143/7g170/6fff7g34/dff7g14/eg",
  "29/eg17/6ff7ffffffff77f7g20/eg32/eg15/eg30/bfffeebfffffffffeg36/eg30/dg41/ag17/bg11/ag",
  "70/eg29/eg11/eeffff7f7g15/6efffffeffffffeg16/eg16/6eeg15/7d7g10/dg23/d7fffff7g15/3g18/",
  "dg47/d7ffffffff7g50/effffffff7g38/eg47/6g16/cg21/efdfffffefffffffff77g18/dg18/eg47/7g2",
  "8/bg12/7g64/eg23/e7g158/dfdg22/bbg27/b3g82/effffff7fffffbg16/abfeffffffffcffffffffeg32",
  "/cfffff8bfeffeg14/7ffffffff33g318/dg21/bfbg87/3fbg177/dg17/dg29/77g22/d7ffffdg20/7g21/",
  "7f7ffffff"]

/-- Packed bitset 60 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask60 : Nat := sunMask% [
  "g585/bg24/bg11/7fffff7g10/b3fffff3g41/7g16/bg47/eg12/5g16/e67g21/e5fffffdg23/dg23/efff",
  "eg18/b9g21/efffffffdg11/bg17/dffffbbffffb9fffeeg18/dffffbg12/dg28/eeg21/effffffeg11/ab",
  "fffffbg11/dfffdaafffdg17/efefffffeg23/ag10/b7g10/bbg46/b3g11/bg29/7g177/eg19/ag41/ag22",
  "/e7fffafag27/bg53/dg32/7ffffffffdff7g14/bg20/7g11/7g62/dfdg27/dfd7ffffdfffffdfffdfdg20",
  "2/bf7fffffffffbg10/efbeg28/7ffffb7ffffff7g10/efffafbfffdg11/ef67ffffffffbfbg17/aeg154/",
  "57g10/cg41/aeg10/dg17/ag47/eeg21/eg29/eg18/77fffff7g21/efeg16/eg23/eeg10/d7fffffffffb9",
  "g10/bg10/dfdfffff77g10/77fffb77ffdg13/5g21/bg25/d7g116/bg38/eg38/effffffeg47/efeg38/ef",
  "feg33/bg31/efffbg59/bfffffff7fffffeg154/dg22/bbg27/bbffffffbfffdfdg33/bg12/bg18/bfffeg",
  "12/bg16/effeffffffffcffffffffeg32/cfffffdbg19/7fffffffffbg16/effeg21/bg71/bbg17/efffff",
  "eg10/bg12/bg153/bfdg23/bg29/3g57/bfbg17/bg209/77g16/5fffff7g23/77g23/7ffffff"]

/-- Packed bitset 61 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask61 : Nat := sunMask% [
  "g10/7g22/eafffffffffef7g22/bag64/eeg359/eg23/7g12/eg10/eeg23/eg15/bg24/bg11/7fffff7g59",
  "/7g16/bg24/77g34/56fffffefffffffffeeg22/e5fffffdg18/effffdg27/effffffbg12/dg21/effffff",
  "edg11/bfffffffffbf9fffffdffffbbffffb9fffeeg18/dg69/effffffeg11/ag18/dfffdaefffdg25/eg3",
  "4/b7g10/eg24/7ffffeg11/afffffbbg11/bfffffbffffeg18/7g177/eg18/eeg41/afffffffffbg12/e7f",
  "ffafag40/eeg39/dg14/7g26/9ff7g35/7g327/bg25/eg38/dff7g14/ag17/eff7g184/dg11/dg41/ag11/",
  "9fffffbg11/ag100/eg19/7fffff7fffffffffe6g12/eg16/eg16/efeg16/d7g10/dg23/d7ffff77g15/bg",
  "18/5g47/d7g59/eg47/eg47/eg38/eg56/eg179/7g158/dfdg21/dbbg27/bbg10/9f9g52/bg16/eg12/bg1",
  "9/effffffffcffffffffeg20/bg11/cfffff9bg19/7g326/9fdg23/bg267/dg17/dg19/5g21/dfffffffdf",
  "ffdf7fffdg19/77g23/7ffffff"]

/-- Packed bitset 62 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask62 : Nat := sunMask% [
  "g585/bg24/bg11/7fffff7g11/bfffffbg41/7g16/bg16/eff6ffffdg11/eg23/5ffffffefffffffffee7f",
  "fffffffdfffffdfffffee5fffdfdg41/dfffffffffeg19/dg21/effffffecg11/eg17/dffffb8ffffb9fff",
  "eeg23/bg64/effffffeg11/abfffffbfffffffffdfdfffda8fffdfdg15/efeg340/eeg41/ag22/e7fffffa",
  "g81/dg29/bff7ffffffffdff7ff9g11/9g20/7g11/7g23/7ffdg35/dfdg27/dfdfffdfdfffdfdfffffdg30",
  "/7g167/7ffdff7g62/dff7g14/efffffdg11/eff7g32/eg32/eg15/eg30/bfffeebfffffffffeg55/77g10",
  "/dg41/aeg10/d7ffffbg11/ag70/eg24/7ffffeg11/eeffffff7fffff7g16/effffffeg52/d7g10/dg10/b",
  "g12/dfffff77g15/bf7g16/5g47/d7g86/bg68/6g14/eg23/effffffeg19/7fffff7g21/efeg47/7g59/eg",
  "46/eg11/b7g11/7g158/dfdg22/bbg27/bbg10/dfdg46/bg22/eg12/bffffeg11/abfeffffffffcfffffff",
  "feg32/cfffff9bg19/7ffffffffbbg318/dg21/bfbg45/bg41/bfbg177/dg50/7g14/df5fffff7fffdffff",
  "fdg13/77g23/7ffffff"]

/-- Packed bitset 63 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask63 : Nat := sunMask% [
  "g583/7f3f6fffbg18/aefffffff7f77ffff667g10/3ef7fe27f7g11/7f3fff7ffb7fffffef7ff37ffff66f",
  "7f6f6fffffffffbaffffff7fff777g145/6ff6ff6fffffffbfffdbg10/cffaff5fffff5f76g17/4g16/b9f",
  "fcfb8ff7bf9ffffefff5bf3ffffffff6b6ffffb23fffbfbg10/e5ffffffffebfffffbffffeffefffffffff",
  "9fffff9fffffdfeffffeg11/a9fffffbfffffffff9bdfffdacfffdecffffffffddfdffeffeffcfeffffbab",
  "ffcdfdffdfffffcde8g296/6g38/6g17/affffffff5f7dffffffff6f66ffefe8ffcg11/6ffeff5f7ffffff",
  "bffcffeff5f7dffffffff5df5g10/bg15/d9bffffbffff5df7g15/bb17f7ff7ffdf39fff9bfff5d31fffff",
  "b7fffffff59ff7f7fff7f5b7f7f7b737fddfdffffffffdf317fdff57g31/ddffffddf7g23/77fdf7dfffff",
  "fffdd75fffdfd7fdfffffdfff7g15/777ffdfdfffffffffd757fffffffefffeg25/efffff7fffffffff6g1",
  "1/7f6fbe7fef3eff7fbffffffeg14/7fff7f7fff7f7fffff7bffefebbeffff7f7fff7e6ffdff7fff7f7ffd",
  "g18/effffdfffffdg19/7fffff7ffff6g10/dg17/df7ffffff7fffffffff67fffdg11/df77fddfcfffffff",
  "fdfffffdg11/dbeeeffbffffdffefffdecg17/affdfeafff9ffffdde8fffdffffddffefddfffffffeffdbf",
  "fefffffffd9f8ffdffffffff8ef6ff66fff7f6fdfffffcffag20/7g19/306f7fb37f5f39ffdfb9g11/8fff",
  "fffffdff17fffffff5g11/dff9ff5ffd7fcf746fefff6g13/eg11/efeeeg15/ef6fffffffffeeff7ff77f7",
  "f7fff7ff77f6f66ff6fee6fffffef7ff77fffffff6f6fff7f6f6fefffff7f7fffff666fffffffff7f7ffff",
  "ffffbf9fffffffff9abfff9fffffdffffff65g17/37fff3g11/65fffff97g10/37ffff77ffbef7ffbaffff",
  "9fdfffffd7fff29ffeg12/dbfffdbg16/4ffffffdfffffd7feffffffffb3fffefffff4fffff59ffff6f7ff",
  "fffffffcdffef7fffffefffefcfffefffffffe9ffff5f7ffffd3fef4ff47g16/cffffffffddefffcdg11/d",
  "ecg11/5ff6ff67f4f6dg10/6eff6fecffcfefef5df5g14/7f676g13/ed646feff66g13/dffaffffffffcff",
  "fffcffffffffeg18/efeffbffcg41/dfff7ffff37feffaffffffffcffa6fffff7fffffeg20/dg17/dffeg1",
  "1/7g14/dfffffdfffffdff6ffffffffdg20/effdg14/6g14/bg17/dfbff79ffff7g18/bfffffffbfffff9f",
  "fffffff7g18/9f9ffffffff7fffff7bfbfffdf9ff7ffffffffbffcdfffffb7fffddbfffdg11/c9afef6bff",
  "fffdg24/bfffcf3fff5bbfff6dg11/defffffffff7fff6fffffff7b3fffc9bfffffffffdd7f7fddfffffbb",
  "f6fd9bfffebg16/59ffff4dfffffd7f6g13/efffff4f3ffff9ff7fffffff6fff6fffffff7bff7f6fff6fcb",
  "7g10/9bfff5f7f7fdd3fff5ff77f6f3ffffbbffffbg11/bbbff5bffff5ffefffff47fffffffff2f7fefaaf",
  "f4f2fff5bbf7f4f74ffebeaffefeg15/5f6f7ffbebffcffcffffffffcf617f4ff7fffffffffbg16/ebfaff",
  "ffffff6ffefffdfcfffffffffbf1ffffffff4ffffffbf3ffffffff6ffcffffffffd9fdffffffff6bffff7b",
  "fbfff9fdffffffffddf0g159/9bg15/dfbbff7dg12/7f7g19/dfffff59f17f7f33ff7dff7fddffff5dfd7f",
  "7ff77f7b7f7ffb3f7fd9b9ffff7f7fff31f"]

/-- Packed bitset 64 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask64 : Nat := sunMask% [
  "g585/3f6g22/eeg28/befffef7g15/3fffffff7fffffeffff37fffff6g23/7g169/dg11/dffeffffffffdg",
  "20/eg17/9fffffdfffbfdfffffffffbf3g15/bfbg515/ag22/77fffffag40/7g70/bbf7fffffffff7ffffb",
  "bfffff3g16/bff7fffff7fffff7ffb7f7g15/bfffffff7g37/ddg40/ddf5fffffd7fdfffffdg21/7g25/eg",
  "57/7fffff7fefbg31/7fffff7ffffffffbg12/7f7g11/7fff7ffffdg60/6g30/7ffffff7fffffffff7g21/",
  "ddfeg14/dg11/dfefefffffffdfffffffeg24/bfff9ffffddfffffdffffddffffdffffffffeg20/dffffff",
  "ffaeg13/dfffffcffeg40/bag10/bbffdfbbg11/8g38/dfffffeffeffeg17/eg11/efeeeg15/eg12/effff",
  "ff7fff7ffffff77fff77ffefeeg11/7g16/7g11/7fffffeeefffffffff7f7g10/dfffffffffdg11/dfffff",
  "f75g18/7fff3g11/75fffff97g10/37ffff77ffffffffbbg13/7fffbbg15/dg29/dffffffffeg19/efffff",
  "d9g17/dffefffffffeg23/dfffffffffeffffe7g16/cfffffffffdg18/ecg14/efff7feg17/efeeffcfefe",
  "fddfdg18/7g13/efeeefeffe6g16/eg42/efefffffeg45/7g19/effag207/bg13/bg27/dfdg35/bfffdfff",
  "ffb7ffffdg17/defeffffffffdg24/bg16/dg12/eg13/6ffffffffb3g169/7fff3fffffbg36/47ffffffff",
  "f3f7fffafffff3fffffbfffff75g10/eg45/eg41/effffffffcg29/3g21/9fdg15/bfbg17/bg159/9bg15/",
  "dg19/7g27/d9f3fffffffffdff7fddffffddff7fffff7fffff7ffbff7g11/7fffbbf"]

/-- Packed bitset 65 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask65 : Nat := sunMask% [
  "g585/bg24/eeg10/7fffff7g11/3efffe6g16/bffffffbg17/6eg28/7g165/bg43/eg16/b9ffffb8fffbfd",
  "ffffeffffbg17/bbbg17/dg497/ag22/eeffffe8g81/9bg28/bbbg15/9bffffdfdfffffbfffffffff9g25/",
  "dg10/bdffffff7g32/dfffffdg43/dfffffdg12/7g35/7g53/6g11/7fffff7fffffffffbg25/7fffff7fff",
  "fffffbffeg17/7ffdg11/dg23/dg25/7fffff7g15/dg17/dg35/df77ffdg29/bffeg15/eg28/9fffffdeff",
  "ffdg73/bg40/bag29/ag35/dfffffdg12/6g45/ef6g10/efffff77g21/eeg22/efffffeg31/7ffffffffbg",
  "23/dg26/7g35/7fffff7fffff7ffbbg13/7fffbg16/dbg47/bg16/dg59/dbfffffff7g27/eg17/eg19/7g2",
  "1/efffffeg25/7g23/6g59/eg59/7ffffeg12/7fffff7g26/dg20/eg32/dffffffffeffffffffdg38/7g32",
  "/dfffffdg65/9g17/bg23/dg11/dbg16/dafeffffffffdg36/bffffdg11/dg14/6fffffffffbg16/dff7ff",
  "fffffffbf7fffbg37/7g41/eg45/bfffffff7g46/47g11/7g27/eeg22/ef7fffeffffffcg11/57g34/eg17",
  "/cg11/3g15/bf3g11/cfffffffff9g17/bfbg15/df5g159/dbg17/bffffdg41/df1fffffffffdfffffdfff",
  "ffdff7fffff7fffff7fffbffffffdffffff7ffff5f"]

/-- Packed bitset 66 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask66 : Nat := sunMask% [
  "g585/3f7g22/aefffffffff7ffffff77g10/befffea7g15/7fffffff7g11/7ffff66g23/7g195/7g18/eg1",
  "6/b9fffff8fffbf9ffffeg22/b3g17/eg10/bfffffbfffffffeg21/dffffffeg11/abfffffbfffffffff9b",
  "dfffdaffffdfdg11/dfffffeg27/de8g353/ag22/66fffffag29/bg51/bbg28/bbbg15/bbg12/bg46/bbff",
  "ffff7g38/dg41/dfdfffdfd7g11/7g101/7fffff7fff7g31/7fffff7ffffffffbg12/7f7g11/7fff7f7ffd",
  "g55/7ffff6g28/dg18/7g16/dfffffdg29/bffeg15/eg23/effff9fffffde9fffdfffffdfffffdg37/deff",
  "fffefff7f7g10/eg40/baeg15/b9g11/ag11/d7g28/d7ffffceg51/ef6fffffffffeefffff77fff7g18/ef",
  "fffffeg33/7fffffeeefffffffff7f7g10/dfffffffffbbg10/dffffff75g17/37fff7g11/75fffff97g11",
  "/7ffff77fffff7ffbbg12/d7fffbg151/7g45/eg19/7fff6g17/efffffefeg23/7g15/efffffff7g16/eg4",
  "2/eg53/7ffffb7g16/aeg178/bg27/bg41/dfdg35/bfffdg11/dbg16/dafeffffffffdg30/7g10/dg12/eg",
  "13/6fffffffff3g169/7fff7g42/47fffffffff6f7fffffffff7g11/7cffffeeffffeg42/dg33/bfag45/b",
  "f3g21/dfdg15/bfbg15/df8g159/9bg17/bg46/9f3fffffffffdff7ffdfffffdff7ffff77fffff7ffbg12/",
  "7f7fffbbf"]

/-- Packed bitset 67 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask67 : Nat := sunMask% [
  "g585/bfffffbg18/eeg15/76g11/befffeg17/bg13/effff3ffffffefffefeg172/7g10/bffffbg24/7g18",
  "/cg16/b9fffffffffbfdffffeffffbf3g10/6ffffb3bg515/ag29/8g17/eg69/bg23/bbbg15/bbg12/bfff",
  "ffffffbg17/bfbg16/bbfffffd7g80/dfffffffdg12/7g17/7g17/7g53/eg11/7fffff7fffffffffbg25/7",
  "g14/bg18/7f6ffdff7fff7ffffdg23/dg65/df7g16/7g18/77ffdg32/eg15/eg28/9fffffdfffffdg26/eg",
  "22/beg64/8g29/ag54/7g27/eeeg15/ef6g10/effffff7g21/eeeg10/77fffffffff6fffffff7fffffffff",
  "7fffff766fffffffff7f7ffffffffbfdfffffffffdeffffdfffffdffffff65g18/7g22/dg12/7ffff77fff",
  "fffffbbg13/7fffbg46/dfffffd7g10/bbg16/9g17/dg42/3fffffff7g32/dg12/eg19/7g21/efffffefff",
  "fdg18/7f7g15/7ffffff66g113/7g22/effffff7g26/dg20/eg32/dfffffdffeffffffffdg38/6g104/df9",
  "g15/bg19/bfffdg11/dg17/defeffffffffdg41/dg11/dg14/6fffffffff3g19/7fffffffffbf7fffbg35/",
  "7f7g29/7g51/7f7g11/7fff3ffffbbffffbg31/c7fffffffff3f7g14/bbg35/effffbfbg16/7b7ffff7fff",
  "ffffffbg19/eg15/dfcg29/3g11/cfffffffff9fdg15/bfbg17/3g159/9bg22/dg12/7f7g26/9f3fffffff",
  "ffdg11/dff7ffff77fff7f7ffbbf7g11/7fff33f"]

/-- Packed bitset 68 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask68 : Nat := sunMask% [
  "40ff6424g10/81fff4ffffffc6ff64ccffde11fff554ff458affcf00ff44d5ff57ffffff5dff5501ff4500",
  "ff6c04fff4ffff5502ff5c32ff664fff44ffffff31fff502ff6689888c2500f4f100f68100f4fffffff744",
  "6489888cf111f57555558df88f89013f654e56ffffff5755d581f005ffffff75544f0f081513211f51f044",
  "11000433333f3119f5016026f988cdfcf9fcfcfcfefa88fcffffffffddfdf999ddfffffffdccccf9f9fff8",
  "89ccg13/bbbfff988cdff8fecf888ffffc8ddfaa9dcfb99ddf8acccfbfbfffd99fdf9a8fc64644ffffffff",
  "464g14/ef6f6feeeeeff575ff74644fecfccf66754ff46c5fffffff75755f65644f6fff6fe4644f6f667f6",
  "66f5ff46f5fff644f77777ffdfdffececef505004feeafef040f69040f4ffffffd64464dcceec33f3f7544",
  "5c498f88f544544f46f56g12/11400711f5351840045f445556657c58405410440c33f3f7b9d9fd1f7034g",
  "144/880184ac00f4ff33f78800f4ffffffce446f88889cb913f5fcfcce9cfc8fc84104cccc56ffffff9915",
  "358988ad88862f880004cf44558a211c9a0844880004bb3337b999fdf9b135g144/00f00f24f0fff1f4ff8",
  "0f4ffffffffcffd7fc8f88f1ff1ff54f44f89f8fff4ff4f44fc5fffffff11f99fffffff00f6ffa0f40ffff",
  "01f0bf11f32f37f80f00fb3f33f31f1g158/ecf8fcf0f0feg18/bffb9d35f1fdfcfccca8f88f28ff0c64fc",
  "5effffff31f11d21f10d2ff62cffffff2ff05d22f31d32f27fffffff33f33f79f9fdffffff88888cffffff",
  "f0f0f680f8f4ffffffc655f4f8888c1119f5544cc688f88f001104444c56ffffff11119541800532ef26ff",
  "ffff3f001502211c1004441003043333373151f5402824111115ffddfdf111f79511f5ffffffd755f5999f",
  "9dffffffff5f5599f99f333737g12/111515511115119535f115155f193513311d11155591111d33333731",
  "11f51135bf22f22624f0f5f0f0f688f8fcg12/8ff98c31f9f5f4f44488f88f20ff0445fc56ffffff13f115",
  "01f00588fcacffffff0ff01762f33f10f86600f24c33f33731f1f584f03f050f0c2400f4f5f3f7g12/cf44",
  "e48c888c159ff5d555758ef88f04c5f4555f57g12/05f0058f8424061f040f001f06211c1c004404001477",
  "7777373ff7aca8bc01014f2500fff100fff900ffffffffc7446f9999df9111ffddcfcfabfaefffffff5d4c",
  "5fffffff11195f0f00cf11d77f13115g13/55454fff004f3373ff7557fff9206f11f1952cf1f4f445f6810",
  "1f4g18/5555f5ffffff8ff9ff040f84544dd6g12/910185089da41111950f019502299cffffff0f018f333",
  "3bf31f1f50021a4988dfcbc8cfff98cfe988cfcffffffdfccec9c8c8c9d9dfddccdfc98fc8f9c8f8cdeccd",
  "effffffd9dd9d998ccd988cecffffff9f8c9d9aaf9cd88cccfeeeeebfbfbfb99dfd98acac111ff725f0f6f",
  "454f6e010f4ffffffc64464888acdf111f5dcccccbffaef00114f444c56ffffff131955ffffff008c64000",
  "0443f33f74221dc100f4f100064bbbbff3351f5fffffff01005f550f4ffffffff9afcg13/8988cf111f5f4",
  "5444f8f8fff01104ff5cdefffffff31195f33227f09424f01214ff7455fa311ff23266fffffff33377fb9b",
  "fdf070252820056402f5f0f0f7g12/e66465a88c8d3f33f7746445a8f88f3111f5744c57ffffffb999fd21",
  "00052f8f25200005ef445d2a211df0f0452f000733b337f111ff24f027ffffffaf0ff6ff2ffe8f8ff6ffff",
  "ffc74ff68b8fce911ff7ffffffabffef810f4fd57f57ffffffb33ff7810fc7a18f6e850f46ffffff8fffde",
  "f11f57fffffffbffffb33ff7ffffff1113153511f5f111f7f111fdffffffd755759b999dffffff77f77799",
  "f99f111f95555d57ffffff11111d111f15399f35ffffff3f511513f13d33377ff77777337337f1f1f73139",
  "35ffffff6d44f6f004f6f204g14/cccc8ed13df7ffffffc8fc8ff20586g12/5135974304a74084a6500f86",
  "cf8c9f6a259e530cf640048673f7b7f99dff4026ae00808c2400f4ffffffa402f4ffffffe666f688888c51",
  "11f5ffffffaaff8f000104446c56ffffff111155454445ffffff4009044f4c5552211cf1104f000004f733",
  "3f3b37f71028240f2005fc2ff4ffffff98f0f4ffffffff646f89ba8c7b33f75c6c4488ff8f082114cc6c5e",
  "ffffff1b3115192f0508a42ccc7444ff21150a391c1931f50920f4bfbbbf7931f58cafac111f953400f4f0",
  "00ff900ff4ffffffd646e49f988c1111f75644c4baf88f9001f4g13/11995110085f0f4a41119951f00f51",
  "2219f5000cf10008f3333f7f9d9fd1024a5a62736fffffff001f6c44ff6ffffffd64566cecdce9111f7ddc",
  "dcf8cff8fc00106c46d56ffffffb33337810187ffffff8f89af9f115792a11e989dce800106f333ffb111f",
  "781a12g146/0040ff400fcf333g15/6456cfccdccf111fdf5564cfafefffffffff55d5ffffffff1111df10",
  "02df094fcf0f00cff001dfa251ef4404cf8a88cfb333ff191fdf2282c"]

/-- Packed bitset 69 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask69 : Nat := sunMask% [
  "ff4424g10/80fff4ffffffc6ff64ccffcc11fff554ff4488ffcf00ff4455ff57ffffff55ff5501ff4500ff",
  "6400fff4ffff5502ff5c32ff660fff44ffffff31fff500ff6489888c2500f4f100f68100f4ffffffc74464",
  "89888cf111f555555589f88f01010f454c56ffffff55555501f005ffffff45444f0f001503211f11f04401",
  "00043333373111f5012024f888ccfcf8fcfcfcfef888fcffffffffddfdf999ddfffffffcccccf9f9dff889",
  "ccg13/bbbfff988cdff8fecf888ffff88ddfaa9dcf999ddf888ccfbbbfff999fdf8a8ec64644ffffffff46",
  "4g14/e66f6feeeeef7575ff74644fecfccf64654f646c5fffffff75755f65644f6fef6f64644f6f667f666",
  "f5f746f4fff644f77777ffdfdffececef104004beeafef040f69040f4ffffffd64464dccccc3373f754444",
  "498f88f544544544f56g12/11400511d5351040045f445556655c1040441040043373f7b9d9fd1f6024g14",
  "4/880004ac00f4fb33f78800f4ffffffce446f88888c9911f5dcfccc88f88f880104cc4c56ffffff991115",
  "89888d88842f880004cf44558a211c980044880004bb3337b999fdf93135g144/00f00f24f0fff0f0ff80f",
  "0ffffffffcff46f88f88f1ff1ff54f44f88f8fff4ff4f44fc5fffffff11f11fffffff00f4ff00f00ffff01",
  "f02f11f32f26f00f00f33f33f31f1g158/acf8fcf0f0feg18/bff99d31f1fdfcfccca8f88f20ff0c64fc5e",
  "ffffff31f11d21f00d2ff42cffffff2ff01d22f11c32f26effffff33f33f31f1fdffffff88888cfffffff0",
  "f0f680f0f4ffffffc644f4f8888c1111f554444488f88f000104444c56ffffff11111501000522af26ffff",
  "ff0f001502211c1000440000043333373111f5002024111115fdddfdf111f79111f5ffffffd75575999f9d",
  "ffffff5f5f5599f99f333337g12/111115111115119535f111151f111513311d1111551111153333373111",
  "f511313f22f22624f0f4f0f0f688f8fcg12/8ff88c11f1f554f44488f88f00ff0444fc56ffffff11f11501",
  "f00588fcacffffff0ff01522f33e10f04400f00433f33731f1f500f02f040f042400f4f5f1f7g12/cf4464",
  "8c888c151ff55555558cf88f0401f4555d57g12/05f0050f8424040f040f001f06211c1400440400047777",
  "77373ff78ca8ac01004f2500fff100fff100ffffffffc7446f9999df1111ffddcfcfabfaefffffff454c5f",
  "ffffff11115f0f004f11957f11115g13/55444fff004f33337f7555fff1206f11f19524f1f4f445f68001f",
  "4g18/5555f5ffffff8ff9ff000f84444dd6g12/0101850085a41111950f019502219cffffff0f018f3333b",
  "731f1f50021a4988cfcbc8cfff88cfe988cfcffffffdeccec988c8c999dfddcccfc98fc8f988d8cdcccdef",
  "fffff999d9d998c8d988cacffffff9f8c9d9aad9c988cccfeeeeebbbfbfb99dfd98acac111ff524f0f4f44",
  "4f68000f4ffffffc644648888ccf111f5dcccccaffaef00014f444c56ffffff111155ffffff00846400004",
  "43f337702215c100f4f000044bbbbff3111f5fffffff01004f410f4ffffffff98fcg13/8988cf111f5f454",
  "44f8f8fff01104ff5c56fffffff11115f33227f09424f01004ff5455f2311ff23266fffffff33337f999fd",
  "f030242000052400f5f0f0f7g12/e64465a8888d3f33f7744445a8f88f3111f5644c57ffffffb999fd2100",
  "052f8f252000056f445522211d30f0452f0005333337f111ff20f025ffffffa50ff6ff0ff68f0ff6ffffff",
  "c74ff6898fce911ff7ffffffabffef810f4fd55f57ffffffb33f77810f47818f66810f46ffffff8bffdef1",
  "1f57ffffffbbbfffb33ff7ffffff1111153511f5f111f79111f5ffffffd7557599999dffffff77777799f9",
  "9f111f15555d57ffffff111115111f15119f35ffffff1f111513f11d333377777777333337f1f1f5113135",
  "ffffff6404f6f004f6c004g14/c88c8e5115f7ffffffc8fc8ff00586g12/5115974104874084a6400f86cf",
  "8c9f42259e5004f64004867337b7f99dff4024a60000042400f4ffffff8000f4ffffffe666f688888c1111",
  "f5ffffff88ff8f000104444c56ffffff111115454445ffffff0000044f445502211cf0004f000004f33337",
  "3333f70020240f2004fc2ff4ffffff88f0f4ffffffce646f88a88c3b33f75c644488ff8f0821044c6c56ff",
  "ffff193115092f0508a4244c6444ff20150a211c1931f50820f4bbbbbf3931f588afac111f953400f4f000",
  "ff900ff4ffffffd644e49f888c1111f55444c498f88f1001f4g13/11195110085f0f4a41111951f00f5122",
  "19f1000cf10008f3333b7b999fd1020a4a22326fffffff001f6c44ff6ffffffc64566cccdce9111f7dccdc",
  "e88ff8f800106c44d56ffffffb33337810107ffffff8f898e9f111782211e9889ce800106b333f7b111f78",
  "0212g146/0000ff400fcf333g15/6446cfcccccf111fdf4444cfafafffffffff55d5ffffffff1111df1000",
  "df084fcf0f00cff001df2211cf0004cf8888cf3333ff111fdf0202c"]

/-- Packed bitset 70 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask70 : Nat := sunMask% [
  "40ff6424g10/81fff4ffffffc6ff64ccffde11fff554ff458affcf00ff4455ff57ffffff5dff5501ff4500",
  "ff6c04fff4ffff5502ff5c32ff664fff44ffffff31fff502ff6689888c2500f4f100f68100f4fffffff744",
  "6489888cf111f57555558df88f09013f654e56ffffff5755d501f005ffffff75544f0f081513211f51f044",
  "11000433333f3119f5016026f988cdfcf9fcfcfcfefa88fcffffffffddfdf999ddfffffffdccccf9f9fff8",
  "89ccg13/bbbfff988cdff8fecf888ffffc8ddfaa9dcfb99ddf8acccfbfbfffd99fdf9a8fc64644ffffffff",
  "464g14/e76f6feeeeeff575ff74644fecfccf66754ff46c5fffffff75755f65644f6fff6f64644f6f667f6",
  "66f5ff46f5fff644f77777ffdfdffececef505004feeafef040f69040f4ffffffd64464dcceec33f3f7544",
  "5c498f88f544544f46f56g12/11400711f5351840045f445556657c58405410440c33f3f7b9d9fd1f7034g",
  "144/880184ac00f4ff33f78800f4ffffffce446f88889cb913f5fcfcce9cfc8fc84104cccc56ffffff9915",
  "358988ad88862f880004cf44558a211c9a0844880004bb3337b999fdf9b135g144/00f00f24f0fff1f4ff8",
  "0f4ffffffffcffd7fc8f88f1ff1ff54f44f89f8fff4ff4f44fc5fffffff11f99fffffff00f6ff20f40ffff",
  "01f0bf11f32f37f00f00f33f33f31f1g158/ecf8fcf0f0feg18/bffb9d35f1fdfcfccca8f88f28ff0c64fc",
  "5effffff31f11d21f10d2ff62cffffff2ff05d22f31d32f27fffffff33f33f79f9fdffffff88888cffffff",
  "f0f0f680f8f4ffffffc655f4f8888c1119f5544cc688f88f001104444c56ffffff11119541800532ef26ff",
  "ffff3f001502211c1004441003043333373151f5402824111115ffddfdf111f79511f5ffffffd755f5999f",
  "9dffffffff5f5599f99f333737g12/111515511115119535f115155f193513311d11155511111d33333731",
  "11f51135bf22f22624f0f5f0f0f688f8fcg12/8ff98c31f9f5f4f44488f88f20ff0445fc56ffffff13f115",
  "01f00588fcacffffff0ff01762f33f10f86600f24c33f33731f1f504f03f050f0c2400f4f5f3f7g12/cf44",
  "e48c888c159ff55555758ef88f04c5f4555f57g12/05f0050f8424061f040f001f06211c1c004404001477",
  "7777373ff7aca8bc01014f2500fff100fff100ffffffffc7446f9999df1111ffddcfcfabfaefffffff5d4c",
  "5fffffff11195f0f00cf11d77f13115g13/55454fff004f3373ff7557fff9206f11f19524f1f4f445f6810",
  "1f4g18/5555f5ffffff8ff9ff040f84544dd6g12/110185089da41111950f019502299cffffff0f018f333",
  "3bf31f1f50021a4988dfcbc8cfff98cfe988cfcffffffdfccec9c8c8c9d9dfddccdfc98fc8f9c8f8cdeccd",
  "effffffd9dd9d998ccd988cecffffff9f8c9d9aaf9cd88cccfeeeeebfbfbfb99dfd98acac111ff725f0f6f",
  "454f6e010f4ffffffc64464888acdf111f5dcccccbffaef00114f444c56ffffff131955ffffff008c64000",
  "0443f33f74221dc100f4f100064bbbbff3351f5fffffff01005f550f4ffffffff9afcg13/8988cf111f5f4",
  "5444f8f8fff01104ff5cdefffffff31195f33227f09424f01214ff7455fa311ff23266fffffff33377fb9b",
  "fdf070252020056402f5f0f0f7g12/e66465a88c8d3f33f7746445a8f88f3111f5744c57ffffffb999fd21",
  "00052f8f252000056f445d2a211df0f0452f000733b337f111ff24f027ffffffa70ff6ff2ffe8f8ff6ffff",
  "ffc74ff68b8fce911ff7ffffffabffef810f4fd57f57ffffffb33ff7810fc7a18f6e850f46ffffff8fffde",
  "f11f57fffffffbffffb33ff7ffffff1113153511f5f111f7f111fdffffffd755759b999dffffff77f77799",
  "f99f111f95555d57ffffff11111d111f15399f35ffffff3f511513f13d33377ff77777337337f1f1f73139",
  "35ffffff6544f6f004f6f204g14/cccc8e513df7ffffffc8fc8ff20586g12/5135974304a74084a6500f86",
  "cf8c9f6a259e530cf640048673f7b7f99dff4026ae00808c2400f4ffffffa402f4ffffffe666f688888c51",
  "11f5ffffffaaff8f000104446c56ffffff111155454445ffffff4009044f4c5552211cf1104f000004f733",
  "3f3b37f71028240f2005fc2ff4ffffff98f0f4ffffffff646f89ba8c7b33f75c6c4488ff8f0821144c6c5e",
  "ffffff1b3115192f0508a42c4c7444ff21150a391c1931f50920f4bfbbbf7931f58cafac111f953400f4f0",
  "00ff900ff4ffffffd646e49f988c1111f75644c4baf88f1001f4g13/11995110085f0f4a41119951f00f51",
  "2219f5000cf10008f3333f7f9d9fd1024a5a62736fffffff001f6c44ff6ffffffd64566cecdce9111f7ddc",
  "dcf8cff8fc00106c46d56ffffffb33337810187ffffff8f89af9f115792a11e989dce800106f333ffb111f",
  "781a12g146/0040ff400fcf333g15/6456cfccdccf111fdf5564cfafefffffffff55d5ffffffff1111df10",
  "02df094fcf0f00cff001dfa251ef4404cf8a88cfb333ff191fdf2282c"]

/-- Packed bitset 71 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask71 : Nat := sunMask% [
  "ffff77g25/7ff7g17/77fbffffffff7ffffff7g13/3fff7g17/7f3ff7g26/3g22/eg15/6feg11/7fff7fef",
  "ffffefffff6g35/7fffff7g11/7g17/7fff6ffffaeg16/eg30/effffbfffffbeg20/bfbg17/afffbfbffff",
  "fbfffbg19/eg147/77bbffffafef2f2g15/efeeefffeffffffff7e7feebafbaf7f777g19/337bffbfffbf7",
  "f76fe7ff67g10/efe7377bg166/baffff6f6fffbf7eefefeffffffefff6g19/beffafeff77feefef7g12/b",
  "bfbffaefeefeef6f6fffff7fff77fbffafefff3b7g13/bf33g146/6fa3g10/6ffeffeffffffffefff7ffff",
  "bg14/abg10/66feg21/efefff6fffffff2bf3bf33ffffbffb3f3bg172/efef3f7g36/eg11/2g20/7f7ffff",
  "feaeg13/7f7g180/bffffffff3fff7g13/7fff7bbg22/3f7f3g25/bfffbfff7ff7ff7f3733ff3ffffffff3",
  "7fbg13/337ffff6faffeff2fff3f3ffeeg19/bg13/7fafabfffffbff7fef6g13/7f3f7g15/6f7fbfbbffff",
  "afe73f3g14/e6f2bfffffae2ffffeg18/efffe6aeg12/7f77aeffaf2fffff777ff7g18/afffaef67ff63f7",
  "f7fbfffbfbffffe777ff7g12/aeffbefffb7fff76fff3f2fffffeg11/eeffbfbg12/effbffefffffffff7e",
  "g16/73fffffffff7f7g22/73g17/66g14/eg48/7faf7g24/effaf7f77ffffffff7b7bbfffffffff73bg13/",
  "6e7feffffffefffefffffffefefeg11/efefefeg13/efafeafffffaffffefeg37/bffbffffefeg19/bfeae",
  "ff7ffffff2fefffffffffefeg15/eg17/aeffff37fff7g24/eeeg14/7bg10/73g166/7b377f7ff7fbf3f7g",
  "30/7f7ffffffbbffffffff77ff7g12/3b73f7bfffbg13/3b733ffffbff3f7fb7g12/37f37fffffffaf7ff6",
  "fffffeeffffefffffff7fff6abg16/abffefff7f6ff77ff7g22/eeef7g198/6f6fff6f6g36/eafeag25/73",
  "77ffeefffe767ff6ffffbffb77bffffeff7777g14/e2f6aeg155/6g24/effeg13/6efffff6ff7ffeffefeg",
  "17/7effefefff6f6fff7f7g12/7ff7f7g12/effffef7ffb73f7ff6f3f2fffffffefffffff7ffeebffaffff",
  "ffff7f7ee6bbffbfff77g20/77f7ffffffff777ff73ff2f7fffffffffaff3373g14/b3f7bff6ff76ffffff",
  "f2fff6feg17/eg14/effeffaffff33ffefff6g13/bfbg17/b77f3ffbffffffeg19/3f33g146/67fffff77f",
  "ff3f3g15/6fffffeg12/7ffffag11/77g28/6f7fffff7ffff7g28/2fbff"]

/-- Packed bitset 72 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask72 : Nat := sunMask% [
  "g85/bg23/bg29/bg22/eg17/eg29/eg80/aeg16/eg30/eg32/bg19/afffbfbfffffffffbg19/eg155/bfff",
  "efag17/efffffefffffffffeg35/bffffffffbg10/eg11/effffffbg166/bbg10/bg14/efffeg31/eg23/a",
  "fffeffffeg17/efffffbg17/bg149/abg10/effeffeffffffffeffffffffbg26/eg38/abffffbg228/eg11",
  "/ag28/eag229/bbg52/bg30/bg17/bfffffffbfffffbfffffbg23/bg71/bfffffffffbfbg14/effbg32/ef",
  "ffefeeg52/efffeg43/eefffffffbg11/afffffeg11/efffbfbg12/eg88/eg66/ag29/ag631/bg11/eg17/",
  "abg56/eg283/eefffffeg11/bg28/eag184/effeg26/eg32/eg38/eg201/eg10/bg41/bg35/bg290/"]

/-- Packed bitset 73 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask73 : Nat := sunMask% [
  "g178/6g13/7fff7fefffffefffff6g35/7g35/7g297/bffffafeg21/eeefffeffffffff7fffeg10/77g29/",
  "bffffefe7ff7g11/eg174/ag25/efff6g19/bfffafefff7feg20/bffafffefeffefeg15/efeg22/7g149/3",
  "g25/efff7g19/ag242/efeg40/eg11/2g22/7ffffffaeg15/7g180/bg12/7g42/bfff3g25/bg15/37g45/2",
  "g43/7g10/bg22/7f7g21/bbffffefeg22/bfffffff3g28/7bg13/7f77bfffbfbfffff7f7g21/bfffbfffff",
  "ff7f7f7g35/bfffff7fff76g23/eeg17/efffffefffffffff7g18/bg54/6g65/af7g27/ag43/6fffefffff",
  "feg11/eg15/efefffeg13/efffeafffffag47/bffffefeg22/ag10/afeg27/eg18/effffbffff7g25/eeg1",
  "4/7bg178/7f37g11/7g30/7f7g17/7g21/bfffbg15/733g25/7fff7fffffffaf7ff6fffffeg17/6g18/aff",
  "feg35/eeeg208/eg36/efffag31/effffefffffeg10/bg25/efffaeg155/6g24/effeg13/6efffffeff7ff",
  "eg22/7effffefffefefff7f7g30/effffeffffff7g27/eebffaffffffff7f7fefbfffbfff77g23/7g29/eg",
  "24/bfffff76g11/6g34/eg10/33g40/b77g11/eg22/3g289/"]

/-- Packed bitset 74 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask74 : Nat := sunMask% [
  "g180/eg23/efffffeg374/afffefag17/efffffeg45/bfbg11/eg17/efffbffbg167/bffffefffffbffeeg",
  "10/efffeg25/efffffeefeg21/effeffefeg17/effffffbg16/bbg442/eg42/eg11/ag29/ag229/bg101/b",
  "ffffffeffffeffag29/bg29/eg17/bg29/efffbfbg15/efeffffffbfbg29/bg23/bg33/bfffffffbg35/bf",
  "ffbg16/ag17/eeffbfbg12/eg16/eg17/bg53/eeg65/ag29/ag47/eg154/ag29/eg23/bg29/eeg28/bg314",
  "/ag11/eg17/abg341/efffffeg11/bg28/eaffbg184/eg20/efffffeffeg23/efffffeg50/bffffffffag2",
  "0/bffag62/bffbg11/effbg17/bffffffeg35/eg14/eg14/eg17/bg23/bg29/bffbg146/eg13/bg15/efff",
  "ffeg59/eg41/efbff"]

/-- Packed bitset 75 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask75 : Nat := sunMask% [
  "g178/eg25/efffffeg374/afffag17/efefffffefffffffffefffffbffbg35/bg22/eg174/bg29/eg19/bf",
  "ffbfffffffeg23/afffefeffeg17/eg24/bg146/eg53/bg11/eg23/efffffeg199/efffbg38/eg11/ag29/",
  "ag206/bg22/bbg22/bg29/bg48/bfffffefffffffbfffbffffeeg35/bfbbfffffbg46/bbg29/bg37/bg17/",
  "bfffffbg29/bg62/efffbfffffffeg11/eeg17/effbg86/eg65/ag29/ag16/bbg64/efffefeg15/bffbfff",
  "ffag52/eg21/bffag10/ag11/eg17/eg17/bfffffbg30/eg343/ag11/eg35/bbg38/efeg246/bffbg31/ee",
  "fffffeg14/bffffeg20/eaffeg181/effeg20/efffffeg32/eg38/eg18/bg20/efbffeg11/eeffbffbg43/",
  "bg14/eg21/bffbg14/bg38/eg10/bbg40/bg33/bffbg289/"]

/-- Packed bitset 76 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask76 : Nat := sunMask% [
  "g144/ef9f8efffff4fffff7g14/deeeffffffffbbf7fffff7effa8fffbfbfeffeg14/eff2g10/d6cfffdbf",
  "7ffff9ffffef6fff7f7ffbfbfffbg153/6fff6g25/eg14/dffffffffeffeefefff5ffffcdg25/efff4f7ff",
  "f7f7fff5g11/7f7fff7ffffdffffffff7fff0efffffeg41/effffafffff4eg28/bdffff9cffffdd7ffffd7",
  "fffff7fff7g13/7g149/efff8g16/bfdg18/bffffdfffeffbfff8fefffdfeffedg13/affabfefffefaffea",
  "eg17/effffffbffbbfbffbfffffffdg144/efff6f6ff7ffffffffbg11/effdffffffff3ff5ffffffffaffd",
  "g11/d5g28/50ffff79g16/77fffff7g166/cfcg33/1fffffefefff9bfffff8efffc5g16/3fffffeag10/3d",
  "dfff3fffffeg11/bfffffbfdg152/9f9ffffdfdfffff7bf9bfdffffffffddfdg22/dfbfbf3g21/dbbfbffd",
  "fdff9d157f9f3f3ff91f7fffffffff7fbfbb37bfd9fdffffff6fffa6fff4fdffffffbffbg20/3ff9f7ffff",
  "f7aff88fffff0f6ffc56g12/aff6bfbffdbdffffffbffb9f7ff33f7fffff7ff77f7fff3fbffbfdffffff7f",
  "ff5f3fbffdg20/dffdg17/7bfffdfbfdfff7fff57g12/bfffffbfffffbfbf77bf9f5g13/7ffff7ffffff3f",
  "bfffbffffdefdfefaffeg10/dfffffffffeffcefffffffbfddffffffffaffeeg28/eg38/bfffffffdfffff",
  "ffff7fff9fbffdg11/bg20/7ff5g14/bfff8f7ffddg13/bff3bfbfffag13/bff99fffffff7fffff7ff7fff",
  "ff1ff3g10/effbg11/9g12/cfcg17/efffd9fffbfbefffcdeg32/9f9fffffddfffeg16/9dg17/bfeffffff",
  "ffdg36/befff91fffffd76g26/bf44ffb3f7fff7g11/7f7fffffffff3g152/efbf8feffag25/dffffffbff",
  "bfffffeffeffecfffdfffffffdg19/afffadbfbeafffdfddbffbbdg12/bfbbbfff9bffbg11/effff6g35/7",
  "ffffffefffeg11/dg19/efffeeffff57g17/7g24/7f9f173fbff7fffff7g14/dffdg12/7ffff7ffffffbf9",
  "f9fffff5g13/bfdfbffffffdffffffffdf1f3fff3dg10/77bfffbfffffff3g25/9g23/bg43/bffffffefff",
  "fffff9f9fffff9ffffffeg10/bfff9ffffffffeg144/effff7fffff4g30/7ffff77ffff6efffffeffffeeg",
  "23/effffdeffff4fffff5ffffff7ffff77ffff7g11/dfffffe7f9f977ffff4ffffffffdffdffffffffdffc",
  "g12/7ffeffbffcffbf9dg20/bff7bffffcacg18/7ffeff7fffff3fbff7ffdffd3fffffefff36g28/eeffff",
  "fffff7f7g18/effddeg12/aff3bfffffffafffafbffb57fffddffffffefffffffff3ffbff1g161/dg35/9g",
  "23/dg17/bfffffdfffff5g11/5g32/"]

/-- Packed bitset 77 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask77 : Nat := sunMask% [
  "g148/eg12/7g16/eg19/efffefffffffeg17/eg15/effffff7g335/eg46/afffff7g29/bffffffeg190/ag",
  "37/bffffffffeffbfffafefffffeffeg14/affaffefffffeffeg30/bg454/efeg33/bg11/bbfffffaffffe",
  "g17/3ffffffag16/7fffffeg174/bg13/bg41/bfff3g25/bfffffffff7fffffffbfff3g13/bfff3g22/7g3",
  "5/bfffffff7fffbbfffff3f6ffef6g15/7ffffffbg16/3bg13/7fff3g19/7g46/7g12/7ffff7g28/7fffff",
  "7g46/eg23/eeg52/eg120/af7g20/bffffffag31/7ff7ffffffff7g10/eg29/eg17/effffbfffffbffffef",
  "eg45/eg35/bfeg46/effffbfffffff6g28/6efffffffff7g180/afeg44/efffffeeg31/afffaffffeeffff",
  "fffbffbbg13/bffbbg19/effff6g42/efffeg36/effff7g47/37bg10/7g30/7ffff7g10/bg19/bg21/3fbf",
  "ff3g17/bfffffff7g100/eg10/bfffffbffffffeg10/bg12/eg149/7fffff6g36/7ffff6efffffefffffeg",
  "23/eg10/efffff7g35/effffff7ffff6g23/eg12/7fffffbfffffbg26/7ffffffbg22/effffffff7ffff7f",
  "fffff7fffffffff36g29/eg35/eg15/7g12/effffb77g11/efffffffff3g203/bg53/7g11/7g32/"]

/-- Packed bitset 78 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask78 : Nat := sunMask% [
  "g144/efdffefffff5fffff7g14/deeeffffffffbbg16/bfbfeffeg14/effeg10/decg11/9ffffef6g168/6",
  "g29/eg29/efffdg37/7fff7fffff5g22/dg13/eg58/4g36/dfffffd7ffffdg174/eg50/effffffffefffdf",
  "effeg14/effeffefffffeffeeg484/dfdg52/8efffdg23/eag12/dg29/dg152/dffffffdfdffffffffdg11",
  "/ddfdg28/7g28/dfdffdd7fffbfffffff5g21/ddfdg17/dffffffbg45/9feffcg14/afffbfbffdbdffffff",
  "bffbbfffffbg24/dg12/7ffffdg41/7g12/7ffff7g28/7fffff7g25/7g11/efdfffbg13/dg23/dg89/dg15",
  "/bg38/dg14/bfff8ffffdg14/bffbbfbfffag13/bfff9g22/dg13/eg14/9g14/cg17/eg11/efffffeg41/d",
  "g20/9g18/bg52/9ffffffff6g29/cg341/7g88/5g43/7fdff73fbff7fffff7g30/7ffff7ffffffbg34/dff",
  "ffffffdfbf3fff3g51/bg23/bg59/dg29/9g158/7fffff5g30/7g10/6ffffffeffffeeg23/effffdeffffc",
  "fffffdffffff7ffff7g17/dg155/6g29/eg30/effffeg12/eg11/efffeg34/dg296/"]

/-- Packed bitset 79 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask79 : Nat := sunMask% [
  "g144/efdf8g27/dfefffffffffbg13/bfffbfffeg17/eg13/dfcfffdff7ffff9ffffff7fffff7g162/6fff",
  "6g25/eg14/dffffffffefffefefffdffffcdg25/efffcfffffff7fff5g22/dg12/0eg58/4g29/bdffff9df",
  "ffffd7ffffdffffff7g167/efff8g37/bg11/bfffafefffdfeffedg13/affbffefffefaffeag520/bfffff",
  "eg12/8fffff7g22/eag197/9g15/dffdfffffffffdfdg28/3g21/dffffffdfdffdd9fffdfffffff1g21/df",
  "ffffffffeg17/bg23/bffbffffffffaff8afffffcfeffeg14/bfffffbffdbdffffffbffbbfffffbg24/dff",
  "ffff7fffdf7g25/dffdg17/7ffffffffdfff7fff57g32/df7g25/7g11/efdfefbg13/dfffffffffefffeff",
  "fffffffdfffffffffaffeeg75/dg54/dg18/8ffffddg16/bffffffag40/dg13/effbg11/9g14/cg17/efff",
  "dg11/cg64/dg18/bg10/dg41/9dfffffff7g29/cg23/7g317/7g42/efffeg85/7fdf373fbff7fffff7g30/",
  "7ffff7ffffffbf9f9g19/bfdffffffffdffffffffdf3f3fff3g12/7g38/9g23/bg59/dfffffff9g21/dg16",
  "4/7g30/7fffff7ffff6eg11/eg23/effffdfffffcg12/7ffff7g17/dffffff7fdfd77ffff7ffffffffdg11",
  "/dffcg12/7ffffffffcffffdg30/cecg18/7ffeff7g16/dg10/36g28/eeg30/eg17/effbffffffffafffbf",
  "bffbg13/eg15/dg221/dg23/dfffffdg44/"]

/-- Packed bitset 80 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask80 : Nat := sunMask% [
  "g144/eg16/7g15/eeeg30/effeg14/effeg11/eeffffff7fffffffffef6g168/6g29/eg29/efff7g31/eff",
  "fff7fff7fffff7g42/eg52/6g36/eg228/bg41/bffbg497/efeg33/bg18/affffeg17/bffffffag16/bfff",
  "ffeg187/7bg41/bfff7g25/bfffffffff7f7fff7fbfff7f7g93/bfeffeg18/bfffffbg16/bbg37/3g46/7g",
  "12/7ffff7g18/bfffffffff7fffff7g46/eg23/eeg52/eg120/ag23/bfffffag17/bg36/eg29/eg17/eg15",
  "/efeg81/bfeg51/bfffffff6g366/effff6g88/7g18/7g24/7ffff7bg10/7g30/7ffff7ffffffbg23/bfff",
  "bg17/bfbfff3g126/eg23/eg173/7fffff7g41/6ffffffefffffeg23/eg10/efffff7ffffff7ffff7g35/e",
  "g23/eg24/bg23/bfffffffffbg22/eg31/6g29/eg35/eg28/efffff77g225/bg98/"]

/-- Packed bitset 81 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask81 : Nat := sunMask% [
  "ffffe7eg11/effff6ffffffefffe7efffdffffff7ffffe7efffefffffcg17/d7ffffffeffffeg10/d7ffff",
  "dg12/7g11/7efffe6ffdf8fffffffff9g17/df65bf9fffffdff57fdf55afff8fafbfff6g13/dfd7g14/dff",
  "f7fdf953fffff7ffff77ffff73fbf3fffdff53fff3g293/06fffafefff2f6g15/c64fffeg11/7e6bffbaff",
  "ff554fffff6g12/3ff3ffbff53dbffcfc7ff7557ffffdfff4ff7fffbf3ff7f7fffdfdg152/df8fffb6ffff",
  "b3ffef9fffffffffefff6fffffffffd7ffffffffbfff8fefdf5feffcg10/95bfbfdbffaf9f6fbf9eg17/cf",
  "fbfbfbfffbf3g11/7g439/effafffff4g20/bffb9f7ffdfffffccfeffecfafff2ffffeg11/1ff7ff7ffaff",
  "62g13/3fff9f7ff6ffffffff3ff3fffffdg10/df9g10/1g16/ddfdff999d7fddf5ffdfdfbfffffbf93157f",
  "fdf7ffffffff93ddffd3ffbfff3fffffff3f97f53ffffdffd5f73fb3b73fbbf7g10/35ffff57g11/7bfdff",
  "5ffffffffdff5bfdfddg10/77ffffdfbfff7g19/7fdfffbfff7dffffffffdf753fff5dg12/bfff777fdfff",
  "bg11/eff6f7fff5ffeffffcg12/efff8f7ffffffff5f4effecfefff84fffef6g10/b77ff7g14/7ff7d77ff",
  "fbf7ffcf67ff3ff7ff3b77ffdfdffffbfffffdf7g25/dff5ffdfddffffffffdf75ffffffffdfff7ffff7g1",
  "2/7g17/7fdf5ffffffd7fdff77ffff7ffffff7ffff7fffffdffdfefffffffffbdg14/effcefbf9dffffdff",
  "fffdfefafffeg10/eg10/9dffbfdfffbfdfffbfbg18/dffffffffbfffffffdfffffffefffffffeffffffff",
  "dffeg23/7ff5g18/8f7ffdg17/bffefffaffffdg20/7ff7ff7ffffffff5ff6fffefffdffebfbfffff9dfeb",
  "f9g11/dcecbf9c8g10/dfcbffe8fbf9f8dfffcfeg10/bdbfffffbf9ffdg16/9dfffcffffffffbfffbfffdf",
  "fdbfffaeffffff2ff2f6fff5ffef9ff4ffffffefdc64efdecdffffffffddddffffefeff3ff6ffff6g18/af",
  "9f6cfffffc3fb3f77fffdd7fdfff3fb3f7g11/7ffffffffdff7g33/dfdffdff5ffd5f4fffbffff91f4ffff",
  "feffffffff91f5fff3ffff95fdff9ffcfff7f5fffffffff7f6ffffffffb3f7ffdffdfffff5ffff07ffffff",
  "fff1g17/dfdbf9e8dffffff7ff4cfeffeffbf9ff57ffdf7ffffffffbbffffffffafdf2fbf9cfdffdf5f3ff",
  "f1dfff6ff3fb3b73fbb37ffd5ffbfff27ffffffeffff6fffffeefdff6ffffffefdff6efdfeffffff7fffff",
  "fefffefffdfeg33/dg17/dff7g28/173ff3f7fff1ffffdffdffffffffddfdbfd99fffffff7ff7f7ffffdff",
  "fdf95g15/1fd3fdfffffdf7dffffff7fdf1fffff3dfff7fffff7f7fff337ffffff3fff37g14/9ffeg18/ef",
  "ff8g13/eg25/bff77fdfffefbffefffffeff9f9fffff9ffffffe7fffff7fffbfffdfffefffaeffdf8e7ff6",
  "f6ffffffff9ff4fffffffffefebf988d7fd7f5ffffffbfffffbf9f047ffef6ffffffffb1577fdg11/9dfdf",
  "fffff7fff1dfff4ff3fb3b7ffb33f7ff7f73fff37ffffffffbff6ffffffbffff4fffffffffcffbfbafd7ff",
  "7f77ffcf4afffffeff5f4effcfeffffffffb1f7ffffffafb4fcfffcfcfff3f7ffffff7ff5f7ffffffbffbf",
  "ffff5f5affffcffdf977ff6f6ff90ffff9ff4ffffffffdee4fff88f7fdff77fffc4ffff8fff91f5g14/99f",
  "57fd7g26/7fd4ff7fb3bf7fbff7ffdffdffffb5ffff36fffffffff1f6g15/deeeffdcffff5fffffdcfafff",
  "8feff106effdf6fffffffff337bff3g14/bffb57fffffffffdfefffffffffbfffff5f7afff2g154/efffff",
  "3g16/ddffffddfffff7ffffd6fffffeg11/dg10/9g11/94fffffcffffd7g10/d4ffffbbffffb3ffffdffff",
  "fffff"]

/-- Packed bitset 82 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask82 : Nat := sunMask% [
  "ffffe7eg11/effff6ffffffefffe7efffdffffff7ffffe7efffefffffcg17/d7ffffffeffffeg10/d7ffff",
  "dg12/7g11/7efffe6ffdf8fffffffff9g17/df65bf9fffffdff57fdf55afff8fafbfff6g13/dfd7g14/dff",
  "f7fdf953fffff7ffff77ffff73fbf3fffdff53fff3g293/06fffafefff2f6g15/c64fffeffffffff7ff7e6",
  "bffbaffff554fffff6g12/3ff3ffbff53dbffcfc7ff7557ffffdfff4ff7fffbf3ff7f7fffdfdg152/df8ff",
  "fb6ffffb3ffef9fffffffffefff6fffffffffd7ffffffffbfff8fefdf5feffcg10/95bfbfdbffaf9f6fbf9",
  "eg17/cffbfbfbfffbf3g11/7g439/effafffff4g20/bffb9f7ffdfffffccfeffecfafff2ffffeg11/1ff7f",
  "f7ffaff62g13/3fff9f7ff6ffffffff3ff3fffffdg10/df9g10/1g16/ddfdff999d7fddf5ffdfdfbfffffb",
  "f93157ffdf7ffffffff93ddffd3ffbfff3fffffff3f97f53ffffdffd5f73fb3b73fbbf7g10/35ffff57g11",
  "/7bfdff5ffffffffdff5bfdfddg10/77ffffdfbfff7g19/7fdfffbfff7dffffffffdf753fff5dg12/bfff7",
  "77fdfffbg11/6ff6f7fff5ffeffffcg12/efff8f7ffffffff5f4effecfefff84fffef6g10/b77ff7g14/7f",
  "f7d77fffbf7ffcf67ff3ff7ff3b77ffdfdffffbfffffdf7g25/dff5ffdfddffffffffdf75ffffffffdfff7",
  "ffff7g12/7g17/7fdf5ffffffd7fdff77ffff7ffffff7ffff7fffffdffdfefffffffffbdg14/effcefbf9d",
  "ffffdfffffdfefafffeg10/eg10/9dffbfdfffbfdfffbfbg18/dffffffffbfffffffdfffffffefffffffef",
  "fffffffdffeg23/7ff5g18/8f7ffdg17/bffefffaffffdg20/7ff7ff7ffffffff5ff6fffefffdffebfbfff",
  "ff9dfebf9g11/dcecbf9c8g10/dfcbffe8fbf9f8dfffcfeg10/bdbfffffbf9ffdg16/9dfffcffffffffbff",
  "fbfffdffdbfffaeffffff2ff2f6fff5ffef9ff4ffffffefdc64efdecdffffffffddddffffefeff3ff6ffff",
  "6g18/af9f6cfffffc3fb3f77fffdd7fdfff3fb3f7g11/7ffffffffdff7g33/dfdffdff5ffd5f4fffbffff9",
  "1f4fffffeffffffff91f5fff3ffff95fdff9ffcfff7f5fffffffff7f6ffffffffb3f7ffdffdfffff5ffff0",
  "7fffffffff1g17/dfdbf9e8dffffff7ff4cfeffeffbf9ff57ffdf7ffffffffbbffffffffafdf2fbf9cfdff",
  "df5f3fff1dfff6ff3fb3b73fbb37ffd5ffbfff27ffffffeffff6fffffeefdff6ffffffefdff6efdfefffff",
  "f7ffffffefffefffdfeg33/dg17/dff7g28/173ff3f7fff1ffffdffdffffffffddfdbfd99fffffff7ff7f7",
  "ffffdfffdf95g15/1fd3fdfffffdf7dffffff7fdf1fffff3dfff7fffff7f7fff337ffffff3fff37g14/9ff",
  "eg18/efff8g13/eg25/bff77fdfffefbffefffffeff9f9fffff9ffffffe7fffff7fffbfffdfffefffaeffd",
  "f8e7ff6f6ffffffff9ff4fffffffffefebf988d7fd7f5ffffffbfffffbf9f047ffef6ffffffffb1577fdg1",
  "1/9dfdffffff7fff1dfff4ff3fb3b7ffb33f7ff7f73fff37ffffffffbff6ffffffbffff4fffffffffcffbf",
  "bafd7ff7f77ffcf4afffffeff5f4effcfeffffffffb1f7ffffffafb4fcfffcfcfff3f7ffffff7ff5f7ffff",
  "ffbffbfffff5f5affffcffdf977ff6f6ff90ffff9ff4ffffffffdee4fff88f7fdff77fffc4ffff8fff91f5",
  "g14/99f57fd7g26/7fd4ff7fb3bf7fbff7ffdffdffffb5ffff36fffffffff1f6g15/deeeffdcffff5fffff",
  "dcfafff8feff106effdf6fffffffff337bff3g14/bffb57fffffffffdfefffffffffbfffff5f7afff2g154",
  "/efffff3g16/ddffffddfffff7ffffd6fffffeg11/dg10/9g11/94fffffcffffd7g10/d4ffffbbffffb3ff",
  "ffdfffffffff"]

/-- Packed bitset 83 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask83 : Nat := sunMask% [
  "fffff7g47/7g53/7g35/7ffdfdg27/df6fffdfffffffff7fdf5fffffffefffff6g31/dfff7fdfdf7g11/7g",
  "17/7fff7g298/bfefff2g17/e6eg17/efffffffff55g19/3ffbffffffffbffefe7fffff7ffffffffeff7ff",
  "fbg167/dg10/bg14/efff6g25/efff5feffcg24/efbffeg17/cffbfffbg17/7g439/eg29/bg14/ccffffff",
  "fafff2ffffeg14/7ff7ffffffag13/7g183/dg12/7g14/dfffbg23/bfff7g19/7fdg17/df77g30/bg11/ef",
  "fffffff7g35/df7g10/dffffff6g12/7g21/d7fffffffffdfe7ff3g24/df7g28/7g14/df77ffffffffdfff",
  "7ffff7g30/7fdf5fffffffffdfff7ffff7g20/dg11/bg15/effeefbf9g11/dfeg16/eg16/dfffffffffbg4",
  "5/eg19/eg45/8f7ffdg17/bffffffag47/efffdffeg11/eg15/efeffdeg13/effffffffdfcffffcfeg45/c",
  "g24/eeg11/eg21/e6eg58/eeffffffffbg17/bbg168/47fffffffff3g32/7ffdg10/9fff7ffff7g22/afbf",
  "9fffffdf5f3g11/3fb3b7g12/bfff67ffffffeg10/eeg11/efdff6eg25/dfeg33/dg17/dg31/573ffff7g2",
  "0/dfffbfdg23/df9g19/3fdg17/df1g31/3fff37g86/dg55/bffffffefffffeg21/efefff9g20/bfbf9g33",
  "/bg18/dffbfbbbg13/bfffbg12/6g21/efffffeg11/ef6ffffffeff5ffeffcfeg21/cfefffefffffff7g40",
  "/d77fffffffb2g16/deeefff8g12/cfffffffff95g20/7fd7g28/dcff7ff7bg17/b7ffff76g11/6g21/dg1",
  "2/cg10/daffffff6g34/dg12/eg22/3g160/3g22/ddg10/deg17/dg23/cfffffeffffdg12/cg26/"]

/-- Packed bitset 84 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask84 : Nat := sunMask% [
  "g146/dfcg27/dfefbfdfffffffff7fdfd7afffafffbfff6g13/dg17/dfff7fdf97bg10/77ffff7ffffffff",
  "dfff3g297/cefffafeg21/eeefffeg12/eg10/55g29/bffffefeffffdf7ffffffffeff7fffbg10/dg156/c",
  "g53/bfefffdfeffcg11/dbffffbffffffeffffeg24/bg457/effag26/bffbff7ffffffffecfeffeefffff2",
  "g16/1g11/eag13/3fffff7g177/dg15/dg17/dg13/7g11/7g21/dg17/dfffffff7g21/dg18/7f7g24/efff",
  "ff7g10/6efffefffffeffffff7g30/7ffff77fffbf7fffff7ff3g24/df7g25/dfffffdg11/df77ffffffff",
  "dfff7ffff7g30/7fdf5g13/7g11/7g13/dfeg25/efffefffddffffdfffffffffafffeg33/dfffbg37/dg51",
  "/7ff5g18/8f7ffdg17/bffffffag54/effbfffffdfffff9g12/cfeff9cg13/effffffffbffffffcg22/bg4",
  "1/dffffffffefffffffffafeffffffff9g12/cfeffdg24/7fffffff7g29/efffff7g14/b3f7g200/9g23/d",
  "g17/bg11/dfffffbfffffdg45/effff6g18/effffeeg17/efffeg60/7g28/573g25/dfffbfdfffffffff7f",
  "fff7ffffffffdf9g19/bfdfffffdg11/df1fffff3g25/3g19/dg21/eg17/eg37/bffeffffffff9f9fffffb",
  "ffffffeg14/dg13/cg15/dg12/efffffcffffdg17/dfcg16/ddg15/ddg17/eg34/bff6ffffffbg19/baff7",
  "ff7ff7ffff6ag11/effdg10/b1f7fffffffffcfffffcfefffff7ffffff7ffff7g18/bffffeffdfd77ffff6",
  "ffdfffffdg11/dffefffcffffdfff7fffcfffffffff95g16/9dg32/7ffeff7fffbfffffffffdg13/76g27/",
  "deeeffdfffff5ffffffcfffffffeff54g16/337g18/bfffdg12/eg15/5g161/eg28/ddg10/defffffeg11/",
  "dg10/dg11/dcfffffcffffdg12/eg16/dfffffffff"]

/-- Packed bitset 85 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask85 : Nat := sunMask% [
  "ffffe7g34/dg12/7g10/cg17/d7g11/eg11/7g29/7ffffffffdg29/dfffbf9fffffdfff7fdf7fffffffffb",
  "fff7g13/dg17/dfff7fdfbg31/3fff3g293/eefffbfefff3feg15/ceeg15/7eg10/55eg28/3fbffcfe7fff",
  "7f7ffffffffeffffffbg10/dg154/dfdfffbfffffb3g18/eg29/5ffffeg10/d5bfffdfffff9f6fbf9eg17/",
  "effbfbfbg487/bfff9f7g21/ag29/2g13/7fffbf7ff7g17/dg23/1g16/ddffff99bg11/dfffffffbfb317g",
  "14/97ffffdbffffff3fffffff3fdff7bffffffff7f7bfb3b7g16/37ffff57g11/7g68/dg17/dff7g45/7f7",
  "fff7g24/bg10/7f6g11/7fffff7g10/bg19/7ffff7ffffbf7ffffffff3ffffffff7g17/7g31/dfdg25/7ff",
  "ff7g30/7fdf5g39/dg11/bdg17/cffff9dg40/bdffbfffffffdfffbfbg60/dg26/7ff7g18/8f7g20/bffff",
  "ffag51/dffeffffffffddfeg14/dceeffdccg12/eg10/cffffeg22/dg24/eg24/eeffffff3ff7f6g20/dce",
  "effdeefffffffffdfdg13/7ffff7g20/9f6efffffe3ffff77fffff7fffffbfbbg13/7ffffffffdg41/dfff",
  "ffd7g11/dg16/d5g16/dg50/7fffffffff5g22/9g12/6g10/bff7fffff7g20/dfffff9cffffdg18/7f7g35",
  "/eg22/eg78/7g28/573ff3fffff9g16/ddffbfd99g23/97g15/1ffbfdfffffdf7fffffff7fdf1fffff3fff",
  "f7fffff7g14/3fff37g14/dg25/bg71/bg29/bfffdg30/efefff9ffffdg19/5g17/7fffdg11/ddg12/7g10",
  "/3f7g16/77g11/6g27/eg11/ef6g27/5f7fffffffff4feg11/7g29/7ffffffffdfd77ff7ffff91g16/defe",
  "fff8cfffdfff7fffc6ffffffffb1f7g14/99g35/6ffffbfbg17/b7ffff76g11/6g16/eeffffcg11/cg11/e",
  "eg16/37g18/bfffdg12/eg17/7ffff3g160/3g22/ddg10/d6g28/9g11/d4fffffcffffdg12/6ffffbbg20/"]

/-- Packed bitset 86 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask86 : Nat := sunMask% [
  "g178/6g13/7fffffeg11/6g35/7fffff7g11/7g17/7g297/bffffafeg21/eeefffeg13/efffffffff77g29",
  "/bffffefe7ff7ff7ffffffffeff7fffbg167/ag25/efffeg19/bfffafefffffeffeg14/bffbffafffeffff",
  "eg20/bfffbg460/eg29/bg11/eg12/2ffffeg17/7ffffffag210/7bg16/7g24/bfff7g25/bg15/773fff7g",
  "40/6g26/eg16/7fffeffffffbffffef6g15/7g20/7fffbffffefe7ff3g18/bfffffff7g28/7g17/7g12/7f",
  "fff7g30/7fff7g13/7ffff7g51/eeg23/eg83/eg65/af7g20/bffffffag43/7fffeffffffeg11/eg15/efe",
  "fffeg13/efffebfffffbffffefeg40/bffffeg24/bg10/afeg46/effffbg37/eg21/3g168/ag46/efffffe",
  "g32/afffaffffeffffffffbfffbfffffffbfffbg25/effff6fffffeg17/6eg17/efffefffffeg83/373fff",
  "f7g24/bg11/7ffff7g10/bg19/bg21/3fffff3g12/7g12/7g22/eg18/eg17/eg35/effffeg10/bfffffbff",
  "ffffeg22/aeg155/6g27/effffffff7ffff6efffffeff7ffeffffeg18/effffffffefefff7f7g35/effffb",
  "77ff6f6g23/efffeffffffff7g14/7g23/7g29/eff7fffbg17/bfffff76g11/6g45/36ffffffeg33/b77g1",
  "1/eg22/3g154/eg41/efffffeg41/eg44/"]

/-- Packed bitset 87 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask87 : Nat := sunMask% [
  "g146/efeg12/6g14/7666g12/7f7f77effeffef6fff6f6ef6g15/6f7ffffffff766f7f7ff7ff7f7f7ffef6",
  "ffffffff7f7fffffff7g300/efafefafffffbfbg15/efefffbfffffefffffafeaf7ff77g20/bg10/7ff67e",
  "7ff7ffffffff7efe7eg18/7fff3g149/bg13/bbfbg20/bbfbffffffffbfffbg26/bfbffbfffbg17/bg16/b",
  "bffffffffbffbg146/6g11/7g41/bg11/7g23/efffffef7fffff7fffffffff6g13/7g167/efef3g25/bfff",
  "ffbg18/2g20/bf3ffffffag16/7fff7fefffffffffbg164/bffffffffbfff7g19/bg22/3fff3g25/bfffff",
  "ffff7fffff37ffff3f77ff7fffffffb3ff3g14/6ffb6fff3fff3fff7fbg23/bfbfff7fff7fbfbbfffff3f6",
  "7fff6g13/3f7f7effffeg15/3bf76ff76ffffff73ff37g13/7ffff377ff7g20/7ff7bg12/77f77bfffff3f",
  "ffff777ff7g18/bfffffff7f7fff7f7g41/7fff72fffbeffffbfbg10/eeeffffffffbfbg22/6g18/6g11/7",
  "7g15/eg10/b7g13/6ff7fffffefbfff7fffffbfbg38/7f6faf7g24/effag15/7bbg13/7777ffffffff72ff",
  "afffeffebeefffffeffebbg12/eefebfeeg13/efbffbfbfffbffffefeg18/bg24/efefeffffffbg12/bffb",
  "g10/bfefffffffbfbg16/eafffffbg11/beffffbffff6ffeg22/eeg14/77g15/bfbg159/eff376efaf7fef",
  "ff7g15/7f7g12/7ffef7fafabffffffff6fff7g13/bf3f7afffbf6ff67g10/33g13/33f337ffffff76ff7f",
  "ffffffaf6ff6ffeffeg13/77ff7fffffffbg10/abffeg35/eeef7f6g17/77fffffffbg173/3eff6fbg35/b",
  "ffag26/3fffffefffeg10/bfffffbff7eff6fffffffbffb7fffffff2ffaeg149/7fe6ff7g24/effeffffff",
  "ff7e7ff6eeffff6f67ffeeeffeg17/7effffeff76feff77f7ff7fff7f7ff7g18/eefffeffffff7feff6f2e",
  "g16/66fefbffeffffffff767effbafebfff67g21/b66ffffffbfffffff7ff7ffffffff767eefffffff3777",
  "f7ffffff73ffbff6ff36fffffff3fff6g19/efffffbg19/33ffefffeg13/7f7f7g10/effff377fffffffef",
  "feffffffff3f3fffffffff3ff2g289/"]

/-- Packed bitset 88 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask88 : Nat := sunMask% [
  "g146/eg30/77g13/7fff7fefffffefefff6g20/7g11/76g11/7g17/7fffffff7g302/afffafffffbfbg15/",
  "efefffffffffefffffafebg26/bg19/7g11/eg174/bg13/bffbg32/bfffbg53/bg17/bg11/bg146/6g53/b",
  "g11/7g23/efffffefffffff7g23/7g167/efff3g25/bg24/2g22/7ffffffag16/7g15/bg173/bfff7g19/b",
  "g22/3g29/bg16/7g18/b3g25/3fff7fffffbg29/7fffffbfbbfffffbff7g17/7fff7g21/bbg13/73ffb7g1",
  "8/7g28/7bg12/77f77bfffff3fffff777g21/bfffffffff7g47/7fff76fffbeffffbfbg10/eeg34/6g18/7",
  "g11/77g15/eg11/7g13/6g20/bfbg38/7f6faf7g24/effag15/7bbg13/7f77ffffffff7affag20/bg13/ef",
  "ffffeg15/bffbfffffbg52/eg21/bffbg10/bg11/bg16/eeg17/bfffffbffff7g25/eg15/7g18/bg163/7f",
  "ffff7fffff7g30/7g18/7g19/7f7g48/77g10/af6fffffeg16/7g22/abg40/ef7g28/bg177/7g37/bffbg2",
  "6/3fffffeg14/bfffffbg14/bffb7fffffff2ffeg150/7fffff7g24/effeffffffff7ffff7ffffff6ff7ff",
  "eg22/7effffffff6fffff7f7g30/eg18/bg22/bffeg11/efffbffbg58/effffffffbg12/bffbg14/3fff7g",
  "19/eg25/33ffeg17/7f7f7g10/effff377g21/7fffffffff3ff3g289/"]

/-- Packed bitset 89 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask89 : Nat := sunMask% [
  "g148/eg12/7g16/eeg18/eg11/eg20/7g11/7effffff7g11/6g323/efbg41/effef7fff7g49/7eg461/6g1",
  "1/7g41/bg43/7fffff7fffffffff7g183/eg33/bg18/ag22/7ffffffag16/7fff7g185/bfff7g42/3fff7g",
  "25/bfffffffff7fffff7fffff7f77g10/b3ff7g22/3fffffffffbg35/bfbbfffff3f6g20/7g23/3bf7efff",
  "7ffffff7bff3g14/7ffff7ffff7g41/7bfffff7fffff77g22/bfffffffff7fffff7g41/7ffff3fffbfffff",
  "bfbg12/effffffffbfbg53/7g27/bg17/7fffffefffff7fffffbg40/7fffag26/effag31/77g21/efeg27/",
  "eg17/efbg59/eg37/bfefffffffbg37/beffffbg30/eeg31/bfbg159/efffffefffffeg41/eg11/eg22/ef",
  "ffffeg53/affff6g42/abffeg37/efff6g18/7fffffffbg179/bg35/bffag36/eg23/efffffffbffbg162/",
  "7fefff7g41/6eeffff6fffffeeg33/efffff7ffffff7ffff7g35/efag41/ag38/bg31/bg18/6fff6ffffff",
  "f7fff7g49/eg19/7g12/effff777fffffffeg13/7g302/"]

/-- Packed bitset 90 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask90 : Nat := sunMask% [
  "g161/7g16/67g12/7f7ff7efffffefffff6g31/7f6f7f7ff7ff7f7g15/7f7fffffff7g302/afeg45/eafff",
  "f77g34/efe7ff7g11/eg174/bg13/bffbg20/bffbffffffffbfffbg31/bg39/bg256/7fffff7g191/efeg2",
  "7/bfffffbg18/2g22/7ffffffag16/7fffffeg174/bg12/7g42/bfff3g25/bfffffffff7fffff37ffff3g1",
  "3/bfff3g22/3g43/7fffbbfffff3g22/7g23/3bffffffeffffff7fff3g19/3f7g26/7bg13/7ff7bfffffbf",
  "ffff7f7g21/bfffffff7f7fff7f7g41/7fff76g11/bg11/eeg10/bg22/7g18/eg11/7g28/7g13/6g22/bg4",
  "2/af7g27/ag31/7g11/7fffaffffffeg11/eg15/efefffeg13/effffbfffffbg52/eg24/bg10/bfeg45/be",
  "ffffbffff7g25/eeg14/7g18/bg162/37g11/7g30/7g41/bfffbg16/33g13/3ff337ffffff7fff7fffffff",
  "affff6fffffeg17/7g18/afffeg35/eeeg208/eg40/ag36/eg10/bfffffbffffffeg10/bg11/aeg149/7ff",
  "7ff7g24/effeffffffff7f7ff6efffffef77ffeg23/effffeff76feff77f7g30/effffeg11/eg24/bffeg1",
  "1/effbfffbg58/eg24/bfffff76g11/6g45/3g23/7g12/effffb77g21/3g12/3g289/"]

/-- Packed bitset 91 in the quad geo8r08neg x certificate. -/
noncomputable def certificateQuadGeo8R08NegXMask91 : Nat := sunMask% [
  "g161/7g14/7777g12/7f7ff7efffffef7fff6g20/7f7ffffffff776fff7ff7ff7f7g15/7f7g314/afffffb",
  "g35/affbg26/bg29/eg22/7fff3g434/6g11/7g41/bg11/7g23/eg13/7g195/3g50/2g22/7ffffffag16/7",
  "g189/bfff7g42/3g29/bg16/7g18/b3g25/3fffffffffbg35/bfbbfffff3f6g22/7g21/3bffeg10/7bff3g",
  "19/7f7g23/7ff7g14/7ff7bfffff3fffff777g21/bfffffffff7fffff7g41/7fff77fffbfffffbfbg21/bg",
  "24/7g30/7g28/7g13/7g20/bg42/7fag26/effag15/7fbg14/7g11/3ffbg56/bffbfffffbg50/eg23/bffb",
  "g10/bg11/bg35/bfffffbffff7g25/eg15/7g18/bg159/efffffffff7fffff7g30/7ffffffeg11/6g19/7f",
  "7eg47/77g10/af7g22/77g268/bfffffbg35/bffbg26/bg20/bfffffbg14/bffbffffffffbg153/7fffff7",
  "g36/7f7ff7feffff6f7fffeeg21/7ffffffff7fffff7ff7ff7g46/ag41/affbg26/bg32/efffffffbg12/b",
  "ffbg14/3fff7g45/3fffeg17/7f7f7g10/effff377fffffffeffeg10/7fffffffff3ff3g289/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R08NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R08NegXMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R08NegXMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R08NegXMask3
private noncomputable def m3 : Nat := certificateQuadGeo8R08NegXMask4
private noncomputable def m4 : Nat := certificateQuadGeo8R08NegXMask5
private noncomputable def m5 : Nat := certificateQuadGeo8R08NegXMask6
private noncomputable def m6 : Nat := certificateQuadGeo8R08NegXMask7
private noncomputable def m7 : Nat := certificateQuadGeo8R08NegXMask8
private noncomputable def m7c0 : Nat := certificateQuadGeo8R08NegXMask9
private noncomputable def m8 : Nat := certificateQuadGeo8R08NegXMask10
private noncomputable def m9 : Nat := certificateQuadGeo8R08NegXMask11
private noncomputable def m10 : Nat := certificateQuadGeo8R08NegXMask12
private noncomputable def m11 : Nat := certificateQuadGeo8R08NegXMask13
private noncomputable def m12 : Nat := certificateQuadGeo8R08NegXMask14
private noncomputable def m13 : Nat := certificateQuadGeo8R08NegXMask15
private noncomputable def m14 : Nat := certificateQuadGeo8R08NegXMask16
private noncomputable def m15 : Nat := certificateQuadGeo8R08NegXMask17
private noncomputable def m16 : Nat := certificateQuadGeo8R08NegXMask18
private noncomputable def m17 : Nat := certificateQuadGeo8R08NegXMask19
private noncomputable def m18 : Nat := certificateQuadGeo8R08NegXMask20
private noncomputable def m19 : Nat := certificateQuadGeo8R08NegXMask21
private noncomputable def m20 : Nat := certificateQuadGeo8R08NegXMask22
private noncomputable def m21 : Nat := certificateQuadGeo8R08NegXMask23
private noncomputable def m22 : Nat := certificateQuadGeo8R08NegXMask24
private noncomputable def m22c0 : Nat := certificateQuadGeo8R08NegXMask25
private noncomputable def m23 : Nat := certificateQuadGeo8R08NegXMask26
private noncomputable def m24 : Nat := certificateQuadGeo8R08NegXMask27
private noncomputable def m25 : Nat := certificateQuadGeo8R08NegXMask28
private noncomputable def m26 : Nat := certificateQuadGeo8R08NegXMask29
private noncomputable def m27 : Nat := certificateQuadGeo8R08NegXMask30
private noncomputable def m28 : Nat := certificateQuadGeo8R08NegXMask31
private noncomputable def m29 : Nat := certificateQuadGeo8R08NegXMask32
private noncomputable def m30 : Nat := certificateQuadGeo8R08NegXMask33
private noncomputable def m31 : Nat := certificateQuadGeo8R08NegXMask34
private noncomputable def m32 : Nat := certificateQuadGeo8R08NegXMask35
private noncomputable def m33 : Nat := certificateQuadGeo8R08NegXMask36
private noncomputable def m34 : Nat := certificateQuadGeo8R08NegXMask37
private noncomputable def m35 : Nat := certificateQuadGeo8R08NegXMask38
private noncomputable def m36 : Nat := certificateQuadGeo8R08NegXMask39
private noncomputable def m37 : Nat := certificateQuadGeo8R08NegXMask40
private noncomputable def m38 : Nat := certificateQuadGeo8R08NegXMask41
private noncomputable def m39 : Nat := certificateQuadGeo8R08NegXMask42
private noncomputable def m40 : Nat := certificateQuadGeo8R08NegXMask43
private noncomputable def m41 : Nat := certificateQuadGeo8R08NegXMask44
private noncomputable def m42 : Nat := certificateQuadGeo8R08NegXMask45
private noncomputable def m43 : Nat := certificateQuadGeo8R08NegXMask46
private noncomputable def m43c0 : Nat := certificateQuadGeo8R08NegXMask47
private noncomputable def m44 : Nat := certificateQuadGeo8R08NegXMask48
private noncomputable def m45 : Nat := certificateQuadGeo8R08NegXMask49
private noncomputable def m46 : Nat := certificateQuadGeo8R08NegXMask50
private noncomputable def m47 : Nat := certificateQuadGeo8R08NegXMask51
private noncomputable def m48 : Nat := certificateQuadGeo8R08NegXMask52
private noncomputable def m49 : Nat := certificateQuadGeo8R08NegXMask53
private noncomputable def m50 : Nat := certificateQuadGeo8R08NegXMask54
private noncomputable def m51 : Nat := certificateQuadGeo8R08NegXMask55
private noncomputable def m52 : Nat := certificateQuadGeo8R08NegXMask56
private noncomputable def m53 : Nat := certificateQuadGeo8R08NegXMask57
private noncomputable def m54 : Nat := certificateQuadGeo8R08NegXMask58
private noncomputable def m55 : Nat := certificateQuadGeo8R08NegXMask59
private noncomputable def m56 : Nat := certificateQuadGeo8R08NegXMask60
private noncomputable def m57 : Nat := certificateQuadGeo8R08NegXMask61
private noncomputable def m58 : Nat := certificateQuadGeo8R08NegXMask62
private noncomputable def m59 : Nat := certificateQuadGeo8R08NegXMask63
private noncomputable def m60 : Nat := certificateQuadGeo8R08NegXMask64
private noncomputable def m61 : Nat := certificateQuadGeo8R08NegXMask65
private noncomputable def m62 : Nat := certificateQuadGeo8R08NegXMask66
private noncomputable def m63 : Nat := certificateQuadGeo8R08NegXMask67
private noncomputable def m64 : Nat := certificateQuadGeo8R08NegXMask68
private noncomputable def m64c0 : Nat := certificateQuadGeo8R08NegXMask69
private noncomputable def m64c450 : Nat := certificateQuadGeo8R08NegXMask70
private noncomputable def m65 : Nat := certificateQuadGeo8R08NegXMask71
private noncomputable def m66 : Nat := certificateQuadGeo8R08NegXMask72
private noncomputable def m67 : Nat := certificateQuadGeo8R08NegXMask73
private noncomputable def m68 : Nat := certificateQuadGeo8R08NegXMask74
private noncomputable def m69 : Nat := certificateQuadGeo8R08NegXMask75
private noncomputable def m70 : Nat := certificateQuadGeo8R08NegXMask76
private noncomputable def m71 : Nat := certificateQuadGeo8R08NegXMask77
private noncomputable def m72 : Nat := certificateQuadGeo8R08NegXMask78
private noncomputable def m73 : Nat := certificateQuadGeo8R08NegXMask79
private noncomputable def m74 : Nat := certificateQuadGeo8R08NegXMask80
private noncomputable def m75 : Nat := certificateQuadGeo8R08NegXMask81
private noncomputable def m75c0 : Nat := certificateQuadGeo8R08NegXMask82
private noncomputable def m76 : Nat := certificateQuadGeo8R08NegXMask83
private noncomputable def m77 : Nat := certificateQuadGeo8R08NegXMask84
private noncomputable def m78 : Nat := certificateQuadGeo8R08NegXMask85
private noncomputable def m79 : Nat := certificateQuadGeo8R08NegXMask86
private noncomputable def m80 : Nat := certificateQuadGeo8R08NegXMask87
private noncomputable def m81 : Nat := certificateQuadGeo8R08NegXMask88
private noncomputable def m82 : Nat := certificateQuadGeo8R08NegXMask89
private noncomputable def m83 : Nat := certificateQuadGeo8R08NegXMask90
private noncomputable def m84 : Nat := certificateQuadGeo8R08NegXMask91

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [56, 37534, 93908, 9993, 37538, 26696, 69650, 111820, 199405, 10037, 179, 10058, 266328, 10092,
    285431, 180161, 121, 69364, 10163, 129137, 196414, 496, 100795, 45214, 199387, 10405, 10117,
    10359, 298996, 79154, 10380, 69896, 10300, 10485, 103073, 94097, 10313, 10252, 10416, 10464,
    112126, 66334, 10281, 249569, 123154, 129159, 10560, 53596, 95099, 10666, 103230, 10678,
    277847, 10755, 53662, 109313, 10630, 10790, 333713, 1500, 11072, 10694, 11222, 281592, 27890,
    10730, 95447, 236135, 12000, 52900, 34801, 755, 11000, 11066, 11030, 11045, 142807, 10920,
    11020, 115927, 44683, 1415, 11434, 10953, 11253, 280365, 49655, 80168, 150689, 198321, 282184,
    11692, 1791, 11196, 266519, 39457, 79864, 11462, 104526, 70887, 11158, 1593, 95329, 1631,
    150850, 299117, 61741, 64910, 48916, 111858, 11107, 79890, 189221, 11452, 161330, 36033,
    11101, 11859, 255575, 139937, 294017, 34891, 294039, 180324, 299019, 12261, 11324, 210903,
    10970, 163730, 11820, 64081, 54053, 12282, 158205, 377860, 61698, 70331, 27854, 49464, 290011,
    11782, 49473, 11801, 11962, 104535, 11536, 310701, 11946, 368546, 49873, 101537, 40530,
    189501, 70718, 12088, 39156, 300271, 175789, 11670, 70797, 320580, 994, 12233, 11849, 11984,
    12307, 43038, 13638, 13685, 28839, 12917, 344056, 101185, 54433, 12473, 54575, 54582, 12575,
    244293, 149927, 355291, 200865, 2504, 12378, 12415, 67356, 12810, 13679, 13708, 12874, 54859,
    2697, 12908, 127428, 50455, 72923, 3944, 13866, 185791, 211090, 169677, 2819, 350434, 13052,
    13066, 13100, 151462, 14933, 14088, 50081, 13164, 40686, 13251, 13292, 12490, 13317, 12518,
    13388, 130260, 138747, 1861, 13433, 268494, 13529, 3794, 241202, 81767, 12741, 130151, 46776,
    139377, 12773, 81117, 14761, 71613, 2636, 35522, 14819, 294203, 12931, 201016, 103646, 13898,
    127774, 13004, 209121, 4005, 2837, 13025, 2206, 14026, 14108, 16441, 329627, 13228, 272660,
    17776, 317607, 72100, 292477, 129495, 81563, 14287, 12604, 14288, 405704, 29915, 164503,
    128889, 340974, 14403, 36478, 15140, 131803, 15163, 15205, 16764, 16911, 15328, 43223, 15430,
    15510, 36584, 309236, 14666, 16086, 210785, 16106, 4987, 17690, 16268, 16329, 16351, 31960,
    68804, 14713, 2373, 13466, 255543, 286941, 13577, 49741, 179383, 13820, 243643, 13984, 233688,
    46190, 14915, 54175, 250157, 254520, 322504, 208267, 17804, 375268, 16476, 131643, 16486,
    15087, 116884, 16543, 46920, 16678, 40849, 16716, 96866, 185977, 286688, 55815, 130788,
    116977, 15276, 4367, 270210, 15327, 137391, 282193, 4447, 137405, 16949, 15391, 159372,
    339895, 16969, 241377, 212360, 152566, 17113, 48305, 220426, 152616, 193803, 15644, 322354,
    131154, 344065, 14560, 17251, 14591, 144285, 98199, 222676, 15855, 17315, 17369, 147838,
    15932, 15994, 261826, 16051, 278238, 228428, 54704, 17567, 16169, 18140, 17571, 194334, 14691,
    46228, 302580, 17721, 17737, 65784, 16355, 5203, 116600, 64805, 54798, 13541, 71905, 130498,
    304100, 17846, 16517, 16550, 170308, 153227, 5372, 364427, 131844, 4148, 242382, 279659,
    16771, 16790, 3195, 105547, 117697, 16810, 5439, 15311, 50190, 250369, 16927, 16933, 30119,
    72577, 295028, 56404, 15481, 181057, 14556, 46555, 17126, 131067, 3374, 55931, 56043, 17229,
    15651, 15712, 18042, 17247, 131188, 15795, 361633, 15872, 17299, 54678, 190274, 171037, 17402,
    18102, 206087, 137556, 132632, 209691]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [208551, 153522, 17516, 4943, 17536, 47147, 161620, 346811, 17669, 13498, 17824, 153159, 341111,
    355316, 212274, 218007, 73422, 96891, 198708, 17980, 16822, 15360, 194226, 143533, 15702,
    152811, 56068, 18074, 18086, 327321, 186438, 304973, 18117, 109063, 16184, 17605, 348747,
    379877, 18261, 288386, 18300, 18316, 421304, 18362, 18383, 18384, 177525, 144728, 196756,
    18421, 118232, 18441, 86161, 352118, 354195, 341323, 18611, 305227, 213185, 237452, 18752,
    18864, 98690, 313280, 355474, 5952, 18943, 391201, 56866, 247298, 19039, 230452, 19072, 19103,
    19113, 56925, 243218, 19125, 19144, 262866, 295649, 254738, 251230, 253837, 402267, 237550,
    133656, 19738, 19748, 124029, 369179, 407070, 303358, 354815, 400178, 259822, 133701, 19945,
    358075, 20010, 20031, 263239, 381832, 240014, 20072, 218984, 20093, 428160, 20112, 20128,
    331563, 309617, 20147, 228478, 319741, 20179, 271045, 259305, 221717, 20236, 427539, 333917,
    20330, 6709, 6726, 365867, 224233, 392290, 313528, 323348, 332244, 20384, 20444, 20451, 6833,
    102557, 309698, 20501, 20518, 20630, 20691, 20704, 98932, 162457, 20751, 20822, 432388, 20876,
    303389, 74865, 390893, 318166, 362866, 7022, 309794, 394669, 344909, 341773, 191729, 301000,
    255362, 275044, 114290, 389059, 253239, 183056, 352709, 245290, 398859, 21004, 311527, 315349,
    419485, 323838, 21120, 21193, 21215, 267422, 183281, 21299, 338642, 67846, 21338, 21347,
    397504, 88530, 253329, 301086, 372289, 271831, 21401, 364631, 7545, 21424, 21462, 346375,
    172660, 168980, 433180, 7615, 176384, 252052, 21606, 214529, 21740, 385140, 58579, 21801,
    21834, 58694, 385620, 21878, 21897, 166564, 21942, 21952, 177690, 248463, 22067, 22083,
    389517, 325111, 22103, 119915, 291438, 328193, 203177, 343178, 203201, 165199, 125386, 323991,
    22271, 89367, 424656, 296871, 296898, 8001, 352909, 173224, 231755, 278450, 215039, 389634,
    59265, 328306, 155050, 22492, 403422, 275884, 22531, 22566, 22588, 245758, 173384, 428951,
    356786, 242587, 219384, 22688, 120343, 215114, 22730, 380731, 366103, 428468, 22778, 22806,
    22819, 215268, 220710, 120571, 311902, 129600, 22896, 22924, 264362, 8427, 22956, 329812,
    276018, 23077, 184216, 23215, 23217, 90505, 23269, 23290, 240612, 90541, 23306, 59643, 59652,
    320363, 23392, 353185, 163306, 276187, 162688, 23446, 348550, 414007, 345464, 347579, 23574,
    69569, 337556, 174095, 108203, 9146, 370166, 380891, 23689, 23706, 381457, 368994, 23833,
    177815, 23874, 246277, 225384, 23984, 291275, 409224, 91180, 400283, 24047, 106641, 24083,
    193181, 349758, 24144, 424129, 165463, 307633, 156457, 47761, 324492, 9503, 24207, 24213,
    24245, 400759, 91442, 232459, 24271, 24293, 372377, 121573, 24346, 24361, 232491, 24410,
    404578, 42055, 24476, 410548, 24549, 156609, 77419, 265163, 297848, 24652, 24659, 391399,
    285218, 24735, 24773, 134251, 162824, 342599, 24928, 24972, 77972, 353480, 279713, 371464,
    25054, 25066, 25094, 25177, 25206, 252373, 374488, 134753, 216782, 25264, 60756, 66102, 69322,
    360268, 242694, 285888, 216795, 25350, 25366, 157014, 416163, 386261, 25450, 25462, 25541,
    157057, 157073, 25552, 409746, 25583, 322151, 25596, 249422, 157106, 432427, 66151, 25600,
    185422, 277408, 25740, 185441, 25760, 333482, 25811, 25836, 370526, 168285, 414657, 25868,
    25913, 298513, 239222, 402362, 25989, 405039, 26063, 61239, 239269, 135701, 26064, 394163,
    282075, 350786, 242807, 433193, 26182, 61343, 226306, 205137, 246972, 61353, 399566, 26234]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [26294, 235618, 106926, 26367, 359758, 254629, 429929, 220067, 407574, 26371, 26426, 26438,
    329585, 226409, 423496, 26448, 26479, 26506, 26517, 26537, 26570, 429698, 416267, 93874]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-2, 1, 1) (0, 1,
  1) c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-2, 1, 1) (0, 1, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat :=
  [7, 103005, 195201, 127250, 43565, 34378, 26649, 10013, 34502, 26682, 34326, 34387, 38787, 96,
    217460, 45186, 34485, 34751, 34630, 101051, 129, 34646, 44727, 301758, 34677, 26809, 129692,
    26895, 123084, 27036, 26896, 38937, 10076, 79169, 226449, 34533, 27783, 10443, 34476, 38863,
    27283, 38867, 34945, 38959, 39279, 272235, 277819, 27125, 27299, 34587, 35809, 27180, 193367,
    34844, 180236, 34987, 216, 34915, 49312, 35866, 104493, 34623, 186580, 1714, 61633, 277832,
    79449, 27942, 27820, 157959, 39184, 189109, 150798, 1365, 114828, 39068, 210878, 37811, 39525,
    1089, 101592, 61786, 44792, 376018, 319300, 52830, 11910, 932, 199624, 94120, 70162, 320564,
    1151, 53748, 39867, 28423, 293964, 249960, 40569, 54010, 163714, 150650, 824, 71720, 35894,
    168449, 293892, 12064, 45259, 217774, 49685, 37734, 136322, 95003, 39382, 28533, 35082, 28218,
    158034, 39407, 52879, 49635, 1470, 28141, 161361, 49998, 333730, 29477, 284814, 185888, 35503,
    197592, 2727, 185760, 48283, 54376, 315722, 128801, 14492, 64663, 35023, 28486, 39130, 112519,
    34848, 35234, 95217, 1761, 1437, 63287, 52880, 12038, 39658, 28281, 27953, 220453, 130279,
    382686, 46728, 36117, 169882, 36156, 69416, 28610, 169900, 84375, 28895, 36268, 66432, 2759,
    54392, 311495, 46828, 169702, 158545, 67395, 104905, 255638, 50522, 189165, 29707, 235015,
    302337, 83464, 418605, 41065, 229716, 4667, 31465, 261655, 40355, 15602, 14630, 140957, 47075,
    64403, 115181, 30681, 103179, 30691, 35910, 28106, 39545, 28709, 46139, 40586, 39889, 351025,
    250134, 40592, 29353, 13509, 217748, 38186, 2532, 130438, 250055, 2608, 101170, 240748, 40011,
    55641, 40041, 35347, 151175, 110097, 83284, 220551, 40234, 84627, 311587, 136840, 195431,
    159323, 18005, 73601, 41004, 41039, 317803, 273443, 43243, 30060, 190411, 117800, 346769,
    31356, 244105, 41114, 250494, 4792, 83691, 17197, 170086, 36643, 153363, 310268, 40393, 31600,
    31632, 66859, 178363, 46600, 51107, 290833, 416302, 132657, 31829, 158845, 39834, 51194,
    31884, 127672, 386177, 74039, 74065, 248079, 354968, 166478, 112875, 322699, 315806, 41449,
    47225, 400982, 400418, 407004, 145259, 19053, 295592, 244771, 148824, 207118, 358091, 393876,
    20204, 242548, 36986, 41632, 197307, 316617, 6994, 183075, 159772, 245301, 418814, 414177,
    58092, 382004, 207319, 330069, 341880, 275585, 421141, 187909, 421755, 33286, 418205, 324026,
    386821, 385382, 411505, 51593, 44983, 354542, 283795, 401460, 353006, 155366, 341999, 364861,
    184145, 353073, 45684, 393218, 280626, 68014, 289392, 365294, 68058, 33724, 333205, 9511,
    265012, 165925, 42044, 403631, 265073, 9745, 77320, 395485]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, 3, 3) (0, 1, 1) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat :=
  [48139, 43541, 26656, 42560, 34527, 43573, 302, 43706, 9952, 43584, 175719, 104401, 106983,
    94367, 43718, 44741, 80306, 161300, 42934, 43791, 26997, 38883, 139342, 169474, 5300, 107169,
    150317, 97322, 115885, 46035, 260728, 42682, 125538, 35881, 44048, 29465, 65044, 378434,
    290103, 43631, 259173, 29258, 43913, 44032, 28326, 28245, 208205, 40554, 71044, 170102,
    169808, 126968, 200041, 42998, 45471, 13768, 44128, 35541, 44165, 164070, 343390, 201682,
    360477, 293671, 181471, 17028, 41146, 44908, 320685, 113521, 43333, 44358, 158892, 378926,
    87289, 118759, 125444, 6755, 133972, 44428, 230962, 415419, 379085, 253256, 315888, 21555,
    336175, 339932, 413906, 109121, 204104, 248477, 166732]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 7, 7) (0, 1, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [267828, 26656, 42560, 34527, 42934, 111560, 42538, 80306, 34446, 37755, 128503, 27318, 259173,
    97322, 28266, 108311, 35541, 43046, 106983, 46035, 42588, 27398, 35881, 12058, 29401, 343390,
    65044, 378434, 56128, 38902, 70663, 158397, 49602, 28245, 95538, 107277, 3781, 46144, 126968,
    30800, 13768, 211546, 43071, 360477, 50748, 162271, 105017, 43194, 46465, 31493, 17028, 5596,
    31619, 132343, 290103, 295417, 213320, 263281, 153736, 253256, 367710, 251902, 32901, 315892,
    21555, 336175, 413906, 109121, 8828, 289431]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 5, 5) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [45155, 111293, 43541, 26656, 333, 43573, 42560, 302, 9952, 42934, 260269, 52586, 144, 42588,
    104401, 106983, 43718, 45366, 45301, 80306, 34446, 26997, 38883, 97322, 94829, 37713, 107169,
    71044, 45349, 45285, 150490, 164070, 45594, 46035, 43631, 259173, 70663, 29258, 158397, 43686,
    158902, 112551, 208205, 12058, 169808, 200041, 147362, 112985, 13768, 158331, 68440, 343390,
    201682, 50748, 250342, 273395, 170355, 105017, 43194, 17028, 315038, 31619, 132343, 36728,
    290103, 171043, 320685, 51171, 30458, 109974, 43333, 158892, 418714, 182569, 87289, 118761,
    219091, 253256, 251902, 315888, 413906, 211294, 397097, 386324, 33639, 248477, 370314, 166732]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 7, 5) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [48139, 42560, 34527, 302, 42538, 166779, 43706, 139844, 44703, 26787, 157832, 80306, 27739,
    175719, 42512, 44608, 94367, 44741, 64685, 169474, 97322, 5300, 71044, 104466, 35443, 42934,
    44639, 150317, 44048, 28266, 27157, 260728, 42682, 259173, 27398, 125538, 35881, 289953,
    29465, 35541, 378434, 56128, 30458, 38902, 1269, 38105, 28245, 40554, 107277, 169808, 126968,
    200041, 38167, 42998, 104870, 54403, 343390, 43071, 287793, 360477, 46465, 181471, 31493,
    44908, 290103, 30470, 113521, 43333, 295417, 378926, 87289, 423038, 6755, 133972, 176193,
    44947, 379085, 372869, 251902, 315892, 21555, 336175, 339932, 420092, 318519, 109121, 184169,
    342146, 45014, 204104]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 5, 7) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7c0 : List Nat :=
  [267828, 111293, 100609, 26656, 93972, 96, 26682, 129692, 111560, 94212, 27055, 518, 26896,
    42588, 234, 267986, 79169, 63090, 26956, 284593, 26895, 26822, 216, 487, 150258, 107768,
    45186, 27036, 39279, 34446, 34587, 66375, 27180, 107091, 27299, 61585, 161796, 27283, 27157,
    44727, 272235, 27318, 106975, 10076, 26755, 478, 163054, 27483, 27615, 53493, 37755, 27920,
    235401, 27791, 27386, 186580, 46000, 27820, 27014, 27125, 69001, 115543, 27722, 28319, 45298,
    104493, 351559, 27807, 27980, 27221, 136322, 150474, 27462, 64562, 28175, 1818, 63627, 289953,
    241192, 108311, 28090, 28218, 28245, 53807, 28266, 1221, 125203, 27692, 45240, 95393, 28698,
    28723, 49998, 27967, 70663, 27942, 49602, 63682, 112311, 28550, 28419, 30691, 53786, 158397,
    28521, 28533, 37885, 29274, 1693, 1801, 28285, 28438, 39173, 28486, 28053, 29258, 1257,
    107057, 1306, 54067, 80414, 28560, 95538, 12058, 129847, 107277, 117364, 29370, 29401, 170659,
    29418, 253947, 71720, 54376, 71838, 189165, 30998, 254930, 209168, 222264, 31033, 113158,
    84627, 97889, 351917, 139106, 97962, 98014, 105522, 65166, 31317, 30016, 3215, 30079, 115127,
    1269, 199243, 28326, 28110, 70722, 29308, 63214, 147252, 29353, 127020, 211620, 140117, 28757,
    266705, 270072, 29477, 379819, 69418, 72817, 377566, 166979, 28618, 189287, 54396, 29721,
    128801, 54499, 162071, 304289, 72184, 304692, 137059, 131677, 29973, 270145, 83390, 311587,
    195431, 346057, 140741, 83464, 212000, 40297, 159323, 40961, 73627, 262109, 367352, 29996,
    29029, 190411, 46465, 117012, 368311, 267073, 67276, 51010, 4613, 31493, 273457, 3290, 30188,
    45566, 109879, 153329, 309036, 188559, 218125, 132343, 312926, 164401, 56128, 294955, 267158,
    392918, 112519, 1473, 1151, 136615, 48949, 68398, 28742, 46728, 333730, 38167, 1900, 1927,
    30800, 149150, 280887, 96279, 243972, 228088, 54832, 197592, 1992, 346717, 13776, 161441,
    127778, 29699, 29820, 116018, 29836, 54556, 152176, 242297, 158644, 31013, 54956, 223633,
    223655, 125829, 239647, 73159, 360511, 74342, 152232, 31109, 104964, 84439, 280464, 44877,
    270114, 261595, 31196, 43141, 180887, 278084, 50694, 45328, 356840, 31246, 138786, 54995,
    72475, 50915, 162254, 43243, 230046, 31328, 31356, 41084, 4483, 31413, 72612, 143429, 31478,
    55212, 187200, 244339, 209295, 54656, 28639, 3412, 193816, 29088, 113412, 31600, 31619, 31632,
    206730, 31695, 312226, 187528, 288137, 84020, 294692, 123860, 65268, 111691, 239931, 56176,
    404897, 212109, 30406, 31804, 30428, 201408, 31829, 354667, 171440, 315746, 32125, 295417,
    133190, 383599, 182174, 69478, 213312, 380366, 331836, 19053, 274288, 19203, 360306, 141264,
    57350, 133818, 207118, 57522, 32390, 374836, 214362, 405947, 7226, 58092, 345000, 286326,
    417531, 32837, 251860, 32873, 32901, 188830, 37090, 397755, 21475, 210084, 88706, 315892,
    355992, 21555, 202809, 32986, 58611, 51414, 386766, 33013, 366008, 231603, 323965, 418343,
    22198, 154784, 192253, 430312, 192265, 341880, 341901, 364861, 411117, 392607, 33434, 33450,
    59702, 33468, 23477, 289392, 169031, 9097, 432457, 33551, 9200, 307422, 289611, 349671,
    387218, 378004, 63900, 33724, 51826, 279498, 351793, 51856, 375118, 406674, 134365, 91927,
    421360, 225819, 156891, 373687, 78119, 134745, 358964, 326286, 33811, 33855, 204471, 42381,
    33875, 78407, 175123, 324748, 33920, 366740, 385336, 366768, 383384, 426567, 48035, 34022,
    265867, 34038]
private theorem eq7c0 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, 1, 1) (0, 1, 1) c7c0
  = m7c0 := by decide +kernel
private noncomputable def c7c450 : List Nat := [162965,34102]
private theorem eq7c450 : m7c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, 1, 1) (0, 1, 1)
  c7c450 = m7 := by decide +kernel
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, 1, 1) (0, 1, 1) (c7c0
  ++ c7c450) = m7 := (fastChain eq7c0 eq7c450)
private noncomputable def c8 : List Nat :=
  [7, 103005, 43565, 34348, 127250, 34326, 34502, 34378, 34677, 34527, 333, 10443, 226449, 217460,
    34387, 34485, 34476, 34959, 34630, 34751, 46035, 34915, 80306, 34646, 277819, 34816, 249960,
    34981, 160764, 301758, 101051, 157832, 35866, 293964, 11910, 210878, 37811, 189109, 79922,
    61633, 49685, 129, 37734, 150798, 39407, 101592, 28675, 80235, 161361, 54010, 163714, 185888,
    46841, 273395, 223394, 131962, 15602, 106983, 35894, 34848, 168449, 35219, 35234, 1437,
    108378, 39867, 12064, 130279, 3781, 13509, 36117, 36156, 36220, 250055, 35503, 169900, 13744,
    185760, 46818, 54403, 67395, 43071, 287793, 50748, 41065, 346769, 64224, 35743, 4792, 153363,
    178363, 51107, 14630, 102273, 187837, 311723, 47225, 145259, 244696, 352669, 183075, 414177,
    119623, 256863, 192007, 283519, 207319, 293003, 109121, 353073, 51684, 8828, 280626, 386324,
    343905, 33662, 24008]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 3, 3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [37513, 34348, 66319, 70, 94360, 157868, 37594, 52568, 69331, 27184, 144, 34941, 79011, 280311,
    37621, 79604, 293835, 43608, 37677, 115437, 45829, 301758, 34630, 69707, 10102, 169429, 10219,
    52620, 272003, 10898, 48866, 157832, 34960, 34987, 66928, 42969, 10031, 139844, 158234, 53919,
    282356, 222546, 128503, 205479, 42651, 1766, 63279, 199746, 11535, 129917, 140051, 857, 11872,
    81860, 280289, 35894, 35910, 3696, 158216, 44663, 279598, 270036, 1433, 28675, 1830, 115809,
    67007, 193458, 79648, 39859, 311099, 61628, 54010, 931, 223156, 13660, 151080, 38246, 66449,
    35641, 169793, 31401, 197671, 84872, 38051, 218069, 143509, 167589, 344085, 104422, 35881,
    1609, 158041, 150825, 1206, 38124, 1704, 54021, 28141, 208995, 189970, 36123, 2486, 357341,
    159002, 243588, 280439, 104870, 159055, 186387, 55628, 185760, 206469, 211540, 29651, 247165,
    2181, 43071, 2944, 242173, 287793, 55680, 272833, 50588, 244006, 272510, 82506, 325779,
    159263, 50748, 96814, 40237, 65436, 4176, 195882, 255422, 218313, 144035, 209617, 3216, 55141,
    311198, 200551, 143475, 313015, 301993, 209325, 309224, 105766, 30312, 56100, 343458, 102273,
    210811, 261452, 236962, 394284, 380151, 368926, 132941, 273924, 133036, 239951, 5984, 317918,
    320830, 56947, 288814, 202454, 57503, 57514, 352668, 172375, 7106, 58138, 75350, 371195,
    395221, 407188, 119623, 384937, 58684, 433208, 172900, 415442, 296802, 280626, 9196, 9257,
    134066, 421230, 408203, 389318, 216398, 91841, 134274, 91858, 412952, 277046, 342695, 403067,
    232712, 420197, 292070, 316000, 395662, 326415, 68172]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 1, 1) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [37513, 127250, 34349, 34378, 34502, 34677, 226449, 198423, 64482, 193332, 333, 10443, 52568,
    44587, 37667, 69331, 157887, 144, 34476, 94360, 160764, 34485, 34630, 221359, 37621, 34941,
    272003, 10898, 80304, 43608, 10102, 48866, 301758, 128503, 43858, 277832, 281614, 45366,
    34987, 101051, 52620, 42838, 79922, 39407, 28185, 1020, 61633, 188239, 931, 66928, 34566,
    37811, 158234, 1609, 80235, 199201, 369107, 11910, 106983, 37734, 35894, 49571, 291518, 28675,
    1206, 311099, 208995, 36123, 185888, 250055, 158331, 96558, 273395, 294815, 229716, 84870,
    15602, 344085, 343458, 102273, 104422, 158216, 69449, 42651, 1089, 158041, 35219, 95217,
    150825, 115809, 79648, 12064, 28141, 293964, 94829, 163714, 382686, 189966, 189970, 142846,
    190006, 142920, 158438, 151397, 280439, 206436, 159055, 169702, 116333, 50522, 287793, 63240,
    220803, 301796, 50588, 36367, 151376, 82506, 83056, 46888, 36463, 262343, 143895, 159263,
    50748, 97979, 4218, 73601, 218313, 41065, 209617, 346769, 197671, 64211, 163233, 35743,
    162293, 143475, 69066, 209325, 36728, 309224, 105766, 14630, 170547, 236962, 187837, 433228,
    425010, 273924, 365681, 352668, 404370, 407188, 119623, 423252, 384937, 58684, 207420, 297217,
    8828, 280626, 9257, 386324, 360134, 134066, 389318, 42102, 91858, 316000, 326415, 431650,
    68172, 359079]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [37513, 127250, 34348, 34326, 70, 34378, 34387, 226449, 166779, 34527, 53427, 37677, 198423,
    266343, 37594, 10435, 242103, 94120, 34476, 34485, 34751, 44587, 160764, 10219, 37647, 37621,
    115437, 43608, 34915, 37860, 301758, 34646, 229271, 45829, 10537, 34981, 249960, 39596, 10031,
    157832, 270733, 37811, 53919, 268055, 53708, 106983, 150798, 3696, 279598, 270036, 1433,
    108378, 1206, 1704, 857, 11872, 931, 108818, 130279, 185888, 223156, 81241, 81860, 38246,
    46841, 2944, 136842, 38051, 218069, 288247, 35910, 53845, 38105, 28337, 35234, 158141, 38124,
    11535, 54010, 193915, 189970, 2486, 36156, 13744, 38239, 151080, 104870, 206469, 101170,
    211540, 2815, 46818, 247165, 54403, 67395, 43071, 242173, 287793, 67008, 82323, 66449, 272833,
    159140, 355361, 272510, 268587, 82506, 273355, 143256, 83284, 96814, 65452, 117800, 30080,
    55141, 31401, 167217, 4792, 300656, 15600, 85234, 14630, 187837, 325258, 317851, 425010,
    137897, 47225, 5984, 67647, 56947, 320871, 352354, 288814, 352668, 414177, 326385, 21048,
    417435, 253653, 283519, 407751, 415442, 343577, 109121, 8830, 156193, 380077, 216398, 42110,
    420197, 292070, 60773, 391103, 146657, 252565, 301484]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [267828, 111293, 100609, 26656, 9952, 127250, 43565, 34326, 34378, 34502, 96, 34677, 333, 42611,
    94212, 160735, 27055, 52568, 43718, 26896, 34485, 34646, 79169, 45186, 101051, 64482, 34587,
    144, 27036, 34630, 107091, 10443, 34959, 106983, 44587, 160764, 39279, 161796, 34446, 107169,
    272235, 94120, 42588, 27283, 44725, 10076, 26755, 46035, 27318, 27180, 106975, 147182, 70136,
    301758, 10835, 27920, 163054, 80304, 39119, 34987, 37713, 235401, 148663, 45285, 28285,
    199201, 243529, 266343, 281614, 45366, 150061, 61633, 293964, 27014, 27791, 27615, 193445,
    37755, 34816, 79922, 28709, 369107, 312832, 109378, 242273, 107023, 69001, 35023, 70663,
    34848, 49612, 1229, 376018, 94829, 11381, 27125, 128503, 43858, 49365, 30691, 35866, 28218,
    1470, 1803, 12064, 28141, 28423, 63627, 114828, 199624, 236165, 27386, 37811, 277832, 39407,
    80235, 12038, 49312, 28053, 49571, 45240, 1089, 28106, 49722, 11910, 49685, 343390, 37734,
    1365, 69449, 199243, 28657, 35219, 35234, 163714, 189966, 29401, 333730, 29477, 36133, 185888,
    50026, 346731, 71720, 54376, 164115, 31033, 160950, 151376, 304289, 72184, 50617, 84627,
    273395, 97889, 73601, 229716, 50944, 67276, 273457, 51117, 95217, 1449, 49635, 112551, 293892,
    28560, 95538, 28438, 170102, 382686, 29353, 46728, 170659, 266705, 267707, 250055, 28610,
    169900, 197592, 206436, 223234, 217774, 43046, 158331, 48283, 67395, 115030, 189165, 236546,
    211867, 63240, 96558, 73060, 36367, 31047, 130046, 140651, 83464, 159323, 311179, 43243,
    30060, 41076, 105676, 4667, 41114, 250494, 113331, 193816, 15602, 36643, 153363, 310268,
    36728, 14630, 350386, 170547, 123860, 30444, 187837, 29258, 35910, 112519, 158397, 28533,
    1437, 63287, 28675, 35130, 163896, 53748, 39867, 39173, 188279, 13509, 236421, 242396, 190006,
    379819, 71529, 151397, 228088, 112985, 117400, 348652, 84375, 177274, 50522, 128801, 301796,
    96519, 43119, 181272, 50565, 280791, 143092, 14231, 50588, 49808, 29859, 54956, 35664, 259263,
    161553, 50640, 302337, 45328, 50748, 96791, 46956, 40278, 18005, 162252, 144035, 41065,
    186008, 43194, 316550, 3215, 84840, 181688, 31413, 368311, 280494, 4613, 17028, 35743, 126292,
    295053, 45566, 5596, 218392, 158807, 151935, 17181, 17207, 190452, 162339, 344085, 31619,
    132343, 361432, 102273, 132441, 416302, 132480, 294692, 396493, 367240, 288423, 32125, 190960,
    258558, 341352, 41449, 295417, 400418, 237491, 69478, 213312, 19053, 244764, 145782, 423038,
    344800, 260118, 6994, 154038, 197992, 429442, 45635, 348408, 119623, 256863, 318313, 32901,
    192007, 315892, 207319, 21555, 413906, 275420, 183578, 51461, 172933, 341880, 341901, 89227,
    421141, 399814, 51642, 411117, 45692, 393218, 8897, 33468, 289392, 289431, 350607, 33551,
    51754, 215781, 386324, 51791, 334141, 387558, 51824, 42110, 51856, 169100, 379322, 330240,
    284328, 219859, 52124, 326415, 404740, 64305, 324748, 431650, 52195, 396576, 429056, 111784,
    157128, 421003, 37365, 175222, 160532, 52373, 52390]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [7, 65, 103005, 52537, 34349, 199197, 48222, 195201, 38787, 34387, 66917, 45155, 129, 38959,
    42560, 34915, 34751, 216, 277819, 39184, 104493, 27820, 52620, 34476, 52778, 45301, 260269,
    38867, 27299, 38883, 1714, 35161, 315722, 164070, 45349, 97322, 39525, 27942, 1761, 161361,
    69418, 126991, 180026, 137288, 189109, 158902, 150972, 52880, 39545, 49998, 54010, 150490,
    124953, 147362, 35321, 161868, 55641, 169702, 362056, 262363, 53103, 170355, 53107, 273443,
    151734, 30079, 163241, 83691, 17197, 51102, 171043, 30420, 64403, 196821, 400791, 409660,
    182569, 365294, 68058, 333205]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 7, 3) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [48222, 52537, 34349, 93972, 284593, 66917, 45155, 48830, 26956, 107768, 26822, 111560, 199430,
    234, 52793, 129692, 272003, 45349, 52620, 221359, 27980, 27820, 267986, 34476, 42838, 53493,
    10898, 35161, 478, 487, 161361, 108311, 164070, 27483, 104422, 112502, 1304, 28185, 12058,
    27953, 114889, 129847, 29418, 147362, 2023, 53001, 180026, 159140, 29836, 54556, 83390,
    218313, 294815, 53107, 158218, 27942, 158234, 29274, 158902, 1693, 208181, 158431, 49998,
    40592, 211620, 124953, 28757, 29448, 160830, 14003, 287793, 152159, 162071, 40710, 244020,
    261595, 123715, 29973, 311587, 253928, 190411, 30079, 201285, 365507, 127128, 163233, 162293,
    109879, 17197, 218125, 209325, 15816, 199932, 30428, 244174, 423099, 313219, 365681, 399718,
    374836, 102613, 404370, 355992, 159857, 207420, 275448, 165162, 296787, 348121, 155768,
    203873, 203956, 389318, 388754, 33811, 375208, 33928, 37354, 162965, 34102]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 5, 1) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [65, 93930, 48222, 52537, 199197, 34349, 93972, 195201, 216, 26822, 48830, 66917, 45155, 260269,
    38821, 26649, 272003, 52793, 234, 52620, 114955, 39184, 45301, 208685, 266491, 43609, 129,
    267986, 42838, 45349, 487, 147422, 35161, 52716, 39992, 164070, 254328, 12177, 112502, 97322,
    1761, 52877, 39545, 161361, 27953, 114889, 70395, 108818, 147362, 229678, 262363, 170355,
    53107, 151734, 52677, 269892, 158902, 150972, 49616, 70621, 1693, 151046, 158431, 150490,
    28757, 161868, 55641, 14003, 287793, 162071, 136689, 159140, 29848, 244020, 35689, 362056,
    218313, 181460, 163241, 84936, 36603, 46528, 162293, 17197, 51102, 171043, 125436, 30428,
    317060, 310531, 423099, 400791, 365681, 426622, 102613, 404370, 275448, 192326, 107653,
    114535, 347531, 316660, 203873, 203956, 161151, 53299, 122173, 403914, 156935, 258038, 430959,
    33920, 162965]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 7, 1) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [7, 103005, 93972, 26682, 195201, 34387, 26895, 111560, 217460, 129, 34527, 129692, 26822,
    277819, 104493, 27820, 34751, 216, 34915, 39184, 267986, 34476, 52778, 39525, 108311, 27299,
    210878, 161361, 54010, 315722, 487, 28486, 39382, 1761, 12058, 49998, 69418, 126991, 104905,
    255638, 180026, 218313, 377896, 109879, 189109, 28326, 27942, 158902, 28266, 27953, 211620,
    38167, 36117, 124953, 36156, 35503, 1992, 46828, 169702, 362056, 83390, 261629, 15250, 53107,
    30079, 46465, 244105, 31493, 162293, 17197, 40393, 312226, 47075, 267158, 244174, 31829,
    263281, 207118, 374836, 245301, 364861, 114535, 33662]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 5, 3) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [7, 103005, 26656, 127250, 43565, 34348, 34378, 34326, 10013, 166779, 34387, 26682, 34527,
    27055, 34485, 42538, 129, 34751, 242103, 301758, 26809, 129692, 44727, 34646, 26895, 10031,
    272235, 26787, 34476, 226449, 518, 111560, 10435, 175719, 34959, 42682, 157832, 27157, 107091,
    27299, 216, 34591, 34915, 193367, 35823, 27398, 39279, 277819, 157959, 53493, 186580, 139844,
    630, 28266, 104493, 42588, 34623, 115543, 80306, 27820, 44703, 900, 282330, 1470, 857, 369016,
    249960, 34981, 27462, 44587, 64685, 28550, 104466, 268064, 35443, 45786, 37811, 64591, 136322,
    150798, 35082, 53807, 289953, 168449, 63287, 101592, 54067, 1151, 52879, 28419, 45983, 46341,
    35541, 37734, 35866, 38105, 28218, 158034, 35234, 29274, 52880, 61786, 28245, 1714, 54010,
    46284, 185888, 243734, 46841, 189165, 53944, 35881, 35910, 95217, 1437, 161361, 49998, 333730,
    38167, 1927, 13744, 104870, 36268, 240748, 40009, 54396, 198520, 67395, 229716, 30458, 53971,
    112519, 79697, 1269, 28326, 27942, 28657, 28110, 108378, 222178, 68398, 27953, 130279, 5322,
    217748, 46730, 38186, 194008, 64984, 140075, 36156, 69416, 284814, 36220, 294311, 54403,
    29707, 83464, 377896, 46465, 31356, 197649, 72627, 261655, 44908, 151884, 109879, 55257,
    31632, 212627, 14630, 187528, 56128, 47075, 62436, 48673, 30470, 35894, 46693, 38124, 39621,
    95538, 45988, 824, 107277, 193922, 3781, 127020, 126968, 311442, 299199, 46293, 180577,
    379819, 96279, 101170, 82056, 55641, 46828, 384893, 62224, 43071, 287793, 273355, 140651,
    220516, 131677, 115065, 244038, 83284, 220547, 185965, 83390, 311587, 136842, 85675, 39795,
    73601, 105522, 164265, 41064, 29029, 273443, 179544, 346769, 170888, 41084, 267878, 194215,
    64224, 118116, 4792, 168646, 295053, 45566, 300656, 46997, 247139, 290833, 140957, 294955,
    31728, 55431, 239931, 244174, 30436, 132657, 325258, 31829, 56220, 281086, 178810, 31884,
    260098, 113521, 127672, 63676, 74039, 55539, 74065, 132740, 5244, 68827, 322699, 295417,
    47225, 113861, 244618, 133818, 138099, 202574, 220596, 6755, 133972, 383824, 341587, 176193,
    41632, 417421, 332338, 338380, 405884, 224572, 374836, 352669, 119335, 159772, 429446, 405965,
    58092, 326385, 21048, 253653, 47450, 251902, 32901, 283519, 414791, 315892, 355992, 21555,
    336175, 330069, 58554, 386766, 231603, 415442, 374343, 154784, 430312, 293003, 187909, 192387,
    385382, 259328, 343577, 109121, 47590, 364861, 411117, 184145, 353073, 59702, 47626, 169031,
    215781, 395635, 343905, 63900, 24008, 193166, 394322, 364050, 165949, 77320]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [48111, 48137, 48473, 195201, 48217, 96, 61563, 45186, 34677, 26649, 34533, 79169, 26896, 27036,
    38902, 43706, 38959, 44639, 189109, 376018, 247837, 10076, 38867, 210878, 114828, 63220,
    34502, 38937, 64663, 61632, 293964, 932, 220453, 196458, 2814, 64184, 199368, 95003, 45240,
    39382, 28533, 34848, 1089, 39407, 35107, 71044, 53919, 199624, 29353, 200041, 2532, 140237,
    66432, 247165, 169702, 128801, 55736, 48637, 65452, 43242, 96048, 111691, 50389, 378926,
    400982, 400418, 407004, 145259, 87289]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 3, 7) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [48111, 70, 48137, 93972, 48217, 48170, 96, 45186, 79240, 37677, 53427, 27036, 79169, 45298,
    286011, 27180, 64151, 53708, 27836, 10076, 27221, 267986, 234, 62106, 37573, 64562, 53845,
    1214, 39321, 2486, 26997, 1257, 45240, 37885, 63682, 48949, 1704, 12038, 53919, 293964, 798,
    37930, 176845, 189970, 220788, 247165, 2958, 55736, 48637, 65043, 65436, 65452, 30079, 31401,
    159407, 51010, 241021, 111691, 288247, 350939, 137897, 182174, 246107, 349671, 373243, 265012]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 1, 5) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [267828, 195201, 107768, 34677, 45186, 26896, 34630, 96, 42934, 34502, 38937, 106983, 79169,
    26649, 27036, 38902, 123084, 1221, 189109, 27791, 210878, 37755, 34848, 49602, 28709, 10076,
    27318, 27180, 28090, 1089, 180236, 39382, 39407, 1704, 12058, 1801, 114828, 293964, 27676,
    29401, 140117, 35503, 13768, 49685, 223394, 38051, 15602, 350386, 64663, 95003, 39130, 199243,
    28533, 28675, 12038, 53919, 220453, 29353, 211620, 36117, 30800, 140237, 29493, 250055,
    197592, 66432, 104905, 128801, 40234, 124737, 43243, 30079, 153363, 132343, 178363, 51107,
    111691, 400982, 407004, 145259, 19053, 36986, 183075, 414177, 263813, 251946, 192265, 289392,
    9250]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 3, 5) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [48111, 70, 48137, 93933, 48217, 48170, 26822, 48821, 26649, 208123, 48809, 64485, 53427, 44639,
    374, 259169, 27036, 38902, 43706, 79240, 64151, 63991, 932, 27180, 112053, 55593, 123084,
    38937, 43791, 35107, 1214, 2814, 79143, 210878, 161416, 53845, 1089, 49906, 48949, 1704,
    12058, 53919, 220788, 247165, 64184, 28975, 346178, 55736, 40234, 48637, 65043, 65452, 165996,
    151720, 317709, 49001, 241021, 5220, 350939, 8549, 107669, 246106, 373243]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 1, 7) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [32, 285607, 266317, 37513, 57, 70, 96, 260654, 144, 172, 301758, 107768, 179, 121, 284593, 134,
    27014, 107022, 10219, 196414, 78913, 252734, 342, 94212, 10102, 496, 128488, 234, 34446, 271,
    66375, 396, 129742, 293, 314, 27316, 27791, 79154, 43675, 374, 66928, 44573, 157864, 49287,
    441, 464, 495, 112126, 69707, 518, 403, 64531, 94439, 463, 630, 650, 687, 27386, 575, 579,
    193437, 311410, 69359, 49438, 303109, 150381, 176823, 45837, 280311, 136274, 37763, 700, 709,
    249569, 115565, 308862, 595, 205479, 115437, 617, 229271, 10898, 39412, 303860, 11859, 867,
    177928, 48845, 28290, 109419, 80205, 949, 220132, 28148, 299955, 78891, 857, 11207, 266571,
    917, 931, 189501, 107072, 46019, 29298, 1221, 1334, 1020, 158232, 260836, 1172, 1158, 300254,
    319301, 1593, 1641, 1791, 39867, 97313, 96110, 1385, 1395, 1766, 1449, 1151, 1818, 268477,
    150609, 39886, 1481, 269892, 63279, 199746, 5311, 1324, 299069, 299117, 61789, 115809, 284667,
    49873, 2297, 299086, 11438, 1214, 1466, 40557, 294017, 35912, 1563, 254487, 193501, 1306,
    1433, 1830, 1801, 1257, 1500, 161330, 1685, 3740, 1353, 3696, 1578, 1609, 1631, 80603, 1715,
    129917, 1941, 261506, 2837, 359710, 1269, 217921, 2390, 1875, 63338, 206248, 148767, 2524,
    3811, 140234, 357341, 243588, 310180, 197592, 2616, 81860, 2636, 2009, 2719, 223576, 2746,
    211540, 2780, 2815, 2819, 2102, 164077, 13090, 329645, 291538, 2944, 229479, 3002, 14914,
    272786, 50545, 3020, 233725, 235492, 170737, 117569, 281676, 131748, 405410, 97853, 131825,
    65436, 179496, 4293, 63214, 282407, 36104, 147451, 1925, 2508, 247106, 236478, 3827, 179358,
    13665, 327188, 282625, 2656, 186382, 3930, 151099, 72930, 197278, 2021, 158535, 104887, 2857,
    400364, 2988, 4074, 28975, 4111, 209527, 54895, 266747, 254511, 167359, 181291, 236626,
    159157, 73155, 130260, 54597, 116457, 272510, 29915, 243809, 31126, 223351, 152287, 196619,
    299269, 113137, 153184, 105463, 40237, 3081, 4140, 44260, 137257, 281687, 3140, 15224, 3157,
    392845, 4176, 4195, 5411, 294577, 3189, 130931, 3215, 3216, 4483, 31361, 110184, 15441,
    250392, 3290, 364433, 153329, 3520, 321452, 55282, 5615, 3539, 3578, 62001, 30516, 131460,
    3651, 2275, 1753, 1861, 3759, 2329, 2373, 188279, 13499, 220788, 196589, 353863, 2640, 357790,
    167047, 3999, 2090, 2118, 40034, 116333, 13052, 158545, 381623, 239809, 4037, 217958, 304034,
    167316, 38328, 67189, 14202, 136493, 29805, 373566, 110039, 136726, 130451, 50588, 46098,
    49808, 268190, 130524, 158700, 71475, 40159, 226618, 170779, 229876, 50640, 162127, 236772,
    393645, 233740, 44884, 131721, 378848, 268652, 117638, 317108, 137175, 164555, 43175, 40243,
    4148, 4163, 65466, 4262, 212040, 46952, 109595, 367352, 29998, 222276, 48650, 343425, 239883,
    282193, 4447, 117800, 125912, 229566, 197671, 53121, 15481, 113291, 4591, 309115, 4675, 45549,
    5562, 4790, 200551, 5596, 4841, 3412, 153352, 3445, 3466, 62356, 4895, 15795, 4944, 181615,
    161030, 16184, 4986, 5082, 30557, 141049, 3642, 5628, 101517, 364114, 5638, 228113, 179134,
    5164, 3676, 3781, 268503, 282503, 5334, 143060, 223268, 12473, 211558, 136579, 163433, 109799,
    212241, 143271, 217862, 72414, 163457, 364427, 3061, 102180, 98014, 5439, 305032, 4378, 14454]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [4406, 31266, 4428, 149960, 151748, 105579, 181460, 4504, 115127, 5477, 267063, 4527, 5504,
    4613, 4650, 4693, 67521, 195332, 4825, 38446, 168657, 267095, 66600, 162338, 229828, 309213,
    4915, 51198, 5013, 228068, 200759, 261494, 50398, 5190, 152087, 16363, 5244, 5653, 168685,
    56258, 396425, 250758, 394238, 389773, 147905, 410000, 367396, 387581, 329674, 18255, 118193,
    113641, 362282, 149461, 222431, 177505, 288386, 18290, 380151, 171387, 18325, 392204, 137801,
    362395, 390395, 352118, 133052, 239951, 171506, 190888, 367448, 5690, 5699, 258558, 392613,
    18638, 5731, 5749, 5765, 362576, 197862, 410064, 244552, 5843, 404129, 145160, 255048, 5945,
    5984, 6000, 6060, 56925, 425778, 209839, 145347, 6217, 6262, 413465, 6277, 86856, 258620,
    196271, 6342, 202036, 218872, 316280, 267332, 295746, 6506, 202162, 344604, 389826, 393789,
    428157, 424275, 195579, 6643, 263542, 179969, 283345, 341597, 176193, 119046, 408579, 234297,
    411004, 235041, 87905, 411905, 392140, 214277, 219170, 323507, 368472, 6924, 374808, 6940,
    6988, 7033, 316321, 154033, 224713, 191752, 7093, 7149, 7178, 427300, 385176, 7226, 7242,
    404370, 7258, 271176, 58132, 21004, 7273, 7290, 176335, 391496, 263799, 399803, 7408, 7449,
    7467, 407188, 245455, 119623, 172619, 306375, 231320, 424068, 385521, 283460, 251944, 7676,
    7686, 408966, 7722, 390024, 58561, 414802, 7781, 7801, 7823, 21821, 21858, 33050, 192174,
    390052, 380113, 7978, 8003, 338942, 394761, 214973, 278450, 8034, 356775, 59223, 8051, 8076,
    8083, 59265, 33389, 420721, 8138, 173310, 235848, 8240, 8256, 8362, 8374, 347272, 219367,
    76120, 423296, 99329, 89880, 89892, 361276, 238001, 231929, 354544, 227454, 426203, 168760,
    328550, 186235, 332946, 240103, 120625, 114510, 128228, 264356, 8454, 8502, 8515, 301156,
    8565, 8582, 8593, 8624, 348317, 8691, 8719, 8757, 90541, 8783, 8810, 59678, 8876, 345424,
    121019, 8901, 8934, 382287, 412580, 155768, 188990, 215637, 47658, 8992, 23574, 69573, 232068,
    174078, 302064, 9070, 9072, 9097, 414471, 9146, 428135, 9196, 9200, 9225, 9238, 9257, 420762,
    291144, 215888, 9503, 9510, 395441, 174507, 9548, 314302, 99924, 195182, 121588, 286520,
    361179, 9817, 9833, 333289, 9891, 210486, 9930, 379987, 398559, 234615, 421230, 24652, 420312,
    301277, 91841, 297901, 51877, 353440, 390133, 342590, 259120, 330703, 241978, 24959, 156891,
    265319, 377479, 342695, 92205, 174970, 292028, 228854, 42259, 372125, 134620, 350010, 25054,
    394065, 42321, 284340, 25167, 324653, 403107, 350018, 375160, 52072, 399426, 219873, 52105,
    240277, 135983, 93620, 233405, 226338, 63051, 308729, 302881, 388935, 387106, 353717, 277775,
    138702, 26477, 124402, 139285, 424760, 335402, 428503, 429706, 128457, 157649, 330174]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [26656, 93908, 111293, 34502, 37548, 69650, 26682, 93972, 9997, 42580, 161796, 10076, 226458,
    39279, 108351, 63090, 42683, 160759, 26997, 26956, 125533, 37621, 10058, 26822, 52620, 68313,
    272129, 108740, 26811, 26936, 69688, 45214, 267986, 79169, 150258, 69896, 27180, 10355,
    327118, 11801, 373538, 240714, 45812, 27615, 53658, 267950, 330151, 48492, 10692, 160737,
    39578, 976, 49675, 217577, 37594, 128503, 63627, 289953, 43608, 28486, 95329, 279598, 158253,
    198157, 241190, 43832, 129847, 38999, 35890, 1411, 11030, 12058, 300271, 28053, 150850, 29285,
    112311, 95393, 39617, 104422, 368546, 199243, 28521, 70875, 46246, 136615, 67007, 125203,
    11678, 107057, 40530, 53845, 44683, 28090, 158041, 29274, 53803, 28698, 127393, 28723, 302517,
    163998, 35522, 28839, 223188, 209490, 29721, 209168, 291365, 302165, 40863, 310495, 236986,
    31840, 67312, 11158, 37885, 63682, 151020, 70722, 208181, 44815, 12090, 357768, 38165, 195385,
    239757, 195286, 379819, 3891, 38217, 312053, 151279, 206350, 300321, 285694, 280410, 55641,
    46841, 14026, 13106, 29756, 287793, 211865, 272819, 205750, 12490, 200384, 130553, 179479,
    117659, 176127, 16662, 16678, 319476, 236683, 222941, 55813, 198619, 162202, 212000, 170351,
    65166, 218313, 209617, 30079, 15430, 140855, 130999, 312994, 348694, 31619, 30495, 18158,
    143653, 149368, 141070, 348715, 54053, 49899, 193458, 48949, 12064, 111858, 49657, 147252,
    189629, 116609, 189970, 46728, 2486, 253880, 189727, 3882, 301874, 3919, 29536, 52930, 346717,
    101320, 151080, 163930, 81991, 38246, 199854, 54869, 30915, 163165, 158592, 201188, 151510,
    40710, 29820, 13292, 206559, 80843, 13317, 31066, 200337, 72184, 167391, 82506, 31109, 405696,
    291023, 137059, 270114, 261595, 185940, 268347, 111913, 262011, 159263, 153231, 125843,
    211974, 195431, 262073, 56379, 73627, 344125, 29025, 31317, 230046, 190411, 16981, 67289,
    31478, 31493, 51026, 311470, 311198, 268691, 38051, 313015, 131154, 56076, 344087, 38457,
    206730, 312926, 67587, 211040, 56220, 137618, 40507, 193640, 105189, 5028, 53188, 153068,
    31923, 63519, 5183, 30652, 5273, 74236, 149404, 351973, 218575, 362262, 212959, 18316, 421304,
    132941, 18421, 194419, 433247, 118489, 223801, 408699, 118543, 18864, 182174, 206864, 213312,
    274189, 295571, 69498, 315263, 56947, 172375, 371691, 119352, 345000, 311527, 32739, 355041,
    195947, 286326, 88552, 357404, 220935, 67967, 58579, 32986, 154522, 58611, 69530, 336215,
    58684, 21834, 384958, 59075, 231731, 186171, 59146, 203301, 354491, 211305, 283775, 363217,
    329812, 364861, 329846, 176474, 355198, 248117, 51703, 358636, 289431, 411946, 430800, 177214,
    420739, 366379, 367181, 203765, 174272, 156222, 216121, 267559, 248149, 91563, 42055, 204379,
    174711, 228800, 265163, 51826, 91927, 290642, 253714, 240267, 146568, 428564, 93661, 429937,
    385060, 26506, 267629]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, -1, -1) (0, 1, 1)
  c23 = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [267828, 34348, 26698, 37534, 129692, 216, 285431, 94360, 157849, 139850, 34591, 27055, 10485,
    69331, 37600, 34987, 129159, 27125, 157948, 27807, 27157, 27186, 53482, 45850, 282356, 180161,
    48830, 53493, 28245, 34960, 39152, 26755, 10225, 103073, 45282, 64910, 79648, 28419, 70331,
    27299, 94489, 27894, 104535, 28326, 151006, 28266, 44784, 217565, 290011, 123123, 39173,
    56284, 74342, 162254, 137405, 241377, 206702, 45186, 129744, 12282, 30691, 29258, 158205,
    49571, 53786, 42651, 28218, 34891, 54067, 52880, 10953, 11253, 95538, 11535, 28285, 11101,
    12261, 54010, 107277, 193915, 80669, 67078, 159002, 14819, 13776, 201006, 55628, 160830,
    54380, 247165, 43071, 14108, 66449, 54575, 304289, 304692, 143754, 43141, 180887, 15163,
    195882, 50919, 294815, 206638, 153301, 381019, 55141, 31401, 67276, 55931, 233923, 36619,
    301993, 152811, 419226, 430605, 137897, 295417, 402133, 67776, 417531, 88528, 345076, 88575,
    335323, 21555, 339932, 384937, 21782, 51414, 88930, 414007, 337556, 336648, 297848, 134251,
    134274, 25151]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -1, -1) (0, 1, 1)
  c24 = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [267828, 34348, 205415, 48450, 94360, 199430, 157849, 10006, 9963, 199194, 255, 10485, 27055,
    37600, 63117, 63970, 129717, 282356, 10017, 27036, 220373, 317093, 27186, 53482, 27273, 10192,
    303757, 53493, 39014, 43693, 54067, 49635, 34974, 139914, 48830, 536, 27299, 72781, 163795,
    12161, 123123, 103047, 112138, 12133, 49571, 45282, 49612, 11057, 217555, 150491, 80669,
    211056, 187065, 12931, 261153, 220172, 13082, 209509, 38367, 316692, 222959, 74484, 261687,
    47013, 30691, 70942, 52807, 42651, 35219, 52880, 11490, 68518, 151006, 72852, 13776, 362084,
    56284, 54380, 48966, 200186, 105342, 223632, 239663, 140652, 196188, 226624, 137242, 136821,
    195882, 50919, 165995, 73610, 294801, 153301, 188503, 158744, 4470, 147499, 112818, 55141,
    31401, 322016, 260287, 206655, 147780, 66589, 72627, 36619, 301993, 132348, 144248, 270610,
    390368, 250866, 144766, 393706, 137897, 223808, 206903, 154062, 253190, 340689, 207347,
    339932, 88930, 238471, 203873, 168841, 25151]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -3, -3) (0, 1, 1)
  c25 = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [267828, 52537, 26698, 37534, 78802, 43584, 94360, 199430, 42838, 94457, 139850, 157849, 125490,
    27147, 199194, 34587, 34987, 180161, 27036, 27807, 94132, 69331, 10037, 10206, 45772, 10598,
    79217, 48830, 101051, 536, 27186, 39014, 34960, 217565, 139914, 303757, 64910, 199201, 322228,
    26755, 45186, 53493, 94489, 27890, 112138, 150825, 49635, 79648, 95538, 290011, 30760, 124952,
    80669, 211056, 193695, 220172, 13082, 316692, 47032, 147247, 61757, 12186, 30691, 49571,
    70942, 52807, 53786, 49612, 151006, 158281, 28285, 11093, 12261, 195369, 187065, 52963, 12931,
    362084, 166800, 160830, 14108, 304289, 152250, 178966, 153151, 43141, 180887, 50857, 50919,
    16771, 159322, 16790, 73569, 73610, 294815, 153301, 158746, 159426, 142421, 233923, 36618,
    301993, 189920, 270610, 244390, 390368, 250866, 295417, 309353, 182177, 213394, 21555, 207347,
    51414, 41922, 9027, 381413, 337556, 234458, 433250, 163677, 203873, 225741, 168841, 353439,
    225847, 25151, 238811, 299929]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -1, -3) (0, 1, 1)
  c26 = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [66869, 34348, 26698, 48450, 205415, 9963, 69720, 216, 285431, 27157, 27273, 37600, 10006, 255,
    10485, 37573, 104081, 34591, 27055, 26787, 293790, 44547, 10017, 129717, 70029, 282318, 53482,
    53493, 129987, 34705, 45772, 42519, 54067, 28419, 824, 10192, 103073, 27299, 112138, 115601,
    28245, 11057, 150491, 49144, 63183, 303757, 53606, 27894, 28326, 45282, 10953, 129873, 123123,
    39173, 148962, 188173, 67078, 147369, 30892, 243601, 162254, 15456, 66589, 261687, 132161,
    47013, 140553, 327085, 29258, 158205, 70942, 52807, 35920, 53786, 38105, 49612, 52880, 11494,
    68518, 11253, 44784, 284633, 228322, 187065, 81270, 67380, 12895, 56284, 55628, 48284, 54380,
    48966, 247165, 48349, 43071, 54467, 239663, 142308, 46441, 140652, 43141, 137129, 233759,
    50915, 73610, 206638, 153301, 188503, 147499, 31401, 67276, 147780, 72627, 36619, 206702,
    47032, 18040, 144248, 270610, 39838, 63806, 235515, 5113, 390368, 144766, 137897, 295417,
    341516, 86596, 318249, 315866, 306348, 21555, 207347, 339932, 384937, 21782, 278437, 8549,
    23161, 238471, 402978, 412442, 433267, 26254, 168380]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -3, -1) (0, 1, 1)
  c27 = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [267828, 93908, 9963, 38769, 26635, 10006, 69650, 205415, 34484, 69786, 9997, 139850, 34527,
    63094, 199194, 241176, 161796, 199449, 53404, 157948, 79169, 26907, 128503, 27055, 104081,
    69809, 78955, 94383, 45772, 49268, 79058, 129717, 48830, 69688, 129152, 373536, 27036, 61680,
    103047, 161311, 70116, 38884, 287326, 10192, 536, 94930, 139934, 369106, 357213, 217641,
    282356, 45988, 199658, 317093, 302157, 217577, 128601, 185743, 139914, 221050, 10117, 27483,
    63627, 217555, 361400, 369470, 129847, 112138, 104312, 166966, 11751, 255, 45812, 12139, 1411,
    96122, 36009, 29285, 80047, 312832, 11678, 151057, 140325, 208766, 261153, 71861, 209509,
    68488, 72781, 158015, 52807, 28233, 43693, 70875, 158253, 49612, 125766, 11057, 80235, 210951,
    67007, 193458, 28560, 70741, 205840, 52606, 36092, 206350, 163998, 12931, 96326, 62244,
    220533, 65072, 223391, 273154, 12186, 107057, 37885, 46246, 63682, 158281, 95393, 49723,
    12161, 49940, 68398, 68408, 415803, 38167, 239757, 239771, 294165, 269986, 200883, 55593,
    205721, 12741, 261126, 303929, 179296, 206325, 187065, 200131, 158476, 54307, 151080, 243643,
    54380, 316119, 209490, 209157, 14026, 116370, 167284, 54503, 211882, 36416, 116813, 375279,
    140652, 177064, 254950, 46898, 14402, 14417, 228355, 291365, 236817, 302165, 384838, 137242,
    236683, 143380, 222940, 212000, 198708, 164593, 46220, 253928, 137369, 4470, 73750, 73792,
    322016, 200444, 31493, 17028, 362168, 102212, 4879, 132161, 163248, 61757, 161497, 260923,
    70942, 49899, 12302, 158397, 44738, 139352, 70797, 35219, 163795, 28267, 311099, 127393,
    12064, 64947, 68550, 321272, 193929, 29352, 375261, 109646, 217648, 240484, 199837, 414027,
    211056, 81767, 270865, 38015, 194029, 158438, 43038, 200933, 35522, 29604, 310200, 13820,
    14844, 201016, 71720, 266965, 13928, 201651, 200186, 239793, 14058, 200300, 304267, 13223,
    158592, 315022, 200335, 38367, 209581, 322589, 223632, 316692, 143123, 109774, 200337, 140278,
    72156, 239663, 291023, 233878, 170237, 185940, 143894, 111913, 262011, 178981, 301900, 406974,
    143306, 50748, 226624, 195423, 143354, 280141, 96849, 198619, 262073, 111929, 162202, 139462,
    374605, 74484, 195883, 50919, 165995, 98045, 294801, 206005, 188503, 158744, 30003, 61945,
    43214, 273426, 377896, 147472, 15430, 31403, 64192, 72607, 200496, 137435, 304843, 83652,
    311198, 229610, 268689, 261687, 266812, 429394, 36618, 206678, 300696, 96967, 152726, 131154,
    167609, 431200, 362251, 18260, 390368, 352048, 390740, 144766, 132982, 86380, 256152, 142461,
    274058, 223762, 223801, 223808, 201776, 206864, 234039, 359375, 417736, 295571, 145281, 56947,
    20691, 381938, 413743, 422197, 400701, 196894, 415142, 253139, 57937, 344872, 172375, 321500,
    253190, 392229, 389059, 275067, 301046, 340689, 408142, 332467, 286326, 306353, 88590, 318313,
    248444, 220935, 207347, 426024, 88834, 263953, 369436, 197086, 198039, 235101, 332874, 90039,
    299746, 120702, 382205, 184141, 403497, 99607, 23269, 276238, 342245, 219484, 427199, 289571,
    221003, 433250, 203765, 321239, 432475, 328836, 203792, 203855, 156222, 270349, 168841,
    429243, 331528, 403694, 24839, 219732, 225894, 308039, 386272, 134720, 92470]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, -3, -3) (0, 1, 1)
  c28 = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [52537, 111293, 45156, 93933, 34502, 93972, 48450, 27147, 100707, 10058, 10017, 52620, 94360,
    53442, 63117, 26682, 34705, 69841, 123102, 10355, 26822, 53482, 150706, 34981, 150258, 42580,
    69896, 125606, 49635, 43854, 27186, 53493, 12251, 39300, 49571, 45282, 49970, 300271, 43832,
    222606, 199907, 179456, 319476, 37594, 279598, 70718, 198157, 151006, 70722, 208181, 12058,
    49675, 46730, 285694, 179450, 48966, 286179, 105342, 205750, 13317, 12510, 82506, 137059,
    236790, 153231, 211974, 136821, 166039, 209617, 310495, 170932, 209325, 144240, 206903,
    416450, 245281, 365342, 192513, 326128, 238134, 329846, 278536, 430800, 367173, 174786, 91927,
    301345, 432571]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -5, -5) (0, 1, 1)
  c29 = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [52537, 111293, 45156, 93933, 157747, 195210, 100707, 10017, 27147, 48450, 136215, 94360, 53442,
    100679, 69928, 34705, 34476, 123102, 53482, 125606, 34981, 266411, 298980, 70481, 268028,
    163746, 39300, 206237, 95420, 43854, 69896, 45913, 150706, 35958, 227852, 104451, 94311, 333,
    150258, 10620, 12251, 45282, 70722, 300271, 250120, 268055, 28618, 196461, 199907, 46446,
    72476, 37594, 28059, 147225, 208181, 49675, 30795, 312053, 285694, 71313, 337969, 127542,
    16405, 72062, 73048, 348667, 12484, 12510, 221384, 50759, 223362, 136821, 74421, 223414,
    236690, 16750, 310495, 301964, 152647, 218602, 406691, 239983, 69095, 423530, 206901, 416450,
    245281, 422897, 365969, 21560, 183464, 326128, 238134, 329846, 278536, 430800, 179991, 25080]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -7, -7) (0, 1, 1)
  c30 = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [52537, 111293, 93933, 34502, 157747, 100707, 27147, 94360, 10058, 63117, 52620, 100679, 26682,
    69928, 163746, 268028, 39014, 236171, 266411, 39119, 34981, 150505, 150258, 45913, 53493,
    28671, 49635, 70481, 69715, 27186, 30691, 35958, 300271, 199624, 333, 39300, 35890, 10958,
    34974, 49675, 222606, 201110, 199907, 319476, 218031, 37594, 49571, 198157, 80384, 151006,
    95420, 208181, 72804, 71156, 285694, 362084, 71313, 105342, 73048, 348667, 12484, 226845,
    128889, 178966, 16566, 198607, 211974, 50759, 320668, 223414, 236690, 166039, 229520, 209617,
    140455, 170932, 280531, 209325, 319393, 218602, 237233, 423530, 206903, 416450, 245281,
    422897, 183464, 349380, 326128, 257346, 329846, 278536, 429759, 353439, 301345, 25080]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -5, -7) (0, 1, 1)
  c31 = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [37525, 9981, 45156, 93933, 34348, 93972, 100679, 10017, 48450, 136215, 123102, 10355, 34705,
    26822, 293790, 34476, 69841, 150706, 34981, 268028, 53442, 69896, 43854, 10464, 45282, 227852,
    104451, 303845, 250120, 29651, 179456, 37594, 10620, 12251, 38105, 70950, 70722, 10958,
    268055, 123123, 179450, 48966, 164655, 129961, 147225, 63313, 1704, 208181, 64979, 179382,
    67356, 39943, 52930, 193566, 294434, 29647, 291340, 16405, 105342, 72062, 348667, 211974,
    50759, 16662, 136821, 74421, 310495, 140840, 55887, 152647, 31592, 144240, 239983, 69095,
    206901, 195947, 411870, 365969, 433289, 21560, 47462, 360792, 238134, 329842, 347996, 114563,
    179991, 367173, 301730, 25080, 433268]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -7, -5) (0, 1, 1)
  c32 = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [267828, 52537, 111293, 9963, 34502, 10006, 69650, 26682, 63090, 9997, 63117, 69786, 125490,
    27036, 10037, 27147, 45214, 63970, 199430, 45186, 199194, 34484, 10058, 26822, 150258, 139850,
    10076, 43608, 536, 303757, 94360, 161796, 78955, 111544, 128503, 157948, 37594, 129717, 45772,
    10192, 52620, 27186, 103047, 199624, 39014, 26956, 161475, 217641, 282356, 53493, 302157,
    63627, 34987, 11724, 49675, 129811, 150435, 317093, 139914, 129847, 221050, 217577, 79169,
    45812, 34974, 109469, 48830, 39300, 199203, 300271, 80047, 11751, 69688, 112138, 12133, 49571,
    150825, 12161, 11678, 107057, 1411, 28671, 28233, 70718, 158253, 11057, 80235, 198157, 64910,
    39617, 104422, 52807, 29274, 49635, 63682, 36001, 112551, 211568, 112588, 415803, 269986,
    195286, 200883, 322228, 255742, 236690, 68488, 30691, 158397, 139352, 37885, 35219, 46246,
    151020, 95393, 48949, 325694, 116609, 195369, 124952, 195385, 80669, 211056, 187065, 206350,
    52963, 72871, 193695, 96326, 81307, 54380, 316119, 247989, 220172, 209157, 13082, 201110,
    199907, 14026, 200284, 287793, 200300, 158640, 316692, 29945, 228355, 236817, 319476, 236683,
    143380, 222941, 320668, 139462, 198708, 193629, 142373, 151964, 368546, 70942, 49899, 61702,
    11158, 28521, 158041, 49612, 123211, 151006, 49723, 28698, 208181, 150918, 12064, 49657,
    189970, 46730, 35485, 2486, 12734, 130402, 38015, 43038, 72852, 222606, 163998, 285694,
    201608, 13780, 200992, 12931, 362084, 402519, 223604, 304267, 158592, 304284, 205750, 13317,
    223632, 200337, 72148, 36416, 116813, 82506, 111387, 97684, 152250, 261599, 140652, 128889,
    177064, 178966, 14402, 325783, 111913, 262011, 178981, 406974, 226624, 153231, 198607, 291365,
    125843, 302165, 211974, 223414, 198619, 162202, 212000, 163203, 50919, 73610, 73627, 294801,
    206011, 158746, 61945, 209617, 253928, 190411, 140840, 4470, 147499, 15430, 73792, 72572,
    31403, 5501, 130999, 170932, 31493, 17028, 159426, 35743, 229610, 280531, 268691, 266812,
    36618, 162004, 36666, 131154, 209325, 206730, 270610, 218575, 365536, 390368, 218602, 18316,
    421304, 393706, 237233, 393712, 256152, 335759, 223801, 223808, 182174, 182177, 206864, 69478,
    206903, 201879, 213394, 352319, 315263, 241456, 424019, 426055, 213513, 19381, 57089, 295779,
    141259, 6616, 172375, 371691, 390225, 422897, 418814, 220935, 207347, 7733, 88834, 88849,
    183464, 51414, 263953, 88930, 275415, 369436, 173482, 225277, 349380, 215326, 326128, 329846,
    176474, 418973, 238222, 403497, 173818, 51703, 9027, 264589, 176514, 433250, 203765, 23735,
    393620, 174272, 203873, 270349, 168841, 403694, 156688, 353439, 350706, 24867, 342638, 308039,
    386272, 175013, 25151, 134720, 425774, 216759, 92470]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, -1, -3) (0, 1, 1)
  c33 = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [93908, 37534, 43584, 93972, 42580, 42838, 26755, 199449, 104078, 267986, 27615, 266411, 193334,
    157849, 79217, 373538, 94457, 94489, 217565, 150255, 27293, 39279, 78802, 69331, 157887,
    10598, 79741, 29285, 112311, 11093, 321272, 3768, 337978, 209490, 151219, 105482, 310495,
    12186, 35894, 279598, 150850, 68540, 67007, 193458, 79648, 311099, 28285, 357768, 142920,
    302517, 49154, 261153, 108008, 166800, 46841, 164115, 31066, 304289, 116846, 43141, 143314,
    45534, 55815, 73569, 137395, 30079, 31413, 51020, 102212, 301993, 31619, 144268, 250866,
    118489, 309353, 213312, 295571, 248444, 21834, 370941, 364861, 192783, 177214, 301253, 51826,
    48751, 307964]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -1, -5) (0, 1, 1)
  c34 = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [157747, 26635, 34527, 69715, 241176, 53404, 69809, 199449, 69928, 26907, 193334, 163746,
    266411, 27055, 373536, 114843, 38884, 94489, 104312, 217565, 150505, 236171, 38769, 333,
    64612, 211477, 208771, 369470, 45988, 189440, 10958, 139920, 35958, 29285, 199599, 70481,
    68408, 55593, 71861, 209509, 211882, 105482, 142364, 223391, 163248, 255, 12186, 43693, 70875,
    210951, 67007, 193458, 28267, 321272, 69009, 72804, 71156, 158476, 151080, 261153, 167284,
    164115, 13223, 226845, 375279, 322751, 14417, 16566, 362125, 143306, 143314, 45534, 338135,
    362152, 304785, 166039, 165995, 43214, 229520, 137369, 322016, 51020, 261687, 102212, 96967,
    167609, 319393, 431200, 352048, 144766, 327496, 145054, 355472, 295571, 237505, 191112,
    145447, 63542, 245281, 210186, 183531, 198039, 278536, 343267, 177214, 25080]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -3, -7) (0, 1, 1)
  c35 = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [45155, 37534, 157747, 93972, 157733, 26635, 42580, 26755, 42838, 48222, 69809, 193334, 267986,
    104078, 157849, 27615, 94489, 104312, 69331, 39279, 38884, 189440, 64612, 211477, 208771,
    236171, 34349, 38769, 27293, 150298, 11253, 189478, 217565, 150505, 150255, 139920, 35894,
    35958, 112311, 68540, 11101, 111528, 369470, 70481, 13529, 209509, 211882, 105482, 181473,
    12186, 136936, 43693, 64894, 10958, 158431, 311099, 28285, 199599, 321272, 180792, 69009,
    142920, 72804, 233618, 108008, 164115, 13223, 375279, 149190, 143314, 45534, 16750, 51020,
    55935, 167609, 144268, 431200, 407841, 198877, 230249, 191112, 183012, 210153, 23175, 173999,
    192783, 423363, 279979]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -1, -7) (0, 1, 1)
  c36 = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [93908, 26635, 42580, 205415, 26755, 199449, 69809, 267986, 34527, 27055, 373536, 39279, 94489,
    104312, 38769, 38884, 128601, 217555, 208771, 45988, 157849, 139920, 96122, 369470, 255,
    279598, 29285, 112311, 68408, 55593, 337978, 209490, 209509, 261687, 12186, 35890, 43693,
    70875, 163795, 150850, 210951, 67007, 193458, 12058, 127393, 321272, 71156, 158478, 67136,
    151080, 261153, 13106, 105342, 13223, 31066, 375279, 137059, 14417, 16566, 362125, 143306,
    55813, 170351, 195883, 165995, 310495, 322016, 147780, 67289, 4575, 311198, 96967, 56007,
    431200, 352048, 144766, 407841, 118489, 355472, 295571, 197086, 198039, 248117, 342245,
    430800, 156222, 51826, 91927, 290642]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -3, -5) (0, 1, 1)
  c37 = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [267828, 93908, 45156, 9963, 34348, 37548, 48450, 10006, 93972, 42580, 9997, 37621, 63090,
    10017, 10355, 45772, 123102, 69809, 42519, 34527, 303757, 26936, 104081, 293790, 27055, 27273,
    109188, 26822, 69688, 129717, 69841, 49276, 34476, 43608, 70029, 69896, 10464, 34705, 63183,
    53482, 125606, 375985, 53658, 104527, 27208, 129961, 217641, 185743, 43854, 111298, 282318,
    37885, 28337, 34981, 37594, 10192, 37600, 112138, 38105, 80047, 217577, 126953, 267986, 27299,
    29285, 357213, 129873, 303845, 208769, 43832, 28053, 11057, 140325, 369106, 284645, 150491,
    123123, 284633, 255, 68490, 43693, 205838, 67007, 208766, 12058, 28723, 261153, 209509,
    128943, 12186, 158205, 72781, 52807, 45282, 49612, 52880, 63682, 198157, 193458, 48949, 12161,
    12088, 64979, 38217, 302517, 163998, 48966, 29651, 200186, 3032, 140652, 179456, 222959,
    268355, 12251, 199243, 44683, 115859, 279598, 163795, 46246, 129987, 95393, 70722, 1704,
    127393, 357768, 12630, 250174, 239757, 199837, 147369, 303929, 179382, 67356, 12813, 200131,
    81270, 14844, 402521, 48284, 54380, 29647, 247165, 209490, 300429, 36416, 140639, 185940,
    221379, 14417, 228355, 16566, 104985, 176127, 291365, 137242, 55813, 217883, 111929, 170351,
    374605, 310495, 4470, 31401, 170439, 200444, 66589, 55888, 132161, 312998, 47013, 206730,
    270610, 70942, 53845, 123211, 210951, 11490, 68518, 123224, 205840, 208181, 12064, 11072,
    52606, 68550, 29352, 217749, 189970, 199802, 46728, 38165, 325658, 280903, 52930, 187065,
    13744, 308956, 151080, 30892, 299425, 178846, 54503, 14131, 158592, 209556, 315022, 142248,
    209581, 13319, 200337, 140278, 140364, 239663, 72184, 142308, 72229, 82506, 189349, 291023,
    261595, 282535, 236790, 16558, 31244, 16623, 301896, 226624, 222916, 125843, 211974, 16662,
    180962, 143354, 136821, 319476, 198619, 262073, 162202, 50857, 165995, 153301, 188503, 377896,
    147499, 66844, 72572, 64192, 322016, 206655, 137435, 55887, 304843, 83652, 261687, 152647,
    132149, 36619, 270583, 315039, 206678, 152726, 144240, 17276, 177886, 421538, 218575, 390368,
    390740, 372558, 393706, 233993, 274058, 137897, 18864, 237469, 393560, 182174, 359375, 295571,
    335902, 86596, 86609, 317123, 56947, 427614, 422197, 274908, 196894, 432236, 344872, 58005,
    369836, 318249, 386746, 315866, 311527, 433071, 338586, 195947, 332467, 296560, 306348,
    286326, 263888, 220935, 207347, 58524, 385140, 21834, 198039, 173540, 404506, 215326, 90143,
    178617, 411547, 155427, 120702, 238134, 329812, 184141, 329842, 347996, 23161, 238471, 384859,
    179991, 176539, 432457, 367173, 419043, 432475, 203792, 207660, 156222, 301228, 429243,
    403694, 174786, 404681, 308039, 78100, 52046, 146541]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, -3, -1) (0, 1, 1)
  c38 = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [26656, 34502, 26698, 69650, 161796, 53419, 285431, 10485, 286011, 103073, 10076, 26956, 27157,
    53427, 157880, 69675, 327118, 26682, 27180, 34591, 53606, 10692, 136310, 125533, 79169, 10416,
    267950, 27894, 54067, 10953, 300271, 217555, 312053, 126106, 28090, 29274, 27525, 11253,
    80718, 379819, 359981, 166334, 268620, 136840, 130999, 104422, 28486, 40530, 28326, 1411,
    158041, 28245, 28419, 3882, 29536, 300321, 67380, 12895, 28839, 200171, 48298, 13106, 16405,
    405704, 268347, 137129, 262011, 117659, 302165, 143317, 16674, 124737, 206638, 67237, 30079,
    36723, 352048, 341424, 389795, 182862, 197280, 67967, 58611, 47462, 384958, 403482, 177214,
    358833, 48744, 134496]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -5, -1) (0, 1, 1)
  c39 = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [9981, 38769, 37525, 93933, 100679, 69650, 34484, 69675, 53419, 252748, 48830, 136215, 53404,
    282356, 157948, 94383, 79169, 157880, 53606, 287326, 70116, 136310, 53427, 1411, 104312,
    139914, 28545, 302157, 166966, 2187, 166334, 220533, 53442, 38884, 28486, 12124, 70950,
    125766, 80235, 63313, 227852, 250120, 42663, 36092, 272588, 179450, 161311, 128601, 10620,
    35219, 147225, 158253, 80674, 200883, 211056, 200935, 39943, 243637, 294434, 16405, 13223,
    72062, 200335, 322589, 375279, 152308, 340909, 143317, 65411, 236683, 164593, 73750, 130997,
    140480, 4879, 18260, 352048, 239983, 369416, 201776, 206864, 417736, 206901, 182862, 20691,
    381938, 281156, 172704, 21560, 58611, 245563, 47462, 291127, 192507, 403434, 235101, 165291,
    422703, 328836, 203855, 324517, 138252, 225894, 25089]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -7, -3) (0, 1, 1)
  c40 = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [38769, 111293, 34502, 93933, 69650, 34484, 26956, 161796, 100707, 26682, 150258, 79741, 282356,
    48830, 139914, 157948, 61680, 70116, 199194, 79169, 54067, 302157, 104312, 300271, 161311,
    128503, 63627, 217555, 49675, 38884, 28486, 368546, 1411, 29274, 158253, 80235, 151020,
    166966, 36092, 269986, 272588, 312053, 139462, 140840, 128601, 11670, 28521, 158041, 35219,
    125766, 195385, 80718, 200883, 211056, 300321, 285694, 223188, 12931, 243643, 159103, 199907,
    14026, 16405, 13223, 200335, 348619, 137059, 220533, 143306, 153231, 384838, 280141, 236683,
    31317, 130999, 4879, 352048, 223801, 206864, 340689, 384958, 411067, 235101, 203765, 328836,
    203855, 91927]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -5, -3) (0, 1, 1)
  c41 = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [26698, 37525, 93933, 48170, 34484, 285431, 252748, 10077, 27157, 53419, 103073, 53427, 69675,
    220373, 53606, 10416, 94311, 157880, 27180, 287326, 70116, 136310, 79741, 157822, 34591,
    282356, 161311, 10620, 28090, 10953, 250120, 38884, 10849, 128601, 38092, 12124, 49906, 70950,
    11253, 63313, 136351, 166966, 126106, 50719, 136840, 48575, 130997, 35219, 147225, 54067,
    27525, 195374, 269986, 200883, 29536, 39943, 294188, 243637, 294434, 400887, 360436, 180647,
    405704, 137059, 137129, 152308, 340909, 228279, 384838, 143317, 65411, 65091, 124737, 206638,
    15328, 67237, 30045, 113268, 4879, 352048, 239983, 98690, 389795, 182862, 119177, 364533,
    119353, 58611, 47462, 384958, 291127, 192507, 403434, 422703, 177214, 328836, 324517, 48744,
    134496, 121991]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -7, -1) (0, 1, 1)
  c42 = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [267828, 111293, 52537, 66319, 37534, 34349, 93972, 34502, 123, 26956, 94212, 10102, 52568,
    10037, 48830, 189, 34446, 199430, 26755, 26822, 10117, 248198, 104078, 144, 301758, 42580,
    293751, 27014, 267986, 52620, 42838, 94360, 39279, 129137, 45186, 464, 45786, 487, 272003,
    66334, 157849, 161796, 157868, 150287, 27293, 27316, 94342, 27783, 69331, 45214, 411, 101051,
    69919, 128503, 48866, 163054, 217495, 27807, 34809, 37755, 27722, 94489, 42715, 277847,
    205479, 45850, 10898, 221359, 109313, 235401, 10630, 254328, 310129, 53493, 10598, 136381,
    114955, 69359, 69001, 28457, 27386, 27615, 80304, 42971, 1020, 42736, 286075, 199201, 34960,
    27840, 27451, 11571, 114889, 199658, 39481, 10163, 66785, 11107, 857, 63627, 272372, 34987,
    189501, 39471, 158218, 1473, 96110, 177928, 199756, 1118, 79648, 12064, 271478, 64081, 70887,
    1555, 288045, 11101, 12133, 35910, 294039, 150850, 1449, 80235, 64910, 268477, 28285, 12261,
    1334, 128631, 45240, 158234, 112311, 11072, 1229, 54053, 49571, 158041, 2297, 36025, 104422,
    35894, 11678, 61698, 69449, 299117, 48949, 158397, 70718, 150825, 49602, 61741, 11253, 39867,
    39884, 28607, 1249, 136936, 29274, 1693, 12088, 30691, 28521, 42651, 158253, 136615, 71005,
    52900, 199730, 248870, 266705, 31066, 223633, 39617, 147252, 3759, 40586, 193914, 13477,
    112578, 180792, 195369, 13529, 46730, 200058, 30800, 142920, 130151, 379819, 375454, 13928,
    243995, 63362, 229452, 186695, 236546, 161925, 255742, 168523, 162071, 82380, 370658, 267037,
    13292, 50588, 49808, 38368, 209168, 12536, 31033, 160977, 4140, 83464, 50857, 186421, 131016,
    187200, 209274, 143509, 194293, 301993, 29088, 11158, 30760, 103416, 28738, 188279, 255543,
    80669, 38015, 189727, 158977, 255883, 327149, 346529, 29536, 13638, 320471, 52963, 35514,
    54115, 193695, 50455, 2023, 220483, 185777, 104698, 13910, 360427, 54376, 217804, 54175,
    13171, 248010, 40710, 254497, 279888, 50565, 30998, 254930, 143092, 13317, 130534, 95960,
    97684, 117498, 273367, 43141, 29973, 83349, 55761, 170063, 4148, 236683, 65131, 190124,
    242368, 97889, 279641, 50784, 222941, 261629, 179496, 159343, 218313, 31266, 30060, 190411,
    125925, 16949, 41084, 181460, 50987, 197671, 170979, 162293, 168657, 102212, 313015, 344085,
    31619, 15791, 312926, 98219, 181552, 102306, 210811, 201408, 187541, 70797, 311099, 46143,
    272053, 116609, 195385, 28757, 29448, 2458, 169871, 130402, 127719, 12382, 30822, 97480,
    228088, 179323, 159002, 243588, 197592, 201006, 50026, 44144, 161441, 177266, 96326, 163113,
    30873, 159055, 3948, 160830, 158331, 116297, 13984, 229479, 54433, 303165, 287793, 164115,
    4111, 151510, 17796, 206559, 304688, 262306, 164503, 261595, 31180, 294529, 393645, 36464,
    31246, 226904, 159263, 83330, 127310, 50748, 5372, 96891, 229083, 4180, 162271, 344125,
    144035, 130891, 55107, 36503, 200409, 270210, 3215, 151734, 201285, 159372, 31388, 170439,
    31413, 67276, 84870, 316931, 5504, 50997, 51010, 113331, 110232, 369582, 209295, 15584,
    268691, 152624, 176189, 4841, 193816, 162004, 375463, 30256, 273511, 268450, 162339, 4896,
    229828, 309224, 46590, 18086, 41205, 361432, 343458, 132441, 325069, 304936, 17402, 153465,
    261826, 84020, 331703, 132654, 30428, 236962, 301870, 130431, 116699, 271518, 346717, 13776,
    284688, 178015, 71905, 170778, 128889, 50640, 280811, 31196, 153151, 83237, 151680, 362125,
    299269, 365446, 170032, 211974, 56371, 40961]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [4343, 272913, 66802, 222276, 209617, 49836, 3216, 30079, 62319, 346769, 159376, 64211, 140855,
    65612, 250494, 51026, 341150, 36584, 158796, 3290, 28639, 284902, 142421, 3374, 158805,
    209325, 17247, 105766, 322638, 15867, 31679, 181528, 63769, 31681, 273690, 29152, 211167,
    416302, 404897, 30406, 413004, 317060, 113650, 212959, 18308, 421304, 352093, 18366, 132941,
    268740, 273924, 331774, 282829, 433247, 315746, 335721, 431339, 56569, 177537, 268839, 362503,
    373925, 223716, 133246, 362576, 316576, 341406, 295467, 379489, 230304, 362622, 182174, 56821,
    69478, 213312, 365681, 18998, 56866, 6060, 148080, 244660, 335425, 426622, 376199, 213394,
    19142, 355544, 251204, 295635, 133494, 194542, 32147, 410700, 407859, 142479, 295669, 415990,
    19354, 171772, 191120, 316280, 19381, 380045, 429013, 283108, 236079, 344604, 431588, 145731,
    148205, 32285, 124029, 326734, 331010, 429723, 32316, 133765, 213779, 381832, 425799, 240014,
    111750, 428160, 356928, 32390, 6924, 432266, 6988, 57834, 405909, 274973, 376465, 102613,
    57974, 154018, 394661, 7067, 191705, 288992, 344919, 424345, 371695, 224782, 404363, 289048,
    219257, 404370, 197992, 385537, 346950, 289076, 88706, 395255, 346983, 245519, 21555, 387519,
    316417, 423252, 384937, 32997, 408989, 51414, 210171, 336215, 7823, 366008, 207420, 172881,
    202988, 224806, 404409, 214602, 319746, 415695, 58754, 51461, 275462, 356077, 58785, 22087,
    58928, 231687, 264089, 165162, 296787, 341901, 165199, 125386, 367829, 425354, 76120, 328443,
    173459, 332825, 173482, 416601, 432523, 376730, 301106, 155280, 361276, 391870, 414321,
    225277, 363308, 411096, 90071, 326128, 22924, 351278, 102724, 8414, 128228, 414940, 285179,
    23013, 47585, 329846, 90310, 358613, 155531, 188929, 264386, 342059, 176492, 292730, 76663,
    8684, 59641, 210282, 400269, 120971, 392391, 155768, 336572, 384860, 264589, 77028, 337556,
    289523, 210355, 177214, 192968, 33551, 380899, 291965, 90808, 430033, 314279, 60122, 203765,
    419834, 203782, 328830, 9353, 336677, 320381, 184564, 174272, 195129, 9461, 160103, 90962,
    384050, 203873, 349645, 234615, 225741, 168841, 401674, 174738, 249318, 156688, 381333,
    121850, 403029, 225761, 354366, 425362, 307964, 92088, 342638, 403065, 25004, 385922, 300160,
    315938, 290642, 253714, 174970, 420957, 219804, 255493, 52037, 175013, 227628, 375160, 146472,
    52072, 126796, 122157, 246759, 316000, 235932, 326415, 48783, 175059, 409360, 160293, 60864,
    271948, 42381, 336980, 337003, 66115, 221916, 78407, 385951, 324748, 409744, 431650, 52205,
    33928, 366785, 37354, 421003, 157205, 25736, 356568, 279813, 168261, 409435, 316989, 363678,
    162965, 165790, 25913, 375829, 52373, 64345, 298533, 308578, 25942, 34124, 34132, 303588,
    93276, 233262, 405250, 333551, 61237, 330943, 308648, 135723, 402539, 146921, 61258, 394173,
    204986, 384498, 52475, 26182]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [32, 26656, 9952, 45155, 56, 26696, 34378, 48222, 96, 496, 9993, 79169, 10058, 44725, 34587,
    536, 34566, 38821, 106975, 266343, 94457, 10252, 45349, 43718, 285431, 199405, 10464, 196414,
    27036, 107169, 66917, 27208, 94120, 10076, 52793, 109188, 27180, 34485, 106983, 150325,
    147182, 123154, 27890, 148663, 49276, 70621, 266519, 109469, 34630, 45366, 199466, 11045,
    49657, 46017, 193332, 69364, 150258, 43858, 280365, 217565, 94829, 242135, 234, 272235, 1089,
    27980, 327125, 108313, 236165, 242273, 12177, 45285, 95393, 369107, 70331, 175789, 150490,
    139937, 34679, 70663, 112502, 40530, 199243, 158902, 150873, 68530, 288049, 72021, 181383,
    12282, 49877, 150709, 1500, 28218, 1304, 320580, 28185, 11066, 140322, 10953, 39145, 158431,
    242396, 149150, 253947, 147362, 48283, 158662, 292477, 304289, 262363, 142359, 18068, 36728,
    28053, 29258, 11692, 28533, 11030, 61723, 151006, 28123, 49971, 266491, 28723, 28419, 13433,
    30778, 64984, 2504, 81767, 13577, 200189, 13977, 53001, 127542, 343390, 14108, 63240, 109565,
    96558, 261115, 72184, 167390, 50617, 126093, 270114, 152250, 229678, 261905, 170277, 116884,
    153209, 40849, 162179, 195431, 288205, 226674, 101463, 73569, 41065, 4447, 137405, 84840,
    252798, 368311, 295053, 45566, 193803, 159493, 259771, 31552, 152727, 190452, 11148, 107057,
    64788, 1172, 269892, 35219, 291518, 39407, 28106, 36033, 151046, 150454, 170102, 143032,
    36165, 250622, 151397, 185888, 250055, 235528, 67356, 112985, 169900, 13679, 54863, 294203,
    362084, 198192, 43046, 13025, 62225, 14026, 13100, 65010, 73006, 169932, 13228, 159140, 96584,
    12490, 280093, 36367, 270098, 140638, 123704, 140660, 36463, 14399, 302337, 14403, 143895,
    166846, 123715, 50672, 35727, 97853, 55731, 273395, 351917, 335602, 412961, 212000, 50828,
    193748, 109008, 98014, 73627, 162254, 147746, 65482, 53107, 179527, 253928, 166356, 4452,
    180727, 365507, 181688, 163233, 35743, 67052, 4792, 17126, 280151, 151935, 152686, 304577,
    131154, 51073, 132343, 15795, 171267, 393380, 367240, 230088, 397542, 423099, 18337, 113679,
    362451, 32125, 341352, 41449, 18634, 145005, 133203, 309339, 213238, 282942, 18864, 255043,
    19039, 191110, 369709, 409687, 313376, 139679, 114050, 172345, 154038, 164943, 166864, 417901,
    256954, 154627, 154646, 329812, 23001, 155484, 411117, 90274, 394370, 391917, 320363, 155686,
    289392, 387195, 184309, 386571, 23574, 162727, 370166, 187344, 386324, 156166, 160090, 163319,
    51826, 51856, 353439, 279979, 162824, 285252, 384781, 324610, 388754, 279713, 371464, 78184,
    279740, 326286, 258075, 78340, 375208, 424551, 269778, 175123, 25583, 157126, 308424, 157221,
    52390]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [37538, 65, 26649, 127250, 34704, 27055, 115368, 43609, 180161, 46035, 10485, 100795, 42611,
    115601, 103230, 298996, 160735, 69896, 160764, 189248, 281614, 53622, 11289, 34646, 10359,
    976, 64471, 178040, 158205, 111858, 52716, 42624, 208685, 52677, 294017, 1365, 147422, 35130,
    272344, 163896, 45943, 70478, 96791, 139116, 294801, 108439, 15602, 34891, 95217, 123211,
    52877, 169808, 189690, 12415, 151279, 321163, 13082, 164070, 136689, 29848, 151551, 130260,
    262343, 15205, 97979, 73601, 98030, 311179, 30080, 16969, 15510, 273457, 126292, 255833,
    46528, 189375, 143533, 152811, 56076, 190576, 352118, 400791, 19507, 432626, 164959, 168980,
    159857, 275420, 59450, 114535, 347531, 316660, 265163, 389318, 42110, 161151, 42221, 325457,
    122173, 34102]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [157733, 37513, 260654, 26649, 26682, 34704, 107768, 66928, 100827, 69650, 37594, 976, 11289,
    134, 259362, 111544, 189248, 115444, 125490, 37621, 34891, 11772, 150505, 129847, 64471, 463,
    129811, 931, 217579, 42624, 293944, 1395, 1613, 53803, 161330, 80414, 28698, 70478, 39992,
    13082, 302600, 73073, 347854, 130956, 208685, 71070, 123211, 61789, 1214, 129917, 260209,
    415803, 189970, 130375, 116211, 304215, 151087, 321163, 322228, 116333, 115030, 304267,
    136691, 46400, 140182, 31013, 262343, 5411, 17954, 50919, 98030, 127657, 294815, 72577,
    152811, 177425, 190576, 221527, 177505, 218889, 274403, 67967, 418973, 342308, 316660, 389318,
    160405]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [53385, 157733, 65, 26649, 94207, 26682, 42611, 34704, 46035, 115368, 134, 112095, 241176, 976,
    111544, 311015, 37621, 160764, 189248, 281614, 103230, 53622, 100795, 53803, 259362, 11772,
    150789, 150505, 70478, 35462, 200867, 177425, 43706, 42624, 1365, 52856, 1395, 71070, 147422,
    80414, 163896, 104159, 52716, 142210, 39992, 302600, 64471, 178040, 208685, 1613, 123211,
    52877, 260209, 189690, 50009, 304215, 151087, 54342, 321163, 322228, 14890, 136689, 151551,
    151599, 262343, 322756, 311621, 5411, 73601, 311179, 294801, 73790, 255833, 46528, 31607,
    190576, 221527, 171539, 400791, 218889, 19507, 432626, 154053, 256766, 336152, 159857, 114535,
    192769, 194972, 155916, 161716, 342308, 316660, 156192, 265163, 53283, 42110, 161151, 307968,
    156892, 234660, 279547, 34102, 165802]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [93908, 260654, 37538, 26682, 66928, 46035, 27055, 103073, 107091, 10485, 43608, 107768, 180161,
    100795, 160764, 42611, 39014, 69650, 69896, 10359, 281614, 103230, 27920, 37621, 10281,
    298996, 53662, 233558, 158205, 34891, 129847, 217579, 73073, 15602, 294017, 95217, 161330,
    111858, 35462, 226745, 2819, 115030, 139116, 294815, 152616, 44683, 95329, 61789, 53803,
    299086, 80414, 12058, 49998, 260209, 29418, 333730, 350434, 220803, 54575, 17776, 317607,
    31013, 130260, 140651, 15205, 73601, 302641, 65162, 115127, 15510, 273457, 280531, 143475,
    233923, 143533, 56076, 396037, 352118, 196802, 168980, 275420, 414404, 347531, 316660, 265163,
    389318, 42110, 91927, 407780, 34102]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32, 266317, 37513, 45155, 260654, 48222, 26682, 69650, 10058, 9993, 48473, 268002, 199194,
    284593, 69688, 300211, 518, 233546, 107022, 314, 125490, 63090, 34704, 37594, 196414, 27186,
    43608, 10076, 45772, 94457, 396, 66932, 157795, 157948, 463, 111544, 150258, 107169, 536,
    193332, 128488, 139850, 150255, 64012, 327118, 107768, 266411, 976, 109469, 249569, 129811,
    111528, 931, 150505, 46019, 80114, 300271, 217565, 259362, 179057, 49675, 70299, 37621,
    186576, 217641, 220134, 134, 189440, 199599, 955, 129847, 242135, 27036, 43858, 150709,
    193501, 150609, 284667, 1269, 45285, 1395, 1609, 1766, 28185, 94621, 53803, 46695, 1830, 1214,
    208181, 28218, 53989, 140319, 266635, 161330, 299086, 158431, 2390, 211056, 199854, 321163,
    13082, 199907, 3000, 223604, 105482, 293944, 28053, 49873, 123211, 151006, 68540, 80603, 1801,
    54044, 49657, 2373, 221096, 3768, 253902, 415803, 189970, 124952, 69009, 269986, 209455, 2508,
    299185, 180448, 54836, 322228, 220172, 116333, 2857, 164077, 117446, 4037, 209527, 152159,
    272819, 373566, 205750, 181291, 280093, 299528, 180953, 152416, 237128, 137257, 347854, 55792,
    212000, 5411, 152485, 181473, 83709, 259771, 12307, 368546, 35934, 107057, 1172, 37885, 1304,
    35219, 46246, 61789, 28698, 1470, 151046, 208835, 63214, 129917, 211568, 1940, 151397, 81824,
    206350, 13665, 12931, 362084, 108008, 127774, 211094, 2090, 104887, 198569, 14026, 13090,
    217956, 143060, 304267, 158592, 109567, 66524, 140182, 158662, 168566, 200384, 54982, 82506,
    163433, 270114, 152250, 46898, 14402, 140696, 378848, 117659, 317666, 164555, 258523, 153231,
    125843, 143314, 45534, 319476, 273395, 335602, 152438, 50919, 193748, 166295, 73569, 98014,
    302641, 73627, 67024, 131984, 195889, 294815, 188503, 158746, 253928, 137395, 230046, 125940,
    132009, 252798, 130956, 4483, 365507, 72572, 130997, 152541, 167187, 159426, 4693, 218061,
    143475, 212753, 55935, 36618, 164366, 190452, 179609, 131154, 3520, 187507, 309213, 144268,
    36728, 15799, 270610, 367396, 149461, 218602, 177505, 181887, 362320, 430602, 376143, 198877,
    295362, 395058, 18638, 223782, 223801, 220891, 5945, 413465, 6288, 191110, 202036, 6616,
    389826, 404310, 194767, 119166, 183012, 172375, 316321, 331156, 164943, 7686, 270314, 220935,
    367771, 210153, 21821, 154646, 390052, 235611, 349347, 369436, 380725, 99329, 330093, 402895,
    377412, 418973, 359836, 23175, 287604, 394370, 363349, 8810, 276167, 240871, 168772, 418251,
    173999, 192783, 23574, 342308, 381413, 174078, 9196, 9208, 386324, 433250, 163319, 316964,
    421230, 301253, 48751, 356458, 324554, 216444, 128405, 353439, 279979, 225793, 342691, 216549,
    363542, 280037, 25151]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [26656, 157747, 496, 235263, 38821, 10219, 293773, 234, 285431, 266343, 240708, 66375, 193437,
    11772, 157733, 42624, 208685, 11536, 236171, 217579, 44573, 64612, 158114, 189478, 34679,
    1089, 63279, 11030, 288049, 30778, 301874, 169677, 196540, 35727, 70663, 12282, 40530, 28533,
    39407, 150873, 28675, 61723, 1818, 140322, 11434, 29418, 261506, 151087, 270006, 164108,
    13228, 72021, 236452, 12518, 381184, 130671, 177087, 50694, 138787, 55731, 40849, 195431,
    17954, 300640, 262109, 65495, 166356, 368311, 45566, 4825, 159493, 152811, 31607, 397542,
    320241, 425060, 251153, 139679, 171878, 7226, 67967, 21834, 159997, 160021, 386571, 59924,
    156054, 316660, 421268]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [9963, 70, 26635, 96, 38769, 157747, 496, 10219, 129742, 10006, 38821, 10206, 234, 342, 44573,
    193437, 229271, 11772, 69707, 66375, 42624, 139920, 39300, 208771, 70481, 236171, 57, 157733,
    163746, 441, 294017, 302157, 369470, 217577, 103047, 64612, 68488, 1593, 63279, 64894, 11438,
    189478, 211477, 11724, 288049, 233618, 329645, 236690, 142373, 158198, 52807, 2275, 1385,
    35958, 150873, 140322, 3740, 11751, 13499, 151087, 2780, 209157, 164108, 3020, 211882, 304284,
    130192, 362109, 177064, 325783, 149190, 223414, 16750, 73610, 48648, 31607, 335759, 209755,
    206903, 201879, 207347, 215324, 370941, 403497, 160021, 421268, 270349, 386272]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [26635, 157747, 266343, 111819, 53404, 38821, 241176, 293773, 94844, 108739, 10206, 150298,
    161475, 285431, 240708, 68227, 42624, 193437, 302157, 208771, 11772, 217577, 157733, 94025,
    139920, 189478, 11536, 70481, 236171, 39300, 158198, 64612, 1089, 64894, 211477, 11751,
    288049, 130337, 233618, 169677, 196540, 308996, 222952, 236690, 82631, 34679, 136323, 70663,
    12282, 39407, 150873, 28675, 140322, 80976, 13499, 211785, 151087, 209157, 164108, 13228,
    72021, 12520, 130192, 381184, 159173, 362109, 177087, 35727, 153184, 127589, 190399, 55731,
    140396, 74463, 223414, 17954, 73610, 48648, 166356, 267885, 170950, 105060, 45566, 4825,
    159493, 309191, 31607, 352118, 213132, 86555, 139679, 164924, 353006, 215324, 168047, 351286,
    215484, 417653, 386571, 59924, 156054, 316660, 421268, 385842, 134083, 382405]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [26656, 70, 94132, 96, 496, 129742, 10219, 293773, 342, 234, 229271, 161475, 10206, 44573,
    302469, 240714, 303757, 193437, 217577, 103047, 66375, 441, 269866, 69707, 160759, 308862,
    11289, 1585, 1089, 63279, 101259, 30778, 301874, 164108, 200284, 236690, 368311, 260836,
    70663, 68488, 12282, 2275, 1385, 11030, 1818, 140322, 11438, 13499, 81117, 261506, 302517,
    2780, 14108, 72021, 304284, 201188, 223306, 304289, 233725, 29915, 177064, 153184, 291365,
    40863, 223414, 73610, 48648, 282193, 31403, 115127, 153329, 348694, 352118, 295417, 230249,
    206903, 390024, 263953, 21834, 275415, 328621, 159997, 386571, 232068, 234458, 51826, 174888]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [32, 26656, 45155, 157733, 157747, 48222, 26682, 235263, 34704, 268002, 9993, 27186, 266343,
    10062, 125490, 53404, 66932, 293773, 241176, 108739, 37621, 111544, 463, 285431, 45349, 38821,
    157795, 311015, 536, 161258, 27200, 107169, 134, 27036, 53460, 240708, 69688, 115444, 150255,
    64471, 189248, 42624, 53622, 193332, 45772, 52634, 64614, 28290, 976, 11536, 109469, 179057,
    150490, 108313, 217565, 150505, 208685, 266519, 80114, 259362, 78913, 755, 189478, 300271,
    931, 42812, 217579, 43858, 199599, 11772, 70478, 34679, 186576, 1089, 53997, 158114, 53803,
    150611, 242135, 70436, 12177, 112502, 168469, 1214, 288049, 130337, 72021, 70663, 12282,
    115748, 108753, 64788, 45285, 1395, 1613, 1304, 71070, 39407, 94621, 150873, 28675, 68540,
    39149, 64935, 158431, 150454, 188304, 302600, 304267, 373566, 205750, 158662, 126180, 82631,
    170906, 177425, 61757, 28053, 12307, 150720, 150709, 27942, 28218, 151006, 140322, 208181,
    49657, 2314, 80976, 189970, 30778, 69009, 209455, 2508, 54863, 233618, 101773, 82017, 321163,
    169677, 101347, 13977, 13039, 13082, 50501, 199907, 196540, 13228, 136691, 30987, 280093,
    261115, 12520, 149950, 272980, 206609, 126093, 308996, 262343, 170277, 322620, 153184, 311621,
    152416, 137256, 319476, 55792, 226674, 5411, 73569, 152485, 302641, 98030, 131984, 195889,
    166356, 125940, 84840, 252798, 73790, 72572, 267885, 105640, 36618, 159493, 259771, 36666,
    190452, 179609, 31607, 144268, 162366, 36728, 136323, 2275, 1172, 28533, 46123, 123211, 61723,
    95661, 158281, 28403, 12038, 1801, 151046, 208835, 54044, 1753, 49594, 136629, 180498, 221096,
    198497, 2524, 209051, 147362, 1940, 180448, 50009, 266923, 158310, 250622, 151397, 81832,
    250055, 112985, 304215, 280439, 12931, 151087, 362084, 43046, 211699, 12965, 29647, 322228,
    104887, 211833, 151136, 82100, 53001, 201078, 2249, 73006, 164108, 35629, 169932, 13160,
    63240, 30972, 50108, 29018, 108972, 152160, 139422, 151585, 54982, 140638, 82506, 362109,
    159212, 177087, 14402, 140696, 105418, 166846, 123715, 50672, 50694, 317666, 35727, 164549,
    169984, 138787, 153209, 153231, 55731, 159273, 347854, 273395, 351917, 335602, 288205, 143973,
    50824, 152438, 17954, 212040, 193748, 337607, 127657, 147746, 175940, 53107, 4452, 137395,
    230046, 125975, 370708, 130997, 41146, 152541, 170950, 167185, 111611, 159436, 35743, 67052,
    218061, 143475, 212753, 315038, 31552, 132343, 14617, 178158, 190576, 171267, 393380, 221527,
    397542, 218602, 177505, 310531, 362319, 190731, 250888, 288423, 374657, 195519, 198877, 41449,
    213238, 274153, 201846, 251153, 420626, 374282, 222095, 139679, 218889, 6616, 171878, 119166,
    183012, 331156, 164943, 256766, 159808, 172767, 210153, 21821, 154627, 154646, 231516, 377412,
    90274, 418973, 215466, 276040, 359836, 90329, 320363, 203445, 194972, 386571, 161716, 342308,
    160047, 162727, 156054, 370990, 316660, 187344, 386324, 421268, 156179, 156192, 301253,
    324554, 353439, 279979, 160204, 174888, 291454, 408014, 388193, 134683, 382435, 25151, 371048,
    92379, 216773, 279740, 141589, 326286, 160285, 210518, 258075, 160405, 162854, 157126, 366830,
    138489, 157217, 234855, 279547, 165802]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [65, 53385, 9952, 26649, 56, 96, 94207, 44725, 34378, 112095, 34566, 34587, 34485, 196414,
    43718, 94120, 66917, 12170, 46017, 94280, 43706, 27180, 34630, 109188, 52856, 11066, 388267,
    52716, 242273, 253947, 18068, 150258, 178040, 29258, 158198, 147422, 49971, 280365, 142767,
    70331, 142210, 149150, 111655, 1365, 107057, 11692, 52877, 70621, 260209, 193976, 189690,
    81767, 167267, 270006, 54342, 48283, 12490, 151551, 14262, 72184, 167390, 158732, 140660,
    36463, 412961, 338241, 98014, 162254, 167487, 179527, 130956, 368311, 18337, 113679, 113755,
    341352, 18634, 282942, 171820, 164924, 338432, 224794, 114535, 192769, 155903, 42110, 279989,
    156892, 399389, 160342, 175123]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [266317, 37513, 26649, 260654, 26635, 100827, 300211, 396, 63090, 48473, 128488, 94207, 69650,
    150298, 94844, 94280, 327118, 208771, 39191, 161475, 302157, 46017, 37594, 271469, 249569,
    266635, 46695, 211477, 111819, 139850, 64894, 80603, 64012, 129847, 94025, 189440, 158198,
    11434, 129811, 220134, 253902, 415803, 168566, 194183, 212000, 150258, 49864, 107057, 290020,
    46246, 28185, 284667, 212149, 52928, 167267, 211785, 270006, 211820, 158592, 140182, 130192,
    381184, 163433, 159173, 117659, 190399, 45534, 105482, 237128, 166295, 98014, 167487, 67024,
    200479, 105060, 4693, 45566, 164366, 309213, 213103, 213132, 18638, 18730, 6288, 202036,
    164924, 311797, 220935, 363349, 192783, 413586, 433250, 216444, 382405, 280037, 246746]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [266317, 37513, 9952, 26649, 26635, 63058, 100827, 44725, 300211, 34378, 112095, 396, 43706,
    94207, 94844, 34485, 94120, 34566, 147182, 123154, 46017, 27616, 161475, 211477, 94280,
    150298, 189440, 49864, 150777, 34630, 27180, 271469, 52856, 64894, 12170, 388267, 160735,
    37594, 94025, 178040, 29258, 11066, 49971, 142767, 52716, 129847, 415803, 220473, 14978,
    311592, 218118, 150258, 107057, 52877, 95395, 129811, 260209, 250174, 212149, 301877, 52928,
    167267, 71606, 54342, 211820, 29683, 140182, 73073, 36463, 226888, 149190, 45534, 105482,
    412961, 338241, 55834, 167487, 368311, 193804, 113679, 213132, 18638, 282942, 425060, 202036,
    164924, 114535, 192769, 413586, 155903, 168139, 433250, 216444, 279989, 156892, 382405,
    280037, 246746]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [266317, 37513, 9952, 26649, 260654, 96, 34378, 300211, 63090, 100827, 44725, 128488, 396,
    43706, 48473, 69650, 34485, 66917, 34566, 34587, 196414, 123154, 12170, 46017, 37594, 496,
    27180, 147182, 266635, 34630, 139850, 249569, 49971, 189440, 12250, 11066, 284667, 27980,
    129847, 415803, 168566, 212000, 18068, 150258, 29258, 107057, 40530, 46246, 28185, 11030,
    1830, 129811, 142210, 149150, 206350, 13665, 71606, 348651, 270006, 13090, 140182, 163433,
    140660, 190399, 412961, 50919, 98014, 67024, 368311, 4693, 152686, 131154, 152811, 18337,
    213132, 18638, 282942, 425060, 202036, 432757, 176291, 311797, 256954, 67967, 192783, 286566,
    382405, 246746]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [93908, 26656, 37513, 260654, 26696, 26682, 69650, 96, 9993, 496, 66928, 43608, 64482, 66375,
    78871, 10058, 79011, 157887, 61585, 107768, 79169, 10281, 63090, 196414, 128488, 34941, 27125,
    26896, 37667, 10252, 27036, 518, 234, 37621, 37594, 69896, 27180, 34587, 39014, 104493,
    373538, 240714, 27890, 186576, 229271, 233558, 188239, 80168, 27920, 45298, 28005, 129811,
    217565, 282356, 150258, 463, 931, 39173, 10076, 1609, 28185, 28245, 11030, 80414, 27980,
    61630, 300271, 266399, 40530, 279598, 53803, 11434, 129847, 28053, 1269, 1089, 63279, 1818,
    95393, 70663, 1631, 28675, 151006, 299086, 28698, 129917, 28723, 290011, 368546, 199243,
    28533, 1411, 61789, 161330, 1214, 36033, 208181, 12058, 111858, 28419, 107277, 30778, 81860,
    29018, 54575, 46400, 158662, 304289, 55815, 73569, 302641, 368311, 294692, 123860, 288338,
    293944, 29258, 112519, 107057, 1490, 28218, 63214, 49657, 369336, 69405, 2373, 189970, 29418,
    241202, 286941, 81117, 72852, 52930, 206350, 81307, 199854, 2819, 281499, 13977, 13025,
    116333, 14108, 140182, 205750, 31013, 292477, 73073, 180647, 29915, 116846, 229674, 40237,
    16678, 40849, 137257, 319476, 195431, 273395, 335602, 212000, 5411, 101463, 162254, 65166,
    5439, 294815, 230046, 115127, 4693, 280531, 67071, 17229, 346067, 56486, 206103, 392918,
    267729, 31820, 12282, 49873, 1172, 28090, 37885, 115809, 208835, 136523, 195286, 139377,
    261506, 151397, 179383, 67356, 12835, 353863, 2616, 13665, 101320, 2697, 362084, 357790,
    166800, 197278, 127774, 13004, 158535, 350434, 337978, 14026, 13100, 2944, 30937, 4037, 13228,
    13234, 167119, 40686, 29820, 12473, 12490, 223655, 130260, 82506, 405704, 44877, 243823,
    31126, 270114, 152287, 50694, 15163, 164555, 364419, 125843, 351917, 170351, 50919, 98014,
    73627, 262109, 229518, 195889, 286246, 4378, 46465, 15430, 4483, 72577, 15481, 143429, 218061,
    200551, 143475, 233923, 31552, 131154, 36673, 152811, 56068, 132343, 206730, 15795, 98199,
    113447, 395576, 15816, 341035, 187149, 294920, 278216, 132480, 65268, 111691, 136906, 132632,
    56176, 261452, 325235, 212689, 367396, 397542, 177505, 354667, 287923, 18345, 352118, 320241,
    376143, 273992, 395058, 18638, 295417, 133190, 18864, 425060, 19023, 305378, 57231, 19795,
    354815, 404243, 202431, 389213, 57473, 6995, 352668, 7226, 7258, 67967, 58611, 88884, 21834,
    119682, 21952, 381401, 126693, 154784, 154873, 161683, 367863, 329812, 159997, 418973, 240871,
    320363, 280626, 197129, 386571, 23574, 342308, 232068, 68017, 349515, 414471, 428135, 9196,
    9208, 9257, 381457, 163319, 307422, 398559, 134066, 265163, 297848, 389318, 51826, 134251,
    134274, 406674, 353439, 91927, 24984, 342691, 42220, 25151, 360268, 326286, 175123, 25583,
    68172, 432427, 135157, 93165, 351815, 333525, 138579, 210561, 282075, 282091, 319283, 226306]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [100609, 56, 37538, 34378, 235263, 45155, 111820, 129692, 180161, 199405, 27055, 69364, 48222,
    34679, 103073, 94097, 10359, 45349, 285431, 199387, 43718, 10443, 44725, 107169, 52793, 45366,
    123154, 249569, 28123, 34485, 536, 106975, 44683, 34891, 27820, 193332, 10485, 272235, 43858,
    220373, 45285, 95329, 369107, 293964, 106983, 94457, 53662, 103230, 158205, 11066, 49998,
    70331, 289953, 10970, 35161, 327125, 140117, 143032, 200189, 71838, 261905, 170277, 35727,
    16662, 41065, 126260, 17369, 187837, 294017, 377860, 1304, 320580, 291518, 28110, 70722,
    10953, 95538, 151046, 158431, 150916, 280365, 175789, 149927, 130123, 46745, 64984, 2504,
    149150, 13577, 185888, 250055, 50522, 254520, 322504, 96558, 17776, 317607, 280093, 74342,
    153116, 16476, 152250, 140668, 14403, 153227, 143314, 300640, 367352, 117739, 137405, 365507,
    15510, 163233, 35743, 109879, 153329, 143533, 218125, 36728, 171037, 170547, 186438, 16086,
    145005, 213185, 19039, 19914, 309794, 338443, 275448, 399814, 364861, 411117, 289392, 345464,
    156054, 386324, 351793, 375118, 301277, 279979, 412952, 156891, 384781, 388754, 375208]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [32, 266317, 37538, 70, 269866, 94132, 396, 107022, 129742, 303757, 27186, 44573, 199194,
    125490, 300211, 10355, 46019, 27157, 69688, 280311, 284593, 43584, 69707, 193334, 536, 302469,
    308862, 134, 64531, 45772, 139850, 327118, 259362, 220132, 217577, 94457, 1766, 949, 211056,
    314, 10219, 43858, 193437, 53658, 249569, 260836, 53786, 193501, 266635, 125203, 124952,
    269986, 180448, 322228, 220172, 2857, 400364, 209527, 153116, 61757, 97313, 1385, 1585, 1304,
    46246, 158281, 80603, 140322, 115911, 284667, 95538, 151046, 158431, 357768, 302517, 164077,
    304267, 158592, 201188, 136726, 181291, 280093, 233725, 181316, 152250, 14402, 268347, 163457,
    97853, 53067, 65394, 152382, 153231, 291365, 143314, 158746, 130999, 163233, 159426, 267095,
    153329, 188559, 164366, 270610, 194377, 149461, 218602, 250866, 5914, 220891, 182177, 5984,
    318131, 411373, 172375, 214511, 220935, 7801, 21821, 328621, 364861, 8810, 381413, 234458,
    386324, 260414, 421230, 279979, 156891]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [32, 56, 235263, 34378, 396, 107022, 44573, 48222, 45155, 125490, 34679, 103073, 285431, 69364,
    233546, 48473, 107169, 976, 69688, 44725, 115601, 179057, 139850, 123154, 199405, 193332,
    94457, 327118, 249569, 34891, 266635, 150873, 259362, 220134, 134, 45772, 272235, 150709,
    61723, 39145, 70331, 150255, 43858, 45285, 1304, 11066, 150609, 284667, 369107, 217579,
    288049, 124952, 269986, 180448, 280439, 322228, 2857, 304267, 72021, 280093, 261905, 35727,
    169984, 142359, 320580, 46246, 291518, 28106, 123211, 80603, 151046, 158431, 1715, 2504,
    149150, 147362, 1940, 250055, 270006, 143060, 158592, 254520, 200384, 233725, 291016, 152250,
    140668, 14403, 138786, 153231, 55731, 143314, 412961, 226674, 193748, 300640, 41065, 117739,
    166356, 137405, 250369, 180727, 288215, 252798, 365507, 151786, 130997, 163233, 159436, 35743,
    316568, 36728, 149461, 19039, 172375, 21821, 377412, 411117, 394370, 192783, 156054, 234458,
    386324, 356458, 279979, 412952, 408014, 25094, 160405]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [32, 56, 37538, 70, 216, 129692, 27055, 396, 44573, 27186, 10359, 285431, 103073, 69707, 69364,
    46019, 53471, 272129, 111544, 280311, 180161, 139850, 311410, 123154, 976, 134, 27157, 249569,
    95329, 11876, 220132, 169429, 10219, 10485, 260836, 44683, 1766, 11066, 123123, 272235,
    193437, 53662, 136322, 377860, 46246, 11535, 49998, 125203, 70331, 289953, 217577, 254520,
    74342, 16662, 54613, 31401, 206702, 314, 10676, 158205, 294017, 104535, 53786, 97313, 1385,
    1593, 34891, 320580, 54067, 63682, 80603, 193458, 70722, 10953, 284667, 95538, 1715, 994,
    149927, 357768, 2504, 13577, 302517, 28839, 12917, 2857, 71838, 29721, 14915, 217958, 329627,
    143060, 322504, 136726, 46098, 233725, 137059, 14403, 268347, 325779, 138786, 153231, 367352,
    137405, 250369, 130999, 15510, 163233, 15539, 38051, 153329, 188559, 62356, 322354, 133036,
    5984, 19103, 172375, 58579, 154522, 58684, 364861, 411117, 176521, 215794, 421230, 356458,
    375118, 301277, 412952, 156891, 292929, 60756, 33811, 285888, 375927, 160307, 366740]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [70, 34348, 26656, 9997, 26682, 37548, 26698, 63090, 37564, 123, 284593, 100776, 27273, 69720,
    27157, 189, 27055, 37600, 78891, 293, 26822, 53427, 42580, 518, 26881, 26787, 78913, 27180,
    111560, 10416, 34591, 45786, 157832, 10485, 103073, 37573, 64685, 26936, 298996, 94342,
    109188, 374, 125533, 53471, 53482, 53493, 281592, 79604, 53539, 64562, 129758, 575, 53606,
    205611, 49438, 303109, 27509, 34846, 27894, 269892, 12088, 236386, 53658, 53535, 34879, 27934,
    168414, 53596, 3696, 270036, 27483, 732, 45829, 53967, 45282, 279598, 28337, 330332, 79240,
    158205, 35890, 294017, 37887, 38105, 53807, 53919, 28419, 48492, 53925, 37829, 70887, 53900,
    1704, 11205, 53724, 220126, 185743, 268088, 148662, 53936, 28090, 1766, 1433, 28245, 1818,
    136615, 2297, 1791, 63214, 11101, 80328, 266571, 11946, 37989, 53845, 1593, 29274, 286075,
    45983, 284645, 53971, 97313, 11984, 54067, 1151, 11253, 369016, 37930, 319301, 45272, 46063,
    148962, 115809, 193458, 10953, 1466, 44784, 125203, 53708, 104493, 798, 805, 104466, 123123,
    28150, 11535, 79890, 45988, 39321, 28698, 48949, 12058, 54021, 857, 1500, 1830, 11872, 129847,
    284633, 52880, 1214, 1753, 54010, 37981, 176845, 180324, 49723, 1861, 12773, 377566, 280887,
    198177, 346717, 28839, 66449, 13196, 54575, 169793, 54982, 272510, 80942, 39889, 127020,
    13509, 46728, 29448, 54778, 1927, 12730, 55593, 379819, 3882, 286824, 29536, 52930, 2616,
    13665, 158478, 13816, 38246, 187099, 54380, 2114, 400887, 54403, 2181, 43071, 55680, 54895,
    54499, 163165, 54904, 54915, 38332, 243778, 331058, 13319, 222264, 72184, 50610, 357768,
    189970, 38165, 266705, 54798, 2486, 253880, 46293, 180577, 38217, 54831, 96279, 250632,
    243972, 13619, 54272, 67380, 12895, 14819, 300589, 151080, 28912, 280410, 82017, 29647, 54396,
    2815, 101185, 54869, 46841, 55658, 329645, 300429, 29699, 54433, 38294, 329627, 14131, 30972,
    54534, 304267, 389010, 29018, 12505, 12536, 108989, 226920, 124737, 206638, 4428, 230046,
    194215, 113327, 126292, 54660, 46547, 38051, 36619, 3414, 4895, 56076, 31619, 309213, 36694,
    369549, 56119, 299980, 15872, 312226, 187528, 236963, 54704, 181618, 63806, 54725, 281090,
    193915, 282407, 220788, 1900, 48326, 29587, 2648, 13833, 56284, 55628, 55641, 247165, 242173,
    287793, 201682, 28975, 13164, 136691, 56297, 167391, 143754, 82506, 164485, 104964, 84439,
    53035, 217993, 261928, 268620, 221379, 82557, 179093, 95986, 5381, 40863, 56336, 55813,
    131944, 55018, 293277, 244324, 65166, 54613, 54636, 14478, 137391, 30045, 117800, 339895,
    31401, 170439, 31413, 15441, 126007, 127128, 14535, 5562, 167207, 55212, 55888, 82679, 189879,
    18040, 31600, 242462, 56083, 15867, 175979, 55388, 241021, 164397, 15932, 56128, 294955,
    56144, 17479, 62472, 309236, 239931, 206808, 212109, 56198, 85867, 116582, 200658, 5082,
    43318, 65784, 56240, 153575, 5183, 350939, 327085, 3781, 29514, 14768, 12977, 2198, 128801,
    130553, 268587, 310739, 16452, 16466, 109799, 261595, 31152, 325779, 16558, 143256, 131795,
    217862, 220547, 53067, 152382, 55747, 55763, 388290, 56325, 54995, 3142, 4176, 46952, 50915,
    56371, 4304, 344125, 36517, 31317, 15360, 50176, 55141, 56406, 30143, 267073, 31431, 140855,
    261655, 55904, 17134, 304897, 18062, 190529, 31763, 137556, 288247, 55427, 55440, 56220,
    17536, 3567, 55503, 55507, 30458]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [316184, 5113, 38074, 364114, 208814, 55573, 68804, 348747, 348766, 164114, 212478, 405696,
    137059, 179458, 137129, 137224, 96814, 55792, 4163, 40278, 40346, 295028, 55216, 30175, 31530,
    29087, 55951, 338276, 17299, 84049, 56175, 30428, 48673, 39838, 55529, 141085, 179134, 351973,
    305066, 419215, 396701, 404050, 362355, 144781, 372558, 315746, 137843, 56527, 56540, 367429,
    391629, 374657, 56569, 410960, 218658, 118370, 56666, 327553, 316578, 56771, 258568, 18864,
    56803, 182174, 56821, 427335, 5984, 341516, 320830, 19103, 56915, 56928, 56947, 256292, 19125,
    237550, 19203, 148802, 309460, 57024, 38579, 57046, 397854, 145412, 209876, 218872, 335950,
    67675, 57091, 315295, 57104, 287826, 404227, 57164, 421060, 270674, 57215, 19714, 57231,
    133656, 57264, 57299, 57317, 118609, 352354, 57418, 133747, 211261, 146002, 425799, 382727,
    57503, 57514, 146033, 118737, 312369, 202577, 319741, 20179, 251415, 358091, 20281, 20294,
    62596, 57589, 57615, 57621, 263416, 118845, 57637, 6709, 57667, 389031, 57708, 6755, 133972,
    32508, 296136, 6826, 388385, 417851, 312774, 426072, 51266, 355737, 416024, 32597, 341597,
    98932, 392140, 428805, 20820, 309759, 391476, 408886, 341710, 57877, 396961, 57916, 374836,
    57942, 57974, 393074, 154062, 341773, 58005, 369836, 58064, 58092, 58111, 58138, 311527,
    21030, 178456, 47418, 32739, 58197, 388513, 58212, 37045, 390337, 417922, 267422, 335310,
    410862, 88528, 47442, 88552, 345076, 251902, 301086, 58275, 425867, 188830, 283519, 58388,
    355992, 58524, 58543, 283607, 58554, 21697, 58579, 58611, 58684, 366008, 183579, 119682,
    114401, 172900, 404407, 369869, 58762, 346450, 231603, 58778, 207451, 289205, 415442, 323950,
    325101, 58844, 418343, 58874, 58886, 398929, 346397, 119931, 419646, 58918, 58965, 192253,
    430312, 58998, 343890, 99214, 59075, 59098, 59135, 296871, 59146, 315405, 338942, 394763,
    363156, 328295, 75879, 347233, 264273, 59279, 59285, 8126, 425553, 352930, 430728, 353028,
    8549, 329812, 59450, 173787, 23091, 59523, 59641, 211322, 399869, 59676, 353185, 8853, 33434,
    59689, 59702, 59738, 37187, 23446, 203476, 414007, 59754, 47658, 238471, 59776, 360052,
    424772, 59930, 59973, 419687, 364908, 60016, 430759, 174132, 186273, 68017, 23612, 426685,
    60037, 177214, 379275, 9196, 9208, 9234, 60122, 419832, 193025, 156193, 60144, 60160, 121156,
    421852, 384984, 215931, 38677, 307465, 60266, 51777, 106641, 165438, 33667, 346429, 393354,
    297560, 337313, 24065, 414557, 307611, 385817, 121474, 9510, 396647, 399263, 9548, 60492,
    60505, 60556, 9571, 60565, 349803, 60582, 115348, 99924, 297684, 232459, 372377, 60595,
    165949, 114722, 180134, 9761, 339618, 60656, 24476, 333289, 60710, 174711, 24586, 60723,
    60742, 380077, 174734, 236269, 246480, 51826, 216398, 42112, 77614, 330648, 406277, 51856,
    134251, 276878, 417344, 160232, 134496, 342655, 53300, 129620, 403745, 382402, 405365, 25036,
    325450, 349984, 308058, 134683, 373695, 394073, 412442, 134745, 25177, 319918, 388842, 292070,
    252395, 60762, 358964, 60773, 395662, 281330, 60831, 396541, 33855, 25350, 60853, 247630,
    60895, 60896, 253869, 404740, 377037, 248535, 25462, 33893, 134955, 135002, 60950, 249396,
    60995, 25583, 33928, 78465, 61033, 421872, 383384, 25614, 61093, 61113, 25673, 424983, 25760,
    397380, 406381, 329326, 301550, 279547, 418632, 61178, 406402, 48054, 373388, 265999, 419144,
    303560, 417374, 217163, 61222, 279098, 148567, 142634, 61237, 61258, 204924, 61283]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-2, -1, 1) (0, 1,
  1) c64c450 = m64c450 := by decide +kernel
private noncomputable def c64c900 : List Nat :=
  [61311, 426356, 52469, 138634, 398249, 61343, 61365, 61429, 169389, 234930, 61479, 388935,
    387103, 387106, 423910, 53359, 385043, 277771, 38745, 93751, 157531, 61519, 385060, 136146]
private theorem eq64c900 : m64c450 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-2, -1, 1) (0,
  1, 1) c64c900 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-2, -1, 1) (0, 1, 1)
  ((c64c0 ++ c64c450) ++ c64c900) = m64 := (fastChain (fastChain eq64c0 eq64c450) eq64c900)
private noncomputable def c65 : List Nat :=
  [48111, 48137, 93908, 48170, 48809, 56, 48450, 34366, 48217, 34387, 166779, 69650, 266343,
    285431, 34705, 124482, 48821, 34751, 242103, 10102, 37677, 216, 10031, 157822, 10407, 44727,
    27299, 199387, 94120, 45214, 64485, 10300, 44555, 43791, 79010, 64151, 10380, 180161, 286011,
    272235, 129692, 10359, 208123, 63991, 64591, 272158, 66375, 107811, 249569, 28175, 45808,
    27184, 163054, 136322, 11801, 504, 293639, 28047, 61632, 39418, 824, 351559, 53554, 61702,
    189501, 11820, 39596, 46017, 236366, 48227, 10313, 150798, 303124, 211515, 11962, 79154,
    193367, 115595, 1415, 28266, 28550, 222178, 39173, 44683, 34891, 294039, 147223, 111845,
    43948, 61807, 255575, 136705, 235537, 103374, 42650, 95329, 158034, 320580, 61786, 62106,
    63682, 161330, 48610, 280365, 994, 44829, 81117, 198520, 247694, 142308, 48597, 28326, 27525,
    61741, 48924, 158141, 39886, 62155, 194008, 46284, 46780, 62173, 185791, 13039, 48298, 261390,
    288280, 159140, 62320, 153522, 35042, 44661, 35082, 27942, 46693, 11494, 299019, 39617, 44815,
    61765, 68398, 49998, 138747, 355291, 61871, 101170, 240748, 48284, 35571, 82056, 46828, 62224,
    13090, 107935, 346178, 142294, 136600, 220516, 233759, 185965, 65436, 117739, 15311, 151720,
    179544, 16981, 244088, 209237, 67052, 84094, 17605, 170587, 16192, 302580, 16268, 322862,
    68827, 161416, 53786, 1269, 28657, 11438, 11536, 27820, 149927, 2373, 217748, 270777, 38186,
    36156, 286941, 69416, 209121, 4005, 247991, 2819, 371546, 29721, 35626, 14088, 81420, 71905,
    14287, 143905, 389550, 16566, 104985, 31244, 83284, 143283, 229931, 143317, 17946, 48637,
    72475, 139106, 66566, 212548, 16911, 36528, 137374, 250392, 5477, 68732, 66588, 143425, 85707,
    44908, 170461, 144126, 131067, 55257, 300656, 67561, 31632, 62371, 36723, 181528, 212627,
    247139, 132559, 205771, 62448, 244149, 46662, 132632, 55480, 206818, 62492, 325258, 31829,
    50312, 47151, 17571, 260098, 113521, 62518, 62528, 126389, 256020, 14691, 137669, 107561,
    322699, 48699, 295249, 392622, 137897, 295417, 353893, 250981, 393549, 18885, 19071, 274242,
    251230, 65916, 19945, 133818, 427674, 57558, 430680, 32524, 146261, 418461, 76449, 364861,
    76994, 333140, 23984, 291275, 121312, 373243, 394322, 174534, 300198, 257761, 285218, 156791,
    342599, 174847, 421364, 156891, 24972, 238655, 232744, 412430, 353480, 47929, 25264, 146569,
    69322, 25366, 25393, 64305, 252565, 301484, 385336, 66138, 366776, 403960, 62873, 62900,
    162965, 25915, 370580, 126894, 122651, 334881, 428564, 246972, 165811, 45151, 26426, 416267]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [7, 37534, 103005, 26649, 10013, 127250, 196414, 129, 93933, 34915, 43565, 226449, 100795,
    66334, 79143, 46085, 69688, 115390, 53442, 11020, 34959, 35823, 63616, 69896, 228049, 169677,
    340525, 175719, 94184, 11670, 95355, 130150, 44639, 248822, 49873, 40538, 11692, 115927,
    29285, 35130, 38124, 36033, 105292, 255543, 5322, 13577, 13984, 55736, 131931, 113176, 165996,
    218306, 164265, 317709, 49001, 151884, 170992, 17315, 17721, 274081, 213185, 335874, 138099]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [32, 63061, 26956, 241, 314, 108740, 43854, 93972, 69998, 260654, 340525, 63183, 37621, 93933,
    69688, 115390, 94184, 1473, 235665, 495, 248822, 37763, 79713, 1306, 71044, 43608, 69896, 478,
    29285, 111858, 139992, 40530, 11692, 158397, 210951, 266606, 166792, 49144, 317560, 293261,
    243601, 299217, 54556, 123639, 126106, 15163, 5402, 132778, 12302, 115927, 70875, 53759,
    63299, 160802, 127393, 28723, 64805, 189677, 189572, 211540, 63369, 101793, 68673, 30896,
    101409, 169933, 50588, 239663, 217723, 291023, 15205, 218306, 115127, 168627, 67587, 63251,
    124811, 132938, 86596, 22974, 68009, 413571, 232040, 354155, 240229, 271938, 146657, 135474,
    386045]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [7, 37534, 103005, 96, 10013, 127250, 93972, 314, 11020, 26809, 100795, 69688, 37621, 39578,
    107091, 69896, 34959, 49464, 115656, 43608, 280289, 267986, 234, 35234, 94097, 10666, 11678,
    36033, 310701, 127774, 61585, 49873, 12302, 11692, 115927, 28218, 1693, 1324, 49657, 11849,
    11782, 163730, 49144, 147254, 13577, 13984, 14026, 131931, 83464, 113176, 165996, 164265,
    170407, 48650, 137405, 115127, 17315, 4943, 67587, 17721, 335875, 138099, 142512, 67743,
    411117, 23574]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [7, 103005, 63117, 63061, 10013, 93972, 109171, 314, 241, 93933, 49233, 108740, 37621, 69688,
    115390, 53442, 79143, 139303, 235665, 64025, 11898, 43608, 161323, 248822, 317536, 166792,
    260654, 340525, 53759, 63616, 900, 49144, 105292, 220466, 130150, 101409, 64044, 115927,
    34848, 95355, 29285, 210951, 63299, 1324, 127393, 71044, 266606, 64012, 64805, 189572, 286926,
    13577, 236512, 63369, 169933, 44221, 113176, 165996, 164265, 168626, 105761, 67587, 223076,
    264342, 22974, 65962, 413571, 232040, 284157]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [32, 37513, 66869, 93908, 45156, 48170, 48809, 34366, 48450, 260654, 93972, 241, 94025, 144,
    69675, 94311, 285431, 172, 293790, 108740, 34705, 157822, 37621, 314, 64531, 226458, 10355,
    94212, 69688, 43854, 286011, 44547, 64151, 63183, 157880, 48227, 66375, 66928, 27014, 129717,
    27299, 34476, 504, 443, 10017, 43608, 10219, 53419, 478, 42519, 69896, 125606, 42700, 10102,
    10692, 338043, 630, 39412, 39191, 46019, 139877, 104527, 150381, 1389, 11057, 949, 222301,
    34527, 282318, 43657, 136310, 901, 49144, 34446, 495, 68362, 229271, 280321, 160692, 37763,
    79713, 303845, 150491, 70436, 80074, 199431, 115437, 1481, 1304, 70599, 67007, 71044, 189521,
    11898, 126953, 272129, 463, 112138, 52737, 61702, 158387, 44687, 1172, 129929, 63682, 80603,
    48610, 64012, 208769, 931, 166792, 10898, 37692, 115595, 12302, 1395, 210951, 128564, 12306,
    29285, 11490, 95393, 284667, 1324, 235134, 12630, 299217, 103374, 123211, 62106, 46693, 63313,
    40557, 28723, 68330, 13499, 2508, 357341, 304206, 126980, 302517, 67356, 12813, 280113,
    261345, 96470, 293261, 48298, 130003, 50108, 304034, 142308, 143317, 83483, 198619, 3157,
    367352, 67237, 62320, 240724, 124809, 64768, 115748, 53786, 39534, 140319, 266635, 27525,
    268477, 69395, 44825, 63338, 80718, 62155, 64979, 158975, 254902, 280903, 81270, 117408,
    14844, 61875, 2837, 13100, 290139, 178846, 54454, 169933, 46368, 35366, 140250, 130451,
    315022, 142248, 50588, 239663, 14986, 217723, 237096, 140652, 153131, 233740, 126106, 65395,
    65411, 65436, 72520, 65203, 85682, 4406, 239883, 110184, 250384, 168627, 36723, 67312, 140553,
    62536, 235515, 132778, 322862, 64656, 12124, 1563, 49906, 70875, 61737, 61807, 70722, 1801,
    39886, 44815, 127393, 289953, 64805, 228322, 211659, 180436, 340040, 103591, 1973, 243588,
    68591, 197592, 282625, 408415, 2656, 209095, 253628, 177024, 35567, 185838, 2819, 50081,
    82257, 3032, 4111, 286184, 14159, 14202, 49804, 209581, 404893, 200337, 158700, 36416, 29915,
    243809, 291023, 170779, 282535, 212255, 250425, 131740, 17871, 16566, 104985, 226904, 42817,
    5368, 73422, 16664, 212040, 48575, 126230, 272913, 131984, 188503, 15328, 282193, 310495,
    66844, 197671, 248046, 200444, 113291, 255820, 66589, 167506, 177940, 132149, 229828, 31840,
    53188, 30557, 338213, 261494, 3676, 390368, 295249, 380151, 391554, 171495, 392280, 137897,
    241026, 19023, 352296, 335429, 86596, 65850, 249694, 133945, 20503, 187840, 179969, 427614,
    224476, 419412, 196892, 179649, 323507, 354046, 57899, 231028, 370844, 354082, 271176, 7275,
    7290, 231204, 253653, 176344, 119623, 21424, 172728, 385140, 47462, 21828, 65962, 184141,
    364861, 90310, 347996, 360900, 387320, 68009, 168107, 232068, 174078, 427199, 432457, 162761,
    207660, 339508, 225582, 114710, 47822, 278714, 48744, 24658, 421360, 156891, 240223, 292028,
    412426, 52046, 240266, 160285, 326415, 260519, 134847, 25393, 240300, 92683, 66268, 308729,
    308739, 26254, 239393, 157649, 157697]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [48111, 48137, 96, 69650, 63061, 166779, 10407, 10300, 64496, 48821, 266343, 216, 196414,
    107811, 824, 11801, 242103, 129692, 208123, 39108, 94120, 234, 34994, 28433, 357215, 272235,
    248822, 48597, 994, 147266, 27791, 40530, 28326, 64901, 80414, 266606, 40610, 112430, 189677,
    46818, 151383, 233759, 40237, 67052, 235665, 136322, 44661, 205838, 68398, 49998, 286926,
    69416, 82056, 220173, 68673, 13039, 30896, 29836, 123639, 262333, 290889, 113137, 236666,
    3081, 255756, 66566, 369149, 195889, 16981, 115127, 137435, 39822, 113521, 62518, 170587,
    17690, 239983, 295417, 57734, 62773, 47782, 280241, 25264]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [37525, 26642, 10006, 266317, 125497, 57, 96, 63061, 129692, 196414, 134, 69841, 9963, 239545,
    69809, 93933, 43675, 70029, 267986, 128488, 595, 39108, 39569, 128601, 115859, 48821, 10077,
    234, 27791, 129742, 104081, 70950, 250120, 188173, 195374, 272588, 700, 48597, 44661, 279581,
    147225, 64901, 140325, 208766, 12258, 48845, 125667, 104570, 200186, 127627, 268355, 229566,
    137435, 312998, 10849, 129961, 70942, 52807, 1257, 128728, 124580, 205838, 11072, 369106,
    2373, 189659, 286941, 161840, 196525, 13744, 294188, 2719, 243637, 158545, 350472, 290889,
    152308, 113137, 40237, 255756, 153309, 137324, 65523, 3216, 31864, 16184, 63499, 186070,
    149461, 352048, 239983, 171617, 389795, 134032, 176193, 119177, 228626, 20996, 364607, 418823,
    380622, 176395, 291127, 8934, 215637, 422703, 419043, 221003, 215888, 174970, 42321, 400126,
    168380]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [10006, 266317, 57, 96, 10037, 69841, 9963, 134, 107768, 26956, 196414, 10300, 107022, 267986,
    70029, 216, 43675, 104081, 128488, 176823, 43832, 824, 94120, 234, 129742, 27386, 249569,
    188173, 27318, 27791, 48597, 357215, 195374, 755, 40530, 44661, 49612, 198157, 299086, 208766,
    48845, 300271, 40610, 199837, 13744, 13768, 1992, 200186, 13106, 254511, 40237, 66566, 137435,
    130999, 52807, 1257, 107057, 28326, 199746, 161330, 205838, 29298, 68398, 2373, 189659,
    161840, 2719, 72871, 197278, 220173, 13052, 158545, 30896, 187108, 136726, 46441, 163433,
    290889, 113137, 233759, 72475, 15276, 153301, 147499, 4483, 72572, 53121, 115127, 304843,
    364433, 15795, 16184, 62518, 153068, 62088, 149461, 259101, 6060, 134032, 182862, 176193,
    219170, 315866, 21004, 306348, 417531, 384958, 241643, 215637, 419043, 24334, 324517, 420312,
    24972, 174970, 42321, 25264, 226338, 63051, 168380]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [48111, 37525, 48137, 266317, 57, 125497, 10006, 63061, 27243, 166779, 69841, 9963, 48821,
    139303, 208468, 208123, 242103, 129692, 107811, 39108, 824, 11801, 94120, 128488, 34994,
    39569, 239545, 161323, 42635, 272235, 42650, 188173, 147266, 195374, 104081, 48597, 64901,
    68398, 12258, 28433, 40610, 46818, 151383, 131900, 235665, 28326, 279581, 128728, 320580,
    205838, 369106, 994, 286926, 286941, 200186, 220173, 350472, 81549, 290889, 137203, 127627,
    96839, 268355, 255756, 153309, 229566, 115127, 137435, 85707, 16176, 98379, 63499, 186070,
    218546, 123974, 355217, 393185, 422703, 411596, 347757]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c75c0 : List Nat :=
  [32, 37513, 66869, 93908, 96, 93972, 69650, 216, 10300, 144, 285431, 45214, 108740, 504, 267986,
    234, 37621, 107768, 10058, 10037, 10407, 196414, 129692, 27791, 37594, 26956, 314, 69688,
    66375, 27014, 10355, 39279, 69896, 286011, 272235, 26997, 66928, 443, 180161, 10031, 27299,
    42519, 478, 43608, 10219, 27318, 630, 755, 150381, 10692, 229271, 249569, 37763, 495, 45808,
    10898, 365060, 824, 272129, 34446, 320151, 115437, 28047, 136274, 44703, 39578, 11801, 280311,
    43832, 280289, 28266, 222546, 236366, 10666, 157959, 150850, 357215, 61628, 931, 39173,
    136322, 1473, 95329, 1415, 63682, 111858, 35288, 290011, 28053, 368546, 199243, 44663, 28326,
    1324, 150798, 44683, 28218, 1306, 63279, 67007, 68398, 1257, 158397, 39534, 1389, 161330,
    80603, 95538, 1801, 127393, 129917, 49657, 289953, 28486, 115748, 53786, 40530, 34891, 49602,
    80414, 95393, 70722, 1693, 208181, 300271, 44825, 67078, 2508, 357341, 81860, 13708, 186382,
    3930, 29651, 127778, 290139, 293261, 13106, 29721, 67008, 50108, 211974, 17946, 16678, 136842,
    65106, 83483, 262073, 3157, 255422, 30079, 117012, 72577, 197671, 115127, 29258, 158216,
    11158, 11494, 39617, 28723, 49998, 107277, 64805, 46780, 302517, 67356, 54859, 2719, 280113,
    279340, 2819, 46818, 2837, 158545, 30896, 243601, 2944, 14088, 169933, 95935, 67477, 277963,
    54582, 14978, 46441, 291023, 31126, 43141, 273032, 180887, 16566, 356840, 233759, 211965,
    65395, 3061, 125843, 65436, 319476, 72475, 170333, 97937, 170351, 66566, 367352, 272913,
    195889, 48650, 31266, 67237, 30016, 310495, 16933, 4483, 16981, 67276, 84872, 67289, 143429,
    218069, 364433, 67561, 62356, 152811, 39822, 18158, 14691, 302580, 35797, 49873, 27942,
    294039, 1631, 44815, 1221, 138747, 29370, 1941, 340040, 3919, 115959, 111361, 255887, 54832,
    300321, 67098, 13768, 1992, 101320, 81924, 71277, 185791, 211540, 48966, 13039, 233688, 13100,
    48298, 4078, 143060, 67189, 12473, 29836, 50588, 158644, 12575, 14287, 14288, 158700, 235492,
    280464, 29915, 375268, 270114, 220516, 233740, 36464, 46920, 131748, 96779, 15140, 137175,
    143271, 153227, 16662, 311587, 279659, 195882, 229518, 29029, 282193, 190411, 31328, 15430,
    244088, 250392, 72612, 168627, 177940, 311198, 30188, 4790, 153329, 66600, 188559, 30208,
    170524, 206702, 96983, 36673, 14560, 113412, 14591, 38457, 206730, 15795, 67587, 211040,
    31840, 4944, 67312, 16169, 171112, 51198, 16184, 17571, 5013, 5028, 113521, 30516, 17690,
    16268, 170605, 5655, 362262, 380151, 18308, 282829, 32125, 137897, 295417, 352296, 86596,
    19071, 369649, 254738, 393399, 251230, 399666, 87480, 430680, 67743, 194707, 6794, 274752,
    182862, 176193, 162447, 368955, 361470, 291731, 286302, 338380, 405876, 20876, 344909, 318207,
    253247, 271176, 20996, 67776, 176335, 195947, 417435, 67839, 7449, 286326, 417531, 397504,
    364631, 67907, 315892, 21555, 202809, 67967, 385140, 21782, 32986, 21834, 367794, 278437,
    364861, 355198, 388615, 382244, 276187, 68009, 384040, 23574, 232068, 174078, 41974, 307252,
    9146, 432457, 420739, 47782, 394322, 399274, 195182, 365246, 38714, 43460, 265163, 421230,
    232577, 300198, 24652, 406674, 134365, 141482, 351363, 100155, 51920, 241978, 421360, 156891,
    24972, 290642, 353480, 265443, 234706, 25264, 326286, 33811, 301393, 386128, 169117, 25393,
    157014, 68172, 428564, 246972, 61353, 386045, 127230, 66268, 308729, 26367]
private theorem eq75c0 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, -1, 1) (0, 1, 1)
  c75c0 = m75c0 := by decide +kernel
private noncomputable def c75c450 : List Nat := [386697,416267]
private theorem eq75c450 : m75c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, -1, 1) (0, 1,
  1) c75c450 = m75 := by decide +kernel
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, -1, 1) (0, 1, 1)
  (c75c0 ++ c75c450) = m75 := (fastChain eq75c0 eq75c450)
private noncomputable def c76 : List Nat :=
  [111293, 48170, 56, 34366, 37534, 48450, 166779, 64485, 34387, 266343, 100795, 26809, 37647,
    34527, 150258, 44555, 34751, 94120, 34476, 34705, 242103, 48227, 157880, 26755, 198423, 79169,
    69001, 10076, 208123, 27408, 10102, 157822, 27615, 270733, 34801, 46017, 249960, 39596, 44727,
    10380, 115595, 10537, 115927, 142767, 49464, 63183, 35042, 11678, 11692, 12000, 11030, 61741,
    28550, 52900, 39156, 63627, 104570, 189501, 147252, 81117, 107935, 40686, 61920, 103725,
    209168, 142308, 15163, 270145, 139106, 4943, 35881, 161416, 104535, 62106, 11045, 36033,
    39886, 280365, 994, 149927, 14713, 2373, 117364, 355291, 62155, 189697, 38186, 30800, 130151,
    69418, 13577, 13638, 13744, 69029, 168907, 12917, 169621, 127774, 82056, 14026, 14915, 13228,
    261390, 159140, 272855, 126100, 107397, 31244, 83284, 113176, 16822, 137405, 250369, 159372,
    113268, 14556, 300656, 15651, 131154, 62371, 140553, 260098, 252986, 322862, 18261, 393549,
    18885, 69110, 7022, 119233, 326385, 21048, 263813, 197319, 253329, 21801, 47470, 58694,
    418461, 411117, 320363, 354263, 337556, 68970, 257507, 24346, 33782, 419407, 342599, 51951,
    240229, 146568, 33875, 64305, 252565, 301484, 26426]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [111293, 48170, 57, 48450, 260654, 241, 64485, 37647, 226458, 10192, 94025, 44547, 172, 48227,
    26811, 69707, 160759, 94212, 94120, 396, 157880, 43854, 34705, 176823, 79169, 68313, 43675,
    27386, 39412, 301758, 10076, 650, 10102, 463, 282318, 112138, 136310, 37692, 46019, 64531,
    128488, 129742, 68362, 210951, 198157, 63627, 177928, 901, 330151, 161796, 123102, 115595,
    1395, 158253, 199746, 235134, 949, 150491, 63183, 103374, 11678, 2275, 70875, 68518, 11438,
    284667, 81270, 68675, 340651, 130451, 239663, 142308, 243809, 126106, 198619, 29998, 130999,
    62320, 3642, 338213, 260836, 54053, 1172, 129929, 193501, 123211, 61789, 29285, 27525, 299086,
    40557, 29308, 1715, 68330, 49144, 126953, 2373, 195385, 228322, 286926, 126980, 280903,
    197592, 14844, 200171, 177024, 185838, 2780, 308982, 96470, 14026, 54454, 46368, 110039,
    38367, 139422, 200337, 163433, 140652, 72322, 113137, 262011, 143317, 40237, 65091, 212514,
    212040, 153301, 188503, 3215, 105579, 5477, 66589, 4693, 200551, 152647, 4879, 315039, 131154,
    287460, 69084, 4986, 140553, 235515, 322862, 5164, 50398, 181758, 390368, 132941, 385365,
    69498, 69112, 345000, 7290, 396159, 407188, 119623, 380250, 69530, 47470, 384958, 215637,
    68970, 9072, 422408, 297848, 420312, 301277, 353440, 174970, 146568, 316000, 326415]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [111293, 56, 285607, 37534, 396, 157864, 150258, 172, 69707, 139844, 94212, 42683, 68313, 27807,
    79169, 37843, 10560, 10076, 26809, 69001, 34801, 43854, 301758, 69331, 10102, 26755, 10225,
    128488, 43675, 27386, 650, 10380, 220132, 46019, 161796, 877, 44727, 27184, 115927, 199746,
    976, 150474, 463, 69359, 104535, 28521, 158234, 112311, 64910, 1715, 39156, 157931, 189501,
    209168, 27221, 260836, 70663, 54053, 12282, 1563, 2275, 70875, 70718, 12000, 11030, 61741,
    11438, 39886, 52900, 29308, 27967, 994, 63627, 241192, 13685, 177341, 12917, 13228, 40686,
    140616, 61920, 131585, 243809, 117569, 15163, 270145, 29996, 137405, 3215, 11678, 161416,
    101537, 11692, 129929, 193501, 158253, 61789, 299086, 158141, 149927, 147252, 14713, 2373,
    200865, 189697, 304372, 30800, 253947, 13577, 13638, 197592, 288110, 127428, 169621, 127774,
    68675, 340651, 14026, 81451, 322504, 261390, 110039, 38367, 46098, 49808, 31033, 233725,
    163433, 152287, 50694, 262011, 159263, 138786, 113158, 40237, 4148, 83464, 212040, 16822,
    218313, 250369, 181460, 113291, 4693, 200551, 55931, 131154, 3539, 193640, 4986, 3642, 338213,
    178400, 51260, 5164, 50398, 421304, 132941, 69498, 7022, 119233, 7139, 371695, 327934, 214428,
    345000, 67846, 407188, 119623, 380250, 339932, 154522, 32997, 51414, 187251, 69530, 58694,
    384958, 76663, 320363, 345446, 348550, 337556, 9072, 336648, 33551, 297366, 9257, 68088,
    216142, 400759, 91442, 33782, 297848, 301277, 387962, 25151, 146568, 316000, 326415, 160355,
    134977, 409746, 345918, 160618, 26426, 302956, 26448]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [48111, 48137, 48809, 56, 48170, 34366, 260654, 48450, 241, 266343, 94025, 44547, 64485, 64496,
    166779, 34705, 94120, 64151, 43854, 242103, 53419, 208123, 39418, 157822, 107811, 160692,
    39596, 46017, 157880, 10102, 64531, 10380, 48610, 235134, 49144, 235665, 68362, 248822,
    115595, 901, 299217, 48821, 103374, 48597, 1395, 70875, 210951, 43948, 28550, 994, 68330,
    81117, 142308, 126106, 302626, 198619, 5402, 63183, 35042, 1555, 1172, 123211, 62106, 111845,
    61741, 11438, 71044, 149927, 2373, 355291, 62155, 304372, 69418, 82056, 68673, 107935, 50081,
    71905, 159140, 142248, 123639, 136600, 239663, 217723, 31244, 212040, 212548, 188503, 5477,
    66589, 140553, 322862, 338213, 63251, 124811, 390368, 335696, 250981, 18885, 69498, 69112,
    57734, 32524, 146261, 418461, 165907, 336508, 413571, 342599, 240223, 354155, 240229, 146569,
    326415, 260519, 134847, 165811]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [48111, 48137, 63061, 48170, 48809, 48450, 93933, 48217, 260654, 69650, 34366, 166779, 27243,
    93972, 64496, 314, 34705, 242103, 43854, 64531, 48821, 157822, 10031, 10102, 241, 37677, 216,
    94184, 10407, 69688, 108740, 340525, 43608, 37621, 64485, 49233, 495, 44547, 94120, 68247,
    161323, 443, 64149, 139303, 66375, 27299, 107811, 272129, 10355, 272235, 63989, 69896, 64591,
    10792, 46019, 139992, 129692, 208123, 128564, 48610, 11801, 293639, 45808, 42650, 901, 94925,
    37692, 68398, 824, 235665, 39108, 28175, 28550, 63313, 94792, 166792, 248822, 115595, 377868,
    158034, 29285, 43948, 28433, 235134, 63616, 64012, 11898, 64080, 199670, 34476, 27856, 64634,
    64656, 1563, 44687, 294039, 994, 115842, 27820, 68330, 49144, 39596, 303725, 50108, 64768,
    1172, 111845, 11438, 64099, 35366, 299217, 103374, 61702, 48597, 28326, 129929, 266635,
    147223, 61786, 63682, 210951, 28266, 63299, 127393, 222178, 266606, 64805, 147266, 304372,
    64979, 2508, 280113, 48298, 62303, 50588, 123639, 142294, 142308, 201272, 12302, 150946,
    44661, 1389, 320580, 62106, 27525, 61737, 64901, 61807, 70599, 80414, 53759, 160802, 44815,
    71044, 138739, 44829, 28757, 228322, 112430, 189677, 62155, 64847, 189572, 80751, 46780,
    286926, 69416, 63346, 82056, 46828, 68673, 13100, 101409, 107935, 54454, 14159, 327303,
    288280, 142248, 14986, 126106, 82539, 244265, 65436, 383533, 65203, 15311, 66589, 62320,
    55967, 132149, 65677, 132621, 98379, 170587, 322862, 107561, 37955, 79713, 279581, 11490,
    80603, 39886, 271535, 81051, 2461, 38186, 194008, 62163, 286941, 101170, 236512, 198558,
    62224, 381619, 65317, 200270, 272786, 14933, 169933, 50081, 187108, 13284, 239663, 217723,
    237096, 262333, 375268, 109811, 220516, 153131, 327278, 290889, 31244, 137203, 42817, 65395,
    109576, 143317, 83483, 72475, 139116, 170351, 218306, 369149, 85682, 4406, 159372, 4483,
    110184, 244088, 5477, 117031, 211107, 85707, 168627, 131071, 300656, 132197, 65692, 310278,
    252915, 247139, 132533, 132559, 200615, 244149, 65705, 186434, 55480, 30402, 62492, 113521,
    126389, 137669, 261494, 51244, 63251, 124811, 218546, 123974, 392272, 295417, 353893, 250981,
    69498, 19046, 86596, 65850, 380174, 188695, 63542, 6480, 237695, 241094, 110555, 65916,
    263177, 145861, 288773, 405847, 240015, 142512, 63861, 254120, 87480, 355217, 418461, 22974,
    65962, 238182, 184141, 231947, 373068, 68009, 413571, 232040, 23856, 401592, 24083, 66064,
    47782, 404604, 257761, 240223, 354155, 363542, 232744, 280241, 240229, 353480, 382477, 240266,
    377056, 161171, 62900, 135474, 388013, 391121, 126894, 122597, 334881, 64371, 138622, 422505,
    52482, 66268, 66277, 239393]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [102995, 208468, 266343, 129142, 124482, 34387, 53442, 27184, 351559, 199387, 10380, 66387,
    39418, 43791, 391, 106964, 94468, 49585, 10313, 39290, 128624, 34848, 12258, 211515, 11962,
    69998, 79143, 66361, 136322, 101092, 180161, 93996, 79010, 46081, 272158, 63610, 158141,
    39173, 12957, 235537, 226650, 153522, 302580, 115390, 69442, 95329, 39617, 280365, 149927,
    2373, 12630, 355291, 54366, 13039, 29721, 360436, 81420, 44221, 261390, 195889, 179544, 3223,
    16981, 66617, 405265, 84094, 31829, 127695, 248670, 315770, 230205, 18885, 41487, 313432,
    325900, 264342, 364861, 23984, 291275, 114710, 284157, 156791, 412952, 421364, 156891, 297985,
    25366, 239081, 25707, 162965]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [9963, 37513, 26593, 93908, 94025, 93953, 208468, 129142, 45156, 69998, 239545, 63954, 94212,
    504, 129765, 63183, 293790, 282318, 39569, 39418, 27014, 61585, 42635, 12258, 126953, 139877,
    129717, 34848, 104081, 11057, 369106, 195374, 117890, 53419, 142039, 46081, 42729, 40530,
    140319, 150878, 205838, 67007, 70722, 1801, 13466, 12630, 139404, 200186, 360436, 44221,
    130451, 54556, 209581, 29915, 291023, 140652, 143894, 127627, 198619, 212040, 152510, 131984,
    233917, 167506, 405265, 55352, 98299, 35790, 153522, 14681, 63499, 127695, 390368, 383688,
    133801, 357570, 327791, 247474, 303483, 91277, 347757, 284157, 278714, 421364, 219788, 25366,
    350189, 122758]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [32, 93908, 208468, 266343, 69998, 10300, 124482, 39418, 27014, 37763, 463, 478, 46081, 136322,
    12258, 357215, 235537, 315022, 63183, 504, 53419, 272158, 40530, 158141, 12630, 293261,
    226650, 131920, 302580, 115390, 53786, 95329, 1306, 67007, 1801, 149927, 30802, 211540, 29721,
    101828, 81420, 71905, 54556, 29915, 291023, 226904, 43175, 212040, 131984, 195889, 16981,
    233917, 167506, 66617, 127695, 18885, 19023, 69112, 364861, 232076, 62773, 278714, 156791,
    421360, 156891, 219788, 122198, 25366, 25393, 34012]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [102995, 26593, 93908, 208468, 266343, 93953, 129142, 53442, 45156, 94132, 43791, 129765, 63183,
    391, 293790, 49585, 39418, 69998, 64464, 61585, 175719, 42635, 94006, 39290, 128624, 129717,
    66361, 101609, 12258, 53419, 93996, 79010, 63610, 101092, 158141, 12957, 226650, 131920,
    127695, 142039, 46081, 42729, 69442, 34848, 95329, 70722, 303700, 167021, 49998, 13466,
    195374, 12630, 54225, 54366, 178846, 360436, 81420, 44221, 282116, 235537, 54556, 161959,
    131984, 273426, 179544, 3223, 132143, 66617, 405265, 30334, 55352, 31829, 14681, 18885,
    383688, 133801, 325900, 264342, 23984, 291275, 91279, 174432, 284157, 278714, 156791, 412952,
    421364, 156891, 219788, 135242, 239081, 416803, 366968]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R08.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,7,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,5,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,7,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,5,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (4,0,4) (-4,3,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,3,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,1,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,3,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,1,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (4,0,4) (-4,1,1) (0,1,1) R08.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,7,3) (0,1,1) R08.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,5,1) (0,1,1) R08.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,7,1) (0,1,1) R08.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,5,3) (0,1,1) R08.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (4,0,4) (-4,3,1) (0,1,1) R08.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,3,7) (0,1,1) R08.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,1,5) (0,1,1) R08.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,3,5) (0,1,1) R08.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,1,7) (0,1,1) R08.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (4,0,4) (-4,1,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (4,0,4) (-2,1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-1,-1) (0,1,1) R08.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-3,-3) (0,1,1) R08.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-1,-3) (0,1,1) R08.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-3,-1) (0,1,1) R08.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (4,0,4) (-4,-1,-1) (0,1,1) R08.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-5,-5) (0,1,1) R08.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-7,-7) (0,1,1) R08.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-5,-7) (0,1,1) R08.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-7,-5) (0,1,1) R08.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (4,0,4) (-4,-3,-3) (0,1,1) R08.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-1,-5) (0,1,1) R08.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-3,-7) (0,1,1) R08.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-1,-7) (0,1,1) R08.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-3,-5) (0,1,1) R08.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (4,0,4) (-4,-1,-3) (0,1,1) R08.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-5,-1) (0,1,1) R08.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-7,-3) (0,1,1) R08.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-5,-3) (0,1,1) R08.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-7,-1) (0,1,1) R08.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (4,0,4) (-4,-3,-1) (0,1,1) R08.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (4,0,4) (-2,-1,-1) (0,1,1) R08.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,7,-1) (0,1,1) R08.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,5,-3) (0,1,1) R08.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,7,-3) (0,1,1) R08.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,5,-1) (0,1,1) R08.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (4,0,4) (-4,3,-1) (0,1,1) R08.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,3,-5) (0,1,1) R08.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,1,-7) (0,1,1) R08.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,3,-7) (0,1,1) R08.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,1,-5) (0,1,1) R08.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (4,0,4) (-4,1,-3) (0,1,1) R08.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,7,-5) (0,1,1) R08.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,5,-7) (0,1,1) R08.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,7,-7) (0,1,1) R08.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,5,-5) (0,1,1) R08.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (4,0,4) (-4,3,-3) (0,1,1) R08.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,3,-1) (0,1,1) R08.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,1,-3) (0,1,1) R08.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,3,-3) (0,1,1) R08.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,1,-1) (0,1,1) R08.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (4,0,4) (-4,1,-1) (0,1,1) R08.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (4,0,4) (-2,1,-1) (0,1,1) R08.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-1,7) (0,1,1) R08.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-3,5) (0,1,1) R08.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-1,5) (0,1,1) R08.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-3,7) (0,1,1) R08.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (4,0,4) (-4,-1,3) (0,1,1) R08.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-5,3) (0,1,1) R08.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-7,1) (0,1,1) R08.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-5,1) (0,1,1) R08.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-7,3) (0,1,1) R08.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (4,0,4) (-4,-3,1) (0,1,1) R08.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-1,3) (0,1,1) R08.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-3,1) (0,1,1) R08.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-1,1) (0,1,1) R08.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-3,3) (0,1,1) R08.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (4,0,4) (-4,-1,1) (0,1,1) R08.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-5,7) (0,1,1) R08.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-7,5) (0,1,1) R08.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-5,5) (0,1,1) R08.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (4,0,4) (-8,-7,7) (0,1,1) R08.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (4,0,4) (-4,-3,3) (0,1,1) R08.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (4,0,4) (-2,-1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,0,0) (0,1,1) R08.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,0,0) (0,1,1) R08.union 0 :=
  done0

end Sun273568.Quad.Geo8.R08.NegX
