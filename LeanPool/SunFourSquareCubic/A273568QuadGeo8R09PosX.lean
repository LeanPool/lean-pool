/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R09Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R09.PosX
/-- Packed bitset 0 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask0 : Nat := sunMask% [
  "2cf0e38ad88cf0f08000c88080d188f4c4f6fff0f1ffffff62e2a6ecccccd9c08000c084aee88822f3bfff",
  "ffff00c3cf00c0816ff6e70fc19020d1f12afbaf10f18044c5e4cfcccc20f0a19b999d00f080000080804f",
  "80f0008af130d0ffffff2a22a288c888d5d4cc0210f48fa8f8011f9fffffff200fc0e2afa26644e40f4082",
  "ac99f8622af210f0804481a04c44f4g288/ecf9a9db999dffffff400180400190f11193f331d0ffffffeaa",
  "baafaebaad081804105844445d6401fdfffffff5883f8f081cf6445ccdf51d16233f2622bb273f3b35c05a",
  "ff4c5d4g145/2f8affffddff2f98ff2a88fffedcff7fddff3b8dffffffff6fefffbff9ffaa88ff2a88ff6a",
  "88fffba9ffffffff2aacff2a8aff7ffdfffe88ff2b9fff3fbfffffccff2abfff6eccf22fff3ffffff22fff",
  "2222ff2222ff2f22ffff3bffaffffff262ff2aaeffaefaff2aaafff272ff322g16/22eff6666ff6ff6ff2f",
  "ffffff26ffaf2fff2222ff2f6fff660f0a1fa98add9f1914001f4d11191f89a8af1b0d0fffffff222a2f8c",
  "88fc4e4c4410084ffffff445fdfffffff40fac042c080444fcc4ff09ce055f0622aa2f2f2a2cc99a94444e",
  "caef8abaaf8fc22f48022f08f26f180f2f3aafff1d1ffffff22ffafbbfb99e2f096f2f08426f08022f2bff",
  "fffff22f6e223f08266f4c4aff888f6f5f422faa6f2f2a222f1a066fff522ffa3fffffff1ff88180f83400",
  "f80f40f86f33fd0ffffff222ff2fccf88c48f80001f86040f80f01f9fffffff000fc044dfc4444fc54f4fd",
  "4205ff0ffffff32ffa2115ff144efc564ffe5cedccc44f4e444c4f466e7e6fcc4f6f5f4d4ffffff77f7f7c",
  "eccfccfe4c4ffffff64e4c457dfffffffff4fe6e4fcccec6fe7e64fc4f6f4d5ff67fee6dcfcccffffff44c",
  "4c4ffffffeaf88ff8f8cf40408f6a33aff444cff13fdg13/c8c88fc4efdf40048f4424ff40129fffffff44",
  "46cf40808f4664cfff408fe011ff622aafd8f8ff4041af6444cff2f2abefbaaeeafafb62aaae62a3aef2a2",
  "aef3f2ffffffffeaaaaaeeeaaae2f2aa62a2ae66a2aa62bfbfffffff62a2eae2a2aafffffffff3bb62b3ff",
  "ffffff72f2ab66e7effeeeeeffffffaabfbf22ffb2c88fb8g13/13ff0ffffff3f3fb388cfb8f3bfb3020fb",
  "f040fb0001fbfffffff000ff4008fff444ff40fcfb0201ff0ffffff90ffb0010fb34f5ff424f4a5ffffff0",
  "2ff8400f484447fc4fffffff174d4ffffff2f26f6f8ecacffffff00f48fffffff2236bfffffff2026c4fff",
  "fff546cc40f64842035f4666ee610f4840025afff64f46cf4e5cefccdccfccc4444cf444fc4f444c6f776f",
  "6ffffff6666e6ffffffcfc4c4cc44cc4f44e46456dfffffffc446c444c4cc4444c44f44c6ecddfcf66eee5",
  "4f4f6f445e4444cc431f1ff9f99bf11f39f19119f17119ff1519ff57fdfffffff3333ff99d99ff5d5df111",
  "99fffffff31f39fffffff9113dff3939f555ddf1f519fb151ff333bbf11f19f9999bf5755df2ff1ffaff99",
  "f2ff1ff2f23bfffffffff23bfff71ffffffff3f23bfefe99fffffff2f23fffff99g13/6f6fdfffa19fef6g",
  "17/3bbfffffff2fa3bf7f7ddfedfcfdffffffc6f4d4f445d6e76ff6fffffff776f6ffffffe66ef6ffffffd",
  "5d5d5f544d4c4f5f4c556dfffffffc4f6d4c6f6f6e446d4cf44d4e455f5e6eff6d6f4d4d445f4c444d520f",
  "0a5fffffff0f080000084400180f00082g12/2afff288e8afe08080ffffff0420c040169fffffff0103c10",
  "080804444c49fd999201bf0666ee710f0818001a04444c422f1a1ffffff02f18f1311b10f0182f20582g12",
  "/2f23af8ac988ca8182025184ffffff121f9fffffff4203c002f1ef6667e6ffffff2a33ff222ba292f1800",
  "201a646c5c4e4f4e5dfddddc4f4c4f4c6c64ff5d4f4d4c7f5f4d4ffffff66ffe6ccccccccdccc44c4f444c",
  "4c644d6ffffffff45c6c4ffffff66e6e65fd5d5ffffff66eeef5ff6c454c5e4ffffff64f6f5effefe65f4f",
  "4e444f46465f4f445f6g12/6666f6fdddfdfffffff644f564f4f46456ffffffffeccefc6cc4f4f44ff46f4",
  "4f4ecddfee6eef677f5f7ffffff6444f4ffffff8a99fd82f0d10200d1f64fd5f200d3fbbfd9g12/cac8dfc",
  "a81d10204dd27f2f30212dfffffff42f2d102cfd14646d5afc8db2a1ff1222ff3f2f0f18209f1474cf56ff",
  "6f5cedcdc44f4d4444fd4444fd4f444d6f574d4ffffff66f6f6ffffffc4ccd44465d44444d44456dffffff",
  "f4446d444c4fc444ed46f44d47455f4fffffff4fff4444ff4ddddddaaf8ad8a99ac22f2aa0310a002ffa0f",
  "a00a2fbb8f9ffffff2322a2feeaaac680e00200a60608a00212ffffffff020fe00a88a0464cf40f4fa022f",
  "1f02ffaa213f1f1ffffff6666e622f2e3aabaaf32f2a3a222a3222faffa26a3f3b2f3ffffff6222f3fffff",
  "fefa2a322f2a7f622a322b2bfffffff2222e7a2f2bf6666e72f62a32a37fb766ee732f2a32323a36666f7f",
  "ffffffa98acf9f8f8f4f4e4f401fcf888aef131f1fffffff3f3b3fcfcecg13/404a0f0f2bffffffff212e0",
  "f8c8aff644e4ff40a0f011f0f22fa2f0f1a0f001b8f445e6a8fabdcb98fc20f09c0450945151f7f9889ef1",
  "30d4ffffff2a23bf88cbffc0a0f480409415119508329fffffff0022d422a6bec444f44f44f46413f4afba",
  "be10f0f46003b4c444d4"]

/-- Packed bitset 1 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask1 : Nat := sunMask% [
  "20f0a18ad88cf0f08000c08000c180f4c4f6fff0d0ffffff22e2a2ccccccc0c08000c0848cc88822f2bfff",
  "ffff00c2cf00c08066e6e60fc08020d1f022eaaf10f08044c5e4cccccc20f0a19b999d00f080000080000f",
  "80f00082f130d0ffffff2222a288c888c4c4c40000f48c88f8001f9fffffff000fc022afa24444c40f4080",
  "a899f8222af210f0800001a04444f4g288/e8f9a9db999dffffff400180400180f11193f131d0ffffffeaa",
  "baaeaebaac081804001844445c440139fffffff4003f0f0818f4445c45f51916233f2622ba273f3b34001a",
  "ff445c4g145/2f8affffddff2f88ff2a88ff6edcff7fddff3b8dffffffff6eeeffbf99ff2a88ff2a88ff6a",
  "88fffba9ffffffff2aacff2a88ff7fddfffe88ff2b9fff3bbbff6fccff2a9fff6eccf22fff3ffffff22fff",
  "2222ff2222ff2f22ffff33ff2ffffff222ff2aaeffaefaff2aaaffe262ff2223g15/22aff2666ff6ff6ff2",
  "fffffff22ff232fff2222ff2666ff660f0a1ca988c51f1914000f0511191f8888af130d0ffffff6222a2c8",
  "c88fc4c4c4400084ffffff4456dfffffff40f2c0408080444fc44ff0806011f0622aa272f2a2c889a84444",
  "c4aaf8a9aaf8fc22f08022f08f22f180f2f2a2f3f1d1ffffff22ffafbbf999e2f080f2f08426f08022f29f",
  "ffffff22f2e222f08066f4c4aff88866f5f422faa232f2a222f1a066fff422ffa3fffffff0ff80000f8000",
  "0f80f00f82f13fd0ffffff222ff2f8cf88c08f80000f84040f80f01f9fffffff000fc044cfc4444fc44f4f",
  "c4201ff0ffffff32ffa2111fb1444fc464ffe5cedccc44f4c444c4f466e7e6f4c4f6f5f4d4ffffff77f7f7",
  "ccccfccfc4c4ffffff44c4c455d7dfffffff4fc6c4cccccc66e6e64fc4f464d5ff66eee6dcfcccffffff44",
  "c4c4ffffffca988fc8f88f40008f6223aff444cff13fdg13/c8c88fc4cfcf40008f4400ff40129fffffff4",
  "446cf40808f4444cfff408f6011ff622aafd8f8ff4001af4444cf62f2abeabaaeeafafa62a2aa62a3aaf2a",
  "2aaf3b2ffffffffeaaaaaeaeaaae2a2aa62a2ae66a2aa62bfbfffffff62a2ea62a2aaffffff7ff3bb62b3f",
  "fffffff72f2aa66e7eeeeeeeeffffffaabfbe22ffb2888fb8g13/13ff0ffffff333fb388cfb8f3bfb3000f",
  "bf040fb0001fbfffffff000ff0008fbf444ff40f4fb0201ff0ffffff10ffb0000fb04f4ff420f4a5ffffff",
  "00ff8400f4844465c4fffffff134d4ffffff2f26f6f8ec8cffffff00f48fffffff2236bfffffff0026c4ff",
  "ffff4464c40f64842035f4666ee610f4840025afff64f464f4e5cedcccccfccc4444cf4445c4f444c6f776",
  "f6ffffff6666e6ffffffcfc4c44444c44f44c44456dfffffff4446c444c4c44444c44f44c4ecddfc666ee6",
  "54f4f4f445e44444c431f1bf9b999f11f19f11119f11119ff1119ff575dfffffff3333bf99d99fd5d5df11",
  "119fffffff11f39fffffff1113dff1919f5555df1f519f3111ff333bbf11f19f9999bf5555df2ff1bfafb9",
  "9f2ff1ff2f23bfffffffff23bfff31dfffffff2f23bfafe99fffffff2f23bfbfb99g13/6f67dfffa19f6f6",
  "7g16/2bbfffffff2f21bf7f75dfecfcfdffffffc4f4d4c444d4e667f6fffffff776f6ffffffe666f6fffff",
  "fd5d5d5c444d4c4f4d4c456dfffffffc4f6d4c4c4d4c444d4cf44d4e455f4e66ef6d4f4d4c445f4c444d42",
  "0f0a1fffffff0f080000080000180f00082g12/22fff288c88fc08080ffffff04008000129fffffff0002c",
  "00080804444c49fd9992011f0666ee610f0800001a04444c422f1a1ffffff02f18f1311910f0180f20182g",
  "12/2f23af8ac988c28180020184ffffff02139fffffff0203c002f18f6667e6ffffff2233ff222ba212f18",
  "00201a04645c464f4e5dfdddd44f4c4f4c4c44fc5c4f4c4c6f5f4d4ffffff66e6e6cccccccccccc44c4f44",
  "4c4c444d6dfffffff44c6c4ffffff66e6e65fd5d5ffffff66eeef5ff4c444c5e4ffffff64f4f5eefefe64f",
  "4f46444f46445f4f444f6g12/6666f6fdddfdffffff6444f464f4f46456ffffffffeccefc64c4f4644ff46",
  "f44f4ecddfc666ef675f5f5ffffff6444f4ffffff8a98dd02f0d10200d1f645d5f200d3fbbfd9g12/8ac8d",
  "fc280d10200d526f2f30212dfffffff02f2d1028fd14644d58fc8d9221ff1222af3f2f0d10201f14644d56",
  "ff4f5cedcdc44f4d4444fd44445d4f444d6f574d4ffffff6666f6ffffffc4c4d44444d44444d44456dffff",
  "fff4446d444c4d44444d44f44d46455f4ffffff54ffd4444ff4ddddddaaf8a98a98ac22f2a20200a002ffa",
  "0f200a2fbb8f8ffffff2222a2aaeaaac280a00200a40600a00212bfffffff020fe00280a04644e40f4fa02",
  "2f1f02ffaa213f1b1ffffff6666e622f2a3aabaaf22f2a32222a32223aff222a3f332f3ffffff2222f3fff",
  "fffefa2a322f2a7f622a32232bfffffff2222e322a2af6666e72f62a32233f3666ee732f2a32223a36666e",
  "7fffffffa98acf8f8f8f4f4e4f001f0f888aaf131f1fffffff333b3fcccecg13/400a0f0f2bffffffff002",
  "e0f080aff444e4ff40a0f011f0f22aa2f0f0a0f001a0f444e4a8f8bd8a98fc00f0940000941111f5f8889e",
  "f130d4ffffff2222bf88c8ffc080f400009415119500129fffffff0002d422a2b64444d44f44d42011f4aa",
  "aabe10f0f40001b44444d4"]

/-- Packed bitset 2 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask2 : Nat := sunMask% [
  "24f0e38ad88cf0f08000c08000d188f4c4f6fff0f1ffffff62e2a6ecccccd1c08000c084aee88822f3bfff",
  "ffff00c3cf00c0816ff6e70fc19020d1f122fbaf10f18044c5e4cfcccc20f0a19b999d00f080000080004f",
  "80f0008af130d0ffffff2222a288c888d5d4cc0210f48fa8f8011f9fffffff200fc062afa26644e40f4082",
  "ac99f8622af210f0804401a04444f4g288/ecf9a9db999dffffff400180400190f11193f331d0ffffffeaa",
  "baafaebaad081804105844445d6401fdfffffff5003f8f081cf6445cc5f51d16233f2622bb273f3b35405a",
  "ff445d4g145/2f8affffddff2f98ff2a88fffedcff7fddff3b8dffffffff6fefffbff9ff2a88ff2a88ff6a",
  "88fffba9ffffffff2aacff2a8aff7ffdfffe88ff2b9fff3fbfffffccff2abfff6eccf22fff3ffffff22fff",
  "2222ff2222ff2f22ffff33ffaffffff262ff2aaeffaefaff2aaafff272ff322g16/22eff6666ff6ff6ff2f",
  "ffffff26ffaf2fff2222ff2f6fff660f0a1fa98ad51f1914001f4511191f89a8af130d0fffffff222a2f8c",
  "88fc4e4c4410084ffffff445fdfffffff40f2c042c080444fcc4ff09c6055f0622aa272f2a2cc99a94444e",
  "caef8abaaf8fc22f48022f08f26f180f2f3aafff1d1ffffff22ffafbbfb99e2f096f2f08426f08022f2bff",
  "fffff22f6e223f08266f4c4aff888f6f5f422faa6f2f2a222f1a066fff522ffa3fffffff1ff88100f83400",
  "f80f40f86f33fd0ffffff222ff2fccf88c48f80001f86040f80f01f9fffffff000fc044dfc4444fc54f4fd",
  "4205ff0ffffff32ffa2115ff1446fc564ffe5cedccc44f4e444c4f466e7e6f4c4f6f5f4d4ffffff77f7f7c",
  "eccfccfe4c4ffffff64e4c457d7ffffffff4fe6e4fcccec6fe7e64fc4f6f4d5ff67fee6dcfcccffffff44c",
  "4c4ffffffeaf88ff8f8cf40408f6233aff444cff13fdg13/c8c88fc4efdf40048f4424ff40129fffffff44",
  "46cf40808f4664cfff408f6011ff622aafd8f8ff4041af6444cff2f2abefbaaeeafafb62a2ae62a3aef2a2",
  "aef3f2ffffffffeaaaaaeeeaaae2f2aa62a2ae66a2aa62bfbfffffff62a2ea62a2aaffffff7ff3bb62b3ff",
  "ffffff72f2ab66e7effeeeeeffffffaabfbf22ffb2c88fb8g13/13ff0ffffff3f3fb388cfb8f3bfb3020fb",
  "f040fb0001fbfffffff000ff4008fff444ff40f4fb0201ff0ffffff10ffb0010fb34f5ff424f4a5ffffff0",
  "2ff8400f484447fc4fffffff174d4ffffff2f26f6f8ecacffffff00f48fffffff2236bfffffff2026c4fff",
  "fff5464c40f64842035f4666ee610f4840025afff64f464f4e5cefccdccfccc4444cf444fc4f444c6f776f",
  "6ffffff6666e6ffffffcfc4c44444cc4f44e46456dfffffff4446c444c4cc4444c44f44c6ecddfcf66eee5",
  "4f4f6f445e4444cc431f1ff9f99bf11f39f11119f17119ff1519ff57fdfffffff3333ff99d99ff5d5df111",
  "19fffffff31f39fffffff1113dff3939f5555df1f519f3151ff333bbf11f19f9999bf5755df2ff1ffaff99",
  "f2ff1ff2f23bfffffffff23bfff71ffffffff3f23bfefe99fffffff2f23fffff99g13/6f6fdfffa19f6f6g",
  "17/3bbfffffff2f23bf7f7ddfedfcfdffffffc6f4d4f445d6e76ff6fffffff776f6ffffffe666f6ffffffd",
  "5d5d5f544d4c4f5f4c556dfffffffc4f6d4c6f6f6e446d4cf44d4e455f5e66ff6d6f4d4d445f4c444d520f",
  "0a5fffffff0f080000084400180f00082g12/22fff288e8afe08080ffffff0420c040169fffffff0103c10",
  "080804444c49fd9992013f0666ee710f0810001a04444c422f1a1ffffff02f18f1311b10f0182f20582g12",
  "/2f23af8ac988c28182025184ffffff121f9fffffff4203c002f1ef6667e6ffffff2233ff222ba212f1800",
  "201a64645c464f4e5dfdddd44f4c4f4c6c64ff5d4f4d4c7f5f4d4ffffff66ffe6ccccccccdccc44c4f444c",
  "4c644d6ffffffff45c6c4ffffff66e6e65fd5d5ffffff66eeef5ff6c454c5e4ffffff64f6f5effefe65f4f",
  "46444f46465f4f445f6g12/6666f6fdddfdfffffff644f564f4f46456ffffffffeccefc64c4f4f44ff46f4",
  "4f4ecddfe666ef677f5f7ffffff6444f4ffffff8a99fd02f0d10200d1f64fd5f200d3fbbfd9g12/cac8dfc",
  "281d10204dd27f2f30212dfffffff42f2d102cfd14646d5afc8db221ff1222ff3f2f0f10201f1474cf56ff",
  "6f5cedcdc44f4d4444fd4444fd4f444d6f574d4ffffff66f6f6ffffffc4c4d44465d44444d44456dffffff",
  "f4446d444c4fc4446d46f44d47455f4fffffff4fff4444ff4ddddddaaf8ad8a99ac22f2aa0310a002ffa0f",
  "200a2fbb8f9ffffff2322a2feeaaac680e00200a60600a00212ffffffff020fe00280a04644f40f4fa022f",
  "1f02ffaa213f1f1ffffff6666e622f2e3aabaaf32f2a32222a3222faff226a3f332f3ffffff6222f3fffff",
  "fefa2a322f2a7f622a32232bfffffff2222e722f2bf6666e72f62a32237fb766ee732f2a32323a36666f7f",
  "ffffffa98acf9f8f8f4f4e4f401fcf888aef131f1fffffff3f3b3fcfcecg13/404a0f0f2bffffffff212e0",
  "f0c0aff644e4ff40a0f011f0f22fa2f0f1a0f001b8f445e6a8fabdcb98fc20f09c0450945151f7f9889ef1",
  "30d4ffffff2223bf88cbffc0a0f400409415119500329fffffff0022d422a6be4444f44f44f46413f4afba",
  "be10f0f46003b44444d4"]

/-- Packed bitset 3 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask3 : Nat := sunMask% [
  "bffbffbffffffffbfffffbffbffbg47/bffbg11/bffbg17/bg38/9fbfddg12/9g15/dg22/ddf9fbffdfffd",
  "fd9fffdg22/dg11/dfdffffffdfffffdffdg302/dfffddg12/dffbdffff9dg24/bfffddfffffddfffddfdf",
  "ffdfffffffdffbfbfffffffffdfffffbfbg18/dffdg155/bffffffdg17/dffffdg28/bdffffbbdffffddff",
  "fbfdg15/bfffffffdffff9dffff9g26/bg11/bfffffffbg47/bfffffbg21/bg197/bfffffbg11/bg29/bff",
  "ffbg18/bg17/bffffbg11/bffffffbg49/bg41/bg11/bg14/dg41/dg46/dg16/dg18/ddg17/dg15/dg19/d",
  "g159/bffffbg11/bbg11/bg25/bffffffffbfffffbg18/bfbffbg17/bbg34/bg59/bffffffffdffbg14/dg",
  "20/bffdg11/dg129/dg17/dg180/dg28/dfffffddg17/dg28/ddg22/dffffffffbffbffffffdg22/bg23/b",
  "g150/dfffffddffffffdfffdfffffffdffffdg10/dfdfffdffffffdffffffdffffddffffdg171/bfbfffbf",
  "ffffddg22/9dffffddffffffdg10/dg12/9g21/bfffffffbg29/dg21/dg23/dg13/dfffdg19/dg35/dfffd",
  "fdg156/dffffdbffffbfffbfbg10/dfffffdg16/9dfffffdg10/bff9fbfffffffffdg20/9dbfffff9bfbff",
  "bfffffddffffdg150/bffbffffffffbffffbfffbffbg41/bffbfffffffbg17/bbffffbg11/bfffbfbg30/b",
  "g17/bg41/bffffffffbfbg12/bffbffbg16/bg104/bffdg38/bfffffbffffffffdfffffdg150/"]

/-- Packed bitset 4 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask4 : Nat := sunMask% [
  "g24/bg53/bg11/bg63/dg52/ddfbfbffffffdffbg26/dg11/dg17/dg320/dfffdfffffdg28/ddfffffdfff",
  "fddg13/dg14/dg26/dffdg155/bffffffdg17/dffffdg28/bdffffbbdffffddfffbg17/bg12/9dffff9g38",
  "/bg61/bg225/bg11/bg53/bg17/bg115/bg151/dg34/dg179/bg29/bg59/bffffbg17/bbg94/bg11/bg180",
  "/dg17/dg180/dg34/ddg47/dg22/dg11/bg29/bg425/bfffffddg23/dffffddg52/bg59/dg101/dg186/dg",
  "23/dfffffdg10/bffbfbfffffffffdg20/9dfffffffbfbfffffffffdg158/bffffffffbg11/bg41/bffbg2",
  "6/bg71/bg50/bg14/bffbffbg163/bfffffbg165/"]

/-- Packed bitset 5 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask5 : Nat := sunMask% [
  "fffbffbffffffffbffffffffbffbg50/bg11/bffbg17/bg38/9fbfdg13/dg39/dfffbfffffffff9fffdg43",
  "/dfffffdg305/dfffdg13/dffbdfffffdg28/ddfffffdffffddfffffdfffffffdffbg38/dg158/bffffffd",
  "g17/dffffdg28/bdffffbbdffffddfffbg17/bfffffffdffff9dffffdg38/bg299/bg29/bg23/bg41/bg91",
  "/bg151/dg214/bffffbg24/bg34/bg24/bffffbg17/bbg94/bg11/bg379/dg34/ddg46/ddg41/dg448/bff",
  "fffdg29/dg53/bg59/dg288/dg29/dg13/9fbg30/9dfffffffbfbfffffffffdg305/bg17/bg41/bg23/bff",
  "bffbg163/bfffffbg165/"]

/-- Packed bitset 6 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask6 : Nat := sunMask% [
  "g207/dffdfbffffffdff9g26/dg11/dffffffffdfffffdg323/dffbdfffffdg28/ddfffffdffffddg13/dg",
  "14/dfffffbg20/dg165/dg17/dffffdg28/bdffffbbdffffddfffbg17/bg12/9dffff9g38/bg83/bg203/b",
  "g11/bg29/bg23/bg17/bg23/bg91/bg132/dg18/dg34/dg209/bg34/bfffffbg18/bffffbg17/bbg94/bg1",
  "1/bg180/dg198/dg28/dfffffddg47/dg34/bg29/bg23/bg150/dfffffdfffffffdg27/dfffffdg13/dg19",
  "5/dg23/dfffffdg112/dg23/dg264/dg22/9ffffffdg10/bff9fbfffffffffdg20/9dfffffffbg11/dg158",
  "/bffffffffbg53/bffbg26/bg20/bg50/bg50/bg14/bffbffbg163/bfffffbg165/"]

/-- Packed bitset 7 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask7 : Nat := sunMask% [
  "fffbg11/bffffffffbffbg50/bg11/bffbg17/bg38/bfbfddg28/dg23/dfffbffdfffffdbfffdg36/dg318",
  "/dfffdg13/dffbdfffffdg29/dfffffdfffffdfffffdfffffffdffbg38/dg158/bffffffdg17/dg33/bfff",
  "ffbbdfffffdfffbg25/dffffbdg31/bg11/bg281/bg17/bg34/bg18/bg22/bg11/bffffffbg49/bg41/bg2",
  "6/dg124/ddg213/bg29/bg25/bffffffffbg24/bfbg21/bg94/bffffffffdffbg14/dg35/dg328/dg35/dg",
  "47/dg31/bfffffffffdg576/dg59/dg23/dg35/dg173/bg60/bfbg30/bfffffffbbfbg168/bffffffffbg1",
  "1/bg41/bffbg26/bg53/bg17/bg41/bg10/bg12/bffbffbg169/bffffffffdg156/"]

/-- Packed bitset 8 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask8 : Nat := sunMask% [
  "bffaff9ffa9ffffabbdfeedc9ffbdfffeefefffaf9ffffffffeffeffffffdffff9ffeedcffeedcbffbffff",
  "ffff9febffbfff9bfffeff9febf9bffffbffffff9ffb9fdffffcdfffddffffff9fbbdffffbefffefcf9fff",
  "dfffafeg13/bfabefffffffdfffcfffffffffefff9fbfffffffffbfefffffafefffefef9febcfffffffffa",
  "bff9ffbefdfffffdg299/dfbf9fffffffdfffccdfff9fffbfdbffffd8ffffffffafabffffeadfaf89ffefc",
  "cffefdedg11/dfeff8g16/d9fffffeffafbfffffffdg158/aefffffdfffffbffffecfffffdfffffdfffbbd",
  "g10/effffffdfffbbffffeecfffeecg15/ebffffafafffffdfffeb8g10/bfffffecg165/bfafffffbfdfef",
  "ffdfbf9fffffdfffbfdfffffffffbfafffffdfffffdfffefffffffffdg19/efffffeg17/afbfffffafdfff",
  "efdfffffbffafffffefffffefafffeffbffbg11/bfbffffffbfffffbffbfbfffafffffefeffffffbffafff",
  "fffffbffefafffffafffffdbffbf9fffffefffag13/cg154/efffffefffffffffeefeffffffffeefefffeg",
  "17/efeffeeg10/eefeg14/eeffffefeeffeffeffeeg17/eg23/eefffffffdfeecfffffffffeecfffffdg13",
  "/dffedg15/eefffffeg11/effdfefcfdfeedffffecfffffffffeg13/eg10/affffbaaffffaffffefeefffb",
  "bfffabeefffag10/aaaefffeeafffbabffeeeeffefeg15/eafaffafaafffffffffbbbffbbg11/aafffffeg",
  "19/bfffffffeffeg14/bff8ffffffbfbffbfffffaffffffffefffffeffc9fbfffffffffdfeffcbfafffdff",
  "ffcffffffbfbffaffffff9fffffdg11/bffeffffffffbffffefffffcg17/eg15/efefffffffffeffffffff",
  "bfbeffffffffbfeefeffffffdfeefcffffffffbffeffeefeg17/dfffeefffffcffffeeeffeedfffffdfffe",
  "edeg26/eecfffeecg10/eg10/eeffffffdfffefccffeeeffffffeffeffefffeffffffecffffddg54/dg35/",
  "dg17/dg17/dg11/dffffffffbfffffb9ffffbg16/bbfffffbg10/bbbffffbg40/bf9g46/eg11/efeffeffe",
  "g15/efeg18/dffffdfffefcfffffcdg14/efeffffffffeeffdfeefdffffffffeffedffefffffffcdfffffb",
  "ffag11/eaedfffccfffb9ffffaceg12/bfffffdffaeffffa8dfffffffffeccdffeffffffff9ffffd9fff9e",
  "dfffce9ffbdfbffffefffffffffa8fdfffecffffddfffbag22/bbfffffeag15/bafffffeaffffabffffedg",
  "23/8ffffefffffeefffffffffbfffffbfafffbag16/eefdfffdffffeeg16/ecfffffdcg12/dffecfdffecd",
  "ffeffdffeecedffeffffffffdfeefdffffffffeeeedfffddfffffffffefffffecfdfffecfffffffffeffff",
  "fefffffffeffeefdffffffffeg18/efeg14/eefdfffffcfffeg10/eefcffeffeffeffcffeeg10/eefeg17/",
  "dg12/bffaffdfeeddffffdfffaadbffbfd9g12/dffaffdfabd9ffefddfffeff9fbag14/9ffffbdfeedfbff",
  "bdfbfbffbfffffbfffeffdffffddffffdfffeffdffeffffffffdfefdedfffdfffefdefffedeg18/dfeedff",
  "fefdeffffdedffeffffffffdffefefffffedfeedeffeefffffffeg12/dffffedfffdg148/eefbffaafffff",
  "ffffeeefffffbffffffbfffffbg20/ebabffffefffeeefbffbffffffffbffbffbfffbfffefefffeeefbfff",
  "fbffffffbffaafffffeg15/bfaffffffaffffeeffffffffefeeg16/bbffffeeg14/efeg18/cffffffffefe",
  "cg11/bffefbbg11/cg150/"]

/-- Packed bitset 9 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask9 : Nat := sunMask% [
  "fffbff9ffbdffffbffffffff9ffbdg31/dg15/ddbg11/9ffbg17/bfdg12/9ffbffdffffddfffddffffff9f",
  "bg15/dg35/dg17/9g11/bfffffffbfffffffffbg17/9fffffdfffffdg299/dfffdg23/dg25/dfbfdfffffd",
  "dffffdfdg11/dg31/bfffffffffdg158/bffffffdg17/dfffffdg27/bbffffffdfffffdg21/bfffffffdff",
  "ffbdg343/bg29/bg23/bg11/bg10/bffffffbffffbg465/bffffbbg23/bg29/bg29/bfbffbg17/bbg11/bg",
  "26/bg64/dbfbg14/dg11/dg18/9fffffdg118/dg35/dg652/ddg12/dffffdg10/dfdfffdg19/dffffdffff",
  "ddg71/dg23/9g29/bg89/dg23/dg204/bffbg46/bbg14/bfbg27/bffbfffffffbfffffbg42/dfffdfffffd",
  "g25/dfffdfffffdfffffffdg11/dg15/dg31/dfffdg151/bffbg80/bffbffbg29/bffbg31/bg89/dg17/bg",
  "162/"]

/-- Packed bitset 10 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask10 : Nat := sunMask% [
  "ffffffdfffdg13/9ffbdfffeffffffefdffffffffeg14/bffefddffeeddfffbffffffff9ffbffbffffbfff",
  "eff9ffbf9bffffbffffff9fffdg11/ddffffffdg17/dg83/dg17/dg311/dfbfdg17/dfffbfdffffffeffff",
  "ffffafebffffffffafefffefefffffdg13/dffff9g16/d9g177/effffffdg17/dfffffdg23/dfffbbffffe",
  "fcfffeecg29/dfffebcg10/bg174/eg13/dfbg25/eg15/eg61/eg16/efffffefffffeg32/bfffffbffffff",
  "ffbfffffffefffffffffaffffffffbg10/bfffffdfffff9fffffffffag196/eefefffeg22/eg11/effeg29",
  "/effeeg41/eeg22/ecg19/dg19/effffffeg14/dfffdffffedg40/effffbaeg16/bffffabeefffeg10/aae",
  "efffffffffbebg27/bfbfffffbg11/bffbg12/beg25/bg28/cffffffbg25/effcg17/dg11/cg11/bffffff",
  "dg17/bg11/bg67/bfffffffffbg25/bg30/eg24/dfffffdg29/efffffeg10/eg24/ecffeeg13/eg16/ddg5",
  "4/dg35/dg17/dg85/bg96/eg11/efeg21/efeg35/eg32/eeg14/dg10/effffffbg14/eeeg15/aeeg27/beg",
  "10/eceg12/dfffff9fffdfffffeefffbdfbg14/bcffffffeffffddg35/bg29/bfffffdg23/9g54/dfffdg2",
  "3/cffffffcg22/eg12/eg12/dffffdg10/eedfffddg16/cffffffeg59/eg14/effdg23/dg11/cffeg14/eg",
  "17/dg33/bdbfffffdg28/ddfffffffffbg24/dffffbdffffffbfffffbg17/dfffefffffeg14/dfffdfffef",
  "defffefeg26/efdeffffdefffeffffffffdg14/edefffeg30/dg148/effbffaeg53/ebffffeffffeeg13/b",
  "ffbffbg17/bffffbg32/bfeg21/efeeg38/efeg18/dg10/edg29/eg150/"]

/-- Packed bitset 11 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask11 : Nat := sunMask% [
  "fffefffffefffffeg12/dg12/dffffffffeg14/dffffffffeeg37/dg28/ddffffff9fbg41/efffffffffdg",
  "13/eg15/bg17/9febg11/bff9ffbg308/dfbfdg23/dffffff9ffffffffefeffffffedfafcfffefcdffffdg",
  "13/dffff9g16/d9ffffffffbg168/affffffdg17/dfffffdg23/dfffbbffffeecfffeecg23/efffffdfffe",
  "bcg17/cg318/eg36/bg35/bg10/afffffdfffff9g207/eg23/eg16/eg25/efffffffffeeg179/affffbbeg",
  "16/bfffffbeefffbg10/efeefffffffffbebffeeeeffefeg16/bfbg20/bbg11/bffffffeg19/bg61/effcg",
  "17/dg11/cg18/dg20/eg53/efefffffffffeg35/efcg15/efeg17/dfffeg65/eeg35/eeffeeg13/eg165/b",
  "g29/bfffffbg17/bg89/eg73/eg32/eg26/eg21/efeg36/dffeg17/eccg12/dffffddfffdeffffeeffffdg",
  "24/effffddg34/eeg23/efffffbffffedg23/9ffffefffffeeg17/affffeg67/dg22/eg12/dffffdg10/ef",
  "dffffdg22/eeg23/eg35/eg14/eg32/eg23/eg30/bffag18/dfffbffdg15/bffdfabddffefddfffeffffbg",
  "15/9ffffffffedfbffbdfbfbg21/dffffdfffefffffeg18/dfffffdeg32/efdeg18/dg10/efffedffffeg1",
  "79/effbffaeg53/ebffffeffffeeg13/bffbffbfffffffffeffffeeg13/bffbeg23/eg23/eeg23/eg46/ee",
  "g180/"]

/-- Packed bitset 12 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask12 : Nat := sunMask% [
  "ffffffdfffdffffbbbffffff9ffbdg21/efffffffffdg13/eeddbffbffffffff9ffbfffffffbffffff9feb",
  "f9g12/9fffbffffffddfffdfffffff9fbfdfffffefffffff9fffdfffffeg25/dfffdfffffffffefff9g11/",
  "bg17/9fefdg13/9g11/dg299/dfbf9g23/dfffffdfffffffffbfbbffffeadfaf8fffefceffffdfdg11/dg2",
  "8/eg12/dg158/effffffdg17/dfffffdfffffdg21/bbffffeecffffecg23/bfffffffffeb8g10/bfffffeg",
  "326/bg29/bffffbg11/effffffbg22/bffffffbffffbfffffeg17/eg183/efefffeg19/eg14/effeg32/ee",
  "g179/effffbag17/bfffffbfeg23/afffbg29/bfbg33/eg26/bg35/bfbg17/efffffeffc9fbg14/dg23/af",
  "fffffdfffffdg158/eg11/eeeg15/efeg27/effffeeeg10/eg28/eeg10/effefffeg168/bg39/bfbg94/eg",
  "35/eg70/eeg10/effffffefffffffeffffffbg15/bg11/bffffbg29/b9g11/dg13/bg17/dffbdg19/dffff",
  "dffffddg154/dffffeg18/dfffffdg27/effdffeedeg17/dg16/ddfffffffffefffffefffffffcffffffff",
  "fefffffeg41/efeg14/eefffffffefffeg28/eeg10/eefeg33/bg95/bfffffffbfffffbg21/efffffeg14/",
  "dfffdfffffdefffeg30/defffffedffeffffffffdg19/eefffffffeg12/dffffedfffdg148/effbffabg17",
  "/bg45/eeefbffbffffffffbffbffbfffbg25/bffeag21/bfbffffffag16/eeg16/bbffffeg17/eg45/efbg",
  "12/cg150/"]

/-- Packed bitset 13 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask13 : Nat := sunMask% [
  "g145/bffff9bbg15/dffffffbfbg26/ddfdffdfbbfffffdff9g11/bbfffffbbfffffffffbffbfffdb9fffb",
  "ffff9df9ffddfdfffdfdg296/dfbfdg18/bffffdffffffdg18/dfbfdfdfbfddffffdfdfbfffffffffdffff",
  "bffbg13/d9ffffffffbfffffffffdg156/bfbffffffdg17/dffffddg20/bfffffbb9fffbb9dffffddg20/b",
  "bfffffffdffff9dffbf9g11/dg19/bffffffbffffbg11/bg24/bbg65/bfffbg167/bffffffbffffbffffff",
  "bfffd9g24/bbffdfffffdg13/bg17/bbffdbffffddbfffd9ffffffbbg15/dfffffdfbfffbg11/bfffffffb",
  "fffbg35/bfbbg11/bg10/bfffbg19/bfffbg11/bg53/dg15/dg15/dffddg17/dfdg17/dg11/dfdfdffffff",
  "fdfdddg145/bfbfbffbg22/bfbg23/bfffffbfbfbbbg23/bfbfbbffbg14/bbg11/bfbg18/bfbfffbg28/dg",
  "20/bffbg11/dffbfffffffff9dfffdg19/dg10/9ffffdddg34/dffffdg39/dg37/dfffffffffdg11/dfdff",
  "fdfffffdfdg145/bffffbfbfffbg11/bfffdffbg23/dfdfffffddfb9bdffffffffbg11/b9fffffbffdffdf",
  "fdfbffddfbbfffffbbffffdfdfffdfdfffffddffffbffffffdg22/bg23/bg146/ddfdddffffddfdfffddff",
  "fdffffffffdfffdfffffffdffdfdffddffdfdffffffffdffdfffdfdfdddfdfdg29/dg24/ddfffffdg11/df",
  "fddg12/ddfffdddffffffffdfdfffdffdg11/dfffdddfffffdffddg29/bg41/dg23/9g29/bfffffbg11/dg",
  "33/dg20/dffdffffffffdffffdfffdffdg11/dffffdg35/ddffdg158/bfbfffbffbg15/bffdffffffdg13/",
  "bf9ffdbb9ddg12/9fbfdfffffffdffffd9bffdfffffddbff9dfbbbfffbbg10/dffffddffdfdg294/bbg16/",
  "bbg39/bg24/bbfbffbbg10/bffbfbg12/bffbfbg19/bg23/bg23/dg17/dg17/bg23/9bg171/"]

/-- Packed bitset 14 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask14 : Nat := sunMask% [
  "g152/bg54/dffdfbffffffdff9g38/dffffffff9fffffdg309/dg23/dg27/bfdfdfbfdfffffdg13/dfffff",
  "ffbg23/bfffffffffdg165/dg17/dffffddg27/bdffffffdg27/bg12/9dffff9g38/bg287/bg15/dg25/bf",
  "ffffffffdg13/bg17/bfffdg11/dfffffffbg103/bg359/bg24/bg23/bg10/bg29/bg17/bbg34/bg53/bg1",
  "7/bg180/dg198/dg34/ddg35/dg10/ddg64/bg23/bg150/dfffffdfffffffdfffdg29/dg13/dg93/dg13/d",
  "fffffdg15/dg19/dg188/dg23/dg17/dg224/bg21/dg22/9fffffddg15/bfffffffffdg20/9dfffffffbg1",
  "1/dg389/bfffffbg29/bg133/bg171/"]

/-- Packed bitset 15 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask15 : Nat := sunMask% [
  "g175/bfbg27/dfdg11/dg15/bfffffbg13/bfffdfdfffbffff9dfdffddfffffdfdg296/dfbfdg23/dfffff",
  "fdg20/bfdfffffddffffdg13/dffffbg17/bffffffffbfffffffffdg156/bffffffffdg17/dffffddg20/b",
  "fffffbb9fffffddg26/bg13/bg17/dg314/bffffbg10/dg25/bg45/dbg11/bg23/dg191/dg15/dg18/ddg1",
  "9/dg17/dg23/dfdddg152/bg24/bg23/bfffffbfbg35/bg14/bbg13/bg24/bg64/dg13/dfffdg19/dg10/d",
  "ffffdfdg79/dg47/dg198/dg28/dfffffddffffdg30/dg40/ddg11/dg22/bg23/bg147/dfdfdfffffdffff",
  "fdg13/dfffdg19/dfdffffffffdffdfffdffffddfdg56/dffffffdg11/dffddg12/ddfffddg18/dg11/dff",
  "fdddfffffdffddg71/dg23/9g29/bfffffbg11/dg54/dg16/dg23/dg35/ddg167/bffbg15/bffdg20/bf9f",
  "ffbb9dg15/bfdg13/9bffdfffffffbfffffbbbg15/dfffffdffdg296/bbg17/bg39/bg24/bbfbffbbg28/b",
  "ffffbg19/bg65/dg17/bg23/9g172/"]

/-- Packed bitset 16 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask16 : Nat := sunMask% [
  "g175/bfbg27/dffffdffffffffdff9g18/bg17/db9fffbffff9dffffddfdfffdfdg298/bfdg18/bffffdff",
  "ffffdg20/bfdfffffddffffdfffbg14/bg26/bg175/dg17/dffffddg20/bffffffbfffffffdg27/bg12/bf",
  "ffbf9g31/bffffffbffffbg11/bg24/bbg65/bfffbg179/bg10/ddg70/dbg11/bg29/dg437/bffbg24/bg2",
  "3/bfffffffbg32/bffbg14/bbg13/bg24/bg52/bg11/dg12/9dg23/dg10/9ffffdfdg79/dg47/dg13/dg16",
  "4/bfffbg15/dg35/dffffdffffffffbg21/dfffffffbg68/bg23/bg147/dffddffffddffffffdfffdfffff",
  "fffdfffdg19/dfdffffffffdg11/ddfdfdg29/dg24/dffffffdg11/dffddg12/ddfffddg18/dg11/dfffdd",
  "dg39/bg41/dg23/9g29/bfffffbg11/dg95/dg35/dg162/bfffffbffbg15/bg23/bf9fffbffdg15/bfdg13",
  "/9bffdfffffffbffffffbbg15/dfffffdg468/bg59/bg196/"]

/-- Packed bitset 17 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask17 : Nat := sunMask% [
  "g150/9fbg15/dg35/dffdffffbffffffdff9g19/bg18/dffffffffdfffffdg305/dfffdg23/dg25/dfbfdf",
  "ffbfddffffdfdg11/dffffbffbg14/bffffffffbfffffffffdg158/bffffffdg17/dffffddg27/b9ffffbb",
  "dg27/bg12/9dg43/bg287/bg11/bfffdg25/bg23/bg21/dbffffdfbfffd9ffffffbg16/dg11/bg11/bg50/",
  "bg11/bg14/bg23/bg81/dg18/ddg53/dg159/bffffbg24/bg23/bfffffbffffbbg23/bfbffbg17/bbg32/b",
  "fbfffbg49/bg14/dffbg14/dg30/dffffddg128/dg198/dg28/dfffffddg46/ddg34/bffffffdg22/bg23/",
  "bg306/ddg12/dffffddfffffffffdfdfffdg19/dg82/dg23/9g29/bg51/dg23/dg13/dfffdg19/dg35/dg1",
  "68/bffbg18/dg22/9ffdff9dg13/9fbg27/bff9dfffffffbg11/dffffdg300/bg17/bg65/bffbffbg335/"]

/-- Packed bitset 18 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask18 : Nat := sunMask% [
  "ffffff9ffb9ffffbbbffffff9ffbdffffefeg14/eefeffffffdffedfffffffffeed8bfffbfffffff9ffbff",
  "fffffbfffeffdfeb9bfffbffbffbbfdfffffdffffedfffddffffffbfbf9fbfffbfffffffbfffbfffffefff",
  "ffdg15/efffffffdfffbfffffefffbfff9fffffffbfffffffffbfffefffffff8g23/ag301/dffb9g13/dff",
  "bdffffbdg16/bbbffffeadffb8fffff9effffdedfffdfffffffdffbffffffdg18/effffbfffffffdfffeff",
  "fffdg148/aafffffdg17/dfffffdg16/eg10/bbffffaa9ffffecfffbg19/bfffffdfffeb8g17/eg11/dfbg",
  "11/bg37/affeg20/eg35/eg11/effeg11/eg154/afbg17/bfffbfffffeeg16/afbffffbg10/beffffffbff",
  "fbg17/bbffffeeffffabfffffebfffaeg18/bffffbg10/baffffffdfbf9g19/bfaffaffefdadfff9fbfbff",
  "effffbaffffdfffffff9ffff8dfffdfdfeg27/dffffddfffddffffeg10/efeg15/efeg23/eg14/efeeg26/",
  "effeffeeg179/affffbbg16/bbfffffafeg20/effafffbffffbbg23/afag21/bg11/eg26/bfffbag30/bfb",
  "fbbbfeffaffffffffafbfffefb89fbfbg12/cffffffdffffcffefbdfffff8ffffffdfffffdfffbg10/eg13",
  "/eg32/eeffffeffefffffffffeg23/effffffffdfeefcg11/eg23/dg288/bg11/bg37/bfbfffeg19/bg70/",
  "eg89/efeffffffffeefeffeeg10/effffffefffffffeffffffbffbbg21/bfbfffffdg13/bffffbffffffff",
  "bb9g11/d9ffffbfffffffbffbfdffffffdfffdddffbd9fffff9g12/dfffbdfffffdg154/dffffeg18/dfff",
  "ffdg27/eefcffeeceg17/cfffffffffeeeffffddffffffffefeffffeffffffecg162/bffbfbg44/bg14/bb",
  "fbg30/bfffffffbbfbffbfffffffffbg11/effdffedffffeffffffffdfffdffffedfffffdg29/defffffed",
  "fffdfffffffdffefefffffffffefefffedffffffeg12/dffffedfffdg145/bffeebbffabffffeffffffffb",
  "fffbg34/effbfffffffefabffffbfffffffbffbffbfffbg28/eeg21/babffffafag15/eeeg15/bbfffffeg",
  "16/ea9g15/afeffffffffeeedffeaabfffbf9ffafag10/bfcg150/"]

/-- Packed bitset 19 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask19 : Nat := sunMask% [
  "g15/bbfffffffbffbg54/bfffffffbg20/bg38/bfbf9g29/dg23/dg13/bfffbg17/bg337/dffb9g13/dffb",
  "dffffbdg29/9fffff9fffffdfdfffdfffffffdffbg38/dg159/bfffffdg17/dg33/bfffffff9fffffdfffb",
  "g19/bg11/9g31/bg11/bg281/bg17/bfffbg25/bffffbg10/bfffffffbfffbg17/bbg11/bffffffbfffbg3",
  "6/bg41/bg35/9g339/bffffbbg23/bg25/bg33/bfbg21/bg96/bfffffffffbfbg12/dg23/dg456/bg11/bg",
  "597/dfffffdg30/dg23/dg342/dg17/dfffdfffffdg35/dfffffffdfffdfffffffdg41/dg161/bffbbg13/",
  "bfffbg37/bfffffffffbbffffbfffffffbffbffbfffbg52/bbffffbg60/bdg15/bg23/bffffbfbg163/"]

/-- Packed bitset 20 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask20 : Nat := sunMask% [
  "ffffffdfffdg13/9ffbdffffefeg28/dfffffffffeedcg12/9g10/bffffffdfebfbg18/dffffedfffdffff",
  "fffbfbfdg13/bfffffffffefffffdg23/dfffffffffefffbg11/bg21/cg325/dffb9g13/dffbdffffbdg23",
  "/eafffb8fffff9effffdedg11/dffbg25/eg171/eefffffdg17/dg33/bffffffe9ffffecg23/bfffffffff",
  "ef8g29/dg295/bg17/bg29/bffffbg11/effffffbg22/bg11/bfffffebffffeg18/bg16/eg38/effafffff",
  "fbffffeg18/bg46/dfffffdffffeg28/efeg23/eg14/eg35/eeg179/effffbbg17/bfffffbfeg20/effaff",
  "fbfffffbg23/afag33/eg31/eg38/effag14/effedfbg14/cg23/8ffffffdfffffdg28/eg38/effeg59/eg",
  "23/dg435/eg89/efeg14/eeg10/effffffefffffffeffffffbg27/bfffffdg29/dg11/dg13/bffbg14/dff",
  "bdffffff9g12/dfffbdfffffdg154/dffffeg18/dfffffdg28/efcffeedeg17/cg28/effffefffffffcg29",
  "7/effdffefffffeffffffffdfffdfffffdfffffdg29/defffffedg11/dffefeg15/efffffffeg12/dfffff",
  "dfffdg149/efbffabg17/bg34/effbfffffffefeg13/bffbffbfffbg28/eeg21/bfbffffffeg16/eeg22/e",
  "g17/eg18/eg23/9ffafag12/cg150/"]

/-- Packed bitset 21 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask21 : Nat := sunMask% [
  "ffffffbffbbffffbbfffffffbffbg50/bfffbfffffffbffbg17/bg38/bfbfdg13/bg15/dg23/dfffbfffff",
  "ffffbfffdg355/dffb9g13/dffbdffffbdg24/bfffb9fffff9fffffdfdfffdfffffffdffbg30/bfffffffd",
  "g158/bffffffdg17/dfffffdg27/bbffffbb9fffffdfffbg19/bfffffdffffb9g343/bg29/bffffbg18/bg",
  "22/bg11/bffffffbg40/bg41/bffffffffbg26/9g41/dg297/bffffbbg23/bg25/bfffbffffbbg23/bfbg2",
  "1/bg42/bbg41/bffffffffbfbffffffdffbfbg12/dg23/9g1042/dg23/dfffffdg30/dffffdg18/dg41/dg",
  "162/bffbg46/bg15/bfbg30/bfffffffbbfbffbg24/dg17/dfffdfffffdfffffdg29/dfffffffdg11/dg41",
  "/dg161/bffbg14/bfffbg37/bg15/bfffffffbffbffbfffbg53/bg111/bfbg12/dg150/"]

/-- Packed bitset 22 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask22 : Nat := sunMask% [
  "ffffffdfffdg13/9ffbdffffffeg40/dcg12/9g17/dfebbbg18/dg17/bfbf9g13/bfffbg11/dg23/dg13/b",
  "g11/bfffffffffbg11/ag23/ag304/b9g16/bdffffbdg23/eefffb8fffff9effffdeg15/bg25/eg171/eaf",
  "ffffdg17/dg33/bffffffebffffecfffbg19/bfffffffffefag325/bg17/bg10/eg18/bffffbg11/efffff",
  "fbg22/bg11/bfffffebffffeg18/bg16/eg41/affffffbg10/eg12/bg57/eg28/eg76/eeg337/eg41/ag10",
  "/bffffffeffbg14/eg14/efbffffff8g41/eg41/eg59/eg312/bg238/eg14/eg11/eg14/eg309/eg18/dff",
  "fffdg28/efdffffdg18/dg26/efeg310/effdffedffffeffffffffdfffdffffedfffffdg29/defffffedg3",
  "2/efffffffeg12/dg155/bfffffbffbbg17/bg37/bg23/bffbffbfffbg51/babffffefeg15/eeeg22/eg17",
  "/edg15/bfeg14/eaafffffffffag12/bfeg150/"]

/-- Packed bitset 23 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask23 : Nat := sunMask% [
  "ff7ff7fffffffa2685f8aac9fc2203fc6f4ffc2f05f82a09fc7f45f93ff1fbbbbffd6745fae623f8220ff9",
  "3311g13/a2a01f9bf99f86f03fe6667f9af89fffffff9fb99g145/b37f7ffffff0864854820c92aa2a3182",
  "08f4c6fc5082f99193991193fd1aaabaf4d61830874c1f8a08148f081ffffff282081ffffff18f6814c6fc",
  "72a23a388ef89g12/7ff7f7ffffff48240f4822c1fffffff8600b48ff05ffffff4830015f3f51eeafaf4f6",
  "1014f6411f92001483001ffffff4a3005eaaaab58a601482f0b6aa3f3c8ef897ae3237b73333b3ffffffff",
  "fa8ff8ff9ff5fffffff3c2f1fffffff282f8f283f2f393f5faeafaf2f6faf686f0ff8af0f393f1ffffffff",
  "c6f6f2affff3d2f0f6c6f4f2a2f2faabf8f3aaf3f3b7f3ffe67f7ffffffff644ffc6d45fd645ffc644dfc6",
  "f45fc6c6ffcf6f5fd7f55fefeffff6545g13/c654ffffffffc6445fcef45fc6645fc6f47fefeefffefcdfe",
  "efeffd75756f67f7ffffff4f24f5492041892003192019ffffff0ba8090930819dbfd9abaaaf1d69010966",
  "01f9a001b93113fffffffb22230920111f2601092f23fb2323cdeffdfba323ffffff3b3ff3ffffff193ff5",
  "793ff1193ff399bfff193ff5193ff9193ff1ffffffbbbffffd7ff3397ff1f93ff99d3ff1ffffff397ff519",
  "3ff5fd7ff7993ff33b3ff399bff93bbff3ffffff2af7ffffffff483505d931512a2223fc645d0a2f050928",
  "0f083f0519ff51feaaaf8d6f41fffffffc644f08300fffffff082f890820f11826015c6fc7fa232b8faf8f",
  "7fe7efffffff3b37f3ffffffc8aecd4824438f24c31864490f2f452afe6b18ffc9193f51bbbfff0d6d4388",
  "6443fc6445082445ffffff08e441193751b82645082f432a26638feff97aa76b197551aaaffbffffffc8ac",
  "8dc8a8c9ffffff98a88fffffff88ac8d88b8f999bfdfaaaaaf8de98988ec89f8e8ff88aac9ffffff88e8a9",
  "88f8c9ffffff9faf8baaaaab88af89feabeb99f99f2b3ff7ffffff0d26056b23638922031926f9092f4f09",
  "2a090932491f3f51abaabf0df3812f6623f9f201092201ffffff0922010f2301f92623096f03fffffff9af",
  "c9fba3631f731f2e67ffffffff1d753ffc606f2e622fff753fffffff4fe8ff2e726f9dffffefefef0d7f2f",
  "0f6f2fff602f0c642fffffff1c602f9ce8affffffffcff2f2e62ffccefef3ef32fffffff7b3ff3g12/5939",
  "51d9b9fb5939197f3f15ffffff5d3991f9bf51fbfbbf5d7913597d51f939195d7d55ffffff593f1159b911",
  "593f11593f137f3bffdbbf99fbbf337f7f332a27f3ffffff08a44f5935f18ff8fbffffff082f4d48284d19",
  "b17ffffffffaffef4d6d4f0f6441f820614c6f45ffffff0820412830c93a2663f82f432a226799bfd93aa7",
  "631f71513b3fffffffff89af8d7bff7ff92f0f592f0fa92f2d0dff0dffffff5d7f5dffffff8dff8d096f0d",
  "f9af0d19ff1dffffff093f4d5d7fcd192f1df92f0f3b2f2f89af8f3baf2fffffffee6ff7ffffff4e64454e",
  "6c654e6f477f644d6eff4f4e6c4d4e74455fff55eefeefffffff4e6445ff75556e6445fffffffe64454ef4",
  "45ffffffde6f4f6e6767ffffff7ee7ff5f75553f3ff3ffffff1f37155f31599ff113ff31191f3f151f3f19",
  "ffbbfb1f3f51ffffff3f7bf33f7773fff9111f3111ffffff1f3f1f1f31511f37111f3f13ffbbbbdfbf99ff",
  "ffff1f7111g19/ca865f9f827fa6a2ff82f25fa382df93935fb3f77faaaafff69f5f86c25fcff75f82d37f",
  "ffffffc6c75fa3825f82ff5f82fa7g13/aaba7f979356f67f7ffffffcdeccd4d6445ffffff5d744d4d6fc5",
  "4f6cfd5d75555d7f55efefef5f75754d7445fd64454d6445ffffff4df44d4d6445fd66f5fd7f477f6667cd",
  "efcd7fef675d75573bg10/89f42ff8f86fffffff58f02f88ff2f18f82fffffff3bff7faafaaf0df16f08f6",
  "2fffffff08f12ffffffff8ff2f2af22f19f63f18ff2f6af22f88ffaf3afb2fffffff2a2ff3ffffff492405",
  "48204388f88bf82009182f0f2a3f2f0873013b3f73aaaaafffffff08640ffdf511082001ffffffc9200108",
  "2001192601086f07ffffff88af893af3231971196e67f7ffffff0826c56e66670ff2431822c9ffffff6a2a",
  "6f0832f1193f51faaaef1df7510a6741f8ff454e7645ffffff0822430832451937f1082f432a22f3f9afc9",
  "7fafeb19f353fef7f3ffffff0ff7f56af3f388f9fbf8f10908ff05ffffff08f10b5dff55aafbaf1df18149",
  "ff15f8f1010af131g12/18f1031af72f88fffb2ff3f388ff893af32399f1357ff7f7ffffff19bd15fbff73",
  "19b11f19b5191dbf151fb91999b99959bf5fffffff3ff1f119f511f9b11119b111g12/1db11f19b71119bf",
  "133bbf33g12/19f1112a6ff3ffffffaaeeaffa32f3fa22333e2f2bffffff6e6e6f2b332bfb3ff3aaaaaf2f",
  "63f3aa6623faaaa3eaf223ffffff6e6fe72a62233a26272b2f232a26ffaaafab3bf3333b73b32a27ffffff",
  "ff2a26f76b32f3ffffff7fa2fb2a2ff72aaafb6efff73f3ff3aaaaff2f63f32b6efffa26f36a23f3ffffff",
  "2a22fb2afbff3a26f32e2ff32a22fbabbffb3aa3f3bbf3f32a27f3ffffff082f054c225f08228338222988",
  "af8d193b190832011b3f51aaaaaf8f6301097609f93f1148f201ffffff08220188aa99f9371188af8b2a22",
  "23ffffff7fe7679973136e77f7ffffffcc644f4d6c47fcf4475c645d4c6f454c6c4d4c7645g12/5d6545cc",
  "ecdffc6c454c644dffffff4d64454c6545de6645cc6ff76e666fccffcdfff77f7df5756e67ffffffff4824",
  "0ff9355f082d0f18240f1d3f1f882c0f0834ff393f5faaaeaf4d654f88641ff8acff08f40fffffff08244f",
  "08a42f18268f082f0fffffff8bafcf3aff2f19751f"]

/-- Packed bitset 24 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask24 : Nat := sunMask% [
  "ff77f7fffffff82605f8aac9f82203fc6f4df82f05f82a09fc7f45f93ff1fbbbbffd6745fa6623f8220ff9",
  "3311g13/82201f9bf99f82f03fe6667f8af89fffffff9fb99g144/3b37f3ffffff0824854820c12a22a318",
  "208f4c6fc5082f89193191193fd1aaaaaf0d6181086481f8208108f081ffffff082081ffffff18f6814c6f",
  "c72a22a388af89g12/7f77f7ffffff48240f482041ffffff58200948ff05ffffff483001593f51eaafaf4d",
  "61014f6401f82001482001ffffff482001eaaaab582601482f036a22f3c8af897aa3237b73333b3fffffff",
  "ffa8af8f793f5fffffff382f0fffffff282f0f283f0f393f5faaafaf2f6f2f286f0ff82f0f393f1fffffff",
  "6c6f4f28ffff382f0f6c6f4f2a2f2fa8af8f3aaf2f3b7f3ffe67f7fffffffc644ffc6445fc6447fc644dfc",
  "6f45fc6c4dfc74f5fd7f55feeeeffd6545g13/c644ffffffffc6445fc6f45fc6645fc6f47feeeeffcefcdf",
  "eefeffd75556f67f7ffffff0924f5492041092003192009ffffff09280909300199bfd9abaaaf0d6101096",
  "401f92001193111fffffffb2223092001192601092f03fb2223cdeffd3ba323ffffff3b3ff3ffffff193ff",
  "5593ff1193ff399bfff193ff5193ff9193ff1ffffffbbbffffd7ff1197ff1f93ff1193ff1ffffff193ff11",
  "93ff15d7ff5193ff33b3ff399bff93bbff3ffffff2af7ffffffff0824055931512a22235c644d082f05082",
  "80f083f01193f51aaaaaf0d6f01fffffffc644f08200fffffff082f010820f11826014c6f47fa22238faf8",
  "f7ee767ffffff3b37f3ffffff88accd4824410f24431824490f2f452afe6b083f41193f51bbbfff0d65410",
  "86441fc6445082441ffffff082441193551182641082f432a26638faff93aa763197551aaaffbffffff88a",
  "c8dc8a8c9ffffff98a88fffffff88a88988b8f999bfdfaaaaaf8de98988ec89f8a8ff88a889ffffff88a88",
  "988a889ffffff8faf8baaaaab88af89baabab99f99f2b27f3ffffff0926056b22630922031922f9092f0f0",
  "92a09093201193f51abaaaf0d63012b6623f9f201092201ffffff092201092201f92601092f03fffffff9a",
  "f893ba32319731f2e67ffffffff1d753ffc606f2e622ffd713fffffff0c68ff2e722f9dffffeeeeef0d6f2",
  "f0c6f2ffc602f0c602fffffff0c602f8ce8affffffffc6f2f2e62ffccefef3ee32fffffff7b3ff3g12/593",
  "951d9b9fb593919593f15ffffff593911593f51fbbbbf5d7911597d11f939115d7d55ffffff593f1159391",
  "1593f11593f137b3bffd9bf997bbb337b7b332a27f3ffffff08244f5931f10ff0f3ffffff082f450828491",
  "9315fffffffaaafef4d654f0f6441f820414c6f45ffffff0820410820413a2663f82f432a226399bfd93aa",
  "3631971513b3fffffffff89af8d7b3f7ff92f0f192f0d092f0d09ff0dffffff5d7f5dffffff8def8d096f0",
  "df92f0d193f1dffffff092f0d4d6f4d192f0df92f0f2b2f2f89af8d3baf2fffffff6e67f7ffffff4e64454",
  "e64454e6f475e644d4e6f4f4e6c4d4e74455f7f55eeeeefffffff4e6445ff75554e6445fffffffe64454e6",
  "445ffffff4e6f476e6667ffffff7ee7f75f75553f37f3ffffff1f35155f31511f3113ff31191f3f151f3f1",
  "9bfbbbb1f3f51ffffff3f73f33f7733ff31111f3111ffffff1f3f1f1f31111f37111f3f13bfbbbb9fbf99f",
  "fffff1f7111g19/82865f8f827fa2a2ff82f25f8282df93935fb3f77faaaaffd69f5f86c25fc6f65f82825",
  "fffffffc6c65f82825f82ef5f82f27g13/aab27f979356f67f7ffffffcdeccd4d6445ffffff5d644d4d6f4",
  "54d6cfd5d75555d7f55efeeef5d75554d6445fd64454d6445ffffff4d64454d64455d66f5fd6f476f6667c",
  "defcd7fe7675d75553bf7ffffffff08f42ff8f06fffffff18f02f08ff2f08f82fffffff3bff7faafaaf0df",
  "12f08f42fffffff08f02ffffffff8ff2f2af22f18f62f08ff2f2af22f88ffaf3af32fffffff2a27f3fffff",
  "f08240548204188a88bf82009082f0f2a2f2b0830013b3f73aaaaafffffff08640ff93111082001ffffff0",
  "82001082001182601082f03ffffff88af893aa3231971116e67f7ffffff0826456e66670ff243182249fff",
  "fff2a2a6b0832f1193f51aaaaef1d7351086641f8ff414c6645ffffff0822410822411937f1082f432a22f",
  "3f8afc93aaf63197351faf7f3ffffff0ff5f56af3f388f9fbf8f10908ff05ffffff08f1015dff55aafbaf0",
  "df10108ff01f8f10108f101g12/08f10118f70f88fffb2af3f388ff893af32319f1117ff7f7ffffff19b51",
  "57bbf7319b11f19b11919bf1519b91999b99919bf5fffffff1df1f119f511f9b11119b111g12/19b11f19b",
  "71119bf133bbf33g12/19f1112a27f3ffffffaaaeaf6a22f3fa22233a2f2bffffff6e6e6f2a32233b3f73a",
  "aaaaf2f63f32a6623fa22232af223ffffff6e6f672a22233a26232a2f232a22ffaaafab3bb3333b73332a2",
  "7ffffffff2a26f76a22f3ffffff3a22fb2a2ff72a2afb6e7ff73b3ff3aaaaff2f63f32a66fffa22f32a22f",
  "3ffffff2a22f32af2ff3a26f32a2ff32a22f3aaaffb3aa3f33b73f32a27f3ffffff08260548224f0822031",
  "8220988af8d193b19083201193f51aaaaaf0d6301086601f93f1108f201ffffff08220188aa89f9371188a",
  "f8b2a2223ffffff7ee7671973116e67f7ffffff4c644f4c6445fc64475c644d4c6f454c6c4d4c7445g12/4",
  "d6545cceccdfc64454c6445ffffff4c64454c64455c66454c6ff76e6667ccefcd7ff7775d75556e67fffff",
  "fff08240f59355f08240f18240f193f1f082c0f0834ff193f5faaaeaf4d654f08640ff8acff08f40ffffff",
  "f08240f08240f18260f082f0fffffff88af8f3aa72f19751f"]

/-- Packed bitset 25 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask25 : Nat := sunMask% [
  "ff7ff7fffffffa2605f8aac9fc2203fc6f4ffc2f05f82a09fc7f45f93ff1fbbbbffd6745fa6623f8220ff9",
  "3311g13/a2201f9bf99f86f03fe6667f9af89fffffff9fb99g145/b37f7ffffff0864854820c92a22a3182",
  "08f4c6fc5082f99193191193fd1aaabaf4d61830874c1f8208148f081ffffff282081ffffff18f6814c6fc",
  "72a23a388ef89g12/7ff7f7ffffff48240f482241fffffff8600b48ff05ffffff4830015f3f51eeafaf4f6",
  "1014f6411f92001483001ffffff4a3005eaaaab582601482f0b6a23f3c8ef897ae3237b73333b3ffffffff",
  "fa8ff8ff9ff5fffffff3c2f1fffffff282f0f283f2f393f5faeafaf2f6f2f686f0ff82f0f393f1ffffffff",
  "c6f6f2affff3d2f0f6c6f4f2a2f2faabf8f3aaf3f3b7f3ffe67f7ffffffff644ffc6545fd645ffc644dfc6",
  "f45fc6c6ffcf6f5fd7f55fefeffff6545g13/c654ffffffffc6445fc6f45fc6645fc6f47fefeefffefcdfe",
  "efeffd75756f67f7ffffff4f24f5492041092003192019ffffff0b28090930019dbfd9abaaaf1d61010966",
  "01f92001393113fffffffb22230920111f2601092f23fb2323cdeffdfba323ffffff3b3ff3ffffff193ff5",
  "793ff1193ff399bfff193ff5193ff9193ff1ffffffbbbffffd7ff3397ff1f93ff91d3ff1ffffff397ff519",
  "3ff5fd7ff7193ff33b3ff399bff93bbff3ffffff2af7ffffffff4835055931512a2223fc645d0a2f050928",
  "0f083f0519ff51feaaaf0d6f41fffffffc644f08300fffffff082f090820f11826015c6fc7fa232b8faf8f",
  "7fe7efffffff3b37f3ffffffc8aecd4824430f24431864490f2f452afe6b18ff49193f51bbbfff0d654308",
  "6443fc6445082445ffffff086441193751382645082f432a26638feff97aa76b197551aaaffbffffffc8ac",
  "8dc8a8c9ffffff98a88fffffff88ac8d88b8f999bfdfaaaaaf8de98988ec89f8e8ff88aac9ffffff88e8a9",
  "88f8c9ffffff9faf8baaaaab88af89feabeb99f99f2b3ff7ffffff0d26056b23630922031926f9092f4f09",
  "2a090932491f3f51abaabf0df3012f6623f9f201092201ffffff0922010f2301f92623096f03fffffff9af",
  "c9fba3631f731f2e67ffffffff1d753ffc606f2e622fff753fffffff4f68ff2e726f9dffffefefef0d7f2f",
  "0f6f2fff602f0c642fffffff1c602f9ce8affffffffcff2f2e62ffccefef3ef32fffffff7b3ff3g12/5939",
  "51d9b9fb5939197f3f15ffffff5d3911f93f51fbfbbf5d7913597d51f939195d7d55ffffff593f11593911",
  "593f11593f137f3bffdbbf997bbf337f7f332a27f3ffffff08244f5935f10ff0fbffffff082f4d48284d19",
  "317ffffffffaffef4d654f0f6441f820614c6f45ffffff0820412830493a2663f82f432a226799bfd93aa7",
  "631f71513b3fffffffff89af8d7bff7ff92f0f592f0f292f2d0dff0dffffff5d7f5dffffff8dff8d096f0d",
  "f92f0d19ff1dffffff093f4d5d7fcd192f1df92f0f3b2f2f89af8f3baf2fffffff6e6ff7ffffff4e64454e",
  "64654e6f477f644d6eff4f4e6c4d4e74455fff55eefeefffffff4e6445ff75556e6445fffffffe64454ef4",
  "45ffffff5e6f4f6e6767ffffff7ee7ff5f75553f3ff3ffffff1f37155f31591ff113ff31191f3f151f3f19",
  "ffbbfb1f3f51ffffff3f73f33f7773fff1111f3111ffffff1f3f1f1f31511f37111f3f13ffbbbbdfbf99ff",
  "ffff1f7111g19/c2865f9f827fa6a2ff82f25fa382df93935fb3f77faaaafff69f5f86c25fcff75f82d37f",
  "ffffffc6c75fa3825f82ff5f82fa7g13/aaba7f979356f67f7ffffffcdeccd4d6445ffffff5d744d4d6f45",
  "4f6cfd5d75555d7f55efefef5f75754d7445fd64454d6445ffffff4df44d4d6445fd66f5fd7f477f6667cd",
  "efcd7fe7675d75573bg10/09f42ff8f06fffffff58f02f08ff2f18f82fffffff3bff7faafaaf0df16f08f6",
  "2fffffff08f12ffffffff8ff2f2af22f19f63f18ff2f6af22f88ffaf3af32fffffff2a2ff3ffffff492405",
  "48204388f88bf82009182f0f2a3f2f0873013b3f73aaaaafffffff08640ffdf511082001ffffff49200108",
  "2001192601086f07ffffff88af893af3231971196e67f7ffffff0826456e66670ff243182249ffffff6a2a",
  "6f0832f1193f51faaaef1df7510a6741f8ff454e7645ffffff0822430832451937f1082f432a22f3f9afc9",
  "7fafeb19f353fef7f3ffffff0ff7f56af3f388f9fbf8f10908ff05ffffff08f10b5dff55aafbaf1df10149",
  "ff15f8f1010af131g12/18f1031af72f88fffb2ff3f388ff893af32319f1357ff7f7ffffff19b515fbff73",
  "19b11f19b5191dbf151fb91999b99959bf5fffffff3ff1f119f511f9b11119b111g12/1db11f19b71119bf",
  "133bbf33g12/19f1112a67f3ffffffaaeeaffa32f3fa22333e2f2bffffff6e6e6f2b332bfb3ff3aaaaaf2f",
  "63f32a6623fa22236af223ffffff6e6f672a62233a26272b2f232a26ffaaafab3bf3333b73b32a27ffffff",
  "ff2a26f76b32f3ffffff7f22fb2a2ff72a2afb6efff73f3ff3aaaaff2f63f32b66fffa26f36a23f3ffffff",
  "2a22fb2af3ff3a26f32e2ff32a22fbabbffb3aa3f33bf3f32a27f3ffffff082f054c225f08220338222988",
  "af8d193b190832011b3f51aaaaaf0f6301097609f93f1148f201ffffff08220188aa99f9371188af8b2a22",
  "23ffffff7fe7671973136e77f7ffffff4c644f4d6447fcf4475c645d4c6f454c6c4d4c7645g12/5d6545cc",
  "ecdffc64454c644dffffff4d64454c65455e66454c6ff76e666fccffcdfff77f7df5756e67ffffffff4824",
  "0ff9355f08250f18240f1d3f1f082c0f0834ff393f5faaaeaf4d654f08641ff8acff08f40fffffff08244f",
  "08242f18268f082f0fffffff8bafcf3aff2f19751f"]

/-- Packed bitset 26 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask26 : Nat := sunMask% [
  "ff7g12/6b7ffeeddfffbdfff6fffffffd7fffbbbffffd7ff7ff7ffffbfffefddffe7b3fff3g23/bbffffff",
  "9fffff3g10/9g10/bd9g146/7fffffffff6ff6e7cffecdffffff5f6eff5fffc7cfffddffffff5f7ff7efef",
  "ef6f6fc7ff77e7ffe6c7g15/7e7ffffff5ff6cf4f6ff7efffffffffcg13/7ff7ffffffffeffeefcfefcfff",
  "ffffff6affffffefffffffcfbacf5f7fffffffefffffffff67ffffaaeg16/3efefaaefffffff4f2fff6ffb",
  "ffffffcfffe3ef7f73ff3f3g19/dfffffff7fbfffffffffafffafbfbfaf7f3fdfafafafffefeg11/cg19/2",
  "fffffffff8f6f6fffffffffafff8fffag155/67g11/efffffecfffffdffffag11/a8fffb39fffffdfffbbf",
  "fffefcfff779g22/3afff3f9fff278g10/bbfffffffffe3bg163/7fffbfdfffddbfbfbfff6fff7fffcf9ff",
  "f8f0fff8f5fffdbffafafef6ffdg24/9fff990f2ffdffffff5f6fffff3fbbafff8f7fefefffffffff37fff",
  "fffffefffffffefff9fbfff5f6eff5ffff7affefb1ffffbffffffffbfffefefffff6ff7ff66f7g12/bff7f",
  "11f37f1ff3ff5ff6ff76f3ef3ffffff7ffffb3f7ff1bfefffffffffefffbfffffdfffffff9faaffffffffa",
  "ffe8dafbafb9fbfffaffaefefefcdffef89g18/9fffff8ffac9ffffff9faffbefbabbafffcfffbbebfffbd",
  "fff3g17/efefffbbff7f6eff7fffefeffaafffbbff7f3fffefaaff6fffffff67bffffaeg16/3af6f23afff",
  "36afff6g13/efffafef7f7bg22/eeefffffffff7g21/dfffffffeg11/6fefff6eeg13/dff7efdfeeeg15/7",
  "effffffff7ff7efffffff7g17/dfffdddffbffffbbff7fffd7ffffff5fbb97ffbfd3ffffff7ffff7ffffff",
  "ffbb9bg16/99ffbb995fbf995fbff37fbfffffff9fffffb3g18/afffffdg17/5fffffcffbfd9fbbg14/6f6",
  "fffff67f9ff22f3g15/7fd2f32f93f26f3ff2ff36f3affbfffffbfaffb3f73f13f3fffffffffafffbg11/d",
  "fff2g21/5f7fdfffffffefffdfff6fbfffag15/dfffffdfffdfdf6fdfffag13/9f3fefbfffffffffeg15/e",
  "feeefffffdf7feeffffffffeffecdffffff7fffdfeffeeg16/7d7g15/7ff6fffcdffffffffefff7ffff7ff",
  "ffff7fe7ff7ff7d57f3fffffffff7ff7f7dffffdfffbffff3fff5fffffdffff9ffffffdfbffbg21/bfbg12",
  "/dfffff7f3bf3df37f1df7fffffbbfbg12/7f73f1g28/bfff7g13/efffbfbfff3fffffffeg39/3fafff7ff",
  "fff7g23/7fffef6fffffffffeffeefcfefedffffffdf7effdg11/dfffffdf7fffefefefffffffff77edg18",
  "/dff7ffef66efff66fdffffffff7effefffefffefffff77ff3g14/6affffeefffffffdffeffdfffeffffaa",
  "fffffff7fffffafffaf6fffeffff7eg23/bf2ff2af5fffff9fffff6fffffafffaf3fffafffffff3f3g12/7",
  "b7ffffff9ffbbfff3fff5g11/1ff3bf3f3ffbbfbfbfffffffff77ffffffb3g12/dff3bf3f3bb15f77f51f7",
  "ff7g10/bf3ff3b3bffbfbeg11/aff6e7efeeefffffff1f6ag14/cffafbffffffffeaefffffffff67c3ffff",
  "cg13/dff7c70ff2f71f77f30ffffb6f7af3ffffcf7fefebg18/afffffefffff9g15/d7ffffff8ff79fdfff",
  "d7g10/d5fffff5fff7b7g18/9ff7979fffbfafffffeffff7efffdfbff7bfbff7f57g11/bfffbg13/1fbfff",
  "dfffdf9ffbbd9fbb9b5fbfdfffffff7ffff5fff7b3ffbff3g18/1fb39f1ff7913fbff37fffb3g12/3ff3d1",
  "3f6fffffffffaffeaffffeffffbfbf3f2fffffffffeffeef6fbfag10/aafef7fffff7fafffaaag17/efff6",
  "2af3f26ffafag21/3ffbg146/7f67ffffffffafffefffeedfdffbdf3f2effdfffcg13/3f3ff3afabefef6f",
  "c5ff7febff3fd3g15/bcf8fabd9ff37d18faffb7f3ff3ffffff7fffe7bf73f3g21/ecfffffffff6effffff",
  "c7fffecffff7c7g20/efdfff6ee7g15/7c5ff67c5ffeecdff6ff7ff7effffffcffff7fffff7f56f6ffffff",
  "fff6ffeefffffffdfffff5f6eff5fffffcffeeffff6g10/eeef6f6fefff77ffffeg18/7ff4fe6effffffff",
  "f6fffffffffeg13/77ff"]

/-- Packed bitset 27 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask27 : Nat := sunMask% [
  "ff7g12/6b7ffeeddfffbdfff6fffffffd7fffbbbffffd7ff7ff7ffffbfffefddffe7b3fff3g23/bbffffff",
  "9fffff3g10/9g10/bd9g146/77ffffffff6ff6e7cffecdffffff5f6eff5fffc7cfffddffffff5f7ff7efef",
  "ef6f6fc7ff77e7ffe6c7g15/7e7ffffff5ff6cf4f6ff7efffffffffcg13/7ff7ffffffffeffeefcfefcfff",
  "ffffff6aff7fffefffffffcfbacf5f7fffffffefffffffff67ffffaaeg16/3efefaaefffffff4f2fff6ffb",
  "ffffffcfffe3ef7f73ff3f3g19/dfffffff7f3fffffffffafffafbfbfaf7f3fdfafafafff6feg11/cg19/2",
  "fffffffff8f6f6fffffffffafff8fffag155/67g11/6fffffecfffffdffffag11/a8fffb39fffffdfffbbf",
  "fffefcfff779g22/3afff3f9fff278fffffffff7bbfffffffffe3bg163/7fffbfdfffddbfbfbfff6fff7ff",
  "fcf9fff8f0fff8f5fffdbffafafef6ffdg24/9fff990f2ffdffffff5f6fffff3fbbafff8f7fefeffffffff",
  "f37ffffffffefffffffefff9fbfff5f6eff5ffff7affefb1ffffbffffffffbfffefefffff67f7ff66f7g12",
  "/bff7f11f37f1ff3ff5ff6ff76f3ef3ffffff7ffffb3f7ff1bfefffffffffefffbfffffdfffffff9faafff",
  "fffffaffe8dafbafb9fbfffaffaefefefcdffef89g18/9fffff8ffac9ffffff9faffbefbabbafffcfffbbe",
  "bfffbdf7f3g17/efefffbbff7f6eff7fffefeffaafffbbff7f3fffefaaff6fffffff67bffff2eg16/3af6f",
  "23afff36afff6g13/efffafef7f73g22/eeefffffffff7g21/dfffffffeg11/6fefff66eg13/dff7efdfee",
  "eg15/7effffffff7ff7efffffff7g17/dfffdddffbffffbbff7fffd7ffffff5fbb97ffbfd3ffffff7ffff7",
  "ffffffffbb9bg16/99ffbb995fbf995fbff37fbfffffff9fffffb3g18/2fffffdg17/5fffffcffbfd9fbbg",
  "14/6f6fffff67f9ff22f3g15/7fd2f32f93f26f3ff2ff36f3affbfffffbfaffb3f73f13f3fffffffffafff",
  "bg11/dfff2g21/5f7fdfffffffefffdfff6fbfffag15/dfffffdfffdf5f6fdfffag13/9f3fefbfffffffff",
  "eg15/efeeefffffdf7feeffffffffeffecdffffff7fffdfeffeeg16/7d7g15/7ff6fffcdffffffffefff7f",
  "fff7ffffff7fe7ff7ff7d57f3fffffffff7ff7f7dffffdfffbffff3fff5fffffdffff9ffffffdfbffbg21/",
  "bfbg12/dfffff7f33f35f37f15f7fffffbbfbg12/7f73f1g28/bfff7g13/efffbfbfff3fffffffeg39/3fa",
  "fff7fffff7g23/7fffef6fffffffffeffeefcfefedffffffdf7effdg11/dfffffdf7fffefefefffffffff7",
  "7edg18/dff7ffef66efff66fdffffffff7effefffefffefffff77ff3g14/6affffeefffffffdffeffdfffe",
  "ffffaafffffff7fffffafffaf6fffeffff7eg23/bf2ff2af5fffff1fffff6fffffafffaf3fffafffffff3f",
  "3fffffffff7ff7b7ffffff9ffbbfff3fff5g11/1ff3bf3f3ffbbfbfbfffffffff77fffff7b3g12/dff3bf3",
  "f33b15f77f51f7ff7g10/bf3ff3b3bffbfb6ff7ffffffff2ff6e7efeeefffffff1f6ag14/cffafbfffffff",
  "feaefffffffff67c3ffffcg13/dff7c70f72f71f77f30ffffb6f7af3ffffcf7fefebg18/affff7efffff9g",
  "15/d7ffffff8ff79fdfffd7g10/d5fffff5fff7b7g18/9ff7979ff7bfafffffeffff7efffdfbff7bfbff7f",
  "57g11/bfffbg13/1fbfff5fffdf9ffbbd9fbb9b5fbfdfffffff7ffff5fff7b3ffbff3g18/1fb39f1ff7913",
  "fbff37fffb3g12/3ff3d13f6fffffffffaffeaffffeffffbfbf3f2fffffffffeffeef6fbfag10/aaf6f7ff",
  "fff77afffaaag17/efff62af3f26ffafag21/3f73g146/7f67ffffffff2fffefffeedfdffbdf3f2effdfff",
  "cg13/3f3ff3afabefef6fc5ff7febff3fd3g15/bcf8fabd9ff37d18faffb7f3ff3ffffff7fffe7bf73f3g2",
  "1/ecfffffffff6effffffc7fffecffff7c7g20/efdfff6ee7g15/7c5ff67c5ffeecdff6ff7ff7effffffcf",
  "fff7fffff7f56f6fffffffff6ff6efffffffdfffff5f6eff5fffffcffeeffff6g10/eeef6f6fefff77ffff",
  "eg18/7ff4fe6efffffffff6fffffffffeg11/7f77ff"]

/-- Packed bitset 28 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask28 : Nat := sunMask% [
  "ff7g12/6f7ffeedffffbdfff6g20/7g10/bfffffffffe7f7fff3g23/bfffffffbfffff3g10/9g10/bd9g30",
  "0/effeffcfefcfffffffff7eg14/effeefdfffffffffefffffffff67g24/efefaaefffffffef3fffeffbff",
  "ffffefffebfffff3ffbfbg19/dfffffffffbfffffffffbfffbfbfbfbfffffdfafafafffefeg41/af6f7fff",
  "ffffffbfffcfffag155/67g11/efffffecfffffdffffbg11/bbg11/dfffbbffffefcfff77dg23/afffbf9f",
  "ffefag10/bg10/eg165/7g19/6fff7fffff9fffffafffefdfffffffafefef6g33/afafffffffff7f7fffff",
  "7fffbfffeg15/37ffffffffefffffffeg15/7fffffbffffbbffffbffffffffbg11/6ff7ff67g19/1bfbff9",
  "ffffffff7ff77f7g14/b3ffff5g164/eg11/6eff7g23/efeg11/67g24/efefeg11/7g21/7g25/eeeffffff",
  "fff7g21/dfffffffeg11/6fffffeeg14/dfffefdfeeg16/7g45/dffbffffbbg16/bfb7ffffdfffffff7fff",
  "f7ffffffffbffbg16/99ffbb99ffffbb7fbg13/9fffffbg19/eg29/dfffffbg19/6fffff6ffdff6ffbg18/",
  "affff9bfeffbff7ff3ff7fffffffffbfefff3ffff33f3fffffffffeg19/eg47/ag21/dfffffffefffffbg1",
  "5/bfeg11/eg15/efeeffffffdg17/ddg12/eg20/7g20/efffcdg30/7ffff77g11/7ff7f7dffffdffffffff",
  "7fff5g10/dg48/dg19/7g24/7g30/bfff7g17/bfbg53/efffffffff7g27/efefffffffffeffeffcfefeg13",
  "/dg17/dg20/7edg18/dfffffefefefffeeg10/7g11/effffff7ff3g14/6g17/eg26/afffffeffffffff7g3",
  "8/bg17/bg155/eg16/7efefeg25/eg15/efffffffff6ff7g24/afffffbfffff2fffff6f7fffffffcfffeg2",
  "7/efffff9g23/ag22/5fffff7g24/bfffffbfffffafffffeffff7g12/bffff5g45/bfdfffffbg17/dg11/b",
  "g21/bdffffffbfffff3fffff3g15/3f3ff6fffffffffeffeg10/bfbfff2g15/efffbg10/bbfff7fffff7ff",
  "fffbag22/eabfbfefffbfbg21/3ffbg146/7ff7g17/efffffbffff3g27/afbfefef7fe7ff7fefff3ffbg18",
  "/afbfffffffffafbffbg21/7f7g22/cfffffffff6g13/dffff7e7g20/efdg23/ddffefcdffffffff7fffff",
  "7fffffffcg10/7f7g144/"]

/-- Packed bitset 29 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask29 : Nat := sunMask% [
  "g21/efffffbg17/bfffffff7fffff7g15/7f7fff3g37/3g21/bf9g162/cfffcg13/dfffffffffddg11/7ff",
  "ffef6fffc7fff7f7fff6f7g15/7e7ffffffdffeef6ffff7eg74/ecg11/eg10/7g23/beg29/effffbg54/af",
  "ffffff7fffdg11/eg41/ef6g11/afff8g202/ecg11/dffffbffffffcffff7g23/3afffffdg28/bbg173/dg",
  "13/7fffffffff8fffff8fdfffdbffffefeffffdg28/99cffffdg18/efff8g49/5ffffffffefbfffffbg12/",
  "eg10/7fff7g14/bff7f1dffff1g11/7g18/7ffff1g22/dg23/cdfffefbfffffffffbefffffcdg35/9g11/b",
  "fffeffffffcffffbfbg28/eg22/eeg13/efffff6ffffffff7fffffeg17/7efeg27/efffffff7g27/eg58/e",
  "g18/efdfffeg55/dffffffffbffffffff7ffff7g16/dbffffff7ffff7g11/bg16/99ffff99dffff97ffffb",
  "g10/9fffffbbg24/dg28/dg27/7f9fff3g17/7fffffff9bg10/3g12/bffffb7ff3f1g70/dg25/dfffffdff",
  "fdfdg21/9fffffbg25/effeeg31/7g26/7f7g15/7ffefffcdg17/7g12/7ff7f7g23/dfffbffffffff5g10/",
  "9g33/bfbg12/dg10/3dffffdg24/7ff3g54/bg11/eg41/ag91/dfffffffffeg10/7g20/dfffffffffeg23/",
  "eg49/dffffffffeffffffff7fffffafffff7g47/bfffffefffffafffffbg173/efffeg41/eg12/7g18/dff",
  "fd7cffff7dfffffeg10/7ffffcg65/9fdffff7g10/d5fffff5fffff7g22/b7ffffbg12/7ffffdfbfffbfff",
  "fff5g45/bbdffff9bffffdg12/5fffff3fffff3g22/bfffffbbg11/7g15/3d3g28/bg23/bg10/bbg16/ag2",
  "4/bfffffffag26/bg168/dg31/3ffff3afffefffffcdg11/bg16/dffffffbfffff9ag10/7g17/3g46/efff",
  "f7c7g27/ef7g16/cdffffc5fffeedfffffffffeg17/7g77/7g23/7ffcg38/7ff"]

/-- Packed bitset 30 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask30 : Nat := sunMask% [
  "g21/efdfffbg17/bfbfffff7g27/3g23/bfffffffbfffff3g21/bf9g339/ecg11/eg10/7fffffaeg16/beg",
  "22/bffffffeffffbfffff7g50/bfffffffffdg53/ef7g11/bfffeg203/eg11/dg11/dfffffdg22/befffff",
  "dffff7eg10/bg186/ddg12/7fffffffffef6fffcfdfffdfffffeffffffdg28/d95ffffdg17/bffffcfffff",
  "eg52/eff3g32/6g14/bfffff1ff7g32/3g171/effffbffffffff7ffffffffaeg13/eg14/7fffffbg17/bef",
  "7ff3fffff6eg23/eg28/eeg58/eeg17/efdg33/eg34/bffffffff7ffff7g16/dfffffff7g15/dbg16/d9ff",
  "fbd97ffffb7g15/dffffffbg24/dg29/bg17/7ffffffff7fdfff2g23/3f93ff6fffffff3fffeffffffffbf",
  "ffff3ff3f3g54/dg41/dfffffdg29/bg32/effffffdg16/eeg13/eg20/7g20/7fffddg12/7ffff7g12/7ff",
  "7d5g23/dfffbffffffffdg10/bffffffdg26/bfbg12/dffffffffbg17/bfbg15/bg48/eg17/eg97/cfffed",
  "g30/dfffffefffeg10/7eg19/dg26/eg42/eg13/dffffffffeeg13/efffeg10/7eg25/3ff3ffffffffbg11",
  "/bfffefbg173/efffeg41/eg12/7ffffcg13/dfffd71ffff73fffff3fffff7fffffffffcfffffeg25/eg29",
  "/efffdg17/d5fffff5g29/7g12/effff7ffffdg12/5g190/ef6fffeg11/eg11/effffaeg17/effffbff3ff",
  "fffbg23/bffbg200/bfffffefffefffffddffffefffffdbg16/df9ffff9fffffbbfffff7ffffbg10/eg48/",
  "7ffffeffff7c7g22/dg28/7d5g22/dg157/"]

/-- Packed bitset 31 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask31 : Nat := sunMask% [
  "g27/bg25/7g17/dfff7f7fff3g37/3g21/bfbg180/dg33/dffffff7fff7f7g15/7f7fffffffff7dffffff7",
  "g57/ag17/acg11/eg34/bffffffeg23/cg10/3g44/bfffbfbfffbfffffdg11/eg43/6g11/afffcg190/ag1",
  "8/dg10/bffffffcg28/3bfffff9fffff9g22/7g188/7fffff9fffff8fffffdg11/eg29/9g17/7g11/ag41/",
  "bg11/7ffff7bffffbg18/eg10/7fff7g19/3fffffbg11/7g18/3ffff3g33/ag12/ddfffeg11/aefffffcdf",
  "ffffdg29/bg11/bfffeffffffcffffbfbfffbdg34/eg26/efffff6ffffffff7fffffeg17/7g11/7g26/7g8",
  "6/eg14/dg26/effffffff7ff7g32/dffbg20/dffb97ffffdbffffff7ffff7fffffffffbfbg16/99ffff995",
  "fffff7g15/9fffffb3g42/7ffffffffbfd9ffbg23/7fdfff6g17/7fffffff93ff6fffffff3fffeffbfffff",
  "bfffff3ff3f3g54/dg11/eg41/dg63/dffffeg24/dg22/7g17/7ffffffcdg17/7ffffff7ff7ff7ff7f7g36",
  "/5fffffdffffdg48/dg11/dff7g26/7ff7g30/bg23/bg53/eg70/eg14/dfffffdfffffefffeg10/7fdg18/",
  "dfffffffffeg19/efffeg10/7g35/effdffffffffbg14/afffffeg41/5fffffbg17/7g188/eg14/cffeg11",
  "/eeg10/7f7g18/dff7d7ffffff5ff7ff6fffffeffef7ffffcf7g59/afff9fdfffdg11/d5fffff7fffff7g2",
  "4/dfffbfafffffeffff7efffdfbfffbfbffff5g45/bfdfffbdg18/5g11/3g22/dffff7dffffff3fffff7g1",
  "5/3f7g28/bfbg17/efffbg13/eg39/bf3fffffag23/3ffbg170/dffbffbfffffdg17/bffffbaffbefefffc",
  "dg11/bg15/bdfffffddffffffag23/bff3fbg33/eg18/d7g27/ef7g16/d5ffffddfffedg10/eg19/7g144/"]

/-- Packed bitset 32 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask32 : Nat := sunMask% [
  "g21/af9fffeg17/afbfffffdfffff7g27/bfbg51/bf9g162/cg17/dfffffffffbbfff99f7ffff3fffbbf6f",
  "fb936ffffbffffff7fffb3g35/7cffffdg33/afbg17/7g10/dbfffff7ffffbg12/dfffffffffag35/bf7ff",
  "ffbdfffbbbg52/bfffffff7fffffbfffbf2fffbg13/3fffbg37/efffbfbfffbf7fffbg172/eg23/cffbfff",
  "ffeffabffffb9g13/bffbg14/effeg20/cffffffffbbg30/bg12/5ffff7g11/1ffffffbg10/33ffff9g24/",
  "7g17/bffff7ffffff3ffff3g28/dg13/7ffffffffddfffffd5g16/d5g30/4ff7f5g18/efffff7ff7g53/ef",
  "bg23/7fffdfffff6fffff6f7g15/7f5g35/1g189/eg14/effeff7fffff6ffffffffeff6ffeg14/6g65/7ff",
  "eg23/6g18/bf3ffffffff7ffaffebg13/dffeg26/3ff7bg25/dffbffdffdffffffff7ffff7g11/9fffffbf",
  "fffff7ff9d3g17/7g16/ddg22/99ffffb3g24/dffff9dffdg23/9g17/dff7ffdfdfff7ff7ffff7g17/dg12",
  "/bg11/3ffff37ff1f1g66/efff9fbg11/3fffbg13/5fffdg13/bfffffefffbfbfffbg25/cffefdg27/4f5g",
  "18/eff7fffff7f7effef7g12/dffed5g17/7g15/5dg22/bfdg12/5ffff7ffffbbg11/bfffffffffbfbg11/",
  "7fffbfbg12/7ff7f7g15/bg14/7ff7b1g23/dg29/5fffff7g11/5fffffdg11/7g47/7g58/ddg15/dfdfff5",
  "g11/7g17/7fdg18/dg14/ddg37/dffffffff8bfffffffbfffffafffbfbff9fffff7ffffffffaff3g17/6g1",
  "4/efffffcfffffbffbbg25/effefbg27/bbfbffffbfffbbfffffffeg11/bffbbbg36/efffbfbffbbbfffbb",
  "bg24/5ffeg26/7ffff7fffeffffffdg13/7ffff7g12/4fffd7g15/7f7ffffdf7g32/bg14/dg14/19ffffff",
  "7bffbbffffdd5fffffdfffffffff7f7g12/dff7d7g12/bff7f7dfffddfff7f7fff1b5g36/5ffffffff9fff",
  "ff9bb7g11/3ff9f13ffdf9ffffff3fffbg13/5ff7g14/bfffb7g69/3bg10/eff2ffbffaffffffffefffff6",
  "g42/bfffffff7ffbg182/dg14/7ff7ffff7g12/6ffffdffffff7ff7f7g33/6g17/7f7g18/dg22/7fffefff",
  "ff6d5g12/7ffdd5effdfffffef7fff6g17/7d5g12/eff6ffdffffdfff7ff7ff7f7g51/cffffffffbffeff7",
  "ffdffbff7g26/5ff7g20/dfffffbffffffff5ff"]

/-- Packed bitset 33 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask33 : Nat := sunMask% [
  "g21/afdg21/bg13/7g81/bfdg162/cg17/dg17/7ffff7ffffff7fffd7g113/7g10/dffffff7g17/dg47/7g",
  "64/bfffffff7g11/7g59/efffbfffffbg202/eg11/bbfffffdg64/bbg173/dg13/7fffffffffdfffffdg17",
  "/ddg35/dg18/eg62/eg25/7fffffffff7g25/5g35/5g210/7g239/dffbg19/7g28/d7g34/ddg22/9fffffb",
  "g25/dffffdg53/dfff7g25/dg30/7ff3f5g70/dg35/dg19/efffbfffffbg28/eg53/7fffff7f7g22/d5g17",
  "/7g15/7dg24/dg12/dg46/7g23/7g15/bg17/7g221/7g104/dffffffffag14/ag14/7g44/efffffefffffb",
  "g209/7ffff7g47/7g17/7ffffdg65/dffffff7g10/d5fffffdg28/d7g17/7ffffdg12/5g196/bg77/bffff",
  "fff7ffbg308/dg22/7fffefffff7d7g27/ef7g22/d5g12/effeg14/7ff7f7g75/7g65/7ff"]

/-- Packed bitset 34 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask34 : Nat := sunMask% [
  "g21/afdg21/ag13/7g27/bg55/dg203/7g11/7g17/7g41/dg137/7fffffdg66/7g11/7g17/3g41/eg188/e",
  "g23/effbg29/bffbg47/bg44/5ffff7g18/bg10/7g48/bg11/bg47/7g34/5g35/5g18/eg88/7g17/7g17/5",
  "g351/eg56/effeg97/7g29/7g17/7g17/dg23/dg30/dffffdg57/7ff7ffff7g17/dg12/bg22/5g84/3g35/",
  "bfffffeg98/7f7fffff7g17/dg59/dg12/5ffff7g41/7fffbg19/7g15/bg19/5g231/7g19/dg72/dffffff",
  "ffaffffffffbfffffag23/aff7g32/efffffefffffbffbg206/7ffff7g24/7ffff7g17/7g17/7g77/7g11/",
  "5g53/7fffffdg11/5g45/bg38/bg125/7g20/6g362/dg22/7fffeg35/ef7fff7g19/7g23/dg11/7g144/"]

/-- Packed bitset 35 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask35 : Nat := sunMask% [
  "g21/efdfffeg17/bg95/bfdg180/dg17/7ffff7ffffff7ffff7g113/7g83/7g72/7fffffbfffff3g272/eg",
  "17/bg32/eg32/bg188/7ffffffffdg25/dg30/4ff7fdg549/7g20/dg29/bg38/dg13/7g27/bf7g35/dg54/",
  "dffffdg45/dg11/7g25/dg12/bg11/bfffff7ff3f5g102/dg29/bg34/dg57/7f7g18/dffff5g33/5g25/dg",
  "12/dffff7g27/bg13/7g21/7g17/bg17/7f5g249/7fdg33/dg38/dffffffff8g14/afffffbff9g35/6g14/",
  "eg11/bg209/7ffff7g42/4ffff7g17/7g77/7g11/5g53/7g17/5g213/bg11/eg59/bg308/dg22/7fffeg35",
  "/ef7g21/7f7g12/effeg14/7ff7f7g102/dff7g35/5ff"]

/-- Packed bitset 36 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask36 : Nat := sunMask% [
  "g21/afffffeg17/ag13/7g83/dg203/7g10/d7g131/7g65/7g64/bfffffff7g11/6g59/efffbfbfffbg178",
  "/eg23/eg11/bffffffdg64/bbg43/dffff7g18/bg71/3ffff7g42/7g34/5g35/5g18/efffff7ff7g53/eg2",
  "5/7fffffffff7g25/5g35/5g315/eg23/6g29/7g83/bffdg11/7ffff7g24/7fffd7g34/ddg22/9fffffb7g",
  "24/dffffddg56/7g25/dg24/7g10/5g66/efffdg35/dg19/efffbfffffbg25/cffefdg57/7f7g22/d5g17/",
  "7g41/dg12/5ffff7g41/7g23/7g95/7g11/7g65/7g77/dg70/dg46/affffffffbg65/efffffeg188/eg26/",
  "7ffff7fffeg43/7g15/7f7ffffdf7g32/bg29/bfffffff7bffbffffffd5g35/7g17/7ffffdg12/5g51/bbg",
  "18/7g53/7g69/3bg13/6g63/bg319/dg22/7g41/7g23/7g27/7g59/effffffffbffeg80/"]

/-- Packed bitset 37 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask37 : Nat := sunMask% [
  "g17/5fffecdfffb9bg15/bcbffffe7g10/bg16/ag24/cdfffffbg16/99fffffffffbd9g159/4f5cffceg13",
  "/dffff7ffffff7ffdd75fffd5efffef7ffdd7fffdeffff4d5g16/e7ffffffdff6efffffffefffffdffffdg",
  "63/7dbg10/ag10/7b9fffa89g15/aeg10/6abfffffffffbfbffffadfffbabg52/af3fffff7fffffafffaff",
  "fffbg37/bfffeg13/bfffeg36/dg29/7g17/7g29/7fffffdg23/dg11/5g45/d8fffffffdfffdffffbbffff",
  "b9g10/4cg16/aaf4fffdfdff6g23/bbg166/7fffffdddg12/7ffffffffccf7fffcfdfffddffffefffffddf",
  "ffffffffccg13/efffcd4ff7fdg18/dfffefffffeg25/dffdfffffdg17/eff3g11/bfffffbffdfffff5fff",
  "ff4g14/affcff5ff7g32/3g22/dfffcg24/cffffefbfffffffffbeffff9dbfffdeffffag17/cedfffefdg1",
  "5/afbffffc9fffbebg33/bfbg15/bbbffffdbg10/bg11/b3fffb9g13/dffb915ffff7ffffb3g16/d9fffff",
  "bg27/ceffffbg38/3fffbfffffaffff8ag16/8efdffeeg25/bfffag25/dffdddfff9fbg11/7g16/d9fffff",
  "ffffbf3g10/99g12/dfff99dfffdddffffbg16/99ffffbbfffff7g18/dffdfdg21/dfffffdg14/7ffdffff",
  "f7fbfff1g14/affcf1effefd3ff6ffffffffaffeffffffffbffffb3ff3f1g28/9g37/bfff9dffffadffff9",
  "dg16/cfdfffcd7g11/bfffffffffbfbfffag22/5f5fffcefffffdg16/ecf6ff4cf7ffff5eg14/7fffff5d5",
  "g15/ee76fffc5g12/effff7g12/7ff5dg16/7f5fffffdfffbfbffffffdg10/bffffffdffff1fffffffffbf",
  "bfff7fffffbf1g12/dffffffff7ffdff7f7fffffffffbfbg15/3f1g21/ceffff9g17/9efffffbg11/affff",
  "bfffffdbg22/dfffffeeg29/affffbg17/cfdcfffedg30/dfffffefffeg10/5efffffeg13/dffcffeff7ed",
  "g15/effdg14/dg17/cfffffceg13/dffffffff8afffffffbfffffafffafbff9fffff7ag23/bffff6eg13/e",
  "fffffbfffefbfffag168/7efffeg31/5ffff5ffffeg12/5ffffc5g12/dfffd74fffc55g16/7ffffcdffffe",
  "g24/7g18/dffff7g10/dg17/d5fffff5ffffddg23/7g17/7ffffddg11/5g159/eg12/bg17/ef6fffag10/b",
  "affffbffffffaffffaag13/efffeffffeef3ff6afffffffafffffbfffafffffffbff3g164/cg10/bg18/7f",
  "ffff1ffff9afffeffffffbffffedfffffbg17/9cg10/bffffffbg15/efbffffbg18/dffdg14/5ffff7fffd",
  "cf6ff7c7g12/7ffff5fffdfffffff7g12/cfffcdfff7c5dff7efffffffefffffdfffddffffff7ff7g17/4g",
  "32/6g26/7g20/dffdff4ff7ff5ff6g14/dg14/5ff"]

/-- Packed bitset 38 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask38 : Nat := sunMask% [
  "g21/efdg23/bfffff7g59/bg17/9g11/9g180/dffff7ffffff7ffdf7dfffffefffff7ffff7fffdfffff4f7",
  "g17/7fffffffff6g19/dg204/3g338/aff5ffffffff7g199/dg24/7fffffdg16/dg24/efffff5ffffdg54/",
  "dffdfffffdg17/eff3g20/dfffff5fffff6g14/affcg38/3g176/bg17/bg31/7fffbg17/bf77ffff7fffff",
  "7g51/eg59/ag17/affdg68/9g55/bg17/9fffffdfffffbg17/dfffffbg24/dffdfdg27/dg14/7ffdfffff7",
  "fffff1g14/eg11/3ff6ffffffffeffeffffffffbffffb3ff3f3g102/dg62/cg23/eg14/eg20/5g17/ef77f",
  "fffdg12/effff7g12/7ffdg25/dfffbg19/bffffffdg26/bfbg39/bfbg15/bf9g27/dg17/bg53/dg41/bg2",
  "0/cffffdg30/dfffffeg14/5g23/cg23/eg17/dg23/cg14/dffffffffeg14/eg14/7g29/7g26/bg173/eg8",
  "2/75ffff77g71/dg34/5fffff5g29/7g17/7fffffdg11/5g192/6g32/ag14/eg11/3ff6g29/bg164/cg41/",
  "eg22/bg18/dg10/bg48/dffdg14/5ffff7ffffff6ff7f7g12/7ffff5fffdg20/effffdfff7f5g12/eg10/d",
  "g156/"]

/-- Packed bitset 39 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask39 : Nat := sunMask% [
  "g21/efdg21/bfffffff7g27/bg49/dfffffffffbfdg180/dg17/7fffffefffff7g275/7g302/bg29/effcg",
  "32/bg248/efffff4ff7fdg201/eg29/eg17/9g29/cfdfffffdg15/efffffffdg89/7g24/dffff7g23/dg93",
  "/bg17/cffdg29/bg29/dffffffffdg41/bg31/dfffffdg23/dg30/dffffdg21/dg20/7ffdg11/3g25/dg12",
  "/bg11/bfffff3ff3f5g102/dg29/bg118/dg105/bg11/bg41/bg19/dg27/dg17/9g23/bg29/dg41/bg20/d",
  "ffffdg81/7fdg33/dg23/eg14/dffffffff8g14/efffffbffbg35/7g26/bg209/7ffff7g41/74ffff7g17/",
  "7g54/dg34/5fffff7g29/7g17/7fffffdg11/5g225/ag14/eg23/ag17/bffbg308/dg22/7g11/7g42/efff",
  "fdfffff5g12/eg17/7g104/dff7ff7g38/"]

/-- Packed bitset 40 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask40 : Nat := sunMask% [
  "g17/5fffefdg57/eg49/dg11/dg180/dg23/efffff7g14/7g29/7g236/eg106/dg453/eg50/eg380/bg31/",
  "7g35/7g51/eg59/ag17/eg71/dg103/dg30/dffffdg42/7ffffffff7fffff3g26/7ff7g20/bfffff3ff3f5",
  "g108/7g56/eg23/eg53/eg20/eg40/dg63/bg41/bg19/dg27/dg17/bg53/dg41/bg20/dffffdg51/7g23/d",
  "g41/dg23/eg14/dffffffffeg14/eg14/7g229/7eg64/7g24/7g52/7g18/dg34/5fffff7g47/7fffffdg11",
  "/5g225/ag14/eg11/7ff7ffffffffeg20/3g308/dg17/5ffff7g54/eg23/eg167/"]

/-- Packed bitset 41 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask41 : Nat := sunMask% [
  "g21/efdg21/bfbfffff7g27/bg59/bf9g162/cg17/dg23/efffff7fffd7g29/7g24/dg69/dg137/bg13/bf",
  "ffbg61/bg224/bffffffdg31/cfffdg28/bbg173/dg13/7fffffffffdfffffdg17/ddg28/dd4ffffdg18/d",
  "g62/eg35/7g108/dffffeg11/bffffffdg36/dg15/effffffdg115/7g143/dffeg56/dg22/7g17/bg11/7g",
  "11/bg16/ddffffddg22/9fffffbbg24/dg56/7fbfff3g25/dg24/bffffb7ff3f1g70/dg31/dfffdg23/bfb",
  "fffbg28/eg53/7fffff7f7g18/efffd5g17/7g15/7dg24/dg12/dg10/bg11/bg21/bfbg39/bg17/7f1g162",
  "/dffffdg51/7g29/7g20/dg38/eg14/dffffffffabg13/afffbg10/7g29/6g14/efffffbfffffbfffbg251",
  "/d74fffd7g17/7ffffdg65/dg17/d5fffff5g29/7g17/7ffffdg12/5g196/bg10/bbg16/abg43/bfffbg10",
  "/bg308/dg22/7fffffffff7d7g29/7g16/ddfff7d5g12/efffffdg11/7ff7g77/7g26/4ff7g20/dg14/7ff"]

/-- Packed bitset 42 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask42 : Nat := sunMask% [
  "g21/afffffag17/afffffff7fffff5fffffffff7f5fff6f7fff7g59/bg164/cfffdfaffabfffffffdfffff",
  "ffff9dg11/5ffffbf4ff7d77ff6f7fffeg14/3ff3b7fffffffffe9f6fffd7eff7f7ffffbg34/ag29/acg11",
  "/efffffdffffeg23/bg11/eg18/cg55/bfff8fffffbf7fff5fffffff6fffeg37/bfffaf6fff6fffffffaff",
  "f8f3fffbfffff7g172/eg17/ecdfff6cfffffddfffbbfffff4ffff7fdg21/3bfffff1ffffe9fffff6ffff7",
  "g11/7bg31/bg11/dffff79g17/bg11/7ffff5g18/3g35/3ffff7g30/afffafffffff5fffff8fffafffffaf",
  "dffffdffffffdfffe5g24/9fffbffffff59fffaf7fffe7ffffffafffaf7g32/ecf9g11/5ffff7bffe6ffff",
  "fcf9fffddffffffdffff7dffefffff7f7g12/3ff755ffff55bffecfffffc7ffffffbg15/55g21/acdg22/8",
  "dfffeffffffdffffaefffffcffffefdg40/8ffffeffffffcg10/bdg23/efeffeeg22/66f7fff7fefffff6f",
  "f7ef7ff6fffffeg14/7ff77g13/6fff6g11/effff7g30/efeffeeg13/cffefffff6efffffffefffefffffe",
  "f5ffffffff7g24/eg25/7ff7g26/dffbffdffbffffffff7ffff7fffffffffbf7ffff5dffffff5fff57g28/",
  "1dffff15ffffff7fff3g11/9fffffb7g24/dfffffdffbffffffff7ffffffffbfffff37g17/5f5ff7f5fff7",
  "g14/5ff75fffffddg10/57fff77fffffff7ff7fffffbd5g28/eg17/0fffffff5fff5fffffffefffcg25/3f",
  "ffffffffcg11/0fffffffafffafffffbg25/cffefdefffefffffff7g17/5fffddg12/7ff6fffff7g17/77f",
  "ffff45g10/dfffff77ffffff7ff7ffffff77g23/dg12/5ffff7dffffdg18/7g16/7g12/5g10/7dfffff7g5",
  "1/efffffeg17/7dffffb7ffff77g11/5g28/75ffffb7g10/e7g22/7g46/effffff775fff5fffffefffffff",
  "dffefdfffff7g12/5fffffffff4g11/47fffff7ffffcf7ffff7ffff57g36/dfffffdffaffffffff7fffffa",
  "fffff5ff7fffff7g32/dfffff7fffffeff7ffafffff7g179/cffeeg13/efff6ffffeg11/eefffffff5ff7f",
  "7g18/5ff757fffff7dfffffefffefeff6f7ffffcf7g10/7g21/bg29/b5f5fff55bffbbfffffd55ffff5fff",
  "ff7g22/37ffffbg12/7ffffdf3fffbffffbf5g46/1dfffb9fffff5g10/7f5fffff5g28/9fffff9fffff57f",
  "fff77g15/b77g21/affffffbg13/efff7ffff33g13/6ff7g26/7fffffffff3fbfffbf6fff3fffffffbfffb",
  "g10/bg167/bdfcffaffffffffdg17/3ffff7fffaefcff74ffffefdg21/35fffffdfffffdfefffcffff677g",
  "15/bf7g22/dffffeg18/7ffff757g15/755fffefffffef7g16/5fffffd5fffedg10/67g10/7g32/9g17/8f",
  "fe0ffff6g11/eaf4ff74fdff6g20/3ff77fffff2g11/0fffffffbfffffffffbfffff5f"]

/-- Packed bitset 43 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask43 : Nat := sunMask% [
  "g27/bg17/bg13/7g11/dfff6f7fff7g59/bg170/bffbbg17/9g12/7ffffbfffffdffffff7g18/3ff3b7g10",
  "/9ffffff7fff7f7ffffbg65/cg11/eg10/eg23/bg30/cg55/bfffffffffbf7fffdg11/eg43/6g11/afffcf",
  "3g182/eg23/ecg10/bffffffcg28/3bfffff9fffffdg10/7g11/7bg175/bg17/9g11/dg16/dg24/9g10/df",
  "fffff7g11/ag58/7bffeffffffffbg26/7f7g12/7ffff7ffffffbg10/7ffffffbg16/7g46/cdfffeg11/be",
  "fffffcffffefdg45/effffffcg10/bdg28/eeg23/ef7fffffefffff6ffffffff6fffffeg17/7g14/6g15/e",
  "g40/eg23/6ffffffffeg71/7ff7g32/dffbg23/bf7ffffdfffffff7fffd7g28/bdffff9dffffff7g15/9ff",
  "fffb7g30/dffbg17/bfffffbg23/7f7fff7g14/5ff7fffffffdg15/7g17/bf5g46/afffffff5g11/efffcg",
  "35/cg19/efffafffffbg61/5fffdg22/7g17/7ffffffeg18/7ffffff7ff7g50/dg65/dg63/eg23/bg53/bg",
  "82/effffffffdfffffffffeg12/dfffff7g12/dfffffffffeg12/7fffff7ffffeffffff7fffff7g45/afff",
  "fffff7g53/dfffff7g17/7g206/eg11/eeg10/7f7g18/5ff7d7g12/efffffeff6f7ffffcf7g63/df5fffdg",
  "11/dg41/bg19/3fffbg53/9dfffb9g18/5fffffdg28/9fffff9ffffff7fffff7g15/bf7g28/bg13/efffff",
  "fff3bg13/eg29/7fffffffffbfbfffff6g26/bg170/dffag26/3ffffffffaefefffcg28/bdfffffdffffff",
  "feg26/bg54/d7g16/d5fffefffffef7g22/ddfffedg10/eg44/9g17/9fffbg17/afffffeg25/3fffffffff",
  "bg19/bg17/"]

/-- Packed bitset 44 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask44 : Nat := sunMask% [
  "g21/ag23/bg13/7g11/5g238/dg36/7g10/d7g53/7g39/ag30/eg77/eg59/afffffff7fff7fffffff6fffe",
  "g47/6fffffffefffaf3fffffffff7g196/eg11/bffffffcg47/eg66/7g30/7ffffdg54/3ffff7g72/dffff",
  "5g35/5g18/eg38/eg23/eg25/7fffffffff7f7g23/7g35/7g166/efeg26/eefffffffefffff7fffef7ff7f",
  "ffffeg36/6g11/eg37/eg26/6ffffffffeg11/5ffffffff7g83/bffdg16/7g11/7g12/5fff57g34/55g10/",
  "bg11/9fffffb7g24/dfffffdg26/bg20/7ffffdfff7g25/dg24/7g10/5g46/0g19/efffcg35/dg11/0ffff",
  "fffefffafffffbg25/cffefdefffeg46/7fffff7g24/e7g10/dffffff7fffffffff7g31/dg17/7g24/7g16",
  "/7g23/7g83/dfffff7fffff7g11/7g124/7g19/dg45/5g23/5g46/ag20/7g65/7g183/eg34/eg43/7g10/e",
  "ffff6f7ffffcf7g32/bg29/b7f7ffff7g10/d75g33/77g17/7ffffdf7g10/7g46/3ffffbbfffff7g12/7g5",
  "3/7g16/77g46/7ffff33g13/6g39/7g11/bg11/bg179/dg31/7ffff7ffffffefff7ffffffdg28/dg11/dff",
  "fff7g70/7f7g16/d5g11/7g23/7g27/7g53/e0ffff6g11/effcfff5fdg45/0g23/5f"]

/-- Packed bitset 45 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask45 : Nat := sunMask% [
  "g21/eg23/bfffffff7fffff7g17/7g63/bg164/cfffdg13/dfffffffffdg12/7ffffff7fffd7fff7f7g41/",
  "7eg44/eg30/cg11/eg65/eg59/afffffff7g11/6fffeg55/efffafffffbg202/6g11/bbfffffcffff7g47/",
  "7g11/7bg43/dffff7g18/bg16/5g54/3ffff7g42/7fffffffffefffffeg18/dg35/dg18/efffef7g35/dg1",
  "1/5ffffffffeg35/7g25/5g11/7g23/5g166/eg37/efffff6ffffffff7fffffeg48/eg35/eg28/6eg11/eg",
  "41/eg25/7ff7g26/dfffffdg16/7g11/7g16/d7g34/9dg22/9fffffb7g24/dfffffdg26/bg23/7f5fff7g2",
  "5/dg33/bf5g66/efffdg35/dg19/efffbfffffbg25/cffeg59/7g24/c5g17/7fffffffff7g31/dg12/5g70",
  "/7g58/eg29/bg53/bg217/dffffffffaffffffff7fffffafffff7ffffffff7g44/efffffefffff7g206/eg",
  "11/eeg42/7g12/eff6f7ffffcf7g62/bdffffff7g10/d5fffff5g29/7g17/7ffffdfbfffbffffbf5g46/bf",
  "fffb9g18/5fffff5g28/bg12/7fffff7g15/bf7g52/bg13/eg39/bg23/bg10/bg168/dfdg11/dg17/3ffff",
  "7fffbefffffeg35/dg18/7g15/bf7g51/7d7g16/d5fffffffffef7g22/d5g15/6g11/7g32/dg26/6g11/ef",
  "feffffffff7g68/"]

/-- Packed bitset 46 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask46 : Nat := sunMask% [
  "g45/bg13/5g11/5fffef7g228/dfffdg36/5ffffffdg29/bff3f7g17/7fff7f7g70/cg22/eg23/bg30/dg6",
  "5/bf7fff5fffffff6fffeg43/6fff6fffffffefffdf3fffffffff7g196/eg18/cffffffdg22/bg241/dfff",
  "fdffffffdffff5g24/dg17/7g11/eg58/7fffe7fffffefbg16/7fffffffff7f7g12/7fff77g17/7g22/77g",
  "172/eg22/76f7fff7fefffff6ff7ff7ff6fffffeg17/77g13/6fff6g16/7g53/efffff6ffffffffeg11/5g",
  "95/dg16/7g11/7ffffddffffff5fff57g28/3dg12/7fffbg11/dfffffb7g24/dfffffdg26/3g20/7ff7f7f",
  "ff7g14/5ff7g43/5g46/0g19/efffdg47/0fffffffeg35/cg35/dfffdg22/7g17/7g18/dg16/7g31/dg17/",
  "7g72/7g51/efffffeg17/7dffffb7ffff77g40/75g16/e7g76/77dfffdg13/dg10/7g34/77g10/df7fffff",
  "ffff57g45/affffffff7g59/7ffffffff7ffffffff7g201/7g25/7ff7f7g18/7ff757g23/7ffffdf7g10/7",
  "g51/b5f5fffdg11/df5g59/3fffbg179/bg17/7ffff33g13/6ff7g26/7g17/6fff3g191/dg31/bffffffff",
  "ag35/bdg13/efffdg47/dg29/d7g16/d5g11/7g84/dg21/0g23/4fdg23/3fff7g17/0g23/5f"]

/-- Packed bitset 47 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask47 : Nat := sunMask% [
  "f8ef48f830c2f666d4fdeccdf33951f02840f931f9f2fa62f2af42fffffff9b9d9fffffffeeeeef1a040f0",
  "2ff0f222f3f0f840f1b179f13551f13173f6f45ffff8c8f22262ffe4cc60afff1020ffe020ffccecffff79",
  "ff202aff3b33ff66ffff04a4ffffffff88a9ff4464ff5f6cff0024ff602fff0022ff00fcff3333ff0124ff",
  "5575ff42bfff8cf8ff62f2ff75ecff6feeeeffffffff64d4cffcdcffffff4f6cc45f75fd6ffef64fe5c6cf",
  "ecdcefffee4f6fc67f75d74f6cc44f6ff46f6fc54ffcc45f7fdd4f6ccf5f75d7cffcdedffdddg13/4f048f",
  "02049f020f8fceccef33959fa3e6af931f9fffffff0a44afdb9dff8a9e8f46f4cfc644cf9a8c8f03ffffca",
  "ac9f2fa6afffffff4a548f9315ff2305efcf8e8f2226af5e44c61b4483f244f212f70fdfcccf37d5971bd5",
  "1b9bdf923fe6621a64aa9acfcabafeef564c57d7555212440612ff2bbaec9g12/a13440313553633472aff",
  "eeabb2662ffffff77ff5df66f44676f54ceefccf77f55467f4d5ffffd66ff6646eff6deeffcceefdcf66fc",
  "fffffff466f44467ff5466f456eff44577f5d4e6f44577f5766ff56cfffccfffffff7ef4fe0a0491120416",
  "22051ccfccdf33951113951fbf3fb22fa63ffffffa8a8df88b9c9dceccf5c6645ff204151fff1002f4380f",
  "841113551002545193173427253fcf8c966667ffffffff3f37b337377337953dffddffb7b5393f953bbfbf",
  "b37fb7313f57f9bffdfbbfbfbd7f557df7557137173577ff7ffffff77fff7337153d775579375d35371fbf",
  "fffffff7373g12/13f240733351ffffddf33b51032a501b33f923fe6223f6468baadc8babcc476f445f77f",
  "58faac84b2ff1432a41fbfaca133f51ffffff13b3535332528ffaca67f66677f74469a04a116044212050d",
  "dfdddff7dd5f1a840ffffff23fa6211a6c289aadc99b9fbcdeccc5d6444456444ffffff0122f721f840113",
  "151f92fc0557557533153affafa33337b75e4f4g144/75a26c512144212454cdeccef33b554128fc1933fd",
  "23fe6699bddf89a8fca9a9ccffffff5f645413315f612ff481226501f8441f3155a32666f1315f6338d68d",
  "f8cc23af6675ec446fa2487f2362ffffffcfeeceff3b514f6e445f77ffeffae24faff2cfaadccfabccffff",
  "ff5f664c5f2a4f4faff06f2241cffa40dfbbd9ffffff5fb3534f3372cffad86f22637fe644ffa0489fa8ca",
  "ffffffefefeeff39514f28401f31fd2ffff23fa662ffa8dc9fb9d96f66665f66450f2f404f2ff00fa2414f",
  "f8421fb1511f35511f3353ffffff8ff8c92f22627fe4ec60e04870604120e050ccecfcf3795144ff447971",
  "f9aafbfa88fdca8ce8dcaaebea4464c55c644c40604040fff080664164fc44f97151006440197153427052",
  "ccfccc23626277e66662a8f8ffffff2232ffdeecfdf339f1ffffff3bb3fbg12/8ab8fcfaa9f8f664f65fe4",
  "f48aacf8f22ff12622f346fff4dbfdf902a4f0ffb9fb6632f2dff9f92222ffffffff61e04871f5517171d9",
  "fdeccff37f5371f951ffffff67fe6661e4cfe9e8fcebf9c8f56444ffeecc61f0f0696ff0edeadb69f84071",
  "7f596165fff9f9db6b7252edf8dfffffff75f44460b0c8f131c820b0d8ccfcccf739d9203fc81931ff2ffa",
  "eaffffff88b8dc8cbdce4474fc5f74cf2332fa4f3ff80032c900f8cc1131ff0034c81131dff371dbffffff",
  "2232ea75f4ccf0b0ffb23266a8305fddfffdf33d55803944b931ffa2fa6798b746a8b8dc88f9ccg18/c23f",
  "f4f0324591f955933557ffffffd13157c6745f8fffccafbf66fff676e8e4f8ffffffef7458ccecccffffff",
  "c8fcd8dbfff9ffffffc8fccac8ecdcc8edcccffc4cdc644cc1f448f26ffaccefe9f2fe6ff57f5fc06c4cf1",
  "f55be2745addfddff36e7ff5e44d64a0cc1ff0446564d4ccefccffb9fd446c449dbdfd66fa66ffffffcca8",
  "df8ce9cc4465445cf444046044442fff456f458cffdc373f77842d44953157ffffffacf9ccaf22f6f5ff44",
  "7fafe8ffffffafa0f4fffdfdff39f70f28e03ff3fb2ffae20fa5ffafaffeafa9e84ff4e45f64e40f20e04f",
  "2ff0ff26e10ff8e01f31f90f2ce01f31f3cff8ff8ff8e9ff33f7ffecec6cef4c383f40282f51ccefccff7f",
  "550c2fc01f3ff96aff6248bf6288afdcf8afc8ffffff5c6ff4082f406a6fff482f614dff443b7f73082f50",
  "193f535b3f5f8cffc86a2f6affffff6cff4c546f4f646f54edefccffffddf46f4f5f7fff66ff6644ef4eff",
  "fffffcefcc446fc55d7f55446f44f66ff6446f454fff44777f77446f4f557ff7c67ff6ccffec777ff775ef",
  "4464e44c3f2262a8a8dfccfeccffffff002841bb33fbaffaea88adca8aa9df88a9c856644c7e6e7620284f",
  "446ff4f0224500f84f31315100244231315356f052ffffff2ff36275e444f2a26af22262222272eeeeeef3",
  "3b73222f623f33fba2fa6222af6fffffffaabbeaff66667e6666aafaeaff2ff262266326fe62333b732626",
  "62bbbbff623672fefaea22a26277f766g144/70b06a113151ffffffcffcdcf379d1203c41ffffff6aff624",
  "0b44f88b9dc88bfc84c74c4fc76c6313f51513ff588bacd8afad899355100344099b9db5335538cfaca223",
  "26275f444f8af48182340a8a9dfccedccfbf9514c6d44193ff92ffb6248a74288a9dcfaa9c84f65f45ce54",
  "409a1406e2ff008334108ff40f93155fffffff9315b4e755f8cfbc86a636f7de546g144/"]

/-- Packed bitset 48 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask48 : Nat := sunMask% [
  "f0af48f02040f46454fcecccf33951f02840f931f9f2fa62f0af42fffffff9b9d9fffffffeeeeef02040f0",
  "2ff0f222f3f0f840f13151f13551f13153f6745ffcf8c8f22262f5e44460afff1020ff2020ffccecfff339",
  "ff0028ff3b33ff66feff00a4ffffffff88a9ff4464ff5c64ff0020ff402fff0022ff00f8ff3333ff0024ff",
  "5575ff423fff8cf8ff22f2ff75e4ff6fe6eeffffff6f64d4cfecccffffff4f6cc45f75fd6ffee64fe4c6cf",
  "ecdcefefee4f6fc45f75d54f64c44f6ff44f66c54ffcc45f75d54f64cf5f75d7cffcdedffdddg13/0a048f",
  "02048f020f8fcecccf33959f22a6af931f9fffffff0a44af9b9ddf8a9c8f46f4cfc644cf8a8c8f02ffff8a",
  "ac9f2fa6afffffff02448f1315bf2305afcf8c8f2226af5e44c61a4483f244f212f50edecccf33d51313d5",
  "1b9bdf923fe6221a442a9acdcabafea6564447d7555212440612ff0a9aec9g12/212440313553633452aff",
  "eea232662ffffff77ff5d566f44666f54ceefccf77f55466f445f7ffd66ff6646eff6ceefdcceefccf66f4",
  "fffffff466f44466ff4466f4546ff44577f55466f44577f57467f56ceffccffffff77ef4f60a0491020412",
  "02051cceccdf339511139513b33fb22fa63ffffff88a8dd88a9c9cceccd5c6445ff2041513ff1002f4100f",
  "841113151002441113153423053fcf8c9666667ffffff73f37b337373337153dffddff379531379539bf9f",
  "b33fb7313f55f9bf9dfbbfbfb5775575f7557137153537ff3ffffff77ff771371535775571371535371f3f",
  "fffff337373g12/13f240333351dfffddf33b51032a401b33f923fa6203a6428baadc8babc84766445f77f",
  "58baac8432ff0032241fbfac8133351ffffff1333534332528ffac867666677e64461a048112040212050d",
  "dfdddf77d55f12840ffffff23fa6201a44289a8dc99b9d9cdeccc5d6444456444ffffff0122f101f840113",
  "151f12f40557557533153affaea33337375e4f4g144/61a04c112044212054cdecccf339550128f41931fd",
  "23fa6699bddf89a8dc89a9ccffffff5d644411315f412ff401224501f8441f3155232666f131574330568d",
  "f8cc232f6675e4446fa2487f2262ffffffcfeeccff3b514f6e445f77fd6ffa624fa6f2cfaadccfabc8ffff",
  "ff5f66444f224f4f2ff04f22414ffa40dfbbd9ffffff5f33534f3252cffac86f22627fe6446fa0489fa8c8",
  "ffffffefeeeeff39510f28401f31f92ffaf22fa662ffa8dc9fb9d96f66665f64440f2f404f2ff00f22410f",
  "f8401f31511f35511f3153ffffff8ff8c82f22627fe44460e048106040206050ccecfcf37951446c441971",
  "f9aafaea88ecca88e8dcaaebea4464445c6444006040406ff000624144fc44f17151006440117153427052",
  "ccfccc22626277e66662a0f8ffffff2220ffceecfcf339f1ffffff3b33fbg12/8aa8fcfaa9f8f664f45e64",
  "f48aa8f8f22ff02222f346fcf49bb9f90224f09bb9fb6232f29ff9f92222ffffffff61e048717151717151",
  "edeccff37951717951ffffff67fe6661e44fe9e8dce9e9c8656444fdeccc6160f0616ff0e9eac961f84071",
  "7f516164fff9f9db637052edf8cfffffff75e44460b0c8f030c82030d8ccfcccf339d9003fc81931ff2ffa",
  "eaffffff88b8dc88b9c84474fc5c74cf2232ea4f3ff80032c900f8c81131df0034c81131db5331dbffffff",
  "2232ea75f4cce0b0ffb23266a0305fddfdddf339558038449931fda2fa6680b44688b8dc88b9ccg18/c03f",
  "f4f0324591f955913155ffffff913157c6745f8cffccaf3f66f7f666e0e4f8ffffffef6458ccecccffffff",
  "c8ecc8d9fdf9ffffffc8eccac8ecdcc8edc8cf644cdc644cc06448e26ffac8eec9c0fc4fd5755dc06448d1",
  "755bc2745addfddfe2666ff5e44c64a04c1ff044646454ccecccffb9dd446c449db9fd26fa66ffffff8ca8",
  "df8ca9cc4464445c6444042044442fff4466458cffcc373f77042444153157ffffff8cf8cc2622f675ef44",
  "6fafe8ffffff2f20f0dffdfdff39f10f28e03f33fb2ffae20fa4efafaafe8fa9e84f64e45f64e40f20e04f",
  "2ff0ff22e10ff8e01f31f10f24e01f31f34f30ff8ff8e83f33f3ffecec6cef4c182f40282f50ccefccff7f",
  "55082f40193ff92aff6208af4288afdcf8afc8ffffff5c6ff4082f40482fff082f414cff443b3f73082f40",
  "193f535b3f5f8cffc82a2f62ffffff64ef4c546f4f646f54ccefccffffddf46f4f5d7ffd66ff6644ef46ff",
  "ffffccefcc446f445d7f55446f44666ff6446f454fff44777f77446f4f557ff7467ff6ccffcc777f7775ef",
  "4464e44c3f2262a8a8dfccecccffffff0028403b33fbaafaea88acca88a8df88a9c84464447e666600204f",
  "446ff4f0224100f84f113151002440113153423052ffffff2ff26275e44462a26a322262222272eeeeeef3",
  "3b73222a623b33fb22fa6222a66fffffffaaabea6666667e6666aaaaea6f2ff222226322fa623333732226",
  "62bbbbfb623272aefaea22226277e666g144/60b048113151ffffffccfcccf33951003840ffffff22fa620",
  "0b44f88b8dc88b9c84474445c7444113f51513ff188bac988f8c811315100344099b9db5331538cf8c8223",
  "26275f44468af48182140a8a9dfccedccfb39514c6d44193ff92afb6208a54288a9dcf8a9c84c65f45c654",
  "4082140482ff008234108f940f93151fffffff931534e755f8cf9c82a236f7de544g144/"]

/-- Packed bitset 49 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask49 : Nat := sunMask% [
  "f0ef48f03042f66654fdeccdf33951f02840f931f9f2fa62f2af42fffffff9b9d9fffffffeeeeef12040f0",
  "2ff0f222f3f0f840f13171f13551f13173f6f45ffff8c8f22262ffe44460afff1020ff2020ffccecffff79",
  "ff202aff3b33ff66ffff04a4ffffffff88a9ff4464ff5f64ff0024ff602fff0022ff00fcff3333ff0124ff",
  "5575ff423fff8cf8ff62f2ff75e4ff6fe6eeffffffff64d4cffcdcffffff4f6cc45f75fd6ffef64fe5c6cf",
  "ecdcefffee4f6fc67f75d74f64c44f6ff46f6fc54ffcc45f7fd54f64cf5f75d7cffcdedffdddg13/4f048f",
  "02049f020f8fceccef33959f23e6af931f9fffffff0a44afdb9dff8a9e8f46f4cfc644cf9a8c8f03ffffca",
  "ac9f2fa6afffffff42548f1315ff2305efcf8e8f2226af5e44c61b4483f244f212f70fdfcccf37d51313d5",
  "1b9bdf923fe6621a642a9acfcabafeef564457d7555212440612ff2bbaec9g12/213440313553633472aff",
  "eea332662ffffff77ff5df66f44676f54ceefccf77f55467f455f7ffd66ff6646eff6deeffcceefdcf66f4",
  "fffffff466f44467ff5466f4566ff44577f55466f44577f5766ff56cfffccffffff77ef4f60a0491120412",
  "22051ccfccdf33951113951fbf3fb22fa63ffffffa8a8df88b9c9dceccf5c6645ff204151fff1002f4300f",
  "841113551002545113173427253fcf8c9666677fffffff3f37b337377337153dffddff37b5313f953bbfbf",
  "b37fb7313f57f9bffdfbbfbfb5775575f7557137173577ff7ffffff77fff73371535775571375535371f3f",
  "fffffff7373g12/13f240333351ffffddf33b51032a501b33f923fe6223f6468baadc8babcc476f445f77f",
  "58faac8432ff1032241fbfaca133f51ffffff1333535332528ffaca67f66677f74461a04a116044212050d",
  "dfdddff7d55f12840ffffff23fa6211a64289aadc99b9fbcdeccc5d6444456444ffffff0122f721f840113",
  "151f12f40557557533153affafa33337375e4f4g144/75a26c112144212454cdeccef33b550128f41933fd",
  "23fe6699bddf89a8fca9a9ccffffff5f645413315f612ff401226501f8441f3155232666f1315f6330568d",
  "f8cc232f6675e4446fa2487f2362ffffffcfeeceff3b514f6e445f77ff6ffa624faff2cfaadccfabccffff",
  "ff5f66445f224f4f2ff06f22414ffa40dfbbd9ffffff5f33534f3372cffad86f22637fe644ffa0489fa8ca",
  "ffffffefefeeff39510f28401f31fd2ffff23fa662ffa8dc9fb9d96f66665f66450f2f404f2ff00f22414f",
  "f8421f31511f35511f3353ffffff8ff8c92f22627fe46460e048306041206050ccecfcf3795144ff443971",
  "f9aafbfa88fdca8ce8dcaaebea4464455c644400604040fff000664164fc44f17151006440117153427052",
  "ccfccc23626277e66662a0f8ffffff2232ffdeecfdf339f1ffffff3b33fbg12/8ab8fcfaa9f8f664f65f64",
  "f48aacf8f22ff12622f346fff4dbfdf90224f0ffb9fb6632f2dff9f92222ffffffff61e048717551717151",
  "fdeccff37f53717951ffffff67fe6661e44fe9e8fcebf9c8f56444ffeecc61f0f0616ff0edeadb61f84071",
  "7f516165fff9f9db637252edf8dfffffff75f44460b0c8f131c82030d8ccfcccf739d9203fc81931ff2ffa",
  "eaffffff88b8dc8cbdce4474fc5f74cf2332fa4f3ff80032c900f8cc1131ff0034c81131dff371dbffffff",
  "2232ea75f4ccf0b0ffb23266a0305fddfffdf33d55803944b931ffa2fa6790b746a8b8dc88f9ccg18/c23f",
  "f4f0324591f955933557ffffffd13157c6745f8fffccaf3f66f7f676e0e4f8ffffffef7458ccecccffffff",
  "c8fcd8dbfff9ffffffc8fccac8ecdcc8edcccff44cdc644cc1f448f26ffaccefe9f2fe6ff57f5fc0644cf1",
  "f55be2745addfddff3667ff5e44d64a04c1ff044656454ccefccffb9fd446c449dbdfd26fa66ffffff8ca8",
  "df8ce9cc4465445cf444046044442fff456f458cffdc373f77042544153157ffffffacf9cc2722f6f5ff44",
  "7fafe8ffffff2f20f4fffdfdff39f70f28e03ff3fb2ffae20fa5ffafaffeafa9e84ff4e45f64e40f20e04f",
  "2ff0ff26e10ff8e01f31f10f24e01f31f34ff0ff8ff8e9ff33f7ffecec6cef4c383f40282f51ccefccff7f",
  "550c2f401f3ff92aff6208bf6288afdcf8afc8ffffff5c6ff4082f406a6fff082f614dff443b7f73082f50",
  "193f535b3f5f8cffc86a2f62ffffff64ff4c546f4f646f54edefccffffddf46f4f5f7fff66ff6644ef46ff",
  "fffffcefcc446f455d7f55446f44f66ff6446f454fff44777f77446f4f557ff7467ff6ccffec777f7775ef",
  "4464e44c3f2262a8a8dfccfeccffffff0028413b33fbaffaea88adca8aa9df88a9c85664447e667620204f",
  "446ff4f0224500f84f31315100244231315356f052ffffff2ff36275e444f2a26af22262222272eeeeeef3",
  "3b73222f623f33fb22fa6222af6fffffffaabbeaff66667e6666aafaeaff2ff222266326fe623333732626",
  "62bbbbff623672fefaea22226277f766g144/70b06a113151ffffffcffcdcf37951203c41ffffff22ff620",
  "0b44f88b9dc88bfc8447444fc7646313f51513ff588bacd8afad811355100344099b9db5335538cfaca223",
  "26275f444f8af48182340a8a9dfccedccfbf9514c6d44193ff92ffb6208a74288a9dcfaa9c84f65f45c654",
  "40921406e2ff008334108ff40f93155fffffff931534e755f8cfbc86a636f7de546g144/"]

/-- Packed bitset 50 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask50 : Nat := sunMask% [
  "feeffdfefffffef6d7fffffffffdddfefdfffffffdfffffff6eff7g31/77ff7fff7fff6fff7ffffffff77f",
  "7f77g12/dfdf66ef7ffecdd6bag27/6bebfffbf3ffffffff6feg16/df7ffffecffffafff79bffffff6ffcb",
  "g12/affffdfdff7bffff8dfcff7ff6fffdecg298/bfdg18/bffffdffffff9ffffff6fefeeeffffeg10/ddf",
  "f7fdfffafec6faffafffffbg14/3ffb7f3ffbef3ffaefffffff7ffeg150/e2afff9bbfdff6ffdg10/ddf13",
  "b9dffbfbg14/bbfddfffffffdffddffeefdg13/0ffffff7g10/2fafff9bb9g11/cdff6eefffffffff7fffb",
  "g23/39g10/bffffff37ffff9bg18/7ff7g19/7fff7g19/37ffbffffffff7ff7g16/ef77f3f3fffffffbfbf",
  "f232bf6fbf3fbffffff27fee6g12/777ff7ffffffffefee6f6ffffffee7fbffeag12/33bbf37ffff6affee",
  "a67f6e777f7ff7ffdfbdfffed2ff5d2fffffffffdd5g18/3ffff3g21/5c5ffffeeffffff3ff3f72fffc2g1",
  "0/ebfff5df7ffbf3fffffffff7ff7ff5f5g144/77fffddffffcg17/54feffefdfffdg12/cffcfeg14/ecdd",
  "ffffdff5fff7ffffffcdffeeffffffeff6eff5f5ff77fff6effffe67ffeffdecdcffffffffbfeg19/6f6fe",
  "g19/effeg16/66efffefef7fbg13/eg13/7ff3ff7f3fffeffeff6f66ef7fe6ffffecfcffbfceg14/bdd1df",
  "a9cefffbfdffffffffefe6fffag10/77f7ff66c5ffefccdfffffdff6e5dfffc2ffffffff37ffbf33ffffff",
  "ffbffefbff6effffffff66effafefffd26g23/dg36/6ffdffeffc45ffff8ffff1g19/d7ff7ffffffcffffc",
  "67ffffffeffeeffcfcg23/5g27/cfeffffffff75f7ffeffdffeffcff7ff76ff6f7cffffefffffffff6f7ff",
  "fdff6f7ef6dffdfdg12/7bf7fbffffff77f7fbfffffffbfff7f3g16/efeeg15/777f7fffeeffffffe6f6ff",
  "2fffffb6bfff2ffffff6f67fffbfffb6b7ff2effefffffffff7fef6efbdffffbfef3ff2dg10/9df2f7fcg3",
  "1/df75g16/3fff0ff2cfffffcfffffff7ff7ff1f31dfff7bffffffff6f76effffcdff2b5fffaffeefcf5ff",
  "fffffffbfdf5fb39f7fbfbg15/af9deg25/33ff7fffffff1ffd7g13/5f5f7g10/ddfffffffff7f6g16/dbg",
  "12/dbfddffbfffbffffffeffeeag15/dddfdf4fdffffccf36ffeefffe9f3ffefffffffff6feff1f5dbf3fe",
  "fedffddff76efff5e4dd66f4fcdfffdc75f4d6fffffffffdfdfffffffdfffdg12/cefcdg14/cf4c5ffffdc",
  "ecffffdffff5ccffdeg12/d5ffd7fffffffdfdddfff6f6g157/effeefefff7g12/9fbg15/eeffee8ag17/c",
  "fff7ffefeceaefff6fffe55dfff7ffffff3ffff799g10/acffec7eefeeg11/cg11/6g11/dg20/effeg14/7",
  "ff5ff7ff5ffeffcffeff6fffffdg14/eg11/7ff6fffffcg12/efe4ffffffffaffag41/9g10/75dffffefff",
  "fafdfcfeffffff7df8fffdfffffffbf2fffbf3fdg13/eff7ffffecg290/76feg21/bfff32ffff7g12/efff",
  "eg20/efeffffffff73fff7bffbffabg10/2ffefbffffff77fff7befeebf6fef777fef7ffffff9affcfacg1",
  "6/cfefcff9g16/8ag17/cefcfffffffee6fff9fffcg26/e7fff8fffcfff7fffffefdg145/"]

/-- Packed bitset 51 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask51 : Nat := sunMask% [
  "feeffdfefffff6f6d7fffffffffdddfefdfffffffdfffffff6eff7g29/df77ff7fff7fff6ffd7ffffffff7",
  "7f7f77g12/dfdf666f7ffecdd6bag27/2babfffbf3ffffffff6feg16/df5ffffecffffafff79bffffff2ff",
  "09g12/afffddfdff6bffff8dfcff7ff6fffdecg298/bfdg18/bffffdffffff9ffffff6fefeaeffffefffff",
  "fff7fddff7fddffafcc6f2ffafffffbg14/3ffb7f3ffb6f3ffaefffffff7ffeg150/e2afff9bbfdff6ffdg",
  "10/ddf13b9dffbfbg14/bbf9dfffffffdffddffeefdg13/0fffdff3g10/2fafff9bb9g11/cdff6eeffffff",
  "fff3fffbg23/39ffffffbfffbffffff37ffff9bg18/7ff7g18/77fff7g19/37ffbffffffff7ff7g13/bffe",
  "f77f3f3fffffffbfbff232bf6fbf3fbffffff27fee6g12/777ff7ffffffffefee6f6ffffffee7fbffeag12",
  "/33b3f37ffff6affeea67f6e777f7ff7ff5fbdfffcd2ff1d2fffffffffdd5g18/3ffff3g21/5c5ffffeeff",
  "ffff2ff3f72fffc2g10/ebfff5df7ffbf3fffffffff7ff7ff5f5g144/77fffddffffcg16/d547effefdf7f",
  "dg12/cffcfeg14/ecddffffdff5fff7ffffffcdffceffffffeff6e7f5f5df67fff6effffe67ffeffdecdcf",
  "fffffffbfeg19/6f6feg19/effag16/66efffefef7fbg13/eg13/7ff3ff6f3fffeffeff6f66ef7fe6ffffe",
  "cfc9fbfceg14/b9d1dfa9cefffbfdffffffffefe2fffag10/77f7ff66c5ffefccdfffffdff6c5dfffc2fff",
  "fffff37ffbf33ffffffffbffefbff66ffffffff66eff8fefffd26g23/dg36/6ffdffeffc45ffff8ffff1g1",
  "9/d7ff7ffffffcffffc67ffffffeff6effcfcg23/5fffffffff7g17/cfeffffffff75f7ffeff5ffeffcff7",
  "ff76ff6f7cffffefffffffff6f7fffdff6f7ef6dffdfdg12/73f7fbffffff77f7fbfffffffbfff373fff7g",
  "12/efeeg15/777f7fffeeffffffe6b6ff2fffffb6bfff2ffffff6f67fffbfffb6b7ff2effefffffffff7f6",
  "f6efbdffffbfcf2ff0dg10/9df2f3fcg31/5f75g16/3fff0ff2cfffffcfffffff3ff7ff1f31dfff7bfffff",
  "fff6f76effffcdff2b5fffaffeefcf5fffffffffbfdf5f339f7fbf3g13/7faf9deg25/33ff7fffffff1ffd",
  "7g13/575f7g10/ddfffffffff7f6g16/dbg12/dbfddffbfffbffffffeffeeag15/dddfdf4fdffffccf36ff",
  "acfffe9f3ffefffffffef6feff1f5dbf37efadffddff76efff5e4dd66f4fcdfffdc65f4d6fffffffffdfdf",
  "ffffffdfffdg12/cefcdg14/cf4c5ffffdcccffff5ffff5ccffdeg12/d5ffd7fffffffdfdddfff6f6g157/",
  "effeefcfff7g12/9fbg15/eeffee8ag17/cfff5ffefec6aefff4fffe55dfff7ffffff3fbff719g10/8cffe",
  "c7eefeeg11/cg11/6g11/dg20/effeg14/7ff5ff7ff5ffeffcff6ff6fffffdg14/6g11/7ff6fffffcg12/e",
  "fe4ffbfbfffaffag14/ag26/9dfffffffff75dffffeffffafdfcf6ffffff7df8fffdfffffffaf2fffbf3fd",
  "g13/eff7ffffe4g290/76feg21/bfff32ffff7g12/efffeg20/efef7ffffff73fff7bffbffabg10/2ffef3",
  "ffffff77fff7befeebf6fef777fef7ffffff9affcfacg11/bffffcfefcff9g16/8ag17/cefcfffffffee6f",
  "ff8fffcg26/e7fff8fffcfff7fffffefdg145/"]

/-- Packed bitset 52 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask52 : Nat := sunMask% [
  "g17/7g31/7fff7g43/7fff7g11/7f7g17/7fff7g37/bfbg14/7g18/dfffffffdffffbg15/dbg12/bffffff",
  "dfffbffff9dfdff7ffffffdfdg298/bg20/bg18/7g25/7fffffbg29/3g11/bg11/7g163/dg16/ddff3fddg",
  "35/dg39/bffffbb9g11/ddff7g15/bg23/3g18/77ffffbg19/7ff7g19/7fff7g19/bfffbffffffff7ff7g2",
  "1/bf3fffffffbfbfffbfbg15/7fff7g13/7g29/bfffbg13/7fff7g11/bf7fff7f7g16/7ffff3g10/d7g18/",
  "7g47/7fffd3g23/bg12/7ffff7g440/bg24/bg23/bg43/bg12/bfbbg38/3g61/7g15/9g25/7ff7ffffffdf",
  "ffff77g13/dg25/7g27/dg11/df7g18/7g26/dg11/dg14/7g28/7f7g36/7g27/7ffff7ffffff7g30/7fff7",
  "fffdffffffffbg15/dg40/dg20/bfffdfffffdg13/bg243/dffdffffffffdg14/7g12/7ffff7fdffffffff",
  "dffddfff7ffffdffdf7g16/7g36/dg18/dffd7ffffdfffffffdfffffdg17/d7fff7fffffffdffdffffff7g",
  "450/bffbg41/9g22/bfdg11/df9fffdfffffffffbfffbf3g24/dg568/7g153/"]

/-- Packed bitset 53 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask53 : Nat := sunMask% [
  "ffeffffefffffef7d7g31/6eff7g43/6g31/dfdfeefffffecddg440/bg20/bg18/6fffefeffffeg14/7fff",
  "ffffffefbffag24/7f7fffef3ffbeg10/eg156/9bbfdff6ffdg11/df1ff9g20/bffddg11/dffeeg15/1g17",
  "/bfafff9fb9g11/cdg170/7f3fbg12/eg18/7fffeg14/7g15/efeg39/effffaeffffff7f7fffffdffdffff",
  "f3ff5f2fffffffffdg20/3ffff3g23/7g12/3fffffbg20/5ff7ffbf3g12/7ffff7g298/eg21/7g21/effeg",
  "16/6fffffffeg17/eg13/7ff3g14/effeef7ff6ffffedffffbfceg15/dffffa9fffffffdffffffffefe6ff",
  "fbg16/efe7ffffdddfffffdfffffdfffcfffffffffbfffbfb3g11/efffffeg15/efffdb6g60/6fffffffff",
  "dg31/7ff7ffffffcffffcefffffffeffefffdg25/dg27/cfeg14/eg15/6g26/dff7f7ef6dffdfdg24/77f7",
  "fffffffffbg22/effeg15/7ffffffffefffffffefeffeffffffebg22/6bfffag13/7fef6g12/7ff7dg10/b",
  "df6g59/cfffdfffffdfffffff7ff7ffdff3fffffbg22/bffffbg24/3g25/dg26/bbg10/3ffdg73/dffdg14",
  "/effeeg29/edfbeffeefffeff3ffeg16/dfff3fefedffdfffffffff5efffffffffdfffdf7df5d6g36/cffc",
  "dg17/e7ffffddecffffdffffffeffdg13/dffff7fffffffdfdddfffffeg160/eefefff7g12/9fbg15/eeff",
  "fe8g18/effffffffedfaefffffffefddg10/3ffff79g11/bfffeeffefeeg23/6g32/eg17/7ffdfffff7fff",
  "ffdffeffeg20/eg11/7ff6fffffeg594/9affcg26/dg16/bg18/eefefffffffeeefff9fffeg26/e7fff8ff",
  "fcg157/"]

/-- Packed bitset 54 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask54 : Nat := sunMask% [
  "g17/7g31/7fff7g43/7g12/7ff7ff7g507/7g40/bg24/7ffffbfffffbg168/9fffdfffffdg11/df1ff9g20",
  "/bffddg31/1g23/9ff9g11/ddg170/7fbfbg15/bg15/7g47/bg18/bffbg11/bfffffff7g10/dfffff7fffd",
  "3g10/dg19/7g47/7fffdg19/7ffff3g12/7ffff7g296/bg21/7f7g53/bg27/7ffbff7f7g15/7g13/bg17/b",
  "fdbffb9g19/7fffbg16/7fd7ffffdfdfffffdfffffdfffdg13/bf3bg31/bffffff37g60/7g44/7ffffffdg",
  "20/dg53/dg10/7g21/7fffffdg20/dff7f7ff7fffdg26/77g11/bg41/7g21/bffffff7bg21/b7ffff7g13/",
  "7fff7g16/dg11/dfbg59/9fffdfffffdg13/9g31/bg29/3g53/bg10/5g45/7g30/dffdg39/dg23/7g12/7f",
  "fffffdfff7ffffdffdfffffffff5g10/dfffdf7dfdd7g36/dffddg16/dd7ffffdfffffffdfffffffffdg13",
  "/dffff7fffffffdfddg189/bg64/dg114/7fffff7g47/7ff7g21/dg11/bg41/9g11/dg40/bg30/dg471/dg",
  "250/"]

/-- Packed bitset 55 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask55 : Nat := sunMask% [
  "g17/7g31/7fff7g43/7fff7g11/7f7g17/7fff7g54/7g18/dfffffffdg39/dfdff7fffffddfdfffffffffd",
  "fdg298/bg20/bg18/7g25/7g20/bg18/7f7fffff3g11/7g160/bbfdff7g14/dff3fddg23/dg10/ddfffffd",
  "g20/7g12/bffffbf9g11/ddff7g166/7ffbfbfffffffbfbfffbbbg14/77g16/777g28/bfffbg12/77ffff7",
  "g10/b77ffff77ffff7g11/3ffff3g10/ddg18/7g41/3fffff3fffd3g11/bffffff7ffff3g12/7ffff5g440",
  "/bg23/bbg23/bg43/bg12/bfbbg38/b7g23/dg36/7ffdg17/5g19/d7ff7ffffffdffffdg15/dg25/dg27/d",
  "g11/dfffffffdg12/7ffff7g21/dff7f7ff7fffdfdg37/bfffff3g39/7g23/b7bfff3g13/bffff7bfffbg1",
  "3/7fff7fffdffffffff7g14/ddfff7fdg33/7g25/dfffffdfffffff7fffffff7dffff7fffffffff7f7ffff",
  "ffddff7fdg28/3bg23/9dg41/dg14/7fdg97/dfdfffdg17/df7g12/7ffff5fdfff7ffffdffdfff77ffffdf",
  "dfd77fdfffffffff7fff7g11/dg24/dffdg15/dfdd5g12/dffff5ffffdg13/d5fff7fffffffdfdddfffff7",
  "g182/bg21/dbg17/dg16/7ffff55dfff7g12/d9g15/d7g79/7ff7g53/7g21/dffffffffbffbg41/9g11/dd",
  "fffffffffbfdg13/9g11/bfffffbfbg24/dg290/77g23/bfffffffff7g54/bffbffbbg10/3ffffbffffff7",
  "7fff7bffffbf7fff777fff7fffffffbffdg23/dffdg35/dffdg17/dg27/7fffffffdfff7fffffffdg145/"]

/-- Packed bitset 56 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask56 : Nat := sunMask% [
  "fffffffcfcfff676d5fdeccdffbfd9f53g13/eff6efc7g19/effeffda5fffcaff9fffffff4fcefffffffff",
  "bffbg15/cf9g10/ddg158/64dg19/5ffdffffffff5ffddfcfffdfffffff7f7fdfffffffff6ddfdfeg12/dc",
  "g10/effffffffcffdfffffddg20/cecfff8b4fcffeccefbb9d9fb7ffffdfdfdfffffff9f7dbffffdg14/ef",
  "7fff9b9c9f8bg10/2faefffffffffb7fbfffffff238fefcf8effeebeaf5f5ddg17/6fffffffbfffb77g11/",
  "bfffe2bffffefbffeffffffff7ff7fffff7fffffffbbffbg18/b7bfffffffff633ff3ffffeafbbffag14/e",
  "ffeff6fffffeffcfffffdg11/dfffffff7eff7fffffefffffff77g20/dg20/7g10/7fffeg24/ddefdfff2c",
  "dffffffffbbfdf11f9fffffffffbg10/adffdffffffffdffdffeffffffeddfd9g22/bf6fffffffff467fff",
  "fcf8fffeeg159/dffedff337ffffffddfffffff7g15/b73f6cecbffdfffffff7f7fddfff7ffffabcfcbbg1",
  "3/cg28/eefefffeeg12/dffeffffbdffdffdfffffdffffbg12/eff1g26/7ffff75g14/aff8g20/5f7dg172",
  "/effeffffffefefeefbbbfdf13fff5ffffffffeeed9ffdg27/33dfe9fffcffffffc5fecffffffff7f6e6g1",
  "5/eeeebefeeg26/eeeffffbff5g45/efffefefcfeg12/eeg31/efebef7ff7g10/efdeg10/eeffb9fbff7df",
  "ffffffdg14/bg11/7ffffff7efffafd9cfefffffffffcfffcfffffffff3ffbg15/ccdafbffafff7fdfffff",
  "ffcecfdf0e4f4ddfdfdffffff55g15/e8ffdg23/7fff861g14/e4fcffffffff36e6faffffffc378f6fcfcf",
  "cefeffe7ff7f7g26/b9f9g24/afbffeg17/7ffbdf9fffff9ffffffcg11/3fa6f6ffffff7f7ef6fffbf9g25",
  "/3f7ffffeeeffffffbf3fbg11/eee6ff6efeg21/effbf3f7ebeffaffffffebfaeg19/6bfbf2g12/77fff7g",
  "11/dfcfefdfffffffffbfbf9fffffdfffffffafbffffffcdg11/dfffdfffffffbfbfbcffff9ffffffc8fag",
  "21/bfbfbffffffeafffffdfffdfffffffffeffffffffdffffffffddf9f39g11/bef9ff7dfafbg27/efbg12",
  "/9dg31/afbfeffff7g20/cfefecffffffddfdg14/cdfceffffffeg15/7effdf5edffeffefffffff7feeg19",
  "/e77cfefffdfffffffff5fdffffffffdffdfff5f4ffecffeffffffff7ffffddfdfffffeefffffffcg12/7f",
  "ffffff7effdffefccg11/eg11/7g17/cfdefeg166/cfa6ff7ecffeeffffff1dg16/c8fffa89fffeg22/e1f",
  "aefffffffffddg10/3e6ffaffffff5b7fffffffe8eaefeag12/ddfffff76ff6efeffeffffdff5ffffdg11/",
  "e7ffceg13/57fd5fffff7fdffc5ffeffeg19/76fefffffffcf7ff6fdfffcg164/eefefaaefefffffffbbbf",
  "bbbg11/bfbef63eg17/7ff7feffe7fafbeg13/e6feefffffff3626efffffff62fff2fefaeaabfbfbfff7f7",
  "g150/dffffdffffffcg10/9bg15/efdfffffaffffeg16/effffff9dffffdffffff8g11/bffffbffffffdg1",
  "0/bffffeeg13/ceffcffffffdcffceg12/5dfffdffffef48efc2abfffeffffff7ffff5feffefffffffeeff",
  "f8g30/4e7g165/"]

/-- Packed bitset 57 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask57 : Nat := sunMask% [
  "fffffffcfcfff676d5fdeccdffbfd9f53g13/eff6efc7g19/effeffda5fffcaff9fffffff4fcefffffffff",
  "bffbg15/cf9g10/ddg158/64dg19/5ffdffffffff5ff5dfcfffdfffffff7f7fdfffffffff6ddfdfeg12/dc",
  "fffffff7ffeffffffffcffdfffffddg20/cecfff034fcffeccefbb9d9fb3ffffdfdfdfffffff1f7dbffffd",
  "g14/ef7fff9b9c9f8bg10/2faeffffffff7b7fbfffffff238fefcf8effaabeaf5f5ddg17/6fffffffbfffb",
  "77g11/bfffe23ffffafbffeffffffff7ff7fffff7fffffffbbffbg18/b73fffffffff633ff3ffffeafbbff",
  "ag14/effeff6fffffeffcfffffdf77ffffffffdfffffff7eff7fffffefffffff77g20/dg20/7g10/7fff6g",
  "24/ddefdfff24dffffffffbbfdf11f9fffffffffbfbffffffffa9ffdffffffffdffdffeffffff65dfd9g22",
  "/3f2fffffffff467ffffcf8fffeeg159/dffedff337ffffffddfffffff7g15/b73f6cecbffdfffffff777f",
  "ddfff7ffffabcfcbbg13/cg28/aefefffeeg12/dffeffffbdffdffdfffffdffffbg12/eff1g26/7ffff75g",
  "14/aff8g20/5f7dg172/effeffffffefefeefbbbfdf13fff5ffffffbfeeed9ffdg27/33dfe9fffcffffffc",
  "5fecffffffff7f6e6g15/aeeebafeeg26/eeeffffbff5g45/efffefefcfeg12/aeg31/efebef7ff7g10/ef",
  "deg10/eeffb9fbff7dfffffffdg14/bg11/7ffffff7efffafd9cfafffffffffcfffcfffffffbf3ffbg15/c",
  "cdafbffafff7fdfffffffcecfdf0e4f4ddfdfdffffff55g15/e8ffdg23/7fff861g14/e4fcffffffff3666",
  "f2ffffff4378f2fcfcfcefeffe7ff7f7g26/b9f9ffffff7g17/afbffeg11/7fffff7ffbdf9fffff9ffffff",
  "cg11/3fa6f2ffffff7f7ef6fffbf9g25/3f7ffffeeeffbfffb73fbg11/eee6ff6efebg20/effbf3f3ebeff",
  "affffffebfaeg19/6bfbf2g12/77f7f7g11/dfcfefdfffffffffbfbf9fffffdfffffffafbffffffc9g11/d",
  "fffdfffffffbfbfbcffff9ffffffc8fag21/bfbfbffffffeafffffdfffdfffffffffeffffffffdffffffff",
  "ddf9f39g11/bef9ff7dfafbg27/efbg12/9dg31/afbfeffff7g20/cfefecffffffddfdg14/cdfceffffffe",
  "g15/7effdf5edffeffefffffff7feeg19/e77cfefffdfffffffff5f5ffffffffdffdfff5f4ffecffefffff",
  "fff7ffffddfdfffffeefffffffcg12/7fffffff7effdf7efccg11/eg11/7g17/cfdefeg166/cfa6ff7ecff",
  "eeffffff1dg16/c8fffa89fffeg19/bffe1faefffffffffddg10/3e6ff2ffffff5b7fffffffe8eaefeag12",
  "/ddfffff76ff6efeffeffffdff5ffffdg11/e7ffceg13/57fd5fffff7fdffc5ffeffeg19/76fefffffffcf",
  "7ff6fdfffcg164/eefefaaefefffffffbbbfbbbbg10/bfbef23eg17/7ff7feffe7fafbebg12/e6feefffff",
  "ff3626efffffff62fff2fefaeaabfbfbfff7f7g150/dffffdffffffcg10/9bg15/efdfffffaffffeg16/ef",
  "fffff9dffffdffffff8g11/bffffbffffffdffffbfffffbffffeeg12/dceffcffffffdcffceg12/5dfffdf",
  "fffef48efc2abfffeffffff7ffff5feffefffffffeefff8g30/4e7g165/"]

/-- Packed bitset 58 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask58 : Nat := sunMask% [
  "fffffffefdfff677d7g14/7g13/eff6efe7g43/6ffeg28/cfdg10/ddg295/cfdfff9f5g16/7ffffdg35/ef",
  "ffffdffffffbg10/2g23/2fbfffcf8fffffffff5f5g19/efffffffbfffb7g16/e6fffffeffffeg26/bffbg",
  "20/bfffffffff6f3ffbg11/eg156/dfffdffffdg12/df1ff9g20/afffdg11/dg13/dg23/bg20/eg168/dff",
  "377g32/77ffeecbffdfffffff7f7fddg10/cfcbbg13/cg29/efeffffeg12/dg41/7g47/bg23/7g178/eg17",
  "/dg15/eeeg34/dff9g10/cdffcg10/6eeg17/eebffeg34/bg48/efffffefdg15/eg31/effbef7ff7g12/de",
  "g15/9fbfffdfffffffdg26/7fffffffefffffdbcg11/cfffcfffffffff3g18/eefaffffffff7fdfffffffc",
  "fdfffcedg14/dg16/eeg30/cg16/ecg25/afefcfcfeefeg36/dfdg29/eg17/7fffffdg12/cg11/7fe6f6ff",
  "ffff7f7ef6fffffdg25/7f7g29/eee6ffeg24/efffffffefeffeffffffeg23/6ffff6g12/77fff7g13/dg1",
  "3/bg39/dg11/bffffdg11/c9g23/bfbfffffffffbfffffdg36/3g13/eg39/bg13/dg73/dffdg14/effeeg2",
  "6/dffedffeffefffffff7ffeg20/77efefffdfffffffff5fdffffffffdffdfffdf5g21/dffffffffefffff",
  "ffcg12/7ffffffffeffdffefecg11/eg29/dfdg169/efa6ff7g12/9g17/eefffe89fffeg22/edfaeffffff",
  "fffddg10/3f6ffefffffffbffffffffeefaefeeg12/ddffffff6ff6g10/dg19/e7ffeg14/57fddfffff7fd",
  "fff5ffeffeg20/6fefffffffef7ff6fffffeg167/efaeffefffffffbfbffbg12/bfbef67eg17/7ffffeffe",
  "7faffeg13/e6ffefffffff3ff6efffffff62fff2ffffffabfbfbfffff7g173/9bg15/efffffffeffffeg23",
  "/9g12/bg11/bffffbg17/bffffeeg13/efffeg25/dfffdffffefffffffabfffeg11/dfeffefffffffeefff",
  "eg31/e7g165/"]

/-- Packed bitset 59 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask59 : Nat := sunMask% [
  "fffffffdfcfff67ffffffcg57/da7fffeeg10/4fcg202/6g21/dg29/7f7g11/6dg29/effffffffcffdg27/",
  "cfcfffdfdg21/dg37/7fff9f9ffffbg10/2fag11/7fffffffff2b8fffeffffffebg33/bg30/bg11/7g16/b",
  "bg22/7g10/633g10/bbg23/6g52/77g41/7g40/dffffffbdfffffffffbbg28/dg11/dg13/dfffbg34/577f",
  "fffdg166/dffefff777g59/7g56/eg25/bfffdg61/7g15/eg216/bbbffffffff5g48/bg11/5g35/bg31/eg",
  "62/eg14/eg32/eg37/b9g40/7g11/bg29/7g23/bg16/dfcfff1f5fffdfdg53/7fffb71g15/7g10/77f6fff",
  "fffffc37fffffffffeffffffff7g29/dg52/bdg26/7fe7ffffffff7f7eg33/7f7fffffeg23/eg35/7ffefe",
  "g12/eg20/eg17/77g31/bg53/bg41/bg38/dg26/bg38/efbg45/afbg27/cg56/7g10/eg12/eg21/77cg15/",
  "7fdffffffffdffdfffdfdfffcg16/ddg29/7fffffff7fffdffffeg12/eg29/cg173/e6fffecg35/dg41/dg",
  "10/7f7fffffffffdg11/efeg15/dg60/7g41/7g10/dg176/efffaeg10/bfbg17/bg22/7ffffefffffbfbg1",
  "4/e6g10/7666ffffffff62fffffeffffaffbg584/"]

/-- Packed bitset 60 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask60 : Nat := sunMask% [
  "fffffffefdfff677g69/eeg10/6g341/cfdfff9b5fffffffffbb9fffffffffdg41/9ffffffbg10/2g23/2f",
  "8fffeg41/bg30/bg11/7g17/bg22/7g10/6f3g29/eg58/77g41/7g10/7g28/dffffffffdg68/dg216/bbg4",
  "0/bg28/ebbg45/eg107/bg227/5g48/9g10/d5g35/bg94/cg53/7ff7g28/bbg28/bg11/7g15/cg11/cg13/",
  "7g21/afbg16/dfdfffdfdg80/eg14/eg11/affffffffeg37/bg29/bg51/7fe7ffffffff7f7eg33/3f7g29/",
  "eg38/ebefffffffffebg22/6bg16/77g17/cg13/bfffffffffdg29/dg11/bffffdg11/d8g25/bffffffffe",
  "bg94/efbg45/afbg88/dffffffeg34/7fcg15/5g10/dffdfffdf5g20/ddg29/7g11/dffffeg12/eg29/dff",
  "ffeg168/a6g40/9g29/ag10/ddg10/7e6fffffffffdbg11/eeg15/ddfffff7g65/dg29/7g10/cg175/efff",
  "faeg10/bfbg17/bg22/7ffffefffffag16/e6g10/7666ffffffff62g10/affbg248/bg54/dg28/ddg17/bg",
  "64/df7g165/"]

/-- Packed bitset 61 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask61 : Nat := sunMask% [
  "fffffffdfcfff67ff7ffeccdffbfdbg16/efffffe7g25/dg30/bffbg17/9g10/ddg295/cfcfffdf4ffffeg",
  "16/dg13/7g23/7fffdbg16/2g23/2fbfffcfffffeebg33/bfffbg18/3g22/7fffff7g31/7bfffffffff7b3",
  "ff3fffffffbbffbg20/6fffffeffdg29/7g13/77g41/7g39/dfffdfff2cg12/dg29/dg11/dffeg46/667g1",
  "0/eeg163/dff337ffffffddg24/7ff7efdbffdfffffff7f7fddffffffffbfcg17/cg29/efeg17/dffeffff",
  "ffffdg26/eff3g26/7g20/ag23/7g192/bbbffffffff5g43/7fdg13/d5ffdffffffff7f7g21/bg31/eeg53",
  "/efffffeg17/eg31/efffeg34/9fbg50/bfd9g12/dfffdfffffffffbffbg16/ddbffffbfffffdfffffffdf",
  "cfff5f4ffdffdfdg24/ag26/7ffff7g15/e7g10/77f6ffffffffe77effffffffefffff7ff7f7g26/bdg52/",
  "bg27/7fefffffffff7f7eg33/7f7ffffeeg23/eef6ff6g24/eg23/eg19/6ffff7g12/77fff7g27/bfbg17/",
  "bffffffdg28/bg12/dg26/bfbg17/dg18/dffffffffddg16/befbg51/dg31/afbfeg25/cfffedg51/7efff",
  "ffeg17/eg20/77eg15/5fdffffffffdffdfffdf4fffcffeg13/ddfffffffeeg20/7fffffff7eg20/eg29/c",
  "ffeg170/a6ff7eeffeg30/b99g26/e5g12/ddg10/3f7ffbffffff7bffffffffe9ffefebg12/dg10/7effff",
  "fffffdfffffffdg11/efffeg14/7ffd5fffff7ffffe5g25/7ffefffffffeffff7g171/efffaeeg10/bg19/",
  "ef6g19/7ffffeffeffaffeg13/e6ffefffffff3626g29/7g164/eg10/bg16/eg29/effffffbg24/bffffbg",
  "22/eg14/cg10/ddg16/5dffffffffef6fffe7g12/7ffff5feg46/6e7g165/"]

/-- Packed bitset 62 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask62 : Nat := sunMask% [
  "fffffffe7ffff677dg26/7fffff6ef6g20/eefeffffffff66ffffff7fff6ff6g16/dg11/cfffeefefffe4c",
  "g445/3fff7ffffffffbffff7g11/67ffff6fff6feg12/77fffffff7fffffff6fbfffffffeg15/3f7f3f3ff",
  "fef3f7g11/eg157/9fffdf7ff15g11/df1ff9fffff7g14/aff8dg10/dg14/5fffffeg23/9ff9g11/edg163",
  "/dfffcffffbg14/effbg17/eefdffedg23/cfcfffffffffcfffffcg15/bbg11/eefeg21/cf3ff15g10/ddg",
  "13/7fff6f7g27/efffff4fffffff7ff2ff7fff5g13/5ff5ff5ffd7ffffefffffbg158/7feg23/efff5ffff",
  "f2ffe6fffffff8ff8g16/efffffff5fffffffeff6ff4fffcg10/66fffb1ffffb8fffffeffafffeg13/7fef",
  "6g16/bff4g43/ef6fffff6fcfag13/6g13/7fb3ff4fff7ffffeffefaaef7ff66fffffffffafcg15/bdffff",
  "a9ffdfffffbfffffffef6ffffbg10/7f7fffef6fffffdfdffffffff7ffdfff4fffffffff3f7fbff3g11/ef",
  "fbfbaffffeg10/eefcffce9dg13/dg11/efffffefffeg21/efeg16/edfecffcg10/efffffdfffffafffcfc",
  "cfefeeffffeeeg58/cg10/7fffffeg15/7ff6ffcg11/7fe6fffffdff7f7efffffdg26/77f7g26/effeef6f",
  "eeg15/7ff7fffffefffffff6befffffffff6bg22/6bfe7g14/7fe6ffffffffbffdffeffdg10/bdfbg11/ag",
  "41/dfffffeffadffaffdg13/9ffbfffffbffffffffeffeg16/3g17/bfffff3g19/7g33/3g13/5g15/7g13/",
  "dfffbfefffff7g31/dffdg14/effeeg29/eff36fffefffeff3ff6g16/dfff3fc7ffffdfffbfefff5ef6fff",
  "ffffdffffffdf5g20/ddfffff7ffefffffffcffcfffffffff7ffffffffefffffefecg11/eg16/dg12/dfdf",
  "feg161/7fff6ffe6f7g13/8fbfffffffff7bff7f6effff8g19/efffffff6f7a6fffffff6f5dff7fffffff7",
  "f6f7f9f3fffdbbfffffffeffeafeg13/d5ff6ff76f7g11/dg19/e7ef6g15/7fffffff7fffff5ff7effffff",
  "f5g15/ef6fdfffffc77g603/9aefeg17/dfffffffddffffefff6fffffff9g18/eefffffffffee7fffffffe",
  "g25/de7f7g163/"]

/-- Packed bitset 63 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask63 : Nat := sunMask% [
  "g14/77g69/77g10/7g43/7g482/7g27/7fffffff7g27/7f7fffffffff7g169/dfffdfffff5g11/df1ff9ff",
  "fff7g14/bffddg55/dff9g12/dg172/bg17/bg82/bbg38/7ff75g11/dg19/7g41/7fffffffff5g13/5ff7f",
  "f7fff7g217/9ffbg24/5g13/dg19/b3g56/7g55/bg27/7ff3g20/7ff7g28/bfffffb9ffffffffbffffffff",
  "f7ffffbg12/7fffff7fffffdfdg11/dfff5g13/bff3g227/dg10/7g21/7fffffdg20/dff7f7ffffffdg26/",
  "77f7g51/7g16/7g35/7g18/7ff7g17/dg13/bg11/bg51/dfffffdg13/9ffbg52/bfffff3g19/7g33/3g55/",
  "7g31/dg54/37g10/3ff7g16/dfff3ff7ffffdfffffffff5ff7fffffffdffffffff7g21/dg16/dffdg27/dg",
  "28/dg12/dfdg190/bg10/bg38/7ffbffffffff7ffdff7fffffffff7f7fff3g41/7f7g11/dg23/7g15/7fff",
  "ffff7fffff5g11/dg17/7fffffffff7g634/dg16/9g31/7g201/"]

/-- Packed bitset 64 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask64 : Nat := sunMask% [
  "fffffffefffff677g69/eeg10/6ffeg28/eg471/bg22/6g18/77g15/efbfffffffeg27/3g180/bg41/ag38",
  "9/3g32/7g41/7g44/bg160/eg27/7ffffffffeeg49/efffeg21/bafffffeffefffeg83/efffffefeg15/eg",
  "35/ef7ff7g28/bg30/bg10/7fffffffeg23/efffffffff7g18/effbfbbg209/eg10/7g21/7g17/7fe7ffff",
  "ffff7f7eg33/7f7g29/eef6ffeg15/7ffffffffefffffffebeg10/bg22/6ffeg15/7g17/eg76/effffffag",
  "25/bg106/bg47/bfeg55/effeeg29/effbefffffffeff7g23/7fefffffffffbfefff7g19/7g30/eg10/eff",
  "fffffff7g14/efeeg11/eg34/eg168/e6g33/eeg32/effaffffffffeg13/7f6g19/effeefeg20/76g33/e7",
  "efeg15/7g17/eg23/efefffffffe77g719/7g165/"]

/-- Packed bitset 65 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask65 : Nat := sunMask% [
  "fffffffe7fffff77g27/7g41/eeg10/6ffeg28/eg10/eeeg481/6g18/77g15/efbg35/3g180/3g38/affag",
  "389/7g32/7g41/7g203/7g29/7g17/affag32/efffffefffeg22/eg26/7feg75/efag42/effffffff7ff6g",
  "10/eg17/bg23/efeg23/eg33/7g18/eg10/eg204/eg10/7g21/7fffffeg11/7fe6ffffffff7f7eg35/7g29",
  "/eefeffeg15/7ffffffffefffffffefeg33/6g20/eg172/bg59/bg105/effeeg29/effbefffffffeff3g23",
  "/7feg16/efeg16/7g27/7ffefffffffeffefffffffff7ffffffffefffffffeeg11/eg239/eg32/effaffff",
  "ffffeg15/6g19/eg27/6g35/efeg15/7g17/eg23/efefffffffff7g651/bg67/7g165/"]

/-- Packed bitset 66 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask66 : Nat := sunMask% [
  "fffffffefffffe77dg32/6efeg32/eeg10/6ffeg28/cfffeefefffecdg481/6fffefeg29/efbfffffffeg1",
  "9/7f3fffef3g171/dfffdfffffdg11/df1ff9g20/affcdg55/9ffbg11/edg167/effffbg14/eg21/efdfff",
  "dg23/cfcfffffffffcfffffcg15/bbg12/efeg23/bff3g32/7g41/7g29/7g14/bg184/eg21/cff8g24/dg1",
  "3/cfffeg15/b1fffffaffffffffefffeg17/eg19/4g45/efffffefdg15/eg13/7ff3g14/effaef7ff6g12/",
  "cg21/a9g16/efeffffbg10/7fffffffefffffdfdg11/dfffcfffffffff3fffbff3g11/effbfbbg15/effff",
  "fceg81/ecg29/cffffefefffffeg60/cg32/7fffffcg11/7fe6fffffdff7f7eg32/77f7g29/eef6ffeg15/",
  "7ffffffffefffffffebefffffffffebg22/6bg17/7feg18/dg10/bdg55/dfffffefffdffbffdg13/dffbff",
  "fffbg52/3g53/bg13/dg15/7g13/dg43/dffdg14/effeeg29/effbefffefffeff3ffeg16/dfff3fefffffd",
  "fffbfefff5efffffffffdffffffdf5g21/dffffffffefffffffcffcg18/efffffffecg11/eg16/dg12/dfd",
  "g168/effe6g15/9g17/eeffff8g27/effaefffffffefddg10/7f6fff9f7g13/effeefeg17/efff6g13/dg2",
  "1/efeg15/7g17/efffffffdg15/efefffffffff7g634/dg16/bg67/7g165/"]

/-- Packed bitset 67 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask67 : Nat := sunMask% [
  "faeffffaf8fbf6f6d7ffeccdfff9d9f26g13/eff6efe7fffffffbffd9fffffffeeeeff3f0g10/62f3f2ffc",
  "1fbfbf9ff77f3f3fff3fffffffff8c9f66fe7ffecddg289/6fcfffab8fff8f4fffdeg10/a7efffdf7fffff",
  "ffffef6fffdfdfffcag10/c64fff9a8g10/aefff2g17/93ffff2fbfffcf8fff262fff5e4ff73bfffbfbfdf",
  "fffffffdffccfbffd9f1bfffffffffabffef2fefeae9fffeabafeef5efcdfd7fddf5ffcdffffffbfaff9g1",
  "4/7fff7d7fff7b3ffbafffeabb2ffag156/9bbfdf6ffcffcefccfffffdf93f9fffff7ffabfbefffffffbff",
  "9df9bb9ffffedcffeefcg13/3faffff2ffcf13bfdf3fa7efffffff6afffffffccff6e6g159/bfbcb7bf7df",
  "fffffdfffffff76ffffff7fdbbffef27f7ee8bfbde8fafcc676fccffffffffafcfffffff4f2bfdfbffca1b",
  "3ff9ffffff57f7fff7fffa8ffbca67ffee77f7ff6bf0ffdffcff21f4f6dffdfdfffdfdg12/abfefe37fffa",
  "bbfbff99f9fbfdfdfefdf4f4f5f4fdffffff8ff3f7a1fff211f3f1fffff2f5f5f77ffbf3ffffff33f3fb77",
  "fff4g144/77a2ffdbb9feffffffefeffefffffdc92cfffdf7ffeffeeeffffffc9f8fee9a9ccffffffff66f",
  "ef331dg13/c9ffec5f73d7ff26e6f133ff73faf6ddf9fc63ffef7fecd4fffffffffbefffffffffeecfffff",
  "ffff7eg20/cffeffefabcfffffffff6fffff6eefffffff6f66ffcfffcfdfbbdg15/3fffffffff6f32ef7fe",
  "6dfffe0ff9fb8caffffffefefeefff9ddcfa9fffff7fdaffffb3fe6e6fff9df9ff9db6fefefffefcfffafc",
  "9ffffff0fa2f1cfffc29fbbd97fbff31fb3ffffffff8ff8c92ff6fffff6fdfffffffef8fba4f4ffdffdfdg",
  "13/df7fdffffffbfffff9cg18/65fcf460f9ffffffffe6f1e4fff4fd73f1fffffffd71f3777bf7ccfcfcaf",
  "efff7fe6f663bcffffffff23feg11/dg29/cfffbfdfffffdffffeffffbaeffffffff2f2effc7ffffdbffff",
  "7feeffffbdff773effdfffff236eg10/e6g12/dfffeedfffffdff7g10/effeeeeffeffeffeffefffcfffff",
  "ffffeeccf7f6fdffffffefeeffefffc477fffdg12/6ffff6g12/77fed473b2fffbffff71f6ffcdfefffffb",
  "ffe13fffffffffeffeffffffffcdfeffcfbfffedffffff76fff3f3ffffffffcffaffc1ffff513bff7ff7ff",
  "d173fffbfbffffffff7333ff77f6fff2b1fffafbfffff5dffffffffbfdfff33bfffff7fffbfbeffff7fffa",
  "f9dg33/bffff3ffdff3bg10/331g23/7ffefe6g13/ecdefecffffffcdfcfffffffdg18/cdefecfffffffdf",
  "4ecfdf5fdffffffefeffdf7ffeff57fffff6efef5f5fff77efeddfdfff76ffff5e4ff7ff3fffffffffdf4d",
  "fccffcffffbffccfcfffdfffffffeefffffffcef8dfacfbcffffffffcf4cffdfccfffffff5ffffffeffdf3",
  "fffffbfffff9df1ffffffffacf9cfbffffffdffdf7fafffffffffeff4g10/b9ffcf2cfffff7ffffffff2fe",
  "7ffaffffeafade86ffdecff66e6ff6de9ffffffff36f1cfffe13f33f9ffffff1f31f7fffffffff8effffff",
  "fffecfceeffffbbbfeef8fff7eeefeeffffff9cbffffffffdffffffeefffe88fffff8ffecfffffffe6ff6f",
  "cffefffffffff2ff5cdffe43b7ff73f3ff719fff77b3ffffcffec7f2feefffffffeffffdeffefeffff6ffe",
  "fffffffddf46g15/e6ffeeg12/e76fc5fdffd5f4ffedffffffcf6ff5cfffcff77ff7ff6fefd57ff7effff6",
  "ccffeef77ffff5eff57ff5ffffbbfbbbffffffffddfffffff3bbffffffffbffbfbbffffb9bf9ffffffff77",
  "fdddfffff7fbb9dg13/93ffffbbbbdf3ff7f33bbff377fff3ffffff3ff3f377f5f5f2a2fffabaeaaafefee",
  "eeffefbbfffaa2ffffff7ffabfaef66efefffffffaabbeaff6fe6fe7fe6fafaefffffff6f66ffa6ffea337",
  "bf33ff6ffbbbbg14/23afebf7f7f7g144/76ffffbbffdbffffffeffffffbffd9a0g10/efffebg12/abffc9",
  "6fffc5feffeff1ffd9ffffffaffffdaaffdfb9ffd93fffe3bdfffb77fff7aeffeb66ffe775ffd5feafff9e",
  "bfcaffffffcdffceffffffcdeffffdfffdag10/3acffdeg13/cefcg13/8ffff1ffffffff3fd5fffffffd3f",
  "fffe7fff8cffc9fe7fffffefd6g144/"]

/-- Packed bitset 68 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask68 : Nat := sunMask% [
  "faeffffaf8fbf6f6d7ffeccdfbf9d9f26g13/eff6efe7fffffffbffd9fffffffeeeeff3f0g10/62f3f2ffc",
  "1f3f3f9ff77f3f3fff3fffffffff8c9f66fe7ffecddg289/6f4fffab8fff0f4fffceg10/a3efffdf7fffff",
  "ffff6f6fffdfdfff8ag10/c64fff9a8g10/aafff2g17/93ffff2fbfffcf8fff222fff5e4ff73bfffbfbfdf",
  "fffffffdffccfbffd9f1bfffffffffabffef27efeaa9fffeabafeef56fcdfd7fddf5ffcdffffffbfaff9g1",
  "4/3ffb757fff733ffbafffeabb2ffag156/9bbfdf6ff4ffcefccfffffdf93f9fffff7ffabfbefffffffbbf",
  "9df9bb9ffffedcffeefcg13/2faffff2ffcf13bfdf3fa7efffffff62fffffffccff6e6g159/bfbcb73f7df",
  "fffffdfffffff76ffffff7fdabffef27f7ee8bfbde8babcc676fccffffffffafcfffffff4f2bf9fbffca13",
  "3ff9ffffff57f7fff3fffa8ffbca67f7ee77f7ff6bf0ffdffcff21f4f6ddfdfdfffdfdg12/abfafa37fff2",
  "bbfbff99f9fbfdfdfcfdf4f4f5f4fdffffff0ff3f7a1fff011f3f1fffff2f5f5f77ffbf3ffffff33f3fb75",
  "fff4g144/77a2ffdbb9feffffffefeffeffffddc128fffdf7ffebfeeeffffffc9f8fee9a9ccffffffff66f",
  "6f331dg13/c9ffcc5f33d5ff26e6f131ff63faf6cdf9fc63ffef7fecd4fffffffffbefffffffffeecfffff",
  "ffff6eg20/cffaffcfabcfffffffff6fffff6eefffffff6f66ffcfffcfdfbbdg15/3fffffffff6f22ef7fe",
  "6dfffa0ff9fb8caffffffefefeefff9d9cfa9fffff7fdaffffb3fe6e2fff9df9fb9d96fefefffefcfffafc",
  "9ffffff0fa2f1cfffc29fbbd93fbff31fb3ffffffff8ff8c92fb2fffff4fdfffffffef8fb24f4ffddfdfdg",
  "13/df7fdefffffbffffb8cg18/65fcf460f9ffffffff66f1e4fff4fd73f1fffffffd71f3777bf3ccfcfcaf",
  "efff7fe6f663acffffffff23feg11/dg29/cfffbfdfff7fdffffeffffbaeffffffff2f2effc7ffffdbffff",
  "7feeffffbdff673effdffdff232eg10/e6ffffffdfffffdfffeedfffffdff7g10/effeeeefeeffeffeffef",
  "ffcfffffffffeeccf7f6fdffffffefeeffefffc477ffddg12/6ffff6g12/77f6d463b2fffbbbff61f6ffcd",
  "feffffbbffe13fffffffffeffaffffffffcdfeffcfbfffedffffff76fff3f3ffffffff4ff2ffc1ffff5133",
  "ff7ff7ff5133fffbfbffffffff7333ff75f6fff2b1fffafbfffff5dffffffffbfdfff33bfffff7fffbfbef",
  "fff7fffaf9dg33/bffff3ffdff33g10/331g23/7ffefe4ffffffffeffffecdedecffffffcdfcfffffffdg1",
  "8/cdefecfffffffdf4ecf5f5fdffffffcfeffdf7ffeff57fffff6efef5f5ffe77efeddfdfff76ffff5e4fd",
  "7ff1fffffffffdf4dfccffcffff9ffccfcfffdfffffffaefffffffccf8df8cf9cffffffffcf4cffcfccfff",
  "ffff5ffffffcffdf3fffffbfffff9df1ffffffffacf9cfaffffffdffdf7fafffffffffaff4g10/b9ff8f28",
  "fffff7ffffffff2fe7ffaffffeafa9e86ffde4ff66e6ff21e9ffffffff26f18fffe11f33f9ffffff1f31f3",
  "fffffffff8efffffffffecfc6effffbabfeef8fff7eeefeeffffff8caffffffffdffffffeefffe88fffff8",
  "ffecfffffffc6ff4f8ffefffffffff2ff5cdffe43b7ff73f3ff719fff77b3ffffcffec6f2feefffffffeff",
  "ffdeffcfeffff6ffefffffffddf46g15/e6ffeeg12/e56fc5fdffd5f4ffcdffffffcf6ff5cfffcff77ff7f",
  "f6fefd57ff7ef7ff6ccffecf77ffff5eff57ff5ffffbbfbbbffffffffddffffffb3bbffffffffbffbfbbff",
  "ffb9bf9dfffffff77fdddfffff7f3b9dg13/93ffffbbbbdf3ff7f333bff377fff3ffffff3ff3f377f5f5f2",
  "a2fffabaeaaafefeeeeffefbbffba22ffffff7ffabfaef26efefffffffaabbeaff6fe6fe6fe6fafaefffff",
  "ff6f66f7a6ffe2333bf33ff6ffbbbbg14/22afe3f7f7f7g144/76ffffbbffdbffffffefffdffbffd9a0g10",
  "/efffebg12/a8ffc96dffc5feffe7f1ffd9ffffffaffffdaaffdfb9ffd93fffe3b9fffb77fff7aeffeb66f",
  "fe775ffd5feafff9ebfcaffffffccffccffffffcceffffdfffdag10/38cffdeg13/cefcg13/8ffff1fffff",
  "ffd3fd5fffffffd3fffee7fff8cffc9fe7fffffefd6g144/"]

/-- Packed bitset 69 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask69 : Nat := sunMask% [
  "fefffffffefff6f6d7g10/dff67g16/6eff7g19/eeg18/7fff6fff7ffffffff77f7f7fff7g13/66ff7ffee",
  "ddg289/efffffffefff8feg17/efffdg11/efefffdg17/cg23/ag17/9fffffafffffcfbfffffffffdg12/b",
  "fdg21/bg15/efefeefffffeg14/7fdg18/bg18/7f7fff7f3ffbffffffff7ffeg158/bfdg17/dg29/dg11/d",
  "ffeefdg20/2g12/ag19/dff6eg297/effbffffffff63f7f6g30/37ffffbbfbg32/bffff7f3fff2g11/bf7f",
  "7f77ffbf3fffffff7ffff77fff5g144/77ffffdffffeg20/effffdf7g14/cffefeg14/eg22/dffeeffffff",
  "ffe6eff5f7ff77fffeg28/eg21/7eg20/cffeg16/6fffff6g19/cg21/7fffffffff6ff7ef7fe6fffff3fff",
  "fbfeeg15/bffffabg16/efeefffbffffffff7fffffffefefffefffffffff7ff7ffffffeaffffffffbfff3f",
  "b3ffffffffbffbff7ff7g20/b6g23/dg10/bffffffcg18/6ffdff6g14/1g19/d7ff7ffffffdfffffeg10/6",
  "eg11/7g44/eg16/efffffefffffffff7g29/7f7effdfffff6f6g12/7g27/7g42/efeg19/effffeg18/7fff",
  "feg13/7fef673f3ffffffff71f6g11/bfff37g21/cdfeg32/dffbfff3g10/7ff7fff173fffbfbg17/efff2",
  "f3g11/7g15/b3bg17/7fffafbdg38/3ffdg14/7f7g99/dfffdg19/7g12/6ffff5f7fff7fffedffffff76ff",
  "ff5e6ff7ff7fffffffffdf6dg37/cefeg15/cf7cg13/dffffffeffdg14/dg11/dffdffffffffdffdg145/e",
  "effffbffffffafff7g13/ebg15/eefffe88g17/eg21/5g12/3ffff7b9ffff7bbfffffffff7fefeeg18/eff",
  "ffeg30/effffeg14/7ff7g48/effff6g165/3ffffbafebbg11/bbffffe6ffffff7ffffffff66eg17/7ff7f",
  "efff7g12/7ff7ffe6fffeffffff7ff6ffbbfbg14/67eg153/76g23/bg47/effeg13/bfffffbbg10/7ffff7",
  "ffffff77fff7beffeff7fff777fff7ffffffffbfcg21/effffdfffdg11/3fcfffeg13/dffdg18/1g25/e7f",
  "fffcffcfff7fffffeff6g144/"]

/-- Packed bitset 70 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask70 : Nat := sunMask% [
  "fffffffffafbf6f6d7ffeeddfffbdff36g16/6fff7g19/eeffffbg33/bf7fff3g22/ddg296/bafff8fefff",
  "feg10/a7ffffdg13/7fffffffffeeg11/67fffdbg16/2g18/3ffff2fbfffcfffffaebfffff7g27/bfffff7",
  "bfffffffffbbffff3fffefffffffefffefffffffff7g39/7f7fffffffffafffeffbbffag158/bfdffffeff",
  "feffffffffdff3fbfffffffffbffeg11/dg11/dffeefcg20/6ffefffffffffa7effffffffeg11/eeg163/c",
  "fffffdffffffdfffffff7g16/67ffeedfffdfffefef7f7ffdffffffffefcg17/cg13/57fffff7fffacfffc",
  "fefffeeg12/dffefffffefedg23/bffefe37fffag23/7g18/a7g21/77ffff3g11/b77fff7g152/bffeffff",
  "ffffeffeffffffff6g12/eeeg12/efefefffffffff67ffff7g15/ebffefffffffff26eff373g14/ebffeg1",
  "7/efffffffffeeeg31/dfffffffeg11/efffffefeg17/eg31/effbeg15/bfdbg15/bg13/dffffff3ffff7f",
  "fffdfffffff7g13/bfd9g12/dfffdfffffffffbfff3ffbffffffffdfffdfbg10/dg13/4f6ffdg29/bg25/6",
  "7fdfc6g15/e6g17/d7ff7f77bffccffffefefff7ff7f7g74/effffbag15/c7g12/efffffffff773fffdfff",
  "ffabeg25/dfffeeffffffdff7g13/eeeg12/efffefffffffffefcdfffffdg12/efffeg19/6ffff6g12/77f",
  "fd5g27/bg26/dg41/dg17/dffbfffffbg45/bfffff33bfffffffffbfbeffff7fffbg41/7g17/333g23/7g1",
  "9/ecfefecffffffddfffffffffdg18/efefeffffffffdf7effdfffdg13/7ffeg14/5f7fff77efedg12/5f7",
  "g15/df6ffeeffeffffffffefffffdfffffffeeg13/eeffeffffffffcf7eg20/eg10/bfffff9dg10/acffef",
  "bg165/eefffff7efefeeffffff9g17/effffe9fffffffffefffffffff6fffffffeg13/dg11/3f7fff1ffff",
  "77f7fffffffefffefeeg12/dfffeffffff6g13/5g16/efffeeg16/d5fdffd5fdffedg28/efddffffeffff6",
  "cdg11/5fff5g152/baeffefeg10/bfffbeeg13/ef67ffeffffffffeffefff7ffffe7feffeffeg13/e6ffef",
  "ffffff3ff6ffbfbg22/7f7g152/bfffdbffffffeffffffbffdfb0g14/ebg12/efffefffffddffffeff9ffd",
  "9g13/effdg12/bfdffff7g15/eff5g12/bfceffffffddffceffffffffeffffdfffdg11/7g19/cefdg44/e7",
  "fffddffdg157/"]

/-- Packed bitset 71 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask71 : Nat := sunMask% [
  "fffffffefdfff6f6d7g13/77g16/6efe7g19/effeg16/7fff6ffeg14/7g13/dfdfeefefffecddg295/bb9f",
  "ff8fcg15/bfffffdg17/dg17/eg23/ag17/9fffffafbfffcf8fffffffffdfcg31/bg18/6fffefeffffeg35",
  "/bg18/7f7fff7f3ffbeg10/eg156/9bbfdg17/df93f9g20/bfffdg11/dffeg16/bffffff7g10/bfag18/cd",
  "ffeeg160/bfbeb7bf7dg14/7g16/67ffeedbffdfffffff7f7fddg10/cg12/dffffcg13/57g10/efffeaeff",
  "fee77f7ffffffffdffdfffffdfefffffffffdg20/3ffffbg21/7f7g12/bff3f7ag22/77ffbf3fffffffffb",
  "fb7ffff5g150/dbbffeg17/dfbeffffdg16/c9fffeg22/dg13/cdffefffffffffa6eef1b3fffffafefffbf",
  "eebffeg17/eg43/dg27/eg17/eg31/effbef7ff6g10/bfcag15/dffcfa9fffffffdffffffffefe6g12/7ff",
  "fffffffefffffdfffffff5ff7f5cfffcfffffffffbfff3ff3ffffffffeffeffaffffffff7fffffffffefff",
  "bb6g34/bffffffdg39/1e4g17/d7ff7777ff7dcfffcefefffffeffeg27/dg62/6ffeffcg11/7feefffffdf",
  "f7f7effdg48/7g16/effeg24/eg19/eg23/6ffffeg12/77fef6g12/75f6g11/bffe3g22/cdg11/dg22/cff",
  "efff3g10/7ff7ffd1f3fffbfbfffffffffbfbg15/afbg15/bfdfffb3bg21/bg41/3ffdg14/331g23/7g32/",
  "dffdg56/effffdf7ffeg14/5f5fff7fefedffdfffffffff5e4g15/df4g21/dg16/cg18/ef7efffffefffff",
  "ffdffffffeg16/ddg11/dfdg164/bbffeefafff7g12/9g17/eefffe89g26/eg12/7ddg10/3f7fff99ffff7",
  "b7fffffffeeffefeeg12/dfffeffffff6g10/dff7g16/e7ffeeg13/77fddfffff7g12/dffffdg14/efefdd",
  "ffffeffff6cdfffeg163/abbeabbg11/bbfffab6g15/67eg17/7ffffeffe7ffffefffffff6ff6ffa6ffeff",
  "fffff3ff6ffbbg16/abffebg179/bag45/eg13/bfffffag11/3ffffbffffff7fffffbffffbg18/bebfcbg2",
  "5/dfffdg11/baffffeg13/effeg13/8ffff1g25/e7g165/"]

/-- Packed bitset 72 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask72 : Nat := sunMask% [
  "fffffffffafffef6f7ffeedffffbdffe6g16/eeff7fffffffbfffbffffffffeffffbf3g25/9fffffbfffff",
  "3g10/dffeefffffffddg297/afffafefffdeg11/7eg17/efffffffffeag10/e67ffffaag15/ag17/97ffff",
  "afbfffcfffffeeffffdffffffbfffffbfdffffffffdffccfbffdfffbg17/efebfbffffffafefffefeffd7f",
  "dg37/7f7g17/effeg158/bfdffffffffefecfffffdffffbg24/dffbbbffffefcffeefcg20/affcffbbfdff",
  "fafeffffffffag11/eeg163/ef7bg34/2fffeffbffdfefafef6f6g11/eg16/bffdf1b3fffffffff7g11/9f",
  "ffcfefffef7g14/effebfefeg30/3g12/bfffbfffffefffff4fff6g15/bfff2bbf7f1fffffefffff77ffff",
  "3g12/7ffff5g146/bfffffbbg10/effeffffffffeeg26/efabefffffffffe7fefbbbg15/bffee7ff3ffffb",
  "eeffbg22/7g15/efffffffffeeefffffffff7eg20/dfffffffeg11/6fffff6eg14/dfffefdg19/7fffffff",
  "ffefffefffffffffe7ff9fbacfffffffefefeefffbffffabg14/bfefe6ffffdffffbfb7g13/ag15/dfffc2",
  "9fbbd9ffbffb3fbfffffffffbfffefeg23/bg28/dffffffbg25/6ffcff6g26/1ffffffff7ff3ff7ff7dfff",
  "ffefefff7ffff77fbfffffffffabg47/bg17/bag21/dbffffffefffffbfffffffffdfffffefeg11/e7g16/",
  "eeffffffdg31/efffeg16/6g19/d7ffffdg17/eg12/7fffd57fb7ffffffff7ff7g11/bffff7g21/dg26/bg",
  "14/dfffff7f3bg10/7g24/7fffag29/b3g22/bg41/bfffffbbg10/b3g27/efeg14/efdefeeg49/df7fcfdf",
  "7g21/d7fffffeefefdffffff7ffedfffffffeffffdf7ff7g14/6ffdeffcffffffffcfeg26/eefbefffffff",
  "fcf7cg20/effdf3g11/bdg10/bcffcg13/7g31/7g15/7g17/7fffffff7ff7g18/dfffff7f7ffdffffff7f7",
  "g27/efffffbg10/7g30/effffeg10/efffffffffeff6g24/3ffff7bfffffbfffff7fffffffffefffefeeff",
  "fffffeffffdfffffeffff6ffeg10/c7g15/effffeg14/6ff5fdfff7fcg24/7ff7ffeffffd7ff7effff6dcg",
  "11/dfff57ffffffffbffbfffffffffddfffffffbbg21/dbg10/7fffddfffffffbbbg14/9bffffbbbbdfbff",
  "ffb3bbff37ffff3g12/7ff7f5fea7ffffbaffbfffffeefffeffbffffe2g15/6feg10/efbffff6ff6fefff6",
  "fefag15/efffeff7bf7bffeffbfbg15/efeg153/7eg16/effffffbfffffag28/efffeb6fffe7feffeffbg1",
  "6/beffffbbg10/bffffbg12/efffeffffff7ffffffffbfcffffffffdffcefffffffdeg20/7g19/cefcg27/",
  "3fd5fffffffd7ffffe7ffffcffcg12/7g144/"]

/-- Packed bitset 73 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask73 : Nat := sunMask% [
  "6f667fffffff6ff67effffff1f42525f46f40f46140fff38ef66764f4656cfff9fafca98ef66f62ff2f0ff",
  "ffff0f42f0fff331ffffff1f62912f5f100f42100fff1f0f42105f57d7g12/7fff7fffffff1f1f1f5f1f1f",
  "1fff1f1fff1f9f1f1f1f1fffdfdfdfff5f1f5f5f5f1f3fffffffff1f1fffffff3fffffff1f5f9f3f1f9f1f",
  "df1f1f1f1fdfdfdf5f5f5f3f373g19/1f13131f13591f17155fff5fffffffff13f3df9b9fbfdbd97f77771",
  "f13f1ffffff1f13f11ff311ffffff1fd397ff5f551f7311ff131f5f5755ffd7553f26afffffffeffeeg13/",
  "1f429f0f069f0fffff8fcf8f0f02efcffa8fffffffff66eg13/0f02ff1ff39fffffff1f42ff2f1f8f0f428",
  "fff028fffffff7f77ffaf263g19/1f02421f13110f46142fff2a9f82010f0342cf8a8f6f4200cfcedc4ff6",
  "f4ffffff9f8af8g18/2f3f26ffffff0f124f0f02125f5755ff66g11/676ffffffff7753ffcac8ff4654fff",
  "f58fff241ff424afffacg15/42f0ffffffff62f8fffbd9ffffffffcbc9ff5f50ff4240ff424fff42f8ff57",
  "75ff266g10/666ffffffff0642ff5311ff061cffffa8fffa00ff1af3ff8a8fff4202fffeccff02f0ffffff",
  "ff2ff2fff311ffffffff6b81fffffffff311ff42ffff6632ff5755g156/7g11/1f0fffdf4fff2fafff1fff",
  "ff9f1fff4f0fffffdfff2f4fff5f5fff0f0fffffffff0fffff1g11/3f6fff6f5fff4f6fff0f0fffcfcfff5",
  "f5fffff26ffffffff6ff6ffffffff3f22f23f23f22f36f62ffffaaf32f23f33f3efaaffef72f26f6ef63f2",
  "bf2ffffffaf22f6fffff3ffffff3f62f36f7ff62f62ff2fa2ff2f22fa7f77ff3f3f3fffffff6fff66fffff",
  "f3f0a021f8a210f0e1c4fff4c8f2a400f0a42cf8a8f2f4a804f4e444ffaf0ffffff0f4aff1fff5ffffffff",
  "f4ecf2f1f000f4a080f0a0f0f0a185f5f55effeefffffffefffeeffffffff6e6e7f666e6f667fefff6eff6",
  "76e6f766eefeeff6f66ff6f666e7g11/6f66fefff77fffffff7f77ff6f7f6e6ff66e6f666f6f667e7f7f7f",
  "ff7f3fffffff6ff666ffffff3f72223f42004f46144fff0f8f62001ff353efeeffafca894ff6446f6af2ff",
  "ffffcfcefc1ff311ffffff5f4a81af5f100f42020f46ff2f42107f77776f262fffffff6ff6f6ffffffdfaa",
  "8a5f0200ffffff4fff08df02804f0642cffa8f7f5311ffffff5f02f9ffffff4f02f0fff719ffffff5f5681",
  "6f1f08ffffff4f020fff0a105f57756f262fffffff6ff666ffffff1ff2025f46448f8fbc0fffc88f120f0f",
  "0242ffffffff42804f46448f02f0ffffff4f46f45ff755ffffff3f62f3ff1f000f52009f131f9f9f9f5f57",
  "552f3f2fffffff6ffff6ffffffff0ff6ffffff0f0f14ffff0c8f4f844f0f46ffffff6f4f04ffffff2f0ff4",
  "ffffff0f0ff4g12/1f4f87ff1f04ffffff0f0f0f2f2f365f7f552f6e2fffffffeffeeeffffff5f4f561f42",
  "000f56140fff08ffffff1f4252cfceefafeaaaffffff4f42ffffffff8fcaf81ff31fffffff1f4281bfdf88",
  "ff42482f4a0f0f463f7f77f7g12/7ff7f7ffffffff57575f57557f77775fff5dff77f7ffffffdfdfdfffdf",
  "ddffffff7f77ffffffff5f57f5g12/5f57d57f5f5f5f575fdfdfdf5f57755f57ff3f3f3fffffff6ffff7ff",
  "ffff1f4f131f4f310fff151fff199f1f912f2f73g18/2ffff3ffffff0f0ff11fff11g12/2f3f11ffffff1f",
  "1f1fffffff5f5f552f262fffffff6ff666ffffff3f22221f02000f46342fff2a8ffa01ffffffcfab8fffff",
  "ff4f46440ff3f8ffffff2ff2f05ff3f1ffffff9f42812f1f000f4f000f120f0f02107ff7772f362fffffff",
  "6ff6feffffff3f222a9f8a880f0f1cffff088f8ef84f024aef8a8f2f52084f46ce0f02f8ffffff5f57ff1f",
  "f719ffffff1ff3dbaf1f080f4208ff020f0f4f187f575dg144/af363fffffff6ff667g12/1f13118ff6140",
  "fff088f0a10ffffffcffa8f2f46084f4654g12/4f2ff09ffbd9ffffff3f43f12f3f320f4204ff020f0f0f5",
  "05ff755ffaebg19/1f82161fc3f40ff6340fff1c8f821c0f8656ffffffffc2944fcff60ff2f4ffffff0f82",
  "fc1ff315ffffff1fc2953f9f150fc2148f821f0f82945fd7552ff62fffffff6ff766ffffff7ff64f7ff300",
  "2ff61c2fff08aff2806ffaf2efff8f2ff280eff64c2ffff0g24/3ff2832fff002ff3802ffa0f2ff2107fff",
  "55ff6e7fffffff6ff676ffffffdf4f567f46564f4654ffffffcfc6546ff676ffffff6f56564f4e54dfcefc",
  "ffffff4f46f47ff7f5ffffff7f4ff76f5f544f4fffffffffdfdfdd5fdf55ffa62g10/66g10/22fff022fff",
  "263fffff2fff466fff026fff9bbfff622ffffe7fff02g10/42fffffbbfffffffff4fafff1f2fffffffff02",
  "g10/77ff2f262fffffff6fffeeffffff5f120f1f02ff8f069cffff0fcf8af80f024acf8a8f2f4208ff464e",
  "0f0ff8ffffff0f02fc9ffb19g12/af9f89ffffff0f020faff23a5f575g16/ef6g14/0a00ffff1fffff0fff",
  "fa00fffa42ffffffff5f11ffce44ff6af0ffffffff4ef4fffb11ffffffffca89ff5f28ff5a0fff1affff0a",
  "10ffdfddg12/6fff66ffffff1ffff21fff000fff148fff0f9fff080ffff2ffff8f2fff004fff440ffff8g1",
  "2/1fff1bg16/001fff840fff8fffffff5fff55"]

/-- Packed bitset 74 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask74 : Nat := sunMask% [
  "6f667fffffff6ff676ffffff1f42125f46f40f46140fff18ef66764f4656cfff9fafca986f66760ff2f0ff",
  "ffff0f42f0fff311ffffff1f42912f5f100f42100fff1f0f42105f5755g12/7fff7fffffff1f1f1f1f1f1f",
  "1fff1f1fff1f9f1f1f1f1fffdf9f9fff5f1f5f5f5f1f1fffffffff1f1fffffff1fffffff1f5f9f3f1f1f1f",
  "5f1f1f1f1fdfdfdf5f5f5f3f373g19/1f13131f13111f17155fff5fffffffff13f3df9b9fbfdb997f77771",
  "f13f1ffffff1f13f11ff311ffffff1f53917f5f551f5311ff131f5f5755ff57552f26afffffffeffeeg13/",
  "1f028f0f069f0fffff8f8f8f0f02cfcffa8fffffffff66eg13/0f02ff1ff39fffffff1f42ff2f1f8f0f428",
  "fff028fffffff7f77ff2f262g19/1f02021f13110f06142fff2a8f02010f0242cf8a8f2f4200cfcecc4ff6",
  "f4ffffff8f8af8g18/2f3f22ffffff0f020f0f02105f5755ff66g11/666ffffffff5353ffcac8ff4654fff",
  "f48fff241ff4242fffacg15/42f0ffffffff42f0fffbd9ffffffffcac9ff5f50ff4240ff424fff42f0ff57",
  "55ff262g10/666ffffffff0202ff1311ff0614ffff88fff200ff02f3ff8a8fff4200fffeccff02f0ffffff",
  "ff2ff2fff311ffffffff4281fffffffff311ff02ffff2232ff5755g156/7g11/1f0fff5f4fff2f2fff0fff",
  "ff9f1fff0f0fffffdfff2f4fff5f5fff0f0fffffffff0fffff1g11/3f6fff6f5fff0f4fff0f0fffcfcfff5",
  "f5fffff26ffffffff6ff6ffffffff3f22f23f22f22f26f62ffffaaf22f23f33f3efaaff2f62f26f66f62f2",
  "2f2ffffff2f22f2fffff3ffffff3f62f36f7ff62f62ff2f22ff2f22f27f77ff3f3f3fffffff6fff66fffff",
  "f1f0a021f0a010f0e144fff4c8f0a000f0a42cf8a8f2f4a004f4e440ffaf0ffffff0f0aff1ffb1ffffffff",
  "f4ecf2f1f000f4a000f0a0f0f0a105f5f55efeeefffffffefffeeffffff7f666e7f666e6f667f6fff6eef6",
  "66e6f666eefeeff6f66ff6f666e7ff7ffffffff6f66fe7ff77fffffff7f77ff6f7f6e6ff66e6f666f6f667",
  "e7f777fff7f3fffffff6ff666ffffff3f62221f42000f46140fff0f8f42001ff353efeeefafca894ff6442",
  "f62f2ffffffcfcefc1ff311ffffff1f42812f5f100f42000f42ff0f42107f77776f262fffffff6ff6f6fff",
  "fffdf8a8a5f0200ffffff4fff08cf02004f0242cffa8f7f5311ffffff4f02f1ffffff4f02f0fff311fffff",
  "f5f42816f1f00ffffff4f020fff02105f57552f262fffffff6ff666ffffff1ff2025f46448f8e9c0fff088",
  "f020f0f0242ffffffff42004f46440f02f0ffffff4f46f45ff755ffffff3f62f3ff1f000f42001f131f9f9",
  "f9f5f57552f2f2fffffff6ffff6ffffffff0ff6ffffff0f0f14ffff0c8f0f040f0f46ffffff2f4f04fffff",
  "f0f0ff4ffffff0f0ff4g12/1f4f85ff1f04ffffff0f0f0f2f2f365f5f552f662fffffffeffeeeffffff5f4",
  "f461f42000f46140fff08ffffff0f4242cfcecfafeaaaffffff0f42ffffffff8fcaf81ff31fffffff1f428",
  "1afdf88ff42000f420f0f421f7f7777g12/7ff777ffffffff57575f57557f77775fff5dff77f7ffffffdfd",
  "fdfffdfddffffff7f77f7ffffff5f57f5g12/5f57d57f5f5f5f575fdfdfdf5f57555f57ff3f3f3fffffff6",
  "ffff7ffffff1f0f131f0f110fff151fff199f1f112f2f73g18/2ffff3ffffff0f0ff11fff11g12/2f1f11f",
  "fffff1f1f1fffffff5f5f552f262fffffff6ff666ffffff3f22221f02000f06142fff2a8ff201ffffffcf8",
  "a8fffffff4f46440ff2f0ffffff0ff2f01ff3f1ffffff1f42812f1f000f4f000f020f0f02107f77772f262",
  "fffffff6ff66effffff3f222a9f8a880f0f1cffff088f8af80f024acf8a8f2f42084f464c0f02f8ffffff5",
  "f57ff1ff319ffffff1ff3992f1f080f4208ff020f0f0f185f575dg144/2f262fffffff6ff667g12/1f1311",
  "0ff6140fff088f0200ffffffcffa8f2f42004f4644g12/0f0ff09ffb99ffffff1f42f12f3f320f4200ff02",
  "0f0f0f105ff755ffaebg19/1f82161f82f40ff6140fff1c8f82140f8256ffffffffc2144fcff40ff2f4fff",
  "fff0f82f41ff315ffffff1fc2953f9f150fc2140f821f0f82145fd7552ff62fffffff6ff666ffffff7ff64",
  "f3ff2002ff6142fff08aff2002ff2f2efff8f2ff2006ff6442ffff0g24/3ff2812fff002ff2002ff20f2ff",
  "2107ff755ff667fffffff6ff676ffffff5f4f565f46544f4654ffffffcf46546ff676ffffff6f46544f465",
  "4cfcefcffffff4f46f45ff7f5ffffff5f4ff56f5f544f4fffffffffdfdfdd5f5755ff262g10/66g10/22ff",
  "f022fff263fffff2fff466fff026fff9bbfff622ffff66fff02g10/02fffffbbfffffffff4fafff1f2ffff",
  "fffff02g10/77ff2f262fffffff6fff6effffff1f020f1f02ff0f061cffff0f8f8af80f024acf8a8f2f420",
  "8ff464c0f0ff8ffffff0f02f81ff319g12/af9f89ffffff0f020f2ff23a5f575dg15/ef6g14/0a00ffff1f",
  "ffff0ffffa00fffa42ffffffff5b11ff4e44ff0af0ffffffff4ef4fffb11ffffffffca89ff1f00ff4a0fff",
  "0affff0a10ffdfddg12/6fff66ffffff1ffff21fff000fff140fff0f8fff000ffff2ffff8f2fff004fff44",
  "0ffff0g12/1fff11g16/000fff000fff0fffffff5fff55"]

/-- Packed bitset 75 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask75 : Nat := sunMask% [
  "g24/9fdbdffffefcg20/dg12/edcffeefefffffaffffff8fdffffffbfbffffff9feb9befffffcfffdfafff",
  "bfcffffcdfdg31/9g11/dg15/bfffffffdg27/bfffffffbg11/9g11/9g17/dg315/cfcffffb9g16/bbbffe",
  "feaffcb8ffffb9effcffeg14/dbg25/eg10/efffffffffdfdg18/eg62/dffdg11/8g17/9fffff8ffcff8ff",
  "cffffffffdffdffffffeeg21/cfcg11/dg15/9fffff9ffffffe9ffffeg16/bfffffffbfffffffffef8g11/",
  "9fffceg10/dfdg171/dg29/dfffffdg15/cfdfffffffffcfffffdg17/efffffcg11/cfffffffdg27/bg10/",
  "eg18/bffffbeffbfffffbfeffffffbg11/effffefffffbffffffbffbfbeffffefffbffag17/bg16/efffff",
  "fbf8f9ffffebfffdfffffffffbfbfff8f8fdacffe9fbffeffffeeffcffffcffffff8fdg33/bfeebfdfffbd",
  "dffffdfffeefffffffeffffeffffffffefeffffeeeg18/efffeeg14/eg15/effffeg30/efeg43/effffedc",
  "ffdfdg21/efffffffdffffefcfffffeffffffffdffcffffdfffffffffdfdfffffffffdeeeg11/dg162/eff",
  "efefffffffffb9fffffdcffdg11/bbbfcf8fdafffffffffabdffeffedf9ff9ffffffeffefedg13/ebfbfff",
  "ff8ffffffdfdfbfdfffbg24/effffffffbg29/effeg18/eg11/efbffdg14/effffffffeg12/eg10/dg170/",
  "dfdg31/dfdfdfffffdg19/dg17/dfdfdg13/dfdfffffffffdfffffbfffbg21/efffffffbg15/bfbbbfbg39",
  "/bfffbbg12/effffbg24/affeffffffffeffefeffffffbfag21/bffbbbfffffffffbbg13/bg11/affefaff",
  "fbfbffffffffeafbffffffafefbaaffebfffffbeffffffag16/effffffbffffffffafdg23/ag15/efe8fff",
  "f8g24/9ffbfbfffff8g12/cffffcg165/eg18/ddffffdg22/ecffffedcffdffdg32/cffdffffffffcfccff",
  "cefffffffcfffffdg33/bg14/bffbffbfdg12/bffffffffbg13/9bffbffbffffffffbg11/bfdbg167/eg11",
  "/effffffffdfdfdffffedfffdfdg29/deffcffcdfdffcffffffcfdefcg14/effffffffccfcfffffffffdff",
  "ffddfdfddfffeag10/eg11/baffffaag21/9fefffdffffffbfffffeffffdg11/dfffffffbfffffffffcfeg",
  "15/ceg14/affeag11/eg11/bg25/afffefeffaafbffaffffefffeffffbffffffaffaffbffbbbg12/eg11/b",
  "feeag28/efeg15/eecg15/bbfffffeg11/bdffcefdfffffcfffffffffefefffbg10/caabfffff9ffdfffff",
  "dffffffbbcg150/"]

/-- Packed bitset 76 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask76 : Nat := sunMask% [
  "g24/9fdfdffffffcg20/dg17/eg15/9fdffffffffbffffffdfefbbffffffdfffdfffffffdffffedfdg463/",
  "dffffbdg23/eefffb8fffff9eg21/bg25/eg22/dg81/dg14/8g17/9ffffffffcff8ffdg11/dffffffeeg23",
  "/dg33/bffffffebffffeg16/bg17/eg345/bg29/bg23/bg65/bg16/effffffffbf9g27/efdaffffffbg65/",
  "dfffffdffffdffffeg12/eg17/eg23/eg14/eg20/eg32/eg320/eg10/9fffffdcg18/dfcfdag10/bdfffff",
  "fdf9g14/eg14/effffffff8ffffffdfffffdg28/eg38/effeg83/dg170/dfdg33/dfdfffffdg19/dg17/dg",
  "17/dfdfffffffffdfffffbg53/bg106/eg77/eg14/eg14/eg11/eg309/eg24/dg28/edcffdg35/dffdffff",
  "ffffcfcfffcefffffffefffffdg56/dg35/dg29/dg168/eg11/effffffffdfdfdffffedfffffdg29/deffd",
  "ffddfdg51/dg14/eag23/bffffaeg21/dfefffdffffffbg22/dg17/eg17/dg15/bg27/bg37/bg23/bffbff",
  "bffbfbg57/efeg15/eecg22/eg11/bdfffefdg17/efffbg10/caabfffff9ffdfffffdffffffbfeg150/"]

/-- Packed bitset 77 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask77 : Nat := sunMask% [
  "g33/eg22/dg17/eeg14/8fdg15/9ffbbfeg17/cffffcg471/b9g16/bbfffffefffeb9fffffdg21/dbg197/",
  "eeg23/cg27/bfffffbffffffedffffeg16/bfffffffbg27/eeg184/dg29/dg21/eg11/cfffffdg23/eg11/",
  "cg70/bg41/bg42/bg16/eg10/dffffebg13/bfbfff8fafdacffefffffeffffeeg50/bfeebfdffffdg10/ef",
  "ffffffeffffeg10/efffffeeg18/efffeeg14/eg15/effffeg30/efeg43/effffefdg26/efffffffdfffff",
  "fdg14/dffdffffdg22/eeg12/dg162/effffefffffffffbg10/dg11/bbbfdfffdbfffffffffefdffefffdf",
  "9fffffffffeffefedg14/bfffffff8g10/bfdfffbg63/eg21/eg235/dg33/dg29/dg17/dg19/dg19/bg29/",
  "bg15/bfbfffbg43/bbg17/bg24/effeg11/efeg72/effffeg15/effffffffeffffeeffeg14/ag16/eg15/a",
  "g41/eg32/dffbfffffff8g12/effffeg165/eg48/cffffedcffdffdg44/effeffcefffffffcg39/bg14/bf",
  "fbffffdg35/9bffbg11/bg182/eg11/eg17/eg37/effeg15/effefeg24/efeg24/eg11/eg17/ag22/bg18/",
  "effffdg11/dg35/ceg14/affebg23/bg31/effabffffeffffefffeg11/affaffffffbg13/eg44/efeg15/e",
  "ecg15/bbfffffeg12/dffceg17/efeg15/aaffffff9ffffffffdffffffbbcg150/"]

/-- Packed bitset 78 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask78 : Nat := sunMask% [
  "g24/9fdbdffffefcg20/dg17/eeg14/9fdg15/dfeb9bg16/bfdffffedfdg468/b9g16/bbbffffeafffb8ff",
  "fffdeg21/bg25/eg22/dg148/eeg21/efcg33/bffffffedffffeg16/bfffffffbfffffffffef8g29/dg313",
  "/bg10/eg18/bffffbg11/effffffbg16/efffffbg11/bfffffeg24/bg16/effffffffefffffffbg13/bfbf",
  "ffffcfdadfffdg25/9g35/bfffbfdffffddffffdffffeg21/efeffffefeg23/eg14/eg20/eg76/eg11/dg2",
  "9/dffffeg16/dg17/dfdg10/eeg180/eg32/bfffdg19/efffdf9g14/edg22/8g12/dg67/eg257/dg35/dg4",
  "7/dg67/bg15/bfbg117/eg68/eg14/eg26/effffffbg32/bfdg72/dffbfbfffff9g12/dffffdg165/eg18/",
  "ddg33/efcffdg35/dffdffffffffefeffffefffffffcfffffdg56/dg35/dg198/eg11/effffffffdfdfdff",
  "ffedfffffdg29/deffcfffdfdfffffffffdfdefeg14/effffffffeg12/dfffffdfdfdffffeeg23/affffaa",
  "g23/efffdg12/eg16/dfffffffbfffffffffdfeg31/bffeag11/eg11/bg34/eg10/eg15/bffaffbffbbg58",
  "/efeg15/eecg15/bbfffffeg15/deg17/efefffbg10/caabfffff9g15/bfcg150/"]

/-- Packed bitset 79 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask79 : Nat := sunMask% [
  "g90/9g17/9fffbbffffffdfffdfffffffdffffeg471/b9g23/efffef9fffff9fffcg17/dbg130/dg14/8g1",
  "7/9fffff8ffcff8g11/dfffffffffeeg21/dfcg33/bffffffebffffeg16/bg17/eg13/9fffeeg403/bg42/",
  "bg16/effffffbfbfdffffebg19/9fefdadffeffbffefffffeg50/bfeebfdffffdg10/eg12/eg10/efffffe",
  "eg23/eg14/eg20/eg32/eg43/effffefcffdg23/efffffffdffffffdfffffeffffffffdffcg14/dg12/eee",
  "g11/dg165/efefffffffffb9fffffdcffdg15/dfffdafffffffffabdffefffdf9ff9fffffffffefedg13/e",
  "bfbfffff8g10/bfdfffbg24/effffffffbg287/dg33/dg29/dg17/dg35/bfffbg29/bg61/bffffbg17/bg1",
  "19/ag14/effbg10/baffffbfffffbeffffffbg16/effffffbffffffffag25/bg15/eff9ffff8g24/9ffbfb",
  "fffff8g17/eg165/eg53/edcffdffdg32/cffdffffffffcffeffeefffffffcg62/dg35/dg29/dg168/eg11",
  "/eg17/eg37/eg11/eg63/eeg23/eg27/dfeg10/bfffffeg34/cg212/dg34/bdfffffdg32/dbbffffff9ffd",
  "g12/bfdg150/"]

/-- Packed bitset 80 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask80 : Nat := sunMask% [
  "g15/7g10/dbffff66ffffceg10/6ff7ff47f7ffffffffcefdffe6f7g41/7g170/bfbg19/9f9bff3f3f7fff",
  "ffff5fff5fffffffff13f7ffffbfffdfff7f7ff79ffbg14/1ff317ffffff1ff39fffff57ff7777ffdf9fff",
  "5755g22/eg15/62ffffeeg10/efcfffa2effffaefffffffffeeg23/3dg21/efffffefdg13/bfbebg25/3fb",
  "b3fffcfff2fffffbf9b9feffbcfffffff6fce4fffffff6ffeg32/2fff6fffffffefdfdf2f0ag154/eeeg22",
  "/eefff77ffffeeffffffbdfffe0fffffffffaeffff764ffffffdg21/7bg11/dg10/77fffefffff663g175/",
  "bfbfffff7fffffffff1fffff9f3fffcf1g11/5g27/1g11/3fffff7g11/af9fffefdg11/aeg11/eg10/bfff",
  "7f67f7fffef72ffffffff6ff3f37f7efaeffef7ff7efeeff3f2ff7g17/7ffffff7ff6ff6ffff7ffffffafe",
  "g19/bg28/bbg11/ddffbbffffbbdfffbbffffffdg47/9fffffffffbfdfffffddffffffefffeg23/ef7f67e",
  "g15/676f6f776fffffff6fe7ff6f67g23/77g10/7ff6fff6fffffffffefffffe77g19/7ff7f7fffffffffe",
  "ef7f77f7ffceff4fffffcf66c7ffffffefefffffffffcffef5fffff7g12/5ff7ddg16/d7ffffffffcfff6f",
  "f6d5g150/efaeffffffff7ff76fffffffdffag10/efffffffcfdf935g15/6ee57fe6f7df77g14/5ff75g10",
  "/6ffffff47ff7677ffbfffff9fdg11/afffffff7g25/cfffffff0fffffff5f4f6fffffffefdfdfffffff6g",
  "29/dfffdfffff0fffffffefefbfffff3g10/eeg10/eefffffffdfffff7ff6effffeg14/5ff65fffffffeff",
  "eg11/7g14/5ff75fffffff7ff6ffffffdffff67fffffff6ff67g22/7f7ffffffffdfffff77f7fffff7dg35",
  "/7f77g26/dff7ff7g13/dg43/bfff7f37g10/7dff3fb7ff3f77g40/75g17/7ffffffffdg15/afeeaffffff",
  "f7ff667g12/3f26ffffcff72fffff8fff07ffffffffafafffffffdfdffd0ff3g17/3f5g16/67ff7ff7efdf",
  "df2f1a5fffffffag11/7ffeg11/effffeaffffeffffffffdffffff6f62g13/ddg35/5fffffbffffffff7ff",
  "ffefff6f6g153/eg14/6e7g24/0fff0f8f0affffffffeffaafefeeef4f47f7g18/dffbdfffffff3ff3ff2f",
  "ff3fef66f7ff8fdf6f1fd7ffffffffbfbg25/bffbg14/bfbbdfdfffdfffffffffdfffdfdfffdffbg30/bg1",
  "9/bf9b9g153/eeffffffff7ff677g12/7f6677g12/efe777g12/6f76f76f6ff7ffeg15/7ff7ffffffff7ff",
  "fff6fff77g26/ag12/7g16/a3ffffeg11/47ffff33ffffbbfffff7g10/23g17/bg28/9g15/afaeg20/df9a",
  "ffffaaffffceg14/afeaffefaaffefeedfffcfffafag18/bdg13/afffdg40/ef7g14/6ff7g10/dfffffd7g",
  "14/5fd5ffcef7ff6ef7g17/7fffffffffedfffffffff7effffdfffffffddg30/9g17/8fff0f9fffffbffff",
  "fffffbfffff4fcfffff0g17/3fff7g17/0fffffffbg17/"]

/-- Packed bitset 81 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask81 : Nat := sunMask% [
  "g27/bfffff6g23/7g11/efdfff6g372/eg33/efefffe6efffffefffffffffeeg23/7dg29/dg17/bg27/bfb",
  "g15/9fbfffffcfffffffffef7g47/efffffffffdfdg159/eeeg23/efff7g13/bdfffe6fffffffffbffffff",
  "edffffffdg22/bg23/7fffeg201/dfffffdfffffcfdg11/dg27/dg35/eg14/eg11/eg47/eg11/eg72/bg28",
  "/bbg11/ddffbbffffbfdffffbffffffdg59/dffffffdg10/eg23/efffe7eg15/676feff76fffffffefe7ff",
  "ff67g23/77g17/6fffffffffeg30/7g12/efff77g14/ef66efffffffefeg12/eg24/dg17/dg13/eff7g167",
  "/76g10/bg18/cfdf937g15/6efdffefffdg17/dff75g10/effffff7fff767g23/ag41/0g11/7fffffffeff",
  "fdfffffffeg39/0g17/7g10/eeg10/eeg52/eg11/7g17/7g11/effffffdffff67g10/77g22/7g10/dfffff",
  "77ffffffffdg38/7g26/dg19/dg43/bfff7fbg11/7dff3fbfffbf7g41/7dg26/dg15/efeeeg10/66g15/66",
  "ffffdfffefffffdg29/dff7g17/7g18/6fff7fffefdfffefff7fffffffag14/eg17/ag13/dfffffffff6g1",
  "3/dg36/dg194/7g30/5fff7g23/57g42/7fff77ffffdfdg17/bg28/bg14/bffbffdfffdfffffffffdfffff",
  "ffffdg33/bg22/bbg153/eeg11/6g16/66g14/efe77g15/77ffff6fffffeg33/eg31/eg12/7g16/abg22/b",
  "7g11/7g10/e7g62/afeeg20/df9bg26/affeffefaaffeffedfffcfffffeg18/bdg13/efffdg57/eg13/dg2",
  "1/5fddffcfffffeg41/7fffffdffffffffdg30/9g17/8fff0f9g21/5fffffff8g17/bfff7g17/0fffffffb",
  "g17/"]

/-- Packed bitset 82 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask82 : Nat := sunMask% [
  "g57/7f7fffffffffefdfff6f7g234/bg34/7g17/7g18/bffbbg17/57fff777g70/cffffbfffffag11/eg23",
  "/bg30/dg65/9fffffdg11/7g47/6g11/dg160/eeg42/dfffe0g17/5ffffffdg21/7bg22/7g11/73g193/9f",
  "ffffbfffffdg41/1g17/7g11/eg58/7g15/7f7g11/7g11/7g17/7g17/7g168/efffeg23/eg22/76f7ff77f",
  "ffffff6ff7ff7ff7g23/77g13/6fff6g16/7g50/4fffffeff6ffffffffeg11/dg59/7ff7g176/dg23/dff3",
  "5g18/57ff7f7fff7g14/5ff75g17/7ffff77g65/0fffffff5fff7fffffffefffdfffffffeg39/0g17/7g11",
  "/eg49/5fff5g10/eg11/7g14/5ff7g18/dffff67fffffff7ff77g48/7dg71/7g57/bg17/7dffffb7ffff77",
  "g40/75g17/7g27/eeg43/dfff77g18/dfffff7g22/dg16/67fffff7ffffdfffff7g64/3g65/7ffffffff7g",
  "197/7fff7g25/7ff7f7g22/dg24/7ffffdf7g59/bffbdfdfffdg13/dg59/bffbbg154/eg44/eff77g13/7f",
  "f7ff7g23/7g17/6fff7g82/7g11/7g11/7g62/bg56/bfffffaffeffedfffffffeg20/bdg13/efffdg77/d7",
  "g16/d5fffff7fffff7g84/9g17/8fff0f9g21/5fdg23/3fff7g17/0g25/"]

/-- Packed bitset 83 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask83 : Nat := sunMask% [
  "g27/bg29/7f7fffffffffefdfff6f7g41/7g192/bfffffbg15/5g12/7ffffbg12/79ffbg14/3ff337fffff",
  "ffff39fffff57fff777ffffbg46/eg18/cffff7ffffffeg10/eg54/dg47/bg17/bfffffdg11/6g47/eg11/",
  "dg160/eeg41/bdfffe4g16/e4ffffffdg21/7bg11/dg10/7g11/73g175/bg17/9fffff9fffffdg41/1g11/",
  "bfffff7g11/ag58/73g11/3ff7f7g15/effbg22/7g12/7ffff7ffffffbg63/ddfffbfffffbdffffbffffff",
  "dg47/bg11/dg13/efffeg23/efffffeg17/ef7ff77fffffff6ff7fffff7g23/77g10/7ff7fff6g73/eff6f",
  "fffffffeg35/dg35/7ff7g176/dffbg20/dff35g25/dff7g14/5ff75g10/7ffffff57fff777g22/eg41/0f",
  "ffffff5fff7fffffffefffdfffffff6g29/dfffdfffff0g17/7g11/eg19/dffffffffeeg19/5ff75g22/7g",
  "14/5ff77g17/dffff67fffffff7ff77g49/dg35/7g29/dff7ff7g57/bfffffbg11/7dffffb7ffff77g40/7",
  "5g17/7g24/effeeg28/efffffff76fffffdg15/eg12/d5ff7g19/dg16/67fffff7efffffffff7fffffffbg",
  "32/ag20/7ff3g50/dfffffbg17/7g197/7fff7g28/7f7g18/dfffdfffffff7ff7g11/7f7ffffdf7g59/bff",
  "fdfdfffdg19/dg33/bg19/bfffbg154/eg44/eff77g13/7ff7g26/7g11/7fffff6fff7g82/7g11/7g11/7g",
  "62/affeg20/dffbg26/bfffffeffaffeffedfffffffag20/bdg13/afffdg77/d7g16/d5fffefffffef7g17",
  "/7fffffffffedg55/9g17/8fff0g17/bfffff4fffffffbg17/bfff7g17/0fffffffbg17/"]

/-- Packed bitset 84 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask84 : Nat := sunMask% [
  "g27/bfffffeg35/efdfffeg236/9fffffbg26/7g38/9ffbg23/7g13/dg56/efefffeeeffffeeg10/eg71/e",
  "bg28/bbfffdg11/dbbfffffeg11/5g10/eg36/eg15/eag154/eeeg41/bdfffe6fffffffffaeffff7f5ffff",
  "ffdg22/bg27/efffffeeg299/eg47/eg11/eg47/eg176/efffeg23/efff67eg15/676feff77fffffffefe7",
  "ffff67g23/77g10/7ffffff7fffffffffeg47/77ffffdfffefffffef66ffffffffefeg12/eg59/6g152/ef",
  "eg21/dffbg20/df937g15/6efdffefffdf7g15/dff75g10/6g10/76g10/9g13/ag41/0fffffffdfff7ffff",
  "fffefffdfffffffeg39/0g28/eeg28/7eg23/5g10/eg11/7g17/7g18/dffff6g11/67g33/dfffff77fffff",
  "fffdg65/dff7g60/bfff7fbg11/7dff3fbfffff7g41/7dg44/eeag25/bf26ffffdfffbfffff9fffbffffff",
  "fffag15/9ff7g17/3g18/6fff7g12/a7fffffffag31/eag13/dffffffffe6g13/ddg35/dg25/eg301/bg25",
  "/bffbg14/bffbffdg17/dfffffdg33/bg22/bg154/eeg28/66g14/efe77g21/6fffffeg33/eg31/ag29/ag",
  "17/4fffffbg23/7g63/efeeg20/dfdg27/effeffefeeffefeedfffcfffffeg19/dg13/efffdg71/dg21/5f",
  "ddffdfffff7g56/dg30/9g17/8fff0f9g21/5fffffff9g17/bfff7g17/0g25/"]

/-- Packed bitset 85 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask85 : Nat := sunMask% [
  "7ff7ffffffff7ff7ffffffff9febdfffe6ff5ff6d55fffffffeff64fe6f6dfff9fefeedcffe6f62ff3g26/",
  "9feb992ffff2ffffff0fff9f4ff7f4dfffdg433/bf37g20/bfafffffb79f5f76df3fffbf9faeaf6fffefff",
  "ae8fffe7cfffffdf4ff6g32/6g11/0f7fcf4ff7ff7f77dg147/2eeg10/ef7ffffffffefcfff7b93ff3fddf",
  "fffb9fffff7ff3ff3ffbbffffeec7fffecdg21/b9fffffffffeb89fffffffffbb3ffeffffffff7g162/7g1",
  "1/9fbfffff6fff7fbfff9fffff9f3fff4f2fffffffff6f6fffffffff4f6g15/1g11/bfffff7fffffff6fff",
  "8f6fffcfffff5f7fffff26ffffffffeffeffffffffbfafffff67f67f36f63ffffbafffff3f37f3efaeffef",
  "fefeff6ef6bf2g20/3ffffffbg10/66f66ff2fefff6ffffa7f7fffbg11/efffeeffffffffefcfffaaafdfb",
  "efcdfffddafaafa8fafcacffacfefeeccffeeccg18/9g22/affffff8fef8fcffbf8dfffdfffffeg21/efef",
  "ff66fefffeg10/67ee6f76eeefefff6ffeffff66fe7g20/7g14/7fffff7ff7ffefefffffffff7f7g18/6eg",
  "11/efff66c5g18/5ff7f7efeeg12/d56f6eg14/5ff7ddfffffffffecdfffff7ff66e7ffffff6ff7f57f77f",
  "76fa6ffffffff6ff6ffffffffdffb8fffa384ffffff5fff99dfa2a64fa6cacffb9f7ffff7ffffff5faag17",
  "/799ffffffdfff997g11/4fef8fffffb0g18/6ff6g11/bffffffffdfbffc5fffff9fb3ff1g13/6effffeff",
  "ccf22g14/5ff7ffffffffbfeafbfffff2ff72f6bf7fffdfffff7f77f72f3fffffffff7g23/dg19/6ffffff",
  "fff6g11/2fag27/dfeg21/6g13/eeefffffffeffeeeffffffdfefdfffe6c47fffd45fffddffffff5ff6dfc",
  "ffeefefeeeg10/7g14/5ff7dfffffffdfeeddfffffeffe6ee7ffffffff7ff7ffff7g12/7ff7f7g14/77f5g",
  "11/dff77f7ffffffdg10/dffffff7f77g26/dffffdg12/dg11/df77ffff3g25/bfff7fbg15/3fbfff3g43/",
  "bg39/7fffefeeefffffff6ff6e6g18/5f76f47fffffdg11/cfffeg13/5ff7g14/5ff7f5ffffffffeeedfff",
  "ff67f6fe64f7fefcffff47ff7f73g14/6feg15/a885fffdfffff998ffffa6ff2efeffa8ffff6ccfff6ceg3",
  "0/dfffdbbffffafffffbffff8f7fffbafff7ddg144/aff6g11/6e7g14/bfd9ffffff5fff99cf2ffaffffff",
  "cffe8fffffffff67d4g30/bffff92ffff26f76a6ff6f8f4ffff05ff7f5ffeg21/9febfffff3ff7ff7f51ff",
  "f9f8ff3be4fe7d6ffffffffe7d4fffff60ff3g14/9ff395ffffffbfeb9f3ffff76fe3f69fff9f4ff3bf5ff",
  "7d5g33/3d1g10/d9fff3f3fffbffffffdfffffd5fff7ddg33/bdbfffff3fffff3g17/7ff6eg11/6f6fffff",
  "fdfefdfff66d6dffedeffffffcfeff6fff6f6ffffff6f77d6ff6fd6dfeeg14/7ffff7ffffffffefff7ffff",
  "6g12/dfffff5fffd7ffaeg11/6g16/aaffff36g10/66ffff22ffffbbffffe6fffffeffff26g17/bg28/6g1",
  "1/77ff2fa6efffffff7fffefffffffffbbbfff2fffffb7ffffffbfffffff2f22ebefaaaf6ff6efff66ef2f",
  "2g15/bffbbg13/affffbg12/efffbb7f77g17/efeg14/eee4g10/bffffba2fffee6ffffffff7ff5ffeeeff",
  "ffag17/bb1ffffffffeaa9fffffbff7fafff7ffffffbb0fffffdg144/"]

/-- Packed bitset 86 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask86 : Nat := sunMask% [
  "g24/9ffbdg21/eg17/eeddffeeffbffbg26/9febf9g12/9fffbfdfffffdg463/afffffbf9fffffdfffffff",
  "ffbfbfffffefffaf9fffefdfffffffdg53/dg157/eeeg21/efcg11/dg21/bfffffeedffffeg24/bfffffff",
  "ffef8g231/eg11/efffffffffdg17/dg25/efffffffffdg14/eg11/effffffffbg29/bffffbfffefffffef",
  "effffffbg22/bffffffbg14/eg20/bg16/eg14/bebfffbeffffffffbfaefa9feffadffedffffedeg54/bff",
  "fbfdffffddfffdfffffeg21/efeffffefefffeg18/eeg14/eg97/eg52/eg18/dg11/dfffffffffeeeg22/e",
  "g23/bafffbbaeg14/aaaefffffbfffbbg15/bg19/bg81/bfffffffffbfbfff9g13/efffffefffdfbg15/dg",
  "22/affffffbfffffdg67/eg90/eeg10/eefffffffdffffffffecdg33/eg26/dfffdfffffffdffeg12/eg19",
  "7/bg15/bfbg47/bg46/eg11/efeg21/eg70/eeg10/eg14/effffffbg14/efeg15/acdg17/affffeffffacg",
  "10/efeg30/dfffdffffffafffffbg11/effffddg159/eg18/ddg27/ecfffffffffeffcg35/dfffffffffee",
  "g12/cfffffdffeg23/eg41/eg41/eg11/eg167/eeg11/effffffffdfffdffffedefffedg29/deffeffedff",
  "eg28/effffffffeg12/dfffffdfffdg148/eeg23/bg33/ebafffffffffefffbg17/bffbbg60/eg16/ecg16",
  "/aeffffeg60/bffffag11/bcg150/"]

/-- Packed bitset 87 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask87 : Nat := sunMask% [
  "g15/7g11/bg13/7g11/7fff7f7g11/dfff6f7fff3g37/3g456/bg33/9fffffffbfffffbfffbf7g15/effff",
  "fffeg35/6g11/afffcf7g158/eg24/cfffff9g11/bg23/cg29/bg11/9g187/7g11/bg17/9fffff9fffffdg",
  "11/eg29/1g17/7g11/ag20/7ffffffffeg11/bg16/7bffffbffffff3ff7f3ffffffeffffffffeffbg22/3g",
  "17/7ffffffag33/eg16/aag11/ddfffafffffffbfffaefffffcffffefdg52/8g41/effffeg18/ef7ff7ffe",
  "fffff6ffffffff6g23/7g72/efffffdg25/eg35/5ff7dg22/6ffffffff7ff7ffffffff7g26/bffffffbg16",
  "/bb7fffffbffffff7ffff7fffffffffbg18/bg13/7g15/bfffffb3g18/eg14/bg20/dff3g26/dff7g14/5f",
  "f7g11/afffffff3fff6f7g18/eg11/7g53/eg11/eg29/dg47/effeefffffffdfffdffffecdffffffdfffdd",
  "ffffff5ff7dg22/7g14/5ff7dg11/dg10/7g11/7g20/7ff7f7g17/dg72/dg63/bfffffbg17/bg91/effeff",
  "ffffffeffeeg24/7ffffffdg15/eg13/dff7g14/5ff7fdfffffffffefffffff7fffff7efffeffffff7ffff",
  "ff3g14/eg17/ag20/7ff3ffeg47/dfffffbg17/7g155/eff7g11/6e7g30/cg11/effeeg10/7f7g30/bffff",
  "f2ffffbeff6f7ffffcf7ffffbg52/dfafffff7fffdg19/eg33/bfffffffeg11/7g45/d9g10/ddfffbfffff",
  "bg13/5fff7g35/bdffffff7fffff7g21/eg11/eg32/eg17/effff7fffff7g36/7ffff7g27/eg11/6g17/eg",
  "23/7g17/efffff7g62/7ff6g23/bg26/3ffffbeffaefefffeffff7ffbg20/bg14/ag44/eg17/efdg17/7g1",
  "7/5fffefffffeg19/7g186/"]

/-- Packed bitset 88 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask88 : Nat := sunMask% [
  "g15/7g11/bffffeffffffff7ffffffffeff7g10/bfffefddffe6f7fff3g29/bf9fffff3g10/9ffffff7fff",
  "fdg465/bfff7g13/afbg15/efeg43/6g15/df7g157/eeg24/dffffbg28/bbffffefcffffecg23/bfffffff",
  "ffeb8g10/bg176/7g11/9fbg21/bg17/6f6g45/7fffffff7fffbg19/eeffffffffeffeffffffffbg23/bff",
  "fffbffffbg11/effeefeg23/bg17/eeffeg13/ag182/eefeg14/efeeffffffefeg11/e7feg60/7g37/6eg2",
  "0/dfffffffeg17/7eg14/dfffdg21/7fffffffff7ff7g35/bffffbbg16/bbbffffffbffffff7g13/bg19/b",
  "g11/bb7g15/bg25/eg23/dffffeffffffbfbfff9g13/6fffffeffcff3g38/3ff7ff6g12/7f7ff72f7fffff",
  "ffff7g67/bg27/dfeg21/7g13/eeg24/dfffeefeg24/effeeg16/7g18/dfffffffffeedffffffefffffeff",
  "fffffff7ff7ffff7g12/7ff7g16/7g48/7g26/dg31/77g30/bfff7g17/bfbg47/bg39/7fffeffeffffffff",
  "eff6eeg23/eg39/7g14/dg13/eeg10/7ffeffffeffffffefff7ffbg14/6g17/ag23/bffeg14/eg32/dffff",
  "fbg17/7g155/eg15/e7g30/efeffeffffffefffefffffffffefd6g36/6ffffe6fffffffffdf7ffffefffff",
  "7ffeg21/bg23/affffeg14/eff5fffff6g30/bfefffbfffffeffff6g12/7ffff5g33/bfbg15/bfbfffbg12",
  "/ddfff7g35/bdbfffff3fffff3g17/7ff6eg11/efeffffffdfffdfff6ffeg12/efeg17/7fd6ff7fd6fffeg",
  "28/efff7ffff6g22/dg145/7fe6g24/bfff2g27/efafaf6fffefff66efff3g15/bfffbg13/affffbg16/bb",
  "ff77g19/eg14/effeg17/7g20/efeg24/1g20/7g14/bg150/"]

/-- Packed bitset 89 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask89 : Nat := sunMask% [
  "g12/7ff7g11/bfffff6g16/eff7fff7f7ffffffefeedcffe6f7g30/dffb9f6ffff2g12/6ff7f4g470/bf9g",
  "15/bfbfffffefffffffffefdg59/dg159/6eeg23/cfff7g26/3ffbffffffed7g28/9g11/dg12/7g11/7g22",
  "8/6g17/5g17/7g17/eg14/effffffffeffeffffffffbg10/eg18/bffffbeffeffeffefefffeffbg22/bfff",
  "fffbg14/effeg51/bg15/bfffffbfdbg10/dg59/bffffffdg10/eg23/effff7feg14/67ef6f77efffffffe",
  "fffffff67g23/7g26/eg45/efff77d5g26/eg14/5g21/7ddg17/7ff66eg10/7f5g162/6ff7g11/bg22/b3f",
  "f5g13/6effffefffdfb3g14/5ff7g11/afffffff2ff76f6g18/eg11/7g43/6fffffffff6g11/6g29/dg38/",
  "eefffffffeffeefffffffdfffdg37/effeg11/7g14/5ff7dg10/eg11/6eg10/7g23/7g16/77g44/7ff7g26",
  "/dg63/bfff7fbg15/3fbfff3g87/effeefffffff7ff6e6g60/7ff7g14/7ff7f7fffffffffeeffffff7ff6f",
  "e6eg17/bg14/6feg15/ag23/7g13/cfffeg32/dg10/ag12/7ffffag150/eff7g11/6f7g30/ef6fffffffff",
  "effeefffffffff67f5g36/6ffffeef76f6ffffff7ffff4g39/bg14/bffbffffffdg22/bg26/bfffbg177/6",
  "eg11/6f6g14/7ff6g12/effff7g12/6ffff6ff6ff7g36/7ffff6g26/eeg11/6g16/bafffffeg16/36g11/6",
  "fffffefffff7g17/bg44/2fe6eg11/efffffffffbfbg31/efaaafeff6ffffe7ffafbg18/bbg13/effffbg3",
  "9/efeg15/ee4g16/e7fffeefffffffff7ff5ffeefffffeg29/eefffffffff7g14/cg150/"]

/-- Packed bitset 90 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask90 : Nat := sunMask% [
  "g33/effffffffefff7fefff7fdfffdfffffffeffefcfffeg14/8ffbfcg12/9ffabfefff1bdfffdfffffffc",
  "ffbb8g150/bff7g20/9ffffbfffffdffffffdg14/7ffdg32/bg25/dfff7fdfff7ffdff7fdg22/eg33/efef",
  "ffe6fffffeeg10/6g23/7dg10/7ffffffdg27/ee3g27/7b9g15/dbbfffffefffefdfffcf5g21/cag24/eff",
  "fffffff7e7fffcag10/76g11/67g29/5ffff66fffcf4ffffecg15/46g10/eg19/efffff5fffcecfffe67ff",
  "ff6g10/6eeg21/dfefff7ffdg10/bffffe6fff9effffbeffff5e5ffffffdg14/bffbffff9g23/ddff6efff",
  "f6efbg297/eg11/eg13/bg21/efffffffbfffefffffefffffefffffffbfffffffffefffffffbfffffffffe",
  "g11/efffffeg14/bfffbg19/bfbbfffffbbg11/dd9fbbfd9fbfdbdfbbffffffdg61/dffffdffffffefffef",
  "ffffffeffffeg10/eefff7eeg14/676feff77effffffef67ffff67g14/efeffefff77g10/7ffffff7fffff",
  "ffef67g29/7ffffffffbffbeaff62feffdfffefffefaf62efffffffefefffefefdffff7ffff6ffaffffffe",
  "fcffeffffdg17/dffff6cefff6ffef42fag150/ef6fffffffffeff67effffffdffbbaff66dcffdfffffffd",
  "fcf133fdff75bffffffff4efdffefffdf5fffffffffefeefedff75dfffffffff7fffffff9ff56fcff777fd",
  "f9fbg24/eg28/0dffffffdfbf7fffffffff7f5dffffffeffffeffffffcfag19/afffff0g15/affeg10/7g4",
  "1/5g11/5g22/7g17/7g11/7ffffff9ffff7ffffff7ffff73g22/7g10/dfffff77fdg14/7fffffffffdg19/",
  "77ffffffffdffffdg12/dff7ffffffffdf57ffffffffdf5fffffffffbf7f3g23/bbff6fbdffffffbfff3df",
  "f3fbfffbf7bg30/efaffbbfff39g12/efff7g25/bfeeag10/77g15/26ffffdfffbfff3f9ffeafffffffffa",
  "bg14/9ff7ffffffffbffefafff3g20/df5fdefffeffdff23fffffffaffeffffffffeffffeg11/efffag13/",
  "dfffffffff7g13/cfffeff8ff6f8g24/dff3fffffffbg12/effffag298/bg28/bg14/bffbff9fffdffffff",
  "fffdfffdfffffdg11/df9bffbffbbfffffffbfffbfffffffdfdfdfffffffdf9bbg153/6e7g10/6feg14/66",
  "feg12/efe77g21/6fffffeefeffffffeffefeg18/efffffef6g23/eg29/ag23/bg23/4g11/eg35/7g15/ef",
  "eeg20/dfdg21/cfcffdcffeffcfeedfefefdfffcfffffcffcffffffefdefcfffffdg12/efffddfffffffff",
  "eg48/ddg10/9g11/dfffffffff5fddffdffdff7g11/dffdg15/bbffffff9ff5fffff7ffffffbb9g22/7fff",
  "ffff9g17/8fff0f9fff2g11/dfffff5fffffff8g17/9fff1g17/0fdfffffeg17/"]

/-- Packed bitset 91 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask91 : Nat := sunMask% [
  "g54/dg35/8ffffcg12/9fffbfeffffbdfffdfffffffdffffcg350/efffffffeg10/eg24/dg17/dg28/ebg2",
  "8/b9g23/efffefdfffffdg21/dag24/eg10/eg70/cg23/dg41/eg24/eeg21/dfeg27/bfffffbefffffeg22",
  "/bfffffffdg23/dfffeefffffeg397/bg66/bfbbfffffbbg19/9fbfdbdfbbg68/dffffdg10/eg12/eg10/e",
  "fffffeeg18/effffeg14/eg15/effffeg30/efeg43/effffffeffdg31/dg12/effffffffdffeffffdg17/d",
  "fffffceg177/efefffffffffbfffffedcffdg15/dfffdbfffffffffefdffefffdfdfffffffffeffefedg22",
  "/9g12/dg28/eg53/dffffffeg11/eg223/dg33/dg29/dg17/dg35/bfffbg29/bdg23/bg30/effffbbffffb",
  "g12/eg119/bffffafffbg25/efffffffffaffffffffag16/eg15/ag37/cfffeff8ffff8g24/dffbfffffff",
  "bg17/eg298/bg28/bg20/bg37/9bffbffbffffffffbfffbfffffffffdfdg166/eg11/eg17/eg49/eg30/ef",
  "ffffeg103/dg63/effeg50/efffffeffeg10/eg15/effeg35/eg49/dg35/dfffffdg33/bbffffff9ffdg12",
  "/bfdg150/"]

/-- Packed bitset 92 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask92 : Nat := sunMask% [
  "g33/eg35/efdfffeg35/ag179/7g53/7g61/dfff7fdfffffffff7fdg22/eg33/efefffeefffffeeg10/eg2",
  "4/dg46/e3g28/bbg15/dbbfffffeg11/5g47/efffffffff7f7fffeag154/eeeg23/eg17/bffffeeffffeff",
  "ffbeffff5f5ffffffdg22/bg24/dffefffff6eg584/efffeg23/effff7eg15/efffeff77fffffffefe7fff",
  "f67g23/77g10/7ffffff7fffffffff6g30/7g16/77ffffdfffefffffeg11/efffffeg68/7g152/efeg12/7",
  "7fffffffdffbffff66g12/dfdf9bbg15/6efdffefffdf7g15/dff75dfffffffff7fffffffdff56fdff7f7f",
  "ff9g55/0fffffffdfff7fffffffff7f5fffffffeg39/0g29/7g41/7g11/5g22/7g17/7g11/7g11/7g11/7g",
  "23/7g10/dfffff77g74/dff7g34/7f3g23/bfff7fbfffffffbfff7dffbfbfffff7g41/7dg12/eg31/eeeg1",
  "0/77g15/26ffffdfffbfff3f9fffafffffffffag15/9ff7g17/3g20/df5g12/2ffffffffag32/ag13/dg23",
  "/dffffff9g29/dg327/bg28/bg14/bffbffdg13/dfffdfffffdg17/bffbbg11/bfffffffffdg11/9bg154/",
  "6e7g10/6g16/66g14/efeg23/6fffffeg33/eg31/eg29/ag47/6g47/7g15/efeeg20/dfdg21/cfcffdeffe",
  "ffefeeffefefdfffcfffffeg33/efffddg70/dg11/dfffffffff5fddffdfffff7g38/dff7fffff7fffffff",
  "fdg22/7fffffff9g17/8fff0f9fffag17/dfffffffag17/bfff7g17/0fdg23/"]

/-- Packed bitset 93 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask93 : Nat := sunMask% [
  "g42/efff7fffffffdg16/dg36/9fffffefff5bg12/effffdg310/eg33/efefffe6ffffffeg10/6g23/7dg4",
  "5/ee3g28/b9g15/dbbfffffeg11/dg47/efffffffff7f7ffffag154/6eeg23/efff7ffdg10/bffffeefffb",
  "effffbffffffedg29/9g23/ddffeffffffeg355/bg41/bg42/bfffbg28/bbg11/ddbfbbff9fbfdbffbbg73",
  "/dg10/eg23/effff7eg15/efffeff77g15/67g23/77g17/7fffffffef6g43/efff77ffffdg11/eeeffffff",
  "fffefffffffdg29/dg17/dffff6cg10/6g167/77g10/bffff76ddg10/dfdf9bbfdff75bfffffffffefdffe",
  "fffdg17/dff7g19/9ff56fdff7f7fffffbg85/eg69/7g41/5g34/7g17/7g18/dffff7ffffff7ffff77g22/",
  "7g10/dfffff77g47/7g26/dg37/7f3g23/bfff7fbdffffffbfff7fffbfbfffff7bg36/bfff3bg12/efff7g",
  "25/bfeeg11/77g25/bfff3fbfffbg10/bg14/bff7g17/3g22/7g12/23fffffffag32/ag13/dfffffffff7g",
  "13/dfffeg32/dg10/bg12/eg303/bg28/bg14/bffbffffffdg53/bfffffffffdfdg11/bg153/6e7g10/6g1",
  "6/76g16/eg23/6ffffffeg32/eg31/eg29/bg23/bg71/7g15/efeeg50/effeffefeeg10/eg39/eg64/dg35",
  "/dffdg44/dff5fffff7ffffffffdg150/"]

/-- Packed bitset 94 in the quad geo8r09pos x certificate. -/
noncomputable def certificateQuadGeo8R09PosXMask94 : Nat := sunMask% [
  "g58/dg12/dg23/dg22/7bffffdg12/dg310/eg39/effffffeeg10/6g24/dg46/e3g46/bbfffffeg11/5g21",
  "/deg24/eg10/eg17/7g11/7g30/5fffffffffcfefffffcg15/7g31/efffff5fffefeffff77ffff7g11/eeg",
  "21/dfeg17/bfffffffff9fffffbeffffff7g21/bfffffffdg23/dfffeefffffeg325/bg71/bg190/eg23/e",
  "ffff7eg23/7g15/67g23/77g17/7fffffffff67g47/7ffffdg36/7g16/dg30/7fffff7fffff7g152/eg14/",
  "77fffffffdffbbffff6g12/dfdf9bbfffff7bfffffffffefdffefffdf7fffffffffeffeffdff75g18/9ff5",
  "7fdff777g59/0dffffffdfff7g11/5dffffffeg11/dg21/efffff0g29/7g41/7g11/5g40/7g23/7ffffff7",
  "ffff7g23/7g10/dffffff7g26/dg29/dg17/dg11/df5g21/bfff3g23/bfffffbfffffffbfff3fffbfbffff",
  "f7g31/efffffbfff7g13/eg32/eg11/77g25/bfff3fbfffbg37/bffffbfff3g22/7g12/2ffffffffeg32/a",
  "g13/dg23/dfffeff9ffff9g24/dg10/bg316/bg28/bg14/bffbffbg23/dg11/df9bffbffbffffffffbfffb",
  "fffffffdfdfdg166/e7g10/6g17/6g56/effeg20/eg109/7g63/effeg20/dfdg27/cfffffcffedfefffdff",
  "fcffffffffdffffffffdeg35/eg60/dg11/dg11/ddffdffdff7g38/dff7fffff7ffffffffdg22/7fffffff",
  "dg17/8fff0fdg21/dfffffffag17/bfff7g17/0fdg23/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R09PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R09PosXMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R09PosXMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R09PosXMask3
private noncomputable def m3 : Nat := certificateQuadGeo8R09PosXMask4
private noncomputable def m4 : Nat := certificateQuadGeo8R09PosXMask5
private noncomputable def m5 : Nat := certificateQuadGeo8R09PosXMask6
private noncomputable def m6 : Nat := certificateQuadGeo8R09PosXMask7
private noncomputable def m7 : Nat := certificateQuadGeo8R09PosXMask8
private noncomputable def m8 : Nat := certificateQuadGeo8R09PosXMask9
private noncomputable def m9 : Nat := certificateQuadGeo8R09PosXMask10
private noncomputable def m10 : Nat := certificateQuadGeo8R09PosXMask11
private noncomputable def m11 : Nat := certificateQuadGeo8R09PosXMask12
private noncomputable def m12 : Nat := certificateQuadGeo8R09PosXMask13
private noncomputable def m13 : Nat := certificateQuadGeo8R09PosXMask14
private noncomputable def m14 : Nat := certificateQuadGeo8R09PosXMask15
private noncomputable def m15 : Nat := certificateQuadGeo8R09PosXMask16
private noncomputable def m16 : Nat := certificateQuadGeo8R09PosXMask17
private noncomputable def m17 : Nat := certificateQuadGeo8R09PosXMask18
private noncomputable def m18 : Nat := certificateQuadGeo8R09PosXMask19
private noncomputable def m19 : Nat := certificateQuadGeo8R09PosXMask20
private noncomputable def m20 : Nat := certificateQuadGeo8R09PosXMask21
private noncomputable def m21 : Nat := certificateQuadGeo8R09PosXMask22
private noncomputable def m22 : Nat := certificateQuadGeo8R09PosXMask23
private noncomputable def m22c0 : Nat := certificateQuadGeo8R09PosXMask24
private noncomputable def m22c450 : Nat := certificateQuadGeo8R09PosXMask25
private noncomputable def m23 : Nat := certificateQuadGeo8R09PosXMask26
private noncomputable def m23c0 : Nat := certificateQuadGeo8R09PosXMask27
private noncomputable def m24 : Nat := certificateQuadGeo8R09PosXMask28
private noncomputable def m25 : Nat := certificateQuadGeo8R09PosXMask29
private noncomputable def m26 : Nat := certificateQuadGeo8R09PosXMask30
private noncomputable def m27 : Nat := certificateQuadGeo8R09PosXMask31
private noncomputable def m28 : Nat := certificateQuadGeo8R09PosXMask32
private noncomputable def m29 : Nat := certificateQuadGeo8R09PosXMask33
private noncomputable def m30 : Nat := certificateQuadGeo8R09PosXMask34
private noncomputable def m31 : Nat := certificateQuadGeo8R09PosXMask35
private noncomputable def m32 : Nat := certificateQuadGeo8R09PosXMask36
private noncomputable def m33 : Nat := certificateQuadGeo8R09PosXMask37
private noncomputable def m34 : Nat := certificateQuadGeo8R09PosXMask38
private noncomputable def m35 : Nat := certificateQuadGeo8R09PosXMask39
private noncomputable def m36 : Nat := certificateQuadGeo8R09PosXMask40
private noncomputable def m37 : Nat := certificateQuadGeo8R09PosXMask41
private noncomputable def m38 : Nat := certificateQuadGeo8R09PosXMask42
private noncomputable def m39 : Nat := certificateQuadGeo8R09PosXMask43
private noncomputable def m40 : Nat := certificateQuadGeo8R09PosXMask44
private noncomputable def m41 : Nat := certificateQuadGeo8R09PosXMask45
private noncomputable def m42 : Nat := certificateQuadGeo8R09PosXMask46
private noncomputable def m43 : Nat := certificateQuadGeo8R09PosXMask47
private noncomputable def m43c0 : Nat := certificateQuadGeo8R09PosXMask48
private noncomputable def m43c450 : Nat := certificateQuadGeo8R09PosXMask49
private noncomputable def m44 : Nat := certificateQuadGeo8R09PosXMask50
private noncomputable def m44c0 : Nat := certificateQuadGeo8R09PosXMask51
private noncomputable def m45 : Nat := certificateQuadGeo8R09PosXMask52
private noncomputable def m46 : Nat := certificateQuadGeo8R09PosXMask53
private noncomputable def m47 : Nat := certificateQuadGeo8R09PosXMask54
private noncomputable def m48 : Nat := certificateQuadGeo8R09PosXMask55
private noncomputable def m49 : Nat := certificateQuadGeo8R09PosXMask56
private noncomputable def m49c0 : Nat := certificateQuadGeo8R09PosXMask57
private noncomputable def m50 : Nat := certificateQuadGeo8R09PosXMask58
private noncomputable def m51 : Nat := certificateQuadGeo8R09PosXMask59
private noncomputable def m52 : Nat := certificateQuadGeo8R09PosXMask60
private noncomputable def m53 : Nat := certificateQuadGeo8R09PosXMask61
private noncomputable def m54 : Nat := certificateQuadGeo8R09PosXMask62
private noncomputable def m55 : Nat := certificateQuadGeo8R09PosXMask63
private noncomputable def m56 : Nat := certificateQuadGeo8R09PosXMask64
private noncomputable def m57 : Nat := certificateQuadGeo8R09PosXMask65
private noncomputable def m58 : Nat := certificateQuadGeo8R09PosXMask66
private noncomputable def m59 : Nat := certificateQuadGeo8R09PosXMask67
private noncomputable def m59c0 : Nat := certificateQuadGeo8R09PosXMask68
private noncomputable def m60 : Nat := certificateQuadGeo8R09PosXMask69
private noncomputable def m61 : Nat := certificateQuadGeo8R09PosXMask70
private noncomputable def m62 : Nat := certificateQuadGeo8R09PosXMask71
private noncomputable def m63 : Nat := certificateQuadGeo8R09PosXMask72
private noncomputable def m64 : Nat := certificateQuadGeo8R09PosXMask73
private noncomputable def m64c0 : Nat := certificateQuadGeo8R09PosXMask74
private noncomputable def m65 : Nat := certificateQuadGeo8R09PosXMask75
private noncomputable def m66 : Nat := certificateQuadGeo8R09PosXMask76
private noncomputable def m67 : Nat := certificateQuadGeo8R09PosXMask77
private noncomputable def m68 : Nat := certificateQuadGeo8R09PosXMask78
private noncomputable def m69 : Nat := certificateQuadGeo8R09PosXMask79
private noncomputable def m70 : Nat := certificateQuadGeo8R09PosXMask80
private noncomputable def m71 : Nat := certificateQuadGeo8R09PosXMask81
private noncomputable def m72 : Nat := certificateQuadGeo8R09PosXMask82
private noncomputable def m73 : Nat := certificateQuadGeo8R09PosXMask83
private noncomputable def m74 : Nat := certificateQuadGeo8R09PosXMask84
private noncomputable def m75 : Nat := certificateQuadGeo8R09PosXMask85
private noncomputable def m76 : Nat := certificateQuadGeo8R09PosXMask86
private noncomputable def m77 : Nat := certificateQuadGeo8R09PosXMask87
private noncomputable def m78 : Nat := certificateQuadGeo8R09PosXMask88
private noncomputable def m79 : Nat := certificateQuadGeo8R09PosXMask89
private noncomputable def m80 : Nat := certificateQuadGeo8R09PosXMask90
private noncomputable def m81 : Nat := certificateQuadGeo8R09PosXMask91
private noncomputable def m82 : Nat := certificateQuadGeo8R09PosXMask92
private noncomputable def m83 : Nat := certificateQuadGeo8R09PosXMask93
private noncomputable def m84 : Nat := certificateQuadGeo8R09PosXMask94

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [100653, 34395, 53383, 26689, 69659, 93969, 149, 94318, 66902, 233547, 27266, 27060, 124464,
    161391, 161799, 104048, 157810, 27263, 42540, 10230, 26925, 37654, 45775, 300210, 285, 68232,
    49240, 107780, 64038, 27300, 38887, 94327, 128537, 27788, 79008, 199422, 70001, 499, 10473,
    27105, 100752, 163747, 260749, 147204, 48203, 303788, 357729, 79314, 28450, 210869, 37766,
    293187, 79230, 100962, 37859, 115574, 53636, 249556, 303769, 79378, 220378, 37740, 11481,
    196106, 101085, 70513, 147420, 180223, 37809, 303795, 70107, 125703, 104417, 53806, 49358,
    260807, 302495, 229272, 39489, 115728, 43772, 123186, 101624, 163790, 129880, 222010, 39157,
    974, 42974, 301782, 11723, 289940, 39433, 10779, 1264, 229068, 280388, 45305, 114875, 53673,
    266658, 37889, 103196, 95468, 49644, 11106, 220339, 80179, 103202, 868, 11794, 39340, 53809,
    103173, 28095, 217556, 80284, 34988, 160746, 208717, 222498, 938, 220753, 49151, 28050,
    111857, 112203, 108304, 95081, 270397, 229282, 402481, 294020, 1817, 66980, 12079, 49650,
    180315, 28467, 39134, 71518, 12334, 61734, 185753, 161371, 94686, 27597, 97335, 63681, 11495,
    72786, 28703, 269913, 28130, 268140, 158372, 112280, 79631, 11828, 198628, 260897, 258414,
    268251, 210952, 368545, 80613, 150853, 48919, 129918, 377863, 11037, 115747, 286170, 170692,
    45467, 303926, 13645, 300379, 226563, 2659, 72914, 177958, 30891, 54154, 147263, 13432, 97355,
    222042, 112579, 288084, 142847, 199811, 210969, 136968, 229376, 3864, 46799, 97433, 103568,
    379415, 261144, 346536, 330276, 71725, 179449, 82015, 72950, 55651, 46365, 36315, 243759,
    294491, 55691, 223620, 35657, 72042, 304051, 169784, 242290, 97641, 303974, 304124, 96183,
    200024, 63743, 112936, 54773, 304191, 268112, 247117, 36188, 211660, 266949, 277908, 221481,
    255630, 285693, 127429, 116246, 243986, 2796, 360449, 17760, 186913, 81360, 2914, 229469,
    12453, 302605, 95845, 255713, 188444, 346190, 253973, 35637, 73025, 304268, 28994, 107374,
    40747, 17821, 301825, 304067, 80851, 55700, 54968, 123688, 107381, 14276, 269693, 116787,
    304101, 130537, 286674, 217820, 169977, 220517, 72282, 136779, 40801, 299274, 304724, 117776,
    343703, 140856, 152617, 237152, 15686, 47164, 153612, 102358, 166070, 42990, 96144, 96213,
    136656, 176859, 81257, 108009, 198212, 43994, 54344, 197392, 247986, 82063, 52976, 304239,
    35610, 240964, 221392, 136494, 242339, 142284, 96597, 130517, 137029, 304088, 116454, 140636,
    317831, 40188, 14398, 15058, 101971, 378834, 262340, 117609, 261615, 362118, 304768, 73498,
    304469, 3112, 241359, 137282, 118076, 278007, 374443, 36537, 170868, 239896, 304812, 273165,
    16940, 55123, 64197, 400136, 291607, 243931, 105678, 221216, 17044, 51037, 53146, 304876,
    304889, 140873, 67544, 169285, 131112, 30213, 83704, 212371, 144182, 252910, 304543, 140929,
    3515, 152814, 319527, 178360, 85194, 322635, 271595, 416295, 303221, 62419, 110308, 117871,
    205781, 144405, 304623, 144452, 252940, 97101, 56201, 54707, 233812, 67327, 55496, 223459,
    84127, 305007, 382990, 30525, 250585, 3586, 29245, 200719, 85546, 304645, 273663, 348763,
    308920, 45431, 82827, 81755, 116183, 29543, 310177, 304677, 97505, 223579, 300604, 402526,
    304710, 243814, 179461, 228243, 304409, 268628, 102019, 15121, 4114, 304426, 243344, 304326,
    55718, 304438, 16654, 211977, 83438, 198699, 84702, 3151, 97940, 139469, 139107, 97978,
    218024, 56368, 304492, 159280, 294580, 255934, 243881, 278170, 41005, 243897, 29991]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [185992, 68716, 132012, 170884, 140452, 250385, 206021, 139495, 4624, 4655, 167171, 244106,
    4664, 149077, 304518, 143496, 136871, 181095, 179578, 304573, 102224, 50245, 259080, 178171,
    65689, 117127, 117167, 83914, 181152, 97047, 199952, 252952, 72656, 327291, 98339, 170566,
    113505, 51195, 153559, 72680, 74026, 302563, 131469, 56233, 383026, 103481, 267225, 140577,
    153077, 170613, 200787, 357336, 397521, 131709, 147697, 107424, 97848, 65366, 304757, 147716,
    55739, 291366, 15191, 300464, 301919, 319473, 140406, 74456, 4179, 170854, 73544, 243910,
    65165, 31287, 151713, 30025, 31451, 38402, 229740, 83681, 190223, 304904, 3487, 309208, 36701,
    317732, 67596, 131533, 305071, 421505, 85897, 262429, 295114, 408445, 305077, 387572, 287016,
    190655, 305113, 305126, 310516, 181849, 305142, 196714, 150147, 196759, 273931, 305157,
    305174, 293043, 44396, 190860, 367424, 86238, 197796, 237236, 213062, 420489, 194486, 259098,
    300806, 319607, 369506, 428321, 242489, 237480, 213283, 110457, 218729, 305306, 365650,
    244644, 256253, 282961, 428347, 230439, 69491, 428072, 408724, 86635, 305417, 234095, 295624,
    234100, 305433, 400162, 256331, 420625, 379531, 425085, 182277, 426050, 171773, 305461,
    305477, 310674, 19450, 367484, 213568, 137967, 202215, 19635, 305564, 331963, 295830, 191278,
    428366, 305644, 369156, 393464, 150193, 227069, 305684, 305701, 305743, 223946, 141334,
    223979, 19905, 305744, 288813, 211237, 87296, 148251, 292962, 182613, 325163, 305801, 63866,
    244992, 139680, 312370, 408829, 305845, 374212, 350525, 202618, 311752, 230769, 313459, 57680,
    359946, 327780, 220633, 305944, 263490, 399764, 118955, 188113, 332281, 305984, 159610, 74685,
    306037, 364184, 110635, 283339, 44424, 338328, 224398, 318117, 306048, 330832, 187217, 355828,
    306124, 74870, 235823, 397940, 280952, 74992, 408910, 412087, 153921, 384567, 306176, 224653,
    416455, 316324, 214357, 224695, 306224, 191712, 88215, 110687, 327931, 306297, 245312, 320940,
    306307, 20962, 335262, 187878, 75307, 75353, 32710, 191922, 269166, 32736, 177088, 296569,
    7483, 119633, 367715, 395232, 58314, 367740, 306403, 183347, 176396, 385586, 270305, 183426,
    306453, 374945, 306470, 327972, 287142, 202817, 358488, 258862, 210135, 108622, 58574, 44465,
    306518, 347073, 319745, 177149, 306549, 306560, 172959, 126667, 419500, 154678, 306582,
    306601, 99122, 119882, 423739, 210200, 196961, 257155, 99199, 33162, 154866, 259902, 203257,
    306656, 222117, 316776, 75782, 7957, 306720, 306740, 426820, 192445, 159942, 306762, 306771,
    215036, 356772, 426478, 235181, 89646, 173407, 199061, 215142, 360754, 313994, 363259, 364822,
    306931, 328536, 306965, 184055, 238041, 306984, 108188, 299755, 394413, 376746, 120634,
    243039, 238173, 297164, 430162, 245908, 264395, 280876, 307100, 194912, 90597, 367925, 8858,
    410359, 423784, 194933, 418999, 339870, 307158, 192867, 219460, 155767, 203576, 168091,
    238517, 427188, 179996, 307280, 334120, 375559, 314270, 307318, 307334, 394923, 9170, 307375,
    203741, 207643, 108656, 297407, 234507, 307398, 168804, 215895, 307439, 368037, 276530,
    307464, 396568, 24055, 102869, 297536, 47734, 307519, 418049, 178722, 307580, 321576, 346165,
    393361, 232404, 208426, 340751, 91361, 395442, 276674, 60530, 315920, 307702, 361580, 397288,
    316530, 234584, 68123, 307772, 68129, 307823, 307827, 91604, 42086, 417514, 307857, 246475,
    216353, 102904, 100077, 257742, 278743, 307909, 42133, 141426, 302833, 77646, 174761, 156771,
    293393, 121879, 324589, 238617, 254243, 431394, 388749, 148422, 421870, 308003, 60757, 204409,
    69317]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (2, 1, 1) (0, 1, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [308160, 390167, 298172, 400055, 52178, 60867, 146590, 253858, 146622, 375639, 78339, 25517,
    366640, 308271, 308309, 61050, 298285, 409598, 291298, 66174, 25628, 308329, 308342, 277389,
    277432, 308422, 351540, 289886, 100305, 138565, 239223, 343012, 308611, 356645, 353579,
    122562, 395678, 242726, 139784, 427701, 93315, 330782, 354374, 48067, 403182, 343048, 308668,
    407809, 277643, 334216, 135866, 93503, 390184, 100451, 404004, 350238, 34208, 233382, 34233,
    423459, 146952, 422523, 61434, 128446, 252698, 363757, 308736, 106879, 372152, 356683, 379406,
    359544, 249458, 122877, 234986, 136020, 314829, 37459, 378712, 236037, 208065, 308810, 185719,
    271297, 136165, 26561, 229022]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (2, 1, 1) (0, 1, 1)
  c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (2, 1, 1) (0, 1, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat :=
  [49204, 3, 35, 93951, 114800, 10003, 93932, 105, 81, 311023, 34382, 103100, 260663, 188, 9954,
    34518, 10036, 150257, 252741, 269869, 43589, 193316, 412, 69870, 70214, 78798, 94127, 125509,
    78861, 27138, 64144, 205386, 69957, 49228, 161218, 49288, 772, 312118, 486, 291323, 189514,
    94062, 198487, 195795, 205495, 124537, 235276, 34656, 70172, 287347, 189111, 293816, 106965,
    26740, 94957, 664, 70375, 94763, 79849, 12102, 458, 104298, 303816, 10736, 287375, 311066,
    69803, 94175, 303752, 43645, 12152, 12010, 70267, 108735, 150899, 364380, 53844, 30709, 28368,
    300274, 151050, 71914, 34419, 179935, 80095, 196015, 189304, 282178, 35950, 42640, 28336,
    196131, 79941, 95256, 38120, 39654, 260851, 28446, 43035, 67381, 218221, 384884, 270911,
    200215, 14051, 210991, 242166, 67019, 195300, 236605, 41100, 39504, 161411, 43915, 53829,
    12301, 64789, 125632, 310441, 95622, 36002, 43922, 158100, 1652, 28258, 158296, 28569, 1319,
    44105, 64395, 344032, 322557, 271515, 108389, 49174, 228341, 201625, 13944, 38018, 408606,
    117980, 201135, 163950, 200277, 128821, 167304, 143773, 84429, 31114, 16471, 280812, 131679,
    168616, 84517, 189770, 365455, 97794, 84580, 233744, 188348, 226680, 84666, 97932, 195874,
    280829, 311157, 164616, 41045, 16879, 281048, 15304, 140435, 343860, 310494, 105590, 31349,
    105620, 301939, 310508, 63378, 197501, 73859, 64228, 167226, 220430, 200567, 98104, 291688,
    344170, 218411, 44324, 167602, 138824, 143650, 140571, 228067, 294413, 5116, 287262, 153037,
    74647, 224340, 274829, 429579, 311338, 228637, 311359, 316356, 296505, 420715, 21187, 415837,
    425841, 214860, 311377, 332887, 370071, 155951, 155960, 395425, 343753, 411963, 317401,
    207659, 353378, 174588, 24354, 232485, 69597]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [16, 78948, 310419, 43623, 111563, 46045, 222246, 38795, 227, 338032, 64490, 157986, 94274,
    129739, 310732, 101005, 108810, 95242, 35997, 158252, 95150, 179351, 13689, 261181, 29665,
    82145, 223594, 15258, 51012, 85101, 97153, 340064, 189941, 315064, 419474]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [16, 78948, 26654, 310419, 100633, 48478, 10303, 104284, 300268, 64490, 338032, 126932, 51012,
    633, 303832, 150950, 279585, 95150, 310868, 189294, 327164, 71773, 261181, 68445, 29665,
    82145, 44217, 128851, 65450, 85101, 311685, 340064, 315064, 384613, 245385, 121622, 401639,
    9879]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [16, 280292, 27179, 46045, 43623, 100632, 104284, 64490, 157986, 338032, 79003, 150503, 51012,
    189941, 129739, 303041, 108810, 158252, 70857, 179351, 327164, 261181, 82145, 15258, 73892,
    73924, 346554, 85101, 132708, 340064, 315064, 384613, 419474, 22355, 184276, 121622]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [52530, 78948, 34400, 78942, 100633, 222246, 217585, 111537, 126932, 287317, 115453, 199457,
    178919, 150950, 150529, 48502, 310419, 310732, 101005, 1262, 95150, 189560, 104823, 52939,
    189294, 104844, 68445, 29665, 82145, 44217, 46907, 65450, 51012, 311685, 340064, 189941,
    315064, 66638, 282166, 214427, 215115, 240050, 367210, 121620, 9879, 60744]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 43, 285602, 52530, 93951, 26654, 93932, 66783, 37543, 44732, 10036, 94135, 10383, 150257,
    78803, 34518, 48478, 94339, 27164, 123060, 293756, 235277, 205386, 69367, 63140, 46038,
    303752, 45185, 412, 70214, 52613, 27138, 68244, 100697, 94081, 458, 236312, 66384, 293783,
    26939, 303832, 355270, 150442, 35306, 114849, 79301, 272360, 10601, 157964, 12102, 94048,
    287355, 300179, 308859, 248843, 205495, 287448, 300268, 198476, 43709, 151050, 179935, 53829,
    53846, 12301, 95106, 279585, 101588, 150899, 68525, 40548, 44554, 34849, 52883, 61722, 2294,
    261352, 272305, 80095, 39504, 79718, 290991, 129992, 95622, 43744, 124517, 123217, 79806,
    64395, 13508, 240487, 12363, 143039, 38018, 67019, 128916, 136331, 68481, 115778, 12209,
    150786, 161421, 80510, 43923, 1786, 5304, 311090, 1741, 95438, 28446, 2322, 180771, 209004,
    243617, 112945, 97422, 104801, 163088, 346708, 4010, 241312, 128851, 71914, 31114, 31143,
    127444, 211943, 170810, 83354, 279914, 127872, 84678, 223006, 126186, 3196, 55063, 66573,
    170899, 187190, 346552, 85392, 335694, 272042, 95321, 112496, 28372, 71010, 2338, 64824,
    109675, 112632, 71119, 180451, 1953, 312060, 43035, 108391, 299369, 67387, 95732, 50454,
    69463, 288166, 71773, 311540, 101761, 408606, 169249, 72991, 400913, 236756, 83075, 300442,
    84517, 143860, 14424, 29959, 102047, 117635, 107419, 124728, 143309, 211956, 282669, 16673,
    279383, 223411, 46219, 188480, 281048, 309087, 67222, 285755, 137388, 105604, 31349, 301939,
    252793, 304830, 300531, 5482, 158777, 288328, 273168, 170956, 151823, 85696, 63392, 159427,
    304346, 144125, 411336, 144154, 153336, 273201, 30254, 167584, 139121, 255953, 139166, 132708,
    39819, 110336, 181168, 143650, 311685, 62539, 16197, 355344, 5251, 313151, 17753, 355386,
    98455, 368323, 290938, 177510, 423090, 195480, 389574, 132932, 351133, 397563, 18505, 118293,
    190949, 253783, 258540, 368604, 105861, 309349, 258567, 282935, 379483, 374136, 331814,
    221641, 113890, 335880, 247876, 372461, 255345, 113992, 305404, 295610, 133443, 395709,
    309501, 145409, 202045, 191123, 202154, 177625, 383668, 218900, 428148, 285056, 312724,
    274792, 43387, 351765, 423230, 296240, 303395, 219191, 309766, 309786, 384613, 309818, 231127,
    259910, 7998, 317481, 427864, 173236, 324078, 106424, 376697, 427493, 357631, 215115, 330575,
    309910, 349432, 309968, 245890, 23252, 8799, 422340, 366243, 76887, 334093, 368828, 343753,
    59909, 370148, 375848, 189060, 195138, 257692, 99983, 9838, 9879, 77474]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [49204, 114800, 100633, 78942, 188, 43589, 105, 129139, 103100, 94127, 81, 78948, 291323, 49288,
    772, 49228, 78798, 161218, 27179, 126932, 10303, 94858, 124537, 27124, 34419, 79003, 104298,
    107105, 79849, 193316, 64490, 69803, 94957, 150950, 338032, 35950, 12152, 129971, 42640,
    125632, 196131, 243713, 261181, 46907, 30499, 310419, 1361, 282178, 260851, 252755, 152134,
    271515, 81859, 103611, 114995, 228341, 82870, 346734, 13944, 14051, 131604, 304307, 280812,
    162122, 97794, 5390, 131937, 310490, 164303, 41100, 167226, 200567, 138824, 393428, 31847,
    259292, 107565, 51265, 332814, 411963, 353378, 24354, 401639]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [100633, 114800, 112236, 34490, 220091, 63112, 242098, 217471, 26994, 27226, 10271, 104191,
    293743, 157875, 42674, 259172, 199486, 68219, 64490, 126932, 287209, 136376, 299007, 69903,
    27179, 222487, 104244, 125498, 34419, 147111, 53653, 94858, 368869, 211520, 293999, 115415,
    45843, 310417, 178919, 79003, 10894, 115486, 44029, 1262, 11689, 235289, 129464, 170687,
    282430, 80746, 34459, 35997, 49613, 80224, 96134, 42745, 130132, 35527, 236590, 40090, 48556,
    346060, 34684, 12187, 44593, 158206, 49568, 42640, 68497, 71091, 52867, 70560, 161337, 28569,
    95554, 158424, 260851, 35264, 254469, 116045, 3788, 378818, 80756, 201584, 12404, 143055,
    142884, 299352, 200967, 314983, 180356, 71703, 82870, 346734, 96358, 82030, 189728, 211842,
    82944, 82175, 236623, 96683, 304307, 128886, 229673, 312972, 294323, 97794, 243866, 50815,
    259264, 310764, 107519, 162272, 351947, 310494, 180716, 73763, 164303, 371591, 322216, 195331,
    3430, 132305, 131187, 105213, 117308, 152960, 259292, 138887, 389764, 111441, 144673, 148055,
    410827, 380042, 368422, 32218, 428904, 19611, 427284, 159680, 176895, 306211, 176292, 222138,
    196363, 428475, 155297, 168763, 369097, 297376, 297667]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [100633, 114800, 112236, 81, 280292, 105, 217471, 188, 49288, 161218, 26994, 129139, 79003,
    94228, 10271, 178919, 103100, 157875, 78948, 69803, 136376, 291327, 68219, 34620, 199486,
    125498, 69903, 39285, 187496, 68980, 49228, 34419, 100734, 27179, 94858, 196131, 28301,
    124537, 64490, 53653, 158140, 211520, 95088, 104298, 36002, 42745, 293999, 10894, 66478,
    12187, 128630, 35950, 49613, 71091, 28258, 11532, 260851, 35264, 80476, 354398, 130132,
    189676, 282430, 80746, 28816, 97495, 13944, 261181, 280812, 72350, 131763, 131937, 41100,
    338032, 293949, 1361, 42640, 125632, 52867, 150892, 79941, 161337, 188393, 125788, 28569,
    254469, 116045, 378818, 12658, 253728, 314970, 201584, 143055, 299352, 200967, 114995, 168890,
    243713, 35546, 82030, 189728, 242166, 131604, 96683, 304307, 15035, 294766, 162122, 153139,
    170259, 73383, 56309, 243866, 74412, 346060, 152460, 259268, 110162, 351947, 310490, 105620,
    164303, 64220, 371591, 167226, 195331, 248641, 200567, 3430, 138824, 65759, 152960, 259292,
    287258, 389764, 113618, 98479, 144673, 355418, 337713, 139629, 274079, 133193, 133308, 341500,
    262803, 106109, 380042, 368422, 32218, 222138, 332814, 278602, 59956]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [100633, 157742, 112236, 34400, 105, 81, 124492, 78942, 94454, 27124, 49288, 220091, 161218,
    78948, 103100, 94127, 293743, 43589, 310419, 772, 49228, 10303, 178919, 299007, 126932, 42674,
    260760, 196131, 63706, 124537, 68980, 115415, 109254, 94957, 266427, 368869, 107105, 129971,
    199753, 205839, 211520, 111537, 287209, 104298, 49568, 1262, 150950, 36002, 170685, 40090,
    193316, 147111, 42640, 71091, 79949, 96134, 11532, 260851, 1238, 150529, 130132, 269991,
    253728, 243715, 61902, 270911, 170259, 97794, 5390, 131921, 167226, 34684, 129962, 128630,
    49886, 3703, 12152, 125632, 261048, 68497, 310441, 35997, 61813, 151035, 158424, 44105,
    252755, 392634, 169843, 80756, 12404, 139376, 271515, 114995, 180356, 228341, 82870, 346734,
    96358, 82030, 13944, 294496, 226613, 96683, 304307, 212204, 280812, 229673, 46907, 181648,
    312972, 316153, 48548, 243867, 294346, 72457, 74471, 310494, 180732, 105620, 117011, 41100,
    371591, 200567, 161023, 311671, 129374, 138887, 432530, 56596, 144962, 148055, 310778, 423162,
    19404, 62566, 32218, 426068, 159680, 260342, 377662, 392359, 8952, 369097, 297667, 329088,
    365045]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [49204, 3, 93951, 114800, 100632, 93932, 105, 26654, 81, 34382, 103100, 311023, 129139, 150245,
    10036, 280292, 34518, 188, 43589, 78798, 48478, 78861, 10379, 293783, 412, 49288, 10331,
    27179, 70214, 125120, 49228, 185738, 125509, 94072, 160760, 312131, 80476, 161218, 79003,
    205495, 291327, 124537, 49314, 300268, 53681, 187496, 26740, 27450, 64490, 205386, 53475,
    94858, 338032, 12002, 45275, 94048, 157964, 287355, 94957, 664, 150899, 287367, 107872, 458,
    168392, 79603, 12102, 34419, 303752, 64144, 104298, 12301, 125632, 69803, 44554, 179935, 633,
    308885, 303816, 12194, 282178, 53846, 158252, 52867, 150892, 95150, 36002, 79941, 11697, 5306,
    151050, 243713, 13944, 261181, 270911, 14051, 71914, 272042, 136331, 189304, 35950, 95106,
    290991, 42640, 129992, 28372, 95622, 300278, 158100, 28569, 260851, 71119, 104801, 344032,
    152134, 185892, 81859, 67381, 189728, 29665, 384884, 35585, 128821, 128851, 72350, 41100,
    346803, 12209, 35027, 1361, 52858, 125788, 158140, 123217, 44105, 28446, 150503, 310868,
    108389, 209468, 189294, 228341, 168890, 95732, 68616, 71773, 35546, 218221, 71299, 408606,
    242166, 195300, 272900, 105383, 83075, 16471, 270126, 325778, 153139, 170810, 143339, 84666,
    131937, 97932, 280829, 152460, 41045, 310490, 16948, 105620, 304828, 164303, 137432, 188520,
    159416, 200538, 346552, 29041, 167226, 200567, 44324, 370721, 85101, 138824, 117093, 85206,
    98240, 31718, 294948, 144368, 65260, 123823, 331421, 132641, 320732, 217907, 201409, 139166,
    65759, 132708, 41294, 181170, 143650, 140571, 228071, 287262, 355344, 51265, 186754, 74647,
    287087, 429579, 368477, 228637, 346899, 316356, 384613, 420715, 346926, 417927, 415837, 88560,
    224807, 340494, 358540, 214860, 51493, 260142, 347145, 22355, 22646, 409078, 317401, 276401,
    311558, 195146, 246267, 307482, 225443, 387492, 60589, 24354, 121622, 363381, 401639]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [35, 16, 9954, 150257, 34656, 69870, 157737, 43623, 772, 104284, 108734, 100734, 10736, 189514,
    195795, 189111, 368866, 12152, 70267, 48163, 303041, 28178, 198571, 105829, 94175, 129739,
    28336, 364380, 169611, 344104, 38018, 229444, 169249, 279314, 67019, 15304, 220430, 218411,
    393428, 340064, 107565, 311359, 355087, 370071, 395425, 411963, 204331]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [150257, 301759, 66783, 157737, 27164, 37543, 26994, 27138, 123099, 140003, 104284, 178919,
    108734, 100734, 68395, 157875, 277818, 49308, 303830, 266428, 368866, 80510, 198476, 293999,
    29532, 261352, 94081, 109361, 272305, 68477, 80095, 28178, 38018, 229444, 67019, 259292,
    44593, 279585, 43923, 64395, 52939, 344104, 82030, 169249, 72991, 400913, 211929, 131763,
    229076, 43185, 346301, 152960, 194311, 311685, 223476, 274792, 428221, 37125, 352864, 394760,
    375848, 406227, 91675]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [78782, 48163, 301759, 66783, 140003, 27164, 157737, 129710, 34656, 312822, 198324, 123099, 772,
    157875, 68395, 94146, 108734, 100734, 49308, 368866, 70589, 150800, 293999, 94175, 277818,
    109361, 103491, 68477, 30709, 28336, 310441, 28178, 229444, 105829, 129739, 272305, 267649,
    34857, 108810, 49613, 45380, 49932, 176014, 151083, 201625, 36299, 236590, 236605, 211929,
    190030, 131763, 229076, 144031, 316717, 43185, 14482, 220430, 218411, 36745, 259412, 252924,
    346079, 3605, 67628, 377585, 385099, 352864, 416602, 314231, 373168, 321141, 91675]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [43, 78948, 9954, 150257, 269869, 27138, 94127, 34656, 772, 198487, 104284, 189514, 70172,
    195795, 12152, 94763, 261352, 303832, 80510, 279585, 28178, 364380, 67019, 94175, 128630,
    80095, 30709, 28336, 35248, 43035, 179351, 322557, 52939, 344104, 201625, 38018, 82975,
    169249, 236605, 280812, 97794, 233744, 229076, 218411, 393428, 311685, 107565, 311338, 311359,
    377662, 375848, 411963]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [3, 43, 285602, 52530, 93951, 100633, 26654, 105, 93932, 34400, 63129, 81, 150257, 124492,
    10383, 78798, 269869, 220091, 78942, 94135, 78803, 78948, 27124, 52613, 49288, 10303, 34518,
    94127, 303752, 94454, 69367, 161218, 193316, 486, 293756, 235277, 293743, 43589, 94048, 27138,
    49228, 69803, 205469, 236312, 150442, 100697, 310419, 126932, 772, 114849, 355270, 124537,
    222242, 94228, 199457, 196131, 94661, 111537, 298971, 300179, 308859, 205495, 179225, 129971,
    107105, 10736, 94763, 205386, 95088, 287347, 115453, 1262, 63706, 150529, 178919, 94957,
    303832, 104298, 61722, 205839, 104547, 252755, 53608, 53844, 64789, 150950, 35997, 95620,
    96134, 28446, 1238, 12102, 304246, 78861, 109254, 293949, 260920, 150786, 49886, 43915,
    300278, 95150, 199753, 36002, 79949, 35248, 260851, 64395, 2322, 3788, 294048, 170685, 240487,
    12363, 272785, 67019, 44217, 179927, 80095, 39504, 12152, 125632, 279585, 12010, 158100,
    28544, 11532, 44105, 116639, 180348, 69012, 112945, 269991, 253728, 80756, 139376, 104801,
    327144, 81859, 49172, 346734, 4010, 61902, 270911, 82145, 2252, 241312, 201133, 210991,
    167304, 226613, 31114, 212204, 46907, 97794, 188348, 5390, 65450, 50795, 131921, 223006,
    46939, 310494, 301939, 167226, 44324, 129374, 107565, 128630, 28512, 42640, 1524, 310441,
    28258, 5304, 103524, 46717, 282404, 208996, 392634, 67079, 148779, 12404, 1953, 271515,
    108389, 114995, 228341, 201625, 178127, 71795, 312178, 13944, 68445, 29665, 82975, 408606,
    304015, 72991, 96683, 131640, 73258, 280812, 181648, 239689, 239870, 233744, 278146, 196550,
    83354, 316153, 211956, 16677, 211996, 294346, 229076, 181415, 195874, 107477, 212542, 105555,
    5446, 29034, 188488, 31326, 15362, 105604, 105620, 117011, 41100, 117830, 17144, 411336,
    200567, 291688, 161023, 164357, 387361, 5035, 311685, 367117, 123486, 149093, 74090, 138887,
    368323, 111441, 388968, 423090, 181865, 301645, 18344, 369365, 393652, 397563, 311701, 310778,
    221622, 113890, 310952, 255345, 106109, 395709, 295676, 423162, 235803, 363885, 274829,
    198264, 362764, 312451, 57921, 228647, 313637, 309818, 422882, 313875, 260342, 377662, 183864,
    215115, 301101, 330575, 399048, 316483, 245890, 289288, 316632, 353085, 238259, 392359, 23252,
    8952, 360958, 369097, 419692, 297375, 24354, 365045, 9879]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [49204, 10003, 34322, 311023, 48813, 69957, 64144, 69870, 9954, 157742, 34447, 287375, 311066,
    79849, 319325, 10036, 287317, 189560, 255897, 270, 189111, 53829, 282178, 12301, 30709,
    128821, 71914, 108735, 49568, 28336, 95242, 28372, 28421, 206326, 211788, 14051, 236605,
    95602, 279914, 74470, 164616, 278179, 30053, 138824, 103869, 189941, 224340, 388451, 75136,
    296505, 231127, 354072, 240050, 215434, 324372, 334527, 370071]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [157742, 188, 269597, 48478, 123060, 412, 310124, 48813, 46038, 34447, 69957, 37543, 104467,
    272360, 53829, 319325, 43709, 115415, 287209, 161421, 96464, 40090, 153127, 94081, 34684,
    108735, 368869, 282178, 12301, 42606, 130424, 83075, 279914, 68244, 44554, 12122, 49568,
    34849, 129992, 150899, 123217, 151050, 287448, 13415, 200059, 211788, 71914, 229673, 127444,
    317770, 48548, 282669, 55063, 30053, 170897, 273168, 117081, 255953, 85101, 38536, 103869,
    292542, 144962, 258540, 295610, 309501, 426068, 159680, 296503, 231127, 8799, 9838]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [49204, 10003, 188, 311023, 48478, 64144, 69957, 123060, 69870, 272360, 9954, 412, 70172,
    161421, 287367, 79849, 37543, 10036, 94081, 44554, 282178, 12301, 14051, 34419, 108735, 53829,
    30709, 28336, 206326, 128851, 71914, 127444, 107419, 282669, 279914, 281048, 85101, 138824,
    128987, 224340, 224672, 231127, 348118, 8799]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [10003, 157742, 34322, 157744, 269597, 9954, 48478, 123060, 48813, 260267, 46038, 34447, 37543,
    69957, 44627, 26939, 69870, 311029, 293182, 104467, 107168, 129780, 28301, 319325, 115415,
    287317, 95357, 11042, 255899, 40090, 153127, 94081, 34684, 199604, 287375, 29400, 170041,
    34656, 270, 12122, 49576, 282178, 34849, 38120, 13415, 130424, 185795, 243597, 211788, 14994,
    256090, 48548, 312692, 30053, 125959, 38536, 103869, 426558, 362464, 293100, 224340, 299651,
    296503, 354072, 240050, 336338, 9838]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [69647, 108707, 102994, 93951, 100612, 34505, 94135, 63112, 217471, 155, 34490, 78861, 78866,
    124440, 195245, 10232, 26925, 293770, 34684, 26911, 26994, 293743, 124464, 129678, 199448,
    63162, 252749, 69737, 310417, 125498, 34667, 44554, 34612, 115415, 293781, 260733, 68244,
    42523, 285984, 128537, 44580, 107092, 260749, 547, 27105, 140004, 94578, 115489, 293850,
    27650, 293871, 293834, 280753, 53636, 259172, 250110, 27864, 157964, 94941, 300189, 10675,
    186577, 199457, 10915, 293814, 64060, 79251, 27700, 27881, 115453, 115486, 368869, 79736,
    94686, 293904, 115655, 38989, 11794, 94127, 104244, 10894, 70513, 28410, 269913, 61655,
    104486, 80313, 293957, 39067, 180263, 43839, 233598, 1181, 299044, 252755, 70364, 112222,
    11899, 45407, 104505, 46072, 27937, 150971, 198324, 158206, 68535, 236082, 108829, 53976,
    272042, 72783, 12152, 80427, 28261, 272162, 1346, 35053, 70560, 104618, 161811, 44029, 64789,
    68517, 293875, 272420, 70857, 266641, 39557, 39879, 125681, 189264, 293971, 235415, 35397,
    40537, 11689, 101068, 107966, 150869, 11696, 11416, 79657, 260855, 220362, 104384, 217729,
    39504, 112330, 70589, 68477, 64783, 70670, 68497, 35248, 100899, 95321, 12194, 115747, 79646,
    35416, 53806, 28730, 321280, 82901, 2113, 292893, 196533, 80224, 180781, 294147, 208853, 2470,
    130392, 54214, 242011, 142139, 229408, 180476, 14779, 12805, 2700, 294204, 294239, 243646,
    197392, 255897, 13012, 36277, 116313, 82097, 38273, 360449, 67173, 241312, 95845, 72028,
    40673, 254502, 228214, 151556, 239824, 13385, 223320, 117466, 294281, 268487, 97355, 116045,
    292431, 35473, 375424, 64828, 405457, 96192, 254675, 54773, 170143, 222731, 140068, 46279,
    185805, 177325, 29573, 294176, 2651, 310198, 169168, 179437, 294223, 294300, 104879, 2739,
    4010, 294246, 281490, 169681, 209138, 359982, 186913, 337860, 222388, 54166, 71924, 82311,
    253973, 209560, 38329, 335530, 201213, 254978, 261112, 13360, 159156, 116436, 250322, 55760,
    127876, 188349, 126173, 212015, 56368, 55854, 73650, 72535, 179543, 132070, 110344, 105213,
    171119, 212141, 313151, 105313, 13415, 127029, 97388, 294048, 12363, 67079, 322487, 205728,
    81118, 375453, 29502, 299352, 28816, 186375, 97505, 71715, 222862, 294479, 50079, 81360,
    40062, 338082, 270764, 196447, 236623, 211886, 142262, 226843, 140297, 138756, 104952, 236758,
    73240, 131662, 290827, 167147, 299524, 304411, 312972, 389547, 226919, 153230, 243843, 175933,
    176135, 236825, 309009, 65115, 226934, 299540, 74448, 279662, 218026, 82639, 4239, 50875,
    181444, 17998, 272936, 179522, 125932, 136850, 73763, 31360, 150099, 291607, 294847, 273182,
    244106, 319488, 131070, 55254, 51067, 46567, 55966, 3406, 188544, 132171, 143553, 209677,
    137508, 50245, 15705, 40384, 281060, 110302, 65674, 105165, 31714, 179944, 97047, 252940,
    209710, 206799, 153531, 39819, 162372, 117264, 294380, 29189, 63484, 109973, 229095, 141021,
    294415, 159598, 278247, 36856, 72744, 226732, 295011, 108104, 282711, 168974, 143055, 69411,
    142884, 96267, 35527, 180356, 67387, 112436, 361565, 35656, 294083, 139439, 233846, 170760,
    294521, 189350, 109809, 84494, 127083, 168596, 218265, 15058, 284844, 261980, 115056, 294544,
    102047, 239866, 261615, 137160, 290065, 222905, 170810, 102056, 130747, 118018, 167440,
    258513, 258471, 48556, 190378, 222922, 140714, 84658, 181415, 40950, 152489, 294597, 98022,
    140812, 68716, 180676, 252884, 180716, 190167, 291673, 50988, 248039, 115124, 158777, 4512,
    212748, 371591, 41139]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [36567, 46508, 98069, 211130, 105132, 102223, 143496, 132153, 131130, 55974, 30213, 288115,
    209652, 321418, 132289, 132320, 370721, 229796, 320718, 152814, 348530, 261737, 178360,
    201380, 374456, 212401, 294649, 229843, 117167, 40434, 294677, 84031, 337903, 309233, 294355,
    30423, 140992, 123446, 294979, 117308, 382990, 3586, 17685, 105232, 65777, 294748, 40512,
    190567, 38574, 161640, 31977, 237039, 28801, 294496, 226613, 127444, 115049, 226881, 50704,
    107404, 17898, 372244, 4179, 367357, 294799, 273437, 270412, 118115, 3283, 198248, 84935,
    53146, 36596, 186027, 212583, 209259, 110210, 63421, 105109, 295068, 304543, 181095, 131136,
    229761, 313038, 167603, 262166, 105769, 132381, 105149, 346301, 294944, 51120, 209372, 294691,
    267176, 236995, 41294, 5652, 326501, 242477, 86313, 171572, 295338, 288487, 357903, 290326,
    262650, 322888, 182062, 133132, 295356, 133148, 18614, 295397, 341377, 237415, 258567, 237428,
    230250, 18761, 251034, 400977, 374136, 295497, 220890, 322952, 218740, 244629, 391202, 244646,
    19014, 295530, 295539, 295574, 309392, 213346, 6094, 182255, 376180, 221675, 401069, 295632,
    240844, 374711, 335905, 149595, 196256, 295676, 292619, 142489, 415985, 427970, 256383, 19367,
    348971, 317976, 355598, 419387, 319676, 295731, 32218, 171817, 19510, 19525, 334676, 191278,
    270487, 295845, 137983, 310819, 305644, 182474, 390205, 320510, 98705, 182517, 332027, 408514,
    360317, 429716, 240533, 188742, 295957, 207001, 106201, 141306, 352391, 87353, 87397, 271778,
    344845, 296005, 325163, 65942, 213844, 296031, 365815, 67722, 220925, 57577, 191318, 427985,
    230769, 267404, 256602, 296074, 408843, 182749, 87624, 253113, 228499, 274776, 396116, 274792,
    119003, 110635, 20663, 270279, 47390, 263620, 274865, 407121, 396135, 296240, 20767, 296280,
    74825, 166488, 296307, 303399, 161067, 98972, 296421, 128078, 404305, 315343, 153911, 393058,
    153935, 228613, 228637, 393073, 128080, 256718, 369833, 405944, 296486, 88247, 119359, 7221,
    296518, 7342, 258798, 335293, 401314, 321209, 75528, 296634, 296640, 395246, 253370, 47502,
    257014, 372930, 119772, 360683, 347101, 179179, 257091, 207444, 119820, 325108, 421723, 58854,
    400488, 296720, 173067, 347134, 196961, 207513, 318400, 106368, 296794, 89245, 296816, 106413,
    296885, 203286, 296917, 155032, 316449, 359446, 215001, 372472, 391822, 225122, 22483, 203361,
    8185, 8249, 76101, 405351, 420091, 316823, 296998, 406148, 22712, 360754, 297024, 129020,
    421981, 155254, 76278, 403464, 365315, 351271, 297080, 297098, 364833, 238121, 297119, 76435,
    59455, 23028, 297151, 90313, 369502, 413665, 297235, 411892, 215482, 369984, 76622, 416968,
    386536, 404520, 353137, 203442, 334077, 121035, 194951, 370060, 370099, 413588, 370115,
    393243, 358758, 297295, 195052, 336610, 174147, 203643, 337568, 23634, 9151, 297321, 370184,
    9170, 184508, 333073, 297376, 297419, 321255, 301186, 174299, 349646, 178657, 347688, 297475,
    184653, 318771, 60314, 370268, 207736, 211355, 297536, 33695, 346430, 370275, 378369, 297571,
    197184, 193161, 297589, 297609, 417021, 424130, 165464, 204183, 399927, 276664, 162797,
    310849, 169074, 121580, 24322, 91476, 402989, 184880, 248508, 297731, 297757, 68123, 99987,
    297770, 423592, 370344, 220751, 77347, 184929, 204378, 156610, 77451, 9881, 317339, 156625,
    91715, 216352, 297792, 297820, 249275, 77585, 424481, 174737, 249313, 24672, 148409, 121797,
    216417, 297882, 134281, 297894, 185087, 24856, 160183, 392120, 216487, 238594, 297955, 174871,
    301339, 77945, 371025, 374562, 413342, 216577, 336892, 384782, 134583]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (2, -1, -1) (0, 1,
  1) c22c450 = m22c450 := by decide +kernel
private noncomputable def c22c900 : List Nat :=
  [297984, 298010, 298024, 265393, 298038, 299911, 25097, 134727, 317220, 269409, 342776, 246687,
    298099, 249376, 232812, 298128, 388103, 78283, 175049, 335468, 298172, 185219, 399448, 298204,
    204505, 78339, 25517, 25534, 292125, 204558, 277234, 298233, 298246, 258113, 260002, 157113,
    324766, 298271, 78526, 375569, 25694, 403959, 298335, 138442, 319999, 106805, 148512, 298344,
    185442, 66177, 413662, 364302, 265885, 377499, 308487, 298410, 141773, 378689, 265911, 298474,
    205140, 428571, 246967, 175515, 226382, 93669, 429218, 102983, 298815, 26308, 227957, 298824,
    208629, 254638, 142672, 227742, 37440, 26398, 298842, 279191, 337142, 298860, 254308, 353777,
    233529, 208048, 160649, 78735, 298864, 298889]
private theorem eq22c900 : m22c450 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (2, -1, -1) (0,
  1, 1) c22c900 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (2, -1, -1) (0, 1, 1)
  ((c22c0 ++ c22c450) ++ c22c900) = m22 := (fastChain (fastChain eq22c0 eq22c450) eq22c900)
private noncomputable def c23c0 : List Nat :=
  [35, 53383, 100643, 52530, 26654, 37543, 26689, 94062, 10097, 34518, 499, 157790, 78803, 69762,
    27164, 178919, 285, 10091, 26853, 44732, 104191, 43595, 70001, 27788, 109187, 241183, 199420,
    69367, 300220, 94081, 34459, 45185, 123060, 293756, 94327, 27095, 104089, 43709, 100740,
    63140, 94531, 64501, 199486, 28032, 104115, 396004, 79410, 303830, 37859, 128617, 79457,
    61722, 126932, 10669, 198486, 27929, 10601, 27632, 287355, 79473, 222487, 302464, 79718,
    101104, 39462, 27138, 70322, 300268, 272305, 983, 236312, 198476, 217632, 369460, 288020,
    39413, 52728, 53809, 11846, 266574, 290002, 95081, 48271, 300358, 129992, 2294, 287448, 95468,
    64869, 101588, 96134, 49928, 260897, 80058, 299007, 123186, 123244, 151023, 28569, 79806,
    35306, 247957, 108304, 95293, 61749, 368545, 49568, 30721, 61734, 272342, 268130, 269629,
    49882, 101571, 12334, 35987, 49613, 52883, 169230, 115818, 158277, 5304, 163790, 325016,
    197482, 153559, 136331, 294002, 161421, 80510, 299112, 28372, 63681, 123256, 193461, 1786,
    101624, 95554, 95438, 52640, 109675, 240487, 170692, 80746, 299455, 45503, 211842, 188434,
    109543, 300083, 29787, 149000, 36334, 170731, 14245, 209175, 14276, 273368, 179461, 220517,
    151713, 41161, 36686, 40500, 63807, 340803, 35022, 115778, 12209, 71091, 286832, 150979,
    311090, 185753, 36069, 188313, 169843, 46791, 43035, 179390, 221133, 2600, 46335, 330276,
    286959, 45485, 250287, 13834, 71810, 2796, 169249, 14025, 255715, 71908, 240964, 223289,
    13248, 299216, 48366, 208286, 181307, 95932, 13340, 72155, 209609, 29908, 181334, 340961,
    262340, 282669, 279914, 84621, 362068, 233773, 149204, 84678, 109868, 117738, 105032, 162272,
    285753, 180732, 72586, 5482, 341147, 218338, 209286, 288365, 83680, 364408, 3430, 44324,
    375464, 300697, 206723, 143640, 47150, 51195, 181168, 294389, 5116, 16230, 153044, 147595,
    16362, 206193, 97204, 153612, 138887, 34857, 300278, 115912, 71010, 180506, 200026, 29346,
    13508, 116646, 68423, 268126, 38014, 300373, 128774, 81259, 13734, 272727, 13761, 223187,
    13823, 288166, 209110, 236524, 339645, 116707, 200207, 151345, 36315, 167093, 164109, 2973,
    327300, 243787, 149008, 168912, 97641, 54583, 54594, 152225, 163429, 31143, 300442, 177069,
    171143, 110120, 196594, 131759, 362126, 300457, 147697, 143309, 55718, 300118, 300464, 116916,
    300346, 255905, 223006, 4160, 18012, 118076, 41038, 105555, 190151, 186009, 294808, 30068,
    346772, 30112, 170897, 137434, 4641, 236890, 63392, 311461, 209637, 73885, 201320, 48930,
    346552, 85749, 15593, 304346, 309145, 17208, 56027, 132305, 255953, 3515, 244284, 236989,
    116572, 85835, 186733, 163272, 152960, 252974, 117927, 17714, 5251, 248247, 113571, 259777,
    149506, 253783, 258540, 86467, 113890, 18938, 341501, 428347, 372461, 355507, 255086, 6121,
    295624, 376244, 402030, 369666, 222088, 258651, 213550, 397569, 19404, 428148, 402818, 414134,
    191400, 313535, 134043, 134061, 315829, 271146, 312724, 219191, 280952, 368709, 321503,
    407143, 423886, 370847, 291810, 183032, 360750, 154992, 306710, 75782, 419572, 317481, 347936,
    285590, 120225, 155073, 328367, 76121, 249915, 309910, 398574, 367864, 245890, 418952, 388608,
    358608, 342052, 257378, 369974, 405118, 23252, 375017, 366243, 203576, 168089, 301180, 314182,
    114604, 370988, 334120, 99713, 271913, 301219, 351586, 232418, 297667, 225583, 432884, 99983,
    232514, 315628, 103975, 220729, 315424, 9838, 315455, 390256, 391970, 415530, 387927, 91846,
    299811, 91918, 47863]
private theorem eq23c0 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, -1, -1) (0, 1, 1)
  c23c0 = m23c0 := by decide +kernel
private noncomputable def c23c450 : List Nat :=
  [241973, 353517, 60774, 371834, 366617, 52176, 219990, 319001, 375639, 122306, 314594, 301459,
    301487, 126832, 334555, 265700, 233022, 157188, 301519, 34092, 233382, 247028, 252698, 100477,
    399579, 277774, 122985, 317289, 78737, 136165, 26540, 334238, 229014, 168363]
private theorem eq23c450 : m23c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, -1, -1) (0, 1,
  1) c23c450 = m23 := by decide +kernel
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, -1, -1) (0, 1, 1)
  (c23c0 ++ c23c450) = m23 := (fastChain eq23c0 eq23c450)
private noncomputable def c24 : List Nat :=
  [66783, 34400, 93969, 93932, 124417, 103011, 284596, 301759, 27276, 37654, 42674, 150257, 94318,
    38845, 397, 46038, 157875, 64038, 27300, 161391, 269597, 64490, 205386, 303788, 48478, 163747,
    211434, 94339, 303752, 150333, 11740, 293999, 147111, 287209, 303795, 222010, 42745, 100962,
    229272, 95446, 150786, 136291, 129464, 150410, 868, 26939, 95088, 161400, 210778, 95501,
    28095, 80361, 11662, 69903, 53653, 198452, 196130, 161337, 123217, 222498, 142847, 113052,
    185833, 161932, 94858, 112496, 53829, 95106, 101085, 49636, 293893, 28703, 103389, 104769,
    130304, 282430, 200083, 178127, 236590, 130537, 217717, 162105, 243814, 346060, 131112,
    302673, 62539, 367117, 62083, 12187, 28050, 71518, 1262, 125703, 11037, 210952, 48899, 45391,
    66980, 61813, 151050, 158424, 95692, 116080, 96213, 304191, 104801, 193673, 45467, 266960,
    82030, 233659, 139091, 223311, 277966, 116454, 54977, 300630, 397521, 304710, 304307, 72282,
    241245, 107424, 211956, 55739, 16673, 194172, 73498, 262076, 293268, 255934, 16890, 46219,
    334476, 309087, 351947, 16940, 164303, 255815, 17044, 170956, 385085, 200555, 144182, 98118,
    312997, 167234, 85392, 113513, 311685, 136925, 228071, 200719, 85546, 334914, 17753, 262294,
    309251, 170613, 190949, 259098, 274068, 145023, 282935, 413441, 86936, 137967, 371136, 311752,
    118955, 361296, 427284, 397940, 164851, 254146, 306284, 259910, 120302, 313968, 349432,
    418929, 155862, 433544, 422390, 102904, 121855, 156771, 69317, 168225, 252602, 284454, 160525,
    302128, 239186, 135966]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [69606, 160675, 34401, 195208, 79176, 63594, 103009, 38773, 79093, 10389, 69673, 46038, 38845,
    64491, 64155, 42674, 397, 37654, 142076, 42541, 48513, 63602, 100734, 293173, 164, 287209,
    94561, 10563, 308, 157860, 157875, 161400, 53653, 248829, 222004, 26752, 286008, 79392,
    101088, 95023, 95547, 69903, 299071, 129902, 161337, 39649, 139954, 217717, 70892, 64754,
    80554, 45233, 150817, 45391, 226557, 293893, 220752, 130304, 303668, 200087, 193673, 113078,
    139091, 335587, 273006, 302328, 95600, 83354, 43172, 286985, 170350, 113169, 337609, 250675,
    132050, 267189, 85554, 260920, 45216, 79704, 12230, 95501, 95106, 80631, 196130, 115768,
    44090, 188393, 70980, 281645, 151036, 103389, 53902, 1800, 11924, 127502, 148982, 200783,
    12610, 46151, 2433, 54809, 169860, 45313, 299427, 303141, 55651, 177406, 101855, 67429, 72048,
    176056, 30980, 124973, 299498, 46871, 181322, 159207, 163187, 85631, 236811, 104983, 244309,
    302173, 250351, 16673, 3164, 293268, 73560, 164635, 334476, 43220, 16940, 190179, 126019,
    198382, 51180, 16160, 18133, 105821, 116589, 200690, 136925, 367117, 16271, 30574, 206857,
    262294, 259098, 274068, 244594, 413441, 410842, 290410, 407054, 133981, 361296, 306037,
    355756, 341620, 354026, 164851, 254146, 296448, 311329, 424344, 315396, 120336, 120465,
    243028, 367887, 337757, 155862, 248144, 420921, 279497, 357322, 385901, 412957, 66097, 168225,
    122333, 350249, 371366]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [69606, 114800, 66783, 93969, 48806, 34401, 160675, 195208, 43603, 93932, 49277, 38773, 301759,
    38845, 61554, 27276, 64490, 79093, 157875, 142076, 39237, 37603, 157860, 78843, 27263, 79433,
    164, 27072, 100734, 48513, 150410, 68219, 303752, 100960, 161400, 150333, 136291, 69903,
    94858, 290991, 220752, 302313, 48478, 53653, 79683, 299071, 63709, 39649, 113052, 142818,
    112496, 80554, 95106, 29279, 70541, 48899, 161337, 293893, 125788, 96213, 12680, 193673,
    185833, 217717, 243814, 181322, 346060, 73560, 337609, 334476, 98368, 150800, 79704, 53829,
    80630, 70966, 49644, 196130, 115760, 188393, 70980, 151036, 1800, 142125, 95692, 200783,
    46151, 104801, 261144, 248882, 178127, 82030, 299427, 177406, 40106, 223311, 299498, 300630,
    304710, 46871, 152246, 302320, 159207, 302345, 102075, 153212, 211956, 250351, 194182, 73498,
    293268, 113169, 236833, 16780, 16787, 351947, 16940, 359352, 170956, 116589, 62539, 362197,
    206857, 201536, 262294, 259098, 274068, 282935, 244594, 410842, 374701, 290410, 424318,
    341620, 254144, 159775, 120962, 155862, 356377, 91778, 66097, 400055, 350249, 63040, 93704]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [69606, 160675, 34400, 100633, 34420, 79176, 284596, 38773, 268024, 93932, 10395, 42674, 161327,
    46038, 64155, 69673, 27266, 285629, 64491, 37654, 397, 42541, 48513, 142076, 220089, 94215,
    150257, 303752, 193316, 303795, 10563, 287209, 48478, 124417, 94339, 301584, 210778, 199753,
    101088, 94643, 868, 150430, 27745, 310711, 299071, 150950, 107982, 293949, 260920, 160790,
    1262, 80554, 80361, 95023, 61813, 115829, 222004, 130304, 200087, 72859, 178127, 186688,
    229468, 113078, 161932, 291580, 335587, 217717, 243814, 302173, 40845, 334476, 62312, 51180,
    85392, 31881, 367117, 150786, 125703, 11037, 45391, 115768, 70980, 281645, 103385, 12610,
    188426, 104801, 81964, 178789, 163602, 223620, 72048, 176056, 30980, 143103, 149152, 223311,
    299498, 300630, 304307, 261940, 72308, 190353, 85631, 131782, 107424, 83354, 211956, 16673,
    286985, 262076, 162197, 4280, 16780, 16787, 43220, 137357, 197661, 322018, 255815, 84110,
    302673, 311685, 85554, 177575, 190949, 145023, 413441, 234095, 361296, 426068, 341620, 427284,
    296448, 424344, 306284, 22446, 302810, 296965, 231873, 220698, 313968, 349432, 418929, 353271,
    99885, 248144, 365045, 185034, 391990, 121855, 385901, 49066, 168225, 122333, 60976, 314793]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [43, 69606, 53383, 298906, 52544, 160675, 195208, 69618, 66776, 38773, 26654, 208502, 63594,
    79101, 233548, 266335, 94164, 45719, 10097, 94245, 205395, 26689, 239547, 69875, 37654, 10389,
    107000, 64491, 27788, 106984, 142076, 126932, 205426, 69836, 69367, 42541, 100740, 164,
    198486, 10563, 104115, 128523, 226477, 48513, 303830, 34655, 43649, 27929, 157908, 308, 27138,
    286008, 70184, 637, 115521, 53536, 147245, 64543, 271363, 39462, 94234, 43595, 79392, 222487,
    53809, 188163, 298982, 248829, 123244, 160717, 80078, 48271, 26752, 129738, 64010, 35438,
    165980, 247956, 52728, 299959, 43709, 123060, 61749, 44593, 28505, 163889, 39649, 52640,
    95468, 64752, 368545, 34884, 12334, 35987, 150442, 199552, 285652, 242274, 299007, 293949,
    45216, 150728, 299071, 49568, 95245, 162038, 95023, 193461, 11505, 267674, 95547, 70342,
    80043, 39413, 266967, 13993, 272776, 127779, 261250, 31208, 117738, 17022, 84157, 31908,
    260920, 115778, 108762, 161421, 48598, 95106, 95218, 63280, 30725, 35123, 286832, 49928,
    123256, 169590, 299078, 226557, 293893, 71010, 115829, 158924, 158938, 40549, 53902, 43967,
    200783, 3788, 2413, 223151, 29379, 205920, 303668, 188426, 123556, 43035, 179356, 84382,
    30864, 28944, 312186, 201661, 221162, 14885, 50496, 229468, 240964, 40690, 299216, 303177,
    167352, 36334, 14245, 335587, 372239, 72219, 290181, 123703, 278079, 243826, 273019, 36465,
    137122, 104983, 244309, 170350, 152434, 118076, 310468, 31269, 190402, 68457, 72586, 267067,
    64219, 198382, 131395, 195440, 118172, 233977, 17709, 54743, 273663, 322829, 206193, 142818,
    71516, 80631, 158082, 261048, 150849, 101571, 129992, 11042, 129902, 115768, 44090, 28126,
    115818, 150979, 158277, 70980, 115912, 281645, 151036, 105258, 103389, 299129, 80156, 142125,
    188269, 299331, 2433, 12680, 116671, 170692, 81072, 206266, 180562, 13645, 226764, 250271,
    187082, 96323, 71820, 339645, 200207, 151345, 325267, 177406, 200271, 136684, 14140, 83033,
    82354, 312848, 163559, 50574, 355370, 48366, 73057, 124973, 181307, 13340, 71471, 299498,
    272900, 116826, 163429, 147653, 302328, 159207, 299257, 159227, 262340, 137139, 236811, 83172,
    299274, 73367, 83354, 105467, 189819, 74423, 181378, 97954, 170849, 223437, 73560, 164635,
    344126, 305030, 294825, 250675, 30112, 105600, 181681, 228429, 113505, 161629, 267189, 63807,
    85434, 14696, 200690, 367117, 206174, 138863, 16230, 16271, 17714, 30574, 5251, 206857,
    248247, 262294, 407015, 341501, 322997, 428347, 372461, 201857, 389121, 247360, 302014,
    407054, 376244, 202618, 189403, 32448, 400439, 323340, 383827, 237840, 355756, 214249, 20780,
    20790, 354026, 296443, 214291, 254146, 296448, 424344, 154246, 376534, 114338, 253648, 7420,
    275174, 275186, 326455, 7517, 371436, 173201, 75782, 419572, 299674, 89579, 76121, 155160,
    245768, 299722, 347318, 429629, 398574, 90035, 428082, 215380, 249145, 128250, 257329, 23096,
    353095, 173844, 210263, 76740, 357061, 399194, 314367, 9766, 315628, 357322, 285236, 121911,
    412957, 47863, 353517, 66097, 316002, 400055, 315500, 252463, 258081, 386266, 336979, 168225,
    252479, 160401, 266111, 351742, 45139, 285410, 141972, 371366]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [100643, 26665, 52530, 48806, 34420, 94062, 34401, 27164, 38845, 79176, 37543, 78782, 27263,
    94327, 79410, 79473, 157786, 293756, 100734, 53653, 61554, 78803, 150281, 123184, 37586, 397,
    69903, 70001, 2294, 288020, 80058, 241183, 45185, 104089, 161400, 272305, 37859, 136331,
    101088, 61730, 198476, 205582, 94897, 217717, 201536, 310731, 150817, 49613, 71091, 169230,
    42592, 148982, 29787, 31143, 131759, 362126, 84621, 105555, 62312, 132050, 5482, 51180,
    143640, 136925, 413441, 355507, 6121, 120225, 428114, 319001]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [26581, 26665, 74, 52530, 34420, 38845, 79176, 108736, 27164, 78782, 34401, 380, 94319, 37586,
    37644, 94327, 69903, 150281, 79410, 48884, 169408, 100734, 49283, 53653, 161400, 127376,
    115584, 61554, 1543, 123184, 78942, 27263, 45185, 44563, 157885, 100978, 39536, 36040, 94897,
    321399, 157786, 35022, 128730, 150817, 71091, 101088, 61730, 95534, 369339, 97375, 292295,
    167314, 29787, 389022, 109553, 66520, 243297, 113110, 62312, 132050, 261422, 72653, 51180,
    143640, 96076, 117927, 67333, 292761, 430625, 24905]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [26581, 100643, 74, 26665, 48806, 94319, 38845, 340031, 37543, 69903, 78782, 34401, 37586,
    293756, 100734, 94327, 49277, 61554, 44732, 48884, 49283, 53653, 115584, 123184, 157786,
    150281, 80058, 205582, 27263, 44563, 157885, 161400, 310731, 150817, 71091, 39536, 28714,
    94897, 136925, 37859, 136331, 35022, 2294, 61730, 101624, 42870, 36040, 70229, 292295, 193673,
    13761, 243986, 167314, 29785, 389022, 13248, 243297, 152246, 389139, 239694, 105555, 151713,
    132050, 159414, 143640, 117927, 67333, 201536, 133325, 355507, 6121, 114334, 350249]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [100643, 74, 26665, 52530, 34420, 27164, 34400, 94319, 79176, 108736, 69673, 380, 78782, 279562,
    79410, 293756, 169408, 127376, 37586, 42674, 30700, 123184, 136296, 150281, 70001, 302464,
    129464, 27745, 10091, 397, 61579, 1543, 111849, 2294, 288020, 292295, 217717, 78942, 44563,
    104089, 35018, 199753, 101088, 169230, 272401, 180245, 42592, 70229, 240487, 200087, 253955,
    304683, 168901, 300604, 113051, 29787, 152224, 300630, 113110, 31143, 131709, 84621, 4275,
    105555, 62312, 261422, 117045, 72653, 51180, 413441, 164851, 172338, 120225, 372313, 99885,
    390255, 24905, 314879]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [43, 69606, 53383, 100643, 195208, 34401, 48119, 48806, 26654, 38773, 94062, 26792, 79093,
    233548, 37543, 42581, 10097, 100734, 38845, 157790, 27263, 49277, 27788, 61554, 94234, 78803,
    205426, 286008, 42541, 10091, 37586, 157860, 64155, 142076, 94327, 123060, 104089, 49255,
    44732, 100740, 43709, 107835, 157885, 303830, 43595, 10563, 128617, 69903, 104115, 79433,
    100960, 79473, 198486, 94962, 37859, 10601, 298940, 637, 165970, 26752, 70184, 39233, 369460,
    298944, 222487, 161400, 39462, 42810, 293173, 27929, 161337, 302313, 241183, 53653, 302464,
    49644, 136291, 198476, 44090, 11924, 80058, 160717, 123244, 63709, 61730, 39649, 48257, 53809,
    205582, 79718, 70541, 80043, 80156, 39413, 94897, 142818, 45216, 28505, 35987, 49613, 48899,
    129902, 43967, 330146, 299957, 95468, 70892, 64752, 61749, 44593, 299071, 49568, 12230, 28178,
    196130, 49928, 272342, 193461, 101624, 44104, 35306, 101104, 179390, 2600, 128774, 302328,
    84500, 389139, 116522, 346772, 132050, 341147, 84157, 294389, 51203, 136331, 115778, 12209,
    161411, 80554, 95106, 80631, 158082, 29279, 150817, 71091, 35123, 115768, 1647, 299078,
    158277, 226557, 293893, 281645, 125788, 71010, 95554, 311090, 79806, 28592, 242274, 29346,
    46151, 240487, 116671, 28780, 303668, 188426, 123556, 193673, 43035, 221133, 211787, 13761,
    30864, 159070, 54154, 312186, 299455, 72950, 13083, 188434, 40698, 217693, 209175, 181307,
    72219, 181322, 176100, 299257, 95600, 43172, 286985, 113169, 18012, 176170, 118076, 285753,
    151713, 16940, 267067, 126019, 255949, 311463, 105821, 63807, 116589, 136925, 5116, 16230,
    34857, 286832, 123256, 115818, 188393, 70980, 1786, 151036, 5304, 142125, 95692, 180506,
    148982, 322471, 36069, 200783, 117365, 81022, 45433, 130132, 80746, 193549, 71119, 45313,
    229311, 116216, 226764, 13749, 177332, 250271, 166810, 292399, 299427, 303141, 17760, 151345,
    177406, 29785, 13248, 299216, 14944, 312848, 139091, 303177, 236451, 48366, 36334, 170731,
    149008, 124973, 95932, 244298, 273006, 272900, 116826, 163429, 130623, 158729, 181334, 152246,
    300442, 159207, 137122, 261957, 116875, 131759, 362126, 244309, 300457, 228280, 143309,
    127465, 302173, 279914, 346060, 281688, 300132, 293268, 16787, 73560, 337609, 105555, 36493,
    109868, 222283, 117738, 137339, 105600, 137411, 370716, 170899, 5482, 4618, 159414, 41120,
    236890, 273190, 143640, 38520, 144499, 200690, 117927, 17714, 362197, 206857, 201536, 262294,
    259777, 149506, 259098, 253783, 118371, 56640, 352186, 295373, 274068, 319606, 295509, 407015,
    56861, 431469, 341501, 218783, 188625, 410842, 19106, 255086, 374701, 6121, 290410, 376244,
    189395, 422004, 354996, 191398, 369793, 355756, 362782, 341608, 401194, 214249, 330834,
    371648, 199308, 371987, 280952, 214291, 254144, 296448, 274974, 370847, 291820, 253244,
    154246, 114334, 88424, 376534, 395204, 253648, 371192, 367692, 67853, 264209, 260128, 371436,
    99241, 75782, 317481, 347936, 315396, 155073, 76121, 245768, 215380, 349433, 257329, 243028,
    47572, 371227, 353095, 173844, 405118, 184196, 337757, 412868, 76740, 120962, 367977, 284077,
    379739, 423365, 356377, 289515, 232418, 315628, 68129, 103975, 373263, 91778, 390256, 387927,
    299811, 351389, 66097, 375169, 400055, 319001, 233382, 350249, 337119, 372156, 240956, 371366,
    359685]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [26581, 160675, 66783, 93932, 27164, 43603, 150281, 27276, 109185, 26689, 217632, 37603, 340031,
    79457, 287355, 301759, 78843, 27072, 248600, 2294, 27138, 272305, 28714, 27730, 69367, 299007,
    94858, 101208, 129992, 52640, 115903, 289951, 113052, 310731, 79683, 101571, 185833, 211842,
    179461, 4420, 167507, 48478, 267649, 368545, 112496, 53829, 103510, 70966, 28372, 52883,
    61722, 42870, 64011, 317578, 39340, 12680, 104801, 46335, 123580, 45485, 408409, 178127,
    151325, 130481, 299498, 304710, 31143, 273368, 171143, 186711, 351947, 170868, 73800, 97133,
    161629, 181168, 74102, 201528, 113890, 428347, 341620, 214188, 340135, 419572, 22424, 155862,
    318639, 391970, 415530, 301286, 353517, 69317, 399579]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [26581, 26665, 69618, 160675, 78782, 45719, 220100, 63594, 94245, 103045, 43649, 69875, 26689,
    340031, 49283, 48884, 79163, 150281, 248600, 266335, 308, 27072, 34655, 37603, 199404, 48822,
    412, 94319, 123184, 28714, 289951, 64543, 299007, 70766, 299112, 63280, 301777, 64010, 52640,
    31908, 54743, 199436, 310731, 112496, 70966, 261048, 195344, 129992, 95245, 163889, 40549,
    303711, 317578, 128581, 2413, 12680, 271500, 252771, 13645, 179317, 123580, 107339, 243986,
    166325, 299498, 365422, 205991, 137317, 43220, 4420, 73800, 161629, 74102, 201528, 270457,
    133325, 322997, 428347, 407054, 341620, 214188, 429986, 300980, 354026, 431041, 419572, 23416,
    197128, 314367, 415530, 315471, 353517]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [26581, 157737, 26665, 34329, 66783, 45719, 249, 94245, 303690, 93932, 199404, 27164, 43649,
    27276, 150281, 49283, 78782, 37603, 103045, 340031, 301759, 78843, 266335, 79163, 69875,
    248600, 310, 48822, 27072, 34655, 34638, 27236, 129149, 272305, 123184, 28714, 27730, 289951,
    103100, 64543, 412, 104739, 113052, 298999, 79683, 267649, 70676, 112496, 70966, 195344,
    101571, 95245, 52883, 303711, 11532, 115903, 39340, 211585, 54757, 38014, 29532, 158316,
    252771, 123580, 178127, 158577, 299498, 273390, 365422, 4420, 181003, 73800, 97133, 161629,
    16271, 74102, 201528, 311275, 32587, 429986, 354026]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [298906, 52530, 69618, 160675, 78782, 45719, 27164, 94245, 37654, 63594, 293756, 266335, 48822,
    27276, 48513, 396004, 26689, 69875, 248600, 10389, 109187, 150281, 308, 69367, 34655, 45185,
    126932, 288020, 299007, 129738, 63140, 10669, 272305, 63280, 123184, 2294, 52728, 79392,
    298982, 248829, 299112, 129992, 95245, 169230, 95023, 163889, 188163, 107339, 54743, 310731,
    368545, 101208, 261048, 12334, 52883, 40549, 52640, 37997, 2413, 12680, 325016, 13645, 240964,
    73057, 299498, 335587, 31143, 177069, 340961, 143904, 83354, 116916, 223006, 164635, 198382,
    113505, 161629, 367117, 16271, 311733, 322997, 413441, 428347, 407054, 341620, 219191, 300980,
    354026, 424344, 419572, 120225, 418952, 23165, 210263, 23416, 415530, 91846, 353517, 52176]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [43, 69606, 100643, 26665, 160675, 195208, 34400, 52530, 38773, 26654, 10389, 34420, 103009,
    46038, 10097, 63594, 64491, 26689, 10091, 220089, 79176, 27164, 169408, 69673, 48513, 70001,
    69367, 37654, 397, 142076, 104089, 64155, 199420, 308, 109187, 42674, 45185, 45719, 408046,
    26752, 79473, 198486, 240719, 10563, 268024, 70058, 150257, 293756, 287209, 148673, 79410,
    42541, 126932, 63140, 303795, 10601, 205395, 302464, 94234, 48478, 43595, 100740, 79392,
    129464, 317565, 61722, 94643, 288020, 52728, 107105, 151023, 95023, 222004, 1058, 271397,
    80078, 299007, 64869, 71091, 96134, 2294, 95547, 369460, 125155, 61749, 199753, 39649, 42592,
    259247, 27745, 299071, 35997, 101088, 45391, 169230, 217582, 167352, 293949, 368545, 28505,
    161421, 12334, 107982, 70980, 115829, 40549, 139954, 52640, 222717, 45485, 67429, 400907,
    236638, 84621, 128931, 294389, 31908, 85554, 153065, 150126, 294002, 260920, 115778, 49568,
    95218, 129992, 101085, 11037, 35123, 226557, 28569, 53902, 127502, 130304, 240487, 247117,
    180562, 1939, 200087, 49732, 13628, 72859, 300373, 302518, 2600, 96315, 286959, 253955,
    115970, 71820, 299455, 229468, 113078, 240964, 72048, 137018, 73057, 209175, 299498, 335587,
    372239, 217717, 31143, 123703, 169970, 179461, 177069, 254953, 177086, 273019, 233899, 147697,
    302627, 248287, 16673, 300464, 3151, 170350, 4254, 16787, 337609, 16890, 346772, 105600,
    72586, 4641, 198382, 51180, 163272, 40500, 31881, 252974, 29245, 118172, 302561, 367117,
    117927, 138863, 30574, 200721, 206193, 64754, 160790, 150728, 49882, 80554, 80631, 34857,
    158082, 261048, 150849, 299112, 80361, 30721, 11042, 115768, 123529, 115912, 281645, 1467,
    1800, 188269, 28743, 222036, 282404, 170656, 188313, 2433, 80691, 269991, 169860, 303668,
    188426, 123556, 123303, 198189, 101304, 277908, 45313, 364380, 123318, 29539, 43035, 13645,
    221125, 250287, 81964, 300604, 96323, 107339, 209110, 68445, 211842, 55651, 255715, 136684,
    14169, 38040, 312848, 129342, 30980, 97641, 73097, 270109, 152224, 300630, 163429, 113110,
    29908, 74353, 340961, 16481, 261940, 302328, 299257, 131709, 126115, 196594, 241244, 137139,
    85631, 131782, 104983, 244309, 55718, 83354, 302173, 286985, 116916, 362068, 15216, 4160,
    159280, 16780, 164635, 105555, 305030, 334476, 43220, 62312, 322018, 267071, 190179, 117045,
    84861, 126019, 209393, 113505, 116581, 5251, 248247, 97204, 262294, 248673, 177575, 244471,
    243214, 282935, 5908, 322993, 413441, 428347, 355507, 410842, 302014, 407054, 237840, 230833,
    426068, 355756, 44431, 341620, 330834, 291755, 219191, 354026, 164851, 296448, 172338, 306212,
    291810, 154155, 424344, 347937, 231767, 302810, 120225, 89579, 391832, 106424, 367864, 336380,
    369974, 372313, 405118, 337757, 428301, 371333, 375017, 372345, 353271, 192925, 395442, 99885,
    248144, 297667, 432884, 99983, 232514, 315628, 395467, 9838, 390255, 254225, 279497, 415530,
    387927, 24817, 285236, 104011, 121911, 47863, 299850, 216520, 336879, 302854, 269398, 301718,
    227577, 122044, 219771, 243084, 302275, 292941, 246615, 298079, 129641, 146585, 375639,
    142607, 168225, 108702, 373460, 371366, 314879]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [53383, 100633, 499, 193316, 37543, 94062, 161327, 107781, 128496, 94327, 27929, 285629, 124417,
    42766, 115525, 287355, 303832, 53452, 43709, 198476, 123060, 150786, 150950, 63681, 193461,
    5304, 70322, 150430, 53809, 236838, 27788, 269631, 79718, 1592, 125703, 101588, 111849,
    115818, 266574, 302306, 80058, 54809, 1907, 344232, 300083, 291580, 17022, 85392, 123468,
    5116, 95468, 35022, 28050, 129529, 1262, 300358, 123244, 61813, 71010, 116060, 14720, 179371,
    46335, 211788, 206401, 198516, 200184, 178789, 223620, 143103, 223309, 36334, 170731, 208286,
    168912, 181307, 95932, 71457, 72219, 322611, 190353, 131759, 143308, 282669, 300350, 223006,
    162197, 116951, 117738, 162272, 137357, 46971, 30112, 201289, 197661, 84110, 153044, 240524,
    118538, 113890, 390558, 376194, 6121, 244742, 313535, 429429, 110685, 370847, 402097, 306284,
    120122, 349432, 232418, 257667, 389328, 91846, 121855, 185245, 122333, 60976, 252698, 314793,
    258325, 277774]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [52544, 69618, 66776, 94245, 79101, 94164, 266335, 107781, 123060, 279562, 104115, 27929,
    115400, 129738, 43709, 380, 78942, 64535, 107000, 271363, 226477, 233548, 108736, 11537,
    193316, 53452, 39462, 34655, 303876, 163889, 115691, 239547, 205426, 61579, 10779, 95245,
    111329, 284655, 284639, 188163, 30700, 1543, 39385, 129888, 44090, 115818, 267674, 158938,
    189481, 95161, 80043, 242274, 53809, 292295, 344232, 13749, 250271, 266967, 95932, 105467,
    186009, 17022, 27788, 69875, 95468, 35018, 48598, 39530, 123244, 162038, 28126, 193461, 11505,
    103385, 136296, 272401, 70229, 101271, 304683, 113051, 178116, 28944, 164079, 177404, 223620,
    223287, 81453, 303177, 140188, 280786, 123346, 143107, 124973, 181307, 71457, 72219, 116826,
    159207, 322611, 236811, 143308, 3164, 170849, 4275, 116951, 18002, 73560, 344126, 109868,
    117738, 310468, 64219, 421028, 301680, 372461, 383827, 296443, 254146, 371672, 415460, 303095,
    185034, 232722, 385465, 252479]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [53383, 52544, 69618, 499, 94245, 66776, 78803, 79101, 94062, 94164, 266335, 286008, 104115,
    27929, 94327, 123060, 303830, 271363, 44732, 39462, 34655, 70184, 983, 205426, 157786, 43709,
    63681, 163889, 198476, 80058, 188163, 39530, 95245, 196130, 80043, 242274, 48271, 53809,
    94897, 170692, 300083, 29787, 170849, 186009, 5482, 17022, 143640, 27788, 95468, 63280,
    101588, 52883, 123244, 129902, 44090, 49928, 28126, 115818, 193461, 293893, 5304, 158938,
    70229, 189994, 54809, 46335, 13749, 187082, 200184, 95820, 177406, 299216, 303177, 36334,
    170731, 181307, 95932, 72219, 159207, 131759, 236811, 362126, 300346, 84678, 73560, 109868,
    117738, 310468, 64219, 200690, 17714, 372461, 6121, 376244, 254146, 311329, 183032, 402097,
    389328, 91846, 357322, 319001, 277774]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [157742, 69618, 66776, 48813, 79093, 193316, 269869, 115400, 37543, 303, 227, 107781, 125487,
    128496, 161327, 279562, 43709, 42766, 285629, 64535, 108736, 138733, 115525, 115691, 10367,
    53452, 193397, 129902, 163889, 150430, 303062, 34655, 101588, 136296, 111329, 272401, 284639,
    242274, 236838, 123468, 10779, 30700, 1592, 125703, 300278, 189481, 319325, 188163, 211788,
    13749, 300083, 217695, 223309, 291580, 143107, 170849, 4275, 17022, 143657, 205426, 53965,
    35022, 129529, 150786, 80510, 63277, 123244, 267674, 36112, 101271, 36172, 286828, 179371,
    113051, 178116, 164079, 177404, 223620, 83033, 280786, 36334, 124973, 71457, 211934, 159207,
    83127, 322611, 190353, 143308, 250443, 300350, 320665, 162197, 116951, 152475, 5446, 310468,
    137357, 201289, 64219, 74026, 196809, 331345, 118538, 287048, 310952, 376194, 274881, 371672,
    429429, 303103, 416939, 8571, 257667, 389328, 219614, 91846, 385465, 176632]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [93951, 114800, 93932, 26654, 66783, 68219, 43603, 94234, 78803, 78866, 124440, 27276, 10097,
    217471, 78843, 66902, 48478, 27164, 44732, 199448, 69737, 38910, 27263, 293762, 157790, 10379,
    49314, 277818, 148655, 142077, 34620, 219, 157875, 178919, 26853, 100734, 38951, 303752,
    79003, 69903, 49255, 300220, 64490, 211434, 94531, 64625, 199486, 95446, 161477, 27489, 27407,
    157964, 79473, 10601, 39285, 95088, 68361, 148687, 199578, 222487, 70080, 70107, 39237,
    293850, 28032, 157908, 53653, 180209, 94858, 27881, 161398, 10807, 109307, 79357, 11229,
    308885, 272305, 312803, 338032, 150853, 312131, 53829, 268251, 79718, 129918, 151050, 300268,
    115903, 53681, 317530, 150589, 70562, 123256, 161337, 317541, 80313, 94809, 188238, 286019,
    317578, 199702, 217632, 11199, 64114, 35306, 198324, 248841, 94869, 42814, 142088, 46072,
    11455, 53809, 300278, 280388, 49650, 136291, 79736, 45940, 107919, 293999, 150503, 39462,
    39353, 129861, 125181, 11689, 49644, 260855, 912, 53730, 827, 28025, 112496, 34857, 68525,
    311090, 12065, 95434, 42745, 109462, 108796, 12187, 71516, 95106, 28372, 196130, 39340,
    136331, 12194, 44593, 124592, 49613, 52883, 272042, 80630, 97335, 188393, 125788, 64945,
    287448, 107958, 150899, 43744, 272342, 28569, 1346, 49870, 95468, 68477, 35393, 79631, 158277,
    28410, 1786, 48903, 266641, 100899, 150728, 38329, 223289, 72042, 360292, 29819, 140159,
    61906, 236451, 170731, 149008, 72155, 158924, 317754, 351086, 254469, 95692, 112579, 116045,
    117365, 64824, 96213, 170692, 282430, 304191, 268126, 3864, 38014, 197579, 242011, 301881,
    176859, 310868, 299352, 189294, 330276, 255630, 71773, 252853, 82901, 178127, 2786, 222862,
    72991, 327300, 13248, 201213, 299487, 130481, 261112, 181307, 95932, 130525, 304288, 180506,
    148982, 36069, 321275, 378818, 247867, 130132, 140210, 64134, 208853, 254675, 236741, 80746,
    46799, 38200, 201584, 71119, 104801, 261144, 193673, 45467, 221133, 28816, 13761, 189138,
    67117, 200994, 54139, 82892, 113052, 189728, 255897, 38018, 169701, 211842, 29665, 44198,
    236590, 128836, 54166, 29787, 243787, 235542, 129342, 229351, 248929, 48366, 17821, 31034,
    73082, 159156, 211888, 309007, 128886, 143188, 152276, 143815, 228280, 72388, 248945, 16940,
    118113, 200538, 36596, 35760, 416295, 317727, 152960, 3605, 170580, 85503, 5202, 200783,
    104769, 223151, 292431, 196518, 222597, 114988, 197591, 2619, 123613, 2651, 261549, 321355,
    95732, 69463, 311540, 116278, 317644, 82030, 321153, 294246, 45503, 82944, 54400, 300418,
    71394, 228204, 167093, 12453, 268316, 272785, 71926, 109543, 168912, 54957, 101890, 130232,
    49699, 226596, 131604, 140636, 109003, 228224, 236756, 181334, 300442, 73282, 243826, 273390,
    137122, 29959, 262340, 261957, 117635, 222905, 107419, 356845, 190096, 304426, 243866, 162181,
    194182, 346060, 281688, 170833, 82625, 56368, 55085, 4309, 259394, 36493, 109868, 313081,
    162272, 285753, 72535, 310490, 180716, 229567, 73800, 158777, 130983, 137432, 35732, 372527,
    30145, 218353, 229835, 131187, 222673, 36756, 117167, 15890, 181564, 294944, 179104, 201409,
    105801, 148717, 38520, 228311, 51195, 84157, 98368, 62539, 387145, 235504, 228071, 141042,
    131487, 17685, 295072, 40512, 159598, 67628, 206314, 108389, 49766, 55632, 35672, 211929,
    272900, 226613, 304710, 73215, 317829, 152246, 84500, 176100, 304409, 101981, 166834, 131759,
    362126, 317664, 102075, 153230, 198605, 55760, 311584, 96882, 84666, 65465, 98020, 414043,
    67222]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [351947, 170870, 144058, 137339, 130917, 137388, 50181, 150107, 164303, 300531, 127114, 5482,
    31436, 117032, 233916, 273168, 105647, 244104, 170956, 385085, 346552, 369581, 36610, 250535,
    140491, 309145, 46994, 159494, 170080, 198172, 132305, 294880, 310271, 63462, 370721, 262166,
    178169, 190264, 144293, 181144, 175985, 317628, 153501, 190297, 123434, 84031, 196660, 217917,
    208954, 147563, 3583, 327291, 41294, 110344, 143650, 14700, 152032, 29235, 136925, 220562,
    5116, 16326, 74204, 327080, 84308, 112902, 62083, 170613, 50045, 29908, 40188, 293473, 83132,
    45516, 212269, 83152, 73340, 258471, 125885, 250671, 229076, 293268, 97940, 4255, 4280,
    152460, 139477, 85696, 55209, 105109, 229730, 15593, 67564, 403202, 98171, 167603, 348528,
    212401, 303221, 346301, 103815, 206799, 139166, 132708, 41299, 262294, 208986, 305071, 317881,
    132789, 305077, 313206, 295167, 262494, 380315, 196714, 300744, 144673, 295285, 212964,
    327451, 86152, 190817, 312269, 397563, 44396, 291402, 86210, 259777, 149506, 18529, 113775,
    310340, 259098, 253783, 18598, 244530, 258540, 295397, 133193, 262689, 258567, 400977, 218716,
    313273, 251076, 5899, 107593, 244594, 295509, 373623, 113890, 375862, 352299, 249039, 262803,
    372650, 376180, 317909, 19075, 317925, 255086, 317939, 423134, 133437, 247383, 395709, 372668,
    285037, 86789, 237612, 171773, 397819, 317978, 87043, 32218, 391672, 145595, 145610, 213568,
    19471, 334676, 241505, 371136, 428148, 191288, 114121, 114136, 431750, 311308, 171889, 19713,
    334950, 19733, 369162, 57340, 303357, 305684, 398772, 305701, 57381, 295963, 87272, 383737,
    202483, 57519, 213844, 395025, 245022, 323233, 350525, 256528, 171929, 313463, 352479, 332180,
    182739, 419733, 102501, 305944, 371401, 87624, 354879, 57777, 224288, 134043, 385240, 87723,
    315829, 118955, 318079, 353953, 306033, 287083, 20688, 318092, 214188, 423230, 309738, 318108,
    98935, 274881, 214249, 403262, 291755, 296272, 346873, 355828, 74870, 248390, 230981, 312444,
    399789, 341655, 128054, 74959, 74992, 313567, 318140, 254144, 318163, 432283, 315343, 418771,
    253169, 368709, 75099, 288948, 318179, 316320, 154108, 420040, 253216, 318204, 167805, 166871,
    318271, 367653, 404369, 364584, 88331, 313667, 315878, 38653, 75376, 231215, 32736, 179152,
    376534, 379943, 335285, 7483, 401314, 371192, 283409, 400717, 317183, 256839, 254181, 372903,
    365938, 154380, 251901, 372918, 407743, 256887, 51388, 347101, 296695, 172959, 421701, 58786,
    119822, 58815, 306580, 400488, 99148, 99161, 346390, 22158, 309882, 318431, 290510, 89245,
    260142, 352893, 356746, 108112, 360750, 75771, 332758, 75782, 299678, 317481, 347936, 431056,
    173236, 214955, 89426, 165246, 199046, 89501, 173276, 129402, 372976, 33357, 99265, 186830,
    59224, 22424, 220672, 377678, 366046, 89557, 203361, 8175, 8210, 22548, 22583, 364800, 259331,
    173407, 320967, 228711, 397121, 348454, 102697, 173493, 313992, 380734, 428475, 361524,
    318483, 89903, 173559, 76246, 106532, 155297, 76276, 99388, 299743, 414375, 318512, 373021,
    225298, 248134, 353137, 373043, 368533, 173965, 280616, 360923, 318538, 396507, 318549,
    422340, 307138, 23478, 318588, 419019, 162711, 371755, 360063, 203568, 433544, 318639, 318646,
    232075, 349500, 314231, 370988, 177201, 90781, 203683, 297375, 107706, 271913, 195146, 307406,
    373196, 197376, 406227, 345572, 178677, 318735, 23939, 318751, 414536, 177229, 60284, 312579,
    215990, 318771, 216034, 106650, 312656, 409262, 210844, 307521, 318828, 321576, 264935,
    259692, 373216, 276664, 276678, 232418, 349778, 297711, 121587]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (2, 1, -1) (0, 1,
  1) c43c450 = m43c450 := by decide +kernel
private noncomputable def c43c900 : List Nat :=
  [307724, 314348, 246399, 310061, 99983, 60632, 68129, 220729, 77264, 297768, 395467, 404620,
    177849, 386255, 315424, 317337, 156639, 77474, 91675, 384284, 228807, 318863, 297792, 297820,
    375094, 100077, 254224, 156713, 391970, 411650, 45069, 246520, 299811, 286573, 156771, 160183,
    160195, 301312, 160220, 91985, 413927, 387943, 238650, 302257, 42254, 326847, 221885, 321905,
    350013, 298038, 405224, 25078, 25097, 318959, 317220, 142562, 298099, 249376, 232812, 277159,
    246711, 78283, 342828, 226049, 60774, 242074, 335468, 284368, 430654, 148477, 375169, 45106,
    386152, 400055, 146618, 160356, 319001, 60933, 168225, 252481, 319014, 216926, 61058, 334555,
    106755, 66174, 298304, 345937, 175184, 234797, 107730, 25694, 298335, 428676, 366836, 345994,
    408030, 48030, 360201, 319077, 141754, 394126, 351453, 93032, 111188, 34084, 308541, 319110,
    298474, 157390, 298480, 387042, 239223, 373369, 373379, 373395, 111220, 409780, 303589,
    233239, 334868, 149826, 141800, 319187, 266027, 122644, 252668, 208433, 61306, 210627, 329502,
    26183, 373446, 319280, 298717, 34208, 135972, 423459, 351734, 128446, 277682, 247028, 429222,
    93704, 160611, 333652, 372156, 34268, 411810, 210674, 423907, 106897, 284513, 157510, 26449,
    389093, 122985, 373477, 26540, 373509, 165826]
private theorem eq43c900 : m43c450 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (2, 1, -1) (0, 1,
  1) c43c900 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (2, 1, -1) (0, 1, 1)
  ((c43c0 ++ c43c450) ++ c43c900) = m43 := (fastChain (fastChain eq43c0 eq43c450) eq43c900)
private noncomputable def c44c0 : List Nat :=
  [53383, 63085, 157737, 69659, 34368, 34401, 34395, 100632, 26689, 93969, 27060, 61554, 301759,
    10036, 26994, 161391, 208652, 69803, 103100, 34473, 125120, 69907, 37654, 27300, 49228,
    128537, 280292, 94318, 140003, 285, 10172, 27788, 10432, 149, 205386, 125509, 100760, 94048,
    107780, 123099, 49240, 125498, 10331, 26939, 247940, 49308, 293783, 128573, 34459, 412, 10473,
    163747, 27105, 44554, 440, 68244, 112091, 142056, 94714, 104257, 158140, 37859, 330953,
    211520, 217556, 150333, 79806, 169234, 409802, 129149, 314925, 28450, 11828, 269913, 369021,
    37889, 150410, 147190, 94897, 114849, 142100, 179935, 100879, 11022, 39134, 290991, 147420,
    45305, 291327, 46016, 287355, 49358, 303104, 125550, 320560, 104298, 266428, 368866, 66957,
    208132, 1361, 112280, 39157, 236312, 109442, 49151, 139900, 79603, 115586, 12301, 125632,
    1398, 35964, 52867, 45380, 211475, 39433, 180315, 260749, 285672, 109361, 11481, 70589,
    267649, 35203, 12334, 210952, 49932, 123217, 29299, 163773, 268140, 28446, 61655, 124502,
    49127, 45275, 27563, 27597, 351558, 664, 103173, 150800, 11697, 112315, 124623, 115728,
    301782, 270397, 253728, 29532, 139033, 12209, 35242, 70966, 150892, 11495, 150912, 163790,
    68395, 185745, 37717, 105313, 193518, 136968, 3885, 229438, 169665, 13944, 163559, 250585,
    223476, 294002, 35873, 161421, 129992, 70513, 70540, 95150, 1821, 61734, 101624, 123543,
    46151, 209004, 103559, 112936, 67075, 40643, 320595, 211645, 151083, 209117, 229444, 82112,
    293513, 188444, 292372, 82338, 40747, 12586, 176087, 131695, 170810, 374443, 83586, 159427,
    270578, 271617, 331421, 105213, 194311, 141021, 17620, 287258, 309251, 28467, 52858, 1181,
    123186, 158252, 5306, 42872, 63201, 286170, 312865, 97355, 222042, 96183, 85591, 290805,
    123264, 266893, 109663, 375426, 282390, 2523, 205730, 229408, 101299, 29560, 101162, 71254,
    243713, 3961, 30891, 101345, 71908, 351644, 209532, 35657, 304051, 169774, 322009, 320040,
    13312, 209175, 244009, 277966, 109751, 126081, 137042, 300630, 397521, 40152, 162080, 243814,
    137064, 131763, 212283, 140408, 259268, 68716, 188488, 281048, 43185, 4415, 243931, 139495,
    221216, 110199, 73924, 334850, 4809, 83704, 144182, 149290, 143586, 85206, 31652, 31718,
    132641, 16117, 294983, 153559, 313052, 16197, 386185, 123472, 85546, 164815, 112330, 280357,
    170651, 235155, 127029, 36188, 12804, 310181, 168890, 127429, 28868, 198212, 35546, 261181,
    384884, 82076, 115011, 408606, 13059, 360449, 313071, 13142, 242166, 128851, 240964, 253973,
    158619, 107374, 136492, 169784, 291345, 80880, 54968, 258503, 317658, 151601, 405707, 346739,
    212204, 179461, 40801, 290825, 14424, 228362, 261615, 107424, 406968, 143309, 73383, 211956,
    152373, 56309, 218301, 83362, 167465, 143349, 262367, 83438, 116522, 190118, 179510, 97957,
    193758, 304492, 294580, 40940, 243881, 278170, 110162, 46219, 53111, 260297, 359352, 64220,
    41102, 139507, 4632, 4664, 53146, 362173, 29041, 322216, 167226, 209286, 211130, 295051,
    294858, 30213, 364408, 344250, 15705, 320719, 221438, 138824, 309208, 117093, 178360, 360541,
    65689, 153428, 320732, 4936, 241076, 65759, 218144, 18125, 84127, 249748, 116589, 348153,
    131453, 131469, 364121, 5241, 153079, 85872, 295114, 391280, 319596, 190860, 268823, 244496,
    393767, 373610, 268920, 310776, 110457, 374136, 133308, 365690, 282969, 251140, 323019, 19200,
    413458, 189383, 222083, 380042, 333798, 315297, 394361, 244966, 211262, 118727, 305845,
    271074, 221746, 36959, 374301]
private theorem eq44c0 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, 3, -1) (0, 1, 1)
  c44c0 = m44c0 := by decide +kernel
private noncomputable def c44c450 : List Nat :=
  [410142, 20289, 62607, 57604, 263367, 391707, 224213, 313548, 316314, 395959, 365103, 224398,
    318117, 296397, 315852, 224653, 358298, 349198, 231008, 346899, 384613, 393097, 320940,
    129556, 417927, 395246, 348107, 192364, 51493, 120064, 394760, 22355, 328257, 384006, 120331,
    128160, 309910, 328520, 110923, 322407, 45039, 59787, 343616, 238517, 9121, 297407, 321107,
    373168, 292865, 276604, 414974, 307580, 382388, 387492, 356420, 307702, 314392, 384239,
    311957, 363437, 385852, 420775, 91818, 185087, 232685, 91926, 329180, 60757, 69317, 33810,
    52130, 232872, 360180, 368242, 106736, 345923, 308342, 370439, 420221, 384388, 160416, 322185,
    301519, 239334, 135866, 326338, 350238, 387269, 308726, 302925, 122877, 234975, 122890,
    353731, 78668]
private theorem eq44c450 : m44c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, 3, -1) (0, 1,
  1) c44c450 = m44 := by decide +kernel
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, 3, -1) (0, 1, 1)
  (c44c0 ++ c44c450) = m44 := (fastChain eq44c0 eq44c450)
private noncomputable def c45 : List Nat :=
  [49204, 111295, 266306, 100653, 128466, 78782, 48163, 64038, 43589, 34518, 26925, 161799, 772,
    70001, 78989, 81, 37603, 199422, 139304, 94146, 10230, 161218, 126931, 49288, 311023, 11241,
    112203, 78798, 103111, 94072, 94327, 160760, 272299, 185738, 289940, 95081, 101045, 68232,
    189304, 27695, 312822, 13014, 107872, 12002, 252760, 27450, 124537, 229282, 188, 94465,
    103491, 95622, 28703, 111857, 260897, 112369, 228341, 151325, 14051, 346190, 123688, 38465,
    104048, 42540, 10736, 377863, 282188, 53846, 35950, 12230, 28091, 125703, 321885, 108810,
    28178, 176014, 161371, 222498, 344032, 201167, 125825, 14276, 36441, 186711, 117607, 143339,
    280829, 310239, 16948, 14482, 188520, 164321, 304543, 164671, 36745, 252924, 346079, 153612,
    88215, 346926, 347145, 409078, 240165, 293393, 134337, 420992, 93315, 384549]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [48163, 34505, 78782, 48806, 38845, 69696, 37543, 199396, 78989, 303682, 199386, 94083, 126931,
    94146, 43595, 79085, 79295, 69762, 94201, 26847, 10414, 94327, 123060, 103111, 94479, 161316,
    64734, 198476, 80058, 101045, 104115, 28304, 40537, 43967, 10091, 94978, 27929, 95554, 235127,
    39413, 220752, 95081, 69351, 250110, 128617, 28505, 80554, 53846, 150755, 64011, 128546,
    259570, 82800, 196174, 13014, 335530, 310239, 139123, 259292, 314906, 27095, 499, 195227,
    303830, 79683, 103489, 35416, 115778, 125703, 71091, 66980, 104618, 103389, 187042, 196429,
    115853, 34898, 95293, 35459, 151325, 4010, 226903, 118076, 85198, 212141, 137646, 72744,
    79251, 45868, 115747, 70919, 12230, 39852, 293893, 151036, 198628, 260897, 271406, 12631,
    63643, 196492, 189676, 81257, 169722, 13049, 196535, 35625, 97607, 36441, 302328, 186711,
    290886, 110135, 73498, 279662, 40948, 73677, 105555, 144031, 167490, 107519, 181466, 371591,
    159414, 3283, 147801, 288365, 212371, 304543, 36686, 255953, 259080, 374456, 117180, 253994,
    159548, 16362, 433554, 132927, 329684, 144952, 191095, 86832, 425150, 374163, 19611, 255151,
    429854, 365815, 336034, 371890, 354996, 274792, 305984, 32585, 312426, 357613, 153992, 253648,
    428221, 186501, 155203, 314027, 306984, 174183, 102904, 425607, 350188, 334882, 252698,
    337119, 234986, 334238]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [49204, 111295, 266306, 34497, 78782, 48163, 37543, 69710, 166778, 199386, 43595, 772, 78989,
    139304, 303682, 486, 37603, 314906, 26847, 126931, 49288, 311023, 198476, 10230, 42677,
    112203, 27695, 80058, 10091, 48232, 79144, 70342, 43967, 185738, 101045, 94465, 94978, 312822,
    499, 69762, 176014, 252760, 233598, 95293, 103111, 303830, 35950, 95245, 95622, 103389, 95554,
    49997, 373829, 151325, 279342, 117607, 139123, 124780, 96093, 259292, 131505, 27095, 94201,
    193443, 10736, 103489, 377863, 282188, 40537, 53844, 12230, 321885, 108810, 28178, 66980,
    293893, 150755, 104618, 158419, 112369, 320466, 186389, 48969, 285505, 116313, 35625, 351894,
    151529, 125825, 36441, 110135, 310239, 187799, 16948, 181466, 14482, 31467, 159414, 3283,
    73892, 82695, 282578, 164671, 85198, 253994, 212141, 16362, 253262, 346926, 428221, 347145,
    328551, 284269, 100238, 350188, 334882]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [49204, 266306, 100653, 48163, 37543, 161799, 64038, 43595, 34518, 81, 311023, 70001, 242098,
    199422, 10230, 80058, 68980, 101045, 94327, 49288, 198476, 27695, 289940, 45775, 94081,
    185738, 95081, 13014, 10091, 499, 315598, 188, 68232, 168392, 95622, 124537, 39419, 233598,
    95293, 229282, 282178, 66980, 111857, 49997, 260897, 187042, 34898, 151325, 4010, 300083,
    123688, 14276, 41161, 259292, 115747, 40537, 53846, 35950, 125703, 279585, 28703, 198628,
    222498, 220753, 226563, 81859, 97505, 169263, 2914, 201163, 72167, 125825, 31114, 217832,
    162122, 218275, 186711, 14398, 117609, 15121, 110135, 279383, 16948, 250385, 159414, 304346,
    212371, 304543, 36686, 255953, 85194, 38465, 124908, 212141, 153612, 88215, 346926, 321315,
    355953, 428221, 347145, 416600, 363259, 306984, 240165, 334120, 317401, 69197, 346430, 102904,
    308329, 93315, 404004, 252698, 234986, 334238, 384549]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49c0 : List Nat :=
  [69647, 38773, 48119, 63085, 157737, 53383, 48806, 34505, 34401, 37543, 42623, 61554, 27060,
    38845, 199396, 301759, 208152, 69696, 303682, 43595, 26994, 94135, 10091, 27095, 64501,
    310417, 103100, 340031, 26792, 34912, 101045, 49277, 37603, 79093, 10280, 49308, 157860,
    79019, 285984, 128537, 142056, 79163, 412, 27788, 43709, 123060, 107835, 547, 125476, 68244,
    104089, 94062, 293781, 79295, 10232, 109255, 311042, 104115, 39362, 79251, 69762, 34459,
    94327, 70919, 79806, 53636, 66957, 45868, 72783, 39852, 142100, 287355, 303830, 37859, 128617,
    165970, 115486, 103242, 217481, 70966, 63709, 353841, 291327, 299052, 198476, 43967, 103150,
    129149, 94479, 10894, 290991, 320577, 52867, 39649, 195259, 61655, 293971, 440, 178760,
    217729, 70676, 29279, 44090, 70364, 290002, 45879, 125189, 211460, 139033, 142818, 53976,
    28505, 80554, 103389, 158938, 303711, 95554, 11532, 39879, 211520, 27730, 27929, 267649,
    39504, 40537, 123244, 11696, 101624, 28714, 211475, 148700, 196429, 43839, 39413, 94897,
    28780, 54214, 79683, 161411, 1181, 163823, 101068, 49928, 61730, 115818, 293893, 150755,
    208823, 71010, 150912, 101104, 289951, 80058, 48257, 105313, 189641, 218214, 95744, 196535,
    335530, 13385, 100978, 150869, 193461, 80427, 151036, 170143, 101709, 29532, 340632, 82871,
    243646, 104879, 2739, 166810, 299206, 243986, 177406, 301600, 130596, 159169, 36443, 131695,
    302320, 167147, 102056, 252884, 45561, 181152, 30423, 70589, 115747, 35416, 115778, 12209,
    12230, 71091, 115768, 68535, 293875, 112330, 1800, 109401, 220752, 95293, 139985, 299957,
    136526, 268485, 123543, 46151, 35473, 116671, 322487, 123580, 127429, 292399, 159070, 321280,
    151325, 355302, 312186, 206489, 169722, 13083, 163602, 13142, 320040, 209175, 117466, 170760,
    158729, 290825, 168596, 312972, 290886, 196594, 116875, 159242, 389547, 137195, 56309, 116522,
    291607, 181035, 159414, 255949, 18029, 4700, 110210, 115145, 319488, 132153, 294858, 4872,
    188544, 36686, 261737, 85198, 229843, 17460, 144465, 206131, 212141, 30525, 116589, 144499,
    84197, 201528, 212706, 190567, 282711, 104739, 293038, 150892, 11416, 5304, 104618, 96183,
    81022, 189676, 67075, 272571, 193549, 266901, 158316, 206379, 13749, 45484, 67387, 71252,
    28868, 212175, 299427, 2113, 13059, 151345, 241312, 288177, 35625, 253973, 38366, 228214,
    143096, 36431, 186711, 163185, 102047, 83172, 163634, 97823, 406968, 143309, 40214, 48556,
    279662, 113169, 236833, 40948, 18012, 294599, 110162, 316710, 294799, 222283, 107519, 153314,
    179543, 105600, 83587, 73763, 181464, 139507, 371599, 140904, 137487, 304543, 321418, 56025,
    30254, 98129, 149290, 273524, 139123, 15705, 3515, 31643, 259080, 103800, 178360, 294649,
    153457, 140958, 253994, 31714, 181715, 178395, 226517, 294677, 17472, 98307, 206813, 140992,
    317732, 97133, 16117, 143640, 159548, 74102, 16362, 124808, 389764, 98435, 433554, 199287,
    262527, 329684, 86071, 194415, 86313, 144862, 144956, 352186, 133148, 372569, 374136, 220890,
    218742, 218783, 410842, 19106, 374701, 6121, 401069, 191095, 86832, 300931, 348971, 319653,
    209908, 263063, 87125, 182453, 422133, 358016, 408514, 227079, 337925, 352391, 373895, 102492,
    182637, 365815, 400439, 354996, 299634, 242571, 274776, 274792, 312426, 416049, 357613,
    303399, 235823, 51306, 214291, 358298, 224778, 354055, 219251, 374886, 381981, 415307, 186109,
    253648, 231267, 245443, 422221, 321789, 319749, 428221, 192234, 173075, 306625, 346141, 8075,
    22437, 22483, 22567, 339025]
private theorem eq49c0 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, 1, -3) (0, 1, 1)
  c49c0 = m49c0 := by decide +kernel
private noncomputable def c49c450 : List Nat :=
  [106450, 404472, 405351, 398325, 89777, 89809, 278548, 257416, 37192, 356377, 186276, 297295,
    347643, 339275, 393522, 321255, 187715, 321564, 318786, 204128, 346430, 99799, 165443, 297681,
    315628, 103975, 385863, 91778, 356457, 168188, 66097, 69317, 319945, 160376, 277234, 301487,
    277389, 425607, 298344, 157312, 335085, 175415, 350188, 93418, 277604, 93464, 374577, 63040,
    337119, 240956, 337142, 78668]
private theorem eq49c450 : m49c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, 1, -3) (0, 1,
  1) c49c450 = m49 := by decide +kernel
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, 1, -3) (0, 1, 1)
  (c49c0 ++ c49c450) = m49 := (fastChain eq49c0 eq49c450)
private noncomputable def c50 : List Nat :=
  [100632, 93969, 26847, 94318, 69803, 205386, 26689, 136208, 188, 94201, 79144, 109185, 149,
    49228, 26925, 100760, 48232, 280292, 49240, 124454, 126931, 44554, 69351, 107780, 69002,
    28450, 28304, 269629, 285672, 12301, 136968, 168392, 112131, 94978, 38979, 37717, 150410,
    26939, 115586, 160785, 35032, 45380, 139366, 150665, 45279, 46016, 139900, 229438, 71795,
    292433, 195331, 116548, 10473, 303104, 664, 294002, 1361, 300358, 70541, 95529, 64011, 109376,
    193518, 266893, 375424, 158577, 397521, 212748, 85749, 170999, 72744, 129992, 11828, 11495,
    271406, 180231, 27597, 35459, 293204, 197392, 48350, 112449, 40747, 101874, 277966, 109751,
    300630, 40152, 137064, 261970, 170810, 211956, 143349, 190120, 140408, 97957, 40940, 73650,
    54608, 362173, 270578, 320106, 255953, 211148, 65271, 153531, 181170, 386185, 85546, 153079,
    391280, 132927, 282859, 310776, 322952, 309436, 357939, 425150, 202557, 305845, 271074,
    374301, 296031, 424316, 6703, 395178, 305984, 32585, 401202, 321503, 251719, 347078, 320310,
    328257, 245794, 320333, 314182, 156172, 204086, 91818, 134254, 301286, 301519, 334880]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [16, 26581, 34329, 195208, 45181, 34667, 9985, 208502, 34638, 140004, 49283, 27236, 37586,
    26925, 260733, 78782, 205426, 69351, 129678, 42956, 142750, 124464, 42541, 248600, 266530,
    64752, 195344, 38989, 27845, 26911, 266450, 28450, 64544, 299071, 310468, 26752, 64783, 44033,
    125664, 320053, 166945, 108829, 97355, 29379, 14074, 158577, 95907, 244298, 4420, 236890,
    243172, 116548, 70541, 205707, 95405, 42870, 35264, 939, 312822, 236082, 123302, 252771, 2600,
    116216, 169681, 338082, 194086, 167314, 209560, 107372, 151529, 355370, 36370, 54608, 180676,
    179522, 273190, 3406, 267126, 107541, 315050, 164371, 374456, 218128, 17370, 179944, 153531,
    241076, 229095, 51203, 195440, 108104, 97239, 322700, 106015, 309436, 86974, 359923, 227988,
    202557, 323248, 271074, 296031, 118867, 32771, 58777, 89108, 395348, 120230, 352952, 76740,
    361809, 265002, 249432, 375569, 359685]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [16, 26581, 34329, 195208, 100632, 93969, 45181, 69803, 34667, 205386, 94201, 34638, 79144,
    136208, 48232, 64455, 37586, 260733, 69351, 69002, 45736, 142750, 49283, 28304, 64752, 266530,
    37717, 150665, 126931, 160785, 1361, 45275, 139900, 292433, 116548, 10172, 280292, 26911,
    266450, 10473, 64544, 44033, 243578, 166945, 259386, 320473, 71795, 158577, 212750, 4664,
    85749, 170999, 51213, 103489, 269629, 70541, 205707, 45380, 42870, 11559, 271406, 80260,
    49127, 193518, 189715, 123302, 252771, 194046, 107372, 270081, 54608, 310239, 270207, 15268,
    17112, 151903, 40406, 17370, 211148, 179944, 266833, 97239, 106015, 309436, 331995, 359923,
    202557, 305845, 296031, 424316, 6703, 118850, 395178, 347078, 58777, 89108, 89368, 120230,
    339364, 246213, 225422, 52345, 298589, 334882, 163009]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [100643, 102994, 195208, 93969, 94318, 69803, 34667, 205386, 61588, 37586, 140004, 63112, 155,
    109185, 124454, 299007, 129678, 100740, 26925, 260733, 28450, 142750, 168392, 368545, 124464,
    26939, 534, 94941, 64752, 61749, 27937, 38989, 266530, 27845, 37889, 195245, 266450, 10473,
    198486, 303104, 64544, 109376, 150665, 45279, 12363, 42581, 26911, 64783, 269629, 35032,
    300358, 68497, 129992, 70541, 64011, 330146, 236082, 108829, 95081, 97355, 123302, 116216,
    299455, 211831, 188434, 14074, 73560, 236890, 273190, 85749, 38440, 364408, 374456, 294389,
    51203, 44029, 70513, 205707, 42870, 35264, 260894, 939, 375409, 36095, 294176, 180356, 294300,
    48350, 338082, 292893, 209560, 138756, 163429, 261980, 170810, 282669, 97957, 212748, 4641,
    255953, 319407, 65689, 54679, 17370, 179944, 153531, 181170, 229095, 362197, 108104, 153077,
    282859, 133132, 282935, 322952, 106015, 86974, 296005, 202557, 323248, 305845, 271074, 296031,
    191398, 305984, 401194, 321503, 58777, 89108, 192309, 395348, 421981, 76740, 120962, 314182,
    162740, 301186, 204088, 197230, 91818, 301286, 432359, 301519, 334425, 334880]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [16, 38773, 48806, 78782, 34497, 69659, 34368, 157737, 63085, 34401, 100632, 26689, 37543,
    93969, 136208, 38845, 45736, 37603, 61554, 199396, 26994, 79144, 69803, 125509, 34604, 301759,
    43595, 34473, 69762, 79019, 103100, 94201, 340031, 49308, 205386, 94318, 49228, 26847, 125120,
    208652, 126931, 10091, 499, 26939, 188, 199386, 412, 280292, 103111, 293781, 49240, 44554,
    10473, 48232, 129149, 104115, 195227, 259226, 139900, 48257, 94897, 68244, 79251, 211460,
    142056, 79806, 101045, 303830, 290991, 299052, 94048, 94479, 314925, 69351, 68270, 28304,
    35203, 235127, 211475, 43967, 235424, 27597, 266428, 11022, 10736, 37859, 142818, 11697,
    205886, 353841, 291327, 299957, 193443, 94594, 139033, 1361, 45380, 49932, 95554, 124502,
    70364, 150565, 49127, 45275, 79683, 70919, 161421, 80554, 1181, 39852, 11828, 11532, 61655,
    220752, 95293, 125189, 664, 112131, 27929, 100978, 70676, 320577, 115768, 193461, 112330,
    150755, 103389, 280357, 196429, 37717, 105313, 136968, 115586, 70589, 267649, 40537, 1398,
    70966, 80427, 158140, 101624, 39879, 150912, 271406, 198476, 109401, 139985, 101709, 3981,
    71795, 292372, 158577, 151529, 335530, 229362, 16721, 116522, 259268, 310239, 270578, 250585,
    31922, 212706, 97239, 103489, 39506, 129992, 71091, 52867, 11495, 151036, 95529, 82800,
    193518, 46151, 311440, 85591, 290805, 148764, 282390, 197561, 308911, 229438, 29532, 259386,
    123580, 71252, 166810, 95744, 48969, 261181, 82112, 177406, 288181, 112449, 292433, 35625,
    158619, 244216, 130503, 291345, 277966, 152217, 244246, 56309, 143349, 317684, 72425, 140408,
    279662, 50846, 236833, 102144, 73677, 110162, 188488, 212750, 139507, 181035, 159414, 362173,
    189370, 45561, 294858, 149290, 139123, 31643, 85198, 170999, 211148, 206131, 212141, 116589,
    137646, 386185, 85546, 309251, 124808, 35416, 150800, 12230, 150892, 293893, 104618, 312865,
    222042, 123543, 96183, 12631, 127029, 293204, 196492, 67075, 2523, 211060, 379415, 101299,
    250639, 194046, 127429, 292399, 159070, 218214, 212175, 355302, 209117, 206489, 50057, 169722,
    229444, 29693, 101345, 293513, 13142, 201133, 240970, 95901, 97607, 322009, 13265, 38366,
    228214, 320044, 143096, 54929, 101874, 350456, 103740, 299489, 109751, 12586, 73366, 320165,
    406968, 40214, 73383, 211956, 152373, 179510, 82614, 97957, 40940, 40948, 18012, 105555,
    56385, 167490, 107519, 181464, 64220, 132083, 371591, 4664, 147801, 17112, 196233, 288365,
    144183, 344250, 189913, 261737, 53158, 40404, 140958, 253994, 31718, 17460, 181152, 17472,
    381652, 4936, 218144, 105213, 259292, 16197, 153044, 67333, 74102, 201528, 16362, 282859,
    322032, 344305, 213099, 144952, 133132, 373610, 268920, 56881, 282969, 317135, 309436, 357939,
    374701, 6121, 191095, 86832, 309516, 86914, 348971, 137967, 19611, 333800, 182453, 331995,
    358016, 305845, 374301, 296031, 365815, 424316, 20289, 391707, 234238, 352448, 395178, 371890,
    182762, 354996, 365900, 358298, 153996, 231008, 224778, 354055, 374886, 251719, 347078,
    319749, 428221, 320310, 431707, 347162, 328257, 183933, 356377, 343616, 9121, 156172, 257538,
    358832, 246213, 382388, 315628, 340367, 374374, 134607, 280266, 349989, 403831, 321920,
    149722, 326595, 403917, 69317, 431410, 106736, 420221, 160416, 345979, 322185, 62918, 298589,
    93418, 334882, 324878, 387269, 308726, 217345, 337142, 78668, 308844]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [49200, 772, 166778, 64501, 27060, 10172, 486, 149, 79085, 208152, 311023, 107780, 43708, 53447,
    27308, 247940, 128617, 35950, 163790, 109376, 112163, 159427, 112091, 193351, 10331, 128573,
    303816, 35873, 53844, 44033, 35242, 1447, 168477, 80432, 252760, 293976, 151109, 125825,
    140003, 28505, 377863, 125632, 147420, 112569, 269913, 42872, 176014, 312822, 49151, 198212,
    351894, 169784, 244009, 3099, 14482, 31467, 211130, 151903, 282578, 85206, 5241, 164815,
    224653, 320940, 253262, 129556, 281519, 173257, 59787, 238517, 219499, 44517, 358912, 284315,
    134633, 25182, 326338]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [48100, 53383, 157770, 48119, 195208, 98, 69696, 79093, 79085, 94135, 64455, 45181, 208152,
    27060, 10280, 26792, 266450, 109255, 128617, 168477, 64501, 123060, 217729, 44033, 34638,
    95326, 35873, 28505, 70541, 44090, 63709, 269959, 64544, 115778, 12209, 35964, 28261, 80432,
    260894, 290002, 101104, 267686, 369339, 316121, 279342, 253973, 209175, 300475, 131908,
    113169, 15268, 151903, 98129, 15705, 266833, 363955, 229095, 51213, 250607, 262777, 106015,
    57654, 396233, 301487, 425607, 163009]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [48100, 53383, 166778, 48119, 157770, 195200, 69696, 79093, 98, 79085, 64455, 772, 208152,
    10280, 94072, 26792, 109255, 168477, 376023, 247940, 128617, 44033, 315681, 112163, 34638,
    79045, 140003, 128573, 303816, 217501, 35873, 28505, 70540, 112569, 1044, 64544, 12209, 70731,
    28261, 80432, 269959, 369339, 126969, 44828, 81064, 316121, 125825, 300475, 63379, 151903,
    282578, 98129, 226707, 363955, 229095, 250607, 305196, 244496, 310776, 374136, 148178, 57654,
    238517, 246798, 425607, 135499, 163009, 429655]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [53383, 79093, 69696, 79085, 43709, 64455, 27308, 123060, 149, 10280, 208152, 27060, 107780,
    247940, 128573, 104257, 28450, 128617, 290002, 64501, 44033, 64011, 109376, 43839, 159427,
    10331, 294002, 28505, 70540, 163790, 139366, 39413, 101104, 35459, 266893, 128657, 45868,
    115778, 12209, 35873, 35964, 35242, 147420, 115818, 269913, 71010, 42872, 49151, 54773,
    253728, 196535, 253973, 209175, 143309, 281048, 84886, 31467, 3304, 304543, 98129, 15705,
    255953, 153559, 5241, 164815, 153079, 244496, 56745, 262777, 310776, 374136, 425150, 271074,
    336034, 224653, 321503, 320940, 306307, 415307, 432100, 253648, 186501, 106450, 59787, 219499,
    174183, 425607, 301519, 326338, 421906]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c59c0 : List Nat :=
  [53383, 100643, 34505, 26689, 93969, 37543, 293743, 27060, 301759, 27095, 43595, 26994, 208652,
    94081, 94318, 10091, 64501, 285, 157860, 149, 49240, 205386, 128537, 285984, 109185, 412,
    26925, 235277, 69762, 125498, 293783, 94048, 299007, 26939, 27788, 100760, 10473, 44554,
    68244, 107780, 43709, 94327, 124454, 440, 104089, 123060, 125550, 10232, 168405, 34459, 79251,
    37859, 499, 79295, 104257, 100879, 128617, 52867, 79806, 43967, 11481, 66957, 290991, 150869,
    150410, 287355, 303830, 115486, 150333, 368545, 35964, 115728, 35151, 45279, 39413, 28450,
    303104, 633, 80510, 1264, 80224, 187042, 64011, 104486, 198476, 112222, 108304, 79559, 80058,
    48271, 125189, 12301, 129992, 147420, 163790, 260897, 211520, 61655, 139366, 291327, 37889,
    150665, 938, 101104, 259172, 168392, 229068, 301782, 53673, 34898, 37717, 233598, 70966,
    123186, 63681, 43923, 150979, 111857, 268140, 375409, 95081, 270397, 359955, 664, 269629,
    12209, 11039, 210952, 11828, 123217, 103389, 46016, 27929, 68481, 115778, 279585, 71091,
    123244, 61722, 269913, 95554, 139900, 136968, 54214, 13014, 300083, 10894, 40537, 115818,
    193461, 101624, 38979, 29341, 12363, 2739, 4010, 196535, 43072, 13385, 115489, 35416, 158206,
    39504, 161421, 300358, 70513, 61734, 68535, 71010, 42872, 240487, 210969, 112936, 54773,
    143055, 29573, 243646, 294300, 321280, 82015, 169263, 177406, 161932, 292433, 188434, 128851,
    299216, 36334, 244009, 14276, 397521, 159169, 116851, 127444, 118076, 29991, 105555, 374447,
    54629, 281048, 161983, 371591, 110199, 4692, 195331, 188544, 153531, 30423, 39819, 85835,
    105213, 212141, 141021, 137646, 259292, 85546, 309251, 294002, 115747, 272420, 151036, 95293,
    35459, 36095, 97355, 96183, 109675, 189676, 67075, 322487, 259704, 46335, 71644, 344104,
    151083, 288166, 104879, 3961, 30891, 299455, 308989, 304239, 13059, 35585, 255715, 72028,
    40747, 130471, 317600, 209175, 137042, 300630, 40152, 117483, 243814, 73240, 179461, 168596,
    167147, 302345, 143860, 196594, 159242, 261970, 304726, 170810, 211956, 116522, 73498, 259268,
    110162, 344126, 167490, 48643, 14455, 105604, 83586, 73763, 359352, 248039, 170899, 291607,
    236890, 362173, 220844, 322216, 85749, 209286, 4809, 177974, 28642, 4872, 30213, 17208,
    144182, 304543, 312997, 153345, 201380, 374456, 294649, 326868, 31714, 16052, 294983, 47150,
    171115, 153559, 72744, 190567, 282711, 153612, 153077, 113571, 5304, 147263, 85591, 40643,
    136656, 36188, 81118, 29543, 42911, 81259, 299369, 97505, 197392, 161873, 338082, 151345,
    241312, 71908, 196447, 253973, 40687, 54566, 54968, 277966, 152225, 304307, 73298, 171143,
    84519, 14424, 110120, 170259, 241245, 280099, 102047, 389547, 162162, 107424, 3043, 244242,
    406968, 143309, 282669, 236825, 127872, 279383, 223006, 50811, 279662, 97957, 40940, 152489,
    294599, 255934, 241359, 55854, 73650, 73677, 144031, 68716, 46219, 260297, 107519, 31287,
    151713, 30025, 170884, 31351, 270402, 243931, 139495, 140856, 4641, 159414, 3304, 211130,
    288365, 304346, 364408, 212371, 30254, 167234, 36686, 15705, 255953, 3515, 309208, 259080,
    206723, 117093, 178360, 65689, 144368, 218477, 65271, 261857, 186059, 97133, 67596, 267180,
    117264, 181170, 200719, 153044, 5652, 348744, 310319, 168970, 181745, 85872, 389764, 85906,
    287919, 18402, 351133, 190860, 86238, 86313, 305244, 282935, 310776, 374136, 322952, 425113,
    368371, 149564, 392974, 201803, 374701, 6121, 295610, 290410, 295624, 401069, 387611, 86832]
private theorem eq59c0 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, 1, -1) (0, 1, 1)
  c59c0 = m59c0 := by decide +kernel
private noncomputable def c59c450 : List Nat :=
  [425150, 404210, 397569, 374163, 137967, 19611, 315297, 422129, 337925, 330461, 118727, 296005,
    373895, 255151, 305845, 271074, 194578, 374301, 296031, 365815, 20289, 336034, 62663, 305958,
    313535, 87658, 375531, 395959, 172153, 274792, 305984, 362782, 338328, 224398, 296240, 74804,
    303399, 176895, 224653, 321503, 384613, 393097, 159775, 354055, 176292, 374886, 415307,
    420715, 67809, 355953, 301077, 183328, 398903, 306518, 306531, 177149, 428221, 421723, 58854,
    119882, 293582, 173075, 192309, 192324, 306710, 22355, 215036, 286126, 186501, 405351, 420091,
    416600, 399079, 321002, 309910, 129591, 320333, 306984, 358659, 23460, 194951, 366243, 321052,
    45039, 155862, 307221, 417595, 168089, 393243, 210345, 301180, 314182, 297295, 334120, 174183,
    9151, 336641, 219523, 384632, 321255, 311558, 69197, 301219, 215959, 331218, 321564, 370268,
    211353, 346430, 99799, 417021, 297695, 121580, 315628, 103975, 314392, 176996, 156610, 321599,
    302833, 330651, 185087, 128402, 221330, 216487, 69317, 134793, 52178, 185219, 42374, 219990,
    301487, 252602, 308329, 403972, 392001, 301519, 321683, 334425, 356647, 265996, 233286,
    176758, 122614, 66219, 61257, 93418, 277604, 124315, 135866, 404004, 374577, 252698, 234986,
    106925, 334238, 229014]
private theorem eq59c450 : m59c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, 1, -1) (0, 1,
  1) c59c450 = m59 := by decide +kernel
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, 1, -1) (0, 1, 1)
  (c59c0 ++ c59c450) = m59 := (fastChain eq59c0 eq59c450)
private noncomputable def c60 : List Nat :=
  [157737, 63085, 52530, 105, 100632, 34401, 48806, 34395, 112236, 125120, 10036, 69803, 68980,
    161799, 37654, 64038, 61554, 280292, 298920, 161391, 293756, 43776, 34473, 68232, 27300,
    10331, 70001, 46038, 247940, 103100, 199420, 250110, 129149, 104115, 49228, 45775, 142100,
    142818, 28095, 125632, 27138, 100962, 79603, 163747, 53636, 103173, 222010, 236312, 266658,
    27597, 199679, 136376, 95321, 28050, 39134, 211475, 11559, 49151, 289940, 180315, 97422,
    114849, 303795, 66478, 150800, 53846, 95622, 39433, 354398, 209117, 229444, 209528, 331421,
    56201, 45185, 179935, 139033, 1361, 125703, 35203, 12334, 158252, 2294, 158140, 169234,
    109442, 147153, 124502, 222498, 52728, 193518, 101660, 314970, 97433, 29532, 35527, 13944,
    261352, 2117, 302605, 35657, 67426, 304101, 117609, 316553, 64220, 18029, 248641, 149290,
    85194, 85206, 16017, 250585, 116581, 74026, 311685, 335694, 364121, 123076, 28467, 160785,
    1181, 66980, 28703, 198628, 63201, 35264, 185753, 28446, 105313, 320595, 12804, 200967,
    163088, 29560, 168890, 127429, 243713, 198212, 261181, 408606, 2165, 240964, 261377, 136494,
    169784, 320040, 97641, 291345, 72167, 317658, 137064, 40801, 186711, 131763, 73383, 152373,
    56309, 167465, 300464, 143349, 140408, 179510, 278170, 68701, 190151, 16882, 53111, 310248,
    188488, 16948, 250385, 139507, 159427, 53146, 334850, 63421, 41161, 273201, 53158, 360541,
    147864, 241076, 16117, 218144, 131533, 85897, 351756, 268823, 139629, 268920, 133308, 420625,
    189383, 380042, 333798, 305644, 394361, 402818, 374328, 318117, 296421, 431693, 88215, 126667,
    196969, 192364, 328520, 381127, 336631, 220987, 9121, 393522, 297407, 410478, 297589, 208426,
    114683, 9881, 363437, 102904, 77646, 284269, 204409, 360180, 308342, 370439, 239334, 208010,
    234975]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [157737, 69647, 52530, 38773, 34401, 48806, 38845, 27072, 129678, 34490, 63112, 303682, 69803,
    94135, 140004, 34932, 61554, 101045, 293756, 69367, 43776, 26792, 70001, 37603, 34667, 100740,
    124464, 27138, 26911, 217481, 299052, 310417, 260733, 104115, 27334, 72783, 236312, 100932,
    142100, 27700, 266658, 63140, 79301, 314925, 61749, 49568, 290002, 360395, 115415, 44029,
    80554, 1181, 27937, 353841, 79572, 166007, 220752, 302313, 139985, 123076, 53636, 27864,
    64783, 150800, 12230, 11696, 158938, 1741, 252755, 108829, 142125, 335530, 117466, 94479,
    79683, 142818, 53976, 217729, 68497, 79646, 2294, 293875, 293893, 1800, 205886, 196429, 70364,
    161811, 43839, 46151, 28780, 272744, 82871, 13944, 292893, 163602, 164109, 137064, 302320,
    290886, 48556, 162247, 188488, 139123, 190500, 179944, 126359, 63484, 294389, 116589, 124808,
    70589, 95321, 29279, 35987, 44090, 49932, 104618, 39879, 35264, 52728, 105313, 268487, 101709,
    339880, 180476, 101299, 179390, 12805, 180356, 168890, 30864, 95744, 151325, 312178, 54399,
    2113, 360449, 82175, 301600, 209609, 163429, 186711, 159207, 83172, 299274, 137195, 147697,
    40214, 84678, 255905, 236833, 181444, 40948, 74535, 402436, 55191, 18029, 36580, 55876,
    189370, 41161, 153457, 226517, 294677, 147840, 206813, 16117, 218144, 143640, 200690, 16230,
    17714, 65777, 16362, 206857, 248247, 97217, 112868, 144611, 133132, 410842, 191095, 319653,
    305644, 207001, 352391, 334496, 191400, 299634, 274776, 412924, 407121, 219191, 368703, 7221,
    319749, 58777, 369308, 339025, 328439, 248776, 23438, 356377, 337568, 162740, 393522, 336723,
    179800, 234528, 292865, 204088, 297609, 24651, 91778, 374099, 314594, 382882, 374559, 377199,
    125468, 205140, 63040, 399579, 106875]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [157737, 63085, 38773, 100632, 34401, 48806, 34395, 38845, 69803, 34473, 125120, 199396, 303682,
    61554, 310417, 10280, 27300, 34912, 280292, 94201, 49308, 101045, 161391, 298920, 45775,
    70676, 104115, 142818, 129149, 49228, 10331, 142100, 79603, 199513, 195227, 45868, 299052,
    103100, 53636, 314925, 69002, 45879, 139033, 290002, 49151, 94479, 79683, 160785, 1361, 80554,
    1181, 35203, 211475, 302313, 229438, 29532, 142056, 115586, 66478, 70919, 150800, 12230,
    150755, 158140, 39879, 353841, 220752, 27597, 193518, 97422, 196174, 151325, 229444, 209528,
    95893, 335530, 117466, 16197, 94978, 267649, 293893, 150912, 63201, 196429, 70364, 43839,
    139985, 136526, 46151, 290805, 12631, 103559, 28780, 379415, 340632, 71795, 13944, 67426,
    162080, 137064, 290886, 56309, 188488, 402436, 159427, 18029, 55876, 110210, 149290, 139123,
    85198, 250585, 116589, 335694, 364121, 212706, 124808, 70589, 29279, 12334, 150892, 11495,
    49932, 205886, 109442, 11559, 299957, 105267, 170651, 105313, 235155, 209004, 311440, 63331,
    293204, 282390, 2523, 320595, 229408, 101299, 12804, 348501, 310181, 67387, 71254, 168890,
    127429, 292399, 198212, 95744, 261181, 206489, 169722, 36300, 101345, 13142, 35625, 169784,
    244216, 320040, 101874, 212204, 40801, 186711, 83172, 256079, 40214, 73383, 152373, 167465,
    143349, 140408, 40948, 74535, 153314, 16948, 181464, 64220, 139507, 36580, 147801, 4769,
    196235, 189370, 360541, 325748, 140958, 317732, 241076, 16117, 218144, 249748, 200690, 164815,
    351756, 268823, 144952, 372569, 268920, 110457, 282969, 191095, 333800, 352391, 305823, 41533,
    224213, 408849, 32585, 312426, 357613, 358298, 306307, 253648, 126667, 106450, 257416, 343616,
    220987, 393522, 156172, 292865, 9881, 385852, 102904, 24651, 91778, 91818, 232872, 308342,
    420221, 425607, 377199, 350188, 239334, 205140, 337119]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [69647, 100612, 52530, 34395, 38845, 104191, 10036, 34490, 103011, 63112, 34932, 94135, 64038,
    10210, 69367, 161391, 293756, 34684, 140004, 43776, 94339, 27300, 70001, 46038, 100697,
    272000, 10659, 45775, 34667, 163747, 126932, 250110, 34518, 27138, 199420, 104115, 100932,
    310417, 26911, 100962, 303795, 10779, 27937, 222010, 45185, 368869, 72783, 266658, 124464,
    115415, 79301, 49568, 28095, 101588, 236312, 27597, 27179, 63140, 53636, 40548, 70364, 290002,
    97422, 44029, 49882, 1262, 35987, 185753, 222498, 11864, 161811, 49151, 180315, 170687,
    142847, 35527, 117466, 72282, 66478, 70589, 64783, 28050, 150786, 68497, 12334, 79646, 96134,
    49928, 1821, 2294, 124517, 28703, 252755, 52728, 13508, 142884, 229438, 180356, 164109, 67426,
    54977, 304101, 220517, 117609, 48556, 84678, 64220, 139121, 330361, 16017, 113513, 63807,
    335694, 383026, 267225, 35056, 1181, 125703, 29279, 101085, 44090, 66980, 104618, 198628,
    52640, 105313, 116646, 97433, 69411, 211645, 205728, 375453, 229408, 43035, 13734, 35507,
    12852, 2659, 127429, 13834, 253630, 2117, 360449, 186913, 82175, 95845, 240964, 97641, 13340,
    209609, 116454, 130537, 217810, 102019, 299274, 152373, 300464, 140406, 255905, 40950, 16882,
    159427, 73885, 3283, 411340, 131130, 273201, 3430, 18033, 177426, 83914, 62419, 117871,
    294677, 147840, 147864, 302673, 311685, 302563, 16230, 17714, 17753, 248247, 144611, 132932,
    428347, 222088, 428904, 305644, 202329, 352391, 355672, 359946, 191400, 6864, 374328, 312724,
    427284, 318117, 397940, 219191, 164851, 296421, 306211, 7221, 319745, 368730, 369308, 106424,
    296998, 313968, 276200, 413588, 375848, 337568, 220987, 297407, 410478, 321823, 336723,
    179800, 204088, 207736, 197245, 232404, 208426, 340751, 91361, 297667, 68123, 9881, 156659,
    102904, 77646, 121855, 292082, 204505, 375639, 314594, 205140, 135966, 330317, 175603, 404866]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [43, 52530, 157742, 100653, 100633, 108707, 34400, 37543, 94135, 220089, 66902, 48478, 269597,
    124440, 34518, 78861, 293756, 235277, 46038, 26853, 124464, 285629, 27226, 178919, 94127,
    94081, 34684, 64468, 157810, 150257, 37654, 199420, 103036, 70001, 547, 69367, 193316, 312790,
    147111, 161327, 282296, 94339, 109187, 285, 123060, 42766, 126932, 115415, 63140, 10383,
    10303, 136240, 293838, 210778, 287209, 79230, 303788, 300189, 198452, 229272, 10915, 114849,
    287355, 94941, 303795, 303832, 79251, 27700, 115525, 104244, 10779, 45843, 368869, 150786,
    71518, 49568, 2294, 71091, 96134, 11828, 5306, 150430, 221061, 61813, 220343, 45256, 357138,
    52728, 125155, 64084, 294002, 39504, 49882, 1262, 150950, 261048, 280388, 101588, 35987,
    300278, 158125, 222010, 11846, 236312, 11794, 302306, 160790, 169230, 71014, 38989, 247957,
    193481, 268255, 28372, 101085, 123244, 43831, 49676, 108304, 35022, 80510, 34849, 80361,
    107966, 94686, 107919, 269631, 12152, 279585, 43923, 34965, 42974, 104425, 196015, 64869,
    12334, 63681, 125703, 142162, 229068, 53806, 45391, 163790, 1592, 11037, 95652, 158424,
    185745, 199753, 1218, 95438, 64395, 170687, 294163, 400381, 44194, 312892, 300083, 286219,
    36334, 181280, 169951, 291580, 208286, 316689, 116436, 61771, 13415, 266674, 294281, 304124,
    85591, 96213, 81038, 210969, 253728, 304191, 268112, 3826, 140225, 142928, 211753, 200083,
    180451, 50002, 1953, 185795, 286959, 28816, 310198, 112669, 112680, 36277, 82063, 211842,
    82944, 82975, 169249, 241312, 95845, 243759, 71873, 243654, 72042, 139045, 29819, 147326,
    140155, 61910, 143103, 54583, 169958, 14276, 126090, 54977, 294496, 226613, 153127, 261940,
    312972, 83354, 304772, 48548, 139461, 139107, 255754, 159280, 116951, 169285, 237152, 309147,
    55982, 105737, 179578, 304573, 403202, 304904, 201363, 301994, 85026, 15686, 40384, 39819,
    85392, 186733, 113505, 50364, 153044, 153065, 222042, 130304, 299173, 180476, 158973, 198189,
    277908, 189294, 299369, 35507, 314983, 346708, 206388, 67387, 115970, 13823, 346734, 72914,
    71725, 164040, 2796, 109701, 304239, 36315, 67173, 178789, 71384, 229335, 54515, 38329,
    373565, 71442, 312902, 54594, 294521, 162105, 177069, 340961, 123720, 196594, 116864, 389400,
    85631, 294323, 65366, 140714, 143941, 300464, 3151, 262076, 162197, 186416, 300489, 140812,
    105555, 310764, 16890, 117778, 31326, 310494, 180716, 180732, 17022, 48930, 311660, 4870,
    17208, 364408, 301971, 82695, 312997, 181095, 375464, 313034, 206703, 167584, 31870, 163272,
    40500, 110344, 105215, 126397, 129374, 29245, 302563, 367117, 85554, 313151, 138887, 312869,
    2338, 247867, 243617, 67079, 127063, 12774, 250216, 42911, 200138, 187082, 82901, 13012,
    293236, 81360, 196533, 236623, 223620, 149000, 71428, 13312, 158659, 209611, 217717, 300630,
    153111, 29908, 164515, 15121, 290065, 97794, 394222, 189795, 226919, 125846, 15187, 149204,
    300350, 4160, 46939, 304482, 243881, 244070, 41005, 50930, 222283, 334476, 137357, 291673,
    117011, 170897, 408619, 4655, 244104, 36567, 209259, 220844, 38400, 196630, 161023, 15624,
    387361, 300697, 144202, 281073, 102335, 252970, 311685, 84179, 123472, 117927, 5251, 62083,
    168974, 180767, 169866, 82819, 46799, 211660, 117405, 81947, 55651, 13340, 270109, 400913,
    229673, 31191, 190353, 102047, 212321, 282669, 223415, 4179, 278170, 344126, 163240, 311461,
    159460, 132171, 65777, 218544, 197736, 86018, 348859, 329684, 86071, 132932, 288440, 397563,
    288474, 248673, 102444]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [302177, 144962, 300806, 319607, 5754, 226999, 227009, 223828, 118538, 249644, 313257, 396788,
    362633, 69099, 365620, 113890, 251098, 335165, 413441, 313321, 19070, 376194, 243217, 6175,
    305417, 234095, 415937, 374711, 182267, 149595, 244830, 283087, 86905, 19404, 198921, 331930,
    235803, 413138, 19471, 114064, 195557, 256417, 247393, 305564, 374739, 356924, 315297, 310819,
    423201, 220925, 313459, 110606, 115257, 313477, 373994, 313514, 371400, 102539, 191400,
    313535, 271159, 274776, 426068, 374764, 377843, 352536, 306037, 127976, 214123, 159630, 36979,
    274881, 427284, 159680, 420246, 291755, 361686, 313567, 404305, 6965, 306156, 258712, 313612,
    358289, 387335, 291810, 306284, 119301, 371684, 7153, 183063, 376482, 313637, 289085, 256918,
    58395, 395256, 335009, 408270, 162574, 345177, 361472, 68921, 21743, 231473, 363060, 306494,
    21906, 313875, 264193, 33241, 222117, 120122, 7998, 22355, 120152, 75857, 215036, 8146, 33406,
    89584, 349354, 22679, 173456, 313958, 313994, 428475, 155424, 349432, 391901, 245890, 347400,
    409131, 314115, 243042, 292359, 314143, 240602, 370964, 392359, 23252, 8799, 307126, 371333,
    23344, 8877, 67988, 8886, 375017, 155734, 370060, 23540, 76887, 269249, 192925, 412600,
    302067, 114604, 195059, 375848, 215754, 375062, 297341, 328782, 420142, 431842, 111033,
    189060, 174275, 297376, 177803, 321255, 179786, 193251, 339577, 314332, 314348, 160148, 60610,
    179881, 314367, 366470, 314378, 68123, 99983, 316088, 232514, 68143, 370344, 378578, 314384,
    384225, 9838, 121772, 77547, 297820, 301248, 102904, 176606, 254225, 279497, 141426, 387927,
    350674, 331249, 375109, 225749, 91846, 134281, 121855, 342546, 415562, 279972, 160183, 47863,
    24893, 409314, 297946, 329890, 375145, 238650, 302271, 390148, 42193, 232722, 225877, 303535,
    281327, 302298, 298036, 405224, 292043, 246670, 129641, 325493, 134727, 122094, 314531,
    122102, 277159, 42362, 353517, 60763, 60774, 33810, 235935, 122202, 142585, 49066, 185245,
    319003, 375639, 333344, 78339, 122306, 314594, 285373, 265633, 395629, 308271, 60976, 314645,
    78526, 122459, 265700, 366753, 139222, 350369, 345937, 49081, 360201, 138987, 386414, 289886,
    351466, 93112, 141908, 78546, 422523, 247028, 363757, 314793, 146981, 359544, 258325, 106921,
    396662, 122918, 415646, 373460, 298846, 314847, 314858, 139290, 93790, 335405, 353777, 229022,
    168383]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [3, 34395, 157744, 63129, 48813, 69659, 93971, 93932, 310124, 94228, 94318, 161218, 45185,
    42540, 52613, 161391, 43589, 499, 26752, 78948, 389, 44627, 34447, 27788, 111537, 68245,
    69803, 310419, 68234, 27138, 94048, 163747, 10395, 64038, 303752, 49255, 43676, 205469,
    107835, 772, 10473, 205427, 294016, 27124, 303769, 39134, 266427, 266382, 160746, 222242,
    128496, 53636, 357729, 210739, 179927, 79378, 298971, 179225, 109442, 281582, 222297, 53608,
    94959, 402481, 104298, 112497, 974, 112203, 107781, 107105, 1398, 115728, 94661, 258414,
    189492, 319325, 114875, 150529, 12102, 112049, 42606, 100760, 147420, 45305, 107124, 268083,
    115745, 43915, 64789, 11042, 28703, 252755, 2322, 104801, 255899, 293949, 260920, 12122,
    80081, 115778, 35056, 101543, 129971, 38103, 150853, 310441, 111849, 79949, 311100, 260897,
    208717, 130110, 29400, 240487, 180348, 80756, 243597, 50079, 62228, 39744, 212204, 40801,
    44324, 28050, 129529, 79631, 61722, 70560, 272419, 151035, 28544, 12162, 1238, 80284, 13432,
    193926, 109675, 293230, 142847, 314956, 180582, 266949, 271515, 211788, 49172, 2659, 82015,
    270911, 72991, 351870, 317829, 375274, 194125, 46907, 147676, 72308, 14398, 181648, 101984,
    170041, 50795, 3112, 223006, 164594, 185992, 304813, 30053, 229740, 309126, 344260, 152959,
    97153, 103869, 107565, 85546, 383030, 95321, 128638, 97310, 158372, 28095, 260868, 95620,
    49644, 115760, 1671, 39879, 158151, 142125, 124959, 236480, 139376, 261144, 354404, 81831,
    45312, 49732, 200159, 221481, 303939, 97505, 201019, 178127, 13944, 299411, 166306, 199866,
    82145, 13083, 167073, 338082, 229469, 2963, 302605, 188444, 29744, 217668, 226596, 169977,
    162158, 95600, 14411, 178271, 117609, 329993, 82559, 239870, 170002, 113155, 316153, 211956,
    211996, 301919, 5390, 181415, 280829, 105511, 73636, 212542, 4336, 144031, 15362, 137402,
    105604, 84839, 105620, 241361, 31362, 64197, 291607, 105647, 4624, 31451, 186027, 170455,
    105711, 28646, 315033, 200567, 164357, 273231, 30254, 218108, 310264, 54707, 316182, 149093,
    5276, 153587, 102358, 18179, 317881, 196689, 368323, 388968, 375311, 198790, 301645, 292542,
    300748, 426558, 331765, 393652, 427884, 244551, 423933, 148055, 310778, 400153, 305306,
    365637, 365650, 247301, 310952, 254740, 415953, 258621, 305494, 133537, 394497, 19635, 374212,
    36959, 32435, 311752, 399764, 316314, 106235, 107628, 315829, 118955, 417847, 378462, 274829,
    198264, 393016, 362764, 330832, 228576, 318173, 416455, 364531, 228647, 296503, 259438,
    183347, 154446, 374928, 316435, 260342, 306740, 426478, 306823, 242238, 120512, 370920, 59415,
    388630, 276041, 418471, 287395, 240899, 235187, 332989, 369097, 192896, 23773, 307398, 232446,
    204227, 24354, 365045]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [285602, 10003, 81, 10230, 34322, 34505, 260267, 45775, 27263, 105, 78803, 269869, 486, 27300,
    111563, 287317, 107168, 38887, 39489, 95357, 34988, 49288, 142111, 279276, 308859, 66479,
    289969, 42659, 293182, 368545, 70780, 196131, 36002, 217604, 108735, 94327, 37740, 10736,
    49916, 10936, 266524, 104547, 303974, 186903, 304710, 95963, 43172, 222989, 187630, 304645,
    42731, 35027, 53844, 42640, 125632, 210952, 28258, 97355, 312178, 255715, 50632, 102056,
    278146, 97848, 131921, 97940, 56368, 105590, 301939, 55145, 64228, 164319, 4809, 4852, 98104,
    291688, 47164, 118365, 221622, 293100, 408744, 432077, 224398, 230995, 408304, 299651, 287696,
    315985, 301101, 240060, 336338, 307100, 194912, 8952, 269277, 42086]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [69737, 10230, 26689, 45775, 260689, 9955, 27164, 34505, 155, 107092, 69875, 268024, 44580,
    221954, 142111, 27804, 44029, 95534, 69673, 299007, 104089, 44554, 10936, 196131, 289969,
    189481, 64491, 293182, 108762, 68497, 269913, 39557, 221087, 42659, 34988, 304175, 239816,
    79410, 27937, 49918, 299112, 30721, 210952, 208752, 266524, 161811, 222781, 71621, 101981,
    107404, 43172, 222989, 17998, 132231, 138733, 310711, 161421, 290980, 112330, 70857, 123303,
    285693, 107339, 40062, 255670, 255715, 211934, 95963, 179461, 112739, 190370, 41186, 51180,
    294385, 295408, 305350, 201819, 316598, 253830, 432077, 191318, 375520, 296226, 424366,
    264551, 281837, 297667, 333225]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [285602, 10230, 26689, 45775, 149, 27263, 300210, 34497, 27164, 105, 486, 128537, 124492, 43709,
    27300, 299007, 107168, 38887, 39489, 355270, 124537, 104089, 142111, 37740, 44029, 196131,
    34988, 94327, 49288, 44554, 10736, 36002, 12301, 27937, 68497, 210952, 269913, 160800, 170259,
    131921, 3172, 132231, 304645, 35027, 368545, 53844, 42640, 49916, 299112, 123186, 80427,
    11532, 287448, 303974, 97355, 130424, 123303, 35339, 285693, 243715, 107339, 255713, 304710,
    96683, 179461, 127444, 15058, 101981, 55739, 198699, 97940, 292947, 301939, 64228, 53146,
    188534, 4852, 291688, 38536, 18742, 242489, 221622, 432077, 310380, 423162, 177625, 363885,
    224398, 21889, 155412, 369974, 90583, 194912, 8952, 269277, 375627, 424469, 91604, 42086]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [285602, 69737, 34322, 239547, 64448, 9955, 260267, 34505, 27263, 105, 100780, 107168, 111563,
    142111, 221954, 108796, 157826, 69875, 39489, 44576, 104089, 49288, 27804, 108382, 289969,
    42659, 64491, 293182, 279276, 299112, 196131, 36002, 39557, 95534, 104547, 108762, 95357,
    49916, 10936, 158905, 208752, 266524, 327126, 303974, 112416, 222781, 107404, 190370, 43172,
    222989, 132231, 138733, 53844, 290980, 27937, 35117, 320596, 35339, 12844, 128774, 228341,
    107339, 95963, 50632, 300445, 236783, 112739, 102056, 40282, 73764, 55145, 368312, 64228,
    46539, 4809, 4852, 187630, 291688, 41186, 30284, 348834, 118365, 295408, 86405, 408744,
    432077, 363885, 224335, 299651, 198286, 296998, 302210, 155412, 427168, 269277, 307772]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [69647, 102994, 26665, 9955, 157744, 48813, 26689, 34505, 10091, 107781, 301584, 78866, 314906,
    64491, 155, 103063, 111537, 260689, 397, 34620, 63175, 69673, 27164, 63162, 10395, 34490,
    26752, 34667, 142076, 44554, 45185, 107092, 69737, 26925, 125487, 48513, 479, 268024, 195245,
    64155, 198486, 11696, 157964, 45869, 300229, 79457, 79473, 195227, 10563, 43589, 104089,
    221954, 68497, 42523, 299007, 44580, 27506, 79410, 841, 266524, 138733, 10601, 79400, 260920,
    68517, 208752, 317565, 115691, 217582, 217729, 80554, 101571, 269913, 189481, 369460, 129992,
    52883, 101088, 61722, 70560, 95023, 39557, 107124, 42659, 288020, 161811, 42592, 95321, 44029,
    28505, 1181, 79627, 115829, 266641, 94643, 259361, 11899, 319325, 314940, 150495, 70473,
    150365, 129529, 299071, 161421, 11689, 129971, 30721, 115768, 68535, 44767, 52640, 252755,
    34988, 112049, 293949, 27937, 158905, 70513, 111849, 44104, 53718, 137018, 400907, 167352,
    212015, 41186, 10367, 368545, 72783, 49892, 300358, 45233, 107982, 79646, 198324, 293230,
    170656, 14720, 54773, 269991, 140068, 375453, 211788, 45485, 107339, 325741, 239816, 71924,
    280786, 73057, 223309, 142262, 151556, 143308, 279662, 4239, 236838, 16757, 132098, 63421,
    29189, 388273, 181217, 128496, 35416, 80427, 299011, 28730, 287448, 12610, 54187, 222717,
    254922, 142884, 123556, 123303, 81840, 300373, 179371, 12805, 253955, 294176, 179437, 63350,
    186688, 40062, 2973, 255670, 72028, 149152, 303187, 117466, 211934, 55714, 248287, 223006,
    50875, 15233, 310249, 105032, 181681, 267071, 158777, 43251, 142409, 105074, 315033, 152665,
    56027, 132289, 51180, 123446, 294385, 143657, 220446, 123468, 64789, 38103, 150853, 299112,
    151023, 115912, 281645, 70857, 39879, 79806, 101647, 105313, 127502, 303975, 28743, 96192,
    188313, 322520, 302499, 1907, 180572, 253875, 222781, 285693, 180356, 67120, 223187, 250287,
    81964, 201623, 82046, 209110, 299455, 116302, 198516, 169681, 188444, 82311, 73010, 82354,
    97641, 73097, 67457, 80879, 80891, 179461, 140378, 302320, 95600, 273019, 322611, 241244,
    84556, 107404, 170810, 325287, 190378, 243867, 226934, 412968, 320665, 17998, 152475, 61937,
    62312, 46971, 105604, 197661, 159363, 270412, 4571, 212336, 3283, 30234, 15705, 262166,
    282596, 162372, 84110, 302673, 117264, 109973, 137667, 36856, 240524, 158895, 309255, 98399,
    113571, 228141, 237039, 171572, 177575, 258551, 196809, 248083, 86490, 5908, 310952, 309394,
    213346, 315219, 365727, 355507, 182255, 133411, 244742, 253830, 244788, 311295, 188679,
    133466, 191087, 191088, 310793, 357961, 274386, 133537, 19713, 67722, 182649, 191318, 327768,
    237840, 62633, 313503, 87624, 389912, 341620, 302380, 296226, 330832, 296272, 159734, 153911,
    364531, 110685, 58535, 278408, 315382, 313837, 194821, 59123, 173272, 372473, 22446, 155440,
    324329, 367864, 315915, 23028, 369974, 372313, 405118, 192717, 372345, 174059, 358774, 195052,
    336620, 174147, 23746, 174265, 41995, 186573, 351586, 276664, 99885, 248144, 297667, 420596,
    333225, 315624, 365045, 156604, 77347, 315455, 415530, 284221, 276897, 216487, 371025, 301718,
    216577, 246615, 406321, 388788, 216756, 388101, 335468, 284396, 25534, 378683, 298304, 375577,
    157226, 413662, 404756, 315536, 301519, 317442, 265885, 141773, 34092, 266112, 100477, 399579,
    100495, 423476, 254638, 220076, 26398, 233458, 371366, 302970]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [315669, 26617, 93971, 303, 52613, 94228, 10473, 10232, 42540, 44637, 157826, 94048, 205427,
    69875, 293781, 303877, 79378, 103011, 10650, 78926, 94014, 303769, 764, 136296, 39433, 53608,
    53636, 331584, 330953, 11495, 189545, 28544, 36016, 270368, 68245, 293182, 266382, 129455,
    80081, 11254, 260897, 179236, 258414, 272401, 49110, 272028, 64613, 315696, 107105, 28050,
    43907, 310441, 266477, 180420, 240487, 112416, 12363, 35527, 304326, 143348, 84839, 31507,
    143664, 252749, 64038, 179225, 112497, 1377, 28512, 28095, 286832, 193461, 112330, 272419,
    235289, 198476, 335509, 109675, 49732, 290125, 315712, 229469, 168912, 242315, 242425, 55744,
    65138, 73738, 16918, 248039, 291607, 105697, 193776, 85749, 252910, 273231, 44324, 151946,
    152959, 107565, 85546, 5276, 315786, 221641, 271074, 182664, 315829, 411325, 374928, 358497,
    416939, 315941, 238746, 430932, 25763, 93020, 430854]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [69606, 195208, 160675, 69618, 44637, 303, 69875, 66776, 63112, 10232, 217471, 308, 42541,
    115400, 94234, 128537, 293781, 205395, 139954, 45719, 53452, 269869, 279562, 100740, 53636,
    64060, 148673, 277848, 272401, 181267, 64448, 53608, 35397, 907, 285984, 107105, 80078,
    303062, 180420, 2547, 2600, 67429, 72048, 103703, 143348, 4275, 14489, 211008, 291607, 80081,
    290980, 70980, 267674, 111329, 208853, 240487, 12363, 205728, 54241, 221125, 35527, 186375,
    71281, 169168, 294223, 113078, 226827, 38040, 294083, 299487, 71457, 163429, 159207, 268671,
    4254, 16787, 5446, 180676, 43220, 346772, 73763, 201289, 201296, 84935, 116581, 118172,
    138863, 200721, 107565, 150126, 315148, 126601, 6764, 411325, 154155, 424344, 89579, 416939,
    340788, 361209, 297792, 389328, 121797, 227577, 269787, 26210, 129653, 302977]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [69606, 160675, 94215, 44637, 94062, 303, 63112, 217471, 10232, 42541, 308, 293781, 94234,
    128537, 53452, 64060, 277848, 271397, 907, 78926, 100740, 53636, 303769, 266574, 35397, 40537,
    193461, 31881, 285984, 28050, 80081, 150869, 198476, 180420, 12363, 2600, 169168, 104710,
    67429, 136494, 72048, 168912, 95932, 15058, 211008, 291607, 255815, 340803, 150126, 286832,
    1652, 109675, 208853, 240487, 143055, 205728, 96276, 221125, 35527, 186375, 294223, 229469,
    107372, 168543, 176056, 294083, 228214, 170731, 71457, 381195, 72308, 4254, 16787, 117738,
    162272, 180676, 43220, 31340, 84839, 73763, 248039, 30140, 115124, 273182, 371591, 84935,
    159598, 428587, 182664, 126601, 296450, 306212, 405944, 424344, 22370, 410258, 416939, 269284,
    297792, 121797, 299811, 227577, 315941, 204558, 26210, 26281, 383453]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [48213, 315669, 26617, 105, 160675, 66776, 94228, 38869, 10473, 239547, 112121, 44637, 157826,
    100780, 315968, 69875, 303877, 64448, 100663, 260729, 78926, 53452, 303769, 10650, 139954,
    39433, 269869, 270368, 94014, 53608, 148687, 79378, 94578, 80561, 94622, 36016, 49110, 268083,
    293182, 64613, 331584, 249574, 129455, 28050, 179236, 258414, 242274, 405396, 262039, 267658,
    80081, 63280, 28544, 80078, 193926, 112416, 103703, 304326, 143348, 65138, 4254, 229522,
    84839, 201296, 4746, 164342, 315696, 107105, 128638, 11126, 112497, 266477, 286832, 284659,
    235289, 112415, 12363, 49732, 221125, 290125, 315712, 229469, 71946, 351901, 181267, 127604,
    55744, 16787, 84774, 73738, 16918, 201289, 14489, 17035, 126295, 31507, 85749, 85016, 151946,
    147512, 143664, 201463, 107565, 150126, 86405, 315204, 145341, 126601, 418797, 318205, 58323,
    429172, 315941, 134706, 25436, 93020]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [53383, 93951, 69647, 93971, 69659, 93932, 26689, 34497, 103011, 10091, 45775, 27164, 10230,
    293743, 499, 34667, 284596, 64038, 52613, 45185, 155, 94048, 44554, 63162, 68244, 26925,
    44580, 43709, 111537, 161391, 27138, 42674, 94327, 299007, 303752, 107092, 27632, 303769,
    53636, 79314, 266382, 157964, 79378, 303877, 161421, 79473, 302495, 100881, 179225, 49613,
    39433, 277848, 294016, 310441, 61734, 112330, 28703, 112203, 161811, 129971, 220362, 868,
    95293, 95081, 104089, 44029, 68497, 61722, 80427, 269913, 260897, 229282, 28095, 27937, 52883,
    115728, 221087, 11199, 252755, 45940, 272305, 70670, 95321, 115778, 129992, 68517, 355270,
    268054, 272042, 28050, 368545, 64789, 299112, 1652, 104618, 335509, 2322, 72991, 239816,
    67457, 273627, 68477, 35056, 193461, 142806, 79806, 287448, 198476, 272050, 96192, 240487,
    12363, 80756, 143055, 81118, 142884, 82015, 229469, 161922, 240964, 253973, 170731, 223662,
    277966, 116454, 152225, 218250, 127444, 15058, 170259, 117609, 117635, 107404, 117738, 161983,
    255815, 132231, 41186, 67327, 85546, 115747, 266641, 42990, 69396, 130132, 54773, 169843,
    104801, 229408, 222781, 13761, 180356, 2659, 243715, 178127, 360449, 2914, 2973, 73025,
    130048, 242315, 72155, 117466, 72282, 304409, 101981, 110120, 241245, 97733, 239870, 170810,
    124728, 300118, 223006, 181444, 41038, 185992, 68716, 84839, 73763, 260280, 250385, 5482,
    291607, 158777, 249534, 131112, 252910, 304543, 288115, 44324, 132289, 255953, 206723, 84110,
    302673, 47150, 117264, 29189, 29220, 153559, 388273, 137667, 5116, 181635, 294748, 334914,
    5276, 153587, 309255, 153612, 140577, 113571, 12194, 70513, 70849, 28569, 268130, 180506,
    97355, 260089, 109675, 254675, 229376, 123303, 223187, 4010, 299455, 40062, 338082, 255713,
    188434, 142953, 71969, 168912, 97641, 381195, 130517, 116787, 233846, 243814, 40188, 236758,
    179461, 211943, 282461, 163187, 113142, 107424, 302627, 97848, 304438, 211956, 362068, 50815,
    181415, 279662, 218024, 73650, 66573, 118076, 144031, 190151, 105032, 180676, 105604, 252793,
    197501, 206021, 400136, 73885, 3283, 53146, 144125, 212371, 273231, 131136, 30254, 139166,
    171115, 117308, 305007, 387572, 368323, 348888, 196759, 195512, 86320, 405692, 258540, 171627,
    18742, 244551, 242489, 106027, 221641, 365650, 428347, 309394, 69491, 315200, 255345, 262785,
    355507, 323055, 305404, 295610, 309501, 310380, 258651, 32218, 428904, 19635, 271074, 296031,
    311752, 67722, 182664, 191318, 62663, 103906, 399764, 106235, 315829, 361296, 377917, 228647,
    296842, 59123, 120225, 391822, 405351, 296998, 309910, 306965, 166206, 8497, 369974, 405118,
    303428, 358659, 121035, 108656, 351586, 297667, 310061, 315624, 220731, 297770, 423592,
    284221, 299811, 104011, 276897, 69317, 134970, 25534, 66116, 92580, 148512, 157226, 404756,
    25763, 301519, 265885, 351540, 93022, 34092, 302128, 135966, 26210, 61434, 252698, 26301,
    383453]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [3, 285602, 34395, 26654, 27263, 161799, 48813, 10473, 42540, 27124, 10395, 412, 78948, 27300,
    27624, 205427, 310419, 128496, 160746, 107781, 357729, 94661, 12102, 94318, 300210, 27788,
    163747, 298971, 211520, 974, 128537, 479, 53608, 94959, 754, 53829, 319325, 293783, 39489,
    147420, 210952, 94633, 124537, 158050, 189492, 49151, 100760, 772, 107105, 12301, 107982,
    11042, 160800, 200059, 189676, 170692, 43676, 35027, 53846, 38103, 95620, 11495, 43744,
    151035, 311100, 112049, 130110, 112945, 269991, 61902, 286960, 169977, 73383, 279914, 16940,
    104298, 136331, 293949, 260920, 12209, 39134, 158372, 123186, 49644, 79949, 79631, 66980,
    1786, 123217, 260855, 13432, 193518, 199811, 81755, 236480, 46752, 180582, 139376, 266949,
    211788, 49172, 179449, 13944, 229476, 302605, 351870, 71914, 304710, 96683, 212204, 280812,
    181648, 29959, 113155, 316153, 55739, 243867, 211996, 159325, 3172, 301939, 64197, 371591,
    4624, 315033, 102224, 85101, 294975, 152959, 383030, 250782, 287016, 218578, 362316, 292542,
    331765, 393652, 295408, 148055, 374136, 310952, 410827, 372461, 423162, 305477, 177625,
    394497, 367502, 355617, 287843, 118955, 363885, 364184, 330832, 416455, 370847, 296503,
    306823, 317381, 120512, 329088, 365045]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [69606, 102994, 9955, 34612, 63112, 161795, 94215, 397, 64155, 195245, 268024, 26911, 217471,
    107781, 27788, 129664, 10395, 128496, 259172, 45757, 34490, 285984, 64060, 64501, 128537,
    48513, 266574, 69737, 293781, 160746, 27745, 69673, 78866, 125498, 10601, 198486, 10563,
    115818, 369460, 108829, 79410, 27929, 907, 319325, 42592, 64491, 310711, 129529, 299071,
    11689, 1181, 107982, 115768, 70560, 208752, 311090, 94643, 223320, 260920, 217729, 49892,
    101571, 150869, 101088, 79627, 11696, 123256, 293875, 272162, 198324, 39067, 112049, 293230,
    208853, 140068, 107339, 14025, 151364, 277890, 261112, 13385, 72586, 30140, 115124, 341147,
    293949, 72783, 53829, 79718, 45233, 79646, 115829, 39557, 260855, 44104, 52640, 64828, 112415,
    170656, 188313, 46752, 205728, 179371, 12805, 330276, 211788, 294176, 35527, 179437, 266960,
    285510, 169681, 186688, 71908, 71924, 73010, 73057, 142262, 95932, 130210, 286960, 280802,
    29967, 322611, 236825, 302173, 299540, 412968, 236838, 40950, 229522, 62312, 46971, 273182,
    41100, 309107, 371591, 84935, 36596, 51180, 162372, 51195, 152960, 294389, 220446, 40512,
    181217, 177575, 145023, 374136, 310952, 213346, 402030, 133466, 62633, 87624, 134043, 330832,
    153911, 370847, 356753, 220698, 398574, 372313, 248144, 333225, 365045, 297792, 315455,
    121797, 204505, 122333, 378683, 37440, 277774, 26398, 371366, 78737, 334238, 142715]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [66783, 34395, 26654, 27266, 63112, 26994, 34612, 270368, 129678, 69762, 161799, 285984, 27300,
    397, 42540, 27788, 217471, 78803, 26911, 300220, 163747, 205386, 128537, 28032, 412, 157875,
    64060, 34490, 94318, 34459, 293781, 259172, 357729, 754, 266574, 39462, 26939, 100760, 199486,
    128617, 27745, 64491, 125498, 10601, 100962, 198486, 222487, 79410, 280753, 94531, 53829,
    211520, 53809, 49358, 1181, 101088, 35306, 64739, 49151, 80746, 78866, 37859, 27929, 64783,
    136331, 12301, 11689, 123186, 150869, 210952, 1786, 311090, 52640, 385135, 289940, 108829,
    27597, 208853, 53976, 49636, 70560, 11416, 48919, 66980, 123217, 151050, 235289, 160746,
    180315, 270397, 142847, 136968, 330276, 179449, 14025, 55691, 35657, 261112, 13385, 304710,
    29959, 279914, 164303, 72586, 139121, 62539, 136925, 228071, 70589, 28467, 12209, 72783,
    79718, 28512, 30721, 11495, 123256, 70998, 39557, 260855, 28730, 198324, 105313, 96144,
    116045, 81755, 35527, 127429, 95732, 71810, 82030, 82175, 71908, 236451, 95932, 161961,
    130537, 304307, 280802, 55739, 236825, 73498, 40950, 167490, 46219, 16940, 64197, 273182,
    371591, 4624, 159427, 36596, 30213, 132305, 51195, 152960, 200719, 17714, 383026, 170613,
    287016, 244426, 196714, 139619, 145023, 374136, 410827, 397569, 355617, 87624, 134043, 118955,
    364184, 416455, 343987, 317481, 271913, 216353, 297792, 315455, 156771, 122333, 205140,
    139264, 128446, 334238]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [157744, 9955, 34395, 103063, 48813, 270368, 63175, 44637, 397, 26752, 195245, 27124, 10473,
    42540, 268024, 300210, 107781, 210952, 34490, 293781, 69737, 205427, 43676, 64155, 27624,
    10395, 260689, 78948, 142111, 357729, 11254, 160746, 69673, 285647, 221954, 764, 330953,
    108762, 43589, 100760, 1181, 158905, 11495, 266524, 272028, 94318, 64491, 53608, 27506,
    107105, 45869, 300229, 101088, 79627, 189545, 189492, 319325, 42592, 180348, 10367, 479,
    138733, 10563, 293949, 260920, 129529, 11689, 111849, 107982, 70560, 311100, 107124, 112739,
    383030, 79410, 331584, 28512, 79949, 115768, 28544, 208752, 44104, 112049, 11823, 293230,
    142847, 269991, 140068, 266960, 62228, 39744, 151556, 35682, 211934, 181648, 15233, 159363,
    273182, 56027, 51180, 132780, 107565, 128496, 310711, 104298, 35416, 72783, 11042, 151035,
    39557, 101647, 28730, 188313, 254922, 68425, 266949, 179371, 71621, 211788, 49172, 43978,
    179437, 107339, 198516, 169681, 199866, 73010, 139092, 30980, 140611, 161961, 127846, 286960,
    14437, 316153, 170041, 190370, 243867, 412968, 236852, 61937, 62312, 46971, 241361, 64197,
    315739, 315033, 190232, 102224, 412513, 152959, 97153, 51195, 294385, 208310, 98399, 287016,
    218578, 177575, 148055, 305362, 310952, 6108, 253830, 133466, 310793, 274386, 133537, 355617,
    305845, 374212, 87624, 375520, 396925, 330832, 153911, 356753, 426478, 372313, 238500, 41995,
    424469, 333225, 365045, 315455, 331465, 408221, 122333, 363661, 430854, 62934, 122822, 423476,
    37440, 235659, 78739, 142715]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [315669, 26617, 157744, 48213, 48813, 9955, 34505, 105, 103063, 94228, 269869, 64491, 48883,
    10091, 27164, 100780, 69673, 111537, 26752, 239547, 260689, 397, 68245, 64448, 69737, 111322,
    10473, 44637, 34707, 10395, 142076, 315968, 107092, 112121, 157826, 107781, 42523, 125487,
    44576, 38869, 64038, 63162, 69875, 63175, 268024, 479, 94014, 78926, 79495, 27124, 104089,
    303877, 64613, 45869, 139954, 331584, 129455, 300229, 266524, 242274, 270368, 128496, 10367,
    142111, 293182, 79400, 68517, 45305, 43857, 303769, 104298, 764, 249574, 10650, 129993,
    189481, 235289, 42659, 39583, 285647, 79378, 310711, 179225, 266641, 179236, 49110, 217582,
    39433, 70473, 293762, 138733, 148687, 228031, 107105, 80554, 289969, 161811, 268083, 115691,
    221954, 28050, 112497, 35084, 158905, 310441, 94622, 158151, 11199, 258414, 42592, 43589,
    53608, 27804, 101543, 290980, 129971, 27937, 63280, 79627, 70560, 36016, 95534, 53718, 208717,
    319325, 80081, 11126, 72783, 43915, 80561, 11042, 115760, 68535, 11254, 12163, 293230, 112416,
    304175, 142133, 107339, 39744, 4746, 315696, 293949, 294016, 38103, 10936, 150853, 299112,
    30721, 111849, 286832, 189545, 44767, 39557, 44104, 252755, 49129, 112049, 103421, 357486,
    180348, 269991, 222717, 320596, 80756, 375453, 243597, 211788, 220510, 72991, 255670, 13170,
    116454, 262039, 143348, 65138, 223006, 236838, 16757, 132098, 5572, 46539, 260920, 128638,
    108762, 49892, 1105, 125760, 79949, 28544, 193926, 130110, 314956, 253875, 142884, 222781,
    200950, 151427, 49172, 67120, 201019, 329647, 82175, 161922, 188444, 162076, 54908, 13198,
    209560, 211934, 218248, 14381, 162156, 302320, 273019, 101981, 241244, 163187, 112739, 107404,
    304326, 50741, 175933, 43172, 222989, 15233, 218318, 310249, 84839, 159363, 43251, 268430,
    126295, 31507, 85749, 315033, 85016, 151946, 151961, 132231, 41186, 30254, 47033, 302677,
    144539, 143664, 107565, 181217, 28512, 260868, 53998, 28360, 266477, 151023, 272419, 39879,
    268140, 303975, 13520, 188315, 124959, 322520, 1907, 206266, 111371, 81831, 45312, 49732,
    12844, 128774, 81257, 291635, 285693, 303987, 290125, 54140, 343933, 62214, 166306, 315712,
    229469, 300418, 255715, 63245, 280786, 303187, 97641, 73097, 242315, 242425, 35682, 36431,
    50632, 375274, 300445, 181648, 83127, 229891, 17859, 129187, 322611, 84556, 239870, 151670,
    178272, 300455, 143308, 211956, 170041, 73420, 176135, 55744, 243867, 348518, 412968, 118057,
    73636, 316710, 61937, 73738, 201253, 16918, 46971, 105604, 197661, 64197, 368312, 201296,
    312204, 17035, 143451, 28646, 15705, 51180, 282596, 161631, 316182, 171115, 294385, 143657,
    220446, 123468, 137667, 285454, 149093, 334918, 45607, 316732, 153587, 300748, 331734, 250893,
    392146, 410957, 218656, 295408, 86405, 56726, 427884, 110442, 365637, 375862, 247301, 282961,
    316253, 310952, 201819, 274231, 331847, 315204, 6108, 315232, 182255, 19075, 323034, 311295,
    432077, 401102, 191123, 274390, 391672, 133537, 138013, 36957, 410143, 106235, 87820, 20613,
    327811, 330832, 296272, 415122, 227208, 119107, 364531, 358343, 231055, 110685, 318205,
    424366, 374928, 58535, 401383, 397079, 225032, 22446, 285590, 120213, 173454, 378504, 275942,
    416939, 336393, 315915, 372313, 427168, 430321, 192717, 332989, 372345, 270539, 174059, 41995,
    297667, 204227, 91457, 333225, 307772, 315941, 246615, 232781, 134706, 430932, 292065, 25534,
    135062, 175122, 424630, 252602, 52282, 157226, 404756, 301519, 93020, 62934, 157422]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [3, 34322, 34395, 93932, 161391, 52613, 93971, 34447, 109442, 27138, 161218, 107835, 205469,
    68234, 49255, 111563, 78948, 45185, 10491, 303752, 160746, 27788, 357729, 43676, 39134,
    266506, 63129, 310419, 210739, 195219, 298971, 279276, 95357, 35117, 112203, 69803, 100760,
    64061, 179927, 12122, 35056, 196131, 115728, 104547, 97442, 271515, 95886, 53536, 95321,
    28703, 260897, 39446, 357752, 128646, 228341, 201055, 338082, 351870, 147676, 72308, 82559,
    301919, 50795, 181415, 17998, 212542, 4336, 66803, 248039, 143506, 187630, 164357, 147512,
    85546, 5276, 330001, 18179, 317881, 393652, 5844, 305350, 415953, 408744, 315829, 418776,
    299651, 418797, 306740, 302210, 335065, 317014]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [69647, 26689, 102994, 66776, 26665, 123048, 34667, 34620, 301592, 10491, 53452, 109442, 100663,
    48513, 34490, 45185, 39446, 195245, 35056, 11696, 266506, 80078, 195227, 211460, 150365,
    368545, 80291, 299007, 79457, 95321, 267658, 217729, 3702, 104626, 300373, 169681, 95886,
    103703, 63421, 164342, 56025, 30675, 35416, 28505, 63277, 101088, 284659, 287448, 150495,
    170656, 54773, 46297, 180491, 12805, 45485, 13781, 81964, 40062, 71969, 239851, 351922, 17998,
    105032, 62312, 14489, 270412, 267071, 3283, 147512, 162372, 150126, 208322, 237039, 171572,
    19713, 133848, 182864, 296226, 418797, 58323, 235583, 278408, 316959, 166172, 22377, 337740,
    23028, 405118, 335065, 248144, 216577, 422786, 284396, 315536, 34092, 165793]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [69647, 26689, 93932, 102994, 93971, 161391, 52613, 34447, 123048, 303752, 45185, 34667, 109442,
    78948, 195245, 68497, 103011, 111563, 27624, 43676, 27506, 330953, 357729, 35056, 28703,
    112203, 160746, 34490, 27138, 210739, 195227, 298971, 368545, 1181, 260897, 39319, 239816,
    26925, 299007, 179927, 150365, 161421, 11495, 61722, 974, 34988, 223187, 301919, 273231,
    100752, 49644, 101088, 193461, 311100, 240487, 12363, 54773, 140068, 220148, 81964, 40062,
    338082, 71969, 348670, 72308, 248287, 50795, 181415, 351922, 17998, 4336, 248039, 3283,
    147512, 85546, 63493, 5276, 208322, 253830, 103906, 315829, 296226, 396925, 405118, 287395,
    289374, 248144, 238746, 284396, 34092]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [102994, 66776, 310124, 93971, 123048, 161218, 52613, 34447, 68234, 34620, 45185, 109442,
    301592, 10491, 69803, 205469, 78948, 310419, 53452, 111563, 103011, 195245, 94320, 26741,
    253609, 100663, 357729, 27788, 43676, 150365, 279276, 266506, 368545, 35117, 61722, 195219,
    179927, 298971, 12122, 3702, 101088, 28703, 63323, 39319, 150495, 128646, 151392, 300373,
    271515, 81932, 55672, 95886, 14145, 94048, 100752, 64162, 63277, 49644, 311100, 972, 104547,
    39446, 29341, 357752, 104626, 46297, 180491, 13781, 81964, 71969, 103703, 227823, 255325,
    178963, 72308, 72366, 130817, 4336, 66811, 40330, 14489, 178338, 143506, 164357, 147512,
    260634, 305350, 415953, 133848, 234238, 418776, 299651, 254380, 418797, 253216, 235583,
    220269, 22377, 257212, 302210, 337740, 289374, 184277, 335065, 317014, 307827, 189424, 216577,
    422786, 386957, 238886]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,7,7) (0,1,1) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,5,5) (0,1,1) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,7,5) (0,1,1) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,5,7) (0,1,1) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (4,1,2) (4,3,3) (0,1,1) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,3,3) (0,1,1) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,1,1) (0,1,1) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,3,1) (0,1,1) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,1,3) (0,1,1) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (4,1,2) (4,1,1) (0,1,1) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,7,3) (0,1,1) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,5,1) (0,1,1) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,7,1) (0,1,1) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,5,3) (0,1,1) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (4,1,2) (4,3,1) (0,1,1) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,3,7) (0,1,1) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,1,5) (0,1,1) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,3,5) (0,1,1) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,1,7) (0,1,1) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (4,1,2) (4,1,3) (0,1,1) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (4,1,2) (2,1,1) (0,1,1) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-1,-1) (0,1,1) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-3,-3) (0,1,1) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-1,-3) (0,1,1) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-3,-1) (0,1,1) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (4,1,2) (4,-1,-1) (0,1,1) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-5,-5) (0,1,1) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-7,-7) (0,1,1) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-5,-7) (0,1,1) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-7,-5) (0,1,1) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (4,1,2) (4,-3,-3) (0,1,1) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-1,-5) (0,1,1) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-3,-7) (0,1,1) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-1,-7) (0,1,1) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-3,-5) (0,1,1) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (4,1,2) (4,-1,-3) (0,1,1) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-5,-1) (0,1,1) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-7,-3) (0,1,1) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-5,-3) (0,1,1) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-7,-1) (0,1,1) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (4,1,2) (4,-3,-1) (0,1,1) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (4,1,2) (2,-1,-1) (0,1,1) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,7,-1) (0,1,1) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,5,-3) (0,1,1) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,7,-3) (0,1,1) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,5,-1) (0,1,1) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (4,1,2) (4,3,-1) (0,1,1) R09.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,3,-5) (0,1,1) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,1,-7) (0,1,1) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,3,-7) (0,1,1) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,1,-5) (0,1,1) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (4,1,2) (4,1,-3) (0,1,1) R09.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,7,-5) (0,1,1) R09.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,5,-7) (0,1,1) R09.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,7,-7) (0,1,1) R09.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,5,-5) (0,1,1) R09.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (4,1,2) (4,3,-3) (0,1,1) R09.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,3,-1) (0,1,1) R09.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,1,-3) (0,1,1) R09.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,3,-3) (0,1,1) R09.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,1,-1) (0,1,1) R09.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (4,1,2) (4,1,-1) (0,1,1) R09.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (4,1,2) (2,1,-1) (0,1,1) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-1,7) (0,1,1) R09.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-3,5) (0,1,1) R09.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-1,5) (0,1,1) R09.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-3,7) (0,1,1) R09.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (4,1,2) (4,-1,3) (0,1,1) R09.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-5,3) (0,1,1) R09.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-7,1) (0,1,1) R09.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-5,1) (0,1,1) R09.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-7,3) (0,1,1) R09.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (4,1,2) (4,-3,1) (0,1,1) R09.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-1,3) (0,1,1) R09.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-3,1) (0,1,1) R09.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-1,1) (0,1,1) R09.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-3,3) (0,1,1) R09.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (4,1,2) (4,-1,1) (0,1,1) R09.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-5,7) (0,1,1) R09.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-7,5) (0,1,1) R09.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-5,5) (0,1,1) R09.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (4,1,2) (8,-7,7) (0,1,1) R09.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (4,1,2) (4,-3,3) (0,1,1) R09.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (4,1,2) (2,-1,1) (0,1,1) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,0,0) (0,1,1) R09.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (4,1,2) (1,0,0) (0,1,1) R09.union 0 :=
  done0

end Sun273568.Quad.Geo8.R09.PosX
