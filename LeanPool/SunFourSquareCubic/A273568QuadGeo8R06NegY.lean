/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R06Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R06.NegY
/-- Packed bitset 0 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask0 : Nat := sunMask% [
  "fb5020fa00a0f2f0a0f31139fffffff341a0fa8fa8ff5331f2f020fa88f8fff13ff64466f2f0f0f250f2f2",
  "2328f280f0ffffffff0020f201g10/c8f8f6c464f319b9f20020595951ffffff7119f1f33f73ffffff55fd",
  "d5ff1ff99f9b5115f951ffffffbf195ff55df7f1f9f11159d9f13b51f199f1151f551f1df11119ff53197f",
  "bfbbfb75dd5513fd79111d5f50f062g13/2f262ffffff23f2e6f4ff7effffff00ff62f8f8fafff177f4f46",
  "600f2f208fce2f6f7f602f1f288ffeb0ff06200f1ff0af0669ff8ea44f46622f8fffffffff8df88f80f0ff",
  "10f80f1ff11fffffff04f80f24f04ff3f11f01f00f88ff8ff1f15f44f46f2fff0f0ff80f22f0ffffffff80",
  "f48ff2f22fc4ffff20f20ffafaaf4cff4f00f2af44f446a6222aa32233262e6f2622fffffff2262a2f2222",
  "23f7333222322faaafaff3337f6666e22f3f2aaeaaaffa322ffffff22af22ff22222223ff22f322bfaeff6",
  "6e666222a2ebeaafb6043042857043003b4f0030cffffff20f384f00305ffdffd20f3f4ffabfcff1315f44",
  "74666f7f62043fcf22326g12/2f030420ffff222366bf9b9dffffff300b3ef2030451dd115f1911111b91f",
  "11911ffffff555fd5f1f9111f1b11111911f999ff3f3b77f55df711f9ff115999f53b1391d9f9f33f33fff",
  "f91333fff1319319f999955dd551139bb999999ffffff4c45c55f46c4f454c4ffffffc476c4fc44445f575",
  "f444644fcccfcffddddf6644644f4fc4464e4f4674444c4f4g12/6445ff4e4464ffcfcc4cd4c44c4c6c444",
  "446g288/c8c8a8ffffff110080ff4100ffffff515191f040001f1f19004f00f888g14/46f6f4005080f1a3",
  "048080f0444fff0f80f04001ff0f0120ffffff64c544444c6c00000g145/4ff0100f20101f3080fff0f0ff",
  "ffff0ff080ff62001f3311ffa10cffa8f83f3115ffe4564ff0f40f6880ff23f04fe4f48faf989f20f00f21",
  "ff8faaa8bfa88f7fff7f0f28289fb99940f0f40b20f45f6cf4f020f4ffffff0060f4fca8fc1f33f50f20f4",
  "f8a8fcg12/00f0f489e8fcf077f400a0f6fceffc8f2ff43333ff6664f49fa8fdf4f4f50128fcffffff50c0",
  "0f18901f16849ff191ffffffff11c0fff0840f1f93ff10890fffffff7fb33ff4c44f32ffff10c08ff8e30f",
  "f08fff10ff8f1fc00f548fff37913fff888fffffff54cc6f5fc44f6a6ff22a2ffa722ff2fffff2fffffff2",
  "fff2f22ff33f3ff7332ff2faaffa3f3fffffffffa3ffff227ff2f22ff222eff2666ff6ffffff222fff22ff",
  "f2bfaffa76eff6g12/444645080fcf5000c1f82241ffffff0140c1ffffff1f135922226bfecefd7ff555f4",
  "c44722fff31841c1ff23411090f1119f510f0a41ccfdff0240639fa8cb44c4450508f90000c36068242801",
  "2f1620a4f00024ffffff4040a4f801251f1335ffffffff88fcbf5175f555f762f2f68958bcf02f25888ffc",
  "f44f648f88ac4545ff8a89ec9f88acc4d46400f82c8004f446414f0e014f16018ffec98fffffff86418ff6",
  "21ff3f3f3f06050fffffff7f557ff64d5f06f1ff0645aff6236ff681ffffffff9f111f4701ff06412fdfcd",
  "cfffffff06f92f8f010fc0f020ffffff91f0b0f0f821ffffff8ff0a0f1f820bff33390f020fcf8f8bff135",
  "ffffffa2f2f293f1b1f0fb2082f0f2f0ff208ff02180f9ff8af8ef9ff8a8c4f4f4bff939f0f0a0ff5111ff",
  "fffffff191ff9f11ffffffff51f1ff1111ff1319ff1119ff99f9ff1f15fff5f7fff1f5fff1f1ff77d5ff99",
  "f1ffffffff1111ff91ffff1133ffffffffd555ff5939ff9999ff4110ff4014ff00b1ff0f98ffffffff5199",
  "g20/88f8ff5f57fffffffff2f0ff6090ff6754fff1f1ff8f98ff8010ff23g10/88d9ffffffff88b8ff0010",
  "g145/358c1fb08f1f308c9f30845fffffff348c3f30841ff1b51fffffffb8df9ff3b7g10/8f1f348f5f76f",
  "65fb88f1f30f41ff4f41f309fff30869ff88c9f7cc4ff30c69f308516560001d1911110080f12002ffffff",
  "0140f0ff08f07f33b3410001ff9bf97f7555f5546711f1f11151d5f163080f8ff0232f620f00000301fff3",
  "0024df999955f555f10a2af544454f4f004c44461f2f80f00000ffffff4456e4f040005f575f080200ffff",
  "ff3f1115ffffffd9f9f9024080f023021081f1042f000f00008889g14/54c4440448280000084f60020f00",
  "001ff281ff6322ffffff0f40f0fff88f1f1319ffffffff8ff83f1315ff454ffff0ff9fd999ff33112f90f0",
  "0f0f004f44462ff1ff4ff464ff88f8ffffff3f2a2a0f200fc84030880030fffffff82022ffffff8c40a0ff",
  "ffff9f1333fffffff888f8ff1135fd4467f9f0f18848a0fa236fd9f1ff880f208f40208f01ff8a00209fa8",
  "a8ecc564ae2a2a980820g145/0f0042f800fb8888cf2af26fffffff0c084f0a00fbf9bbd608024f888fc3f",
  "91f5ffffffa0f0f4a8c084f8a3052f80f4ffffff2f80042081ff2a8fa4bf8f8c6fe644b1882c2f8804"]

/-- Packed bitset 1 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask1 : Nat := sunMask% [
  "f24020fa0020f2f0a0f31131fffffff240a0fa8fa8ff1331f2f020fa88f8fff13ff64466f2f0f0f240f0f2",
  "2320f280f0ffffffff0020f201g10/88f8f6c464f31939f20020515951ffffff1119d1f33b73ffffff555d",
  "d5ff19f11f1b5111f951ffffff3f195ff55df7f1f9f11159d1f13b51f199f1111f511f19f11119ff13197f",
  "bfbbfb55dd5511f97911195f40f062g13/2f262ffffff22f2e2f4ff66ffffff00ff62f8f8fa3ff177f4f46",
  "600f0f200f0e2f4f7f600f0f288ffea0ff06200f1ff02f0629ff8ea44f46600f8fffffffff8cf88f80f0ff",
  "00f80f1ff11fffffff04f80f00f00ff1f11f00f00f88ff8ff1f15f44f46f0fff0f0ff80f02f0ffffffff00",
  "f00ff2f22f44ffff20f20ffafaaf4cff4f00f28f44f446262222a22223222a2f2222fffffff2262a2f2222",
  "23f3333222222faaafa3f3337f6666622f2f2aaeaaaff2322ffffff222f22ff22222223ff22f222bfaaff6",
  "6e666222a2aaaaafa604304280304300384f00304ffffff20f384f00304ffdfdd20f3f4ff8bfc3f1315f44",
  "74666f7f62043f4f22326g12/2f030420f3ff222326bf9b9dffffff200b2cf00304515911191911111991f",
  "11911ffffff555dd5f1f9111f1b11111911f999ff3f3b37f55df711f9ff115991f13b111199f1333f33fff",
  "911333bff1319319f999955dd55111939999999ffffff4c44445f44c4f44444ffffff4444c4f444445f575",
  "f444444fcccfcffddddf4444644f4f44444c4f4674444c4f4g12/4445ff464464dfcccc44c444444c6c444",
  "444g288/c8c888ffffff100080ff0000ffffff115191f000001f1311000f00f888g14/44f4f4004080f023",
  "000080f0444fff0f00f00001ff0f0020ffffff44c444444c6c00000g145/4f60000f20001f2080fff0f0ff",
  "ffff0f6080ff20001f3311ff2000ffa8f83f3115ff64460ff0f00f6080ff23f04fe4f48faf880f20f00f21",
  "ff8fa8a89fa88f7ff7770f28289fb9994060f40820f45f64f4f020f4ffffff0060f4f8a8fc1f33f50f20f4",
  "f8a8fcg12/00f0f488e8fcf023f400a0f4cceffc0f2ff43333ff4664f49fa8fcf4e4f40028fcffffff50c0",
  "0f18800f10808ff191ffffffff10c0fff0800f1f93ff10800fffffff3fb33ff4c44f32ffff10c08ff0a30f",
  "f08fff10ff0f1f800f108fff13913f9f888fffffff54cc6f5fc44f626ff22a2ff2322ff2fffff2fffffff2",
  "6ff2f22ff23f3ff3222ff2faaffa3f3ff7ffffff22ffff226ff2f22ff222aff2666ff6ffffff222fff22ff",
  "f2bfaffa66eff6g12/444445080f4f1000c1f00041ffffff0040c1ffffff1f1351222263fcccfd7f5555f4",
  "444722fff30040c1ff23410080f1111f510f0041cccdff0200619f88c944c4450008f90000414040240800",
  "2f1000a4f00024ffffff0040a4f000241f1335ffffffff88fc3f1135f5557722f2f60040a4f02324888ffc",
  "f44f648f88ac4445ff8a88ac9f88ac44c46400f82c0000f446410f0e010f16018ffe898fffffff06418ff6",
  "01ff3f333f06010fffffff7f555ff6454f06f1ff06418ff6230ff681ffffffff1f111f0601ff06012fdfcd",
  "cfffffff06f92f06010fc0f020ffffff90f0a0f0f020ffffff8ff0a0f0f020bff33380f020f8f8f8bff135",
  "ffffffa2f2f291f1b1f0f32080f0f0f0ff208ff02080f1ff8af8af9ff8a8c4f4f49ff939f0f020ff5111ff",
  "fffffff191ff1f11ffffffff51f1ff1111ff1311ff1111ff99f9ff1f15ff55f7fff1f1ff51f1ff7755ff91",
  "f1ffffffff1111ff11ffff1131ffffffffd555ff1939ff9999ff4010ff0010ff0090ff0f10ffffffff5191",
  "g20/88f8ff5555fffffffff0f0ff4090ff6754ff91f1ff8f98ff0010ff23g10/8898ffffffff88b8ff0010",
  "g145/34841fb08f1f308c1f30841fffffff348c1f30841ff1b51fffffffb88f9ff3b77fffffff3f8f1f348",
  "f1f76f45f388f1f30f41ff0f41f309fff30861ff88c9f7cc4ff30869f30841414000191111110080f10000",
  "ffffff0140f0ff00f03f3333010000f999f97f5555f5444611f1f1115191f123000f8ff0232f220f000001",
  "01fff300209f999955d555f10828f544444f4f004c44441f0f80f00000ffffff4444c4f000005f575f0000",
  "00ffffff3f1115ffffff99f9f9004080f023000080f0000f000f00008889g14/44c4440008280000004f40",
  "000f00001ff080ff2222ffffff0f40f0fff88f1f1311ffffffff8ff83f1115ff444ffff0ff9fd999ff3311",
  "0f80f00f0f004f44440ff1ff4ff4649f88f8ffffff2f2a2a0f000fc84020880020fffffff80020ffffff88",
  "40a0ffffff9f1331fffffff888f8bf1135fc4466f8f0f08840a0f8232f9991ff880f208f00208f01ff8a00",
  "209f88a8ccc464aa2a2a880020g144/60c0042f800fb8888cf2af26fffffff0c084f0800fbf9b9d208004f",
  "888fc3f91f5ffffff20f0f420c084f0a3042f80f4ffffff2f80042081ff228f24bf8f8c6fc44420882c2f8",
  "004"]

/-- Packed bitset 2 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask2 : Nat := sunMask% [
  "f35020fa00a0f2f0a0f31139fffffff341a0fa8fa8ff5331f2f020fa88f8fff13ff64466f2f0f0f250f2f2",
  "2328f280f0ffffffff0020f201g10/c8f8f6c464f319b9f20020515951ffffff7119f1f33f73ffffff55fd",
  "d5ff1ff91f1b5115f951ffffff3f195ff55df7f1f9f11159d9f13b51f199f1151f551f1df11119ff53197f",
  "bfbbfb75dd5513fd79111d5f50f062g13/2f262ffffff23f2e6f4ff7effffff00ff62f8f8fafff177f4f46",
  "600f2f200fce2f6f7f602f1f288ffeb0ff06200f1ff02f0669ff8ea44f46622f8fffffffff8df88f80f0ff",
  "10f80f1ff11fffffff04f80f24f04ff3f11f01f00f88ff8ff1f15f44f46f2fff0f0ff80f22f0ffffffff00",
  "f48ff2f22f44ffff20f20ffafaaf4cff4f00f2af44f446262222a32233262e6f2622fffffff2262a2f2222",
  "23f7333222322faaafaff3337f6666e22f3f2aaeaaaffa322ffffff22af22ff22222223ff22f322bfaeff6",
  "6e666222a2ebeaafb6043042857043003b4f0030cffffff20f384f00305ffdffd20f3f4ffabfcff1315f44",
  "74666f7f62043fcf22326g12/2f030420ffff222366bf9b9dffffff300b3ef20304515d115f1911111b91f",
  "11911ffffff555fd5f1f9111f1b11111911f999ff3f3b77f55df711f9ff115999f53b1311d9f9f33f33fff",
  "f91333fff1319319f999955dd551139bb999999ffffff4c45c55f46c4f454c4ffffff4476c4f444445f575",
  "f444644fcccfcffddddf6644644f4fc4464e4f4674444c4f4g12/6445ff464464ffcfcc44d4c4444c6c444",
  "446g288/c8c8a8ffffff110080ff4100ffffff515191f040001f1f19004f00f888g14/46f6f4005080f1a3",
  "040080f0444fff0f80f04001ff0f0120ffffff64c544444c6c00000g145/4ff0100f20101f3080fff0f0ff",
  "ffff0ff080ff62001f3311ff210cffa8f83f3115ff64564ff0f40f6880ff23f04fe4f48faf981f20f00f21",
  "ff8faaa8bfa88f7fff7f0f28289fb99940f0f40b20f45f6cf4f020f4ffffff0060f4fca8fc1f33f50f20f4",
  "f8a8fcg12/00f0f489e8fcf077f400a0f6fceffc0f2ff43333ff6664f49fa8fdf4f4f50128fcffffff50c0",
  "0f18901f16849ff191ffffffff11c0fff0840f1f93ff10890fffffff7fb33ff4c44f32ffff10c08ff0e30f",
  "f08fff10ff8f1fc00f548fff37913fff888fffffff54cc6f5fc44f626ff22a2ffa722ff2fffff2fffffff2",
  "fff2f22ff33f3ff7332ff2faaffa3f3fffffffff23ffff227ff2f22ff222eff2666ff6ffffff222fff22ff",
  "f2bfaffa76eff6g12/444645080fcf5000c1f02241ffffff0140c1ffffff1f135922226bfecefd7ff555f4",
  "c44722fff31041c1ff23411090f1119f510f0a41ccfdff0240639fa8cb44c4450508f90000c36068242801",
  "2f1620a4f00024ffffff4040a4f001251f1335ffffffff88fc3f5175f555f762f2f60158bcf02f25888ffc",
  "f44f648f88ac4545ff8a89ec9f88ac44d46400f82c0004f446414f0e014f16018ffec98fffffff06418ff6",
  "21ff3f3f3f06050fffffff7f557ff64d5f06f1ff0645aff6236ff681ffffffff1f111f4701ff06412fdfcd",
  "cfffffff06f92f0f010fc0f020ffffff91f0b0f0f821ffffff8ff0a0f1f820bff33390f020fcf8f8bff135",
  "ffffffa2f2f293f1b1f0fb2082f0f2f0ff208ff02180f9ff8af8ef9ff8a8c4f4f4bff939f0f0a0ff5111ff",
  "fffffff191ff1f11ffffffff51f1ff1111ff1319ff1119ff99f9ff1f15fff5f7fff1f5fff1f1ff77d5ff99",
  "f1ffffffff1111ff91ffff1133ffffffffd555ff5939ff9999ff4110ff4014ff00b1ff0f98ffffffff5199",
  "g20/88f8ff5f57fffffffff2f0ff6090ff6754fff1f1ff8f98ff8010ff23g10/88d9ffffffff88b8ff0010",
  "g145/358c1fb08f1f308c9f30845fffffff348c3f30841ff1b51fffffffb8df9ff3b7g10/8f1f348f5f76f",
  "65f388f1f30f41ff4f41f309fff30869ff88c9f7cc4ff30c69f308516560001d1911110080f12002ffffff",
  "0140f0ff08f07f33b3410001ff9bf97f7555f5546711f1f11151d5f163080f8ff0232f620f00000301fff3",
  "0024df999955f555f10a2af544454f4f004c44461f2f80f00000ffffff4456e4f040005f575f000200ffff",
  "ff3f1115ffffffd9f9f9024080f023021081f1042f000f00008889g14/54c4440448280000084f60020f00",
  "001ff281ff6322ffffff0f40f0fff88f1f1319ffffffff8ff83f1315ff454ffff0ff9fd999ff33112f90f0",
  "0f0f004f44462ff1ff4ff464ff88f8ffffff3f2a2a0f200fc84030880030fffffff82022ffffff8c40a0ff",
  "ffff9f1333fffffff888f8ff1135fd4467f9f0f18848a0fa236fd9f1ff880f208f40208f01ff8a00209fa8",
  "a8ecc564ae2a2a980820g145/0f0042f800fb8888cf2af26fffffff0c084f0a00fbf9bbd608024f888fc3f",
  "91f5ffffff20f0f420c084f0a3052f80f4ffffff2f80042081ff228fa4bf8f8c6fe64431882c2f8804"]

/-- Packed bitset 3 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask3 : Nat := sunMask% [
  "g289/7f77g14/7f7g11/2eff7ff7eg27/577f2fff2fafff2fffffff7f7fffaffebfff062g15/8g310/674f",
  "ff77efffbbbffff7g11/3cfff230g10/bg10/bfffff775fffffffff73g22/a3ag27/2b7g159/7fffff5fdf",
  "f67ffeffffffff7efffdcceeff5ffffddfdg15/7d5ff4ffffff6feef6fffefffeg15/c6dg22/eceffcfeeg",
  "290/efcg11/dfffffdg11/9fff3f8dffffffffbffcg20/6fffff3fddff7fffff7g37/dfffffffff2fa5g14",
  "8/effff7f77ff77f7fff6f6fffffffff7fffff6f6ff37fbfffffeg26/7ee3ff6ff2fff6f7g14/ag11/efeg",
  "20/7f4f6fbf2fffffdf7g15/6fffff8fefff7f7fff8feg19/efffefffffff3f7f7fffffffefffefffffffb",
  "fbg11/afffff4f7g13/4c4fffffffff795fffdddg10/d1fff184ffff9ffff9d9g16/d5fffffffff0c0fff9",
  "fbg22/ag11/a8g10/eg11/6ff6fbfffaf33ff3fffff6g13/76ff7ff7ffffbbffaffffffffbg10/3ffffff7",
  "ffff7fff6f7fff7fffffeffffffff2g11/affaffeg16/6664ffbafeffff1d3g14/73dfffffffff3ffbfbba",
  "fbg15/df7fffffffb71dfff63f3fffffff9ffdbffea63fdfdg10/aafbg13/2f6e7f66ff6fb37fff73bf7g1",
  "4/73ffff11f7ff13f7g20/57fff2fff6fffdfff06ff7g14/88fefd6dg10/99ffffd5f7fffffff0f6f7feff",
  "cg14/eg14/cg17/ag20/efffffeffag23/9g17/cg11/eg10/4f7fffffff5f7f7fcfcg11/3fffffcfffff7f",
  "ffff9fbg25/7f7f3f0fbf3f7fef7fffffffffag23/4f7fff9fff2faf7ff5f57fffffffff7d7ffdg11/dfff",
  "ff133ffff3fbffdfdg16/7f7g32/b31ffff3g17/777fffb7bffffffff55f7ffffffff11f3ff4g12/9g43/6",
  "fff3f2ff67feg14/c1f2ff23g10/b9fbffffffffeffefffbg149/efffbbffffbfffffffeg15/baeg39/bee",
  "ffffeffffffeg10/effffbag12/eg10/eefffffefffff66fff3b7ff9bb9ffd66g10/67g17/ag16/7g10/d7",
  "fdff96bfffffffffbffffffaa8ffff3g10/bb9ffff77fffeaffffff6fffffeeffe6feff3f9bffccfefffff",
  "fff76efffffffff77ffff9afaffffffffbg17/4f9aff6ffefff7ffffffeeffff6fffa9g16/cdfeff6dffff",
  "ffdg146/dfffefbfffag11/eg49/9fffbfbffaafbg15/affffaag16/eag10/eag151/6ffffffefeg21/cfc",
  "ff7efeg39/cfcffeeg35/dfcfffffffffefefffffef"]

/-- Packed bitset 4 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask4 : Nat := sunMask% [
  "g289/7f77g14/7f7g11/2eff7ff7eg27/577f2fff2fafff2fffffff7f7fffaffebfff062g15/8g310/674f",
  "ff776fffbbbffff7g11/3cfff230g10/bg10/bfffff775fffffffff73g22/a3ag27/2b7g159/7fffff5fdf",
  "f67ffeffffffff7efffdcceeff5ffffddfdg15/7d5ff4ffffff6feef6fffefffeg15/c6dg22/eceffcfeeg",
  "290/efcg11/dfffffdg11/9fff3f85ffffffffbffcg20/6fffff3fddff7fffff7g37/dfffffffff2fa5g14",
  "8/effff7f77ff77f7fff6f6fffffffff7fffff6f6ff37fbfffffeg26/7ee3ff6ff2fff6f7g14/ag11/efeg",
  "20/7f4f6fbf2fffffdf7g15/6fffff8fefff7f7fff8feg19/efffefffffff3f7f7fffffffefffefffffffb",
  "f3g11/afffff4f7g13/4c4fffffffff795fffdddg10/d1fff184ffff9ffff9d9g16/d5fffffffff0c0fff9",
  "f3g22/ag11/a8g10/eg11/6ff6fbfffaf33ff3fffff6g13/76ff7ff7ffffbbffaffffffffbg10/3ffffff7",
  "ffff7fff6f7fff7fffffeffffffff2g11/affaffeg16/6664ffb2feffff1d3g14/73dfffffffff37fbfbba",
  "fbg15/5f7fffffffb71dfff63f3fffffff9ffdbffea63fdfdg10/aafbg13/2f6e7f66ff6fb37fff733f7g1",
  "4/73ffff11f7ff13f7g20/57fff2fff6fffdfff06ff7g14/88fefd65g10/99ffffd5f7fffffff0f6f7feff",
  "cg14/eg14/cg17/ag20/efffffeffag23/9g17/cg11/eg10/4f7fffffff5f7f7fcfcg11/3fffffcfffff7f",
  "ffff9fbg25/7f7f3f0fbf3f7f6f7fffffffff2g23/4f7fff9fff2f2f7ff5f57fffffffff7d7ffdg11/dfff",
  "ff133ffff3fbffdfdg16/7f7g32/b31ffff3g17/777fffb7bffffffff55f7ffffffff11f3ff4g12/9g43/6",
  "fff3f2ff67feg14/c1f2ff23g10/b9fbffffffffeffefffbg149/efffbbffffbfffffffeg15/baeg39/bee",
  "ffffeffffffeg10/effffbag12/eg10/eefffffefffff66fff3b7ff9bb9ffd66g10/67g17/ag16/7g10/d7",
  "7dff963fffffffffbffffffaa8ffff3g10/bb9ffff77fff6affffff6fffffeeff66feff3f9bffccfefffff",
  "fff76efffffffff77ffff9afaffffffffbg17/4f9aff67fefff7ffffffeeffff6fffa9g16/cdfeff6dffff",
  "ffdg146/dfffefbfffag11/eg49/9fffbfbffaafbg15/affffaag16/eag10/eag151/6ffffffefeg21/cfc",
  "ff7efeg39/cfcffeeg35/dfcfffffffffefefffffef"]

/-- Packed bitset 5 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask5 : Nat := sunMask% [
  "g289/7ff7g14/7g17/7ff7eg27/dfff6fff6fefff6fffffff7g13/d77g333/7g11/7g16/7g41/77g23/7g2",
  "8/7g172/77g23/5ffffdg23/4ffffff7ffef6fffffffeg375/7g41/7g219/7g11/7g17/6ff7ffffffffeg2",
  "6/7ff7ff7ff6g57/efefffeg29/efeg11/eg47/eg43/5dcfffffffff7fffffddg16/7feffffdffffdg19/7",
  "fffffffff6f6g99/77ff7ff7g28/7ffffff7ffffffff7f7g18/7g34/7fe7g11/dg34/eg59/dg29/7fff7ff",
  "fefff7g28/7ff7fffff7g25/7fff7fffffffeg24/7g28/ef7g75/efffffeg26/dg40/cg15/dfdg23/7ffff",
  "fdg27/7f7fff4g43/6fffffdfffefeffff5f77g14/dg17/7f7g11/dg16/7f7g33/77ffff7g17/777ffff7f",
  "ffffffff5df7g71/6fffff6ff77feg14/d5f7fff7g25/eg153/eg35/eg41/eg53/efffffefffffeffffff7",
  "g74/dg25/7g17/7fffffeg29/dg22/77g34/7fffff7g24/dg22/7dffffffdg150/efffffeg61/dffffffff",
  "feg289/eg58/"]

/-- Packed bitset 6 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask6 : Nat := sunMask% [
  "g321/efffffffeg27/dg35/efeg15/eg310/eg31/dfffeg65/eg29/eg192/efeg51/eg17/dg649/eg11/eg",
  "32/effeg57/efffffeg23/efffffefeg11/eg23/eg19/eg25/eg21/ddcg16/dg11/dfffffefffffdffffdg",
  "18/ddfffffffffddg42/cg22/effffffffeg26/eg86/effeg17/eeffffefffffffdg17/dg16/eg53/efffd",
  "g13/eg22/eg82/eeg17/eefeg31/efeg149/dg15/dfdg17/eg45/cg19/eg23/cfffffdfffefeffffdg17/d",
  "g11/dg188/eg11/eg17/eg29/eg153/eg35/eg46/effffffeg29/eg11/efffffefffffeg28/eg46/dfffff",
  "deg17/eeg18/dfffffffffeeg29/dg89/dg23/dffffffdg156/eg61/dg27/efffffeg188/eg25/dfffeg41",
  "/dffffeeg35/dfdfffffffffefffffffff"]

/-- Packed bitset 7 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask7 : Nat := sunMask% [
  "g329/eg27/dfffffffffefffeg21/cfeg15/cg312/dg297/dfdffffffeg15/efeg10/dg30/efefffffffeg",
  "15/dfdg23/cfffcg295/cg11/dg23/eg12/dg28/ddg59/dg168/eg17/eg11/eg35/eg57/efffffeg29/efe",
  "g11/eg69/eg21/ddcg10/ddffffdg18/effffdffffffdg17/dfffffffffedcg41/cg167/edg10/ddg34/eg",
  "17/dg11/dg15/dffdffffefffffdg117/eg53/eg151/cg15/dfeg17/eg45/cfffffffeg11/eg23/effffff",
  "fffeffffffdfdg15/dg31/dg93/ddg10/ddg88/ddg17/dg167/eg17/eg17/eg41/eg11/eg29/eg11/eg90/",
  "dg41/dg39/dg59/dfdg28/dg23/dffffffdg156/eg11/eg59/eg23/eg260/dg41/dfdg19/"]

/-- Packed bitset 8 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask8 : Nat := sunMask% [
  "g357/dg35/dg628/5ffff77g23/5g28/5ffffff7feef6g50/effcg293/efeg33/7feg12/eg20/7fffff7g5",
  "9/eg158/77ff77f7fffff7g15/effff77fffffffeg32/7ff6fffeg51/7fef7g11/7g21/efffff7f7fffefe",
  "g31/7f7f7g11/eg27/6f7g13/4dcfffffffff7d5fffddg18/effffdffffffdg17/5fffffffff6f6g75/7ff",
  "f7g19/7ffffff7g28/7g15/7f7g18/7g34/6fe6fffffeffff5d7g33/eg17/df7fffffffff7fffff7f7g21/",
  "dg27/efff7f6fff7fff7fff77ff7g55/7fff6fffffffefff7g20/7g18/7f7fffffffefff7g147/cf7fffff",
  "ffff7f7fdfdg17/efffff7fffffdg27/7f7f7f4fff7fffeg11/eg23/6fffffdfffefff7ffdf77fffffffff",
  "7d7ffdg19/7g11/dg16/7f7g33/77ffff7g17/777ffff7fffffffff5dg10/55g88/d5g185/eg35/eg41/eg",
  "66/efffff7fffffdg94/7g17/7g23/6feff7fffffddg22/77fffffefeg26/7ffeff7ffeg11/efffffffffd",
  "g22/7dffffffdg156/eg61/dfffffffffeg22/eg29/eeg190/eg41/eg53/efffffff"]

/-- Packed bitset 9 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask9 : Nat := sunMask% [
  "g309/efefffffffffafffefffefffffffefffaf8f8fafffffffdfdfffffffff9fffbfefffefbfffffcfffb",
  "fffefeg15/cfffffdfffafafffffffffddg10/99ffbg14/effffecfffffbg11/8ffeg17/ef9fffbg13/89f",
  "faffaffffceg11/bffbffcffffaaffafdg150/cfdfffdfdfffdbbfffeg12/bdfff9bbg10/bffffag11/dfd",
  "fffffffffdbg22/ag29/abbg159/dfdfffdfdfffdffeg14/ccfeg15/efeffffdg16/dfffffffefffeg16/e",
  "dg16/ddffffeefeffeddeg289/dfcfffffffff9fdg17/9dffbf8bffffffffbffbff9f8g21/9fd9ffdg23/d",
  "fdg17/dfffffefff9f99g148/cdfffeadafffffffffefefffffffffddfffeafeffbbfbffeffeffbafag15/",
  "efffff9dbffaffafffefeffffffffaefeg26/aafafff9dbfffcfffbeefffffdg16/ecfffeacg10/affffee",
  "dg15/efcfffffdg15/eefffffbg17/beg23/eg10/9dffffdg11/cafffa8fffff9bfffaabg10/bffffdddff",
  "fffffffbd9fffaebfffbag16/dg12/9cg22/effffbeffafbbg23/eg10/bbffbffefffffbg20/bfbeffffbf",
  "fffffeg11/eg11/bffefffffeg13/dcefff9cfdfff99dbffeeg10/d9dfffffffff9ffffaaafbfedeffffff",
  "fffdfdfffefffff9f9dfffeffffffbfbf99fdbfffefffcfdg11/cdbffccffffaafff9fddbffeeg10/bbg17",
  "/bffffa9ffffbbg10/bdfffffffffdfffffffefef9fbfffaaffffbfffefdeffeffaefefdedg10/bcfeg13/",
  "8edg149/cfffffffffbfbfffdfeg11/dfffffcfefffffbfffffffeg27/bf8fbfefffafafffffffffeg23/c",
  "fefffbfbfcf9feffddg16/dg12/9ffff99bfff9bfbffbbbbfffffbfffffffffdfffffdg16/bbfbffffffff",
  "bg24/dfffffbbbffffffffdfffffdfdfff9fbfffdg13/dg21/dffeffffdg17/dffffffeffffffff9fbefff",
  "ffeg29/eg153/efffbeafffbbffffffeg11/bfffbaag15/bag18/eg10/effffbfag16/eg12/eg11/efffbe",
  "bfffffeffffdfdg21/ceffff8g11/eabfff9bfffffffffddffffdfffff9dbdff9ebg10/efffffaeffffeg1",
  "1/9f9ffffffffbeafffdeg292/decfff9fefaffffffffeefeffffffffeg11/bffbfffffffdeefeffbfbffd",
  "fdfffdfcfffbffbbffaffffbffffffaffafffffeg15/cg15/9edfag145/dfcffffeadg21/cfdffaa8bfffb",
  "bg33/dd9dff8abfffffeg15/eeg11/df9ffffffffbaaffffebbf"]

/-- Packed bitset 10 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask10 : Nat := sunMask% [
  "g321/ag45/bfffbfffffffbfffffefffbfffefeg15/eg11/bfffffffffddg10/9dffbg14/efffffdfffffb",
  "g32/ef9fffbg13/8bffaffeffffdg18/dg10/dg150/cg11/dbbg16/bdfff9bbg27/dg35/ag29/bbg166/df",
  "dffffffeg15/dg53/eg17/dg321/dfdfffffffffdg19/9fffbf9bg38/9g49/dfffffffffdfb9g168/eg20/",
  "bffbfffffeg29/bffaffafffffeg51/cfffbeeg22/eeffffbdg35/cg46/beg23/eg10/dfffffdg16/b9fff",
  "ff9ffffeg18/ddfffffffffbdffffbfbg34/9cg22/effffffffeg134/eefffbeffffffbfbg15/9dfffffff",
  "ffbffffefeg27/9g15/bf9bfdbfffefffdg13/cdbg13/dffdfffeg12/bg17/bffffb9ffffbbg29/efeffff",
  "fffaeffffbfffefffffeffaffefdfdg11/dg15/cg151/dg15/dg13/dfffffdg43/bfafbfffffbg11/eg23/",
  "dfffffbfffcfbffffdg17/dg17/9bbfff9bfbg44/bbfbg39/bfbg95/eg17/eg183/efffbfffffbfffffffe",
  "g15/bbg36/eg10/effffbfeg29/eg23/eg28/eg18/eg27/dfffff9ebg16/ag17/bf9g10/bfffdg294/efff",
  "fbfffaffffffffeg52/dfffffffffbg17/ag330/"]

/-- Packed bitset 11 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask11 : Nat := sunMask% [
  "g321/bg21/ag29/efffefbfffffefffffffffeg25/bfbg40/eg23/bg20/eg20/bffaffeg197/dbbfffeg12",
  "/bdg35/dg33/ag29/bbbg165/dfdfffdg68/eg355/dg19/bdffbfbbg14/bg83/dfb9g153/eg47/bg29/bff",
  "efffffeg38/bg17/eg23/efffffbg16/eeg16/eg84/dfffffdg11/cfffffbg29/dg16/ag23/dg185/befff",
  "fffbffffeg12/bdg20/eg37/bfbf9bfdbfffffffdg14/dbffffffffbbfffdffdg16/bg17/bffffbbg45/ab",
  "ffffbfffefdffffffbffefdg29/cg233/afffffffbg41/bfbfcfbg244/dg222/bg21/bag34/bfbg106/9bg",
  "10/dffffdg30/ag19/9ffffffffbfbg307/effffffffeg34/defffffffbffffffffdg27/ag330/"]

/-- Packed bitset 12 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask12 : Nat := sunMask% [
  "g309/efefffffffffafffefffeg11/af8fafffffffffdg11/9fffbg13/cfffffffefeg15/efffffffffafa",
  "g40/effffeeg65/eg23/effffeg162/dfdfffdbbfffeg12/bdg16/bg28/dbg22/eg29/ebbg159/dfdfffdf",
  "dffffffeg14/eeg17/efeg29/efffeg34/dfffffeeg309/dg19/bdffbfabffffffffbffbffbfeg21/bff9f",
  "fdg23/dg25/efffdffdg153/eadbfffffffffeg16/eafeffffffffeffefffafag21/bdbfffffafffefefff",
  "fffffeefeg27/bfffffbdbffffffffeeg22/eefffeeeg15/eeg41/eg24/eg34/dfffffdg11/ceffffeg10/",
  "aeg16/ddg10/bdffffafffffbeg16/dg185/9efdffffbdfffeg12/bdg14/aeafbfefefffffffffdg11/dg1",
  "5/bf9ffdffffffffdg14/dbfffefffffbfff9ffdbg15/bg17/bg33/dg13/bfffafffffbfffeg11/efdg29/",
  "8g163/bfffdg63/bf8fffffffbg41/bfffcfbfeg152/dg11/dg274/beag11/eg11/bffffeeg15/beg34/bf",
  "ag29/eg11/efffbg12/dfdg22/eg16/eaffffdbfffffffffddg29/eg25/9ffffffffbeag305/efefffffff",
  "feffeffffffffeg22/deefeffffbffdg11/bfffbfffffffbffffffeffffffffeg15/eg15/9fffag153/adg",
  "21/cffffaeabg38/dfbfffag38/9ffffffffbeafffffbff"]

/-- Packed bitset 13 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask13 : Nat := sunMask% [
  "g321/afffefffeg27/dfffffffffbfffbg13/efffbfffefeg15/cg310/cfdfffdfdfffdbbg16/bdfffdbbg",
  "10/bg16/dfdg10/bg22/eg29/ebg160/dfdfffdfdg21/ccg53/eg16/edg22/eeg297/dfcg11/dg17/9fffb",
  "f8fffffffffbg29/9fddffdg43/dfffffffffdffdg156/bg26/effefffffbfffffeg29/bfffffafffffeg5",
  "1/cfffbeefffffdg16/eefffeecg57/eeg24/eg23/eg10/ddffffdg11/dbfffacfffffdffffafbg16/ddff",
  "fffffffbd9fffbg36/dcg22/effffbfffbfbg24/eg10/bfffbg29/bfbfffffbffffffeg11/eg35/eefff9e",
  "fdffff9dbffeg12/9dg14/afafbg15/dfffffffff9f9g13/bf9ffdbfffefffcfdg11/ddbg13/9ffdg16/bg",
  "17/bfffff9fffffbg39/afffffbfffefffffffffefefdfdg11/dg15/8g151/dfffffffffbfffffdg13/dff",
  "fffdfeg41/bf8fffefffbfag33/dfffffbfffcg150/dfffffdfffffdg74/eg17/eg29/eg153/efffbfffff",
  "bfffffffeg16/eeg51/bfeg16/eg12/eg11/eg18/dg21/efffffeg12/bg30/dg21/eg19/9fffffffffebg2",
  "97/dfffffffffag67/bfffbg17/afffffeg183/efffffadg21/cffffae8g40/dbfffeg36/df9fffffffffe",
  "affffffff"]

/-- Packed bitset 14 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask14 : Nat := sunMask% [
  "fffffffeeefefaffbafbfbbfffffffffebbffbefbafffbfbfafafafaeffafffbbg14/afefafffffffbeag1",
  "1/bffffebg10/eefafeeefefbfbbbg19/bdffffbg14/dfffdfffbfdfffbg11/bfffdfffdfffffffffbbdfd",
  "fffffffffdfffffffdfbg29/bbffffbbg23/bfag11/afffcfffeffffffaffffafbfafafffbg14/88fefaff",
  "ffffabfbfa88fffb9ffafa8ffbffffffff9ffefaddffffaafag159/afafbbffbfefbfag17/ababffffbaae",
  "bbafaeafag18/aaeebafffffbffffffeeefbaffeafaaaebg14/efefffafeabebefffbffffffffdfdfbfcbb",
  "effcb9fffffffeffb9fffcb9g15/ebfeffdfffffdfdfffffffaffffefffffeg12/afeffeeg11/bfdfdffff",
  "fffbfebbefffffeffffffffdbdf99db9bf9db9fffffffffdfdff9fb9bbffffbbbfbbbfffffffffbffffdff",
  "fffffff99ff9bfdffdb99dbfbfbffbbffffffbbg12/df9bffffffbbffbbbbfffbfffffffccfdfffdfdffdf",
  "edg14/ccefeg13/ecefeg18/eceffefffffeedeeg14/eccg11/dfdfeddedeeeeeffecfffeg300/99ff9fff",
  "fbffffffffdffb9ff8fa9fbfffffaaffbffafeg20/88fe9ff9ffdfcbfag14/c8fbg14/eeffffeefeffccg1",
  "56/eadabffb9afffag12/9fffea9abffbfbffefbefffafabffbbg13/bfef9afffffaeffeffafef9affeafa",
  "affbffffffffbfefbg13/bffffbfffffffbeffedfeffeg14/eefffceefe9fffffffeefefaeffeg25/dffff",
  "ddfffffcefff8fefffbbg12/eeg29/adf9fdf9ffbdbffffffffdfcafff8ce9f9fdbffbafbg16/dfdffffff",
  "f9acedffaffdff9cfffbdff9f9ffaffdcdg11/ce9g13/dg12/bfffafbfffag19/beffbbfffffbbeffafbef",
  "fabg17/affffafbfffaabeffaefeffeffffffafefffffffffbfeffefffffeg19/8efdff8ebdbfdebdg10/b",
  "dg10/bfffbeafbfefeffffffdffdg11/9fffbffffdff9fefbf9ffdbffeadbfcg14/dbfffefffffffff8fff",
  "bfffffffffbff9efbbef9fabfffffffcffabff9fbffbffbg11/afeg18/99febef8ffff89fffeg12/cdg10/",
  "9fffbfccfffebbfbbf88fffeg156/9bffbff9ffbfffffffdffbbffffffbfffbfbfffffffefbffbffbbg13/",
  "9bffbbf8ffff8ffbfaffffff8ffbfbccg14/beccffffbffbbbfcfffag152/cadfffdbbg17/9g21/cfffffd",
  "fdg15/eefeffffdeg10/beffdbdg16/eg10/eebefffffeg151/bebfbfbebfbfbebg16/effffffffbffffff",
  "fbeffffffbg16/eg10/bfbg10/effbfbebg13/bffeffffbfffbfbfffbffffffffdfdbbfefbaffeffffffff",
  "fcfdfffffcffaffffffefffffffdffbffffffffdfffffffff9fdfdfffffdbafcffaafeffaafdfdbcg11/df",
  "df9bffffdfffefbag305/ag10/bfffffffcg11/bg12/efffeffffbffdg10/aafffaffffffd9ffff8ffffa9",
  "ffffag17/eecffffaffffa98fffag153/afffacb9g15/cf9ffaeadfbg12/acag20/eacffffbffdg13/affa",
  "g14/bfcf9fefffdfbbeaffbfffff"]

/-- Packed bitset 15 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask15 : Nat := sunMask% [
  "fffffffffefefbfffbg15/bffffffbag39/efefffffffbg19/bg13/afffefeg189/afffefffeg11/bg25/e",
  "fefeg17/bfffafag15/eg173/bfbfffffffffeg17/abag37/eeefefffffbffffffffefbaffeafag20/efff",
  "ffeffefefffbg10/dffffbbg16/bffffeb9g29/dg33/eg29/ebg160/dfdfffdg23/cg41/effefffffeg20/",
  "eg23/effffffffeg321/bfff9fadffffffffbg29/dffdffdfffffbfbg15/9g29/dg159/bfffffffffeg16/",
  "eafefffbfbffffbeg26/effffffffafffeg11/afag14/efbg26/beffeg20/eefffeeefefffffffffefeg44",
  "/eg10/bg12/eeg30/dfffdfbfffdg11/dbfff8ce9fffdbfffafbg18/dffffffffecedffbfffffdg30/ce9g",
  "26/bfffbfbfffbg20/eg10/bfffbg31/bfffbfbfffbffeg11/eg11/eg28/9efdffffbfbffeg12/bdg14/bf",
  "afbg25/dg17/9ffdbfffafffeg15/bg13/9g37/bfff9fbg39/dfefef8fffff9fffeg13/dg29/8g167/dg27",
  "/bg37/8fffffffbfafffffffffbfbg27/bfffcfffeg152/dfffffdg65/eeg22/dg29/eeg159/beffffbg24",
  "/eg41/eg10/bg12/effffbeg41/dfdfffffffffeg11/dfffffcffbg26/dg11/dfdg15/effbffdffbg14/df",
  "9bffffffffeg308/ag71/efffffff9fffffffffbfffffag29/af9fffag153/bg22/cfdffaeadg39/cg24/b",
  "g16/df9fffffffffefffffffff"]

/-- Packed bitset 16 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask16 : Nat := sunMask% [
  "ffffffffeffffaffbg15/ebffffefbbfffffffefafbfaeffbffffbg18/bfffffffbebg16/eg12/effffeg1",
  "15/dg32/bg31/eg11/bfffefffeg11/afbfafag23/bg13/cfffffffefag15/efffffffffafag159/bfffbf",
  "ffffffffeg17/ebag13/afffag22/bbfffffbfffffffeffbfffeefbg20/efffffeebffefffbffffffffdfd",
  "fffcbbfffcg12/bdg69/eg29/ebbg159/dfdfffdffffffeg16/eeg17/efeg29/efffeg16/eg17/dfdfffee",
  "g309/9g19/bdffbfabffffffffbffbffbg26/bg10/ag15/dg25/efffdg156/eadafffffffffeg12/dfffea",
  "faffffffffeffefffafag23/bfffffafffeg10/eefag35/bfffffffbeg23/eefffeeeg10/effffeeg40/eg",
  "25/eg30/dfffdfbfffdg11/eeffffefbffffffffag18/dfdg14/afffffbcfffffff9ffffffffdg12/df9g1",
  "70/8efdffffbffffeg12/bdg14/beafbfefefffffffffdg23/dfffbf9ffdffffffffcg14/dbfffefffffff",
  "ff9fffbg15/bg17/bfffbg47/afffff9fffeg13/dg29/8g161/bg41/efbg25/bf8fffffffbfag39/bfffcf",
  "ffeg152/dfdg23/dg29/dg24/eg10/bfffdfdg188/bebffffefffffeg17/eg16/beg34/bfbg10/efffffeg",
  "28/bg12/dfdg30/ag14/dffbffffffffdg35/dfdbg14/df9bffffdfffefbg306/eg47/effffbg18/bfffff",
  "ff9g15/ag31/9fffag153/ag22/cffffaeag15/edg65/df9ffffffffbeaffffffff"]

/-- Packed bitset 17 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask17 : Nat := sunMask% [
  "fffffffefefefaffbffbfbbg11/bffffffefffffffefefeg29/afffffffbfag31/afefefeg25/bg20/dg25",
  "/bg17/bg21/dfbg29/bbg29/bfag15/eg10/eg14/bg14/affffbg12/ccffff9ffbfb8g14/efbffffffaag1",
  "63/eg11/eg19/effffffeffffeg24/afefbafffffbffffffefffbeffeffbafeg21/afeffffffffbfffffff",
  "fdfdfffdbbfffdbffffffffefffbffffbg38/affffefffffeg12/affffeg14/dfffffffffbfffbffffffef",
  "ffffffffbdffddbbffbdb9fffffffffdg30/bffffdg13/bffdffdff9fbfffbffbg21/dg13/bffbg12/dfff",
  "ffdg23/eg39/efeffefffffeeg17/efcg17/dffeffeg318/bffffffffdffffffbfbg38/bffffffbffdfdbf",
  "ag14/d9g28/ddg156/effafffbfffffag16/effeg11/eg24/bfeffaffffffeffeffbffffefffbfabg11/bf",
  "eg15/bffffbfffffffbeffeg20/effffeeffeg11/eg31/dfffffdfffffeffffffeffffbg12/eeg29/edfff",
  "dfbfffdfffffffffdfdfffffefbffffffffeg18/dfdfffffffffeffffefffffdffffffffbfdfffffdcdg11",
  "/cg15/dg156/8efdffffbffffebg12/dg16/eg12/dffdg15/bffffdffffffff9ffdffffbdbfcg19/eg23/b",
  "fffefbbff9fbbfffffffcfffbffbg45/efaffff89fffeg12/cdg10/9g17/88g161/bg16/dg29/bg17/bfff",
  "fbf8ffffaffbfaffffff8ffbfbg17/efdffffbffffffcfffeg153/bdg23/9g29/dg18/effffdeg10/bffff",
  "bdg190/bfffffbfffffbg41/bg27/bfbg15/bg23/bfffffbg12/dfdfffffffffefffffffffcg10/eg26/dg",
  "21/affffaafffffafdffbcg21/dfffefbg325/cg33/bg13/affffbffffffd9ffff8g10/bg18/ecffffafff",
  "ff98fffbg158/ebbg15/cfdg43/efeg39/bfdfffefffdfbfffffbfffff"]

/-- Packed bitset 18 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask18 : Nat := sunMask% [
  "g11/efeg27/efffffffefffeg71/efefffeg46/dfffffffffdg23/dg31/dg64/eg15/cg85/eg173/eg11/e",
  "g19/eg11/eg47/eg196/dffddfffffdfdfffffffffdfdfffffdg27/dg16/dffdffdg30/dg28/ddfffffdg2",
  "2/cdffeg47/efdg17/ddg20/efefffffcfffeg328/dffffffffeg38/dg20/eg17/eg11/eg159/effffffff",
  "feg19/eg11/eg39/efffffffefffffeg47/eg25/cfffeg43/dg37/eg30/dfffdfffffdg11/dfffffdfdfff",
  "dffffeg20/dg17/dffdg17/cdg11/deg171/dffdg11/dg11/dg16/eg36/dffffffffdffdfffffdffeg47/e",
  "g23/dg47/cfffffdg17/dg29/cfffeg163/dg65/cg41/eg11/cfffeg152/deffffdg89/dg30/eg304/dfdg",
  "21/dg35/dg19/dg15/dg17/dg448/dg180/dfdg87/dg21/"]

/-- Packed bitset 19 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask19 : Nat := sunMask% [
  "ffff77fff7e6fffffffff7g18/effff777g31/7f7f6f7fffff7fff7fffffffff77g18/efff7f6g11/6ffdf",
  "fdfffffff55ff5ff7ff7g20/df77ffffddg14/5ff7fffffffd5fddf77ff7f5fff5fdfffdfffff7g28/7ff5",
  "fffffffeeg18/eg13/eg41/efeeeg39/eg165/e7eeffff667fff7f7f776g17/77g11/eeffffffff7ffffff",
  "77ffffffffefeeeffffe7g11/efff6f6g21/effff7ffffeg156/dfdff55fd7f75ff5g13/dffdffffffdg14",
  "/7ff7ff5ff7fffffffdffdffffff7fdfffdff7ffffffffdg14/dfddffffffff7g16/d5fcdff5fd5f77ff6g",
  "13/cdfffff5f5fffffccg26/7fe4ff7fd4fcfffdg13/ddg16/efff6ff5f6ffcffdeg289/efeg16/dg16/7d",
  "f5fffdfdfffffcg26/7dfdffffffff6g17/edg16/6ff7ffffffffeffdg148/effff7f77ff77f7fffef6g15",
  "/6ffff7777fffffeffffffff7ff7fff777ffffffff7fe7fffffffffefffffffeg22/eg20/4fef5g11/5g19",
  "/cfefffff7f5fffefcg31/4fff4fffffffdfffcfffff6g15/efff6f6f7g13/5df5ffdff5ff7d7dffddg17/",
  "d65fffd7ffffffcg16/77ffffffff4d6cfffffcg21/dg11/decg20/eg11/7fff7g19/effffff7g17/7g16/",
  "7fff7f67ff7f6fff7g35/7g13/47e4dfd7fcffff7d5fffffdg22/ddfffeg11/7f5fff777fffffffd77ffff",
  "ffcdfffff7fdff5dfffe77g31/6ffd7f67ff7ff77fff77ff7g21/7fffff7f7g14/77f7g14/7ffffe7ff7ff",
  "ffffff7g40/6fff6g147/e65fffffff7f7f5fdfefdg15/e6g24/7g13/7f7f7f4ffe5fff7f7fdfffefff67f",
  "feg13/eeff6f6fffffffff6fff4ffdf55fffffffff7d5ffdg17/d75g11/ddg27/7f5ffffdg16/777ffdg18",
  "/777ffff7dffffffff5fffff56ffff57g64/7eg22/d6g28/deg153/7fefffffefff7fffffffeg15/7feg39",
  "/7fefff7fffffffeg29/efff7fffffffeg12/67ffdf5dffdfddfff7g16/dg14/dg11/dffdf7fffffffffd7",
  "d5ffffcg11/7fffdffdg14/dfddfff7f7ffdf6ffffff5ffff57fff6f6ff7fd7ffd6f6g16/cfff575ffffef",
  "effffffff7ff7g14/5ed6ff7fd6fffff7ff7f7effffffffdg19/76ff5e6fffffdeg148/75fffff4g11/6g2",
  "2/77g17/5ffff77g11/6g17/dffff7cg16/ecg11/efdfff4g163/7g17/6ff6g39/dg41/dfcfffffffffdfe",
  "fffffff"]

/-- Packed bitset 20 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask20 : Nat := sunMask% [
  "g10/eg29/eg65/7g470/e7ffffff6f7fff7f7f777g31/eg15/77g18/7g11/efffffeg21/effff7ffffeg29",
  "9/d5fdfff5fdff77g23/5fffffffdg36/eg46/6ffcffdeg325/7g14/cg86/effdg148/eg35/eg13/eg39/e",
  "g51/5feg13/7g21/efffff7f7fffefeg31/5fff7g11/efffff6g19/6f6f7g13/5dfdfffffdff7d7dffddg2",
  "3/dfffffffeg16/7g18/dg68/7g30/7g100/4fe4fffffcfffffd7g33/eg18/77g16/cffffffffdffdg38/e",
  "fff7f6fff7ff77fff77ff7g67/efff7g49/efff6g147/e67fffffffff7f7fdg20/eg44/4ffeg16/e7g20/6",
  "f6fffffffffefff7ffdf57fffffffff7d7ffdg19/7g11/dg35/dg16/777g21/777ffff7fffffffff5g11/5",
  "7g88/dg186/eg35/eg53/eg203/6feff7fd7g26/57fffffefeg34/d6g11/effffffffdg19/76ff7effffff",
  "dg470/7ffeg95/efffffff"]

/-- Packed bitset 21 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask21 : Nat := sunMask% [
  "g10/eg29/eg270/eg55/effeeg39/eg165/e7efffff6f7fff7f7f776g18/7g28/77g18/7g11/efff6f6g26",
  "/7ffffeg299/d5fdfff5fdff77ffeg13/ddg13/dg27/7feefffffeg19/dg24/7f6ffcffdeg289/efeg33/7",
  "ffdg11/cg26/7ffdffffffff7g17/eg29/effdg148/effffff7ffff7fffffefeg15/efffff7fffffffeg28",
  "/eg10/eg30/eg20/7fef7g11/7g21/efffff7f7fffefeg31/7fff7g33/efffffff7g13/5dg10/7d7ffffdg",
  "17/deffffd7g23/7fffffffff6f6g40/deg33/7fff7g26/7g38/7f77ff7f7fff7g35/7g13/47e4fffffcff",
  "ff7d7g33/eg19/7ffffffff77g15/dffdffffe7g36/7f67ff7ff77fff77ff7g27/7f7g32/7ffffe7g52/ef",
  "ff6g147/e67g11/7fdfeg17/eeg38/7f7f7f4fff7fffff7fffffffffe7g22/6fffffffffefff6ffdf57fff",
  "ffffff7d7ffdg17/df7g11/dg52/77g22/777ffff7fffffffff5fffff57ffff57g88/d7g185/eg17/eg17/",
  "eg41/eg11/eg29/eg11/eg12/efffff5g10/7g60/dg41/dffff7g18/dffffff7ff7ff7ffdg23/7g35/7fd7",
  "ff7ff7fffff7g38/7fffffffdg149/77fffff6g11/6g23/7g35/6g23/eg29/efdfff6g181/7ffeg81/dfcg",
  "11/efffffff"]

/-- Packed bitset 22 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask22 : Nat := sunMask% [
  "g10/eg74/7g20/7g478/67fffffffff76g30/eeg34/eg12/efff7feg26/7g161/dfdff77ff7g22/dffffff",
  "dg20/dg20/7ffffffff7g35/7g16/d5fcfff7ffff77ffeg13/cdfffff5fffffffdg35/defcg17/ddg16/ef",
  "ffeff7f6ffcffdeg325/7df5fffdfffffffcg38/6g17/edg16/6ff7ffffffffeffdg166/efeg29/eg39/ef",
  "ffffffeg59/7g19/cfffffff7f5g37/5fff5g11/dfffff6g19/6g26/5ff7ffffffdg17/d75fffd7ffffffe",
  "g35/cg21/dg11/deg33/7g30/7g40/7fffff7g59/d7fcffffff7fffffdg27/eg13/dg22/cdfffffffdff5d",
  "ffff77g31/7ffd7ffffffff77fff77ff7g21/7fffff7f7g37/eg53/6fff6g161/7fdfffdg16/6g44/4ffe5",
  "fffffffdg11/eg13/efff6f6fffffffff6fff6g17/7ffdg17/d77g11/ddg34/dg16/777g21/777ffff7dg1",
  "4/56g124/dg162/eg11/eg71/eg29/eg11/eg18/5dg41/dg11/dg22/eg11/7ffffffdg17/dfffff7ffff7f",
  "fffff5g11/6ff7ff7g22/efff7ffffffffeg35/6ffffffff7f7eg28/77ff7ffffffffeg472/6g81/dg11/d",
  "fefffffff"]

/-- Packed bitset 23 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask23 : Nat := sunMask% [
  "g10/eg35/7g38/7g492/7ffffff67fffffffff7g32/eg47/efff6g190/dfdg36/dg20/dg20/7g44/7g16/d",
  "5fcffffffff77ffeg20/5f7fffffeeg34/deg37/efffeffff6ffeffdeg325/7ffffffdfffffffcg57/dg16",
  "/eff7ffffffffeffdg166/efeg29/eg39/eg30/eg20/4g43/7f5g37/4fff4g11/dfffff6g19/6g17/5ff5f",
  "fdff5fffffffffdg23/d7ffffffcg35/cg33/deeg20/eg42/7g40/6g59/4fe4dffffcg35/ddfffeg13/dg2",
  "2/cdfffffffdff5dg41/7f7fff7g79/efff7g49/efff6g148/75g13/dfffdg16/eg44/4ffedfffffffdfff",
  "ffff67g17/eff6f6fffffffffefff7ffdf5dg14/dg19/7g11/ddg34/dg16/777g21/777ffff7dffffffff5",
  "fffff56g124/dg156/eg17/eg71/eg29/eg11/eg161/6fefffffffffeg18/efff777ffffefeg35/6g10/7e",
  "g28/77ff7e6ffffffeg472/6g83/efffffffffdfefffffff"]

/-- Packed bitset 24 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask24 : Nat := sunMask% [
  "efaabaf88fdafcfa9fd99b9be8fb9fcffabaffeabaffffffefaabac88f9ad88e9becca9ad99b9bc98a9acf",
  "bf9ad98edag12/c8af9fd99b9bfa8e9ec88a9affffffc8fb9fdffedefffffffffeg17/adag12/bbfafa99f",
  "fda99fefbbdfada99fbfbddffdeddffde99fadafdfedf99fefaffffff99fbdb99fefaf9fadabbfaff9dfbd",
  "f9f8afaf9fefafccaff888afaa8fbff8ffafbfeaffaffffffaeaffa88faff998efaadfafaffffff898afaa",
  "8bffaffffffccceff89eafa88fffa999ffff88efac88bfaaaaaff88fbfaafafbafaaabafeeabfbfbbbffff",
  "fffbffabafaaabeffffffafabbfbbbbbbfaaebeaeeababfbbbbabaabaefbfbfbbaabaaffabfbaeabaaeafb",
  "affffffbaaebaeaaaffeeeeffaafffa8ffe9af99f9bffcedf888efaffff9ffffffffaaebaffffffaaaebfb",
  "8af9affffffacfe9ad99f9f898e9a88bf9bcdcedec8ce9fa8ae9baaafba99df9bffffffc88f9aaaaebf88f",
  "fbaaf8a9aff9bfaffcaff8f8afafffbdf8ffa9affaabaffffffafaabacf8a9fdf8efaafcf9e9f9bfb8f8ab",
  "aafbfbaafebbaaffa9fafaebaffaf9abfbfbb9fbf9acf8a9aafaabf9fff9e9f9b9bf88bdafccf9f999b9ba",
  "8fb9f8ffa9bfaaefaffffffaaaaba88aa9ab88e9aacca9abbbbbb898a9a88bf9af9ca9f88cabfffffffa9a",
  "f9a9ffb9bf8ce9affffffaaeabf88fb9acfcedefddfdfffcaff888a9aa9ff9faffafafaaabfffffffabaff",
  "b888a9afaaebaaeeafa99df9b89ca9a88bfdacdcedf8fdabf88af9a88afda9f9b9ffffffff99a9aaaeabf9",
  "9fb9bg144/8fffbafffb9bfffa9f8ffa9afffb9f8ffa9efffabfffffffaffaba8ffa9a9ffedaaffabf9ffb",
  "9b8ffa9affffff8ffbfaaffa9f8ffa9b9fffbb9ffbbbffffffcffa9aaffabf9ffb9aff8abffffffffdde9f",
  "9b8bffb9fb9fbffa9ffbaabfffffffbbaabf998a9fb98f9ffdca9fffffff9b8a9f99bf9f99aa9f99cb9fbb",
  "aabfdfaf9fd9df9f998e9fdbfbffffeeffddffdg145/cfcefef88adafddbdfa88adfa8fbdf8ffffafaaafa",
  "ffffffaaaafa999fdb988efafccadadddfdf898adaf8bfdacdcede88cedf88aada88ffda999bdb988edeff",
  "ffffbfaaff98fbdbafae9bfffffffefe9f8eaf9baaffbffffe9bfaaebbffffffabafbb8aeedbg12/9bff9f",
  "8bfe9bdfffdf8bae9beaeedf8aaedf8aaf9b9bbf9b9baebbg12/8aff9fafaefef88e9efddf9f8f8e9eb9ff",
  "9f8ffe9effaebeffffffaafefef88e9edccedeacce9e9b9f9f898edfcaffbe898f9e88ce9f8cae9e99bf9f",
  "bbbfbf988f9eg12/ccffdeg146/aa9af8bb9afcea9ffcaa9afaffbffffa9bfeeg10/aaabafceefef8fe9af",
  "ceefef9bbbffdeedefcffdef9bb9bf9fb9ffffffff8afdaf9bbfbf8ae9bf8ba9affaabffbff9a8ffa9afab",
  "abffefabf99bb9bf9ff9f8ffa9afaffbaffffffaebafa88ba9ff8be9aacfa9a99bb9b8ffaba88bf9f89ba9",
  "acdfeff88ba9a89ffdaf9bb9b98be9ad9bf9baafabf88fb9bg144/8f9bbaf89f9afffbbf889f9aaffb9f9f",
  "ff9bfbbbfbffffffbabbba889b9ff8bf9afcdbfa99bb9b899b9b88bf9fcdffdecfffdf88fb9a88ff9e9f9b",
  "9b989f9ac99b9faebbbf9cfb9eg146/dedeff9e9effffffff9f9fffff9fffff9fffbebeffffffffbebefff",
  "fffff9e9efffe9eff9f9ffffedeffbf9eff9f9fffdebfffbf9fffbf9effdfdfffffffff9fdfffbeg10/cef",
  "fffffdffccedfcccedfecffdfcfffdg13/eeefffcccfdfdecfdfeccedfdfffdfcdcedfeeffdfcdcedfdddf",
  "ffffffffccefdfffffffddcfdffccedfeeeeffdcffdfafaffafbaafaffefffabaafaabfbffaffbfaffeeff",
  "fffffffbaafaabaafebbaefaffffffbbbbfbefeefeabbffaabeaffabeaffabeffabbeffabbbbfbbbeefafb",
  "aafaabfaffabfbfa8faa9af88a9effffffaaaabab9ff9f8ffafafaafbaffffffbaaaba898ada999ffbaccb",
  "ba999b9bffffff88bf9f898a9a88ca9f88afda8aef9a99fbbf988e9bc88a9baaaabf88fb9ag144/cfcedef",
  "ecfdefefeffeeeefeefffdfcffedeg12/eeeefecfcefedecedfeefedeffffffdfcedeceffdecfcfdececed",
  "fceeefecefffedfdfdffeeedececedefeeeffceffde8f9edaffcedefcee9f888e9af8ff9f8fffbag12/afa",
  "fbaccceded88e9baece9ad99fdbabaeba8fbf9a898efa8cce9ffcaeba8cef9af99f9bfdcedfc88edaaaaeb",
  "f98ff9a8f8b9af88b9afefe9f88aa9aa8fb9faffa9affafbaffffffbbbbbf8f8a9affffffaccf9a999b9b8",
  "99a9f8fbf9a898ada99db9f88aa9af8afda9bbb9b9a8e9bc88adaaeaabf88fb9a8f8e9af8fadafcca9f8a8",
  "f9aaffbdf8ffa9afaaabaffffffbaaabaffffff9f8efabcca9a999bdfc98b9aa8bf9bcfcfde99dbfffffff",
  "f88af9adfdfdf988e9acafa9aaaaabf88fffe"]

/-- Packed bitset 25 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask25 : Nat := sunMask% [
  "efaabaf88a9afcfa9fd99b9be8fb9fcffa9affaabaffffffefaabac88f9ad88e9becca9ad99b9bc98a9acf",
  "bf9ac98a9ag12/c8af9fd99b9bf88e9ac88a9affffffc8fb9fdffedefffffffffeg17/adag12/bbfafa99f",
  "fda99fefbbdfada99fbfbddfededdffde99fadaddfedf99fadaffffff99fbdb99fedad9fadabbfaff99fbd",
  "f8f8afaf8fafafccaff888afaa8fbff8ffafafaaffaffffffaaaffa88faff988efaacfafaffffff898afa8",
  "8bffaffffffccceff88aafa88fffa999ffff88efac88afaaaaaff88fbfaafafbafaaabafeeabfbfbbbbfff",
  "fffaffabafaaabaffffffafaabfbbbbbbfaaebaaeeababfbbbbabaabaafbfbfabaabaafeabfaaaabaaaafb",
  "affffffbaaebaeaaabfeeeeffaafbba8ffe9af99f9bffcedf888efaffff9ffffffffaaebaffffffaaaebf8",
  "88f9affffffacfe9a999f9f898e9a88bf9bcdcede88ce9f88ae9baaafba999f9bffffffc88f9aaaaebf88f",
  "f9a8f8a9aff8afaffcaff8f8afafffb9f8ffa9affaabaffffffafaaba8f8a9f9f8efaafcf9a9f9bfb8f8a9",
  "aafbfbaafaaba8ffa9fafaabaffaf9abfbfbb9f8e9acf8a9aafaabf8ffb9a9f9b9bf88a9afccf9f999b9ba",
  "8fb9f8ffa9afaaafaffffffaaaaba888a9a988e9aacca9abbbbbb898a9a88bf9af98a9f88ca9fffffff88a",
  "f9a9ffb9bf88e9affffffaaaabf88fb9acfcedefddfdfffcaff888a9aa8ff9faffafafaaabfffffffaaafb",
  "b888a9afaaebaaeeaba999f9b898a9a88bf9acdcedf8fca9f88af9a88af9a9f9b9bfffffff88a9aaaaabf9",
  "9fb9bg144/8fff9afffb9bfffa9f8ffa9afffb9f8ffa9afffabfffffffaffaba8ffa9a9ffe9aaffabf9ffb",
  "9b8ffa9affffff8ffafa8ffa9f8ffa9b9fff9b9ffb9bffffffcffa9aaffabf8ffb9aff8a9ffffffffdca9f",
  "998affb9fb9f9ffa9ffbaabfffffffbbaabf998a9f998f9fbdca9fffffff998a9f99bf9f998a9f99ca9fbb",
  "aabf9faf9f999b9f998e9fd9fb9fffeeffddffdg145/cfcefef88adafddbdf888adfa8fbdf8ffafafaaafa",
  "ffffffaaaafa999bdb988efafccadadddfdf898adaf8bfdacdcede88cadf88aada88ffda999bdb988edaff",
  "ffffafaaff88fbdb8fae9bfffffffefe9f8aae9baaffbffffe9bfaaebbffffffaaafbb8aae9bg12/9bff9b",
  "8bfe9bdfffdf8bae9b8aee9f8aae9f8aaf9b9bbf9b9aae9bg12/8aff9fafaebef88e9efddf9f8f8e9eb9ff",
  "9f8ffe9effaebeffffffaafebef88e9edccedeacce9e999f9f898e9f88bf9e898e9e88ce9f88ae9e99bf9f",
  "bbbfbf988f9eg12/ccffdeg146/aa9af8aa9afcea9ff8aa9afaffbffffa9afeeg10/aaabafceefef8fe9af",
  "ceedef9bb9ffdeedefcffdef9bb9bf9fb9ffffffff8af9af9bbfbf8ae9bf8aa9affaabff8ff9a8ffa9afab",
  "abffefabf99bb9bb9ff9f8ffa9afabfbaffffffaababa88ba9ff8be9aacfa9a99bb9b8fba9a88bf9f89ba9",
  "accfeff88ba9a88bf9af9bb9b98be9ad9bb9baafabf88fb9bg144/8f9b9af89f9afffbbf889f9aaffb9f9f",
  "fb9bfbbbbbffffffaabbba889b9ff89f9afcdbfa999b9b899b9b88bf9bcdffdecfffdf88fb9a88bf9a9f9b",
  "9b989f9ac89b9faabbbf88fb9ag146/dedeff9e9effffffff9f9fffff9fffff9fffbebeffffffffbebefff",
  "fffff9e9efffe9eff9f9ffffedeffbf9eff9e9fffde9fffbf9fffbf9effdfdfffffffff9f9fffbebffffff",
  "fffcedfffdfdffccedfcccedfecffdfcffedg13/eeefffcccedfdccfdfeccedfdddfdfcdcedfccffdfcdce",
  "dfdddfffffffffccefdfffffffdccfdffccedfeeeeffccffdfafaffafbaafaffefffabaafaabfbffaffafa",
  "ffeefffffffffbaafaabaafabbaefaffffffbbbbfbefeefeabbffaabaaffabeaffabaffaabaffabbbbfbbb",
  "aefaebaafaabfaffabfbfa8f8a9af88a9affffffaaaabab9ff9f8ffafafaafbaffffffaaaaba888a9a999f",
  "fbacca9a999b9bffffff88bf9f898a9a88ca9f88af9a88af9a99fb9b988e9bc88a9baaaabf88fb9ag144/c",
  "fcedefecedefefedfeeeefeeeffdfcffedeg12/eeeefececefedecedfeefedeffffffcfcedeceffdecfced",
  "ececedfceeedeceeffedfdfdffecedececedefeeeffceffde8f8e9affcedefcce9f888e9af8ff9f8ffe9ag",
  "12/afafbacccede988e9bacce9a999f9babaeba8fbf9a898efa88ce9ff8ae9a88af9af99f9bfccedfc88e9",
  "aaaaebf88ff9a8f8a9af88a9afcfa9f888a9aa8fb9f8ffa9affafbaffffffbbbbbf8f8a9affffffaccf9a9",
  "99b9b898a9f8fbf9a898a9a99db9f88aa9af8af9a999b9b988e9bc88a9aaaaabf88fb9a8f8a9af8fa9afcc",
  "a9f888f9aaffb9f8ffa9afaaabaffffffaaaabaffffff9f8efaacca9a999b9b898a9a88bf9bcfcede99dbf",
  "fffffff88af9adfdfdf988e9ac8fa9aaaaabf88fbfa"]

/-- Packed bitset 26 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask26 : Nat := sunMask% [
  "g178/dg65/dffbfffeg11/bfffffeffffdffbg21/affffffffcg12/bfffefffeg13/8fbffff9ffffdfffbg",
  "13/abffefffffffccffffbeffefffffff99g11/dffffaabg21/eg23/aafbg15/bg13/bbg32/eg23/effffe",
  "eg16/bffbbffefffffeg17/afbag28/bbg13/abffbffffffffeffffeag10/bg12/efffffbfbffefffbg20/",
  "cg12/bdg22/bg46/afffffffdg21/abbfffffdg153/dfdfffdbffffdg17/afbg16/bfeffbfbffffbffffdg",
  "14/eg14/effeffffdfff9fbfffffffffdfdfffefbfffffdg178/bfffffbbg16/bfefffffffffbbg22/bfag",
  "21/bbbg11/efffffffffbg15/dg19/bdffbfbbg14/bg11/dffdg14/dg17/bg11/9ffbg20/dffdg152/aebd",
  "eg26/effeg13/bbg19/dffffffffabffefffffefffffffaaffeffffdfffbg17/abfffbfbdg38/eeg16/eeg",
  "40/eeffffaeg52/dffffffdg13/dg21/dg10/ddfdg14/efffeffdffeffdfdffefffefdffdg11/deg13/dff",
  "feg151/8ffdffdfbdfffeg12/bdg20/cg11/dg17/dfffff9fbfbf9ffdffffffffdffdfffbbfbffffdbffff",
  "ffffabbffbff9bfffffffbfffffffbfffdg13/bfffag17/dbbfffffffffdg17/abffff9fffefdfffffabff",
  "efdg15/efffffffbfbfff8fbg153/cfffffffbg23/bfbg13/dg29/8fffffdfffefffffffeg13/bfbg15/bf",
  "ffcfbfeg152/df9fffffffffdg13/dg29/dfffffbfffdfdfffffffffbfffffdfffffdfbg11/dg21/bg23/c",
  "fffffcg41/dg29/cfffffdg29/cfffffeg16/bfbfaffefffffeg12/bg21/bbfffffbg26/efbfbfffffffff",
  "beffefffffffbbbfbfffffafffffffffbfffbfffaffffffffdfdg22/bg21/d9bfffffffffddbfffdffdg20",
  "/dcfdffbbffefffffff9fbffffffdfffffdffbabfffffffeg151/effdfffffffffeg13/dg21/cfffffdfdf",
  "ffffdg14/eg17/eeg11/dg16/eeffffeffdg12/efdffffffeg34/ceffeffbg10/dg17/9fffbfceg16/9bff",
  "bffffffffeg14/afffffffccf9eg21/bdfffffbeg14/8bfefffffffdffdffddfdfffffffffbffef99bfff9",
  "df9ffaaffefdffdffbbfbfffffffffcffefffffffafbbefffffff8fffefddg22/eabfeg25/ddg16/8bffff",
  "ffffef9dg17/dffffffffefffffffaabfffffffe"]

/-- Packed bitset 27 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask27 : Nat := sunMask% [
  "g178/dg65/dffbg21/effffdg33/eg12/bg21/cfbfffffffffdg17/efffefffffffccfffffeffeg20/dfff",
  "ffbbg45/bffbg15/bg251/eg12/bdg69/ag29/bbg166/dfffffdg68/eg38/dg316/dg19/bdffbfbbg14/bg",
  "47/bg35/dffdg153/eg77/bffefffffeffffffffeffeg26/bg64/eeg41/effffag53/dffffffdg46/ddg16",
  "/eg17/efffffdg185/afffffffbffffeg12/bdg20/cg11/dg23/bfffbfbffdffffffffdg14/dbffffffffb",
  "bffffffdbg15/bg17/bg21/dg11/dg17/abffffbfffefdffffffbffefdg15/eg13/cfbg161/bg39/dg29/a",
  "g17/eg35/cfbfeg178/dg29/dg21/bg11/dfbg220/bg21/bbg34/bfbfffffffffbg73/bg22/9bg10/dffff",
  "dg29/bbg19/dfffffdffbfbg307/efdg41/deg16/dg23/deg44/ag151/ag30/bbg45/8bg57/"]

/-- Packed bitset 28 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask28 : Nat := sunMask% [
  "g178/dg72/eg11/bfffffeffffdg24/affffffffeg12/bg21/cfbfffffffffdg30/effffffffeffffffffd",
  "g17/bbg48/bg15/bg251/eg12/bdg267/dbffffdg19/bg16/bffffbg11/dg14/eg17/effffdfff9fbg11/d",
  "fffffbg328/bfffffbbg254/eeffeg64/dfffffffffbffeg13/efffeffffdfffbg18/bg63/eeg41/effffe",
  "g53/dg53/ddg20/effdg10/eg21/eg169/eg12/eg12/bdg20/cg11/dg23/dfffbg13/dffdfffbffbffffdb",
  "ffffffffbfbg22/bg17/bg52/bg20/eg17/efffffffffbg167/bg75/dg11/eg13/bg204/dg29/dffffffff",
  "fdg11/bfffffdg19/dg45/cfffffcg41/dg29/eg35/eg35/eg12/bg22/bfffffbg30/bg13/effffffffbbf",
  "ffffffefffffffffbg41/bg21/d9bg10/dffffdg43/bffffffdfffffdfffbbg159/eg12/eg13/dg21/efff",
  "ffffdg38/eg51/efdg42/efffffbg10/dg17/dfffbffeg17/bffbffffffffeg22/eeg24/bdg21/8bffffff",
  "fffdffdg15/bffefddbg15/dffdfffbfbfffffffffeffeg19/eg31/bg28/dg16/dbg29/dg27/"]

/-- Packed bitset 29 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask29 : Nat := sunMask% [
  "g251/eg11/bfffffeffffdg24/ag21/bg21/cfbfffffffffdfffbg25/efffffffffefffffffdg19/bg46/b",
  "fbg29/bg62/eeg20/bffeg56/bg32/ag23/efffffbg29/cg12/bdg22/bg46/eg191/dfdfffdfffffdg17/e",
  "g20/eg29/eg40/dg196/bbg16/bfefffffffffbbg22/bfag35/eg45/bfffffbbg254/eebdeg26/eg17/bg3",
  "2/eg13/eeffeffffffffbg18/bg46/eg58/efffffeeg52/dg20/dg21/dg10/ddfdg18/effdffeffffdffeg",
  "20/deg172/dfffffffffeg12/bdg60/bffffdg11/dfffbffbfffffbffffffffbg24/bg17/bg61/efffffff",
  "fbffeg27/bg159/dfffffffbg75/dg25/bfbg176/dfbg23/dg29/dg27/dg65/cfffffcg71/cg41/eg29/eg",
  "12/bg22/bfffffbg30/bg10/effeffffffffbbfffffffefffffffffbg18/dg22/bg21/d9bg10/dbg27/dff",
  "dfffbg10/dfbffffffdfffffdfffabg159/effdfffffffffeg35/efffffffdfffffdg32/eeg28/eeg20/ef",
  "dg48/bg28/dfffffcg17/dbffbffffffffeg22/ccf9eg21/bdfffffbeg14/8bfefffffffdffdg18/efd9bf",
  "fffffdffffffffdffdfffbfbfffffffffeffeg19/cffffffdg23/abfeg26/dg16/dg11/dg18/dffffffffe",
  "fffffffeafffffffff"]

/-- Packed bitset 30 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask30 : Nat := sunMask% [
  "g244/dg24/effffdffbg43/bfffefffeg13/8fbfffffffffdg17/eg11/cfffffffffeg25/afbg45/affbg6",
  "3/eg23/effffeg174/cg12/bdg69/ag191/dfdfffdfffffdg17/eg20/eg29/eg38/dfdfffefffffffdg302",
  "/dg19/bdffbfbbg14/bg83/dffdg153/ebdeg26/effeg14/bg29/bffefffffeffffffffaffeg27/bfffffb",
  "dg38/eeg16/eeg47/eg52/dffffffdg13/dg32/ddfdg14/effffffdfffffffdffffffffdg14/dg170/8ffd",
  "ffdfbdfffeg12/bdg20/eg11/dg23/9fffbf9ffdffffffffdg15/bffffffffbbfffbffdbg15/bg17/bfffa",
  "g18/bg10/dg17/abffff9fffeffffffffbffefdg29/8g163/bg39/dg29/8g53/cfbfeg152/dfdfffffffff",
  "dg13/dg29/dg35/bg33/bg160/bfbffffefffffeg12/bg21/bbfffffbg28/bfbg45/bg12/dfdg22/bg22/9",
  "bfffffffffddg35/bg19/dfffffdffbabg307/effffffffeg34/deffeffbg28/9fffffdg45/bg151/9g29/",
  "eabfeg43/8bffffffffeg29/efffffffbabfffffffe"]

/-- Packed bitset 31 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask31 : Nat := sunMask% [
  "g177/bg25/afffffffffafag13/dfffffdfbfbfffffffffefafffffffdfbfbfffffefffffbfffeg10/9fff",
  "fffefaffffffffcag11/bg27/dfffffdfafag13/dg21/afffffffddffffdg12/eag10/bffffeefbaffffbg",
  "16/ebffffebg15/bfbffffffffeffbag35/bg26/eeg15/dbf9bffeedffdfeg48/9ag13/dfffffdeedg10/e",
  "fbffffbafdg12/af9fffbfbfffffffff9g17/cag11/b9g22/eg16/dg18/bg11/effffefbg15/bf9ffffeg1",
  "54/dfffffdfdfffdaffffdfdg15/eebg16/afaffbfbfffeafbffdfdg12/effcedg12/bffefdeff9fbfffff",
  "ffffbf9bfffebg172/bg12/dffffbbg16/bbaffffdffffbbg22/bfbg16/bg17/baffffbfffffffffbg18/b",
  "g11/bbffffbbg15/bbbg11/bg39/bfbg182/efffefffffffeeg17/eg16/dbffffdffffffffdeffffdg12/e",
  "g13/efffefeffdeg20/bg22/efeg17/effffeeg52/bg10/efeffffaffbg63/eg22/defffffffffddffeg17",
  "/effdg10/efeg15/efffeg164/bffffcbbdfffffffffeag12/dg20/ceffefdffdffceefeg13/dfffefdbff",
  "bg13/cafdafdbffbfeffdbfffffaffaeg16/bbfffffafffffbg11/eg59/efbg11/afffffeg17/bfffag159",
  "/d9ffbfffbffffdfdg16/bg16/9g10/ddbfbg19/dffdg12/bffffffff9bfbfffffbffbfdg159/dfffff9fb",
  "g23/dg29/dfffffbg21/df9g15/bf9g33/dg10/ddfffffeedg32/cffffffffdffcfedg20/dcg17/efdffff",
  "ffffdffdfffffdfffeeg10/bg17/eag11/bg22/bfffffbg30/ag13/efffffeffbbg10/affefffag10/bfff",
  "ffffdeg21/bg21/d9bg10/dbfffddg10/dg21/effeffffffbfffdffdfffffdfffabg159/eefdefffffffee",
  "eg12/dg21/effeffffdffeg26/dffffffffefefefffffefffffffefffeffeffeffeeg17/efffdffdffefeg",
  "40/bfffffeedffdg17/daeg13/bfffffffdbffbfdffdfffafdbg19/c9b9g10/ag11/a9fffffbeg14/bfbef",
  "ffffffddfdefddfdg12/efd9bdg14/cffdfffbfbffeffffffbffeffbabg14/cfffaffcafffecg12/affffe",
  "afeg25/ecefag13/dg23/eaffaffdffffcfffaffffffffafffffffff"]

/-- Packed bitset 32 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask32 : Nat := sunMask% [
  "g251/eg11/bfffffefffffbg23/ag21/bg27/dfffffdg39/effffffffdg18/bg64/bg98/bffeffffdg65/d",
  "fffffdeg35/afffffbg42/bdg39/dg18/bg208/dbg24/bg18/effbg26/eg26/9fbfffffffffbf9fffffbg1",
  "91/bg18/eg33/bg36/bag45/bfffffbbg254/efffeg77/eg13/efffeg139/eg96/dg10/ddg20/effdg10/e",
  "g17/efffeg169/eg26/dg20/cg11/dg17/dfffffdfffbg20/bffbfeffdbfffffbffbg18/bfffffbg91/eg2",
  "7/bg163/bfffbg23/bg16/bg34/dg24/bbfbg202/dg29/dg27/dg65/dg77/eg84/bg22/bfffffbg30/bg13",
  "/effffffffbbg10/bffffffbg19/eg21/bg21/d9g11/dffffdg11/dg31/bffffffdfffffdfffbbg159/eeg",
  "25/dg21/efffffffdg38/eg17/eg35/dg48/bg10/dg17/dg27/bffffffffeffbg19/eg25/bdg21/bffefff",
  "ffffddfdg18/efddbg22/bfbffeffffffbffeg19/efffaffcg18/bfffffbg28/dg16/dg30/dffffefffag1",
  "8/"]

/-- Packed bitset 33 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask33 : Nat := sunMask% [
  "g177/bg25/ag11/eg35/eg11/bfffffeg29/eg49/dfffffdfffeg13/dg30/dffffdg12/eg65/bg10/efffe",
  "g86/effffdg51/eg13/dffffffeg35/afffffbg42/b9g39/dg18/bg209/bg24/bg18/affbfbfffeg23/eg2",
  "3/bfbfffffffffbfbbffffbg172/bg18/bg17/bag35/bg34/bag45/bbffffbbg254/efffeg58/deg17/eg1",
  "3/efffeg49/eg78/bg10/eg107/ddg20/effdg10/eg17/efffeg169/eg13/bg12/dg20/ceffffdffdffceg",
  "16/dfffffffffbg20/bffffeffdbfffffbffag18/bfffffbfffffbg113/bg163/bfffbg23/bg28/dg47/9b",
  "fbffffffffbg193/dg29/dg29/dg62/dffffffffdg32/cffffffffdffcffdg106/bg22/bfffffbg30/bg13",
  "/effffffffbbg17/bg19/eg21/bg21/dbg11/dffffddg10/dg21/efffffffffbfffdffdfffffdfffabg159",
  "/eg26/dg21/efffffffdffeg26/dffffffffeg17/effffffefffffeg22/dffdg45/bfffffefdffdg18/ag2",
  "6/bffffdfffffdbg19/efbbg10/bg11/bg22/bfbefffffffddfdeg17/effdbdg21/bfbffeffffffbffeffb",
  "fbg21/cg18/bfffffbg27/edffeg13/dg30/dg27/"]

/-- Packed bitset 34 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask34 : Nat := sunMask% [
  "g213/efeg21/bfbfffffffffefag11/bg33/efefffffffffeg39/dfffffdfefeg43/dfffffdg12/eeg10/b",
  "ffffffffeg27/eg27/efffeg88/dffffeg48/deg21/eg11/efbffffbag14/bfffffbfbfffffffff9g18/eg",
  "12/9g22/eg70/bf9ffffeg167/ag23/ebg16/efaffbfbfffeeg22/eg14/bffffffffbfbfffffffffbfbbff",
  "febg172/bg18/bg17/bag35/bg34/baffffbg41/bffffbbg71/bg182/efffefffffffeg41/dg27/eg13/ef",
  "ffeg49/efeg23/eg52/bg10/efeffffbg90/efffffffffdg21/eg13/efeg184/bfffffffdg10/bg12/dg57",
  "/bffbg14/bffbffbg14/bffbg18/bfffffafffffbg71/eg19/eg17/bfffbg163/bfffbg23/bg67/bffffff",
  "ff9bfbffffffffbfdg191/dg29/dg92/dfffffffedg41/dffcfedg50/dffdg10/eg29/eg34/bfffffbg30/",
  "ag19/effbbg10/affefffbg10/bfffffffdeg56/dg41/effffffbfffdffdfffffdfffabg162/dg53/dg88/",
  "efffdffdffffeg40/bfffffeedg21/aeg13/bg16/dfffffdbg19/efbbg10/ag19/eg14/bfbefffffffddfd",
  "eg17/eff9bg22/bfbffeffffffbffeg26/cag23/afeg25/edefeg13/dg24/effeffdg27/"]

/-- Packed bitset 35 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask35 : Nat := sunMask% [
  "g251/ag11/bfffffefffffbg14/bffffffffag21/bg27/dfffffdfffbg35/afffffffdfffffdg12/ebg10/",
  "bg31/bfffffbg29/bg63/eg16/dbf9bffefdffdg50/9g14/dffffffeg14/bffffbbfdg12/afffffbfbffff",
  "fffff9g17/cg12/b9g58/bg232/eg20/eg32/eg234/bbg16/bfefffffffffbbg24/bg16/bg17/bag14/bg3",
  "0/bbffffbbg15/bbg12/bg39/bfbg182/efffeffffffffeg17/eg50/eg13/efffeg49/eg24/eg53/bg10/e",
  "ffffffbg100/dg21/eg13/eg17/efffeg164/bfffffbfdg23/dg29/dg30/bg14/bffbffbffffffffbfffff",
  "bffbg17/bbfffffbg79/bg35/bfffbg163/bfffbg91/bfffffffffbfbg10/dg191/dg29/dg93/dfffffeg7",
  "1/cg41/eg11/bg17/eg12/bg22/bfffffbg30/bg13/effffffffbbg10/bffffffbg10/bfffffffdeg21/bg",
  "21/d9g11/dbg15/dg31/bfffdffdfffffdfffabg160/efdfffffffffeg35/efffffffdg69/eg22/dg48/bg",
  "44/bfffffffdfffbfdffffffag22/ebfbg22/b9fffffbeg14/bffefffffffddfdg18/eff9bg22/bfbffeff",
  "ffffbffeg26/cbg22/ebfeg26/dffbg13/dg27/bffdffffcfffag18/"]

/-- Packed bitset 36 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask36 : Nat := sunMask% [
  "g13/dffffdddfffffffffdg24/ddffffddg21/dfffffffdg15/dfffffdddg62/ag24/bfffffbffbfbg12/d",
  "g10/afffffffffefafffffffffbfbbffffffffafbg12/bfaffffdfefafdeaff8ffeffffffff9ffffbfeg10",
  "/efeffeaefefffdfffffdg39/bfffffffdbffffdg10/afaaffffffffbffffffeefbeffeaffbffbffffffff",
  "bfffbffeeabg20/effffbg17/efffffffeg10/eeebeg12/bfffbfeffaffeeeeffffffffbfffffffbf9bfff",
  "fdfaffeg16/bfbg25/bfffdg13/8g10/effffffffbebbbfffba9g11/dfbfffbfbfbfffffffffag12/effff",
  "ceg12/bg21/9ebg30/afffffaffffffffeefeg16/9fffbf9bffeeg15/cffdeffffdfdfdg17/eeffffffffe",
  "eeffecceefffccfdfffffdg21/dg16/defdfdffffffeffdfffffffeefeg10/eg11/eeffeg11/effffeffee",
  "g19/effeg21/efffffffefffffffffefffffefeg21/efeeg161/bdffffeff8ffbdfffffff9fff9ffffabg1",
  "3/afffbabfffffbffbg25/afffffffffebb9fffbfdg11/effababg13/bg10/ddfdfbfdbffffffffbfff9ff",
  "ffbg14/9dbfffbdff9ffdffdg13/9fffffffbg11/bfffdfbf9fdddffffdffdfdffbg165/cfadefddbdffea",
  "ag13/efeeefeg13/d9ffffc8g26/eg13/eaffefffffffd9g18/ag21/efefffeag13/9ffeeeg52/bg10/eae",
  "ffffbf9g38/efeg20/dg17/eefffefcfefeg24/effffefffffeffffffeefeffdg181/bfffffbbdffffffff",
  "fbbg12/dbg56/bffbg14/bffbffbbg12/dbffbbffffffffbfffffffbbbffffabfbfbbffffffffbfff9afff",
  "fbeg28/dg13/bg10/effffffffbfbbbfffdg15/bf9bbffbg154/bfffff9f9bfffbbg21/bg15/9fdfbfffbg",
  "21/9g21/bb9fff9f9f9bbbbfffbfdfbb9g191/dg29/dg47/dg44/ddfdffcdedfffffffcfffdg13/eeffffc",
  "cfffffeffdffddfdg21/dg15/cfffdffffffffdffdffffedfeefeg16/aafeffffffbfbbffffffffaffffef",
  "feeg14/bfbefeffag21/afffffffefffffffffefefffbfeffebfbbffbfffffffaafebffbffffffffbfbfff",
  "fecfdeffffffaeabffffffff8g18/eeffe8dfffebffffffddbg14/cdffffffbg11/bfff8eeffffffbfffcf",
  "fdfffbbdfaeabg154/efffffefdeg36/efffffcfeefeffffdfffffdg13/cg17/efeffeeg15/dfdfffdfffe",
  "eg17/efefcefffffbfdg12/ag14/effefffffffcafbfffffdg18/bffaffaffffffffbfbbfdff9bfdbfbbff",
  "ffdfffbefbfeaebg14/eafbeffffff8faadfffffffafffbfffafbeg12/8fbebefffffffddfdg13/affffef",
  "f9g11/bffffcefdf9fbfbfbfff9fdfafdeg14/eg10/eca9fdfffdfffffffcfffbfffeffeg26/dbdbg13/dg",
  "22/cceffadfdffffcff9fcffa9g13/"]

/-- Packed bitset 37 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask37 : Nat := sunMask% [
  "g13/dffffdddfffffffffdg24/ddfffffdg21/dfffffffdg15/dfffffddg63/ag24/bffffffffbfbg12/dg",
  "10/afffffffffefafffffffffbfbbg10/bg14/bffffffffafffffffffeffffffffbffffbg18/aefeffffff",
  "fffdg47/dbffffdg10/afeg19/bfffeg19/bfffffbg62/efffeg25/eefffffffffbfffffffff9bffffdfef",
  "feg18/bg29/dg13/cg20/efbbfffbag14/bfffbfbfbfffffffffbg17/ceg12/bg22/eg47/eg18/dfffbf9g",
  "172/effeg19/eeg19/eg24/efffffffefffffffffefffffefeg21/eg170/effdffbdfffffffdfffdffffab",
  "g13/bffffebffffffffbg25/afffffffffeff9fffbg17/babg13/bg10/ddfdfffdbffffffffbfff9ffffbg",
  "16/bfffffffdffdffdg13/dg23/dfbfffddfffffdffffdg168/efadeffffffffaag16/eeg15/dbg32/eg13",
  "/efffeffffffffbg40/efeg22/eeg52/bg10/efeffffbg63/dg26/eg31/efffffefffffffefeg184/bffff",
  "fffdfffffffffbbg12/dg57/bffbg14/bffbffbg14/bffbfffffffffbffffffffbfffffaffffbbffffffff",
  "bffffafffffeg42/bg10/eg35/bbg165/dffffbg38/9g29/9g22/bffffff9ffbfbbfffffdfffdg191/dg29",
  "/dg92/ddfdffffeg32/ccffffffffdffdffdg21/dg15/cfffdffffffffdffdfffffdfeeg31/bffffffffbf",
  "ffffffeeg14/bfbfffffbg39/efffffbfeffebfbbffbfffffffaffebg11/bfbfffffffdeg18/8g23/9dfff",
  "fbfffffffdbg14/cdg22/8feffffffbfffdffdfffffdfffag161/efdeg42/cfeefeffffdg19/dg17/effff",
  "eeg25/eg18/efffdffffffbg41/bfbg24/bffaffbg11/bfffffffdbfbbg13/eeg16/eefbfffffffcffafff",
  "fffffafffbfffffbg13/8fbefffffffffddfdg13/bfffffff9g17/efdf9fbfbfbfffbfdfag29/cag14/cff",
  "fffffeffeg26/dbfbg13/dg22/eeeffadfdffffcffffeg17/"]

/-- Packed bitset 38 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask38 : Nat := sunMask% [
  "g13/dfffffddfffffffffdg30/ddg29/dg22/dg97/bg35/eg11/bg35/effffefffeffeffffffffdg30/dff",
  "fffdg47/dfffffdg12/eeg15/effffffeeg22/eeg52/eg33/eg35/effeg83/eg40/bg17/ceg35/eg47/eg2",
  "9/eg166/eeffeg19/eeg22/eg29/efffffffffeg32/eg161/bfffffeffeffbg32/eg14/bg35/eg20/eg312",
  "/eg11/eeg17/eg17/bffffccg40/eg53/efefffeeg17/eeg52/bg10/efeg47/eg20/dg26/eg45/efeg184/",
  "bg18/bg70/bg17/bfffffbg17/bg18/bg11/bg113/bg154/bg12/bg98/dfdbffffffffdfbg316/dfffffcf",
  "eg39/efffffdg53/dg13/eg29/bg16/eeg16/bfffffag39/efffffffefffffbbg10/affffffbg15/eg11/e",
  "efffffffffdg37/dg41/eg10/cg12/eg310/dg47/eag29/ag41/eg16/eg10/eg11/eg36/ddg23/9g21/dfb",
  "fffffffffdfbg29/eag14/cfffffffeg30/bg38/eeefffdg11/cg17/"]

/-- Packed bitset 39 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask39 : Nat := sunMask% [
  "g13/dffffdddfffffffffdg31/dg29/dg22/ddg93/bffbg47/bg28/effffdffffffeeffcffeg26/eg18/dg",
  "47/dfffffdg10/efefffffffffbffffffeffffffeag14/bfffffffeg27/bg25/eg10/eeg21/eg17/bg17/e",
  "ffeg44/bg41/bfffffdg31/eg17/ceg35/eg93/dg12/dg17/eg15/efeeffffcg29/dg21/dg17/eg13/eg11",
  "/efffeg19/eg23/eg29/efffffffffeg29/eg170/eg14/dg23/eg14/bg35/effffffffdg11/eg312/eg11/",
  "eag17/eg17/bfffff8g41/bg10/d9g40/efefffeag17/eg64/eaeg45/efeg20/dg17/eefffffefeg45/efe",
  "g184/bg17/bbg88/bfffffbg17/bfffffffffbffffffffbg10/bbg82/bg23/bfffbg157/bg35/bg23/bg51",
  "/dg11/dfbg316/dfffffcfeg27/eg17/dg64/eeg19/bg11/bg34/bfffffbg39/efffffbfffffbfbbg10/bf",
  "ffbg18/eg10/eeefffffffffcg18/eg17/dg40/eeeg21/eeeg279/dg30/dffffffbg41/bg41/bg57/cfaff",
  "fffffffag36/ddg23/dg11/bfffffefff9fbfffffffffdfag17/eg11/eaffdg11/cfffffffeg30/bg38/ef",
  "eg15/dg17/"]

/-- Packed bitset 40 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask40 : Nat := sunMask% [
  "g13/dfffffddg63/dfffffffdg15/dfffffdddg93/bffbg14/dg32/bg11/bg14/bfag11/effffffeg15/eg",
  "10/eg18/dg47/dbffffdg10/afafffffffffbg14/bg50/bg62/bg14/bg17/effeg44/bg17/cg20/effbfff",
  "ff9g31/bg12/effffceg34/beg104/dfdg17/efffffffffeeffffeeeeffffcg29/dg16/defffdg17/eeg12",
  "/eg11/eeffeg19/eg23/eg21/efffffffefffffffffefffffffeg21/eg170/effdffbffffffffdg38/bg35",
  "/effdg20/ag309/efafffddbfffefag15/eeg17/bfffff8g41/bg10/d9g40/efefffeag16/eeg53/bg10/e",
  "aeg45/efeg20/dg17/eeg34/eg17/eefeffdg181/bg17/bbg70/bg17/bfffffbbg16/bfffffffffbffffff",
  "ffbg10/bbg62/bg19/bfffbg23/bg263/dfffffdg11/dg318/ddffffcdfffffffffcg18/eg17/ddg23/dg1",
  "5/cg23/eeg19/ag11/bg32/bfbfffffbg39/efffffbfffffbfbbg10/baffbg383/dg41/dg37/bg41/ag29/",
  "ag35/beg32/cfaaffffffffeg36/ddg15/bfffffff9g11/bfffffefff9fbfffffffffdfag17/eg11/eag14",
  "/cfffffffeg30/bg38/cfeg15/dffag14/"]

/-- Packed bitset 41 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask41 : Nat := sunMask% [
  "ffeefbfdcffffdfffff9dbffffffffcffbfbffeafbffffffffeefff9cffbdfdffffffbfbffffffebfafbcf",
  "fffbf9cffbg12/cfeffffbfbfbffceffc9caffffffffefffffdfffdg30/eg17/effffffbffffbffffdbg11",
  "/edfffde9ffffaffffdfbffffag10/dbbffffeffffdabbffffbfffdfffaafbg13/baaffffffffbffbfffee",
  "fffffffffeeeffe88faffbffffffdfffbffffffabaafafabfffffffffcefeff9feafa8ffffab9bffffdeef",
  "affffffaaaaffaafffaffffbffbffbfffefffffffbg11/bffaefbg29/bfffffffffeffeg20/effefeefbef",
  "ffffffeeffefaeffffeeffffefffebffebbffffbbffeefffffeg16/bfbbffffffeg10/ag10/bfffffffafa",
  "ebaefbfbbffffffefffffffaefbafafbabfffbbffffffefafffafaebffffffbbf8a9bffdbfbffcaffffcaf",
  "fffffffaffb9ag18/effag12/bfffffffafaabeafbfbaafeffaaffe9fafaefaffffffbfffbfbfff9aff8b9",
  "affeeffffff9efffffffffbdffddf9ff99b9g10/bffffbg15/d9bbffff9f9fffdbfffffffffbbbbff9bf9f",
  "f9dffff9ffbffffffff9ffbfdffbdffddf9ffffffffbffbg15/dfffffdeffffdeg16/eeg14/effefeg18/e",
  "feffeeffffeefefffefffffeffffeefefffffdg11/defeefeeg298/8abffffffffdde9fffcbffffffffbff",
  "b9ffbeabfffffffffefffd9bfffbfff9ffddb9fffffffbbaabfbfbf9f9g11/bfafffdfafffdbdfffffeeff",
  "dbfbffffeefffdffdg148/efffacadafddbdff9fadg14/aeefaffffffeeeffef99ffbff9ffbg12/efaafaf",
  "8bfdaeddffeffffdfffabfaf8fffafd9fdbfeeg12/afff8ffdbfffefffffffffefeffffag16/eeeg10/eff",
  "ffaeg24/efffffffffbaffffefeffffaffffaag11/eeg15/ag11/aeebffddf9fff8e9fffffff9fffdfffae",
  "bffffffffeg10/dfffdfffdf9ffffffffbaeffdaffbffd8fff9afe9f9ffedfddffffbbbfbf9ccf9g17/dg1",
  "47/aadbf8ffdaffeadfffaag11/bdbg13/eeefefefefeffffdbfdg17/cffdef9bffbfbffdffffffffceffe",
  "f9bbfbfceffbf9bfdaffbbfffbffdabffabbfffbbffefabff9bb9fffffffeffb9afaffbeffffffeefefff9",
  "bbffffffdbfdffdg10/abaaabfbfa9bffefdffffafbadaedfffff9ffbbbdffbbf9ff9bbbfbbfa8fffbg144",
  "/9fffbbfcff9ffffbbg13/9fffbbfbfffbg12/98fbffffff9bg12/bbffbb98ffdfddfffeffffff9ffbdbdc",
  "fffe9ffb9b9dff9addfb9fffffffbcff9eg146/dfdfffdf9g23/9g29/dg16/efeffffdeff9ffffffebfffb",
  "fdg21/9fdfffbeg18/dffccedffdceffffffffcfffdg14/eefffccffffdfffdffddfdfffffffefeefffeff",
  "dfcdcfffddg10/cfeg16/dffdfeeeefffcffdfbffffffbeafefffffffbaaffffffffbffbffffeeg14/bbbf",
  "febfbg15/effffefffffefbffffabfeffafeffebbeffebbbbffbfeefefbaaffabfaffabfffebfbefbfddbd",
  "ffffffffbabffffffff8ffbfafaaffafffffffefeff999bfb9fbffbfddbfbg12/cfffffafaffaaafeff8fb",
  "fdb8feffffdfbfffccedbfafbdbfaaaffefffdg147/eeffffcfdeffffffffeeg26/effefecfcefedfdfdff",
  "fffdfffffffffeefedfffdfdfdfffcffedfcfeffeeffffedfdfdfffeedeffffffffeeffefffdf9fbffbfff",
  "efeffffffffafbfffffff8ffffeg18/cceefeffbfbbffffbbffffffabfeba8fbfbb89bfff8cffbfffaefaf",
  "ffffff9bfbbfdeeffc8aeffaeaebfb9ffbb9f8f9ffccf9efffe9ffffa9fffffffaffb9efffffeg12/8f9af",
  "efffffffddf9fffffffbbbaff8fbf9e999fff9fff9fafaafeffaffe9bbf9f9fee9fc8aafeffffffa8ff9ef",
  "ffffffafbfffcca9g13/8ffffafaaabag27/bbbffffffefeffea8bf9fffffffd9g10/c8afbadfdfdf9ccf9",
  "acafa9abbbbffaffffe"]

/-- Packed bitset 42 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask42 : Nat := sunMask% [
  "g33/bfbfffffbg13/bfffbg31/bfffbg83/eg64/dffffffbg11/bg10/dffbg31/eg11/bfffeg11/efffefa",
  "fafffffffffdfffbg13/eg11/efffffffefafffffff9fffffffefbfffffffafag15/bffffffeg22/eeg65/",
  "effffeeg16/eeg10/eg14/bbffeffffffeg16/bfbbg44/bffbg14/aefbfffffeg14/efffffbfbffffffbg1",
  "4/cbffffcg12/b9g22/bg28/bg17/ag19/dfffffffffefffffffdg153/dfffffdffffffeg16/eeg17/efeg",
  "29/eg20/eg17/dfffffeeg309/dg19/bdffbfabg14/bg11/dffdg64/efffdffdg153/eadafffffffffeg16",
  "/eefeffffffffeffeffbffbg29/ag10/dfffaffafffffeffbffbg15/bfffffffbg20/eg16/eeeg15/eeg40",
  "/effffffag18/eg33/dffffffdg13/dfffaefffffffffeg18/dfdg14/affffffcfffffffdffffefffdffff",
  "ffbfffffffdg170/8ffdffffbdfffeeg11/bdbg14/eefffefeffffffdffdg23/dfffbfbffdffffffffcfff",
  "ff9fbfbfffffbfdffffffbbfffbffdbg10/bffffbbffdg13/bbffag18/bg10/dg17/abffff9bffefffffff",
  "fbffefdg14/bffdfffffbfbbff8g183/bg21/bg27/8fffffffffeg11/bfffffffffbfffffffefdg11/cfff",
  "eg152/df9g23/9g29/dg35/bg33/bg23/efffffeeg70/eg17/eg24/eg15/bebg10/eg12/bffffeg16/bbff",
  "fffbg28/bg18/effffbbbg21/bg12/dfdg24/affbffag13/b9ffbfffffffddg35/bffbffeffffdg14/dffb",
  "ag306/efeffffffffeg14/eg19/eeefeffbfbg21/bffff9fffffcfffffffefafffffffbbfbbfffffffceef",
  "ffffffff9ffbbg151/bfbfffddbbg18/efaeafeg43/8bg29/dfffffffbefffffffbbbfffffffe"]

/-- Packed bitset 43 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask43 : Nat := sunMask% [
  "g13/dfffffddg34/ddg34/ddg86/eg35/bg23/eg11/ag11/bfffffefffffbg33/eg27/efffefefafffffff",
  "ffdg29/efffffffffafffffffdg38/bfffeg19/bfffefbg29/bg33/effefeeffeg13/eeffffeeg19/bbffe",
  "ffffffeg16/bfbg29/bg33/aefbffffbag14/afffffbfbfffffffffag17/cag12/bg22/ag46/aeg18/dg18",
  "4/eg16/eeg19/eg47/effeg323/ag10/ddfffffcbg12/9fffeag10/efffffbg10/dff9g33/afffffafffff",
  "dg17/eg160/eeadefffffffffag16/eefeg14/bg32/efffffeffffdfffaffeffffffffbg40/eg24/eeg57/",
  "effffffag73/dg14/eg20/dg29/dffffeg18/dg165/bfffffffdfffffffffbbg12/dbg28/dg30/bffffdg1",
  "5/bbfbfffffbfffffbffbg18/bbffffbbfffbbg12/beffffbefffffffffeffffbbg37/effffffffbffag22",
  "/bbffffbg161/dffffbg41/bg49/bfffffffffbfbg10/dg191/dg29/dg93/efffffeeg70/eg17/eg23/eg1",
  "7/eafeffffffffaag16/eeg16/bfffffbg41/effeffeffeffbbfffffffeffag17/bfffffffdg44/dffffff",
  "bffffddbg34/bfffffeffffffbffffffdfffffdfffag161/efdfffffffffeg35/efffffffdfffffdg29/df",
  "ffeg29/eg18/eg10/bg41/bfbfffffbg18/bfdfffffcffffffbffbfffffffdbfbbfffffffcag22/ccf9eff",
  "fffffffag12/9ffffffeg14/9afefffffffddfdg18/efd9fffffffdfffbfffffefffffbfbfffffbffdaffe",
  "g26/cbbg21/affeg27/bbbg13/dg11/dg11/eafbaffdfffffffbafeffbfffbfffffffff"]

/-- Packed bitset 44 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask44 : Nat := sunMask% [
  "g20/dg35/dg27/dfffffffdg15/dg13/dg186/eg15/eg10/eeg17/dg28/defeg15/dfffffdg10/ag176/eg",
  "16/bg45/eg19/afffbfefffbg13/bfffbfbg17/dffffffeffffceffffffffeg23/effeg46/bg29/eg29/dg",
  "41/dg29/dg16/dffffdfffffffdg36/efffffeg16/eeg44/efffffffefffffffffefffffffeg21/efeg310",
  "/dffffffcbg16/eag14/dfbfffbffffffdg16/bg19/afffdfbg15/dffbffffeg160/ecafffddbfffffag15",
  "/eeg17/9fffff9g41/affffcfffffd9g40/efeffffag16/eeeg16/eg35/bffffefeffffag17/eg30/eg11/",
  "effffffffdg18/eg34/dg11/dffeffffffffdg199/bbg70/bg23/bbg16/bg18/bfffffffffdbbg29/effff",
  "bbfffffffffdg16/bg19/bffffdg17/dffffbg264/dg17/dg317/eeeffffefffffffffeg18/effffeeg36/",
  "eg15/efeg21/eeeg17/ebg11/bg16/eg15/bfbfffffbg39/efefffbfefffbfbbffbfefffffabffbg19/dg1",
  "1/afffffffffcg23/9fffffbffffffddg15/cfffffffbg11/bfffcfeffffdg18/ag161/cg11/eg27/effef",
  "fcfeeffffdg21/dfffffffdfffdffeffefefffefffffdfffffffeg11/eg18/eg10/ag41/bg29/bffffcg18",
  "/bffffdfffffcafffffag16/ccg12/affffffffeg36/ddg15/9fffffff9fffdfffffffbfffffefffbfbfff",
  "bfefffdcg30/cag14/cfffffffeg30/bg26/dg11/cfefffdfdfffffcffffffag14/"]

/-- Packed bitset 45 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask45 : Nat := sunMask% [
  "g19/bfbg29/eg17/bfbg11/bfffffbfbfffbg19/bfbfbfffefffbfeg49/eg24/bg22/efffffefffffeffff",
  "ffbg28/ebbffffbg24/bfeg15/eg10/effffeg13/dg10/affffag12/deffff9fffff8ffffab9fffffffefa",
  "ffffffaaffffbbfffbg155/bfffffffffeg56/afefbaeffffbg14/efffafeffabfffbg13/afefbg15/dbfb",
  "ffdbffffdaffffffffefffbag42/affffeaffffag12/bg11/bg10/bfffbbag21/bdffddfbffbdb9g39/dfd",
  "fffdbg12/bff9fffff9dffffbffbffffffffbffffdffbffffdg10/bffbg28/eg16/eg39/efeffeffffffeg",
  "11/efffffffeg18/efeffeg310/dffbfffcbg12/9ffbebg38/bfffbfffffdf9g17/dfeg11/eefffbfbffff",
  "effffdg156/ebdafffbfffffag16/effeg11/eg26/effafffffag10/dfffeffffffffefffffbffeg20/bg2",
  "0/eg16/eeg58/effffffeg17/eeg29/efffdg16/dfffffffffbffffffffeg20/dg13/dg15/bfdfffffdfff",
  "ffffffbfdg174/8ffdfffffffffebg12/dbg15/efeg10/dffdg20/defbfffbfbffdg12/ef9fbfbfffffffb",
  "fffag21/bfffffbbff9fb9g11/9ffbg26/dg17/bfbbffffb9fffeg12/edg10/bg11/bbffbfb9g164/bg17/",
  "bbg28/bg17/bbf9g23/dfffffffffbfffffbfdg170/dg23/dg29/dg23/deg16/dg23/dg166/bfffffffffb",
  "fbg69/bfffffbg11/bfffffbfbfffffffffbfbfffbfffffbg11/ddfdffffffffbefffffffffcffffefbfff",
  "eg18/bffffffddg15/cfffffaffffabbffffbfffdfcffffffdg11/bffdbfbeg161/cfdeffffffffeg27/ef",
  "fefeffffffffdfdfffffdg13/dfffdfffdfffdfffdfffefffefffffdfdfffffeefeffffffffeg18/eg54/b",
  "ffffffbffffffaffffb9ffffb89ffff9cg17/bffbbffefffecefffafefffb9fffbfffffffcffdeffffbg13",
  "/efffbg32/ddfdfffffffbfffffcfffde9ddfffffffffafefffffeffebbffbf9feeffc9fafeffffffb9g18",
  "/cbbg21/effeg36/effffeg24/efefffffdfffbfcffeefff9ebfffffbfffff"]

/-- Packed bitset 46 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask46 : Nat := sunMask% [
  "fffffffae3ffc841ffc840fffffffff86fffff41ffffffffc8f3ffd84fffefc8ffeae2fffb73ffeaf2ffd9",
  "51ffc84g15/d844ffd951fffc44ffc840ffd95fffe84ffffb3ffff919ff991bffd919ffffffffb95ffffd5",
  "dg10/3bg10/19ff991bff9919ffbb3bffd939ff9d5fffffffff9f99ffffffff9f19ff9d59fff9f9ffdd5ff",
  "f991fffbe2ffff800ffab22ffc8f4ffffffffba6ffff801ffffffff88g10/affaff89f2ffb9f3ffaafafff",
  "b00fff84fffffffff9d11ff8944ff9919ffccf0ffffffff880fff884fffbaaffff911ff9900ffc901fffff",
  "fff8c4ffffa0g15/df44ffaf00ffba22ff9d91ffaa22ff8900ff884fffffffff9c00ff8804ff9911ffac60",
  "ff8802ff890fff880fffba2ffffa24ff8a24ffea26g16/75ffffffff8a76ff8a2fffff64ff8a26ff9b35ff",
  "aa2eff8f24ffaa6fffffffffaeacff8a24ff9bf7fffe64ff9b35ffca3fffbag11/c44ffcc44ffce44fffff",
  "fffcc4ffffc45ffffffffee76ffcf44fffffffffeefffdd55fffe66ffcd44ffccg10/dd55ffffffffdffdf",
  "fcc44ffccf4ffcc4fffcccffffb2ffff980ffc900ffdb11ffffffffc94ffff90fffffffffcdf6ffc920ffe",
  "ff0ffd933ffd995ffeb22ffc900ffc95g16/917ffdf11ffcd40ffc9ffffc90fffe90ffffe6ffffd55ffcc4",
  "4ffcc64ffffffffcc6ffffc45ffffffffeffeffccf7ffef4fffee66ffdf55ffee6fffcd44ffcc6ffffffff",
  "fcc44fffc44ffdf55ffffffffcd46ffcc4g10/e6g10/e44ffff46fffffffffc4ffffd55fffffffffcf6fff",
  "d75g10/c6fffffffffe66ffff44fffcg11/d4ffffc4cfffd55fffc44fffc44fffc4ffffeeffffa2ffff94f",
  "ffc800ffc808ffffffffdc4ffff801g14/ef2fffef00ffc802ffd911ffeaaaffc900ffcc4fffffffffcc08",
  "ffd915ffd9f1ffffffffc800ffd90fffca0fffbe2ffff820ff8820ffe840ffffffff995ffffa6bffffffff",
  "88b2ff9931ffaff0ffc80fff9b13ffaa62ff8901ff884fffffffffae22ff8814ffdf55ffffffff8801ff88",
  "0ffff80g148/aaffff840fff9f1fffa00fffffffff95ffff80g10/83ffff911ffff00fffc0afff911ffff2",
  "2fff940fff84g10/e22fff88cfff911fffcc0fff800fffffffff8cfffff6g10/c6cfff821fffffffffb4ff",
  "ff809fffffffff932fff801ffff0g16/efefff904fff84g10/c00g11/5fffc40fffa22fff80fffff0fffba",
  "fffffaf0ffddf5ffc8f8ffffffff88fffff8f1ffffffffc8f2ff88f0ffeff1ff88ffff99f1fffafaff89f0",
  "ffccg10/8cf0ffcff4fffbf3ff8cfffffff0ffffffffag149/baaffffa90ffffffffeaa2ffffffff8aefff",
  "fec5ffffffffaab2ff8a80ffaf80ffcec6ffbbf3ffaaa2fffb81ff8acfffffffffcec4ff8ff4ff9b91ffff",
  "ffff8a84fffa8fff8a9fffbf6fffff19ff8f08ffcf08g10/4fffff49ffffffffef3affaf0affef4cffcf4e",
  "ff9f19ffffaaff8f08ff9fcfffffffff9f08ff8f0cff9f19ff9f59ffffffff9f1fff9f1fffba2ffff8afff",
  "fb3fffce6fffffffffa86ffffc6fffffffffa83fff882fffef2fff882fffbb3fffaa2fff99afffaa6fffff",
  "ffff8cffffaa2fff993fff8c6fff892fff88afff8f2ffffb3fffff15ffd91ffffb37ffffffffd95ffff91f",
  "ffffffffdfffffd915ffff15ffffffffd915fffb37ffff15ffd95fffffffffdd95ffd915ffddbdffdd55ff",
  "d915ffdf1fffff7ffffe6ffffc46fffcc7fffc46fffffffffc4ffffd57fffffffffc76fffdd7ffff66ffff",
  "fffffd57fffe66fffd4ffffccg10/d57fffd46fffffffffcc6fffc46fffcfffffccfffbafffffef4g20/9a",
  "fffffag10/cef6ffffffffaff5ff8af6ff9bf5fffbf7ff8bf4ffceg10/dfffff8bf4fffff5ff9ff5ffffff",
  "ff8afffffag11/800ffc804fffc44ffffffff884ffff901ffffffff9832ff8f02ffaf88ffa802ff991fffa",
  "a22fff900ff884fffffffff8c00ff888cff99f9ff8e58ff8af0ff880g17/33ffeaf3fffbf3ffffffffea7f",
  "fffe77fffffffffa33ffea33ffef33ffea33fffb37ffea33ffeb33fffa7fffffffffeebbfffa37fffb37ff",
  "eeffffee33ffeabfffea3g147/ba2ffff904ffc824fffa26ffffffffee6ffff845ffffffff8836ff8d04ff",
  "af44ffffffffd915ffbb37ff8904ff995fffffffff9c8cff881fff9917fffc4fff8804fffc4fff8f1fffff",
  "2fffff41ffdf13ffef01g10/4g15/cf32ffcf20ffff51ffcf02ffff33ffef22ffcf00ffcf4fffffffffcf8",
  "0ffcf04ffdf51ffcf60ffdf00ffff0fffcf0fffbaaffffd44ffffffffc901fffffffff84ffff9f1fffffff",
  "f8f32ff8802ffaf01ffc802ff9911ffaaa2ff9f08ff884fffffffff8c10ff9955ff9999ff8c40ff8804ff8",
  "80fff880fffbe2ffff911ff8800ffc800ffffffffae6g15/883affffffffaf00ffcc4effffffffaabaff9f",
  "19ffcc4fffffffff8f8aff8f04ff991fff8fc0ff8810ffffffff88ffffff6fffffffffcf00ffdff1ffffff",
  "ff8f4fffff0fffffffff9fb3ff8f88ffffffffaf22ff9ff1ffaf22ff8f00g14/af00ff8f04ff9f11ff8f4f",
  "ff8f12ff9f0fff8f0fff"]

/-- Packed bitset 47 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask47 : Nat := sunMask% [
  "fffffffa63ffc841ffc840fffffffff84fffff41ffffffffc873ffc84fffefc8ffea62fffb73ffeaf2ffd9",
  "51ffc84g15/c844ffd951fffc44ffc840ffd95fffc84fffbb3ffff919ff9919ffd919ffffffff995ffffd5",
  "dg10/3bg10/19ff991bff9919ffbb3bff9919ff995fffffffff9d19ffffffff9f19ff9d59fff9f9ffdd5ff",
  "f991fffba2ffff800ffab22ffc8f0ffffffffaa6ffff801ffffffff88bfffffffffaff2ff89f2ff99f1ffa",
  "afafff900fff84fffffffff9d11ff8904ff9911ff8cf0ffffffff880fff880fffbaaffff911ff8900ffc90",
  "1ffffffff884ffff80g15/cf44ffaf00ffaa22ff9911ffaa22ff8900ff884fffffffff8c00ff8804ff9911",
  "ff8c40ff8800ff890fff880fffba2ffffa24ff8a24ffea26g16/75ffffffff8a36ff8a2fffff64ff8a26ff",
  "9b35ffaa26ff8f24ffaa6fffffffff8eacff8a24ff9bf5fffe64ff9b35ff8a3fffbaffffff7ffffc44ffcc",
  "44ffcc44ffffffffcc4ffffc45ffffffffee76ffcf44fffffffffeefffdd55ffee66ffcd44ffccg10/dd55",
  "ffffffffdffdffcc44ffccf4ffcc4fffcc4ffffb2ffff900ffc900ffd911ffffffffc94ffff90fffffffff",
  "cdf6ffc900ffeff0ffd913ffd911ffeb22ffc900ffc95g16/915ffdf11ffcd40ffc9ffffc90fffc90ffffe",
  "6ffffd55ffcc44ffcc44ffffffffcc4ffffc45ffffffffcffeffccf5ffef4fffee66ffdf55ffee6fffcd44",
  "ffcc4fffffffffcc44fffc44ffdf55ffffffffcd44ffcc4g10/e6g10/c44ffff44fffffffffc4ffffd55ff",
  "fffffffcf6fffd55g10/46fffffffffe66ffff44fffcg11/d4ffffc44fffd55fffc44fffc44fffc4ffffee",
  "ffffa2ffff90fffc800ffc800ffffffffc84ffff801g14/cf0fffef00ffc802ffd911ffeaaaffc900ffc84",
  "fffffffffcc00ffd915ffd9f1ffffffffc800ffc90fffc80fffba2ffff800ff8800ffc800ffffffff995ff",
  "ffa23ffffffff8832ff9911ffaff0ff880fff9911ffaa22ff8901ff884fffffffffae22ff8814ffdd55fff",
  "fffff8801ff880ffff80g148/a2ffff800fff9f1fff800fffffffff95ffff80g10/83ffff911ffff00fff8",
  "02fff911ffff22fff900fff84g10/e22fff88cfff911fffc40fff800fffffffff80fffff2g10/c44fff801",
  "fffffffff94ffff801fffffffff932fff801ffff0g16/ef6fff900fff84g10/c00fffffffffdf5fffc40ff",
  "fa22fff80fffff0fffbafffff8f0ffddf5ffc8f0ffffffff88fffff8f1ffffffff88f2ff88f0ffaff1ff88",
  "ffff99f1fffaf2ff89f0ff88g10/8cf0ffcff4fffbf3ff8cfffffff0ffffffff8g149/baaffffa90ffffff",
  "ffeaa2ffffffff8acffffec5ffffffffaab2ff8a80ffaf80ffcec6ffbbb3ffaaa2fffb81ff8acfffffffff",
  "cec4ff8ff4ff9b91ffffffff8a80fffa8fff8a9fffbf2fffff19ff8f08ffcf08g10/4fffff09ffffffffaf",
  "3aff8f08ffef4cffcf4eff9f19ffffaaff8f08ff8fcfffffffff8f08ff8f0cff9f19ff9f59ffffffff9f1f",
  "ff9f1fffba2ffff82ffffb3fffcc6fffffffff886ffffc6fffffffff883fff882fffaf2fff882fffbb3fff",
  "aa2fff89afffaa6fffffffff8cffffaa2fff993fff8c6fff892fff88afff8f2ffffb3fffff15ffd91ffffb",
  "37ffffffffd95ffff91fffffffffdfffffd915ffff15ffffffffd915fffb37ffdf15ffd95fffffffffdd15",
  "ffd915ffd99dffdd55ffd915ffdf1fffff7ffffe6ffffc46fffc47fffc46fffffffffc4ffffd57ffffffff",
  "fc76fffd57ffff46fffffffffd57fffe66fffd4ffffc4g10/d57fffd46fffffffffc46fffc46fffcfffffc",
  "cfffbafffffef4g20/8afffffag10/cef6ffffffffaff5ff8af6ff9bf5fffbf7ff8bf4ffceg10/9fffff8b",
  "f4fffff5ff9ff5ffffffff8afffffag11/800ff8800fffc44ffffffff884ffff901ffffffff8832ff8f00f",
  "faf88ff8802ff991fffaa22fff900ff884fffffffff8c00ff888cff99f9ff8c50ff88f0ff880g17/33ffea",
  "f3fffbf3ffffffffea7ffffe77fffffffffa33ffea33ffef33ffea33fffb33ffea33ffeb33fffa7fffffff",
  "ffeebbffea37fffb33ffeeffffea33ffea3fffea3g147/ba2ffff904ff8804ffea26ffffffffee6ffff805",
  "ffffffff8836ff8904ffaf04ffffffff9915ffbb37ff8904ff995fffffffff8c8cff881fff9915fffc4fff",
  "8804fffc4fff8f1fffff2fffff01ffdf11ffcf01g10/4g15/cf32ffcf00ffff11ffcf02ffff33ffef22ffc",
  "f00ffcf4fffffffffcf00ffcf04ffdf11ffcf40ffcf00ffff0fffcf0fffbaaffffd44ffffffffc901fffff",
  "ffff84ffff9f1ffffffff8f32ff8800ffaf01ff8802ff9911ffaa22ff8f00ff884fffffffff8c10ff9915f",
  "f9999ff8c40ff8800ff880fff880fffba2ffff911ff8800ffc800ffffffffaa6g15/8832ffffffffaf00ff",
  "cc46ffffffffaabaff9f11ffcc4fffffffff8f00ff8f04ff991fff8f40ff8810ffffffff88ffffff6fffff",
  "ffff8f00ffdff1ffffffff8f4fffff0fffffffff9f33ff8f88ffffffffaf22ff9ff1ffaf22ff8f00g14/8f",
  "00ff8f04ff9f11ff8f4fff8f10ff9f0fff8f0fff"]

/-- Packed bitset 48 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask48 : Nat := sunMask% [
  "fffffffff3ffff57ffdf52g16/53g11/7g17/3ffffffffefffffdf7g21/dfdfffdfd3ffffdeffcf52ffff7",
  "g22/bfffffbg11/bg31/bfffffbffffffffbg23/bg26/bffffffffbbg18/eefff8fefffffffffafffffcef",
  "ffffffffeeg10/affafffdg10/ag23/9ffbff89eeff99fbffddfeffffffffaaefffb9g156/66fffff6ffef",
  "76g16/77ffffffffef76g10/eeg14/af6fffaf7g17/efffafeeffbff7ffffffffbf7fffef7g16/c46fffcf",
  "6ffce46ffffffffcc6ffffd57g44/df7fffceg10/df77ffffffffdfffffdcffffccfeffef6ffffdg11/bfb",
  "ffff5fffdb5bfffffffffb5fffff5g24/bfffb7bg15/b7ffffbg17/bdfffdf7bffdfdfffdbffffff7ffffb",
  "g12/7fffff6fffef7fffffffffefefffffeg23/efffff7fffffffffef6fffef7fffeg11/efffffffefffff",
  "7g11/7fffff6g22/edfffffd6fffffffffcdffffdd7fffffffffef6g17/7g21/eg17/efefffdf7ffffffff",
  "fcd6fffeg161/a62fff862ffe843ffffffffd95ffffa6bffffffffeef6ffffffffaff2fff95fffffffffaf",
  "7fffbfffff8g17/cfdfffff77ffffffff8a43ffaaeffffdg156/c3fff9f3fffaf2fffffffff9dffff8dg10",
  "/eg12/c2g16/effff9fffffag12/e3fff8cefffddffffeeeg15/9g17/cfefffc63fffffffffb6ffffc6g23",
  "/7g22/dfffffag12/63g11/7fffffeg27/ef7fffdf7ffccg10/ddg16/eeg10/eff7g20/cffffffeg10/cff",
  "7ffcffffffff7g11/7g165/bg13/3fffffffffbfffffff7g11/7g17/7g21/bg13/7fffffffffbf3fffffff",
  "ffbf7g22/7bg10/5ag10/5fffff5bffffffffeffeffffffffef5effff5g15/8f7fff9g13/7bffcfdefffff",
  "bff9fdfffffffffbf7fffbg12/9fffffb7fffdf7g10/9fffffd7g39/bf7ffffdfffffbg22/997fff9dffff",
  "997fffbbffffbg18/bg17/9g59/bg13/7fffdg11/dfffffdf7g167/6g20/dg17/eff6ffffffffaff7g20/c",
  "fffffdg11/dfffffaffefffff7g14/ag20/6fffe46fffc4fffffffffcc4ffffd57fffffffffe76ffffffff",
  "efcefffd57ffffffffefeffffd7fffceg16/ceceffddffffdfdeffdff6ffeeeg18/3fffffffffbf3g17/7g",
  "20/eff3fffbfbffffffffefffffebfffffbg10/effbfffbfffffbf7ffffffffeff3ffebfffffbg300/4fff",
  "ff5fffef6g27/effeg10/5g15/ef6fffdf7fffeg13/efffeffeffdf5fffdfeeg10/6g17/56ffffffffcf47",
  "fffffffff84g17/77g10/43ffffdfffffffffafefff9fffff8ag13/3g15/dcfff884fffffffffb9g11/bdf",
  "fffaeeg14/eeeg15/eeg17/ddfffffffffafffffdfffffdg11/afebff8fcfffbbffff9feeff98fafffffff",
  "fb9g18/dafffff3ffffffffcfdfffffdg12/7g17/3ffffffffeg23/affbffcfdeff9fd3ff9fdfff8ff6ffb",
  "fffffbfffff"]

/-- Packed bitset 49 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask49 : Nat := sunMask% [
  "g69/bffffffffefffffdg23/dfffffdffbffffffffcffeg27/bfffffbg118/bg24/bfeg15/eg10/eeg13/b",
  "g14/ag23/dffbff89fffffdfffffdfeffffffffaaffffbbg156/eefffffeg32/effeg26/afefffeg19/eff",
  "fafefffbg17/eg26/efffffeffffffffcg53/dg29/dfffffdfffffdfffffeg18/bfbffffdffffbdbg10/dg",
  "30/bfffffbg15/bfffffbg22/dffbffffdg16/bg42/eg51/eg11/efffffffeg23/eg311/eeffffcbg10/df",
  "fffaebffffffffeeg28/eg11/8g17/cfdg15/eacbffeeeffffdg307/effffeg11/effffeeg52/bg12/eg46",
  "/efffffdg16/dg17/eeg34/cg17/cfffffcg186/bg13/bg69/bg23/bfbg35/bg11/bg26/effeg32/bfffff",
  "dg17/cffffffffbffdg11/bfffffbg162/bg95/dg17/dg457/bfffffffffbfbg41/bfffffbg15/bfffffbg",
  "17/bfffffbg13/bfffbfffffbg300/cg11/eg27/effeg10/dg21/dfffffeg13/efffefffffdfdfffffeeg1",
  "0/eg18/eg22/eg45/afffff9fffff8bg29/dffffccefffffffffb9g11/bdffffbeeg14/eg36/ddffffffff",
  "fbg11/dg11/efebffffcfffbbffffdfeeffd8faffffffffb9g18/dag14/cfdg45/eg29/cfdfffdfdfffdfd",
  "fffcfffffbfffffbfffff"]

/-- Packed bitset 50 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask50 : Nat := sunMask% [
  "g15/7ffdg32/7g17/7g14/dg23/dfffffdff7g10/77g83/bg59/bg28/eefffcfeg15/eg10/eg11/bffffff",
  "dg10/eg23/dffbfffffffffdfffffdg10/afeg168/6ffeffeg17/7ffffffffeff6g26/afffffeg23/affff",
  "ffff7g34/5ffffff6ffcfceffffffffcffffffff7g80/dfffffdfffffef6g18/bffffffffdfdbg88/dfffd",
  "ffbffffdg11/7g17/7fffff6fffeg19/eg23/efffff7fffffffffefefffeg17/efffffffeg17/7fffff6g2",
  "2/efffffffeg17/7g11/eg17/7g39/eg19/6g166/6afffcf7fffffbg15/eebfffffffffef6g15/d5g21/dg",
  "17/dfdfffff77ffffffffdff3fffeeg161/cffffdf3fffefag15/eg24/cg42/3fffcfffffddffffeeg34/e",
  "fefffeeg16/eeg65/eg46/eg10/cg11/dg17/eeg34/cg17/cff7ffdffffffff7g11/7g179/bg17/7g11/7g",
  "17/7g47/bg34/7bg11/bg26/effeg16/7g15/ag23/effffffffbg14/bg29/dg59/bg35/dfffff9fffffdff",
  "fffbg120/dg17/df7g209/6g105/e46fffccfffffffffcg18/eg12/effffd57ffffffffefeffffdffffdg1",
  "7/cfcg18/6ffeeeg18/bg11/bg17/7g38/efffffeg17/eg14/7g11/3ffeg307/5fffff5g33/effeg10/5g2",
  "1/dg23/efffffdg19/7g136/dg46/eg36/ddfffffffffbfffffdfffffdg11/efebffffcfffffffff9fefff",
  "dcfag29/afffffbffffffffcg47/eg29/dg11/dfffffdffeg14/"]

/-- Packed bitset 51 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask51 : Nat := sunMask% [
  "g14/77ffffdg27/dff7ffff7fffffdffffff7g14/dfffffff5g15/df57ffdfd7ffffdfffff7g33/dg47/9f",
  "fbffffffffbfffffdfffff9g11/dg11/dffbg11/bg21/dffffffeaffccfeffffffffbg17/cg11/bfffffcd",
  "feg32/ddfbff8feffffdffffcdg10/afag18/bfffff3g14/bg35/bff7g20/bg14/7ffbff7g17/bg29/7ffe",
  "ffeg26/cff7g14/8ff7ffffffffafffff8fffffbg14/effafffffdff7g34/5ffffff6ffcfceffffffffcg2",
  "3/ef66g10/eg51/cfffffdfffffef6g27/dfdg17/efffffffffcff7ffff77ffffffffdf77ffffffffefeff",
  "fdfffffff5g17/57ffdfffffffcfffffffffeg19/7fffff6effeffeffffffffefffffffeg23/efffef6eff",
  "ffffffefefffefffffff6fffffffffeffeg10/7g11/7fffefeg22/ef6fffffeg35/7g11/6g33/dg23/dfff",
  "ffeg18/5fffff5fffffbbffffffffdfffffffbg17/7fffff1fffff73g10/bfffffffffdf5g11/3bffdf17f",
  "fdff7ffffffffdfdg311/cffffdf3fffe8ag16/eg11/7fffff77ffff0g29/6g11/3bfffffffffd13fffccg",
  "34/efefffeag17/eg17/6g35/6g10/e26g11/7fffeeg28/efeffffffffcffeffffffffdg17/cef7g32/eg1",
  "7/ccf6ffdff7fffff7g11/eg166/dbg10/bbg29/7g16/d7g10/bg11/dg18/7ffff93g16/bg17/7bg10/bbg",
  "16/ebffffffffefffffff6fffff7fffef6eg10/efffafffffffeg11/2fffeffffffffbg14/bf3g27/dg11/",
  "bg35/9g11/bg11/bg11/dg17/dfffffdfffffbg25/5g15/dg26/7ffff3g17/bfffffffffdg17/df57ffdff",
  "fffdfdfffdf1g24/efffff7ffffcg36/7g34/cg11/77fffff7g10/cfffff5eg44/9g17/dff7g38/dg11/df",
  "ffff9ff7g20/bg24/dd7fffccfffffffffcg17/deg12/effffcceffffffffefefffffffffdfcfffffffffd",
  "df7ffcfcfffddffffcffffffefeffeeeg17/7bfffefffffffbffffffffeeg23/e77ffff3g21/efffffff7f",
  "ffffffffeebffffff7ffff37ffffffffee3bg173/7g32/dff7fffff7g20/bfffffdg17/dfffffdfffffdff",
  "7ffffffffdg25/5fffff5fffffdg27/cfffffef7effff5ffffffeffffffffefffffcfffffff7fffffffffc",
  "fffffef7fffffffffcfffffdf5fffff7g17/5g11/9g29/7g11/1fffff9bg10/bg11/dg10/d33ffff57g15/",
  "d1fffff3g27/ccaaffffffffaeg16/dg17/cccfffffffffafbfff9fffffdfdfffffffffefbaffffefffddb",
  "fffcfefffdc9g29/eaffdffbffffffffcfffffffeg27/efeaffffffffefeg27/dg11/cfeffffffag14/"]

/-- Packed bitset 52 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask52 : Nat := sunMask% [
  "g20/dg30/7g17/7g14/dfffffff5g15/df57ffdfd7ffffdfffff7g81/bffbg20/9g26/bg11/bg21/dfffff",
  "feafffffeg26/eg18/dg37/bfffffffffdfffffdg10/afag24/3g50/bff7g20/bg14/7ffbg20/bg29/7ffe",
  "ffeg26/eff7g14/bg11/afffff8g23/bfffffdff7g34/7ffffff6ffcfceffffffffcg89/dfffffdfffffef",
  "6g27/dg19/efffffffffeff7g17/7ffffffffefeg11/5g17/57ffdfffffffefffffffffeg19/7fffff6eff",
  "eg11/efffffffeg23/efffff7fffffffffefefffefffffff7fffffffffeg25/7g28/efffffffeg111/eg18",
  "/7fffff7ffffffbffffffffdfffffffbg23/3fffff73g10/bfffffffffdg13/bbffdff7ffdff7g322/cfff",
  "fdf3fffefag40/8g41/bbfffffffffd9ffffccg34/efefffeag17/eg65/ag17/eg28/efeffffffffcffeff",
  "ffffffdg17/eef7g32/eg17/eff7ffdff7fffff7g190/bbg47/7g10/bg35/b3g16/bg17/7bg10/bbg26/eg",
  "19/7g15/ag19/bfffeg23/bg29/dg59/bg47/dfffffbg122/7g335/7fffcg10/cg18/eg17/dg10/eg11/dg",
  "17/cg11/dffffffefeffeeg18/7bg11/bg40/3g21/efffffff7fffffffffeffffffff7ffff37ffffffffef",
  "3bg310/7fffff7g33/eg13/7g21/dfffffff7fffffffffefffffef7g15/df7fffff7g29/9g41/9fffffdg1",
  "1/bg11/dg11/bg22/dbfffffbg27/cfaaffffffffeeg35/ddfffffffffafbfff9fffffdfdfffffffffefbb",
  "ffffefffddbfffdfefffdcbg29/eafffffbffffffffcfffffffeg30/bffffffffefeg27/dg11/dfeffffff",
  "ag14/"]

/-- Packed bitset 53 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask53 : Nat := sunMask% [
  "g20/dg27/dg13/dg29/dg15/dfffffffdfffffdg87/bg50/bg11/bg21/dffffffeafffffeg45/dg37/bfff",
  "ffffffdfffffdg12/ag24/bg14/bg35/bg62/bg32/effeg26/cg17/bg11/ag26/effbfffffdg47/cfcefff",
  "fffffcg23/effeg68/dfffffefeg47/efffffffffeg29/efeg11/dg21/dfffffffefffffffffeg25/efffe",
  "g11/efffffffeg23/eg15/efeg11/efffffffffeffeg26/eg26/efffffeg160/bg23/bg17/bg23/bbffdff",
  "fffdg330/dfffffeag17/eg23/8g41/bg10/d9ffffeeg34/efefffeag17/eg64/eaeg16/eg28/efeffffff",
  "ffcg11/dg17/ceg53/efeffdg188/bg10/bbg58/bg35/bbg16/bg57/eg59/eg53/dg47/bg11/bg47/dg79/",
  "bg17/bg27/dfffffdg38/eg10/cg71/cg29/cg178/dfffffcg10/dg17/deg17/dg10/eg50/effeeg31/bff",
  "ffffffeg31/bg39/eg13/bg11/bbg350/cfffffeffeg44/efffffeg17/dg37/bg41/bg17/bg53/bg27/cca",
  "fffffffffaeg16/dg18/ddg11/bg23/bbffffefffddbfffffefffdfbg29/eeffdg11/cfffffffeg39/efeg",
  "41/effffffeg14/"]

/-- Packed bitset 54 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask54 : Nat := sunMask% [
  "ffb0022f32200ff8208f302fffffff0ff8ff0f3144ff30400f320g12/22f332g12/00f300f9fb8f11ff11f",
  "4f31f8ffbfa44f74400ff0080f700f1f3000fffb0115f953f7f37337f37115f95ffffff515f9ff35f15195",
  "f3555ff55g12/115f15337ff7ffffff555f57f55f1f575f55b77f37ffffff195f17915f1fffffff115f151",
  "1df3588cea8ffffff004a02014208ffffff426f84f4430488cf8f00f201fffffff04a024f565cg12/00420",
  "ff2622f02cf0015531788cbf838424000420005420000430288cfa8g144/2f6a32ff62326ffe762f73f2ff",
  "ffffff6ff2ff6776ffffff2f7232ffffff6f66322ff2363f7bf3ffffff2f7233ff72ff2fefb22fe3bfafea",
  "faaf6232ffffff3f73332f62322f7f33g144/124f002afa02024a22124a80ffffff424f80fffb050a4f00g",
  "12/466e44125a10335bf1ffffff064a00024a2f224f02aeebfcffffff1f4a00024a00024a00034a00024fa",
  "004df04244306844af7f4420cffffff666fa6fc43040d42042ff266ffffff4ce204667a36355bffffffff0",
  "f4f1504420f8cdf8c15ff95accafc0cc214ffffff044204f4420f06ffa42f4a00204202206b022043f0fff",
  "fffe06f80f54754284258207200fffffff0420a6577547f5ff5ffffff204f2020430f205f8fffffffaccaf",
  "8204200204200f04f002146f0224f22004a00004202004b4200f200ffffff404ff0f263260af60420f20af",
  "fffff464ef4007210f15g15/10420f226ff20443fc88fafc204200117f1f084240454644005f2f044a4200",
  "4242004a4f004240ffffff414fc1f043458ccac8f0f240g12/0052f0f37bf3ffffff3142408afbcf084ff0",
  "26e376c8daf87f666699dbd9204240ffffff004f600fff000fff030fff020fff00ffffff6fffb6ffff150f",
  "ff000fff0fffffff0fff040ffff0bffff9ffffff0fff000fff0f0fff010fff148ffffb2fff032fff220fff",
  "02ffff001fff24afeafaafefaabffbbfafeaeaffffffefffaaffffaeafeaaaaffaaaffffffafeaaaaffaba",
  "bffbfbffffffffeaaaafeaafafefaaafebbeafeafaafefabafeaaaafebafffffffbfffbb005b002262a244",
  "4a02236222fffffff04f80f8cb8c294600g13/042800052f0g12/00f200115f1f004f01044b1488caf8044",
  "240096200004b00284200g12/4462ff444a0f4442ffffffff555fdff6430f4d422fc4f20fffffff66622f4",
  "4521fff7bffffffff44460f44f20f644f0f44f33fcccaff766b2f64422fffffff44420f444f6f706f0430f",
  "60631ee06g13/06f84f867f4386604307f04ffffff32662630f61431fff5ffffff30660430661f306f44f5",
  "77f5bfeeff306e0574ef443ff604f0f684306f25f04a48f0424ffafa42f04350fffffffddfd9f04744f842",
  "40ff7240fffffff44644f0565cf3fbf1ffffffffcbc8f2636ff04f41f44354f8faf8f04242ffffffffcef8",
  "g12/007a00ff7322447e4688fa8cffffff407f80f173f528f244g12/407200ffffff317bf1ffffff98faa9",
  "00730f0f7f61ffffff88faf8c8fa88117311887200087200007f30g144/115b31005322805f22115731fff",
  "fff405fa8f9f32588daa8g13/05f20005238337bf3ffffff0052202f736f005f6804f3f4ccdefc08da2080",
  "5222f0522004523f005f205c4e4d4c464f4fce574cc645ffffff4c6fc5ff5755eccecdccfeddg12/4cf6f5",
  "7f5ff7ffffff4c4645ffffff4c4f455d5755cfcefdfffffffc664f4df6454c46454c4f65204a0000420288",
  "ca8ag12/514f80g12/207208ffffff084200f05218337bffffffff004a0044f64f99dfb904431488faf800",
  "4200195311ffffff024200444f66f9df9998da8acccece8aca88ffffffc8cfa8f8cb8c88fa8888ff88ffff",
  "ffc8ca88ffffffbbfbfbffffffcccedca8ca8f88cf88cecb9c88caf888ca88aaeaaa89ea88a8ca88aaefba",
  "224a2426422f22fa22226220fffffff24fa0f2432c2afa202272f0ffffff2f62f86252303f5bf1ffffff23",
  "4220f24a2f624f30264334aacaf822422023422026422f224620224f30ff7f333f5f133f5f133f5f13ffff",
  "ffff5f91ff5f151f5f135fff75ffffff5f5f9d1f5f117f5ff5ffffff9fdf991f5f1f3f5f1b1f5ff59fdff9",
  "1f5f111f5f11ff5f311f5f113fdf31ffffff226f22226f2622ff22ffffff626fe2f26f262a6f2a2a7f22ff",
  "ffff226f222f7f32f37ff3ffffff226f2333ffbfaf6f22g12/226f22226ff2226f2f226f262f7f62f76e66",
  "4f46464f4e46446744ffffff444fc4f4474f6f4644c47f44ffffff444644447754g12/5577554447cf445f",
  "44f44f54cccefc44464cfddfdd44464f444644444f6f004f01015a03444fcf0ffa01ffffffc84f81ffffff",
  "2b7a67007a01ffffff006a01115f31317ff1ffffff10caf1404aff00cf2f04fb35g12/004b21444f4fffff",
  "ff004f21c84a08d15313c0fe02c46644ffffffc04f84fffffff8420fc17200ffffffc45200c07210f15g10",
  "/04202c0420fc4ff20cfcb9dc9cafac8fa88cf6200c0fa00c44200c06f28g12/6f6a2a6ff222ffffff4f4f",
  "c0ff47440f42080f72f0ffffff8ffa002f52103f5bf5ffffff4f66f4ffffff0f4f048febfcafcffa0f4200",
  "0f520f0f42000f4f001f4f20"]

/-- Packed bitset 55 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask55 : Nat := sunMask% [
  "ffb0022f32200fb0200f300fffffff0ff8ff0f3040ff30000f300g12/22f332g12/00f300f8fb8f11ff11f",
  "4f31f8ffbf844f74400ff0000f300f0f3000fff20115f153f7f37337f37115f15ffffff515f9ff15f15195",
  "f15557f55g12/115f15337ff7ffffff555f55f15f1f555f55377f37ffffff115f15115f1fffffff115f151",
  "15f3588ca88ffffff004a02004200ffffff404f80f0430488cf8f007200fffffff042004f5654g12/00420",
  "ff2622f004f0015531588caf800420000420000420000420088cfa8g144/2f6a32ff62326ffe762f62f2ff",
  "ffffff6fb2ff6776ffffff2f7232ffffff2f62322f72323f7bf3ffffff2f6232ff62ff2f6f322f633fafea",
  "fa2f6232ffffff3f73332f62322f6f32g144/024f0002fa02024a02024a00ffffff424f80fffb040a4f00g",
  "12/464e44025a10335bf1ffffff024a00024a0f024f008ecbfcffffff0f4a00024a00024a00024a00024f2",
  "0044f04044206044af6f44204ffffff666fa6f443040c42042f7226ffffff044204267236355bffffffff0",
  "f4f0404420f8ccf8c15ff158ccafc044204ffffff044204f4420f04ff242f4a00204202204a022042f0fff",
  "fff604f80f44744284200207200fffffff042006456547f5ff5ffffff204f0020420f204f0fffffffa8caf",
  "8204200204200f04f002042f0204f20004a00004202004a0200f200ffffff404ff0f2632608f200007200f",
  "fffff4446f4005210f15bg14/00420f226ff20443f488faf8004200115f1f004200444644004f2f004a400",
  "04242004a4f004240ffffff404fc0f0434488cac8f07240g12/0052f0f37bf3ffffff00424088facf004ff",
  "026637688caf86f666699dbd9004240ffffff004f600fff000fff020fff020fff00ffffff6fffa2ffff150",
  "fff000fff0fffffff0fff000ffff0bffff9ffffff0fff000fff0f0fff000fff148ffff80fff002fff220ff",
  "f00ffff000fff20afeafaafefaabffbbbafeaaaffffffefefaaffebaeafeaaaaffaaaffffffafeaaaaffab",
  "abffbfbffffffffeaaaafeaafafefaaafebbeafeafaafefaaafeaaaafeaafffffffbfffbb004a002262220",
  "04a02226222fffffff04f80f8cb8c084200g13/042000052f0g12/00f200115f1f004f0004431488caf800",
  "4200004200004200004200g12/4442ff444a0f4442ffffffff555f9ff4430f4c420f44720fffffff66622f",
  "44521f777bffffffff44420f44f20f444f0f44f31fcccaff66622f44420fffffff44420f444f2f306e0430",
  "f606306e06g12/706f84f067f4386604307f04ffffff326626307614317ff5ffffff30660430660f306f04",
  "f577f5bfeeff306604746f443ff604f0f604306f24f04a40f0424ff0fa42f04240fffffff9dfd9f04344f8",
  "4240ff7240fffffff44644f05250f1fbf1ffffffffcac8f2626ff04f40f44354f8faf8f04240ffffffffca",
  "f8g12/007a00ff7202447e4688fa88ffffff407f80f173f5087200g12/007200ffffff317bf1ffffff88fa",
  "8800720f0f7f00ffffff88faf888fa88117311007200007200007f20g144/115b31005222005f22115331f",
  "fffff405fa0f0f32488daa8g13/05f20005230337bf3ffffff0052202f722f005f2004f3f4ccdefc005220",
  "005220f0522000522f005f204c4e454c46474f4e474c4645ffffff4c4fc5fd5755cccecdccfecdg12/4cf6",
  "f57d5ff5ffffff4c4645ffffff4c4f455d5755cccefdfffffffc464f4cf6454c46454c4f65004a00004202",
  "88ca8ag12/404f80g12/007200ffffff004200f05210337bffffffff00420044f64f99df9904431488faf8",
  "004200115311ffffff004200444f64f9db9988ca8acccece88ca88ffffffc8cf88f8cb8c88fa8888ff88ff",
  "ffff88ca88ffffffbbfbfbffffffcccecc88ca8f88cf888ccb9c88caf888ca88aaeaaa88ca8888ca88aaef",
  "aa224a2022422f22fa22224220fffffff24fa0f243242af2202272f0ffffff2f42f02252303f5bf1ffffff",
  "224220f2422f224f20264334aacaf822422022422022422f224220224f20ff7f331f5f131f5f131f5f11ff",
  "ffffff5f91ff5f151f5f115f7f55ffffff1f5f111f5f113f5ff1ffffff9fdf991f5f1f1f5f111f5ff59fdf",
  "f91f5f111f5f11ff5f111f5f111f5f31ffffff226f22226f2222ff22ffffff626fa2f26f262a6f22227f22",
  "ffffff226f222f7f32f37ff3ffffff226f22337f3f2f6f22g12/226f22226ff2226f2f226f222f6f22f66e",
  "664f46464f4e46444644ffffff444fc4f4474f4f4644447f44ffffff444644445654g12/55575544464f44",
  "4f44f44754cccefc444644dddfdd44464f444644444f6f004f01004a03444e470ffa01ffffff404f81ffff",
  "ff2a6a23007a01ffffff004a01115b11315bf1ffffff004af1004aff004f0f04fb15g12/004a01444e4fff",
  "ffff004f21c04a00d15313c0fa02c44644ffffffc04f80fffffff8420fc07200ffffffc04200c05210f15b",
  "fffffffff04200c0420fc0ff00cfcb9cc8caf8c8fa88cf4200c0f200c04200c04f20g12/2f6a222ff222ff",
  "ffff4f4f80ff47440f42000f72f0ffffff0ff2000f52103f5bf1ffffff4f46f4ffffff0f4f008fcbfc8fcf",
  "f80f42000f420f0f42000f4f000f4f20"]

/-- Packed bitset 56 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask56 : Nat := sunMask% [
  "ffb0022f32200ff8200f302fffffff0ff8ff0f3144ff30400f320g12/22f332g12/00f300f9fb8f11ff11f",
  "4f31f8ffbfa44f74400ff0000f700f1f3000fffb0115f953f7f37337f37115f95ffffff515f9ff35f15195",
  "f3555ff55g12/115f15337ff7ffffff555f57f55f1f575f55377f37ffffff195f17115f1fffffff115f151",
  "1df3588cea8ffffff004a02014208ffffff426f84f4430488cf8f00f201fffffff04a024f565cg12/00420",
  "ff2622f02cf0015531788cbf838424000420005420000430288cfa8g144/2f6a32ff62326ffe762f73f2ff",
  "ffffff6ff2ff6776ffffff2f7232ffffff6f66322ff2363f7bf3ffffff2f7233ff72ff2fefb22fe3bfafea",
  "fa2f6232ffffff3f73332f62322f7f33g144/124f0022fa02024a22124a80ffffff424f80fffb050a4f00g",
  "12/466e44125a10335bf1ffffff064a00024a2f224f02aeebfcffffff1f4a00024a00024a00034a00024fa",
  "004df04244306044af7f4420cffffff666fa6f443040d42042ff266ffffff4ce204667a36355bffffffff0",
  "f4f1504420f8cdf8c15ff95accafc0cc214ffffff044204f4420f06ffa42f4a00204202206b022043f0fff",
  "fff606f80f54754284258207200fffffff0420a6577547f5ff5ffffff204f2020430f205f8fffffffaccaf",
  "8204200204200f04f002146f0224f22004a00004202004b4200f200ffffff404ff0f263260af60420f20af",
  "fffff464ef4007210f15g15/10420f226ff20443fc88fafc204200117f1f084240454644005f2f044a4200",
  "4242004a4f004240ffffff414fc1f043458ccac8f0f240g12/0052f0f37bf3ffffff3142408afbcf084ff0",
  "26e376c8daf87f666699dbd9204240ffffff004f600fff000fff030fff020fff00ffffff6fffb6ffff150f",
  "ff000fff0fffffff0fff040ffff0bffff9ffffff0fff000fff0f0fff010fff148ffffb2fff032fff220fff",
  "02ffff001fff24afeafaafefaabffbbfafeaeaffffffefffaaffffaeafeaaaaffaaaffffffafeaaaaffaba",
  "bffbfbffffffffeaaaafeaafafefaaafebbeafeafaafefabafeaaaafebafffffffbfffbb005b002262a244",
  "4a02236222fffffff04f80f8cb8c294600g13/042800052f0g12/00f200115f1f004f01044b1488caf8044",
  "240096200004b00284200g12/4462ff444a0f4442ffffffff555fdff6430f4d422f44f20fffffff66622f4",
  "4521fff7bffffffff44460f44f20f644f0f44f33fcccaff766b2f64422fffffff44420f444f6f706f0430f",
  "60631ee06g12/706f84f067f4386604307f04ffffff32662630f61431fff5ffffff30660430661f306f44f",
  "577f5bfeeff306e0574ef443ff604f0f684306f25f04a48f0424ff2fa42f04350fffffffddfd9f04744f84",
  "240ff7240fffffff44644f0565cf3fbf1ffffffffcbc8f2636ff04f41f44354f8faf8f04242ffffffffcef",
  "8g12/007a00ff7322447e4688fa8cffffff407f80f173f528f244g12/407200ffffff317bf1ffffff98faa",
  "900730f0f7f61ffffff88faf8c8fa88117311087200087200007f30g144/115b31005322005f22115731ff",
  "ffff405fa8f9f32588daa8g13/05f20005238337bf3ffffff0052202f736f005f6804f3f4ccdefc08da200",
  "05222f0522004523f005f205c4e4d4c464f4fce574cc645ffffff4c6fc5ff5755eccecdccfeddg12/4cf6f",
  "57f5ff7ffffff4c4645ffffff4c4f455d5755cfcefdfffffffc664f4df6454c46454c4f65204a000042028",
  "8ca8ag12/514f80g12/207208ffffff084200f05218337bffffffff004a0044f64f99dfb904431488faf80",
  "04200195311ffffff024200444f66f9df9998da8acccece8aca88ffffffc8cfa8f8cb8c88fa8888ff88fff",
  "fffc8ca88ffffffbbfbfbffffffcccedca8ca8f88cf88cecb9c88caf888ca88aaeaaa89ea88a8ca88aaefb",
  "a224a2426422f22fa22226220fffffff24fa0f2432c2afa202272f0ffffff2f62f86252303f5bf1ffffff2",
  "34220f24a2f624f30264334aacaf822422023422026422f224620224f30ff7f333f5f133f5f133f5f13fff",
  "fffff5f91ff5f151f5f135fff75ffffff5f5f9d1f5f117f5ff5ffffff9fdf991f5f1f3f5f1b1f5ff59fdff",
  "91f5f111f5f11ff5f311f5f113fdf31ffffff226f22226f2622ff22ffffff626fe2f26f262a6f2a2a7f22f",
  "fffff226f222f7f32f37ff3ffffff226f2333ffbf2f6f22g12/226f22226ff2226f2f226f262f7f62f76e6",
  "64f46464f4e46446744ffffff444fc4f4474f6f4644447f44ffffff444644447754g12/5577554447cf445",
  "f44f44f54cccefc44464cfddfdd44464f444644444f6f004f01015a03444fcf0ffa01ffffff404f81fffff",
  "f2b7a67007a01ffffff006a01115f31317ff1ffffff10caf1404aff00cf2f04fb35g12/004b21444f4ffff",
  "fff004f21c04a08d15313c0fe02c46644ffffffc04f84fffffff8420fc17200ffffffc45200c07210f15g1",
  "0/04202c0420fc4ff20cfcb9dc9cafac8fa88cf6200c0fa00c44200c06f28g12/6f6a2a6ff222ffffff4f4",
  "fc0ff47440f42080f72f0ffffff0ffa002f52103f5bf5ffffff4f66f4ffffff0f4f048febfcafcffa0f420",
  "00f520f0f42000f4f001f4f20"]

/-- Packed bitset 57 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask57 : Nat := sunMask% [
  "7ffff7fff7e6eeffef6ffff6g18/7ff777g37/6fffeffffeff7ff77feg11/7fffffffffefff7fefff7ffff",
  "ffff7f5ff5ffffff777f77777ff7g18/7fdf777fff55g14/dffdg13/7ff77ffff5f77fff5f7fff7fffffff",
  "f5g15/7g11/dg36/7ff7g11/7ffffffff7ff7g28/77fd7g22/dg169/7e7ffff67e6ffffeff7g31/7efffff",
  "fff7f7ffffeg18/7g12/e6ff7g26/6ff6g152/577fdf7fffdff77ff7g24/7ffff5g12/777ff7ffffddg16/",
  "d7ffffff777ff7g14/7fffdfffdfffffff5f7g15/6d5f47ef7ff7f77ffeg13/cdfff7f5f7dffff66g34/55",
  "efffcg14/ddfffffdfffffffff76fffeff7g11/de45fffffffeffeeffdff4g13/5d77g11/ddfffffff5f77",
  "fffffddg13/4ff64ffff4g14/cdefffffffffeffeeffffffffd6fcg156/5f5fff6f7fff4f7g16/7dfffffd",
  "g64/edfffff7fffdfdfff76feg158/effeffefffeefffffffffefeg29/eg15/eg20/effeffeffffeg21/ee",
  "eg18/44g10/6ffef767fef6g13/dffff7ff7f5g37/4fff47fffffdffff5f4fff6fefefff7g11/6ffff6ff6",
  "fcg12/5dffff66ff7fcfdeg16/d77f7fd7ffffff4fffffff77f77ffffedg17/4f6fff4fffffff6cfffffef",
  "ffff7fffffcdeeg20/effef7ffeef77feg21/effff7f7fff7f7fefffffff777g22/6ffef7ffeg17/efff77",
  "ffffeffef7ffeeffffefffffffff47e4dfd7f4ffeff66fdfffcg13/cffefffffddff7edcfffffff5ff75ff",
  "feddg16/ccffff6ff57f55ffff54ffffffff7g27/777f77ffffff777f77g21/7ff7ff77g14/777f7g24/7f",
  "ff7fff7f7g187/7f5f75ffffffef7f67dddffdg16/6fffdffdg13/57f77g22/656ffffff5ffffe6f7f5fcd",
  "efffffffffefeeff676ff6f5effffffff5ddf5dffffff6fff776ddg17/d77fffffddffffdg32/eff45ffff",
  "fffdff557ff777g18/7ff76f4ff7fdg12/5f564ffffeeg33/7e6g16/eg18/dfffffffdfffff7fff7g13/df",
  "dfdfffffffffd7g152/66feef6ffeff66fefe6ffefcg13/6ffff7ffffd7ffffeffffff7ffffdfffefdg13/",
  "7ffecfffeef67fffd67fffcfefefff7fffffffeec76feef6ffeg158/6ffffe6f7f667g21/6f7f7f7f7f7ff",
  "6ffffff7f7ff7g22/777fffffef7f76g24/7f7f6f6f7g11/7e6f7f567f6ffe6f6f7g21/7f575g13/5fff7f",
  "ffffdg17/5f6ff7cf4f7f7fffff5fffdeg10/dfff7f7g315/6f7f6f6g21/6g19/dg37/7f5feg13/dfffdfd",
  "fcf7f7f7fcfdfffffffff"]

/-- Packed bitset 58 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask58 : Nat := sunMask% [
  "7ffff7ffffe6ffffff7g26/777g37/7g39/efff7fefff7ffffffff7f5g15/777g23/df7f7fffdg15/dg27/",
  "7g19/5g15/7g48/7ff7g249/7f7ffff67fffffffff7g41/7g25/7g12/e7ff7g29/6g152/77ffdfffffdg36",
  "/7g12/7f7ff7fffffdg17/7ffffff7f7g17/7fffffffdfffffff7f7g15/7d5g10/77ffeg13/effffff5g81",
  "/7efffeff7g315/5g18/7ffffffdg64/edg15/7efeg169/efffffffffefeg29/eg39/eg29/eeg19/54g43/",
  "7f5g37/4fff47g10/dfffff6fefffff7g11/6fffffffffdg12/7dg12/dg23/d7ffffffcfffffff7ff7g24/",
  "4g26/7ffffffdeeg25/7g30/effffff7fff7f7fffffffff7f7g22/7g35/effff7g18/4fe4dffffcg35/ddf",
  "ffeddg11/5fffffdg16/cdfffffffdff5ffffff5g36/777ff7g56/77f7g32/7g191/7f75g12/ddfffdg16/",
  "eg21/7ff7g22/7dfffffffdfffffff7f7fcg11/effeff6f6g14/5ddf5dg13/ddg19/7fffffdfffffdg32/e",
  "g14/7ffff777g24/5ffffdg12/5f56g40/7g51/7g31/dg154/7feg17/eg15/7g47/7fffffffeg21/7fffff",
  "ffefff7fffffffeg163/effffff7g21/efff7f7f7ffff6ffffff7f7ff7g22/777fffffff7f7eg24/7fff7f",
  "7f7g459/7g21/6g59/7g21/dfcfffffffffdfffffffff"]

/-- Packed bitset 59 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask59 : Nat := sunMask% [
  "fffffffff7e6feffeg25/7ff777g37/6fffeg35/efff7feg24/777f77f77ff7g20/dg23/dffdg13/7ff77f",
  "fffff7ffffdfffff7ffffffff5g15/7g107/dg23/dg176/67f6ffffeff7g32/effffffff7ffffffeg18/7g",
  "12/efff7g26/6ffeg162/dff77ff7g29/5g12/7f7ff7fffffdg16/d7ffffffff7g17/7fffdg11/7f7g16/d",
  "5f6fef7ff7f77ffeg13/cdfff7f5f7g41/77eg18/ddg15/7efffeff7g309/eg24/7dg70/edg15/76g171/e",
  "fffffffffefeg29/eg15/eg20/effeffeffffeg21/eg32/7ffef7f7fef6g13/dffff7ff7f5g37/4fff47g1",
  "0/dfffff6fefffff7g11/6ffff7ffffdg13/dffff66ffffffdeg16/d77f7fd7ffffffefffffff7ff7fffff",
  "eg18/4g13/6ffffffefffff7ffffffdeg32/77g23/effff7f7g15/7f7g22/6ffff7g24/7g10/7g24/d7f4f",
  "feff67fdfffdg22/dffffeg13/5fffefdg16/cdfffffffdff5ffffff5ffffffff7g39/7f7ff7g21/7ff7ff",
  "7g16/77f7g32/7g205/77fdfffdg16/6g24/7g22/65fffffffdffffeff7fdfcg17/6f6g166/56fffffeg11",
  "8/dg166/7g71/7g29/7g11/7g171/e6f7f66g22/6f7f7f7ffffffeffffff7f7ff7g22/777fffffef7f7eg2",
  "4/7fff6f6f7g17/567f6ffe6fff7g21/7f575g13/7g29/6ff7ff5f7f7fffff5g15/dg321/efffeg23/6g59",
  "/7feg13/dfffffdfff7fffffffdfffffffff"]

/-- Packed bitset 60 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask60 : Nat := sunMask% [
  "g11/eefffefeg70/eg35/efffffeg56/dg23/dffdg22/dffffffdg138/dg23/dg179/effffeg51/eg32/eg",
  "29/eg225/ddg16/dg31/dg11/dg18/ddfffeg24/cdfffffdg45/eg18/ddg16/eg36/dg16/ddg22/dffffff",
  "ffdg14/dfffdffffdg39/dffdg158/dfffffffffcg19/dg70/edfffffffffdfdffffeg325/eg63/cfffcff",
  "ffffdffffdfffffffefeg25/cg18/eeffffcfdeg16/dfffffdfffffffeg35/cg13/effffffeg11/cdeg180",
  "/eeg28/dg18/dg22/ccg10/dg349/ddg27/dg13/dg28/effffffdffffeffffffcfeg15/efeffeg164/efff",
  "ffeeg35/eg16/eg18/dfffffffdg23/dg179/eg34/dg17/dg23/dg11/dg30/eg166/eefffeeg22/eg12/eg",
  "78/eg19/deffeffeefeg25/dfdg23/dg17/dfefffdfdfffffffffdfffdeg332/efffefeg81/dfeg17/dfdf",
  "ffffffffdfdfffffffff"]

/-- Packed bitset 61 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask61 : Nat := sunMask% [
  "g23/7g21/777g81/7fffff7g26/7f7g23/df7f7fff5g15/dg16/7ff7fffff5f7g35/7g48/7ff7g20/7g32/",
  "7fdg200/7g10/7g41/7g25/7g13/7ff7g26/7ff7g212/777ff7g23/7g34/dfffffff5f7g20/7ffffffff7g",
  "16/ddfffffff7dg41/5ffffdg14/dg17/7ffffff7g32/5g13/5f77g12/dfffffff5f7g21/5fff5ffff5g40",
  "/7fdg158/5fffffffff5f7g16/7dg71/dg15/77g322/7ffff7g21/7g39/5fff5g11/dg35/dg26/dg24/7ff",
  "ffff5fffffff77f7g24/5g99/7fff7f7fffffffff777g22/7g40/7g40/dg23/dfffffdg11/dg23/dg93/7f",
  "ffff7g15/777f7g24/7fffffff7g207/dfdffdg20/dffdg13/57ff7g22/75fffffffdfffffff7fffdg17/7",
  "77ffff5g29/dg17/d77fffffddffffdg47/7ffff77g25/5ff7fdg14/57g40/7f7g35/dfffffffdfffff7ff",
  "f7g17/dfffffffffd7g170/7ffffdg23/d7g16/dg60/7fffff7g173/7g29/7ffff7g34/777fffffff7f7g2",
  "5/7f7f7f7f7g17/57ffffffff7f7g23/d7dg43/7ff7df5f7fffffffdfffdg339/7g21/7g59/7g23/df7fff",
  "7fffdfffffffff"]

/-- Packed bitset 62 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask62 : Nat := sunMask% [
  "fffffffff3f28fffba5ff3g12/bfffffbc5ff775bff372g15/373g16/78fffbff3fff37fff37ffffbfa5ff",
  "7f4dffffc8ff730fffff21ffff1g11/7f3ff7773ffbfffffff7fff9fffff1ffdffff77ff77g17/5g16/77f",
  "5ffff77ff55bg11/39ff3g13/77ffff75g23/bfabg11/bffcffffddffffaffbbbfffffffffabffffeg21/a",
  "fbffceffff9ffbfff9fbfbb9fafbddfeffaffabbaaffff9g157/62f6effef66f73g10/7ffafff776ffffff",
  "ff7f32ffffffef6f36fffag18/33ffffff2fefb2ffebffffeafaaff332g14/6ff2bffffbg151/bfbffd35b",
  "33535b9fffffffff5f99ffff155fdf55g12/777f55fb5bf1g16/13d3fbfffbffbbg12/5f5bf5575ffdffff",
  "ff7f7ffffbfffbfffffffd5fffe45ff7f56g11/6ffefccff6ff5f7fefff76fffffffeeffefe7f77g16/77e",
  "4g17/dcffeefdf76ffffffe5ff76f66ffff7fff7g13/57f7f7f57g10/7fddfdd75d7d775d7ff77ffffffff",
  "f575ffd775g14/dff7d75ffff777g28/d5f5d7ffffff7g155/953f38f6eff4f42ffffffff5f5ffbf0c3f7f",
  "dfffff6g17/852f3g13/9fff28afbff086g10/8dbfa7f76f6dddfff2243f2ffffff51fff3g18/7fff3ffff",
  "fff7fffbg11/7f3fffbfffffff3fff37g22/73ffffff7fff333fff7ffffffb3fff73ffffff3fffb3fffff7",
  "3g13/effabffbbfeffag12/bbffffbefffffffffbbaffffffafeabefffafbg18/affaffafefbaffebffffe",
  "afeafffbbffeeg14/bffffbfffffffa6ff2d4fef27363g10/6ffafceffc7d77f7g13/56ff4g19/cfff411f",
  "fff10eff1ffeffffaeafa17f3f07f67fff06bf07f6ff6g13/ef2ffc4cf7fcdcaffffffff5fdffff6c71f5d",
  "d7ffe6fb7fffffff66e77fffd65g14/cff1ff4ffff66ffbf4ff37ffedaff77fb3ff4c6g14/5g12/8ffffb1",
  "fff6g14/effcf8eff57f7fff3f7ff7ffffff36eg22/afff430ffffb8effdffffffffefffb17ff574effc7f",
  "fff4ffffff31fff5fffffff86ffffffaf2f1635g11/d9f4e75cfdffdfff7372fffffffd7755f8765dg16/d",
  "cf2f7fff1ff51ffeb5ffcfefcf17a73fffffffffef8g20/7bf2cf7e76cffa9fffffff4f7f98fffbf57fff5",
  "g13/ef7e56g22/b98fffff2f7f7g10/effcffab8df7ffdffffff3f7ff3bffff3g153/7ff91ff33d9ffbfff",
  "ffff4fffb8ffff35fdfffdg13/4ff36g22/352ff3fff0ff780ff3fffcfefc0ffa30fffffff4f27f2ffffff",
  "5fff7g153/6g20/7fff9g16/77fffffff6ff7g24/df7ff7ffbfffbf3ff35fffffff2ff2ff7ff7g14/7g158",
  "/3ffe7fbf67ff3g17/7fcfffff567f3f6ffffffeff3fcfbf3g15/bfff4fbfbffebfffceffbfffbfbfcf3fb",
  "f577fffc67f3ff63fff673fff5ffffffff5ff3bf7fb37f7fbfffffffff5f99fffff55f5fd77ffff7ffffff",
  "7f5f9dff5ff1g16/993fffff3fffdfbfdffffffff9g14/5fb13f7ff7fffff3fffffffb6ff2aa7f3667ff3f",
  "ffffff6f7ffff2ff367f7f7f2e7ff2ffffff276f36fffffbg13/aff33b3ffffaf6f72g12/67ff77766ffe2",
  "26f3f226ff63ffff3ffffffff46f6cf4e7f6f675fffffff4f4ffcfff75f7f5755efff76ffffff6fcf55ff7",
  "75g17/556fffff5f7f54ffcf5fffcefd4f567cffdffdffffff7f6ff65g16/3ffffff4fff7fffffffcg11/7",
  "fff77g13/cff35f9ff71g13/8fff1ffffff08ff3f1fff7g14/cfffd4cg10/19fff1fffffff9dbfbd9ffbg2",
  "6/ddfdfffffbbfffffffddbbdfdffddg13/dffdffbfbg11/bffffdbfbfbfbbbdffffddffbd9fffffbd9fff",
  "9g12/effabf7ff33fffffff4f5fdg13/7f73g44/4f7f1f8ffbffffffff0f52ff5f56ff0f5f9f3f7fff1fff",
  "ff"]

/-- Packed bitset 63 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask63 : Nat := sunMask% [
  "fffffffff3f28fffba5ff3g12/bfffff345ff7753ff372g15/373g16/70fffbff3fff37fff37ffffbfa5ff",
  "7f45ffffc8ff730fffff21ffff1g11/7b3ff7773ffbfffffff7fff9fffff1ffdffff77ff77g17/5g16/77f",
  "5ffff77ff55bg11/39ff3g13/77fff775g23/bfabg11/bffcffffddffffaffbbbfffffffffabffffeg21/a",
  "fbffceffff9ffbfff9fbfbb9fafbddfeffaffabbaaffff9g157/62f6effe766f73g10/7ffafff776ffffff",
  "ff7f32ffffff6f6f36fffag18/33ffffff2fefb2ffebffffeafaaff332g14/6ff2bffffbg151/bfbffd35b",
  "33535b9fffffffff5f99ffff155f5f55g12/777f55fb5bf1g16/1353fbfffbffbbg12/5f5b75575ffdffff",
  "ff7f7ffffbfffbfffffffd5ff7e45ff7f56f7fffffffff6ffefccff6ff5f7fefff76fffffffeeffefe7f77",
  "g16/77e4g17/dcffeefdf76ffffffe5ff76f66ffff7fff7g13/57f7f7f57g10/7fddf5d75d7d775d77f77f",
  "ffffffff575ffd775g14/dff7d75ffff777g28/55f5d7f7ffff7g155/953f38f6eff4f42ffffffff5f5ffb",
  "f0c3f7fdfffff6g17/852f3g13/9fff28afbff086g10/8dbfa7f76f6dddfff2243f2ffffff11fff3g18/7f",
  "ff3fffffff7fffbfffffff7fff773fff3fffffff3fff37g22/73ffffff3fff333fff7ffffffb3fff73ffff",
  "ff3fff33fffff73g13/effabffbbfeffag12/bbffffbefffffffffbbaffffffafeabefffafbg18/affaffa",
  "fefbaffebffffeafeafffbbffeeg14/bffffbfffffffa6ff2d4fef27363g10/6ffafceffc7d77f7g13/56f",
  "f4g19/cfff411ffff106ff1ffeffffaeafa17f3f07f67fff06bf07f6ff6g13/ef2ffc4cf7fcdcaffffffff",
  "5fdffff6c71f5dd77fe6f37fffffff66e77fffd65g14/cff1ff4ffff66ff3f4ff37ffedaff77fb3ff4c6g1",
  "4/5g12/8ffffb1fff6g14/6ffcf8eff57f7fff377ff7ffffff366g22/afff430ffffb8effdffffffffefff",
  "317ff574effc7ffff4ffffff31fff5fffffff86ffffffa72f1635g11/d9f0e754fdffdfff7372fffffff57",
  "755f8765dg16/dcf2f7fff17f51ffe35ffcfefcf17273fffffffffef8g20/7bf2cf7e76cffa9fffffff4f7",
  "f98fffbf57fff5g13/6f7e56g22/b98fffff2f7f7g10/effcffab85f7ffdffffff3f7ff33ffff3g153/7ff",
  "91ff33d9ffbfffffff4fffb8ffff35fdfffdg13/4ff36g22/352ff3fff0ff780ff3fffcfefc0ffa30fffff",
  "ff4f27f2ffffff5fff7g153/6g20/7fff9g16/77fffffff6ff7g24/5f7ff7ffbfffbf3ff35fffffff2ff2f",
  "f7ff7g14/7g158/3ffe3fbf67ff3g15/7f7fcfffff567f3f6ffffff6ff3fcfbf3g15/bfff4f3fbffebfffc",
  "effbfffbfbfc73f3f577fffc67f3ff63fff673fff5ffffffff5ff3bf7fb37f7fbfffffffff5f99fffff55f",
  "5fd77ffff7ffffff7f5f9dff5ff1g16/993fffff3f7fdfbfdffffffff9g14/5fb13f7ff7fffff3fffffffb",
  "6ff2a27f3663ff3fffffff6f7ffff2ff367f7f7f2e7ff2ffffff276f36fffffbg13/aff3333ffffaf6f72g",
  "12/677f77766ffe226f3f226ff63ffff3ffffffff46f6cf4e776f675fffffff4f4ffcfff75f7f5755efff7",
  "6ffffff6f4f55ff775g17/556fffff5f7f54ffcf5fffcefd4f567cffdffdffffff7f6ff65g16/3ffffff4f",
  "ff7fffffffcg11/7fff77g13/cff35f9ff71g13/8fff1ffffff08ff3f1fff7g14/cfffd4cg10/19fff1fff",
  "ffff9dbfbd9ffbg26/ddfdfffffbbfffffffddbbdfdffddg13/dffdffbfbg11/bffffdbfbfbfbbbdffffdd",
  "ffbd9fffffbd9fff9g12/effabf7ff33fffffff4f5fdg13/3f73g44/0f7f1f8ffbffffffff0f527f5f56ff",
  "0f5f1f3f7fff1fffff"]

/-- Packed bitset 64 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask64 : Nat := sunMask% [
  "g11/efffffeg23/eg11/eg35/eg35/efffffeg46/dg65/dg80/cg53/effffcfffffdffffffdg10/dffeg17",
  "3/effeffffeg23/eg11/eg47/eg206/dfdfffffffffdfdfffffdddfdffdg20/dg19/dg31/dfdg28/ddfffe",
  "g24/cdffeg48/ecg17/ddg15/effffeg312/effeffffdfffffffffdfdffffddg10/eg35/dfffffeffffdg1",
  "2/cdg15/eeg171/efffffffffeg19/eg11/eg36/effeffeffffeg21/eg31/efffefeg19/cfffcg43/cfffc",
  "fdfffffffffdg25/eg28/eeffffffdeffffffffdfdfffffdfdfdfdffffeg20/dg17/dffcg10/cffffffeg1",
  "2/deg27/cg29/cg47/efffffeg59/cfffffffefefdffdg11/dg11/dffffffeg11/dffffdg17/dcfefffffd",
  "ffdfffffdffcg45/eeffffeg12/dg59/eg216/dg10/eg10/dg47/dfffffffdfffccffffffcg17/efeffeg1",
  "64/eg24/dg53/dg351/dg25/dffffffddfdfdg18/dffdg20/dg14/dg192/efeeffeg14/cfdg11/dfdg18/d",
  "ffffdg17/ddefffffdfffdcffffdg15/dffdg48/cg34/dg19/cfffdffffffcfffffdg197/eg87/dfeg19/d",
  "fffeg17/"]

/-- Packed bitset 65 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask65 : Nat := sunMask% [
  "fffffffffbg11/bg71/bg20/dg11/cg11/dg18/bfffffbg82/bg60/bfag15/eg10/eg14/bg32/deffff9ff",
  "bfffdffffb9fbfffffeffffffffaaffff9g158/ag11/bg47/bg34/ebffffefffbffbg20/bg158/bffffdbf",
  "ffbdbg10/dg35/dbg21/bfbfffbg16/dfdbffffdg16/bg41/eeg51/eeg18/eg22/eeg311/eeffffcafffff",
  "fffdfdffffaebfffffffffeg35/bffffcafbff98g11/8dg15/eacbffffffffddg299/beffffdfeffffebg1",
  "0/effffeeg46/cfffffdfffffeffffffeg46/efafffffffffdfaffffffffdg17/eeg35/efffffcfffffeff",
  "ffcffbg11/bg20/dg156/8effffffafffffbg15/eeg28/dg23/bfffffbffffffebfffcfffff9fbg11/eg23",
  "/bfffffefffffaffffffffcg59/8g23/dffbffdg11/bfffffbg162/bg76/bffbffffffffbffbfffdffffbf",
  "fbfffffffffdfbffbffffffdg157/eg287/bfffffbfffffbg41/bfffffbg21/bfbfffbg11/bfffffbg13/b",
  "fffbfffffbg12/dg59/dg21/bfffffbfffffbg25/dg167/ceg10/eg11/cg15/eg13/dg27/efffffdffffff",
  "fefffffffffdfdfffffdg15/dg35/cg65/98g28/ecg10/99g163/ag16/dg69/affbffffffffbfdfffffdff",
  "fefffffbfffffbfffff"]

/-- Packed bitset 66 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask66 : Nat := sunMask% [
  "g12/eg113/eg36/bg82/bg78/cg25/ag27/afbffffffff9ffffff9g10/dffefffffaffbag163/bffeffeff",
  "eg50/bg225/bfbfffffbffdbdg11/dg36/bg21/bfbg26/dfdg33/eeg23/eg52/eeg41/eg30/dg16/ddg46/",
  "dg209/bffffafffffcg11/dfdffffag11/eg17/9g17/9ffff8ag17/cdg15/aag311/afffffefefffbg65/e",
  "fffffbg35/eg23/eg10/cdg10/dg18/eg10/eg24/cfffffcg10/cg18/dg173/ag11/bg17/eg53/ag17/eg4",
  "3/bg20/dffffffffbg50/9g29/dg11/bg264/dg238/eg236/bffeffbg44/effffffffbg23/bffffffffeg2",
  "3/efffffeg317/eg13/dg57/eg13/dfffffdg51/cg102/cg29/bdg54/bg46/dg18/bg26/effag86/ag17/d",
  "fdfffafffffbg11/"]

/-- Packed bitset 67 in the quad geo8r06neg y certificate. -/
noncomputable def certificateQuadGeo8R06NegYMask67 : Nat := sunMask% [
  "fffffffffbfeafffbefffbg12/bfffffbeg11/eg35/efffbg17/bg13/ebffffeg34/bg11/9g36/dg30/bg7",
  "5/bffcg25/bbffffeg21/efbffffffffbffffffdfbffffffffdffeg173/bffeffffefffbg19/eg27/ag18/",
  "bg208/bfffffbbbg16/bbfffffddfffddg21/bf9g17/bdffbg26/dg35/eeg23/efffeg25/eg22/eeg39/ef",
  "eg30/dg13/ddfddffdg25/dffdg14/dfffdg205/ddbffaffffffffaffffffffdfdffffddbfffffffffeg35",
  "/dfffffefbg15/cdbffffffffdfdfffbefbg317/efefffbg63/efffeg37/efffffffffeg27/effffffffdg",
  "11/dffffffeg35/cffdg13/effffffefeg11/eg27/dg29/dg53/dg69/eg16/d9fffffcffffdffffbfag11/",
  "dffffddg16/dcg16/dg46/bfbfffffffffb9fffffffdfff9bfffbffffffdg41/bb9g41/bg174/dg21/dfff",
  "ffdg41/deg11/effffffcfeg15/efeffeg189/9g53/dg13/bg197/effffeg23/eg11/eg35/eg42/eg19/df",
  "fbbfffbbffffbg11/99fffffddfdfdg18/dfffff9g16/b9bg11/bfdg26/bg23/aefffbeffffbg14/effbef",
  "fffffbefffag31/effbbbg36/effbfeg19/deg20/dfdg11/dfdg23/dg17/dfeg15/dfffdeg183/ddbfbfff",
  "fbg27/dfdffffffbg31/dffdg21/dg14/dfffbfbfffffbg18/effaffffffbg28/bg50/ag17/dfdeffbfffb",
  "fbg11/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R06NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R06NegYMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R06NegYMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R06NegYMask3
private noncomputable def m2c0 : Nat := certificateQuadGeo8R06NegYMask4
private noncomputable def m3 : Nat := certificateQuadGeo8R06NegYMask5
private noncomputable def m4 : Nat := certificateQuadGeo8R06NegYMask6
private noncomputable def m5 : Nat := certificateQuadGeo8R06NegYMask7
private noncomputable def m6 : Nat := certificateQuadGeo8R06NegYMask8
private noncomputable def m7 : Nat := certificateQuadGeo8R06NegYMask9
private noncomputable def m8 : Nat := certificateQuadGeo8R06NegYMask10
private noncomputable def m9 : Nat := certificateQuadGeo8R06NegYMask11
private noncomputable def m10 : Nat := certificateQuadGeo8R06NegYMask12
private noncomputable def m11 : Nat := certificateQuadGeo8R06NegYMask13
private noncomputable def m12 : Nat := certificateQuadGeo8R06NegYMask14
private noncomputable def m13 : Nat := certificateQuadGeo8R06NegYMask15
private noncomputable def m14 : Nat := certificateQuadGeo8R06NegYMask16
private noncomputable def m15 : Nat := certificateQuadGeo8R06NegYMask17
private noncomputable def m16 : Nat := certificateQuadGeo8R06NegYMask18
private noncomputable def m17 : Nat := certificateQuadGeo8R06NegYMask19
private noncomputable def m18 : Nat := certificateQuadGeo8R06NegYMask20
private noncomputable def m19 : Nat := certificateQuadGeo8R06NegYMask21
private noncomputable def m20 : Nat := certificateQuadGeo8R06NegYMask22
private noncomputable def m21 : Nat := certificateQuadGeo8R06NegYMask23
private noncomputable def m22 : Nat := certificateQuadGeo8R06NegYMask24
private noncomputable def m22c0 : Nat := certificateQuadGeo8R06NegYMask25
private noncomputable def m23 : Nat := certificateQuadGeo8R06NegYMask26
private noncomputable def m24 : Nat := certificateQuadGeo8R06NegYMask27
private noncomputable def m25 : Nat := certificateQuadGeo8R06NegYMask28
private noncomputable def m26 : Nat := certificateQuadGeo8R06NegYMask29
private noncomputable def m27 : Nat := certificateQuadGeo8R06NegYMask30
private noncomputable def m28 : Nat := certificateQuadGeo8R06NegYMask31
private noncomputable def m29 : Nat := certificateQuadGeo8R06NegYMask32
private noncomputable def m30 : Nat := certificateQuadGeo8R06NegYMask33
private noncomputable def m31 : Nat := certificateQuadGeo8R06NegYMask34
private noncomputable def m32 : Nat := certificateQuadGeo8R06NegYMask35
private noncomputable def m33 : Nat := certificateQuadGeo8R06NegYMask36
private noncomputable def m34 : Nat := certificateQuadGeo8R06NegYMask37
private noncomputable def m35 : Nat := certificateQuadGeo8R06NegYMask38
private noncomputable def m36 : Nat := certificateQuadGeo8R06NegYMask39
private noncomputable def m37 : Nat := certificateQuadGeo8R06NegYMask40
private noncomputable def m38 : Nat := certificateQuadGeo8R06NegYMask41
private noncomputable def m39 : Nat := certificateQuadGeo8R06NegYMask42
private noncomputable def m40 : Nat := certificateQuadGeo8R06NegYMask43
private noncomputable def m41 : Nat := certificateQuadGeo8R06NegYMask44
private noncomputable def m42 : Nat := certificateQuadGeo8R06NegYMask45
private noncomputable def m43 : Nat := certificateQuadGeo8R06NegYMask46
private noncomputable def m43c0 : Nat := certificateQuadGeo8R06NegYMask47
private noncomputable def m44 : Nat := certificateQuadGeo8R06NegYMask48
private noncomputable def m45 : Nat := certificateQuadGeo8R06NegYMask49
private noncomputable def m46 : Nat := certificateQuadGeo8R06NegYMask50
private noncomputable def m47 : Nat := (sunMask% ["g4320/"])
private noncomputable def m48 : Nat := (sunMask% ["g4320/"])
private noncomputable def m49 : Nat := certificateQuadGeo8R06NegYMask51
private noncomputable def m50 : Nat := certificateQuadGeo8R06NegYMask52
private noncomputable def m51 : Nat := certificateQuadGeo8R06NegYMask53
private noncomputable def m52 : Nat := (sunMask% ["g4320/"])
private noncomputable def m53 : Nat := (sunMask% ["g4320/"])
private noncomputable def m54 : Nat := (sunMask% ["g4320/"])
private noncomputable def m55 : Nat := (sunMask% ["g4320/"])
private noncomputable def m56 : Nat := certificateQuadGeo8R06NegYMask54
private noncomputable def m56c0 : Nat := certificateQuadGeo8R06NegYMask55
private noncomputable def m56c450 : Nat := certificateQuadGeo8R06NegYMask56
private noncomputable def m57 : Nat := certificateQuadGeo8R06NegYMask57
private noncomputable def m58 : Nat := certificateQuadGeo8R06NegYMask58
private noncomputable def m59 : Nat := certificateQuadGeo8R06NegYMask59
private noncomputable def m60 : Nat := certificateQuadGeo8R06NegYMask60
private noncomputable def m61 : Nat := certificateQuadGeo8R06NegYMask61
private noncomputable def m62 : Nat := certificateQuadGeo8R06NegYMask62
private noncomputable def m62c0 : Nat := certificateQuadGeo8R06NegYMask63
private noncomputable def m63 : Nat := certificateQuadGeo8R06NegYMask64
private noncomputable def m64 : Nat := certificateQuadGeo8R06NegYMask65
private noncomputable def m65 : Nat := certificateQuadGeo8R06NegYMask66
private noncomputable def m66 : Nat := certificateQuadGeo8R06NegYMask67
private noncomputable def m67 : Nat := (sunMask% ["g4320/"])
private noncomputable def m68 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [34342, 9986, 48221, 48160, 26685, 103, 94430, 284606, 269865, 27154, 128469, 27271, 66924,
    101052, 124480, 27245, 27220, 35171, 268030, 100784, 235273, 10385, 205391, 10273, 26885,
    94188, 107791, 34530, 94324, 79107, 150280, 61607, 112113, 94104, 49315, 148644, 94456,
    128572, 70216, 142068, 34616, 136226, 37675, 26974, 199360, 115413, 52591, 45170, 243496,
    303755, 68305, 104542, 61726, 123261, 151043, 28134, 136308, 10499, 129451, 70064, 52639,
    148664, 79386, 10695, 308879, 186885, 315700, 271470, 756, 284609, 403193, 280340, 27536,
    272292, 236384, 79196, 49425, 210933, 209413, 260876, 189549, 136612, 188386, 1776, 189127,
    291488, 338033, 64670, 1344, 158209, 129909, 48846, 94625, 199632, 34902, 39436, 279843,
    42857, 279878, 95198, 61773, 64950, 1335, 301783, 353849, 27851, 37714, 11717, 107054, 236347,
    27759, 377297, 79837, 253615, 94830, 11574, 272358, 27687, 161353, 195221, 198473, 150440,
    361609, 150606, 260996, 53815, 11244, 195824, 80521, 136935, 1825, 72795, 68396, 148963,
    64174, 45218, 368555, 294026, 52813, 42652, 27951, 279571, 94614, 61780, 165968, 197544,
    335146, 45994, 11603, 150822, 108872, 27837, 68469, 115759, 79625, 111867, 267656, 1117,
    150977, 268218, 1136, 150969, 71097, 49621, 97323, 129981, 35133, 11706, 112511, 150906,
    49725, 123214, 205698, 270068, 220778, 220480, 107337, 95864, 383513, 82390, 81603, 180386,
    107298, 282382, 189596, 46271, 208992, 112405, 188291, 109679, 80660, 248899, 101284, 50000,
    103438, 250050, 12803, 161442, 54333, 2051, 95751, 12996, 198553, 72954, 292881, 166277,
    302601, 351875, 170176, 49782, 82422, 38359, 81468, 13300, 82463, 80889, 30763, 39666, 13518,
    142197, 54220, 196585, 71528, 266929, 163969, 405392, 177327, 96305, 272112, 255391, 28853,
    340931, 248885, 321156, 248222, 299435, 96414, 177368, 169705, 304229, 13987, 159107, 268175,
    311516, 127800, 199919, 291549, 198541, 2976, 360438, 301820, 97608, 282445, 14198, 43116,
    72052, 181271, 222871, 123617, 227809, 404891, 304079, 291354, 206599, 130240, 36401, 103466,
    233850, 137092, 243824, 218271, 163646, 40226, 286977, 40911, 82638, 74492, 50892, 73620,
    212558, 291039, 147484, 4453, 84845, 17004, 68726, 149262, 152540, 167186, 15546, 113346,
    83655, 144100, 67528, 309130, 313026, 69069, 83818, 43287, 131211, 137529, 164413, 181591,
    344203, 271666, 237222, 56194, 158840, 85857, 387150, 143688, 208811, 193903, 112581, 282406,
    195368, 261086, 211619, 109501, 64989, 81151, 13618, 14783, 81219, 255621, 220145, 113025,
    40029, 35352, 107208, 371542, 293242, 187114, 142232, 235490, 127842, 343332, 193704, 340975,
    178969, 167428, 402381, 284838, 73316, 111911, 365445, 123732, 217871, 178987, 394216, 325218,
    229927, 362070, 236674, 84695, 4248, 212045, 46947, 372528, 98023, 378438, 41062, 4387, 36535,
    166363, 288216, 72584, 16978, 46976, 41126, 170947, 218352, 304885, 67517, 51045, 3348,
    132131, 267127, 387369, 218104, 62367, 310260, 171207, 152802, 189925, 229815, 56075, 178356,
    36742, 85168, 105160, 131230, 226956, 211143, 47093, 397869, 256001, 126346, 322814, 117242,
    325302, 123877, 131344, 67571, 137617, 73943, 171128, 72689, 143651, 250577, 259291, 223475,
    29233, 201480, 5189, 147597, 281662, 103589, 211784, 104656, 115980, 250290, 372203, 337856,
    160927, 222206, 158715, 31106, 130674, 221391, 273036, 83125, 159236, 137145, 317769, 258516,
    236642, 107469, 338114, 311620, 65421, 282682, 282699, 55004, 116515, 74439, 222936, 3119,
    255409, 124763]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [15294, 111599, 151722, 125910, 267880, 196223, 126017, 55162, 164322, 67068, 152639, 331673,
    132178, 36648, 51080, 209316, 151989, 66862, 241413, 15794, 319509, 281701, 291622, 261846,
    105183, 302675, 252960, 141016, 201510, 181637, 30560, 74578, 206383, 262323, 131727, 4264,
    355343, 153313, 194244, 84987, 170967, 84115, 138861, 244361, 423084, 305087, 367402, 31986,
    113633, 181829, 390374, 316744, 320205, 408650, 149988, 98494, 407648, 144736, 362380, 113699,
    262602, 86162, 194424, 98571, 32109, 405497, 422537, 256127, 110428, 118477, 431581, 410072,
    410759, 105900, 313259, 392945, 352251, 402750, 18869, 113865, 259798, 18899, 211204, 105976,
    86504, 422858, 293110, 106036, 230453, 335890, 421628, 19087, 247335, 19098, 352316, 6201,
    262869, 341566, 133436, 141211, 309455, 394469, 310646, 213506, 67678, 391657, 392750, 256400,
    110496, 344504, 6442, 145677, 327590, 344618, 19689, 424277, 248325, 393804, 333809, 171902,
    316755, 431589, 274472, 213660, 331004, 295889, 334703, 429686, 57390, 114161, 206993, 383736,
    399713, 408529, 202460, 87393, 111969, 336018, 334510, 202523, 244998, 202550, 260115, 32391,
    422085, 271057, 32401, 349059, 98833, 118779, 142538, 267398, 392078, 229147, 87551, 309662,
    148849, 419746, 118975, 390223, 376413, 426004, 20539, 392219, 325923, 167688, 234263, 361454,
    230893, 338340, 362810, 274879, 365101, 187229, 412071, 245218, 390886, 159722, 227255,
    224564, 393083, 416469, 154103, 302198, 191784, 231080, 389731, 166525, 106284, 255187,
    406607, 275099, 376512, 245347, 245405, 263770, 410168, 183236, 114340, 172569, 21275, 245438,
    355066, 267429, 388531, 424865, 75592, 75608, 352839, 405562, 270506, 154409, 119648, 365261,
    251962, 159805, 431609, 165075, 397646, 401355, 390022, 332628, 386681, 364251, 363076,
    420076, 356029, 183544, 252163, 427855, 88919, 275399, 172827, 202932, 256989, 361963, 321725,
    263987, 58750, 390914, 428239, 383934, 126687, 231642, 173023, 289212, 415454, 423021, 173029,
    386436, 413247, 430280, 173150, 219299, 154887, 275706, 154959, 33201, 349304, 22289, 177725,
    421754, 249846, 338927, 300021, 275739, 382127, 357629, 8361, 399836, 406506, 120344, 431099,
    76188, 285136, 89793, 339142, 375903, 275981, 324248, 178562, 414365, 155353, 240073, 173643,
    332936, 309975, 329797, 177756, 103953, 269224, 371228, 412789, 90277, 59521, 276049, 316509,
    8763, 393209, 194914, 210257, 284017, 428303, 368795, 59672, 281813, 68013, 370046, 192840,
    23550, 121068, 241810, 375029, 286488, 264592, 90612, 302069, 90706, 207572, 168125, 349532,
    176526, 250047, 9189, 316659, 405167, 385406, 339277, 419055, 90869, 398388, 377747, 369003,
    193040, 328853, 321103, 276466, 207650, 421277, 358808, 414518, 339332, 156232, 386606,
    187377, 339361, 179294, 176547, 246292, 318740, 232297, 423792, 227532, 210837, 427223,
    187978, 321840, 174468, 289671, 393603, 9559, 60588, 99933, 423937, 400766, 63931, 307755,
    405192, 276776, 347751, 307783, 329082, 60666, 334784, 334814, 166752, 100032, 77486, 43466,
    398551, 24645, 24703, 284237, 219631, 342529, 91843, 406903, 219655, 219669, 174770, 51890,
    43474, 156793, 412384, 353455, 265263, 185133, 279998, 366572, 383274, 356514, 139742, 302462,
    92049, 329189, 241971, 146391, 77959, 375147, 431622, 342726, 371240, 420831, 422768, 301348,
    420956, 308070, 148444, 342806, 216739, 259987, 285359, 342827, 278894, 252399, 409346, 45109,
    315490, 265576, 62836, 391100, 204497, 318995, 60940, 422463, 240322, 411986, 409395, 398207,
    92824, 428102, 52213, 185395, 381155, 162915, 217008, 424973, 431638, 322181, 62896]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -2, 1) (1, 0, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [92980, 397407, 383313, 425643, 165797, 258233, 354321, 42447, 425649, 233203, 175408, 429078,
    350163, 280283, 52438, 427699, 409455, 406580, 324824, 93366, 243117, 350809, 233341, 217289,
    277650, 211397, 34214, 359918, 135967, 93605, 221936, 379393, 372410, 64433, 363825, 277748,
    359746, 217412, 254630, 141968, 93766, 157525, 124404, 176800, 373487, 169152]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -2, 1) (1, 0,
  1) c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -2, 1) (1, 0, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2c0 : List Nat :=
  [267839, 111286, 260649, 48112, 43577, 69662, 93965, 26650, 34509, 37521, 44726, 42752, 27039,
    123054, 125477, 63173, 34575, 10069, 10452, 272142, 10311, 220106, 215, 208488, 124442, 68977,
    34580, 26844, 43699, 27088, 126936, 107763, 123100, 157867, 53439, 439, 241169, 64648, 10422,
    61555, 112090, 34548, 27325, 39276, 104091, 111504, 178927, 42527, 150289, 111324, 103072,
    26959, 180176, 129711, 11408, 255596, 269960, 70456, 123078, 189527, 279564, 303696, 360373,
    221067, 128504, 37803, 109203, 217618, 249966, 39573, 158065, 210864, 35421, 35164, 266568,
    317092, 27868, 79369, 310151, 12178, 30690, 287245, 36038, 11850, 330906, 45895, 186642,
    80542, 205849, 12069, 210896, 361591, 70275, 123147, 27502, 94945, 37848, 34870, 27806, 70113,
    104746, 291517, 64017, 11925, 139968, 138729, 235392, 150704, 80558, 80565, 136404, 70811,
    310437, 101596, 142802, 11116, 104484, 108775, 95317, 38082, 43888, 150729, 35891, 12138,
    139344, 1408, 68511, 169218, 158270, 29488, 350420, 159122, 407636, 62316, 308863, 42708,
    70577, 35396, 28322, 125637, 70842, 52881, 1469, 321276, 96194, 294126, 348726, 282427,
    142854, 327148, 96335, 108919, 221152, 266991, 2945, 280936, 272789, 151463, 44223, 29817,
    322008, 142310, 147670, 73510, 83488, 54617, 304344, 3469, 4924, 181129, 211162, 31786, 16093,
    103286, 64873, 38961, 28209, 101562, 28366, 115948, 44773, 42978, 140199, 63634, 40611,
    136529, 247845, 211063, 149143, 140064, 42881, 136644, 147365, 200091, 243701, 72899, 325203,
    177025, 96395, 158546, 71831, 201140, 4069, 28968, 109551, 74333, 136979, 54920, 167112,
    43077, 317606, 35673, 101892, 294102, 54581, 201725, 108983, 107387, 72151, 272887, 131617,
    15023, 270121, 31149, 330190, 220519, 261948, 212216, 97735, 83280, 147703, 97819, 357799,
    180972, 348516, 84732, 101468, 326650, 16805, 268375, 107158, 164277, 142398, 30105, 127121,
    369350, 181072, 411337, 132155, 84992, 131128, 30215, 85048, 206714, 15747, 69078, 117113,
    278045, 48663, 55379, 304950, 17397, 262216, 144420, 65267, 123183, 44017, 115776, 1169,
    38109, 279599, 63685, 140101, 28558, 35268, 147253, 308926, 127708, 223126, 217758, 253901,
    290804, 123278, 95699, 12365, 193994, 2519, 80793, 71117, 284801, 151276, 344224, 151423,
    200940, 322556, 54281, 116212, 54860, 180598, 253646, 300415, 170161, 223237, 186390, 39725,
    317645, 266964, 189335, 339635, 2248, 95814, 2933, 187603, 242165, 55695, 62299, 379870,
    142968, 280788, 229112, 180652, 212453, 211920, 95972, 327373, 83149, 112763, 170305, 228369,
    404042, 299536, 74460, 170836, 149220, 212530, 16867, 46213, 137404, 161594, 252789, 151836,
    36587, 3286, 198249, 262134, 196636, 107529, 55932, 28654, 218395, 286239, 108328, 85136,
    240508, 361657, 228289, 223453, 393387, 126418, 396035, 341207, 133003, 379785, 416798,
    233994, 194520, 352182, 18662, 47232, 321766, 271004, 428463, 6167, 213414, 425078, 310671,
    213521, 288678, 393780, 87137, 402775, 182554, 321481, 381865, 251576, 416426, 346314, 164932,
    124130, 102640, 313633, 430527, 402154, 321327, 338680, 271333, 391771, 414270, 407758,
    154480, 393156, 386765, 202967, 207463, 231664, 310384, 377540, 33195, 377715, 301111, 76291,
    245838, 332867, 428086, 215363, 8467, 411566, 203409, 342226, 382278, 184291, 413701, 360980,
    413799, 41941, 210347, 316839, 156061, 307265, 114621, 111021, 176982, 328724, 184461, 99738,
    379835, 388050, 328844, 68083, 400748, 66047, 246329, 141454, 139714, 403697, 285261, 301328,
    342671, 386934, 403854]
private theorem eq2c0 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -4, 3) (1, 0, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [146497, 277183, 66110, 52145, 138300, 375194, 258062, 336964, 60915, 134916, 160354, 279756,
    431651, 45125, 52250, 366960, 157378]
private theorem eq2c450 : m2c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -4, 3) (1, 0, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -4, 3) (1, 0, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat :=
  [111272, 93918, 298902, 195203, 63067, 45718, 205412, 43847, 69849, 254, 157852, 43601, 169434,
    283, 272228, 38996, 163042, 103059, 107827, 39456, 100770, 331046, 109241, 129805, 150246,
    473, 375997, 45867, 217494, 52852, 95136, 285661, 233593, 220380, 100909, 169403, 78980,
    217537, 373907, 28078, 44677, 129934, 158032, 35985, 125774, 199762, 74276, 44793, 109336,
    80263, 105287, 123594, 164199, 317659, 233557, 293945, 35825, 43682, 28101, 79546, 54037,
    1220, 104319, 11204, 29375, 226737, 299347, 294229, 178931, 38249, 229344, 181288, 223321,
    71500, 40831, 84468, 102129, 320667, 376080, 130890, 137372, 108038, 41147, 105688, 17128,
    66601, 85122, 343442, 187533, 117171, 46648, 30409, 132831, 319580, 369652, 133415, 133735,
    311336, 7394, 358443, 411164, 51919, 276997, 77918, 146412, 52080, 388846, 219996, 425994,
    252534, 330710, 382590, 176799, 233358]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, -8, 7) (1, 0, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [8, 111272, 298902, 169434, 157852, 114, 43847, 205412, 150246, 10030, 460, 79031, 43554,
    103059, 27173, 46034, 27187, 115576, 199478, 331046, 299042, 80259, 272228, 287962, 375997,
    28078, 109336, 78824, 283, 220380, 37819, 277831, 129934, 44793, 105287, 131159, 193444,
    100909, 293945, 12285, 269623, 35825, 35086, 293025, 95136, 80398, 150618, 299133, 29375,
    169826, 97440, 71566, 373826, 178931, 38249, 181356, 376080, 229528, 149244, 105688, 301954,
    105124, 17176, 304596, 206699, 3496, 244393, 389198, 309281, 171358, 319580, 372646, 369652,
    201996, 32262, 7394, 358443, 424881, 192308]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, -8, 5) (1, 0, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [8, 111272, 93918, 298902, 157852, 195203, 66, 205412, 169434, 129795, 43554, 108744, 100770,
    272228, 331046, 199592, 93990, 10439, 43653, 375999, 115576, 80259, 217537, 208166, 193446,
    260826, 44659, 293945, 35825, 95136, 80398, 74282, 44793, 79546, 27817, 105287, 62122, 299347,
    373826, 178931, 38249, 131848, 126161, 194185, 304596, 244393, 132831, 309281, 171358, 374143,
    369652, 394540, 183103, 58128, 278409, 323924, 89118, 192308]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, -8, 5) (1, 0, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [111272, 93918, 195203, 26702, 63067, 78890, 45718, 43847, 205412, 285631, 157852, 93990, 43554,
    108744, 150246, 27126, 27118, 163042, 115576, 233593, 100770, 473, 104269, 287962, 375999,
    45867, 217494, 44677, 63273, 129795, 199592, 78980, 10439, 300231, 109241, 52852, 95138,
    80259, 61587, 27472, 220380, 373907, 1279, 261023, 129934, 125774, 74276, 260893, 1220,
    109336, 153089, 317659, 131848, 317726, 577, 217537, 269623, 44659, 43682, 35985, 80405,
    199762, 28274, 127418, 62122, 299347, 229344, 272908, 322615, 347853, 357811, 137368, 41147,
    105688, 159470, 66601, 315029, 344084, 85122, 343442, 187533, 117171, 46648, 240437, 61984,
    132831, 171358, 425508, 183103, 278409, 276997, 146412, 388846, 410634, 219996, 252534,
    216894, 330710, 160543, 382590, 176799]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, -8, 7) (1, 0, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [8, 267839, 111286, 298910, 34373, 260649, 48112, 43577, 93965, 26650, 43554, 34509, 44726,
    10071, 114, 68977, 27039, 34580, 10452, 217463, 48464, 34639, 94309, 26844, 78824, 27173,
    124463, 61555, 111504, 27088, 79031, 123100, 43699, 129711, 34548, 27325, 891, 215, 103072,
    255596, 199478, 10718, 369116, 317051, 42527, 128504, 39276, 331046, 303815, 157989, 39573,
    111324, 311416, 140041, 53526, 186587, 286838, 27817, 168422, 49471, 233578, 104091, 115576,
    43653, 44773, 108775, 53439, 37803, 208166, 270745, 103274, 293945, 115948, 44793, 45895,
    94945, 298956, 34870, 27806, 125573, 39218, 80398, 308863, 42708, 70577, 95317, 139344, 38961,
    79546, 311096, 1733, 104484, 104746, 38082, 35891, 28499, 12138, 1408, 35978, 28366, 293025,
    303696, 1750, 64017, 53945, 12285, 44017, 150704, 80558, 1169, 10930, 136404, 68511, 310437,
    111851, 95385, 299133, 69218, 228328, 348726, 71777, 30882, 14012, 48337, 338088, 2945,
    280936, 175962, 159405, 41220, 294687, 103286, 123183, 35825, 279599, 52881, 140101, 158270,
    150618, 36038, 105287, 42978, 140199, 130092, 148978, 250131, 116062, 169826, 247845, 211063,
    282427, 80793, 39701, 13674, 299397, 178931, 325203, 177025, 317645, 108919, 217785, 237072,
    158546, 291328, 243610, 15023, 14379, 320695, 181356, 233895, 165863, 149220, 15402, 294610,
    243921, 149244, 255811, 301954, 369575, 105124, 55932, 28654, 108455, 3442, 47046, 55379,
    205799, 65265, 31786, 38109, 70842, 28101, 28244, 80232, 107978, 80381, 161526, 1469, 49956,
    299042, 290804, 40611, 2519, 140064, 242016, 62195, 136644, 29488, 284801, 2569, 373826,
    116212, 67371, 54860, 72899, 223237, 321405, 39725, 125255, 38279, 112069, 151200, 2933,
    242153, 12449, 67023, 294504, 130607, 411217, 322595, 299534, 95972, 50667, 302361, 97735,
    143243, 112763, 303277, 147703, 240587, 357799, 53074, 348516, 16805, 16833, 130890, 15308,
    247131, 407636, 137316, 161594, 30104, 200458, 117061, 151836, 63398, 250518, 181488, 105098,
    168649, 144121, 181072, 144136, 411337, 221408, 218395, 286239, 84992, 36625, 167242, 304596,
    143574, 18079, 69078, 343457, 218460, 17397, 55404, 179946, 17449, 262216, 17499, 273248,
    16093, 181780, 244393, 218529, 389198, 375324, 18928, 317125, 369652, 201996, 234132, 256373,
    213521, 182371, 133569, 295785, 393780, 32262, 182554, 133735, 251576, 306191, 346314, 197995,
    420055, 21123, 43423, 321327, 75516, 32800, 51353, 424881, 172739, 202843, 7768, 386765,
    21861, 428015, 7842, 173006, 89118, 326956, 219387, 257273, 128161, 89817, 44994, 275989,
    332867, 379611, 76509, 203417, 192744, 342226, 184291, 23557, 76905, 413701, 360980, 413589,
    174057, 203588, 210347, 316839, 156046, 156061, 114621, 156070, 99709, 99738, 388050, 328844,
    417502, 430865, 349675, 353326, 276565, 414530, 376849, 66047, 382365, 246365]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -4, 1) (1, 0, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat :=
  [37521, 93922, 94232, 186, 63093, 272228, 107763, 69799, 157867, 49223, 10030, 46034, 169403,
    123078, 460, 189527, 210896, 272142, 37957, 27868, 310147, 112130, 188214, 249966, 266568,
    150289, 277831, 269915, 112090, 64648, 35421, 287245, 101562, 169579, 279564, 287962, 70113,
    317031, 12178, 30690, 150729, 11151, 64797, 70811, 169218, 151021, 205849, 361591, 95680,
    321276, 29375, 63634, 42881, 142854, 404024, 151463, 46565, 304950, 103059, 193444, 220380,
    178045, 45290, 142802, 28558, 97440, 211086, 185793, 322556, 2611, 170161, 96335, 38249,
    29644, 71831, 4069, 28968, 211920, 131617, 220519, 15044, 389549, 229528, 15316, 127121,
    255939, 198249, 17176, 132155, 206684, 3496, 206714, 4924, 117113, 181802, 262441, 110377,
    171358, 133003, 427346, 6167, 213414, 309483, 263198, 313633, 418805, 7394, 411471, 377540,
    33195, 245838, 386545, 413799, 421330, 328707, 195100, 60087, 176978, 121262]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, -8, 3) (1, 0, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [26603, 52536, 34353, 93922, 34325, 10002, 26637, 94232, 34394, 38775, 107763, 63093, 205589,
    10030, 42549, 169457, 169403, 123078, 111303, 112130, 272143, 272228, 188214, 210896, 205423,
    69756, 150289, 37957, 11017, 247970, 38897, 287245, 101562, 1673, 127400, 169543, 404024,
    290159, 112090, 157950, 317031, 361591, 4083, 15044, 344263, 177463, 181575, 150729, 11151,
    64797, 45290, 12330, 101610, 142802, 109466, 180241, 95680, 321276, 236747, 143025, 211086,
    2611, 123615, 176029, 288174, 340055, 344287, 35599, 151463, 14105, 229894, 130855, 211016,
    167525, 46565, 85776, 15734, 117113, 303223, 240436, 206803, 262441, 396034, 110377, 381682,
    309483, 248318, 263198, 333890, 418805, 291884, 428030, 411471, 369225, 328707, 195100, 60087]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, -8, 1) (1, 0, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [52536, 48133, 38775, 10002, 26637, 66, 205589, 34394, 10030, 303688, 169457, 78969, 272143,
    150289, 210896, 95226, 61627, 205423, 38897, 11017, 42549, 169543, 109466, 180241, 335553,
    157950, 70811, 1673, 269949, 80909, 321276, 236747, 211795, 161898, 2166, 290159, 4083, 15044,
    229894, 177463, 181575, 304951, 240436, 178045, 11151, 44686, 28664, 101610, 284681, 95680,
    200811, 68431, 322556, 206349, 123615, 176029, 404024, 14105, 180943, 126161, 347853, 194185,
    83488, 39800, 40273, 130855, 310470, 15316, 31300, 139500, 247200, 15611, 344263, 83758,
    15734, 49012, 85320, 140538, 110377, 190798, 331776, 381682, 67638, 302010, 425717, 19268,
    145406, 57182, 248318, 263198, 333890, 416426, 291884, 332683, 428030, 326075, 386545, 369225]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [48133, 37521, 69662, 10002, 272228, 66, 108744, 169457, 157867, 10439, 210896, 169403, 272143,
    150289, 61627, 249966, 112090, 123078, 27868, 199592, 109466, 69746, 38897, 439, 35396, 11925,
    266568, 12178, 30690, 35421, 169218, 129795, 330906, 279564, 150729, 64873, 287245, 101562,
    70811, 361591, 321276, 149143, 42881, 142854, 117113, 304951, 117888, 140538, 64648, 178045,
    70113, 43888, 80542, 45290, 28664, 291517, 74282, 200811, 223126, 217758, 63634, 322556,
    170161, 96335, 13886, 335553, 220171, 71831, 290159, 211920, 272908, 220519, 131660, 180943,
    126161, 347853, 194185, 83488, 39800, 107158, 142398, 126286, 127121, 198249, 304345, 206684,
    206714, 49012, 4924, 240508, 278045, 393387, 171358, 190798, 425717, 213414, 416426, 313633,
    338580, 33096, 33195, 76291, 245838, 248119, 386545, 382278, 215704]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [8, 111286, 52536, 48133, 298910, 38777, 34373, 48112, 66, 69662, 26650, 43554, 10002, 26844,
    94309, 94008, 61555, 217463, 272143, 10452, 43616, 108742, 68977, 27088, 69746, 34580, 439,
    157867, 104327, 226456, 103072, 27325, 10439, 64623, 891, 69356, 169457, 303815, 11353, 38897,
    39218, 42708, 109466, 210896, 42527, 37803, 103229, 312121, 233578, 208166, 707, 220356,
    61627, 104484, 27465, 49116, 168422, 109364, 30690, 64873, 291517, 115948, 80398, 112033,
    222250, 10297, 38082, 44659, 139344, 142166, 28322, 63327, 348726, 12178, 35184, 38109,
    150780, 95633, 74282, 36038, 330906, 35465, 148978, 12628, 12285, 35825, 49572, 1256, 30714,
    1169, 28244, 28386, 150618, 1469, 84347, 124544, 3964, 30882, 294318, 290159, 40080, 47046,
    55379, 140538, 317735, 278237, 178045, 97311, 1279, 70811, 321276, 200811, 325682, 40611,
    96204, 282427, 140064, 46299, 81796, 151423, 13674, 123615, 335553, 229455, 186926, 2248,
    209519, 329639, 48337, 103353, 131591, 233895, 303277, 126161, 176164, 300540, 65572, 159405,
    369575, 304345, 181072, 411337, 206684, 49012, 178172, 341032, 96021, 170532, 218460, 325060,
    85320, 223453, 132630, 208945, 144477, 18124, 40465, 294378, 364118, 16367, 240978, 125774,
    52881, 158270, 161534, 255544, 62122, 193994, 247845, 2519, 308934, 104799, 116167, 196515,
    322556, 200977, 71217, 299399, 346709, 54860, 54116, 294237, 97574, 46840, 400895, 331638,
    14012, 38279, 233689, 291342, 112069, 116809, 142322, 272908, 330190, 131660, 168936, 322595,
    44709, 282565, 302361, 16628, 240587, 149172, 304437, 53074, 180972, 48627, 348516, 142360,
    347853, 194185, 188364, 236701, 281027, 112810, 255744, 162259, 72512, 130890, 113202, 46213,
    46963, 142398, 126286, 117061, 113295, 211116, 241382, 110200, 273194, 18021, 301954, 84964,
    181492, 55932, 17189, 212391, 220177, 344084, 261736, 4924, 132353, 178205, 36775, 17397,
    164734, 279419, 55497, 209403, 113531, 30592, 5223, 337916, 137704, 188590, 309281, 288397,
    415314, 190683, 110377, 273842, 86121, 98531, 86179, 415868, 317125, 425717, 19268, 310671,
    309513, 396810, 145406, 317962, 213521, 182371, 133569, 19456, 295802, 248318, 285066, 290433,
    148218, 429969, 182554, 263215, 145988, 87391, 305838, 20326, 149642, 335232, 352478, 57829,
    352640, 306191, 99038, 346314, 214454, 332615, 263959, 187248, 386765, 332683, 267496, 110776,
    422927, 411441, 89118, 346470, 192308, 154864, 332761, 317486, 59175, 51581, 285588, 8117,
    120335, 257273, 247917, 275940, 128161, 76291, 418360, 353067, 349446, 76650, 248119, 337802,
    326819, 173949, 371341, 367984, 386545, 369225, 76905, 243063, 168092, 370123, 59860, 203588,
    349675, 418288, 378013, 276577, 414986, 115358, 340759, 62819, 388719, 9760, 204369]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [267839, 37521, 93965, 205401, 44726, 27039, 79031, 34509, 34548, 150289, 129795, 64648, 128504,
    157828, 308863, 28114, 360373, 112090, 70113, 168478, 215, 279564, 129711, 93990, 111324,
    27118, 53511, 27817, 27868, 150948, 38961, 279599, 28664, 44773, 108775, 266568, 217537,
    45895, 94945, 70032, 125637, 43770, 361591, 11925, 291479, 142854, 201140, 123078, 39276,
    104091, 34870, 35396, 150729, 150704, 80558, 303696, 44793, 64017, 149143, 242016, 82009,
    161920, 280936, 15023, 367346, 144038, 407636, 30063, 17152, 278045, 343457, 31786, 117888,
    27806, 64778, 95317, 43888, 44592, 35421, 35891, 12138, 233638, 70724, 42978, 127708, 116062,
    290804, 294126, 211063, 272592, 320461, 136644, 36190, 243701, 344224, 255520, 82969, 220171,
    158546, 381625, 2945, 35622, 163396, 44223, 311142, 211920, 365489, 278071, 131848, 84732,
    418601, 113244, 107158, 247131, 36587, 105124, 142426, 218395, 286239, 206714, 240500, 228289,
    109050, 144453, 30385, 181780, 244393, 132831, 341207, 379846, 190798, 305311, 209769, 213414,
    425078, 234132, 393780, 309565, 244968, 313633, 278409, 323924, 219387, 89665, 275923, 332867,
    324311, 413701, 360980, 174057, 210347, 276565, 264902, 216092]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -8, 3) (1, 0, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [267839, 93965, 26637, 114, 44726, 205423, 125125, 34394, 157950, 79031, 303688, 34639, 78969,
    45725, 34548, 10718, 308863, 28114, 44773, 39573, 215, 211534, 27817, 129711, 39276, 27173,
    199478, 53511, 45944, 178916, 128504, 111324, 104091, 279599, 28664, 369116, 79062, 1673,
    140041, 108775, 180241, 82009, 31786, 34870, 27806, 95317, 150708, 12138, 80558, 150948,
    303696, 44793, 208841, 64017, 130092, 196465, 228328, 36190, 211795, 321405, 14032, 15023,
    3442, 240436, 53945, 123183, 35891, 39389, 38961, 107978, 101610, 299133, 95545, 284681,
    42978, 140199, 250131, 290804, 80708, 55599, 320461, 136644, 344224, 68611, 96335, 344287,
    220171, 243610, 2945, 201140, 128820, 4083, 67023, 365489, 278071, 72466, 39800, 167476,
    149220, 310470, 200458, 197490, 64223, 139500, 149244, 63398, 286239, 344263, 41198, 68764,
    15755, 164703, 41220, 187535, 166456, 144453, 30409, 132664, 181780, 244393, 137728, 190798,
    110456, 315179, 282965, 408735, 209828, 110485, 234132, 47254, 309565, 291884, 58703, 257117,
    173006, 411470, 219387, 44984, 187301, 89817, 343560, 23557, 174057, 210347, 339799, 353326,
    177227, 291268, 60387, 387473]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -8, 1) (1, 0, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [37521, 26637, 34394, 187, 125125, 205423, 45725, 26796, 100803, 157950, 161301, 107038, 78969,
    79031, 260735, 10324, 69792, 459, 157828, 379751, 53511, 115563, 199541, 39276, 26865, 254642,
    104250, 27873, 28664, 115729, 27817, 39573, 354, 44592, 44648, 287990, 364357, 45944, 330149,
    178916, 27870, 49366, 260838, 80558, 247958, 11925, 45264, 112090, 27118, 205462, 95317,
    35859, 39389, 109343, 180241, 42604, 31787, 79062, 100902, 35024, 80543, 147221, 140101,
    11046, 226559, 95545, 44791, 208841, 28282, 67350, 211795, 321405, 205948, 82009, 344287,
    167476, 36579, 117888, 272972, 161627, 267199, 53943, 11672, 150708, 158399, 12249, 233638,
    95226, 95385, 1318, 38130, 127708, 196465, 290804, 149143, 220464, 242016, 136644, 71198,
    163090, 112988, 13661, 56274, 249729, 54445, 4083, 128883, 278071, 405416, 143300, 131848,
    50774, 72466, 292956, 15243, 310470, 69237, 270403, 64223, 139500, 140849, 309102, 142426,
    68764, 15755, 164703, 152844, 166456, 240436, 334364, 144453, 299597, 153551, 233823, 3576,
    170574, 250597, 5093, 143727, 181780, 137728, 287914, 425086, 396072, 383818, 256604, 341741,
    214340, 313633, 102670, 291884, 411470, 173110, 275923, 324311, 168046, 343560, 23139, 292746,
    90489, 394371, 340723, 393298, 177227, 387473, 425222, 385117]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -8, 1) (1, 0, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [111272, 267839, 93918, 34358, 37521, 26702, 100770, 129795, 379751, 53511, 157950, 100803,
    254642, 115729, 150289, 10324, 44648, 199608, 35164, 112090, 107038, 93990, 27118, 49366,
    43770, 45895, 78980, 279564, 123078, 26865, 217537, 43888, 35396, 44592, 80558, 125637, 63701,
    303710, 64017, 109343, 240437, 31787, 27806, 35421, 150708, 45290, 1408, 147221, 28282,
    105289, 38130, 127708, 1931, 320461, 112988, 180598, 96335, 56274, 71749, 286678, 96677,
    131848, 50782, 144038, 36587, 68764, 152844, 177443, 117171, 334364, 30387, 137728, 133340,
    209769, 394540, 313633, 278409, 382062, 214561, 323924, 319768, 173110]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -8, 3) (1, 0, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [111272, 267839, 52536, 93918, 195203, 69662, 26702, 48112, 66, 26650, 43554, 37521, 123054,
    100770, 27039, 103017, 157852, 68977, 53439, 27126, 78890, 42527, 10311, 93990, 61555, 64648,
    112090, 27325, 311016, 108744, 272142, 279564, 439, 61587, 42752, 104091, 157867, 27118,
    10439, 163749, 123078, 280334, 233593, 150289, 64086, 38897, 115576, 39116, 355265, 104269,
    569, 49366, 163042, 10793, 128504, 157828, 27502, 138729, 217537, 208166, 373907, 300231,
    210896, 35164, 45895, 375999, 261023, 36038, 129795, 199608, 577, 187051, 104319, 221067,
    10420, 27806, 35421, 1408, 1220, 199592, 161439, 235392, 30690, 44592, 150704, 303710, 260893,
    43770, 64017, 330910, 361589, 242128, 12275, 43888, 287245, 291517, 95138, 80398, 70724,
    28274, 14153, 178045, 272041, 12178, 38082, 44017, 80542, 97311, 11672, 101562, 147221, 43682,
    125774, 196133, 111851, 375430, 294126, 1931, 30807, 212158, 299347, 71217, 96335, 43077,
    149945, 130178, 229361, 161558, 242427, 272511, 112810, 326650, 343457, 325060, 211162,
    240437, 16092, 193446, 70577, 35184, 64873, 30714, 28322, 125637, 53990, 70811, 147421,
    161334, 169218, 168478, 158270, 74282, 200825, 62122, 96194, 142854, 344224, 196515, 167276,
    13674, 56274, 325203, 74333, 142968, 322008, 29832, 254929, 39786, 67465, 108983, 107387,
    72151, 317659, 142310, 116809, 272908, 96677, 273372, 131675, 261948, 170319, 16628, 149172,
    143300, 180972, 125899, 126161, 73510, 83488, 84732, 278012, 407636, 262134, 159518, 15763,
    181129, 178172, 181704, 181145, 343442, 278045, 36775, 117171, 223453, 31786, 103286, 95317,
    35396, 123183, 115776, 49572, 150948, 44659, 125705, 45290, 28209, 29283, 11046, 115948,
    42978, 127708, 321276, 44819, 290804, 136529, 193994, 320461, 286935, 142890, 80793, 254908,
    284801, 36237, 151276, 200940, 112988, 206349, 116212, 123615, 54860, 180598, 136468, 136678,
    272847, 315010, 244219, 153089, 222659, 292499, 229112, 212453, 211920, 286678, 15023, 131660,
    247195, 278067, 73284, 393646, 72348, 116888, 83149, 17907, 243348, 56318, 404042, 131848,
    48627, 348516, 300466, 419466, 347853, 194185, 170836, 17963, 131979, 212530, 72502, 144038,
    46213, 357811, 30063, 46963, 252789, 14504, 270403, 368318, 4545, 49198, 36587, 304345,
    181072, 411337, 250529, 315029, 17189, 164336, 3469, 290209, 15747, 344084, 261736, 4924,
    36712, 393432, 333774, 240500, 178205, 47042, 55379, 228289, 132630, 208945, 299597, 30387,
    140538, 61984, 16099, 137704, 132831, 110377, 273842, 341207, 98634, 335757, 194520, 18664,
    149538, 305351, 209769, 213414, 429969, 394540, 98764, 381795, 332041, 256480, 87279, 87387,
    251412, 341591, 44420, 214220, 421681, 306097, 196904, 251576, 352640, 166886, 388485, 338526,
    414270, 278409, 382062, 33054, 202967, 214561, 173110, 154864, 420319, 51846, 149680, 276997,
    169101, 265327, 342671, 354297, 363478, 146412, 297995, 240231, 146567, 248532, 410634,
    298202, 219992, 204580, 165645, 216894, 45131, 204692, 308386, 330710, 351614, 52358, 160541,
    382590, 330763, 64364, 228956, 329475, 396350, 211381, 324868]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [34358, 111286, 34509, 93965, 48801, 78781, 26769, 63067, 205412, 124436, 43847, 161263, 103072,
    208645, 63173, 111567, 210864, 26959, 78980, 37848, 45867, 12071, 1055, 158065, 124895,
    298992, 34580, 217494, 44677, 127412, 285631, 473, 335496, 150729, 28417, 217626, 11116,
    104484, 70404, 40611, 348726, 124651, 62299, 130454, 201725, 97819, 38961, 150780, 11408,
    293890, 272429, 1469, 70275, 147253, 63634, 42881, 136644, 200091, 185793, 235531, 229344,
    35673, 35680, 322615, 233758, 294819, 127121, 241389, 4760, 196636, 66601, 132155, 84992,
    18046, 85122, 271651, 177443, 317726, 278237, 425508, 63520, 6246, 381865, 164917, 369835,
    231713, 403011, 225854, 146497, 246745, 375194, 252534, 351425, 176799]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -8, 7) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [111286, 34509, 93965, 38806, 43699, 169434, 124442, 215, 103072, 34548, 249966, 52711, 26959,
    63173, 161263, 34580, 210864, 45867, 158065, 123100, 37848, 34870, 1055, 11116, 108775,
    139998, 129719, 37803, 150359, 217494, 196491, 35891, 139344, 68511, 52881, 104484, 40611,
    348726, 29488, 54920, 142246, 180652, 330190, 357799, 304596, 111504, 150729, 80558, 38961,
    28114, 11408, 1469, 70275, 105289, 42895, 136644, 200091, 3964, 62299, 40685, 29817, 35673,
    201725, 270121, 365489, 40831, 97819, 362060, 299536, 113202, 30105, 110204, 84992, 131128,
    17397, 317726, 278237, 244393, 309281, 310941, 381865, 124130, 183103, 393156, 310384, 89118,
    192308, 231713, 403854, 146497, 246745, 388846, 293417, 375194, 258062, 160354, 279756,
    157378]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -8, 5) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [34358, 38777, 34509, 78781, 34513, 26769, 124442, 279243, 161263, 69740, 100803, 129719, 78980,
    103072, 48186, 249966, 379751, 39650, 242272, 63173, 42936, 254642, 158065, 46025, 285631,
    298992, 26865, 63701, 104484, 286024, 104327, 10324, 272429, 37894, 40611, 348726, 36222,
    83260, 97819, 35024, 105289, 36054, 351079, 126970, 130405, 211757, 2569, 346539, 378064,
    261249, 239641, 29891, 300443, 302361, 105471, 294819, 177443, 317726, 278237, 422102, 56773,
    373948, 310941, 369420, 362796, 341741, 369835, 124130, 332513, 425878, 192314, 293417,
    375194, 258058, 381309]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -8, 5) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [34358, 160676, 48801, 78781, 34509, 124436, 205412, 279243, 161263, 26769, 69740, 208645,
    78980, 285631, 111567, 379751, 39650, 63173, 42936, 210864, 45867, 1055, 178927, 10324,
    217494, 44677, 63701, 286024, 158065, 46025, 36222, 298992, 473, 26865, 160781, 127412, 28417,
    217626, 97447, 81129, 124651, 71480, 83260, 233758, 294819, 4760, 39520, 293890, 272429,
    205849, 105289, 351079, 96155, 126970, 130405, 42895, 321424, 211757, 200091, 185793, 346539,
    71688, 312849, 229344, 35673, 29891, 73261, 14364, 322615, 163204, 159456, 196632, 36731,
    48663, 177443, 422098, 56773, 310941, 218723, 369420, 244773, 56997, 6246, 145775, 98996,
    161111, 425878, 426138, 192314, 231713, 403011, 225854, 188020, 146497, 78317, 293417, 252534,
    322166, 239197, 330732]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -8, 7) (1, 0, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [8, 298910, 111286, 52536, 34394, 34373, 10002, 43554, 26637, 48164, 103, 107012, 42531, 68208,
    100820, 217463, 94309, 205423, 68977, 205589, 272143, 161225, 267, 26836, 94147, 26796, 43616,
    49315, 49307, 10453, 70216, 94008, 10471, 79062, 78969, 303688, 27136, 157950, 38897, 38868,
    107791, 311416, 236384, 303770, 163748, 39573, 272358, 169457, 42849, 35812, 303815, 27873,
    189104, 37803, 147120, 34870, 266407, 291488, 303836, 260788, 301771, 10925, 112130, 271373,
    293857, 11017, 168422, 311069, 70368, 49463, 291479, 180241, 233576, 45944, 11821, 80178,
    108775, 129777, 369116, 11265, 61627, 140041, 286071, 109466, 353849, 27817, 369010, 199541,
    147150, 286838, 35184, 39389, 39522, 95226, 891, 210896, 280340, 115784, 150708, 49572,
    233638, 229060, 101098, 45218, 28664, 44686, 27951, 35825, 35133, 28101, 1318, 28136, 12285,
    38082, 217743, 293025, 49621, 188396, 63327, 44791, 260890, 299063, 30706, 128707, 124607,
    1150, 68396, 158200, 1579, 101610, 38985, 68667, 237072, 322712, 13974, 63305, 70747, 294167,
    236747, 136971, 130144, 196585, 248907, 107337, 404024, 30882, 304229, 151147, 38279, 291328,
    161898, 44843, 48337, 291549, 208897, 3008, 82295, 95277, 208841, 140199, 250131, 29356,
    116087, 46159, 130364, 220464, 136644, 36190, 13576, 198179, 104816, 13674, 113012, 123615,
    294237, 335553, 71334, 177366, 14012, 2186, 2248, 290145, 4083, 208942, 53943, 129941, 284681,
    13504, 290804, 208876, 46299, 142131, 97425, 281662, 364374, 72853, 222795, 299397, 340931,
    178931, 71777, 197614, 2061, 344287, 400895, 233689, 175875, 83013, 84964, 178325, 190447,
    49012, 242460, 149308, 381380, 273559, 218460, 45569, 15987, 123834, 200638, 237207, 226706,
    17499, 105222, 103844, 267199, 250597, 51229, 335689, 16367, 195277, 254885, 84347, 40611,
    68431, 64991, 2519, 45454, 236474, 117964, 3865, 322540, 151423, 81219, 198199, 2722, 39725,
    71749, 125255, 371383, 112069, 195307, 235490, 131591, 272908, 130607, 281023, 168936, 261924,
    278071, 40831, 243824, 109839, 194140, 233895, 35704, 101999, 229894, 290890, 165863, 236809,
    405416, 284783, 217863, 180943, 115083, 268680, 65051, 162182, 279632, 143383, 84695, 188364,
    236701, 46955, 176164, 167476, 162259, 113192, 130826, 278205, 15316, 36535, 130897, 137409,
    181478, 3257, 65572, 338259, 68726, 130990, 243921, 139500, 149262, 41126, 63398, 159428,
    344140, 73908, 200520, 301954, 30183, 4791, 144121, 319498, 140891, 162005, 300680, 164336,
    55993, 36648, 270595, 261433, 83818, 43287, 55321, 46612, 249784, 181547, 273539, 48656,
    17374, 177463, 116549, 304951, 164737, 205799, 226537, 142441, 240436, 144453, 325302, 144477,
    140538, 39815, 170574, 294378, 161627, 69439, 105195, 131458, 31916, 285442, 273279, 149383,
    68807, 43330, 240516, 72761, 354975, 113553, 330014, 380098, 320600, 223554, 177250, 163396,
    128820, 143752, 357165, 330176, 322599, 302334, 299249, 316129, 239682, 294554, 3069, 319383,
    294778, 304473, 255907, 72466, 198613, 293269, 292956, 40273, 101468, 73727, 205993, 113202,
    5450, 310470, 117767, 30009, 15402, 339900, 31420, 197490, 312196, 206020, 64223, 249528,
    167173, 188527, 244108, 197708, 255939, 5527, 144100, 280529, 143494, 169284, 131128, 152690,
    170095, 164703, 85125, 326695, 137529, 179946, 273248, 206129, 302661, 209403, 105183, 73984,
    131489, 376110, 181780, 365521, 102387, 355382, 244393, 218525, 113584, 282748, 137728,
    282759, 316744, 110377, 273842, 424792, 137784, 380153, 391322, 431673, 268729, 348890]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [362401, 113715, 390763, 235761, 421601, 213323, 67638, 243380, 368363, 56869, 368379, 6037,
    415864, 401053, 145294, 369632, 425133, 6144, 305423, 244703, 145359, 267298, 341566, 283064,
    400169, 133445, 409482, 426156, 110485, 206951, 19268, 310646, 331873, 310376, 305452, 256373,
    369075, 370767, 351178, 393804, 367493, 309565, 396074, 148218, 19769, 358007, 401113, 334699,
    344696, 230631, 182554, 32300, 19997, 389413, 305774, 381816, 32313, 325145, 410126, 251390,
    422085, 87471, 283141, 230733, 309632, 228494, 388366, 20244, 197935, 118826, 62617, 395762,
    148362, 336058, 370785, 313510, 274688, 309662, 87693, 419746, 362860, 57829, 88018, 390899,
    358219, 358245, 88110, 162520, 358282, 384574, 306191, 422864, 416460, 214340, 344898, 380508,
    191719, 302198, 346314, 119347, 199020, 75232, 315870, 176305, 275099, 346080, 287119, 287130,
    428436, 234367, 426111, 428370, 21735, 183499, 361492, 259860, 330970, 406041, 256989, 214566,
    47492, 110776, 334030, 323912, 89041, 390914, 119810, 411441, 326075, 421727, 334758, 58850,
    382109, 89152, 292694, 176426, 22293, 195746, 7954, 407249, 347951, 431057, 338929, 214975,
    165233, 397088, 389641, 59197, 41850, 249878, 339011, 354503, 418917, 397109, 242586, 219387,
    394814, 285828, 44984, 120344, 89751, 397124, 128161, 411532, 225196, 198035, 237969, 238006,
    414365, 194890, 328562, 324311, 336335, 343560, 155469, 414937, 114518, 367870, 59375, 283931,
    65964, 424400, 307031, 120735, 431001, 51618, 176454, 23078, 159998, 353065, 184148, 307057,
    403489, 283978, 283989, 47612, 342089, 349446, 310010, 337802, 155570, 8699, 90549, 45685,
    284006, 307101, 215555, 8814, 414859, 343727, 342178, 353212, 367984, 281813, 37199, 420114,
    45033, 203559, 174057, 370123, 59882, 203588, 342346, 162731, 59979, 374425, 114605, 156061,
    370989, 375566, 350319, 260393, 187336, 23658, 187574, 47688, 176526, 195100, 379277, 198115,
    316659, 376821, 385406, 9232, 33563, 403543, 361060, 426236, 68036, 349675, 339799, 300040,
    333097, 345618, 23937, 203963, 165394, 179802, 91256, 382365, 64298, 414986, 345648, 197435,
    400752, 121599, 340759, 378570, 423439, 388719, 248488, 297739, 91533, 180131, 91552, 121666,
    333252]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [267839, 26603, 93965, 34353, 34325, 38775, 44726, 34340, 269865, 48464, 34639, 61555, 10030,
    42549, 199360, 94430, 280295, 311016, 101052, 27089, 104091, 39276, 196411, 79031, 215, 37675,
    235273, 34548, 34580, 136226, 78824, 111324, 34748, 286010, 94456, 34942, 69756, 61609,
    103274, 94119, 165968, 208699, 94359, 208166, 205391, 157989, 317051, 27536, 193314, 39218,
    287366, 150280, 308863, 279599, 199206, 27465, 871, 272292, 10718, 266536, 199632, 247970,
    369466, 53439, 10297, 1344, 198152, 1750, 107054, 108365, 1117, 142802, 61773, 1733, 94625,
    11717, 236347, 293945, 261032, 38961, 38101, 1673, 187502, 94757, 64174, 195824, 11151, 1408,
    10930, 71097, 150906, 72795, 95558, 271376, 266480, 3790, 13987, 228206, 3442, 344263, 131211,
    117113, 64670, 260922, 268222, 35891, 28499, 294026, 12138, 35922, 70781, 1169, 136935, 95198,
    279571, 70842, 52881, 28244, 80232, 107978, 43925, 108872, 95385, 80381, 1776, 1469, 311096,
    3742, 169543, 69218, 267684, 42978, 148978, 127023, 177381, 109501, 253879, 46756, 80747,
    101284, 188416, 228087, 226752, 211795, 220480, 248885, 371542, 116372, 337856, 50550, 67023,
    400927, 137092, 17935, 170035, 126159, 149220, 84987, 221408, 67068, 337422, 201367, 4899,
    325792, 144330, 41220, 247136, 181575, 126034, 132631, 30437, 123183, 52813, 80558, 80573,
    70798, 35978, 310437, 12330, 64892, 140101, 48925, 293891, 150618, 299133, 36036, 180386,
    107298, 35465, 130092, 147269, 243150, 228328, 117384, 62195, 409996, 39701, 104656, 12854,
    176029, 97546, 223237, 321405, 81336, 201663, 294261, 337973, 217785, 40029, 116348, 243610,
    81398, 142322, 162083, 411225, 222891, 273009, 233743, 44709, 170261, 143243, 178987, 241056,
    317769, 229927, 83371, 127321, 46192, 131888, 278176, 130855, 365434, 14453, 346761, 166363,
    212565, 73787, 144077, 175962, 159405, 152553, 15546, 144136, 55932, 28654, 46565, 84992,
    131099, 137486, 295064, 82708, 3517, 189925, 18079, 31647, 131230, 294687, 223445, 293546,
    206803, 30409, 117242, 423084, 426397, 402681, 113633, 353875, 144736, 145406, 213521, 408757,
    385210, 182371, 6583, 19689, 290433, 87135, 382715, 399698, 333890, 251576, 254778, 355033,
    344857, 172408, 119231, 410217, 332615, 172756, 275411, 428030, 257117, 173006, 173023,
    154731, 343901, 326956, 418134, 173466, 332840, 360830, 302220, 44994, 382190, 426952, 391895,
    41906, 424723, 23182, 23268, 59629, 246011, 210273, 76761, 425258, 339816, 369225, 416995,
    168096, 210347, 328707, 203666, 156070, 405167, 386606, 353322, 368046, 23904, 396560, 342397,
    203997, 276577, 291268, 384741, 227532, 318796, 297579, 121468, 333204]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [9986, 48112, 43577, 26650, 94232, 26685, 63093, 107763, 26725, 35171, 128504, 148644, 111504,
    100784, 27154, 79117, 42527, 43699, 299150, 10385, 272228, 317031, 188214, 35014, 209413,
    250050, 27039, 10273, 123100, 260747, 111303, 95317, 80521, 45290, 150822, 61780, 44773,
    127400, 64950, 64017, 260996, 35599, 2945, 175828, 27806, 42708, 103286, 64779, 104746,
    161499, 44017, 11706, 115762, 1662, 303696, 129909, 201560, 223127, 29375, 2611, 288174,
    250290, 108919, 35352, 233885, 189805, 200458, 132131, 15834, 177444, 164413, 273572, 291622,
    31786, 381682, 309483, 201996, 234132, 419950, 393780, 418805, 428015, 296717, 400490, 428303,
    386559, 316839, 60066, 321103, 246365]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [66313, 9961, 43577, 127372, 107763, 26685, 63093, 94232, 10265, 140010, 27154, 150253, 205614,
    27503, 43699, 10867, 34451, 111303, 11244, 108815, 167012, 127400, 80167, 185867, 42527,
    279269, 42708, 35014, 260945, 44773, 64017, 247958, 35599, 2945, 83712, 161499, 199244, 11706,
    115762, 74276, 1705, 129909, 223127, 62180, 348497, 250290, 108919, 35352, 240431, 28972,
    343332, 327276, 282517, 105000, 97890, 165873, 286245, 63423, 193781, 50260, 177444, 294933,
    164413, 178398, 420449, 351752, 419950, 402033, 164890, 327889, 365350, 428015, 245609,
    119869, 400490, 347124, 292725, 307122, 386559, 420578, 267549]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [66313, 9961, 112113, 66, 35171, 178916, 34954, 140010, 205614, 150253, 42937, 94269, 210871,
    260945, 210945, 34641, 10867, 127400, 80167, 185867, 2784, 279269, 80521, 44078, 167012,
    247958, 30812, 35599, 2945, 54438, 63423, 161499, 35063, 1279, 11693, 12249, 11981, 142166,
    35201, 150969, 74282, 1705, 188224, 222586, 260996, 269949, 201560, 62180, 14751, 68611,
    108919, 198673, 151350, 2961, 178969, 327276, 136799, 282517, 73334, 150088, 123732, 304462,
    105000, 125847, 50763, 212045, 367353, 286245, 408422, 193781, 348534, 50260, 177431, 190475,
    55372, 294933, 178398, 188590, 420449, 106115, 237578, 196282, 419950, 340424, 280557, 245609,
    319768, 119869, 400490, 214825, 307122, 386545, 60066]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [9986, 48112, 43577, 26650, 26885, 26685, 26725, 112113, 35171, 128504, 66, 178916, 100784,
    148644, 27154, 79117, 185867, 95317, 80521, 209413, 150822, 61780, 44773, 129909, 64950,
    64017, 260996, 195818, 250050, 2945, 63423, 42708, 103286, 104746, 161499, 44017, 11706,
    303696, 151043, 149928, 269949, 321276, 322558, 169614, 68611, 159105, 35352, 233885, 178969,
    15044, 282517, 123732, 304462, 200458, 247200, 152639, 164413, 273572, 291622, 117253, 244361,
    188590, 237578, 201996, 196282, 274472, 263198, 139695, 428239, 413247, 210257, 428303,
    386545, 23557, 246365]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [267839, 66313, 34353, 93955, 34325, 9961, 52558, 34340, 94430, 48464, 280295, 42549, 109168,
    94093, 311016, 34748, 27089, 104091, 69756, 34659, 10265, 150253, 37631, 43699, 125496, 34548,
    286010, 78824, 140010, 111324, 27905, 103059, 94456, 272228, 34641, 79031, 260770, 195996,
    94119, 215, 27503, 180193, 243542, 176827, 10867, 27536, 287366, 871, 199196, 254335, 205614,
    272292, 270574, 317051, 260998, 69380, 210871, 104250, 279599, 109440, 369466, 198152, 196411,
    10718, 1254, 300359, 167012, 61773, 127400, 266536, 199632, 80167, 27671, 187502, 247980,
    10673, 1117, 210945, 169543, 199593, 247958, 27173, 80543, 28499, 11151, 80565, 44078, 70553,
    1673, 272428, 95558, 271376, 266480, 188224, 150468, 293945, 261032, 260945, 35205, 10930,
    80232, 35116, 3742, 3790, 201560, 46756, 261096, 62180, 320461, 185867, 2784, 240431, 3442,
    177431, 161499, 268222, 35063, 35922, 112514, 70781, 80558, 142166, 196099, 310437, 30731,
    28244, 43925, 95385, 80381, 142802, 48925, 293891, 150618, 299133, 74276, 1705, 36036, 311098,
    1226, 185749, 169238, 267684, 12629, 195376, 109501, 117384, 282486, 226752, 71662, 223237,
    321405, 243741, 54343, 311544, 294244, 371542, 180375, 35599, 2961, 50558, 127826, 162083,
    15023, 273009, 327372, 178987, 170035, 176124, 367353, 210996, 132045, 144077, 151836, 84987,
    193781, 295064, 85776, 83712, 337422, 344263, 259072, 273239, 126034, 55471, 30369, 206817,
    52813, 70842, 95366, 64892, 72795, 1662, 1776, 208764, 29300, 3726, 130092, 189600, 44124,
    147269, 243150, 228328, 282427, 101724, 55599, 62195, 258432, 176861, 39701, 50441, 12854,
    46801, 13846, 108919, 164038, 39995, 247092, 299435, 116348, 81370, 321368, 67023, 71910,
    322743, 239670, 31172, 83092, 327276, 282517, 222891, 130684, 44709, 170261, 73334, 143243,
    150088, 83348, 190384, 105000, 83371, 127321, 16713, 40888, 354421, 346056, 392842, 73556,
    84743, 131979, 190149, 365434, 286245, 346761, 31300, 73787, 55148, 16978, 175962, 201301,
    66591, 85719, 408422, 167525, 248643, 55932, 429398, 397879, 82708, 348534, 50260, 31609,
    18079, 241409, 17294, 278042, 294933, 40444, 166456, 229867, 178398, 206803, 30385, 30437,
    18195, 426397, 355406, 420449, 293280, 390502, 416306, 351752, 320223, 290382, 293101, 18981,
    335890, 145323, 206913, 249056, 341570, 425146, 106115, 237578, 237606, 258676, 385210,
    196282, 6583, 419950, 19689, 290433, 64425, 87236, 293135, 394384, 358064, 331556, 355033,
    75057, 164890, 402090, 327889, 365350, 119205, 407181, 194791, 340424, 372852, 280557, 254842,
    396992, 192179, 257039, 407908, 192204, 47513, 214657, 257117, 224896, 154731, 119869, 400490,
    372957, 415722, 214825, 219304, 326956, 418134, 173466, 297006, 313997, 44992, 23182, 393949,
    307122, 76761, 360942, 386559, 289424, 416995, 347576, 249210, 168100, 198106, 44502, 420578,
    90759, 174178, 203666, 361054, 410472]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [26603, 10030, 61555, 27154, 107763, 34639, 94286, 38775, 301745, 44726, 103274, 63093, 235273,
    94232, 94269, 34942, 157995, 282288, 94359, 124456, 11244, 310421, 208166, 11231, 1750,
    165968, 136226, 10297, 308863, 108365, 195824, 108815, 94625, 179056, 193314, 53439, 42708,
    107978, 115762, 27465, 107054, 94757, 42978, 229694, 67068, 39276, 34580, 35014, 260922,
    35891, 199244, 1408, 52881, 140101, 303981, 348497, 37950, 81398, 165873, 315740, 152553,
    15546, 63423, 117242, 408757, 182371, 405929, 172408, 332615, 172756, 423264, 173023, 428467,
    332840, 302220, 292725, 163548, 276317, 211338, 267549, 156070]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [26603, 10030, 27154, 107763, 34639, 94286, 38775, 104055, 94296, 103274, 301745, 208654, 94269,
    94232, 282288, 124456, 11244, 157784, 310421, 26734, 208166, 35041, 94625, 39276, 175765,
    129532, 195824, 108815, 28274, 1750, 193314, 35872, 115762, 176837, 143455, 459, 34580,
    260922, 160787, 35891, 293916, 140101, 320063, 953, 38130, 29455, 165854, 272736, 338098,
    16425, 81398, 73178, 84420, 152240, 261908, 84469, 72396, 262374, 236706, 84806, 315740,
    105068, 15546, 62386, 367462, 405929, 389518, 155209, 332840, 292725, 99579, 194932, 322405,
    427197, 211338, 267549, 156070, 9308]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [53394, 27154, 48886, 104055, 94286, 94296, 66, 34954, 115463, 301745, 94255, 48511, 235273,
    208654, 26734, 314920, 157784, 124456, 34451, 10324, 331591, 108365, 28274, 49245, 459, 34580,
    70928, 205874, 196425, 100838, 160787, 35041, 52851, 12249, 52881, 208792, 320063, 27465,
    222586, 176837, 205649, 953, 107319, 152240, 229694, 152378, 143455, 39133, 11693, 293916,
    101013, 96133, 115762, 108373, 123223, 1469, 95545, 12086, 11714, 236347, 38130, 317756,
    35465, 330337, 81007, 29455, 139392, 165854, 206364, 37950, 272736, 151350, 338098, 84420,
    217839, 261908, 84469, 304462, 195415, 72450, 229085, 262374, 84806, 322789, 315740, 105068,
    62386, 208945, 50297, 47186, 357932, 86910, 367462, 173023, 292725, 99579, 194938, 232071,
    427197, 9308]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [26603, 10030, 61555, 35171, 104055, 34954, 61609, 66, 44726, 301745, 48886, 235273, 208654,
    94359, 459, 34942, 1750, 199206, 136226, 10297, 94104, 28274, 165968, 100838, 208166, 108365,
    195824, 71097, 208792, 176837, 107319, 193314, 115762, 150906, 1469, 27465, 222586, 953,
    42978, 152240, 152378, 67068, 260922, 35891, 12249, 52881, 140101, 108373, 95545, 163774,
    320063, 236347, 38130, 303981, 151350, 142322, 84469, 233743, 304462, 414032, 126006, 241382,
    159405, 152553, 63423, 244278, 188590, 173023, 155209, 332840, 235093, 302220, 194938, 339816,
    232071, 211338, 156070]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [66313, 34353, 9961, 52558, 66, 34342, 187, 61555, 69823, 26802, 35171, 280295, 34748, 78858,
    42549, 48886, 78824, 94093, 196411, 215, 107038, 34641, 104055, 69756, 235273, 94119, 79084,
    37631, 557, 48511, 208114, 43677, 34548, 140010, 354, 103059, 459, 176827, 129711, 100838,
    10324, 272292, 42937, 180207, 139926, 125496, 208654, 385417, 70143, 10673, 94575, 287366,
    94104, 34954, 10867, 331591, 177297, 196425, 42773, 279878, 104250, 195818, 35452, 43699,
    48519, 79031, 10718, 108365, 320063, 247980, 205614, 80543, 300359, 80565, 28274, 802, 317051,
    187502, 247958, 871, 260996, 12249, 1673, 27465, 124534, 222586, 176837, 953, 210945, 198152,
    95545, 3742, 169543, 199593, 80167, 27670, 236347, 299152, 161499, 261032, 11693, 35241,
    52881, 45386, 150906, 142802, 108373, 95558, 208792, 205649, 38130, 303981, 3790, 330337,
    200825, 2784, 27173, 35063, 70781, 142166, 35205, 71089, 64892, 95385, 44078, 79974, 1705,
    12086, 150468, 189600, 268495, 218201, 148757, 130388, 229403, 243741, 107319, 198673, 201072,
    201099, 72993, 96975, 259072, 39133, 43921, 136612, 169598, 95633, 268473, 293891, 167012,
    189559, 317756, 267684, 130092, 96147, 177381, 147269, 415804, 348722, 30812, 80734, 261096,
    176861, 116166, 211795, 185867, 164038, 248218, 340948, 151350, 116372, 228206, 50558, 67023,
    127826, 164502, 282525, 15113, 130719, 152378, 291361, 65149, 229707, 190149, 194192, 147788,
    85719, 63423, 241403, 218407, 44335, 244278, 132342, 187519, 152844, 55270, 241409, 55471,
    208945, 206817, 30429, 55497, 85857, 30477, 4988, 346797, 5223, 348752, 268222, 101002, 52874,
    63701, 74282, 44810, 29300, 3726, 35465, 331680, 12629, 299183, 55599, 117384, 139392, 62195,
    130169, 375447, 354415, 282486, 12784, 81852, 373826, 344109, 272736, 321405, 113053, 209083,
    28894, 13846, 54343, 39995, 311496, 247092, 116348, 337856, 16425, 360438, 236604, 162083,
    217839, 322743, 96693, 179086, 83092, 327276, 84469, 136799, 222891, 83125, 126107, 127097,
    180907, 150088, 268648, 292527, 152304, 270017, 178987, 72375, 162168, 240587, 131831, 304462,
    83371, 127321, 286977, 226685, 72450, 229085, 217877, 262374, 123760, 15243, 98004, 414032,
    131979, 367353, 126234, 229515, 365434, 14453, 255336, 31300, 73786, 241382, 151836, 36569,
    152551, 17095, 167525, 193781, 316574, 429398, 166063, 334339, 375470, 83712, 337422, 15722,
    348534, 50260, 164718, 15794, 190475, 299582, 62386, 175980, 278042, 17318, 273572, 15983,
    205762, 186039, 85315, 46648, 334364, 117253, 96064, 40488, 17595, 85447, 72693, 50325,
    159550, 43313, 153038, 181210, 284788, 18195, 426397, 355406, 351115, 47186, 147930, 420449,
    293280, 430156, 390502, 32071, 405774, 133315, 283027, 106093, 302010, 376254, 311478, 230503,
    86910, 376289, 234188, 385210, 413511, 133588, 145653, 6583, 419950, 19689, 430568, 64425,
    87236, 202564, 221742, 365803, 263383, 197940, 191406, 365903, 372823, 119236, 7179, 407181,
    102670, 374015, 340424, 267450, 275322, 280557, 254842, 183468, 326765, 192204, 47513, 332710,
    224896, 173023, 119869, 173097, 173110, 214825, 326956, 89438, 415516, 328355, 173466, 297002,
    366108, 227404, 368514, 235093, 280591, 328617, 392329, 410350, 8664, 393949, 363373, 342256,
    281474, 174178, 361054, 9308, 328853, 421277, 9674, 77185, 100062, 429168]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [93955, 34659, 34325, 161301, 10265, 104091, 37675, 286010, 61609, 293815, 243542, 142068,
    111324, 260770, 157989, 299133, 243513, 94430, 199196, 94456, 210871, 1256, 311098, 61773,
    127400, 199632, 136226, 52591, 208166, 80558, 208764, 115729, 247810, 271405, 165968, 27536,
    69380, 39683, 195996, 150618, 36036, 266480, 27837, 109501, 247845, 46756, 320461, 258432,
    39701, 176029, 321290, 180375, 2961, 143315, 344263, 3519, 177431, 401994, 126034, 158840,
    16183, 152047, 247219, 11151, 1279, 293916, 279599, 279571, 1117, 1469, 271376, 97369, 140064,
    266912, 81812, 255886, 113025, 159100, 299435, 81370, 142322, 152240, 239670, 44709, 170261,
    73334, 97757, 17935, 83348, 190384, 73556, 162236, 286245, 144077, 44900, 143455, 84987,
    177946, 152587, 288363, 55932, 188543, 295064, 201367, 181116, 30369, 30437, 370690, 153558,
    237025, 106115, 237578, 196282, 290433, 331556, 354781, 355033, 75057, 365350, 396992, 400490,
    421146, 347203, 302220, 184041, 232071, 198106, 156561, 267570, 350336]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [26579, 31, 63948, 93955, 66774, 100646, 94255, 34659, 10265, 94296, 34325, 301745, 10200,
    53394, 272228, 27905, 157784, 64058, 161290, 26734, 260770, 254335, 210871, 270574, 35293,
    483, 112514, 79644, 70553, 208781, 69380, 195996, 160787, 35041, 70928, 52851, 96133, 208764,
    70628, 311098, 127400, 201560, 46756, 315740, 84903, 35024, 35116, 80381, 10952, 123223,
    150618, 271376, 97359, 258432, 71662, 71738, 311544, 321290, 81370, 41030, 84765, 286245,
    144077, 243173, 151844, 143455, 177946, 178343, 288363, 105716, 55932, 344263, 401994, 361649,
    126034, 278237, 30437, 153558, 16185, 4995, 98380, 106125, 237578, 331556, 400490, 232071,
    361013]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [26579, 31, 66774, 100646, 10200, 94255, 161301, 34659, 94296, 301745, 37675, 53394, 157784,
    260268, 379749, 312823, 351621, 69679, 272228, 293815, 293963, 26734, 483, 26867, 210871,
    205490, 79644, 293769, 27870, 160787, 70553, 150639, 208781, 108799, 35867, 70928, 52851,
    96100, 96133, 124525, 10952, 70628, 311098, 220356, 915, 84903, 15594, 27220, 310723, 35024,
    101013, 161329, 271376, 337182, 149134, 81103, 142864, 250609, 186902, 113025, 71738, 311544,
    321290, 4011, 299439, 185910, 286245, 36555, 315730, 55857, 113335, 143455, 105716, 335652,
    181116, 279406, 401994, 143632, 4995, 18151, 98370, 338209, 36862, 112857, 3670, 108510,
    106125, 237578, 114046, 263143, 133846, 87613, 87657, 232071]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [26579, 31, 48801, 66774, 34788, 94255, 161301, 53394, 37675, 61609, 293815, 351621, 26867,
    379749, 707, 69679, 483, 312823, 157989, 79644, 70553, 108799, 27870, 151043, 271405, 208781,
    915, 27220, 70928, 96100, 96133, 11706, 124525, 70628, 170109, 81103, 243173, 189925, 401994,
    261846, 152047, 247219, 35024, 1256, 35947, 11046, 150618, 1469, 97369, 247845, 142864,
    301878, 250609, 113025, 71738, 321290, 185910, 187171, 144077, 315730, 55857, 280503, 151844,
    15546, 113335, 177946, 178343, 144138, 181116, 279406, 30437, 153558, 382985, 338209, 178236,
    206209, 106125, 237578, 114046, 373962, 263143, 133846, 87613, 421146, 330217, 267555, 267570]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [66, 26685, 34340, 187, 61555, 35171, 45725, 94430, 27245, 34530, 101052, 26885, 48519, 69746,
    235273, 354, 37675, 79084, 136226, 178916, 10324, 150280, 94456, 61609, 142068, 115576,
    222489, 44009, 10297, 293174, 79031, 385417, 287366, 314920, 198453, 157989, 364357, 871,
    165968, 330149, 94104, 80543, 247958, 222586, 260996, 39335, 52591, 79117, 208166, 39218,
    211534, 317051, 124534, 49116, 195818, 108305, 108742, 1256, 1220, 139958, 27465, 236347,
    115436, 108365, 27837, 109343, 112033, 64174, 11706, 1673, 243526, 38101, 1469, 61773, 187051,
    35872, 12249, 142166, 52881, 28244, 150906, 151043, 64950, 208792, 335146, 128786, 272040,
    161499, 95633, 72795, 108373, 74282, 95545, 260904, 38130, 109501, 218201, 101284, 312944,
    185867, 211826, 1279, 279575, 1117, 71089, 95385, 61726, 136612, 163774, 1335, 35465, 321276,
    177381, 147269, 96204, 228328, 30812, 39683, 116167, 243975, 250050, 127534, 54343, 339650,
    220480, 294318, 299439, 96414, 13987, 201086, 84987, 344263, 189925, 131211, 401994, 47046,
    290250, 181575, 52813, 139344, 150969, 1825, 80398, 1776, 150618, 149928, 269949, 80708,
    348726, 247845, 140064, 242016, 62195, 292291, 13661, 211795, 252837, 321405, 46161, 325207,
    338072, 248218, 159105, 2166, 371542, 82238, 116372, 337856, 40084, 142322, 162083, 322743,
    178969, 282525, 123732, 17935, 394214, 105000, 222936, 39800, 15243, 137316, 144077, 273194,
    63423, 408422, 411341, 188543, 143528, 44335, 337422, 3442, 41198, 3519, 55293, 241409, 15794,
    85143, 178356, 178172, 361649, 170532, 55372, 226956, 187535, 273572, 55471, 208945, 31787,
    261846, 233823, 158840, 55497, 96064, 85857, 4988, 72689, 56499, 259291, 346797, 5093, 181210,
    237025, 35978, 80381, 28778, 55599, 117384, 104799, 112643, 12784, 196515, 67116, 113025,
    68611, 177025, 248885, 40029, 12435, 408605, 151350, 2976, 103464, 158715, 127842, 103790,
    164502, 273036, 170274, 143243, 150088, 317769, 240587, 152378, 304462, 175931, 143315, 46192,
    127632, 255744, 162238, 187171, 41062, 305038, 365434, 14453, 255336, 291039, 240753, 179534,
    73740, 288316, 209618, 142398, 31435, 17004, 241382, 159405, 152553, 15546, 372520, 117073,
    177946, 28638, 317465, 55932, 82708, 262159, 83712, 229763, 220177, 144209, 201367, 50260,
    152844, 299582, 282140, 65246, 164734, 15983, 334364, 271676, 322665, 117253, 317735, 137617,
    250577, 141016, 144546, 152047, 159550, 152050, 346800, 138861, 131530, 5223, 244361, 423084,
    354654, 188590, 113633, 390502, 374653, 407648, 221554, 341455, 293080, 344353, 244598,
    133315, 383623, 317125, 19087, 19098, 302010, 244761, 341570, 309455, 145406, 369708, 401094,
    213521, 171780, 344508, 234188, 385210, 182371, 19689, 285066, 290433, 430568, 389846, 316755,
    320500, 427584, 349055, 64425, 87236, 98833, 323288, 383818, 267398, 149642, 256604, 354781,
    111456, 197940, 87613, 103917, 254778, 354451, 88037, 374843, 341741, 407181, 340015, 235577,
    267450, 332615, 386681, 280557, 364675, 183468, 257005, 358523, 47513, 296717, 58779, 319768,
    173023, 413247, 343901, 421146, 120033, 89397, 59175, 51527, 75899, 419506, 418134, 366108,
    227404, 352972, 235093, 366142, 414322, 184041, 428601, 155353, 168059, 414421, 276049,
    402327, 59629, 371341, 418255, 120985, 342226, 339816, 369225, 417624, 419033, 174084, 59994,
    347640, 405167, 193040, 328853, 421277, 203857, 358808, 187377, 411259, 38700, 382315, 23918,
    410494, 276577, 121468, 289671, 333204, 396514, 42047, 9674, 267570, 404594, 350344, 334784]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [267839, 9986, 34353, 38777, 93965, 269865, 26650, 44726, 148644, 334, 42549, 39276, 34639, 215,
    199360, 111324, 34580, 311016, 34748, 104327, 69356, 112113, 94119, 70143, 48846, 94625,
    220356, 34942, 109364, 150440, 27536, 11897, 205391, 293945, 199640, 107054, 10718, 1344,
    123183, 64873, 279599, 285699, 253615, 11717, 78824, 124463, 272292, 195824, 158209, 80558,
    1408, 320461, 64670, 268222, 35859, 209413, 108872, 198152, 123261, 311098, 129909, 3742,
    70332, 267684, 221451, 130092, 112581, 54220, 253879, 50065, 2945, 126159, 149220, 144136,
    152639, 29132, 41220, 164413, 178398, 27173, 103286, 294026, 70781, 80521, 1169, 95198,
    150780, 150822, 80232, 140101, 299133, 169543, 80909, 42978, 211587, 243150, 112947, 80747,
    409996, 14751, 322558, 255621, 243741, 81336, 316112, 159100, 294261, 217785, 35352, 243610,
    228206, 109779, 343332, 137092, 222891, 273009, 393646, 233743, 178987, 83371, 348516, 3119,
    281027, 98023, 278176, 31300, 73787, 110200, 164330, 41163, 67068, 83758, 105160, 36775,
    47095, 256001, 30409, 117242, 278237, 426397, 402681, 85985, 288397, 137803, 144736, 132961,
    369630, 191085, 201996, 408757, 57182, 145988, 139695, 251576, 431694, 355033, 332683, 275411,
    360668, 257117, 326956, 173466, 332840, 177756, 248119, 391906, 428303, 23557, 420570, 210347,
    168125, 156070, 257503, 184461, 381463, 353322, 176547, 177227, 121407]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [267839, 66313, 34353, 9961, 93955, 48886, 161301, 334, 215, 42549, 37631, 280295, 111324,
    34659, 199360, 196411, 125496, 140010, 34748, 112113, 187502, 69356, 205391, 107038, 42937,
    459, 100838, 180193, 247970, 34641, 34954, 208699, 243542, 94093, 210871, 272292, 199206,
    150440, 27536, 320063, 104055, 94119, 34942, 10718, 195824, 210945, 80167, 78824, 48820,
    205614, 10673, 293945, 199632, 78858, 315980, 104250, 35947, 279599, 142802, 299133, 271376,
    115729, 70332, 150468, 299152, 148757, 35063, 261032, 11693, 80565, 1408, 108872, 44078,
    198152, 1705, 36036, 95558, 167012, 44810, 311098, 28282, 3742, 189559, 185749, 176837, 3790,
    320461, 354415, 127826, 15113, 149220, 147788, 41163, 96975, 268222, 11151, 70781, 260877,
    95198, 43925, 140101, 293891, 169543, 199593, 267684, 130092, 255544, 112947, 81812, 282486,
    39701, 169907, 176029, 243741, 316112, 159100, 201663, 247092, 372203, 116348, 201099, 72993,
    67023, 71910, 327276, 84469, 136799, 222891, 273009, 44709, 268648, 292527, 178987, 83371,
    73556, 31300, 73787, 126006, 167525, 67068, 166063, 177431, 62372, 190475, 278042, 426397,
    402681, 355406, 137807, 290382, 106093, 106115, 237578, 408757, 357996, 419950, 213695,
    331556, 355033, 75057, 102670, 340424, 378314, 192204, 257117, 173097, 214825, 326956, 173466,
    332840, 99401, 23182, 248115, 410350, 281474, 361054, 156070]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [26579, 31, 66313, 34353, 38777, 9961, 26802, 161301, 34748, 334, 48886, 208114, 100838, 34788,
    26867, 69823, 104327, 112113, 94575, 208654, 109364, 707, 107038, 42937, 150702, 459, 34954,
    180207, 254642, 10671, 79644, 205614, 70553, 199640, 48820, 104055, 280295, 10718, 220356,
    802, 205649, 78824, 27870, 279878, 39133, 37714, 915, 108799, 34641, 35859, 35947, 80565,
    210945, 70628, 953, 35452, 49539, 178343, 42773, 35063, 142802, 139365, 267684, 96147, 331680,
    299152, 81006, 148757, 139392, 354415, 96277, 194192, 147788, 131028, 144138, 96975, 181116,
    187519, 196411, 27173, 294027, 240988, 261032, 260877, 95198, 35241, 11046, 28386, 293891,
    95558, 167012, 44810, 28282, 189559, 317756, 130092, 36079, 330337, 415804, 12629, 97369,
    266912, 97479, 322558, 12803, 39949, 71217, 243741, 164038, 247092, 36296, 340948, 301920,
    73786, 140851, 280503, 311457, 167525, 304882, 166063, 334339, 132353, 190475, 361639, 278042,
    41220, 294933, 51149, 30429, 244170, 278237, 30477, 382985, 50325, 43313, 338209, 153030,
    178236, 106093, 262869, 407865, 133846, 365803, 263383, 323313, 191406, 334388, 33054, 159881,
    326765, 360668, 224896, 173110, 326956, 281474, 174178, 161733, 115358]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [48133, 37521, 38777, 48221, 69662, 94134, 69792, 114846, 26867, 148644, 161301, 100803, 226456,
    128572, 199360, 100838, 107038, 34616, 69356, 103229, 707, 205391, 125125, 379751, 150702,
    104327, 260735, 112113, 254642, 10671, 272292, 53511, 186885, 70143, 287990, 169562, 34641,
    104250, 42708, 11353, 361609, 107054, 108799, 104055, 10718, 48846, 199640, 198475, 27536,
    37714, 11717, 27870, 205614, 44592, 290990, 95198, 266549, 220356, 150468, 312121, 45264,
    42604, 100784, 459, 43677, 205462, 279878, 35859, 35947, 44659, 260877, 108872, 123261,
    115729, 915, 1995, 260838, 11672, 240988, 28322, 53881, 125774, 167012, 139365, 222250,
    176837, 96147, 158307, 96277, 67350, 178987, 98023, 72512, 138827, 29132, 343449, 302547,
    50325, 159572, 64670, 70811, 150822, 28114, 124525, 28282, 193903, 330337, 81006, 255544,
    405467, 193994, 54220, 211754, 97479, 163969, 12803, 163090, 112988, 255621, 272736, 12951,
    311496, 229455, 82079, 201099, 54445, 180826, 124685, 84469, 300099, 393646, 15113, 268648,
    107406, 149172, 107469, 262048, 348516, 50774, 74427, 347853, 281037, 372528, 73620, 301920,
    147788, 131028, 304345, 164330, 144138, 15611, 68764, 309174, 261736, 132353, 278042, 164413,
    85320, 223453, 153551, 244170, 278237, 3576, 382985, 223475, 30560, 36862, 351119, 288397,
    137807, 132961, 369630, 262869, 425717, 247384, 110496, 213695, 145988, 288873, 394305,
    316295, 395173, 327750, 420643, 355033, 88136, 102670, 33054, 271851, 360668, 126660, 257117,
    173110, 33201, 349306, 332761, 275739, 99293, 173466, 120399, 167961, 329797, 177756, 103953,
    283953, 316509, 248119, 410350, 340723, 424914, 51712, 420570, 281474, 166660, 385117, 115358,
    156561]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [31, 26579, 100610, 315678, 52558, 34394, 34342, 48801, 26637, 48164, 68222, 100820, 45725,
    78858, 108742, 161301, 79084, 107038, 37631, 37675, 107787, 43624, 459, 100838, 129144,
    205430, 35171, 293771, 68979, 34641, 27220, 126936, 26867, 94104, 140010, 354, 43677, 68305,
    139299, 195800, 648, 379749, 375999, 27870, 205614, 279878, 27873, 385417, 198453, 205490,
    271470, 293815, 95281, 44009, 335482, 351621, 80277, 27670, 103209, 112213, 189222, 108305,
    365056, 11950, 108799, 312823, 330149, 11821, 293963, 27578, 279847, 241188, 291479, 915,
    45944, 80543, 79644, 70553, 151043, 220356, 189527, 294027, 94610, 167012, 299059, 39520,
    233638, 268473, 260890, 95467, 108365, 44592, 11672, 150708, 35947, 12249, 108815, 49623,
    28244, 169598, 124525, 150906, 268222, 30714, 35985, 101610, 208841, 28274, 222183, 100902,
    30690, 147421, 71089, 95385, 95277, 63327, 74282, 12275, 142166, 46701, 163774, 70518, 1561,
    12086, 1239, 96155, 268481, 254885, 81006, 200817, 54090, 80708, 72853, 28831, 357782, 249714,
    71738, 311496, 116348, 175875, 151350, 195895, 41062, 310470, 170434, 143402, 65578, 113335,
    186024, 408422, 164318, 55995, 44327, 36656, 83712, 17226, 15722, 244278, 38459, 282383,
    127708, 321266, 337182, 84351, 198343, 253897, 97369, 375425, 405467, 81704, 299183, 111572,
    294167, 103554, 270076, 130144, 117384, 269661, 46299, 81103, 136644, 39683, 211754, 229435,
    104816, 311116, 250655, 96305, 299397, 211795, 253914, 252837, 39966, 272736, 253646, 113025,
    321405, 68647, 96394, 164038, 248218, 4027, 408605, 201072, 186926, 229460, 290145, 208897,
    29740, 222389, 180826, 360438, 4083, 222273, 365434, 334464, 170871, 72545, 180997, 73786,
    74548, 197494, 31435, 68726, 147788, 140851, 309102, 55857, 239730, 262130, 178343, 46517,
    338167, 209293, 83666, 164322, 200549, 237167, 429398, 30236, 152677, 167570, 3443, 103795,
    319511, 178356, 105775, 85209, 401994, 278042, 369279, 123850, 164739, 144459, 149976, 236982,
    67318, 248056, 63656, 363952, 144543, 159550, 5057, 346797, 159572, 36862, 105275, 218201,
    304374, 194006, 30812, 140064, 130388, 229403, 142131, 62195, 301878, 80800, 304200, 151433,
    277923, 127534, 158503, 209083, 186390, 249729, 109698, 331638, 329635, 242404, 29717, 54445,
    166277, 167286, 270760, 39610, 38330, 97608, 272821, 169204, 167112, 136722, 389018, 130461,
    201218, 341081, 164199, 142279, 169654, 266758, 168921, 160848, 294819, 313090, 142398,
    367300, 241382, 110200, 189366, 51045, 162005, 364415, 181116, 50260, 36744, 299582, 273539,
    282140, 343449, 144314, 273557, 218460, 294933, 65246, 200600, 397859, 294687, 144420, 171244,
    212424, 55486, 153551, 244170, 261880, 302661, 31854, 167621, 73998, 30448, 382985, 5093,
    346800, 62037, 193844, 178236, 348752, 190001, 96271, 29567, 67116, 310202, 220778, 255900,
    211826, 164130, 301820, 272814, 71962, 67433, 222867, 116025, 103701, 137022, 261306, 36388,
    36401, 284865, 181478, 317465, 403209, 132304, 304905, 310279, 181547, 171008, 230012, 211151,
    29172, 105204, 17595, 56499, 153003, 141051, 181633, 338209, 149383, 117343, 18897, 274207,
    341508, 372453, 201861, 86569, 317125, 106093, 323033, 302010, 262869, 267298, 249078, 254743,
    188683, 400171, 110485, 372669, 285030, 247903, 189378, 32135, 374715, 309502, 397846, 407865,
    201983, 376289, 369075, 351178, 344662, 213665, 414104, 148212, 332023, 408512, 344711,
    263157, 32300, 408811, 381816, 148271, 327691, 418215, 373892, 202550, 202564, 148284, 102483,
    230691, 271056, 32401, 365789]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [221742, 323279, 197935, 194645, 313440, 196867, 118826, 394305, 316293, 251457, 202684, 395949,
    6776, 305924, 87613, 146263, 421100, 399749, 388391, 20490, 245346, 254815, 326003, 378320,
    21040, 44969, 75397, 183236, 114340, 75516, 346110, 401297, 51353, 390282, 405562, 254414,
    287119, 167881, 395978, 332615, 338743, 313802, 252069, 334388, 183468, 363051, 252088,
    183497, 345229, 183544, 166546, 381559, 332683, 275399, 387829, 33054, 379973, 306534, 416124,
    323894, 401421, 358527, 306569, 173023, 423021, 430280, 183667, 165173, 326796, 173110,
    183697, 343188, 431700, 59094, 183774, 349294, 179746, 431043, 7952, 330217, 372979, 385391,
    8053, 431726, 421761, 283733, 411055, 8217, 275877, 328355, 65980, 418255, 246040, 68013,
    278586, 169039, 281474, 370131, 345503, 347616, 9118, 260393, 281860, 184461, 184503, 336659,
    314276, 397221, 90888, 264701, 369003, 426236, 328853, 421277, 328882, 257547, 373191, 429055,
    301224, 328934, 345614, 410494, 204045, 276577, 178715, 193097, 384128, 184829, 24127, 342493,
    397260, 91347, 380941, 267555, 394046, 179857, 257687, 336790, 307755, 276793, 91533, 365244,
    347747, 99988, 373255, 204369, 429792, 347818, 77519, 342867, 409615, 165627, 301419, 317356,
    293436, 122303, 409731, 134963, 324726, 382504, 135013, 25554, 241875, 359068, 366696, 319028,
    302118, 92824, 410737, 135197, 286621, 234727, 111797, 234746, 410878, 239069, 233079, 308381,
    146746, 308425, 169357, 168262, 412472, 420353, 106844, 370503, 160493, 34045, 308544, 135490,
    52358, 165786, 375833, 431742]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [48133, 52536, 69662, 37521, 26685, 34373, 66, 10002, 38777, 61555, 38897, 69792, 34472, 217463,
    272143, 48886, 48159, 193341, 42531, 26796, 187, 103017, 128471, 104055, 125125, 94309, 27245,
    79062, 52591, 61609, 10324, 94134, 26885, 248207, 94008, 291488, 78890, 27118, 49315, 169457,
    37745, 139998, 254642, 266407, 260735, 37894, 27465, 161353, 272026, 107012, 42849, 222489,
    266549, 107122, 169562, 353849, 139316, 303815, 707, 115784, 221981, 109466, 79031, 35825,
    64950, 150702, 180241, 45264, 39436, 293938, 70928, 28322, 229060, 210896, 222250, 64174,
    1256, 128717, 95633, 104219, 101052, 38082, 39133, 70912, 11046, 188396, 70628, 280340,
    300285, 52881, 63701, 108373, 208792, 42604, 97479, 187517, 53155, 48656, 48687, 267199,
    50325, 158200, 49572, 268241, 279575, 28664, 95545, 68396, 177381, 116669, 200075, 149143,
    116167, 96277, 12784, 250214, 55605, 38017, 201099, 116372, 337856, 201687, 142244, 348665,
    164212, 301920, 14452, 280503, 63398, 111610, 15546, 105108, 28638, 316575, 206684, 300684,
    189925, 164703, 261736, 187535, 273572, 166456, 223453, 240436, 208945, 206129, 209403,
    105195, 302547, 98363, 72693, 259291, 144546, 30528, 138853, 247219, 260838, 12178, 240988,
    70811, 150969, 136612, 123527, 195368, 261086, 38144, 208876, 247845, 284815, 103589, 292291,
    43036, 161450, 125255, 101338, 335553, 178124, 294318, 299439, 82079, 159105, 14012, 38279,
    233689, 243773, 50116, 13300, 139429, 130240, 113202, 65527, 301938, 261408, 159428, 152551,
    5527, 84964, 131036, 108443, 144138, 46564, 270581, 229763, 313020, 236914, 31574, 152844,
    218437, 281627, 249784, 164734, 229867, 334364, 140538, 233823, 3576, 387150, 250597, 152050,
    5223, 369630, 421601, 105998, 415027, 365649, 341566, 247384, 310646, 310378, 110496, 274401,
    133620, 19689, 285066, 430568, 320500, 19773, 358007, 401113, 64425, 365803, 429848, 419972,
    323313, 171973, 103917, 332267, 227145, 235577, 291835, 183412, 383401, 328077, 259881,
    110776, 47513, 411441, 364720, 192363, 154864, 320305, 275739, 51527, 106425, 168780, 335452,
    155940, 402974, 59882, 278607, 160035, 411259, 23918, 318757, 342469, 414986, 345648, 387473,
    425222, 396514, 400752, 421358, 348343, 388719, 188060, 122341, 25546, 240322, 135124, 138398,
    141709, 185376, 431638, 412687, 298338, 371098, 100314, 425944, 93052]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -4, -1) (1, 0, 1)
  c44 = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [8, 48221, 86, 43554, 103, 26836, 94430, 34530, 10453, 70216, 205423, 317051, 94841, 236384,
    891, 11353, 128572, 271373, 28136, 112113, 208166, 94575, 69679, 161804, 10297, 37803, 293857,
    36284, 117888, 105222, 35184, 158399, 39389, 95198, 53881, 108872, 150618, 49471, 233578,
    81680, 1995, 107337, 68667, 271676, 35896, 44659, 43689, 150822, 1825, 1469, 64932, 61773,
    189559, 36079, 220464, 248899, 242016, 104799, 112643, 151423, 13661, 250290, 12951, 322712,
    36296, 82152, 2186, 72512, 69237, 36535, 17004, 139500, 46976, 143528, 268459, 309174, 96023,
    279419, 17499, 105183, 294378, 161627, 131407, 30560, 344353, 369410, 244773, 290433, 57432,
    305799, 288873, 323288, 395173, 327750, 111456, 102517, 349306, 89397, 339011, 424914, 346228,
    203588, 339799, 267570]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -8, -1) (1, 0, 1)
  c45 = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [66313, 10101, 161225, 129711, 205423, 26836, 9961, 260268, 483, 70216, 10453, 10530, 236384,
    208114, 300231, 199541, 42937, 180207, 280295, 125477, 111530, 317051, 11353, 63219, 208654,
    35812, 107104, 80565, 891, 34902, 34748, 115367, 69849, 34575, 79266, 271373, 94575, 208781,
    124534, 161804, 45789, 330950, 96100, 95558, 178325, 105222, 35872, 79698, 39389, 44810,
    44110, 233576, 35452, 136971, 104799, 198179, 209177, 304882, 144121, 163252, 271639, 65676,
    17499, 271676, 235392, 217743, 35184, 35063, 52813, 70783, 44686, 63273, 150822, 1150, 80429,
    150618, 205874, 49471, 267684, 380098, 382673, 250131, 148757, 220464, 97425, 242016, 354415,
    250609, 222795, 107319, 68667, 36284, 36296, 378806, 2186, 72046, 14165, 80889, 229515, 36535,
    31300, 206020, 139500, 36587, 144100, 4791, 334339, 262159, 43287, 132371, 190475, 62386,
    361639, 16075, 39815, 105183, 294376, 161627, 17634, 344353, 331859, 114046, 6583, 87236,
    354758, 146009, 133846, 20244, 323288, 111456, 148362, 302765, 280557, 224896, 89397, 339011,
    412584, 203588, 267570, 375185, 333404]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -8, -3) (1, 0, 1)
  c46 = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat := [9945]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, -8, -3) (1, 0, 1)
  c47 = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [9945]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, -8, -1) (1, 0, 1)
  c48 = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [66313, 52536, 66774, 9961, 66, 42937, 38777, 161225, 38905, 69792, 217463, 27187, 48886,
    129711, 94255, 10101, 34788, 193341, 260268, 10115, 34748, 100705, 205423, 187, 69721, 26796,
    483, 208654, 128471, 205589, 42531, 79062, 45789, 169434, 104055, 208114, 142720, 34575,
    243496, 10534, 69679, 10453, 49245, 107012, 69823, 115367, 94008, 236384, 139926, 266407,
    195818, 79762, 248207, 78890, 180207, 260826, 79602, 111530, 196411, 10324, 79031, 79266,
    35812, 107104, 94575, 330950, 891, 953, 161804, 115784, 52881, 266661, 124534, 180318, 280295,
    125125, 10310, 95558, 34902, 27465, 35452, 139324, 107877, 48155, 157989, 35825, 1150, 150969,
    44110, 70456, 79125, 271373, 70628, 3726, 208781, 37894, 49315, 38082, 39133, 70928, 39389,
    52874, 229060, 96133, 11706, 80010, 208792, 196575, 112130, 101002, 11693, 96100, 35133,
    286838, 136612, 95633, 233576, 130092, 112935, 220464, 261096, 142872, 196636, 4806, 187517,
    229829, 105222, 161499, 35188, 70905, 79698, 1579, 52851, 63273, 210945, 63701, 44810, 317756,
    189614, 382673, 136971, 354413, 12784, 373826, 223554, 74313, 107319, 313155, 36284, 201099,
    337856, 142244, 158671, 194192, 31300, 63398, 36587, 218340, 17095, 167525, 105108, 28638,
    4791, 316574, 169280, 300684, 108328, 36648, 56075, 164703, 312215, 152844, 153439, 17499,
    16144, 39815, 294376, 14684, 50325, 30528, 17634, 315135, 348132, 5219, 217743, 35024, 158204,
    52813, 70783, 268241, 44686, 28664, 35978, 68511, 80360, 198152, 188386, 95545, 205874, 68396,
    38130, 267684, 303977, 250131, 177381, 30799, 148757, 127070, 348722, 208876, 200075, 55599,
    139392, 242016, 103436, 250609, 292291, 39949, 222795, 49164, 28906, 68667, 247092, 2080,
    294304, 299439, 272466, 36296, 221160, 159105, 291328, 371542, 116372, 228206, 185910, 50558,
    136987, 167355, 188501, 255336, 36535, 137409, 200417, 201301, 63377, 53134, 312196, 206020,
    315730, 280503, 170947, 194270, 152551, 280425, 301954, 201742, 15594, 280529, 206684, 56006,
    229763, 96977, 190475, 62386, 279406, 166456, 51149, 85315, 212435, 55448, 208945, 140538,
    30477, 85455, 72693, 250597, 144556, 193828, 30556, 376110, 241424, 72725, 153038, 141057,
    68807, 206209, 320487, 133315, 315205, 409482, 425473, 142467, 114046, 6583, 19689, 393804,
    182499, 64425, 263143, 111968, 209996, 365807, 207195, 365903, 302767, 235577, 431609, 428436,
    430713, 410217, 280557, 21735, 259860, 224896, 421147, 124237, 340181, 75779, 275739, 377657,
    161665, 110868, 33362, 373032, 281813, 342256, 155940, 402974, 342346, 23658, 379277, 9232,
    380917, 247558, 121635, 373729, 375185, 60884, 333404, 235944, 350368, 185376, 420209, 269825,
    333463, 388130, 366985]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -4, -3) (1, 0, 1)
  c49 = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [37521, 61555, 10002, 78824, 26734, 61609, 94309, 125477, 34373, 70216, 42849, 303836, 361404,
    150702, 254642, 80167, 139998, 69849, 205462, 707, 80565, 353849, 210896, 109466, 189925,
    26885, 27173, 10867, 235392, 49463, 53867, 198179, 14453, 144100, 3323, 55471, 206817, 247219,
    10925, 261032, 1256, 128717, 279575, 300285, 64892, 11046, 1318, 294285, 261078, 247845,
    176861, 180812, 36223, 71217, 161450, 211816, 2186, 340948, 14165, 14198, 270086, 140350,
    348665, 268194, 139500, 151836, 111610, 273198, 15546, 334339, 209337, 85793, 43287, 65676,
    3576, 105183, 161627, 4988, 387150, 152050, 106125, 133620, 401113, 263383, 148362, 347040,
    192363, 381124, 176524]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -8, -5) (1, 0, 1)
  c50 = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [8, 61555, 100646, 368, 78824, 26734, 26802, 150264, 94296, 42773, 34548, 70216, 10867, 34373,
    272228, 42849, 34870, 303836, 109466, 241178, 353849, 317051, 115389, 80167, 210896, 361404,
    266862, 150639, 64118, 116166, 198179, 178959, 84903, 206817, 18159, 111623, 10925, 64878,
    80565, 35205, 44070, 48611, 1318, 271376, 294285, 12629, 176861, 282486, 36223, 271504,
    223568, 243741, 178931, 331620, 2186, 105695, 151836, 139520, 85719, 3323, 85793, 41274, 4988,
    4995, 152989, 84149, 98370, 284796, 3670, 107589, 244625, 108510, 106125, 133588, 401113,
    263383, 148362, 87657, 311859, 163540, 176524]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -8, -7) (1, 0, 1)
  c51 = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [9945]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, -8, -7) (1, 0, 1)
  c52 = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [9945]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, -8, -5) (1, 0, 1)
  c53 = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [9945]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, -4, -3) (1, 0, 1)
  c54 = m54 := by decide +kernel
private theorem sp54 : fastSparse 24 30 m54 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [9945]
private theorem eq55 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, -4, -1) (1, 0, 1)
  c55 = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [34358, 37521, 34340, 52536, 48133, 43554, 26702, 69662, 100820, 103017, 293742, 27220, 39076,
    26769, 69740, 112090, 101052, 107014, 129144, 78980, 107787, 26865, 34607, 79117, 94008,
    108742, 205391, 107038, 100784, 10385, 10439, 79050, 157828, 10324, 129719, 66894, 148644,
    104327, 10297, 569, 53614, 129451, 53461, 103265, 104250, 717, 254642, 379751, 66965, 27870,
    303111, 168393, 128514, 375999, 293938, 43888, 268218, 150708, 70928, 124607, 108872, 150977,
    74282, 49956, 28309, 48186, 163042, 64950, 27851, 37894, 45264, 333725, 125774, 80394, 123261,
    63701, 176933, 44659, 150749, 11046, 161334, 125215, 258406, 160745, 260998, 166011, 42604,
    359964, 139897, 64670, 286067, 229037, 198437, 891, 104410, 108880, 312121, 12178, 11672,
    28282, 1220, 115729, 1055, 109466, 198475, 94681, 94757, 11925, 933, 335482, 45218, 124525,
    72795, 1561, 111851, 188396, 260904, 142166, 49614, 127412, 199608, 260838, 97311, 49572,
    53990, 163877, 70724, 39436, 1256, 158399, 261023, 35985, 293025, 27556, 30690, 70533, 53782,
    129941, 30714, 272678, 127708, 13455, 104772, 261086, 81103, 139384, 13211, 13246, 82390,
    261249, 96651, 321276, 13497, 12628, 130405, 142131, 97447, 377552, 96277, 72849, 196515,
    254700, 299399, 54116, 198207, 113055, 339650, 299215, 12951, 97556, 116304, 151187, 201099,
    236553, 13102, 304245, 5356, 35622, 300615, 143081, 101850, 243773, 169752, 272847, 142232,
    73051, 248914, 29832, 158671, 149945, 130178, 292499, 206576, 291354, 239641, 52764, 180386,
    96155, 116627, 200825, 242392, 253901, 282427, 149143, 340034, 104816, 200977, 252837, 255621,
    71688, 50461, 161450, 71749, 14852, 96383, 325207, 2764, 311496, 294304, 331638, 220171,
    46185, 294488, 163396, 378064, 46384, 400923, 211920, 158715, 273314, 16495, 282525, 278088,
    196603, 107406, 102084, 65051, 419466, 212011, 281037, 102172, 98031, 241350, 113192, 127663,
    178172, 181704, 299568, 273684, 36775, 17467, 208945, 317735, 17527, 50314, 123452, 3576,
    311675, 272972, 281088, 363975, 285442, 322850, 30560, 273645, 354834, 67619, 198343, 316109,
    36126, 304374, 43010, 112988, 327157, 71639, 405392, 49175, 320612, 12865, 261167, 56274,
    68645, 243985, 400895, 233689, 293242, 103353, 313066, 322305, 142159, 103464, 116809, 14333,
    95949, 162109, 273372, 179468, 127445, 112729, 190359, 111911, 101440, 190103, 178987, 226912,
    131848, 83384, 16703, 362066, 131884, 50782, 299281, 300337, 261627, 229085, 198714, 241288,
    367346, 131996, 125941, 142377, 270403, 149084, 131036, 250518, 144138, 411337, 143460,
    152639, 17152, 270581, 241403, 50237, 209674, 310260, 309174, 209336, 261432, 50260, 15747,
    152844, 103805, 96023, 273539, 178205, 170538, 290236, 164413, 325060, 190296, 279419, 47076,
    112845, 334364, 325241, 109955, 55497, 152949, 84096, 302547, 56499, 137657, 144543, 223473,
    144556, 65790, 16367, 178236, 348707, 193994, 82842, 163090, 211784, 29709, 54445, 320039,
    142322, 262323, 168583, 109789, 97690, 73261, 299534, 95972, 193739, 304439, 180972, 105471,
    48627, 83425, 74447, 50799, 162259, 73727, 55108, 4365, 69237, 14452, 16899, 130899, 49837,
    115125, 206016, 267087, 113295, 294832, 110204, 36587, 117073, 250509, 73921, 142411, 181492,
    55242, 17128, 164322, 3323, 280529, 316575, 188543, 344255, 132178, 56045, 96991, 15722,
    18046, 261736, 4914, 105160, 144314, 281701, 166425, 171240, 137549, 254664, 65731, 51170,
    299309, 131407, 51229, 400641, 46226, 132720, 304667, 330399, 159595, 5232, 66626, 97273,
    113553]
private theorem eq56c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [125255, 2061, 300460, 165993, 301920, 255336, 201281, 301938, 140849, 36569, 17080, 152597,
    259772, 164350, 220177, 270595, 132301, 30264, 158817, 218104, 253989, 105183, 47181, 396427,
    423084, 218569, 381588, 327418, 144617, 111447, 396035, 397537, 309281, 351998, 348830,
    320205, 171353, 273842, 379846, 86121, 230163, 352099, 288446, 98531, 320227, 405497, 268806,
    402697, 335712, 259789, 171558, 404064, 313217, 213107, 335757, 341369, 237405, 290336, 56773,
    18743, 282930, 249640, 267252, 310941, 372172, 369630, 376161, 5954, 243380, 305349, 209748,
    133340, 209769, 56890, 274207, 335890, 201853, 262869, 425717, 234103, 244773, 402028, 240837,
    111720, 133438, 141211, 148814, 56997, 372669, 425522, 57028, 425086, 407865, 394485, 413481,
    305452, 182315, 263023, 244884, 251292, 133620, 19603, 285066, 430568, 431747, 287852, 383490,
    344660, 390575, 263104, 188709, 320500, 271720, 393814, 351723, 401113, 431768, 408512,
    332041, 383718, 429686, 305752, 57432, 57440, 124092, 224125, 305777, 202460, 207097, 146027,
    295986, 240475, 321481, 141353, 148284, 242058, 305838, 259298, 358109, 57578, 305890, 197901,
    224218, 316293, 395173, 230787, 182738, 146263, 253130, 354890, 428198, 172174, 312722,
    417859, 153656, 282170, 420348, 234263, 383128, 74715, 32605, 198258, 110626, 362760, 283369,
    360545, 429884, 230911, 87842, 159684, 281107, 172278, 74846, 178026, 159726, 164849, 74985,
    341669, 420680, 98996, 162520, 352640, 182999, 57950, 306191, 394643, 231009, 172396, 164900,
    191735, 389283, 253243, 372015, 388485, 343980, 7240, 429447, 258840, 327965, 235577, 427834,
    332539, 377922, 58416, 362988, 88787, 380235, 334730, 396983, 192105, 395306, 383401, 69133,
    214541, 255225, 253401, 58674, 245571, 172794, 259860, 259881, 360003, 169016, 267496, 179274,
    426138, 21964, 326045, 404438, 319768, 348100, 422913, 154731, 110827, 424182, 340842, 192266,
    390950, 343174, 398964, 293022, 283653, 166138, 75702, 349306, 391797, 347172, 371305, 89397,
    124253, 300021, 59165, 75809, 317486, 363147, 394759, 51527, 386820, 340227, 264298, 365304,
    183883, 51581, 59287, 425563, 383162, 339068, 76078, 356797, 264314, 114453, 76137, 297002,
    361970, 411532, 76209, 99333, 235093, 155278, 399098, 76291, 76305, 129592, 365377, 328529,
    426206, 155357, 90047, 90075, 90103, 414388, 428086, 388590, 401529, 287858, 431783, 287595,
    297144, 276025, 310010, 398363, 59578, 289302, 394371, 429030, 402327, 358655, 23293, 428303,
    413985, 418255, 424914, 318566, 339857, 192852, 345467, 246105, 422695, 417588, 358748, 59860,
    59882, 160035, 276294, 300040, 333101, 328934, 297454, 246268, 292862, 361866, 276591, 423792,
    339449, 337327, 64298, 422229, 225549, 348063, 91345, 60567, 400752, 399276, 284140, 63931,
    91496, 366453, 415222, 287659, 91551, 204285, 106679, 204296, 425598, 385018, 204369, 310072,
    9926, 390243, 412373, 232598, 269372, 121806, 221335, 417348, 293406, 51919, 77708, 43474,
    278760, 162819, 216495, 425380, 253436, 287180, 47881, 383262, 299858, 301328, 148431, 225866,
    238627, 188020, 342671, 384318, 77971, 238651, 141514, 330123, 240231, 298031, 216660, 422967,
    257876, 47941, 379353, 374480, 405292, 122109, 78272, 238860, 289789, 134801, 293417, 409375,
    60837, 374096, 25421, 204492, 431797, 135040, 360170, 359046, 25554, 61007, 175158, 66144,
    420979, 234770, 410926, 162915, 425630, 135337, 424973, 25725, 165685, 165699, 333463, 160493,
    330710, 425643, 308544, 25863, 25935, 246887, 241906, 135624, 342976, 93188, 330749, 34138,
    425649, 233203, 34154, 126865, 319200, 354375, 382907, 93366, 63010]
private theorem eq56c450 : m56c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -2, 1) (1, 0,
  1) c56c450 = m56c450 := by decide +kernel
private noncomputable def c56c900 : List Nat :=
  [228956, 350809, 277646, 211381, 210646, 343144, 122783, 221936, 165952, 414732, 356658, 371344,
    236030, 388939, 185594, 324985, 61507, 391171, 413843, 93777, 284568, 425672]
private theorem eq56c900 : m56c450 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -2, 1) (1,
  0, 1) c56c900 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -2, 1) (1, 0, 1)
  ((c56c0 ++ c56c450) ++ c56c900) = m56 := (fastChain (fastChain eq56c0 eq56c450) eq56c900)
private noncomputable def c57 : List Nat :=
  [111272, 93918, 195203, 9961, 26685, 9986, 78781, 48221, 48160, 48801, 279243, 284606, 128469,
    94428, 66, 100768, 285631, 27245, 500, 34513, 124465, 94188, 106995, 27126, 10483, 94173,
    94104, 157852, 311016, 282289, 66924, 49315, 53439, 42936, 64650, 27325, 42527, 93990, 94456,
    34678, 208645, 69954, 38897, 52591, 10420, 61587, 340517, 298992, 112113, 123078, 139299,
    268030, 27118, 10311, 300231, 79166, 178045, 160781, 129909, 1335, 111867, 222182, 577, 726,
    148664, 26974, 27385, 217537, 100971, 298955, 136308, 115587, 258391, 129841, 299029, 242128,
    64086, 272026, 103126, 321379, 28417, 142762, 210896, 361589, 208166, 45895, 42857, 327119,
    169454, 346678, 210933, 28209, 53909, 34989, 49501, 46025, 375423, 377297, 115576, 104429,
    197544, 35164, 303058, 259219, 79432, 235392, 12275, 80521, 125637, 136935, 29283, 39650,
    260893, 217626, 61638, 27759, 70404, 268237, 28322, 35133, 168470, 158404, 222250, 49366,
    35024, 112511, 38101, 189549, 95273, 68396, 80013, 178085, 299347, 404891, 108983, 71480,
    27806, 44592, 35184, 80542, 240978, 79698, 125705, 71089, 63303, 221067, 282493, 284801,
    123615, 96335, 54333, 35647, 241133, 312849, 13300, 229361, 80889, 161566, 220822, 242427,
    317659, 175841, 294933, 117171, 322842, 212130, 143651, 35396, 35421, 287245, 147221, 70811,
    150822, 49621, 61780, 272429, 28715, 61773, 11373, 303981, 272712, 320461, 80772, 143051,
    142890, 254908, 185793, 346539, 258462, 71217, 12854, 255391, 54860, 136678, 142968, 63754,
    12515, 130218, 107387, 152234, 83260, 170319, 233758, 185967, 107469, 348067, 56318, 125899,
    65061, 176150, 73510, 112810, 326650, 4453, 3200, 262134, 304885, 273486, 181145, 325792,
    343442, 177443, 55486, 317726, 117242, 117888, 325302, 16092, 16099, 147562, 260104, 326497,
    167633, 340683, 115776, 368555, 104542, 64873, 1279, 150948, 97323, 39520, 43682, 147421,
    123214, 126970, 38184, 1931, 13618, 12803, 308946, 186354, 180598, 340931, 304277, 315014,
    244219, 153089, 212453, 17835, 286678, 29891, 189357, 287897, 300443, 131660, 180891, 322615,
    365445, 131801, 16628, 72402, 229927, 311620, 65421, 300466, 3119, 84695, 3121, 248239,
    170836, 4252, 17963, 127474, 84732, 244068, 378438, 72502, 272915, 260296, 229523, 4387,
    113244, 107158, 294819, 407638, 139484, 166363, 317703, 72560, 368318, 5500, 17004, 132077,
    151791, 149262, 62336, 218352, 178325, 102199, 51041, 196632, 143494, 209308, 36648, 3469,
    159518, 83819, 15763, 393432, 15876, 181551, 282140, 62412, 223453, 240437, 299597, 271666,
    73943, 129360, 378428, 30585, 261498, 164800, 413416, 132833, 431136, 305180, 98571, 362486,
    343494, 98634, 190999, 18662, 223789, 285000, 105900, 145057, 431821, 369420, 19087, 247335,
    341566, 402003, 253828, 331859, 241485, 133445, 394540, 394558, 87387, 355703, 388391, 422299,
    172129, 341591, 274879, 421681, 306097, 75072, 161111, 227321, 332513, 395978, 364985, 278409,
    425878, 395320, 401421, 51466, 348353, 192314, 275706, 339028, 59301, 120261, 342529, 412384,
    91964, 225854, 24992, 297995, 78093, 318951, 78271, 342827, 78317, 335463, 409395, 204692,
    52270, 175225, 308386, 386412, 383313, 160541, 334875, 330763, 243117, 363783, 220031, 249470,
    93766, 390485, 210699]
private theorem eq57 : m56 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -4, 3) (1, 0, 1) c57
  = m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [160682, 103, 26650, 285606, 235273, 128504, 10368, 26885, 79100, 37675, 128572, 150289, 260747,
    205412, 10793, 61555, 303755, 39116, 279564, 26984, 115413, 473, 36038, 179060, 163749,
    247080, 28134, 94625, 353849, 104091, 236384, 193446, 45867, 52639, 158065, 53815, 126983,
    351042, 189812, 138729, 123183, 95475, 163825, 1776, 205849, 286024, 361611, 161439, 30750,
    375430, 124651, 46374, 73284, 46458, 109903, 294026, 158209, 35086, 101562, 123527, 28117,
    293890, 285661, 161353, 107298, 42978, 2423, 127028, 54220, 248899, 42895, 14751, 151276,
    300383, 167276, 115980, 160927, 40689, 222871, 267049, 67465, 35673, 140355, 127842, 14364,
    116888, 5376, 159391, 159456, 14548, 278045, 325260, 252968, 108105, 322703, 237025, 32109,
    402750, 218723, 6246, 303659, 227214, 414270, 231713, 367130, 8010, 352951, 259334, 413254,
    403011, 329189, 259987, 175053, 252534, 122422, 176681, 138977, 165797, 330732, 354321,
    351741, 61481]
private theorem eq58 : m57 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -8, 7) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [38777, 103, 10002, 34530, 123054, 43624, 235273, 128504, 128572, 26885, 100803, 37675, 220356,
    61609, 150289, 10793, 279564, 115413, 39116, 94309, 94625, 199360, 303755, 193446, 70064,
    353849, 161439, 78890, 104091, 70216, 236384, 52639, 1776, 361611, 30750, 322722, 130240,
    163748, 294026, 193494, 286024, 109343, 53815, 107298, 348726, 320600, 46458, 72689, 259291,
    140010, 279878, 64174, 35896, 158209, 150969, 1825, 28134, 124497, 236327, 161353, 38130,
    248899, 14751, 300383, 115980, 222871, 229112, 127842, 177060, 302361, 5376, 67517, 67528,
    101483, 252960, 141016, 32109, 402750, 18899, 213949, 57649, 414270, 367130, 51846, 329189,
    265327, 390146, 265522, 217008, 354321, 419180, 227769]
private theorem eq59 : m57 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -8, 5) (1, 0, 1) c59
  = m59 := by decide +kernel
private theorem sp59 : fastSparse 24 30 m59 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat :=
  [6, 38777, 10002, 266356, 86, 69746, 516, 69898, 100803, 94309, 34954, 114846, 26885, 43624,
    115413, 95302, 220087, 61609, 247943, 48847, 48114, 303755, 459, 53647, 150874, 104483,
    124497, 163748, 48159, 139926, 279878, 35896, 101562, 52874, 123527, 286024, 109343, 320600,
    36191, 250214, 138729, 35824, 70907, 115935, 28117, 226559, 61814, 38134, 2423, 68431, 229401,
    62167, 54343, 105378, 177060, 147693, 193726, 302361, 84532, 46458, 117688, 380025, 101483,
    284967, 18899, 176222, 224466, 287119]
private theorem eq60 : m57 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, -8, 5) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [49212, 38777, 160682, 43624, 127354, 79100, 266337, 10368, 114846, 516, 34954, 279564, 26885,
    39116, 10793, 42548, 38943, 26984, 69996, 45782, 193446, 123135, 104091, 247943, 266395,
    101562, 199751, 293890, 95290, 126983, 351042, 43787, 64174, 123527, 361611, 161353, 53815,
    46374, 272664, 81551, 73284, 84532, 189812, 142355, 304595, 48159, 35824, 70907, 115935,
    193494, 28117, 169218, 61814, 285661, 103333, 250214, 300383, 200958, 167276, 81918, 348642,
    2705, 116281, 40689, 267049, 48534, 67465, 35673, 177060, 5376, 237124, 222072, 194283,
    101483, 109903, 139180, 252968, 110365, 108109, 206209, 263602, 338489, 352951, 221856,
    100147, 77892, 122422, 138977, 377496, 138554, 61481, 93745]
private theorem eq61 : m57 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, -8, 7) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c62c0 : List Nat :=
  [38777, 298910, 26685, 48221, 10002, 66, 69679, 78890, 284606, 10057, 217463, 266356, 27245,
    64456, 94188, 248207, 69746, 52591, 26836, 43624, 205430, 94309, 516, 42527, 260735, 48159,
    235273, 49315, 94134, 340519, 93990, 94104, 38897, 42936, 140010, 161301, 114846, 226456,
    94456, 35171, 34472, 303755, 459, 69363, 100803, 26885, 439, 61609, 112113, 163748, 79062,
    37598, 27118, 272143, 49331, 115419, 69954, 293815, 70112, 280765, 240705, 44592, 35184,
    27385, 272292, 70143, 272248, 300231, 10820, 61726, 61773, 353849, 303789, 139871, 210933,
    49621, 220356, 210896, 247958, 377297, 42857, 53511, 39218, 64174, 35916, 222562, 197544,
    280340, 80059, 157867, 279878, 186885, 35024, 71089, 44648, 286024, 403193, 103333, 139926,
    103126, 178045, 79698, 221981, 109343, 94830, 285474, 112033, 11950, 123108, 35896, 70912,
    45290, 150822, 28244, 124497, 222250, 330149, 45965, 100868, 28322, 27578, 11603, 208166,
    235392, 267656, 12275, 115784, 35859, 290990, 150969, 123214, 150752, 208839, 79803, 272664,
    136935, 70811, 226559, 151043, 222183, 165968, 209021, 80772, 166247, 344287, 169771, 404891,
    229361, 108983, 272908, 117888, 143651, 279575, 147221, 281635, 266549, 320600, 136644,
    284815, 97479, 250214, 292291, 54860, 249729, 179448, 96414, 82079, 116348, 371538, 242404,
    223262, 170176, 181252, 13285, 348665, 322722, 107387, 164502, 131660, 340975, 143918, 72512,
    4453, 170434, 15546, 18021, 102199, 294933, 271676, 147562, 143632, 73943, 260106, 72689,
    259291, 138861, 261498, 240978, 1279, 35955, 35465, 2349, 13504, 195368, 169826, 140064,
    270076, 130388, 3907, 81796, 54249, 13618, 67350, 258462, 200965, 271505, 71217, 294237,
    250290, 54333, 205948, 164038, 38279, 186926, 2248, 290159, 116372, 337856, 180826, 383511,
    389018, 13300, 130240, 235490, 17835, 130674, 147693, 31199, 131727, 322615, 83149, 96781,
    294332, 17935, 16611, 143920, 16628, 74393, 222936, 3119, 83458, 73510, 74492, 105532, 72560,
    368318, 17004, 151791, 241382, 46976, 62359, 164703, 178356, 319347, 36742, 41211, 143593,
    249784, 401998, 164734, 229867, 261814, 223453, 126346, 299597, 55486, 31787, 140538, 244170,
    131344, 67571, 209403, 113531, 30585, 208811, 5223, 337916, 72779, 64873, 39520, 38130, 84351,
    218201, 247845, 229401, 1951, 12803, 123615, 67116, 170161, 3964, 54357, 299439, 159107,
    14012, 166277, 164130, 43077, 130461, 222871, 242427, 104948, 284822, 189357, 127842, 193704,
    128883, 193726, 302361, 137145, 53065, 129350, 65421, 299536, 112810, 255744, 212045, 372528,
    284879, 291039, 304807, 166363, 317703, 261408, 309102, 189366, 51045, 304345, 132131, 229763,
    132304, 101483, 290209, 68764, 189925, 344084, 132371, 181547, 85320, 331708, 294972, 302675,
    131489, 282612, 30592, 247219, 329664, 244410, 351119, 389196, 110377, 380153, 362380, 369362,
    86162, 18897, 369420, 325850, 86504, 415027, 293110, 201861, 86569, 267298, 253828, 19268,
    309511, 295802, 327590, 335955, 145708, 290433, 248325, 331004, 148218, 64425, 394540, 344711,
    57400, 421080, 19997, 102483, 349059, 424099, 20326, 213949, 103917, 382754, 227145, 274793,
    274879, 421681, 346876, 224466, 306097, 245222, 75160, 183508, 332683, 33054, 110776, 401421,
    245609, 231616, 214720, 431700, 332761, 220273, 275739, 59175, 285588, 275877, 349338, 419454,
    243258, 316809, 120399, 309895, 128161, 186251, 168046, 155469, 353030, 337681, 285854,
    168053, 411566, 269224, 347409, 99498, 349446, 76650, 340723, 386875, 386545, 155759, 241810,
    23573, 203588, 411259]
private theorem eq62c0 : m56 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -4, 1) (1, 0, 1)
  c62c0 = m62c0 := by decide +kernel
private noncomputable def c62c450 : List Nat :=
  [427207, 376881, 387473, 235356, 42047, 399295, 307783, 77486, 77571, 342529, 280018, 375125,
    280646, 421869, 265327, 390146, 389003, 420831, 370358, 301348, 25033, 134737, 122082, 47966,
    216739, 246704, 78271, 60827, 280700, 315490, 240322, 413713, 407765, 277415, 217008, 387010,
    102915, 217051, 298414, 160516, 289901, 350163, 135796, 357466, 234896, 419180, 277629,
    205065, 135953, 122841, 386052, 334571, 411186, 329923, 277748, 122932, 93766, 390485, 423497,
    314843]
private theorem eq62c450 : m62c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -4, 1) (1, 0,
  1) c62c450 = m62 := by decide +kernel
private theorem eq62 : m56 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -4, 1) (1, 0, 1)
  (c62c0 ++ c62c450) = m62 := (fastChain eq62c0 eq62c450)
private noncomputable def c63 : List Nat :=
  [8, 111272, 93918, 48112, 9986, 94428, 103, 34373, 34513, 9961, 100770, 268030, 27088, 34530,
    61555, 199360, 298992, 236384, 26974, 217537, 48846, 68977, 311016, 128572, 49425, 327119,
    1776, 37675, 726, 259219, 361611, 123078, 104091, 268154, 64650, 27325, 27806, 44017, 35421,
    80542, 294026, 28134, 61638, 104315, 236327, 320461, 400865, 117171, 104429, 38082, 35396,
    125637, 61780, 35133, 189549, 49725, 95273, 63303, 28715, 27465, 112581, 348726, 1931, 211063,
    185793, 346539, 250050, 302515, 255391, 115980, 300415, 340931, 96335, 29891, 116829, 287897,
    177060, 217991, 127289, 17963, 67528, 271630, 4899, 177443, 31703, 240437, 117242, 325302,
    322842, 250577, 252960, 378428, 5189, 147900, 413416, 32109, 341566, 241485, 260115, 146114,
    355703, 57649, 341741, 364985, 278409, 263959, 296700, 407219, 192314, 166182]
private theorem eq63 : m62 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -8, 3) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [8, 31, 26579, 34373, 26637, 86, 9986, 26796, 34394, 94430, 68208, 34530, 104055, 100838, 103,
    187, 34641, 61555, 10671, 27873, 361611, 199360, 354, 236384, 48160, 205423, 293857, 35825,
    37675, 128572, 271373, 28136, 178916, 70216, 80543, 35947, 28664, 64932, 27465, 150702,
    218460, 266407, 294027, 139344, 95545, 291479, 11821, 1995, 38017, 267199, 193844, 104429,
    38082, 233638, 196129, 150618, 1469, 290804, 348726, 46299, 12784, 71198, 321405, 335553,
    248218, 40029, 229455, 13987, 41062, 310470, 212558, 36535, 139500, 84964, 108443, 108850,
    393432, 278042, 166456, 240436, 261846, 158840, 294378, 161627, 73998, 250577, 250597, 5189,
    241485, 189378, 310378, 19689, 288873, 224160, 260115, 419972, 386681, 291884, 296717, 411441,
    411470, 154864, 219299, 33201, 246040, 51712, 340575, 414986, 345648, 425222, 340759, 62819]
private theorem eq64 : m62 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -8, 1) (1, 0, 1) c64
  = m64 := by decide +kernel
private theorem sp64 : fastSparse 24 30 m64 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat :=
  [6, 31, 26579, 93918, 48114, 52558, 9961, 34373, 34394, 26637, 86, 34513, 267992, 232, 100768,
    10713, 48801, 187, 37675, 61555, 104055, 10233, 34641, 124465, 38882, 100838, 280295, 247943,
    726, 112213, 161804, 48164, 42620, 27806, 11017, 294027, 150702, 218460, 311016, 34432, 44017,
    35947, 104443, 64932, 859, 104219, 46299, 39966, 400865, 101338, 151322, 166456, 163268,
    267199, 196410, 27170, 199417, 354, 123193, 266479, 61814, 28715, 27465, 29342, 36191, 249714,
    96339, 175875, 67038, 41062, 181023, 118101, 152551, 163252, 399640, 278042, 273557, 200600,
    15976, 240437, 181633, 159572, 193844, 400171, 335098, 419972, 287119, 187293, 320305, 431043,
    379167, 106425, 232238, 179857]
private theorem eq65 : m62 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, -8, 1) (1, 0, 1) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 24 30 m65 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [6, 48114, 52558, 93918, 66318, 9961, 86, 78781, 100768, 268030, 94428, 34513, 10233, 42620,
    34530, 34954, 48164, 266569, 161804, 104055, 282289, 298992, 10713, 124465, 199360, 26974,
    27325, 100838, 100971, 79850, 311016, 196410, 726, 327119, 298955, 68979, 80542, 61780, 34989,
    107814, 27806, 169454, 169218, 859, 104483, 268158, 236351, 229041, 35396, 35947, 123193,
    39650, 28715, 400865, 378428, 37675, 35421, 150954, 101562, 52874, 199751, 28117, 61814,
    64932, 260893, 46299, 320461, 36191, 163851, 300415, 159024, 108934, 74427, 34432, 27170,
    199417, 354, 368555, 70907, 115935, 104443, 94614, 196129, 123527, 49725, 63303, 282383, 1931,
    346539, 255391, 340931, 321405, 96394, 167045, 151322, 247103, 127800, 329639, 212453, 152234,
    29891, 287897, 147723, 158768, 118101, 271630, 288138, 240437, 237222, 117242, 282469, 147900,
    331859, 241485, 422132, 182924, 341741, 287119, 364985, 425878, 187293, 192314, 166182,
    334773, 90084, 358577, 76593, 23229, 342156, 412620, 431450, 339485, 429792]
private theorem eq66 : m62 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, -8, 3) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [9945]
private theorem eq67 : m56 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, -4, 1) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [9945]
private theorem eq68 : m56 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, -4, 3) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R06.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,-8,7) (1,0,1) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,-8,5) (1,0,1) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,-8,5) (1,0,1) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,-8,7) (1,0,1) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-4,3) (1,0,1) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,-8,3) (1,0,1) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,-8,1) (1,0,1) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,-8,1) (1,0,1) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,-8,3) (1,0,1) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-4,1) (1,0,1) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-8,3) (1,0,1) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-8,1) (1,0,1) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-8,1) (1,0,1) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-8,3) (1,0,1) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-4,1) (1,0,1) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-8,7) (1,0,1) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-8,5) (1,0,1) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-8,5) (1,0,1) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-8,7) (1,0,1) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-4,3) (1,0,1) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-2,1) (1,0,1) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,-8,-1) (1,0,1) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,-8,-3) (1,0,1) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,-8,-3) (1,0,1) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,-8,-1) (1,0,1) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-4,-1) (1,0,1) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,-8,-5) (1,0,1) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,-8,-7) (1,0,1) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,-8,-7) (1,0,1) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,-8,-5) (1,0,1) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-4,-3) (1,0,1) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-8,-5) (1,0,1) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-8,-7) (1,0,1) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-8,-7) (1,0,1) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-8,-5) (1,0,1) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-4,-3) (1,0,1) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-8,-1) (1,0,1) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-8,-3) (1,0,1) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-8,-3) (1,0,1) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-8,-1) (1,0,1) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-4,-1) (1,0,1) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-2,-1) (1,0,1) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-8,-1) (1,0,1) R06.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-8,-3) (1,0,1) R06.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,-8,-3) (1,0,1) R06.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,-8,-1) (1,0,1) R06.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-4,-1) (1,0,1) R06.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-8,-5) (1,0,1) R06.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-8,-7) (1,0,1) R06.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,-8,-7) (1,0,1) R06.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,-8,-5) (1,0,1) R06.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-4,-3) (1,0,1) R06.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,-4,-3) (1,0,1) R06.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq54
    sp54
private theorem done55 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,-4,-1) (1,0,1) R06.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq55
    sp55
private theorem done43 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-2,-1) (1,0,1) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-8,7) (1,0,1) R06.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq58
    sp58
private theorem done59 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-8,5) (1,0,1) R06.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq59
    sp59
private theorem done60 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,-8,5) (1,0,1) R06.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,-8,7) (1,0,1) R06.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq61
    sp61
private theorem done57 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-4,3) (1,0,1) R06.union m56 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-8,3) (1,0,1) R06.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq63
    sp63
private theorem done64 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-8,1) (1,0,1) R06.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq64
    sp64
private theorem done65 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,-8,1) (1,0,1) R06.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq65
    sp65
private theorem done66 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,-8,3) (1,0,1) R06.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq66
    sp66
private theorem done62 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-4,1) (1,0,1) R06.union m56 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,-4,1) (1,0,1) R06.union m56 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,-4,3) (1,0,1) R06.union m56 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq68
    sp68
private theorem done56 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-2,1) (1,0,1) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 23 29 dirs23 dirs29 (3,0,1) (0,-1,0) (1,0,1) R06.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 23 29 dirs23 dirs29 (3,0,1) (0,-1,0) (1,0,1) R06.union 0 :=
  done0

end Sun273568.Quad.Geo8.R06.NegY
