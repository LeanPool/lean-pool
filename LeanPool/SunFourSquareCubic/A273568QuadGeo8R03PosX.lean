/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R03Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R03.PosX
/-- Packed bitset 0 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask0 : Nat := sunMask% [
  "4f1f022f3ff55f5f501f8f022f2ffa1fff74cf0f1bbf7ff11fff131fbf1a2faf20ffff1f2f2f420f4f000f",
  "0f033fbf322f3f208f2f2aafafa01f2f808f8f4fff2f19df9fbb8fff88af9aaa2f2ffc6f464c7fc6cf2f26",
  "fa3f22ffaf0299bf531d3f133b3fb3ba2fa228ffff182f220a2f0f0ffffffabf622a2fa228aff22a2f22ff",
  "fffff82f0248ff2208ff8aaa2f03040f3706ff23f44f67741fa30e2f27fe1f23448f631dbff3ff0f230fff",
  "ff5e2fe3269fff142f23960f2ff40ff3063f2fae2f23248f232f6f67640f23851f3754ff230cffbbe61f23",
  "006f17426f23f55f77525f834fefafff5ff754df0351df53555f57535f93da6fab60cffff06fa342ff8f62",
  "6f23627f2f626fa36acf8be66f6760cf33c0ff0361ff3358cf8bf34f034ccf56466f67f44f46445fc646ff",
  "66fe7feff4cf4f75df575f4f46475fd7fe6fe664cffff4ef67f64fdf444f6646ff66667f6664ef46666ff6",
  "6e6f66e44f66c4ff664cffceeecfcec4ef56d77f7ff44f465cffcedfffffff7f6f54cf465ffffff44f4657",
  "7ff75ffffff4cfff5f6f76564f4f5c4f465effeef66f6f7ccfceff6f66744f66d46f46f4ff675fcfcef6ef",
  "667fffffffbf37ffdfd75fbf960fafbeff9f3e4fffffffdf579f8f160fffffffefbeaf8fff1faf364fffff",
  "ff8f170ffffeefaf362f8f166faf362faff68fcf566fff360fcf9eafaf36293ff31f3ff3fdffffdd3ff35f",
  "3ff7fffffffdbfff1ffffffb3ff31b3ff31b3ff739bfff593ff31b3fff39fff35b3ff37bfff339bff33b3f",
  "f33d3ff3993ff359fff319fffbbb3ff33f5f171fbf37ff5f575f3fb7bf3f37ff3f37g16/575f5fd75fffb7",
  "3f9fff1fff77df1f1f1f1fff1fbfbfffffffff9f373fffffff3f379f1f175ffff75fdf9fbfff5750ff120a",
  "ffaaf6ff6660fff222ff27faff2244ff1611ff5336ffa227ff931affa220ffff11ff2603ff1f10ff2212ff",
  "2a22ff2f28ff0222ff2260ffaf80ff12f0ff2209ff9bb2fff2211f13133f33f55f57555fd7533f37ffffff",
  "ff9f135g12/33fb33b3fb3b19ffff13f3f171f1f11ff1f133f33333f33319f13333f3b3f1f33955f5771ff",
  "f399df9bb31f331ffffff66ff6f44ff6401ff20ffffffefff654aff2119ff31a8ffa8f1ff31a2ff262ffff",
  "122ff20ffffff00ff6067ff6662ff2208ff22f3ff2600ff2800ff243fff2a8cffaa20ff2020f124b3f33f6",
  "6f666ffffff33fb7fa1f224c8f8a919f53109f02031fd31a2ff2208ffff22f22022f2f222f22aabfaaaabf",
  "aaf48f022fff6f600f22cf0f02c0ff2f08cfcaa28f02080f1f1a2f2ffeff6f6b1f9f3b3f3ffb1fffcfffff",
  "ff9fdf980f0f0f5fdf5b2faf2aafff382f2f0ffffff8ff0f0a3f3f6ffffff88f2f2a6f2f288fafcffffff8",
  "ffaf88df8faffffff22f3fbffffff45f4fc11f8ff67f6ffa1ffff49fff919f5f901f0f831fdf9ffffff08f",
  "ff9f2f2f820f0f80ff0f933f2faaafefa08f0faf2fffaffffff00f0fc0ff2f88cf8fa20f4f844f56f2fff2",
  "f54f46f01fc2f66f66fffffff48f02ffffffff8f8af31f93fffffff08ffff1ff26fa8f8ff88f8bf33f22f2",
  "2ff2f08f42fa2f23fffffff00f02f2ff2ff8cf8af2ff02f02ffa8ffffff46ff6c03ff2862ffefa3ff2c4af",
  "f29ffff3d0fff2877ff7fa2ff2a4efffd26ff2862fff8aaffaaf3ff2affffff0aff3a22ff2f37ff3b06ff2",
  "cffffff8effbe22ff2800f12222f22f4ff46689f8baaafaffa1f22648f8231bf53380f022f1f973ffffff2",
  "afff30af2f274f4f644f4666ff67626f6a218f0a266f66600f22a81f0260ffaf28cf9ba20ff2280ff21fff",
  "fffccf46c81fa20ffffffa1f22fc8f025fbf53f80f220b9fbf9aafa2288fff182f260a2f2f284f020a7f66",
  "2fafaaa99f13ba2fb22a2f22a80ff248ff2308cf8aaa8f8ac80f328b2f23fc4f4ecffffffaffaefa1f32cc",
  "8f02b99f539fafabfb9f939affb2a88ffff82f628a0f0fc8ff1a9e3f32affffff8cf8aaa2f32a80f22882f",
  "82ccff6289ef8aaf0fffa8cf9b9f2f23f64f47401fc7033f37fa1ff34c9f8bf99f5b100f03031f931a2fab",
  "2ccfff502f230a8f8f8fffffff3f23623f2f218f03222f33200f23821f0341ff3318dfffaf0ff3000f120f",
  "fffff44f56401fd2022f36fa3fbf44cf121ffffff00f92075fd75affbef8ffff9ffffff20f7f000f1202bf",
  "32222f32f18f126aaf33280f3f80ff9246ff32f8cfbaa20ff2088f9a822ff6f46f465f3faa03afa6ff1f33",
  "55fff31ffffff00f020f1f931ffffff08fff106f221ffffff02f46023f2222ef22f48f0f222f2a255f77d2",
  "6f226ffff228df8aa22f222f2f3a2f2f22ff4f464fffffff2f26ffff23ffaf223fffff5f0f020f1fb31fff",
  "bf2f9fff1fafba8f0f4f0f0f020fbf222fffffffcfff2fef666f0f22af0f024fff3a0fcf8abf8f8a891ff3",
  "5f3f3bf55f575ffffff73f37ff3f33f59f175f9ff3755f57fffffffb3fb7f19fff51bfb3d35f9f519f1353",
  "3f33733f337ffffff77f77731f33d11f5355ff7759df9bfb9f9bd02ff212ff2af4ff46503fa31aafaefabf",
  "22d4af0211ff57102f0213ff931b2fb2bcafffd02f22122f0ff8af8a923f223ffffff8af0f322f323fffff",
  "f02f06fffffffcefaeb22f223f2f128f2f22ff4f464f1f820f2f2fffffffffcf465fdfd71f0f02ff7fd75f",
  "2fa22fcfff1f3f33ff1f5fffffffffbfaaafafaaaf8f822f2f2a2fcff6cf2f2a6fffffffcfcaff0f02022f",
  "322a2f2af46f46409f8223af26fa1f2246af3231ff5314cf47431f931a2fa2208fff513f331a9f8f8a4f02",
  "023f62266f6660cf0a222f26220f2a808f0242ff2a0acffaa2ff2222ff12222ff2f6ff46f23fa2222fa6fa",
  "3f22768f02339f53360f06231f933a2fa2ea8fff322f33221f8f2f0f0f223fa3222fb6228ff62f2f232aaf",
  "aaa22f2a66ff22facf8fb2fffa6g144/"]

/-- Packed bitset 1 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask1 : Nat := sunMask% [
  "f1f022f2ff55f5f501f8f022f2ffa1fff448f0f13bf7ff11fff131f9f1a2faf20ffff1f2f2f020f0f000f0",
  "f033f3f322f2f208f0f2aafafa00f2f800f0f4fff2f09df9fba8fff88af9a8a2f2ffc6f464c7fc64a2f26f",
  "a3f22fcaf0219bf53193f131b3fb33a2fa228afff182f220a2f0f0ffffffa3f222a2f2228aff22a2f22fff",
  "ffff82f0248ff2208ef8aaa2f02040f3306ff23f44f67441fa3062f27fe1f23448f23159f73ff0f23075ff",
  "75e2fa3248fff142f23060f2ff40ff3063f2f262f23248f23266f67640f23851f3354ff230ccfaba60f230",
  "04f13426f23f55f57505f834aefafff5f7754cf0351df53555f57535f935a6fa360cffff06f2342ff0f426",
  "f23627f2f626f2368cf8be66f67604f23c0ff0341ff3358cf8be24f03444f56466f66f44f46445fc6466f6",
  "6fe5f66f4cf4655df575f4f46475fd7fe6fe664cffff46f66f64f4f444f46467f66666f6664cf46666f666",
  "66f66e44f4644ff664ccfceeecfcec44f56577f77f44f465cdfcedffffffe5f6654cf465ffffff44f46575",
  "fd75ffffff4cfff5f6f66564f4f544f465effeef66f667ccfcef66f66744f66d44f46f4ff665ccfcef66f6",
  "67fffffffbf37ffdf575f9f960fafbeff9f364fffffff9f571f8f160fffffffafbeaf8fff1faf360ffffff",
  "f8f160ffffeefaf362f8f162faf362f8f368fcf564fff360fcf9eafaf36293ff31b3ff3fdffffd93ff31b3",
  "ff7fffffffdbff31ffffff93ff31b3ff31b3ff339bfff193ff31b3fff193ff31b3ff33b3ff339bff33b3ff",
  "3393ff3993ff359fff319fffbbb3ff31f1f171f3f37ff5f575f3fb73f3f37ff3f377g13/5f575f5fd75f3f",
  "b73f9fff1f7f775f1f1f1f1ff71fbfbfbfffffff9f173fffffff1f379f1f175fff371fdf9fbf5f5750ff12",
  "0affaaf6ff6660fff202ff26faff2244ff0211ff5312ff2223ff931affa220ffff10ff2203ff1f10ff0202",
  "ff2222ff2f20ff0222ff2220ff2f80ff02f0ff2209ff9bb2fff2011f13133f33f55f57555fd7533f37ffff",
  "fff59f131g12/33fb33b3fb3319ffff13f33131f1f11ff13133f33333f33319f13333f333f1f33955f5751",
  "ff3319df9bb31f131ffffff66ff6f44ff6401ff20ffffffe5ff6448ff2119ff3188ffa831ff31a2ff220ff",
  "ff102ff20ffffff00ff2067ff6622ff2208ff22f2ff2200ff2800ff242fff228cffaa20ff2000f12033f33",
  "f66f666ffffff33f37fa1f224c8f8a919f53100f02031f931a2fa2208ffff02f22022f2f222f222abfaaaa",
  "afaaf08f02266f6f600f228f0f0240ff2f08cf8aa20f02080f1f0a2f2ffe6f6f691f9f1b3f3ffa1fff4fff",
  "fff99fdf980f0f0f5fdf5a2faf2aafff382f2f0ffffff8ff0f0a3f2f2ffffff88f0f2a2f2f288faf8fffff",
  "f8ff2f08cf8faffffff22f3faffffff44f4fc01f8ff66f6ffa1ffff48fff919f5f900f0f831f9f9ffffff0",
  "8fff9f2f2f820f0f80ff0f823f2faaafafa08f0faf2fffaffffff00f0fc0ff2f88cf8fa20f0f844f56f2ff",
  "f2f44f46f01f82f66f66fffffff48f02ffffffff8f8af31f93fffffff08ffff0ff22fa8f8ff88f8af23f22",
  "f22ff2f08f02f22f22fffffff00f02f0ff2ff8cf8af2ff02f02ff28ffffff46ff6c03ff2822ff6fa3ff2c4",
  "aff29fbff390fff2877ff7da2ff2a4efffd02ff2822fff8aaffaaf3ff2affffff0aff2a22ff2f33ff3b02f",
  "f2cffffff8effaa22ff2800f12222f22f4ff46689f8aaaafaefa1f22648f02319f53300f02231f933fffff",
  "f2afff302f2f264f4f644f46667f66622f22208f02266f66600f22a00f0260ff2f28cf8aa20ff2280ff20f",
  "fffffc4f46481f820ffffffa1f22fc8f02199f53f80f020b9f9b9a2fa2288fff182f220a2f2f280f020a3f",
  "222aafaaa99f133a2f222a2f22a80ff248ff2208cf8aaa8f8a880f128a2f22fc4f46cffffffaafaefa1f22",
  "cc8f02999f539aafaafb1f939affa2a88ffff82f228a0f0f88ff028a3f22affffff88f8aaa2f22a80f2288",
  "0f02c8ff2288cf8aaa0fff888f9b8f2f23f44f47401f83033f37fa1ff34c8f8bf19f53100f03031f931a2f",
  "a324cfff502f230a8f8f8fffffff3f23222f2f208f03222f23200f23800f0341ff3318cffbaf0ff3000f12",
  "0ffffff44f56401f92022f36fa1f3f448f121ffffff00f12075fd75aafbaf8ffff9ffffff20f1f000f1202",
  "3f32222f32f08f12222f32200f3f80ff1240ff32f8cf9aa20ff2088f9a822ff2f44f464f1f82022f26fb1f",
  "33559ff31ffffff00f02031f931ffffff08fff102f220ffffff00f02023f22222f22f08f0f222f22255f77",
  "d22f226ffff208cf8aa22f222f2f322f2f22ff4f464fffffff2f26ffff22ffaf223fdf575f0f020f1f931f",
  "ffaf2f8fff1fafaa8f0f0f0f0f020f3f222fffffff8fff2f6f666f0f228f0f024fff220fcf8aaf8f8a811f",
  "f3533f33f55f575ffffff33f37fb1f33f59f135f9f53555f57fffffffb3fb3719fff513f33531f1f511f13",
  "533f33733f337ffffff77f77711f33d11f1355ff7759df9bfb9f9bd02ff212ff22f46f46503f821aafaefa",
  "3f2254af0211bf53102f02133f931a2fa238afff902f22122f0ff8af8a923f223ffffff0af0f322f223fff",
  "fff02f02fffffff8ef8ab22f223f0f120f2f22ff4f464f1f820f2f26ffffffffcf465f9f531f0f02ff5fd7",
  "5f2fa22f8fff1f3f33ff1f1fffffffffbfaaafafaaaf8f022f2f222f4f66cf2f226fffffffcf8aff0f0202",
  "2f32222f22f44f46401f82022f26fa1f2246af22319f53144f46431f931a2fa2208fff113f331a8f8f800f",
  "02023f22266f66608f02222f22200f22800f0240ff2208cffaa2ff2222ff12222ff2f6ff46f23fa2222f26",
  "fa1f22668f02339f53320f02231f933a2fa2228fff322f22220f0f2f0f0f223f22222f22228ff22f2f222a",
  "8faaa22f2262ff22facf8fa2fff22g144/"]

/-- Packed bitset 2 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask2 : Nat := sunMask% [
  "4f1f022f3ff55f5f501f8f022f2ffa1fff74cf0f13bf7ff11fff131fbf1a2faf20ffff1f2f2f420f4f000f",
  "0f033f3f322f3f208f2f2aafafa01f2f800f8f4fff2f19df9fbb8fff88af9aaa2f2ffc6f464c7fc6cf2f26",
  "fa3f22ffaf0299bf531d3f133b3fb3ba2fa228ffff182f220a2f0f0ffffffa3f622a2f2228aff22a2f22ff",
  "fffff82f0248ff2208ff8aaa2f03040f3706ff23f44f67741fa3062f27fe1f23448f6315bff3ff0f230fff",
  "ff5e2fe3269fff142f23960f2ff40ff3063f2fa62f23248f232f6f67640f23851f3754ff230cffbbe61f23",
  "006f17426f23f55f77525f834fefafff5f7754df0351df53555f57535f93da6fab60cffff06f2342ff0f62",
  "6f23627f2f626f236acf8be66f67604f33c0ff0361ff3358cf8bf34f03444f56466f67f44f46445fc646ff",
  "66fe7f6ff4cf4f75df575f4f46475fd7fe6fe664cffff46f67f64f5f444f66467f66667f6664ef46666ff6",
  "666f66e44f66c4ff664cffceeecfcec46f56d77f7ff44f465cffcedfffffff7f6f54cf465ffffff44f4657",
  "7ff75ffffff4cfff5f6f76564f4f544f465effeef66f6f7ccfceff6f66744f66d46f46f4ff675fcfcef66f",
  "667fffffffbf37ffdf575fbf960fafbeff9f3e4fffffffdf579f8f160fffffffefbeaf8fff1faf364fffff",
  "ff8f170ffffeefaf362f8f166faf362faff68fcf566fff360fcf9eafaf36293ff31f3ff3fdffffdd3ff35f",
  "3ff7fffffffdbfff1ffffffb3ff31b3ff31b3ff739bfff593ff31b3fff39fff35b3ff37bfff339bff33b3f",
  "f33d3ff3993ff359fff319fffbbb3ff33f5f171f3f37ff5f575f3fb7bf3f37ff3f37g16/575f5fd75f7fb7",
  "3f9fff1f7f77df1f1f1f1fff1fbfbfffffffff9f373fffffff3f379f1f175ffff75fdf9fbfff5750ff120a",
  "ffaaf6ff6660fff222ff27faff2244ff1611ff5336ff2227ff931affa220ffff11ff2603ff1f10ff2212ff",
  "2a22ff2f20ff0222ff2260ffaf80ff12f0ff2209ff9bb2fff2211f13133f33f55f57555fd7533f37ffffff",
  "ff9f135g12/33fb33b3fb3b19ffff13f3f171f1f11ff1f133f33333f33319f13333f3b3f1f33955f5771ff",
  "f399df9bb31f331ffffff66ff6f44ff6401ff20ffffffefff654aff2119ff31a8ffa8f1ff31a2ff262ffff",
  "122ff20ffffff00ff6067ff6662ff2208ff22f3ff2600ff2800ff243fff2a8cffaa20ff2020f12433f33f6",
  "6f666ffffff33f37fa1f224c8f8a919f53101f02031fd31a2ff2208ffff22f22022f2f222f22aabfaaaabf",
  "aaf48f022fff6f600f22cf0f02c0ff2f08cfcaa20f02080f1f1a2f2ffeff6f6b1f9f3b3f3ffb1fffcfffff",
  "ff9fdf980f0f0f5fdf5b2faf2aafff382f2f0ffffff8ff0f0a3f3f6ffffff88f2f2a6f2f288fafcffffff8",
  "ffaf88df8faffffff22f3fbffffff45f4fc11f8ff67f6ffa1ffff49fff919f5f901f0f831fdf9ffffff08f",
  "ff9f2f2f820f0f80ff0f933f2faaafefa08f0faf2fffaffffff00f0fc0ff2f88cf8fa20f4f844f56f2fff2",
  "f54f46f01fc2f66f66fffffff48f02ffffffff8f8af31f93fffffff08ffff1ff26fa8f8ff88f8bf33f22f2",
  "2ff2f08f42f22f23fffffff00f02f2ff2ff8cf8af2ff02f02ffa8ffffff46ff6c03ff2862ffefa3ff2c4af",
  "f29ffff3d0fff2877ff7fa2ff2a4efffd26ff2862fff8aaffaaf3ff2affffff0aff3a22ff2f37ff3b06ff2",
  "cffffff8effbe22ff2800f12222f22f4ff46689f8baaafaffa1f22648f0231bf53300f022f1f973ffffff2",
  "afff302f2f274f4f644f46667f67626f6a218f0a266f66600f22a01f0260ffaf28cf9ba20ff2280ff21fff",
  "fffc4f46c81fa20ffffffa1f22fc8f025fbf53f80f220b9fbf9a2fa2288fff182f260a2f2f284f020a7f66",
  "2fafaaa99f13ba2f322a2f22a80ff248ff2308cf8aaa8f8ac80f328b2f23fc4f4ecffffffaffaefa1f32cc",
  "8f02b99f539fafabfb1f939affb2a88ffff82f628a0f0fc8ff1a9e3f32affffff8cf8aaa2f32a80f22882f",
  "82ccff6289ef8aaf0fffa8cf9b9f2f23f64f47401fc7033f37fa1ff34c9f8bf19f5b100f03031f931a2fab",
  "24cfff502f230a8f8f8fffffff3f23623f2f218f03222f33200f23821f0341ff3318dfffaf0ff3000f120f",
  "fffff44f56401fd2022f36fa3f3f44cf121ffffff00f12075fd75affbef8ffff9ffffff20f7f000f12023f",
  "32222f32f18f12622f33200f3f80ff9246ff32f8cfbaa20ff2088f9a822ff6f46f465f3faa032f26ff1f33",
  "55fff31ffffff00f020f1f931ffffff08fff106f221ffffff02f46023f22226f22f48f0f222f2a255f77d2",
  "6f226ffff228df8aa22f222f2f3a2f2f22ff4f464fffffff2f26ffff23ffaf223fffff5f0f020f1fb31fff",
  "bf2f9fff1fafba8f0f4f0f0f020f3f222fffffffcfff2f6f666f0f22af0f024fff3a0fcf8abf8f8a811ff3",
  "5f3f3bf55f575ffffff73f37ff3f33f59f175f9ff3755f57fffffffb3fb7f19fff513f33d35f1f511f1353",
  "3f33733f337ffffff77f77731f33d11f5355ff7759df9bfb9f9bd02ff212ff2af47f46503fa31aafaefa3f",
  "22d4af0211ff57102f0213ff931b2fb2bcafffd02f22122f0ff8af8a923f223ffffff0af0f322f323fffff",
  "f02f06fffffffcefaeb22f223f2f128f2f22ff4f464f1f820f2f2fffffffffcf465fdf571f0f02ff7fd75f",
  "2fa22fcfff1f3f33ff1f5fffffffffbfaaafafaaaf8f022f2f2a2f4ff6cf2f2a6fffffffcfcaff0f02022f",
  "32222f2af46f46401f82232f26fa1f2246af3231ff53144f47431f931a2fa2208fff513f331a9f8f824f02",
  "023f62266f6660cf0a222f26220f2a800f0242ff2a0acffaa2ff2222ff12222ff2f6ff46f23fa2222f26fa",
  "3f22768f02339f53360f06231f933a2fa2e28fff322f33221f0f2f0f0f223f23222f36228ff62f2f232aaf",
  "aaa22f2a66ff22facf8fb2fffa6g144/"]

/-- Packed bitset 3 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask3 : Nat := sunMask% [
  "55f3ffffffff55f5f5fffffff3f3ffffffff5ff3f5fbf7fffffff57ffffff3fbf7dffffdf7fffff9ffff51",
  "fdf577fbf7f3f3f7d9f3f7fbfbffd5ffff59f9f5fffff7ddg10/cefdffe6f6ffc6fffff7fefff7f7g11/5f",
  "ddffff5dff5fffffffff6fef6cffff5ffffffeefcfdg11/7e6fef6dffff7g12/c6fff4fff6ffdffcfffffd",
  "ffc8ffffefffffccfffffdffffeeg11/bffffdbg16/eaffffe9fffffeffffe8fffff8fffffbffffeg12/ef",
  "fffecffffdg23/46f3ffa6f3ff5ff7f5fdfef6g11/d5df7f51dg10/3ffffdaffafe0cffffeefeffafffffe",
  "6f6f63ff3f7b6fafebdfbffe6f6ff8cfbffffffff3ff3f7fdfbfffffbffccffffeff6g11/ef6eff6ffeffe",
  "ffddf7ffdff7g14/e6fef6eefffffef6ffecg15/7e7fff6fffffff6fff7f7f7ffd4fefffff7f7dffeg169/",
  "dfffff5fag35/efffafafff3g17/cfffffffafff6fffff7fag11/efff6fffff7feg298/cff9fffffaff6ff",
  "ef6fffff6bfffffaffefe5ff3f19ffffb6ffaf27ffff5ffffff0ffff57ff7ffbff9ffdffff57ffff7aff2f",
  "f9ff1f36ff2f76ffbff0ff9ffaffafebffbff3fffffd1fffff7ffffd5f5f7f5fdf7g13/9f1f7g12/bffff3",
  "b3fbfb99fffff7f7fff9f9fbdffdf7f3fff3fbf3fffdf1f7f7f7f7f3f3ffdffdf7ffffff9df9ffbg11/67f",
  "fff45fff5f5g16/dbfff959fff5affff8ffffffe3ffff2ffff17g11/63fff677fff7effff799fff3f3fff7",
  "05ffff41fff6fffffe9dg10/72f3ffb3f3ff7ff6f6ffffffb7fbfffffefcf9fbf959fff11ff2f0fffff1b6",
  "ffff1bffff76f6ffbafafbf2f6febffbg20/12f3fff0fafdffffff9dffff3fffffeefbffbbfbffeffeffff",
  "ffffbffbfffffffcfffffff9fff99ffbf9fffffdbafafabbfffbg12/dffffcbbfbffffffff99fbffeefeff",
  "cffbffffffffeffefe9g155/ccfdffffffff54f5fff5fcff66f6ffffffff59f1g11/8ff3g11/08ffff7ff6",
  "ffa8f8ffc8feff33f7ffaaffff99f5ffa2f2ffffffff00f8ff2ff2ff9df9fffffbff42g10/4ffffcf7fffc",
  "66ffffefffff5ffff9fffffd0ffff8g12/4efffd66ffffeafff9ebfffef3g10/9bfffbffffff37ffff06ff",
  "fcffffff9fffff7fffff7g11/5ffff7ffffffbg23/bffff3g12/3ffff77g17/7fffffbfffff9ffffb7ffff",
  "7ffffff9fffff3ffff79fffff3ffffff4g11/cfffef5fef6fffffffffafffdf5f7fff5fffff6f6g13/dfff",
  "3f7fefffefafff4f4f6fffff3fefafefdf3fbfffbf3f6f7fffdfffefff2f6fcf8ffffffffd4f7ffb2ffffd",
  "4f4g20/dff1ffd9fffffffaffbfffffbffbff99fffffff6ffb9f8fffff5fffbg10/9df9ffbfffff91f3ffb",
  "af8ffffffff9ef8ffffffffeffffffffaffeffefffffeffbffbffaffffffff9fffffdfffff9ffbfffffaff",
  "bffefffffeffeffaffag11/bffaffafffff9ffaffbffbffbffeffaffffffffbg11/ccf1ffffffff44f5f4f",
  "7fdf422f3ffaffbfc7ff3f3ffffff1ff9ff7ffff5g18/a8fffff0f5ffffffffa3f3ffbbf3f7bffbfbf8f3f",
  "f0ff9f46ff3ffffffff3g18/7f5fffffefffafffffffbg17/1g15/8fffff6f6fffffffff2f4fff3fbfffff",
  "ffff9f1fff2f2fff5f7fff6fag11/8g11/3fffff3fff5f5f5fffffffff3g11/3f3fffffffff1f1fffff1ff",
  "fbf7f9fff1fffffff9fdf9f9fdfdfff3f3fffffffdfff3fff7f7f1f3fff1f9fdfff3f7fdfbfffff9ffdbff",
  "fffff3ffdff5f5fffffffff3ffffffffdff5f5g18/bbffffdbfffdffffffbff9fddbf5f5bffbffbbf3g13/",
  "7fbffff9bfdfdfff7f79ffdffbff9fff3ffff7ff3ff5ff5f5f7fff5fffbfffffbfd5ff1f15ff5ffffffff7",
  "ffff5fbfffbdffffdfffffffffdfffffdfd73fff3fffffffbf9f3f3f7f3ffffff73f9ffffffffdffbff7ff",
  "bfffaf3fff2f2fff6fef4f5fffff2f2fffffffffdf7fdfffffffff6fffffffffafefafefff1f7f7fff9g23",
  "/bfff3f6f2f3fcfffff2faf6fffffffefefffffbff62ffffa2ffff56g10/bbffffbfffff7bffff1fffff6f",
  "ffff3fffffa2ffff09g10/e9ffffe4fffff3ffffe6ffff9dfffff2ffff6fffff08ffff6ffffffcffff3g11",
  "/77ffff7ffffff7fff676g10/7dfff77ffff77fffff7ffff7f6fffefcffff77fffffdg11/7g17/7g10/76f",
  "ff7fffffffcffff7g149/"]

/-- Packed bitset 4 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask4 : Nat := sunMask% [
  "55f3ffffffff55f5f5fffffff3f3ffffffff5ff3f5fbf7fffffff57ffff7f3fbf7dffffdf7f7fff9ffff51",
  "f5f577fbf7f3f3f7d9f3f7fbfbff55ffff59f9f5fff7f7ddg10/cefdffe6f6ffc6fffff7fefff7f7g11/5f",
  "ddffff5dff5fffffffff6fef6cffff5f7ffffeefcfdfffffffff7f7e6fef6dffff7g12/c6fff4fff6ffdff",
  "cfffffdffc8ffffefffffccfffffdffffeeg11/bffffdbg16/eaffffe9fffffeffffe8fffff8fffffbffff",
  "eg12/effffecffffdg23/46f3ff26f3ff5ff7f5f5fef6g11/d5df7f51df7ffffffff3ffffdaffaf60cffff",
  "eefeffafffff66f6f63ff3f7b6faf6bdfbff66f6f78cfbffffffff3ff3f7fdfbfffffbffccffffeff6g11/",
  "ef6eff6ffeffeffddf7ffdff7g14/e6fef6eefffffef6ffecg13/7f7e7fff6fffffff6fff7f7f7ffd4feff",
  "fff7f7dffeg169/5fffff5fag35/efffafafff3g17/4fffffffafff6fffff7fag11/efff6fffff7feg298/",
  "cff9fffffaff6ff6f6fffff6bfffffaffefe5ff3f19ffffb6ffaf27ffff5ffffff0ffff57ff7ffbff9ff5f",
  "fff57ffff7aff2ff9ff1f32ff2f72ffbff0ff9ffaffafebffbff3fffffd1fffff7ffffd5f5f7f5fdf7g13/",
  "9f1f7g12/bffff3b3fbfb99fffff7f7fff9f9fbdff5f7f3fff3f3f3fffdf1f7f7f7f7f3f3ffdffdf7bffff",
  "f9df9ffbg11/67ffff45fff5f5g16/dbfff919fff5affff8ffffffa3ffff2ffff177g10/63fff677fff7ef",
  "fff799fff3f3fff705ffff01fff6fffffe9dg10/72f3ffb3f3ff7ff6f6ffffff33fbfffffefcf9fbf919ff",
  "f11ff2f0fffff1b6ffff1bffff76f6ffbafafb72f6febffbg20/12f3fff0fafdffffff9dffff3fffffeafb",
  "ffbbfbffeffeffffffffbbfbfffffffcfffffff9fff99ffbf9fffffdbafafabbfffbg12/dffffcbbfbffff",
  "ffff99fbffeefeff8ffbffffffffaffefe9g155/ccfdffffffff54f5fff5fcff66f6ffffffff59f1g11/8f",
  "f3g11/08ffff7ff6ffa8f8ffc8feff33f7ffa2ffff99f5ffa2f2ffffffff00f8ff2ff2ff9df9fffffbff42",
  "g10/4ffffcf7fffc62ffffefffff5ffff9fffffd0ffff8g12/4efffd66ffffeafff9ebfffef3g10/9bfffb",
  "ffffff37ffff06fffcffffff9fffff7fffff7g11/5ffff7ffffffbg23/bffff3g12/3ffff77g17/7ffff7b",
  "ffff79ffff37ffff7ffffff9ffff73ffff79fffff3ffffff4g11/cfffef5fef6fffffffffafffdf5f7fff5",
  "fffff6f6g13/dfff3f7f6fffefafff4f4f6fff7f3fefafefdf3fbfffbf3f6f7fffdfffefff2f6fcf8fffff",
  "fffd4f7ffb2ffffd4f4g20/dff1ff99fffffffaffbfffffbffbff99fffffff6ffb9f8fffff5fffbg10/9df",
  "9ffbfffff91f3ffb2f8ffffffff9ef8ffffffffeffffffffaffeffefffffeffbffbffaffffffff9fffffdf",
  "ffff9ffbfffffaffbffefffffeffeffaffag11/bffaffafffff9ffaffbffbffbffaffaffffffffbg11/40f",
  "1ffffffff44f5f4f7fdf422f3ffaffbfc7ff3f3ffffff1ff9ff7ffff5g18/a8fffff0f5ffffffffa3f3ffb",
  "bf3f7bffbfbf0f3ff0ff9f46ff3ffffffff3g18/7f5fffffefffafffffffbg17/1g15/8fffff6f6fffffff",
  "ff2f4fff3f3fffffffff9f1fff2f2fff5f7fff6fag11/8fffffffff3f3fffff3fff5f5f5fffffffff3g11/",
  "3f3fffffffff1f1fffff1fffbf7f9fff1fffffff9fdf9f9fdfdfff3f3fffffffdfff3fff7f7f1f3fff1f9f",
  "5fff3f7fdfbfffff9ffdbfffffff3ffdff5f5fffffffbf3ffffffffdff5f5g18/bbffff9bfffdffffffbff",
  "9fddbf5f5bffbffbbf3g13/7fbffff9bfdfdfff7f79ffdffbff9fff3ffff7ff3ff5ff5f5f7fff5fbfbffff",
  "fbfd5ff1f15ff5ffffffff7ffff5f3fffbdffffdfffffffffdfffffdfd73fff3fffffffbf1f373f7f3ffff",
  "ff73f9ffffffffdffbff7ffbfff2f3fff2f2fff6f6f4f5fffff2f2fffffffffdf7f5fffffffff6ffffffff",
  "fafefafefff1f7f7fff9g23/bfff3f6f2f3fcfffff2faf6fffffffefefffffbff62ffffa2ffff56g10/bbf",
  "fffbfffff7bffff1fffff6fffff3fffffa2ffff09g10/a9ffffe4ffff33ffffe6ffff9dfffff2ffff6ffff",
  "f08ffff6ffffffcffff3fffff7fffff77ffff7ffffff7fff676g10/7dfff77ffff77fffff7ffff7f6fffef",
  "cfff777fffffdg10/77g15/7f7g10/76fff7fffffffcffff7g149/"]

/-- Packed bitset 5 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask5 : Nat := sunMask% [
  "77fbffffffff77fff7fffffff7g10/7ffff7fbg10/7ffffff3fff7g24/77fbf7fffffffbfffffbfbfff7g1",
  "5/7g59/7g17/7g35/eg23/6g18/ebffffeg18/eg17/bg41/efffffbffffeg12/effffeg29/eeffffeefbff",
  "fffff7fffeg19/7bg17/affag23/effbffbf7fefafebffffffffeg14/bffbg14/eg20/efeeg35/effff7g2",
  "9/7effff6g11/7fffffffffeg187/7feg35/efffbg31/bfff6fffffffag11/efff6fffff7g300/effbffff",
  "faff6ffff7fffff6bfffffaffffeg11/b7ffaf27ffff7g30/7ffff7affaffffffff6ffaf76ffffffffbg14",
  "/3ffffffbfffff7fffff7fff7f7fff7g17/7g18/b7fbfbg15/bfffffffff3fff3fbfbfffffffff7fff7f3f",
  "ffffffff7g12/bg12/7fffffffff7f7g23/bfffffffffafffffff3g23/bfffffffff7fffff7fbfffbfbfff",
  "ff7fffffffff6g19/affffbbfffffffffeffffffbg10/eg12/bg10/bbeg16/befffffaffffbg23/beg22/b",
  "fffffeeg10/eg11/bg10/efffffffbfffbg42/bg11/bbg10/eg173/eeg10/76fffffffeffeeg10/7g14/af",
  "f7g23/eefbfffafefff3ffffeag10/e2fafffffffff6fbff7g14/bg170/bg28/bg42/bg29/bg11/bffffff",
  "7g21/7g17/7g11/7g41/3g11/bfffff3f7g13/bf7g13/6ffffbbfffff6feg35/affbfffffbffbg17/bffff",
  "fffffbg10/bfffffbffffff7fffffeg31/afffffefffffeg59/bg11/bg29/ag23/bffffffff7ffffff7fff",
  "777ffffbffbff7ffff7ffffff3ffbg26/bffffffbg11/3fbffbfffffbffbfbfbfffffffff7fffbffffffff",
  "3g26/efffefffffffbg51/afffffffbfffffffffbfffff6fafff7fffff6fbg61/7g17/3fffff7g19/bffff",
  "fffff3g11/bfffff7f3g29/bg39/7g18/bbg23/bg11/bg15/7fbg22/bffffff3ffff7ffbff7ffff7f7fff7",
  "g12/7ffff7g12/7ffff7fbfffbg25/3fff3fffffffbfffbf3fff3fffffff7fbg14/7ffbfffafbfffafbfff",
  "ffff6f7fffff6g83/7fbfbfffffff6faf6g15/bff62ffffb6ffff7g23/7fffff3fffff6fffff3fffffa2g1",
  "6/effffffefffff7g17/affffeffffffeffff6g40/eg264/"]

/-- Packed bitset 6 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask6 : Nat := sunMask% [
  "g153/7g17/7g11/dfdg29/5g11/dg23/7g17/7g19/ag22/eeg11/bfffffbg23/bg46/eg36/eg28/ddfffd7",
  "g20/efefcg19/6f6fffffffefefeg12/dg11/7ff7g15/cfffffffeg13/eeff6ffffffffddfffffff7g15/e",
  "fef6feg11/cg21/6g15/7ffdcfeg189/ag35/efffefefff7g17/dg17/7g13/efff6g309/bfffffag13/6bf",
  "ffffag17/6ffff6g17/77ffffffffbfffffff7ffffffbff2ffbg11/6g11/affaffffffff7ffffff9g17/df",
  "df7g13/9f9g14/bfffffbbfffbf9g11/dfbfbdffdf7fffffffbf3g17/3ffdffff7g24/eg34/b7ffff7afff",
  "f8ffffffeg10/3g29/7bffff3ffffff0fffff4ffff6g19/eg33/dfffffdffffffdffffcfffffffeg17/eff",
  "fffffffeg24/dffffffeg311/cg19/dg15/9fdg27/8ffff7ffffffcfbffcdg19/7g14/eefeff7ff3g182/b",
  "g28/bg42/bfffffbffffbg12/bg24/dg17/dfff7fffffffffbfffdfdg13/7g17/bg15/7f7fffffffffbfff",
  "ff7fbfffffffff7g11/7g15/cf7ffbag46/bfffffbffbfffdg19/5g14/bffdg14/beg52/ag29/eg53/bg30",
  "/efdg19/efbfffffffffcg12/dg38/dfffffffffbfbg17/bfffffffcfffbg303/bfffffff3g17/7g11/dfd",
  "g18/bbfffffbfffdfffffffffbffdff5f5ffffffbff3g20/bg20/dfffbffff7ff3g13/5fffffffffbfddff",
  "dfdfff7g15/bfffbfffffdg15/dfdg30/7ffdg14/7ffffffaf3fffaf2fffffffffdfffffaf6fffffffffdf",
  "ffdg19/efeg15/dg41/efef6g24/aag22/bffffffbffff3fffff6fffffbfffffaafffff9g11/dffffeg29/",
  "effffffcffff7g11/7g28/eg41/eg222/"]

/-- Packed bitset 7 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask7 : Nat := sunMask% [
  "g147/dg44/dg16/edffffdfffffffffdfdg17/eg23/6fffffffffdfffffdfffbg23/eg17/bg35/bg29/eg4",
  "1/6g11/dfff6g11/dg23/dfffffeg21/ef6fffff7f6fefefffffff6feffdg16/7fdg10/cg22/eeg35/efff",
  "f6eg34/6g11/7ffffffdffeg11/eg175/7fag35/efffefeg21/cg35/7fffff7feg298/cff9fffffag13/6b",
  "fffffaffeffffffffbfffff7ffff2fffff5ffffff0ffffdg17/57ffff7bffaffffffffeffaf76fffff0ffd",
  "g14/3fffffd5g17/5fff7g30/bffff3f7fbfbb9g11/9f9fffffdfff3fff3fbfbfffffffff7fff7fffbffdf",
  "fdf7fffffffdf9ffbg12/7g11/5g33/8fffffff7fffffffffbg17/7f7fff7fffff7fffffbf7g15/6g19/af",
  "bffbbfbg14/bffffffffefcg11/b9ffff8fffff9feg17/efffffffefefffbg20/9ffbg15/dffffbg293/cc",
  "g52/7g11/ddg11/cfffffdffff77g16/e6feffffffff5dg11/dg10/42g17/7fffc77ffffeg17/0ffff8g12",
  "/4efffdfffffffafffdfffffef3g10/bffffbffffff3fffff37g16/7g29/bg28/bg12/bg29/bfffffbffff",
  "bg12/9g17/bffffff5g17/7fff7g29/7g17/bg13/dfdf7fffffbg11/bfffff3fffffffdfffffffff7fdf9f",
  "fffffffd4ffffb3g46/bffffffffbff99g11/dfdfffffdfffbg10/bfffffbg11/beg13/9g152/dg32/bg14",
  "/dg30/bg17/bfbg11/bfffffbg11/bg302/dbfffffffbg51/bffffdbfffdg24/bffbg13/7ffffffbg10/7f",
  "ffdffbff9fff3ffff7ffbfffffffff7fff5g11/dg18/7ffff5fbfffbdffffdfffffffffdfffffdfd73fff3",
  "g11/bf3fff3ffffff77fdg11/bff7ffbfffefbfff6fefffffffff5fffff3g53/9g31/afbfffffff7fff7ff",
  "fffffffefffffbff62ffffb2g22/bg11/3fffff6fffff3fffffe2ffff09g11/9g11/3fffff6ffffbffffff",
  "2ffff6fffff0cg11/cg33/eg41/efdg11/dg53/dg154/"]

/-- Packed bitset 8 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask8 : Nat := sunMask% [
  "7ffbg32/7ffffffbg10/7g10/7g37/bg19/bg121/7g23/7g19/bffffefffffeg11/eg12/bfffffbg34/eg1",
  "7/eg17/eg35/eefffffffff7fffeg19/7bg11/bfffffaffeg14/affffffffef7ffffffbefefebg23/bg23/",
  "effeg11/ef6effeg35/ef7g30/effff6g247/eg35/afffeg19/efff6g309/bfffffaff6ffff7fffff6bfff",
  "ffafffff7g11/6ffff67ffff7g18/bffbfffffff7ffffffaffbffbg11/6g11/affbffffffff7ffffffbg15",
  "/7fffff7g13/bfbf7g12/bffff3fbg19/bfffffff7fffffffbfbg15/bfffffffff7g24/efffff6g24/bfff",
  "b7bffffaffffaffffffebg40/bbg16/6g84/eg17/efffffffffeg57/bg11/eg27/bg19/ag39/bg197/efff",
  "ffffeffeffefffffffffbg40/effbg14/ebg22/eefaffeffbg182/bg28/bg42/bg23/bg36/efffefffef6g",
  "17/7g11/6g61/efffffffffefffbg20/bafffffefeg27/bg10/bfffffbffbg38/bg17/befag29/effeffef",
  "ffffeffbfffffag23/bfffffeg17/affbg32/bffffffffbg33/efffeg15/bfefffbfbg37/eg19/bfffbg11",
  "/afffffffffefffbg117/bg185/bfffffffbg31/7g18/bbg27/7fffffffbg17/bffffbg29/7ffbff7ffff7",
  "fffff7g12/7ffff77g11/7ffff7fbfffbg54/7g17/7ffffffbfbfffafbfffefff6fffffffffeg33/afefbg",
  "55/efaf6g24/aeg16/bfffffbfffff7fffff3fffff6fffff3fffffaeg16/eg35/effffffeffff6g40/eg26",
  "4/"]

/-- Packed bitset 9 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask9 : Nat := sunMask% [
  "g153/7g12/7ffff77g10/dfdffff7g24/5g11/dg17/7ffff77g17/7g19/3fb7ffff2bffffffff7ffffebg1",
  "1/bffbfffff7fffffbffffffff3ff3ffbg13/bffffff7ffffffff3f63ffff23g10/efffbg19/bfffffffff",
  "7g23/7g10/7ff7f75ffff5fffffff7fef6fffffff7feg20/7ffef6g12/5ff77cffffff7ff777fdffff75fd",
  "ffffff6ffffeg12/6ffffe6ffffffffdfffffff77g14/7fe6g10/7fffdfffff7f66ffffffff7f67g16/66f",
  "f5feg15/dg169/d64fbffeg16/77fffffeg10/beefbfff5fff77g12/dg15/366g10/7cfffdfffffbeg595/",
  "6g12/dff74g18/7fff73afffe8fdffffffff7ffffff3g24/7fff77fffff3ffffff1fff686dfff4ffff6fbf",
  "fffffbfffff7ff7ff7g16/77ff7ffffeffdffcfd7ff77f5ffffcfffffff7ff7eg18/77fe7eg16/7fffffff",
  "5ff77df7fcffffffffdfffff7g168/5fdff6ff6fffffffff9fffb3ff7ff2ffffabffffbfffffffbfffbg11",
  "/beg20/4fag12/61fffefffeffbdffff31fdfffffdeg16/d7g14/bfcag11/efffffbffffffffbffffffffe",
  "ffffbffdffdffffffff3ffffffff6g14/a3feff2ff2ff9g12/3ffag19/67ffffa3ffefefffabffff7f2fff",
  "aaffffffb3ff3bfffffff7ff6g29/3ag10/3b37g14/bf7ffffff5ff3f37ffbg13/bffffff7f7f7ffffff3f",
  "ff3fffffb3g17/7fff7fffdfffff5f7f7ffffff37fff3fff1bg13/bffdfffffff79dffbf35fffff7ff2g14",
  "/5fffeffffffe7f6efcdf8affff73f8fffeabfffffbffb3bfffffbffff6g10/66g10/abafff13bffffffff",
  "f67ecdfffeeff67ffdffbfbdfffff5fffff7f3g20/eff3fffffbg23/bfbfdfffff7f7ffffffffcff5g17/8",
  "fag12/e3ffffeff6ffdg15/bg25/abffbeefffffbfffbfffffbefbffbbbfffbag17/bg12/bbfffbg12/bff",
  "ffabbg10/bg14/deg19/ebffeffffffeg12/dfffefffffffeffbeffffff9g11/9fffdeffffffffbfbbffff",
  "bfeffffffdffff9cffdfceffbbfffffbg296/9ffbffbf3bg16/77ffffffff9f9fdffff37g19/bfffdffff7",
  "ffdfbfffdf57ffffffffbf3g21/bfff7fffffffdfffff9f9ffffff2f6ff3ag11/75effeeffff3bfcffcad7",
  "ff7f76fffa1g11/bfffffdfffffffffbfffffcedg30/4ffcffffffffdfffff7ffffffffbfff3f2g15/3f6f",
  "ffffffffdfffdg19/7fff7fffffffff7fffdg25/ag13/ef3feg15/1g152/7ff7g28/edffffffff77ffffff",
  "fdffffe7fffefffff7f7ff7ffffffff7fff6g16/77g12/effffeffff7g157/"]

/-- Packed bitset 10 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask10 : Nat := sunMask% [
  "g153/7g17/7g11/dfdg29/5g11/dg23/7g17/7g19/bg23/bg11/bg23/bfffffbg53/bg87/eg35/7g12/5ff",
  "7feffffff7ff7fffdffff7ffdg11/eg17/efffffffffdfffffff7g29/7fffdg37/7fffdfeg189/bg39/efb",
  "fff7g17/dg17/6g618/6g16/4g18/7ffff3affff8g17/3g29/7fffff3ffffff1ffff86ffff4ffffffbg44/",
  "efffffcfd7fffff5ffffcg11/eg18/7ffefeg24/5ff7fffffcffffffffdfffff7g168/dfdg15/9fffbbff7",
  "ffaffffabg29/eg22/ag13/9g10/bdg13/dg17/dg15/bfcg27/bg13/bg23/7g14/ebfeff7fffffdg179/bf",
  "fffffff7f7ffffff3g10/3g17/7fff7g11/7f7ffffffbffffffff7g14/bffdffffffff9fffff7g24/dg13/",
  "7ffddfdfffff7ffdfffffbfffffbffffbfffffbg15/7g11/bfffff7g11/7g11/7fffdg85/7ffffffffeff7",
  "g32/eg65/bg17/bg53/bfffffbg11/bg14/dg67/9g11/9fffdg11/bfffffffeg11/9fffffcfffbg303/bff",
  "fffff3g17/7fffffffff9f9fdg25/bg11/dfbfffff7g11/3g21/bfff7fffffffdfffffffdffffffff6ff3g",
  "13/7effffffff3ffcffdfffff7f7g17/bg15/bfffffdg32/4ffdffffffffdfffff7ffffffffbfffbf3g15/",
  "bf7fffffffffdfffdg23/7fffffffff7fffdg39/efbg202/eg10/7g12/effffeg54/eg167/"]

/-- Packed bitset 11 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask11 : Nat := sunMask% [
  "g183/dfdg29/dg264/dffffdg11/eg48/dffffeg13/dfffffdfdffffffeffffeg18/effffffffdg41/dg37",
  "/eeg20/dg212/eefbfffdg17/dg16/eeg11/cg10/eg612/dg90/bfffebg10/efbg44/efffffeffffffffdf",
  "fffdg35/eg24/dffffdg12/dg174/dfdg15/dffffbfffffbfffffbg12/bg64/bfffffbdfffffffdg17/dg1",
  "7/ceg17/bffffffffbg16/dg20/eg26/9g41/bbg16/bffffag64/bbg16/bg13/bfffbg31/bfffbffffffbg",
  "42/bffffbg30/9fffffbfffffffffbg14/dg28/dfffffbfffffbfffbffffffbg27/bfbg31/dffbfbdfffff",
  "dg65/dg16/dffdg44/dg15/bg37/bfffbg13/bg35/bbg16/bg17/bg14/deg20/bg22/dg22/9g11/9fffdef",
  "fffffffbfbfffffffeffffffdffff9fffffffffbbfffffbg296/9ffbffffbbg26/dfdfdffffbg20/bg11/d",
  "fbg17/bg33/dfffffdf9g149/bfffffbg27/dfffdg37/dg59/dg185/dg27/eg23/eg198/"]

/-- Packed bitset 12 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask12 : Nat := sunMask% [
  "g153/7g23/7g17/5f7g11/efffff5fffff4fff5f5g23/7g17/6fffff6fffdfffffffff2g16/7fffffe2g17",
  "/bfffffff6g14/7bg11/7f3ff6g12/3ffff7ff7fff6f6ffefffff7g17/7ff3ffffffff76f6fffffffffdfd",
  "f4fffffff5fff5ffffff7ff7ff5ff5f5fffdfffffffe5dg15/7f7f6f6fffffff7fff7ffffff76f7f75ff7f",
  "e5ffff7fff7f7fdfdff75f5fffcffff76f6ffffffff5ffffd6ffffff7g13/7f7fff7f7ffffffe7fff64cg1",
  "1/6fff7g13/7fff7g15/7fe54fefffff6f6dffcfffdfdg169/6fafffff9g33/efcfff5fbfffdfffffffdff",
  "fcg17/7g11/cfdfff7fffff7fcg28/dffffdg29/3ffffffbffff7dffff5dffff5fffff3dffff5ffffffbff",
  "ff3bffff7bffffbdffff9fffffdfffffbffffffbffffffdfffffbg11/7fffff3fffff3g21/5g13/dfff1ff",
  "fffdf1fff1fffffdg17/7g39/9ffaffaffffffff7ffff63fffffaff2f5ffffffbfffff6ffef2fff9ffaffb",
  "f22ffff57ffffffff1f1effff5ffffffbff3f3ffffffeff2f76ffffe2ffdfffffefebffbff3ffffff1f1g5",
  "0/bffbffb3fbfbb9fffff3fff7f1f1ffdffdfffffffff3f3g11/7f3fff3fbd5fdf7fffffb9df9ffbdg10/6",
  "g11/7ffff4g18/3ffff3affff8ffffffeffff6affff3fffff7ffffff6ffff7g11/73ffff3fffff72ffff86",
  "ffff4fffffebfffffbffffffafbffbbfbg14/bfffffabfafdffffffbbfffb8ffef8ffffffaffffaffffffe",
  "efffcfefffffffefeffffffbg17/8ffbfcfcfefcffffff9dffffbdfbg147/2f3g14/75fdffffffffb5g10/",
  "3bf7fb3ffffabffdffffffffbafffbg15/cg14/bffffbfffffbffffff75fffffffafabcf8ff35fffffeg16",
  "/57fdg29/effbffdffffffff0bffffdg11/cffeffffffffbfffff3ff7ffa6f2ffffffff1ffdfffff3ff9ef",
  "8fffffffff2g16/57fffc62ffffeffffcg12/0ffff8g12/4efffdf6fffdf2g22/3ffffbaeffff3ffffb37g",
  "10/beffff7ffffffff1fffff3g14/bffffffff7f7ffffff3ff7f3fff5f3fffbffffffff3ffffb5ffff7fff",
  "7f75ff5f7ffffffbffffb3ff7f37ff7f7ffffff9ffdfffffff79fffffbffffff5g16/d5g11/dfbg14/dff7",
  "ffbffbfffffffbbffffbdffffff7f3fbd5f5g11/bfbbff7fbbffbfbfff7ffddfffffff7fb9df9ffbdfffff",
  "0f3ffb3fbg14/afffffa1g22/bff9ffaffbff99g11/5f5ffeff5g14/bfffffeff3ffffffffe6g10/9ff8ff",
  "fffffffefffff6g17/7ffffa3g10/bbg16/afffffeeffff72fffffag16/bbffff3fffffaaffff2fffff37g",
  "10/bg12/efdg14/dffffcfbffffebfbfcg12/cffdfffffdffeffbffdffff9g15/dfffffffffbfbffffffff",
  "eafbfbcffbf8cffdfcfffbg303/9fffffff3g15/7g17/bfff7g13/3fffffbfffffbfffdf5f9f5fff7f7fff",
  "ffff7f3g21/5fdf5fff7f7fdfdfffdf9fff3ffff7ff3ffffffff57fff5fbfffffbf3fdfffffffff7f77ff5",
  "f1fffdfffbfffbdbfffdf3fffdf7f5ffdffdfdg17/bf3fff3ffffff57fdffffffffdffbff77f7fff2f1fff",
  "6f7fffffffff5fffff3g31/dg15/bfffff1f5g25/bfff3f3fffffcf7fff7fffffffefffff5fffff2ffffa2",
  "g16/7efffff3g10/3fffff6fffffbfffffa3ffff2bffff73g10/eg12/7g10/32ffff6g17/bfffff3g11/77",
  "g11/7fff6fffffff7fff7g12/6ffff6ffffffeffffeeeg11/5fff7f5fff6g12/7ffff7f6g10/eefffeffff",
  "fffcg154/"]

/-- Packed bitset 13 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask13 : Nat := sunMask% [
  "g153/7g23/7g17/5f7g11/efffff5fffff4fff5f5g23/7g17/6fffff6fffdfffffffff2g16/7fffffe2g17",
  "/bfffffff6g14/7bg11/7f3ff6g12/3ffff7ff7fff6f6ffefffff7g17/7ff3ffffffff76f6fffffffffdfd",
  "f4fffffff5fff5ffffff7ff7ff5ff5f5fffdfffffffe5dg15/7f7f6f6fffffff7fff7ffffff76f7f75ff7f",
  "e5ffff7fff7f7fdfdff75f5fffcffff76f6ffffffff5ffffd6ffffff7g13/7f7fff7f7ffffffe7fff64cg1",
  "1/6fff7g13/7fff7g15/7fe54fefffff6f6dffcfffdfdg169/6fafffff9g33/efcfff5fbfffdfffffffdff",
  "fcg17/7g11/cfdfff7fffff7fcg28/dffffdg29/3ffffffbffff7dffff5dffff5fffff3dffff5ffffffbff",
  "ff3bffff7bffffbdffff9fffffdfffffbffffffbffffffdfffffbg11/7fffff3fffff3g21/5g13/dfff1ff",
  "fffdf1fff1fffffdg17/7g39/9ffaffaffffffff7ffff63fffffaff2f5ffffffbfffff6ffef2fff9ffaffb",
  "f22ffff57ffffffff1f1effff5ffffffbff3f3ffffffeff2f76ffffe2ffdfffffefebffbff3ffffff1f1g5",
  "0/bffbffb3fbfbb9fffff3fff7f1f1ffdffdfffffffff3f3g11/7f3fff3fbd5fdf7fffffb9df9ffbdg10/6",
  "g11/7ffff4g18/3ffff3affff8ffffffeffff6affff3fffff7ffffff6ffff7g11/73ffff3fffff72ffff86",
  "ffff4fffffebfffffbffffffafbffbbfbg14/bfffffabfafdffffffbbfffb8ffef8ffffffaffffaffffffe",
  "efffcfefffffffefeffffffbg17/8ffbfcfcfefcffffff9dffffbdfbg147/2f3g14/75fdffffffffb5g10/",
  "3bf7fb3ffffabffdffffffffbafffbg15/cg14/bffffbfffffbffffff75fffffffafabcf8ff35fffffeg16",
  "/57fdg29/effbffdffffffff0bffffdg11/cffeffffffffbfffff3ff7ffa6f2ffffffff1ffdfffff3ff9ef",
  "8fffffffff2g16/57fffc62ffffeffffcg12/0ffff8g12/4efffdf6fffdf2g22/3ffffbaeffff3ffffb37g",
  "10/beffff7ffffffff1fffff3g14/bffffffff7f7ffffff3ff7f3fff5f3fffbffffffff3ffffb5ffff7fff",
  "7f75ff5f7ffffffbffffb3ff7f37ff7f7ffffff9ffdfffffff79fffffbffffff5g16/d5g11/dfbg14/dff7",
  "ffbffbfffffffbbffffbdffffff7f3fbd5f5g11/bfbbff7fbbffbfbfff7ffddfffffff7fb9df9ffbdfffff",
  "0f3ffb3fbg14/afffffa1g22/bff9ffaffbff99g11/5f5ffeff5g14/bfffffeff3ffffffffe6g10/9ff8ff",
  "fffffffefffff6g10/7ffffff7ffffa3g10/bbg16/afffffeeffff72fffffag16/bbffff3fffffaaffff2f",
  "ffff37g10/bg12/efdg14/dffffcfbffffebfbfcg12/cffdfffffdffeffbffdffff9g15/dfffffffffbfbf",
  "fffffffeafbfbcffbf8cffdfcfffbg303/9fffffff3g15/7g17/bfff7g13/3fffffbfffffbfffdf5f9f5ff",
  "f7f7fffffff7f3g21/5fdf5fff7f7fdfdfffdf9fff3ffff7ff3ffffffff57fff5fbfffffbf3fdfffffffff",
  "7f77ff5f1fffdfffbfffbdbfffdf3fffdf7f5ffdffdfdg17/bf3fff3ffffff57fdffffffffdffbff77f7ff",
  "f2f1fff6f7fffffffff5fffff3g31/dg15/bfffff1f5g25/bfff3f3fffffcf7fff7fffffffefffff5fffff",
  "2ffffa2g16/7efffff3g10/3fffff6fffffbfffffa3ffff2bffff73g10/eg12/7g10/32ffff6g17/bfffff",
  "3g11/77g11/7fff6fffffff7fff7g12/6ffff6ffffffeffffeeeg11/5fff7f5fff6g12/7ffff7f6g10/eef",
  "ffefffffffcg154/"]

/-- Packed bitset 14 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask14 : Nat := sunMask% [
  "g209/eg15/dfdg47/eg13/2g22/e2g17/bg22/7g35/7ffffff6ffffeg23/7g12/6f6fffffffffdfff6g11/",
  "dg29/eg19/7f6f6fffffff7g10/76f7f7dffffefffffffff7fffdfffff5fffffdg22/eg20/7g14/e7fff6c",
  "dg29/7fff7g15/7feg12/dffefffdg171/6g41/efeg21/cg17/7g11/eg13/eg28/dffffdg41/7fffffdg12",
  "/dffff5ffffffbg10/7bffffbdffff9g11/bg159/9ffeffag13/63fffffaffeffffffffbfffff7ffff2fff",
  "fffeffbf2ffffff7g16/5ffffffbff3ffffffffeff2f76ffffeg12/bffbff3g196/bg23/bg17/7g11/7fff",
  "ff7fffff7fffff8g25/afbfffbfbg25/dg12/dffffcg25/efffffffefeg24/dffbfdg13/dfffffdg149/2f",
  "7g15/5fdg20/3bf7ffbg17/bag19/cg41/affbdf8ff35fffffeg64/7g17/cffeg14/7ff7ffe6f6g17/7ffd",
  "eg11/2g17/7fffc77ffffeg17/0ffff8g12/4efffdf6fffffag34/3ffffbg12/bfffff7g14/7g35/7f7fff",
  "ff7g12/7fffff7g11/5ff7f7g12/7ff7f77ff7f7g18/dg12/7g17/5g13/bg31/bfffffbg13/5f5g11/bg11",
  "/bfbfff7g11/7fffdf9fffffffff0f3ffb3g46/bffffffffbffbbg11/dfdffeff5g44/9ff9fffffffffeff",
  "fff6g22/ag12/bg16/efffffeeffff76fffffag16/bfffff7ffffffbffff2g17/bg12/efdg14/dg11/effb",
  "g14/cg11/effbg23/dfffffffffbfbffffffffeafbfffffbg11/bg303/bfffffff3g15/7g17/bfff7g13/3",
  "fffffbg21/7fffffff7f7g29/7g11/bg149/3fff6f7fffffffff5fffff7g53/dg31/7f7fffffeg19/5ffff",
  "f2ffffa2g34/3fffff6fffffbfffffe3fffffbffff77g10/eg12/7g10/32ffff6g17/bfffff3g11/77g11/",
  "7fff7g24/7ffff7g25/dfffff5g16/7ffff7f7g23/dg154/"]

/-- Packed bitset 15 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask15 : Nat := sunMask% [
  "g153/7g61/7fffff7fffffdg61/bg16/7fffffebg41/bg13/bg15/3ffff7ff7ffffffffeg23/7ffbffffff",
  "fff7f6g38/dffffdg11/eg35/7g12/5ff7fefffffffff7fffdffff75fdfffffffff7feg51/7fffffdg29/7",
  "g19/7g21/dg171/7g41/efffff5g35/7g11/cg47/dg29/bffffffbg10/5dffff7fffffbg12/bg10/7fffff",
  "fdffff9g11/bg159/9ffeffaffffffff7fffff3fffffbffffdg12/effffeffffffaffbfeffffff7fffffff",
  "fbg14/bff7g14/6ffffefffffffffeffbfffff3g155/6g11/7ffff5g18/7ffff3g12/eg40/77ffff7fffff",
  "f2ffff9g12/bg44/efdg12/dffffcg11/eg11/eg36/dffffcg12/ddg172/75fdffffffffb5g10/3fffffbf",
  "ffffbg12/bg61/affbfffffbdg71/bffffdg29/7g26/bff9g30/7ffff67ffffeg17/affffag48/7g16/bg1",
  "2/bfffff7g47/7g29/7ffff7g27/7g26/dg30/5g45/bfffffbg27/bfbfff7g11/7g11/7fffdg11/9fbfff3",
  "fbg20/eg32/bg68/dg41/ag11/bg17/bg35/bg17/ag17/bg14/dg21/bg22/cg11/effbg33/bfbg14/cg14/",
  "bg303/9fffffff3g15/7g21/7g19/bg13/bfdg15/3g29/7fffdfffffdf9g149/bfff7f7g15/7g53/dg59/5",
  "g10/abg16/7g17/bfffffefffffbfffffabfffffbffff7g41/6g17/bfffff3g11/77g23/7g28/effffeg36",
  "/7ffff7g180/"]

/-- Packed bitset 16 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask16 : Nat := sunMask% [
  "g153/7g23/7g31/eg11/efff5fdg47/eg13/bg16/7ffffff3g17/bg22/7bg11/7f3g15/3g11/7f7g26/7ff",
  "3g164/5fffff6g22/7g12/e7fff64dg11/7fff7g13/7fff7g15/7fefffffffffefedg178/7fffffff9g33/",
  "efeg51/eg42/dffffdg41/7fffffdg24/bffff7g11/bdffff9g11/bffffffbffffffdfffffbg17/bfffffb",
  "g35/dg11/dg67/9fffffag23/2g23/9fffffbfeg17/dg15/7g11/2fffffffeg191/5g23/bg29/7g23/7g11",
  "/7fffff9g25/bfbfffbg22/ebfffdg12/cffefcffffffeffffeffffffeffffeg36/cffffdg12/ddfffffff",
  "bg147/bfbg26/bdg11/bffffbffffffffdffffffffbag61/bffbdffffbdg55/eg14/7g41/e6f6g17/7ffde",
  "g29/7fffd62ffffeffffcg12/8ffff8g12/6eg11/6g34/3ffffbg12/beg19/7g37/7g18/7fffff7ffff7ff",
  "f7f7g27/7f7g49/5g13/bg23/bfffffffbfffffbg27/bg13/bfff7g11/7fffdg11/9fbffbbg16/afffffag",
  "23/bff9ffeffbffbg12/5f5g50/9g36/7ffffbbg11/bg28/7ffffffbg16/bg17/3g17/bg14/dg44/cfffff",
  "fffdffeffbg33/bfbffffffffeag19/bg303/9fffffff3g15/7g17/bfff7g13/3fffffbg11/7fff7g15/7g",
  "29/7fffdfffffdfbg149/9fffef7g15/7g31/dg21/5g33/7g19/eg442/"]

/-- Packed bitset 17 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask17 : Nat := sunMask% [
  "g153/7g61/5g11/dg23/7g17/7fffffffffdfffffffff2g22/eag41/bg46/efffff7g17/7g12/6f6g32/7g",
  "22/efdg17/7f6f6fffffff7g16/5ff7fefffffffff7f7fdfdff7ffdfffefffffffeg35/7g15/7fffffeg11",
  "/eg17/7g19/7fff5feg11/eg175/7g41/efefff7g17/dg17/7g11/eg315/9ffeffag13/e3fffffaffff7g1",
  "2/6ffff6ffffffeffbf6fffff57ffffffffbffeffff5ffffffbff7f7g12/6ffffefffffffffefebffbff7g",
  "155/6g16/4g18/7ffff3affff8ffffffeg10/3g29/7fffff3ffffff2ffff86ffff4ffffffbg12/eg31/efd",
  "g12/dffffcg11/eg13/efffffffefeg24/dffffdfefeg183/5fdffffffffbg11/3ff7ff3ffffabg12/eg52",
  "/7ffffffffefebcf8ff7ffffffeg19/dg45/bffffdg11/dg11/bffffffff7g14/bffffffff3ff9ef9fffff",
  "ffff2g17/7fffe66ffffeg17/2ffffag19/7g33/bg11/b37g10/bfffff7g14/7g14/bffffffff7f7ffffff",
  "3ff7fffffff3g18/7g14/7f7ffffffbffffffff7g14/bffdfffffff79g12/7g17/5g28/dfffffbg10/bfff",
  "ffbdg14/7g11/bfffff7fbfffffffff7ffddfffffff7fffdfbfffffffff4f7fff3g22/eg32/bfffdg16/ef",
  "f5g32/eeg10/dff8g38/ag11/bg17/eg35/bg17/bfffffbg11/bg12/efdg19/cfbfffffffffcg12/dg22/9",
  "g15/dfffffffffbfbg19/9cffffcfffbg303/9fffffff3g57/bg11/dfbfdfff7f7fffffffff3g29/7f7fdf",
  "dfffffdg149/3fff6f7g15/7g53/dg39/ef7fff7fffffffeg16/aag16/7eg16/3fffff6fffffbfffffebff",
  "fffbffff7g11/eg29/eg17/bfffff7g11/77g40/7g11/effffefeg17/7fff6g17/7g12/eeg11/cg154/"]

/-- Packed bitset 18 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask18 : Nat := sunMask% [
  "g144/efc98fffffffafc0896f4edc7f7fbbafc888g12/2ff0b8af63ffafc8f82f40896f4ffeaf419c6f448",
  "82f7faaefeeccffdfdd2ff2afaf51a82f6faa3fc088af40882f50886049ff206fb0b151916d4cd522ffbaa",
  "ae898fffffff06fb23ff1b1ffffff2ff8f164f4ddffffff2042946246906f62b2a2ea94f9ddff66e7f6255",
  "1903f71d1a8c8982040942050986447ff204291a143916dced4ffffffa9ca98ffffffa9ce9a3f53b166c7f",
  "5225af8206299644fd6246ffff046902362b2e2f29cb9df9922e2b2a8db98366a91a0c29021429ff153996",
  "441cf3f5191a44fa06f4ccc2eeffaaec888ffffff24468f3f51bf2649f1244af02cc089766ffe26f3a6f44",
  "f90276aa2a6f684fdddddf6e2a2f551f26460f024c0846444f4245088675fff655ff5efcffdefcff4676ff",
  "eedcffcffffff6d4ff66f4ff4674ff565cffc674ffd654ff6754ff4654ff4ef6ff6e7effffddfff67eff66",
  "55fff656ff465cff4676ff665dffcf8f9fffff191f8fad0fdfcc4faffaef8f8c8g15/0affff1f1f8f8f8fe",
  "feeffcfffef8f084f8fc88fff6effffffffdfdddfeffeffaffa6fdf591fcf4c5f8f0a0ffffff7b7fffbf51",
  "91bb53917f5dd5fb7fbbbbfbbbffffff3b77b33f51b5ffffff3bfbf13ff1997f5fd73b7bbf7b5d913b7bb3",
  "bff395bbddf93bf3bb7bf9913f71917bd199bbf99dbf5199e8d9afa8c8aca8cfacedccecaaffaea8ccacff",
  "ffffa8ccaeafc8aeaac9fda8c8fca8c8afeccffea8caaeebccacebeeaeaaeaaefdddfdaaeaaea8d9afbcf8",
  "aca8cfaeaac9ecfdddfdeac98f335191a262a267ccc6226fabaaccfaffffffa24c8a2f40a0f241f12249f0",
  "2f608d664fd622cf84f24480776fe6a2f284ffdddd22e2b226f1902f6089ffffff22428022708ff1519fff",
  "5fd5b57191f55fd5g24/bf51f1b351f1b37bf3b9519ff55fd7f151ddfffd99b3f3b3f3f397b9fff9b3f3b3",
  "b1519fb57191b1d991b9d999b95f99f4418ff4ff80f44290f5cdc4f76faaffc988fffffff44482ff40b0ff",
  "fffff4f8f8ffc889f44fd7fe62a6f466f0f773f7f6e284fddf99f7f3e2f47980ff6080f6e2aff454c4f672",
  "aaeae99fa8c8daafc998ffffffaaffbaa8d898ffffffffcd9abfc8b8fbc9f9eccdffb9f999fddfdfb8e89e",
  "e8fe9aabeabfeffedcb9dd99ffeabaa8d99cfffffffac8f8b9d999a8f898777fbf205f84af5f82655fc422",
  "ffaafcff88ffffff205f8a2f5fa0325ff1ffffff215f89755fd72f5f86605f80g12/bddf9b66ffef2adfc0",
  "f57f8020df80385f8f295f887263af30f089b04f81754cc5337fbbb8c889ffffff30448fbf48a1f241f130",
  "48f13263ab76fff7b8c88d7044813f66a3baea8fb9dd99ffffff74d5c57f75d538ca813140f3315f996547",
  "cf654fc4e546c4edcecc676feefdceccfffffff746c66f46f46747f5654eff7557dd654fd66546e4edcecc",
  "6766efefefccfddfdd67e6e6ffffff6566c477f7f7e546c4f556cc6a419f636090f24090674fd4337fbbee",
  "cddcffffff7644d62ff2f22243ffffffff22489966cfd7224f94e244b823f2b2ffffffbbdf99ffffff3351",
  "91266090ffffff2240902a709860f19ff04190e041d065cdd42f6fbaaafbbaffffffa045926f41bff243f1",
  "2049f0204199e44fd62061946045b02363b2a2e39eb9fd9923e7b23051902463d022c9f02041f0205f98f1",
  "ff9ffffffff151f3f55dd7fffffff9d99bg14/55b3f353f3f15ff3f1519bf5ffd7f3f3b7f155f3ff73b3fb",
  "f397f9dd9bfff3b3f15193f5f193f1f197f15193ff519b60f18f315f99a04488edddcc226faaa9c9f8ffff",
  "ff6444cf2f4aa82a41f92f48f821408feccffe60608c604488efefaaa2f2afb9df99b3ffbf205189246f88",
  "20e088315199ffffff62539fa2c290a246986f4ed46f6fbaaadaf8fffffff346b22f5fb0a243f1274ff022",
  "429d66ffd62242f46246902362b2a3e294bbdf9933f3b32253b066629022c2922252d8ffffffe5c18fffff",
  "ffaa62afe54ccf266fafa8c8ffffffff2f4f8f2f40afaacbfffffffff0408f755fdf28648f64448f2363af",
  "a3e2afbfffffaaeaeff851ff2f608f62e2ffffffff305f8g145/71519f335191b151917d5dd7337fbbg12/",
  "b55f937f55f5f3f1f1f15df5f15199fddfdf315595ffffff7f77ffffffffb9ddf9b3f3b331519f3f719931",
  "d19f31f19131519de0539f3f5391a053b0655ff4237fbaa8db98ffffff205ff23f5ff123f3ff227ff260d3",
  "99ecdfde6457d46057d86ff7ffa2f3d4bfffbb32f3b2ffffffbcfbb86cd39024739020539871519f75519f",
  "f15191755dd5777fbbf9df99fffffff155937f51b17f55f57bfbf3715199755fd77555d5755591737fb3f3",
  "f395f9dd9973f3f3ffffff757195ffffff715199715199f4f38f22f390a0f38065ffeca2ffaag12/a8ff8a",
  "2ff3ff22f3f1a8fbf820f38ffdffd720f38473f7b3abfbabe6f7c4b9ff996ff7ee20f38024f380ffffff20",
  "fb8074f7cc626baf204f81b179f1654cd5ffffffb8c899ffffff2f4c832f68b12249f52048f121488fe44f",
  "d7204887e8cc89237aabe2eaa7b9dd9932fae3205fc12ce88124f881205a81227aaf7f519f715191bb51f1",
  "775dd5337fbfb9d99dffffff7f5dd73f53b133f1f131f9f531519fffffff31f9957175f13377b3fff7d5b9",
  "ddf933f3b3b1d1913773f333d19f3151913f5199ecfdffb9d9f9f8c8f8fdfdfceafffeaaeafaffffffa8cc",
  "faffc9ffbbd9f9afc8ffafc8f9eccffea8cfffe8ccf8abeafeaafafcb9fdf9efeafea8ddf8ace8ffa8c8f8",
  "a8c8faaad8f8"]

/-- Packed bitset 19 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask19 : Nat := sunMask% [
  "g144/efc98fffffffaf40886f4ccc3f7fbbafc888g12/2ff0a82f63fbafc8f82f40896f4fde2f408c6f448",
  "82f6faaefe6ccffdddd2fe2af2f51882f6faa2fc0882f40882f50886041ff204f90b15191654cd4226fbaa",
  "8c898fffffff04f923f51b1ffffff2ff8f064f4ddffffff2040946044902362b2a2e294b9ddff66e6f6205",
  "190357191a8c8982040902050986447df204290a04290654ed4ffffffa8ca98ffffffa8ce9a3f53b16647f",
  "5204af0204299644fd6204f9f6046902362b2a2e294b9df9922e2b2a8db9824629020c29020429f3153996",
  "4418f355191a44f80654cc4266ffaacc888ffffff24448f3f51bf2641f12448f0244089666ff62662a6644",
  "f802762a2a6e284fdddddf6e2a2f451f02460f024c0806444f4245088654fff654ff4edcffc654ff4676ff",
  "eedcffcffffff654ff66f4ff4674ff5654ff4654ffd654ff6654ff4654ff4676ff6e7effffddffd67eff66",
  "55fff656ff465cff4676ff6655ffcf8f1fff9f191f8f080fdfcc4faffaaf8f888g15/0affaf1f1f8f8f0fe",
  "f6effcffd6f8f084f8fc88fff6effffffffdfdddfeffeffaffa2fdf191fcf4c4f8f080ffffff7b7fbf3b51",
  "91bb51917f5dd53b7fbbbbfbbbffffff3b77b33f51b1ffffff3b59f13b51997f5fd73b73b77b55913b73b3",
  "bbf395bbddf93bf3b33b51913f71913bd191bbd9993b5199e8c9afa8c8aca8cfacedccecaaefaea8c8acff",
  "ffffa8ccaeafc8acaac9fda8c8fca8c8adeccffea8c8ace8ccacabeaaeaaeaacfdddfdaaeaaea8d9aface8",
  "aca8cfaca8c8acfdddfdeac98f335191a262a2674cc4226faaaac8f8ffffff2244822f40a0f241f12248f0",
  "2f4089664fd6224f84624480676fe6a2e284ffdddd22e2a2225180266080ffffff22408022508ff1519ff5",
  "5fd5b15191f55dd5g24/bf51b1b351f1b37bf3b1519ff55fd7b15195f9dd99b373b3b3f395b9ddf9b3f3b3",
  "b1519fb57191b1d191b9d999b15f99f4418ff4ff80f44080f54cc4f66faafcc888fffffff44482ff40a0ff",
  "fffff4f8f0fcc889f44fd6f662a6f444f0f773b3f6e284fddd99f6e2a2f45180ff6080f6e2aff444c4f672",
  "aae8c99fa8c898afc898ffffffaaefbaa8c898ffffffafcc9aafc8b8aac9f9ecccffb9d999fddfdfa8c89c",
  "e8cc98abeabfeeeedcb9dd99aaeabaa8d998ffffffa8c8f8b9d999a8d898737fbf205f80af5f80655fc422",
  "7faaa8df88ffffff205f822f5fa0225ff1ffffff205f89755fd72f5f84605f80g12/b9df9966ffef205f80",
  "f47f8020df80205f8f205f887263af30f081b04f81754cc5337fbbb8c889ffffff30448f3f40a13241f130",
  "48f13262ab766ff7b8c88d7044813362a3baea8db9dd99ffffff7455c57575d530c0813040f1315f996547",
  "cf654fc4e546c4edcecc676feeedceccffffff6546c66f46e46747f5654eff7557dd654fd66546c4edcecc",
  "6766efefeeccfddfdd67e6e6ffffff6566c477f7f76546c46556cc62419f224090a24090674fd4337fbbee",
  "ccdcffffff6644d62f62b22241ffffffff224099664fd6224f946244902362b2ffffffbbdd99ffffff3351",
  "91266090ffffff22409022509860f19ff04190a04190654dd42f6fbaaaebbaffffff2045922f41bff241f1",
  "2049f0204199644fd62041946045902363b2a2e394b9dd9922e3b220519024619020c1f02041f0205f98f1",
  "5f9ffffffff151f3f55dd7fffffff9d99bg14/51b3f351f3f15ff3f1519bf55fd7f373b7f155f3f373b3f3",
  "f397f9dd9bf3f3b3f15193f57193f1d193f15193ff519b60f18f315f99a04088edcccc226faaa8c8f8ffff",
  "ff6444ce2f40a82241f92f48f820408feccfde20408c604488abefaaa2e28fb9dd9933ffbb205188246f88",
  "20c088315199ffffff62439f224290a24290674ed42f6fbaaacaf8fffffff246922f4fb02243f1224ff022",
  "429966ffd62242f46246902362b2a2e294bbdf9933f3b322539026629022c290224290ffffff60418fffff",
  "ffa262af654ccf226fafa8c8ffffffff2f4f8f2f40afaac9fffffffff0408f755fdf20408f60448f2362af",
  "a2e28fbbffbfaaeaaff051ff2f608f22e2ffffffff205f8g145/71519f315191b15191755dd5337fbbg12/",
  "315f937f55f53351f13159f1315199fddfdf315195ffffff7777f7ffffffb9ddf933f3b331519f35719131",
  "d19f31f19131519960539f3f5391a05390655fd4227fbaa8db98ffffff2057f23f5fb12253ff227bf22053",
  "99ecdfde6457d46057906777ffa2f394bbffbb22f3b2ffffffacfb9820d39020539020539871519f71519f",
  "f15191755dd5737fbbf9df99ffffff7155937f51b17755f5737bf3715199755fd77555d5715591737fb3f3",
  "f395f9dd9973f3b3ffffff757191ffffff71519171519960f38f20f380a0f38065ffc422ffaag12/a8ff8a",
  "2ff3ff22f3f1a8fbf820f38f75ffd720f38473f7b3abfbaae6f7c4b9ff9966f7e620f38024f380ffffff20",
  "f38064f7cc626baf204f81b159f1654cc5ffffffa8c889ffffff2f4c832f48a12249f12048f120488f644f",
  "d7204885e8cc89236aa3a2eaa7b9dd9922eaa3205f8124688120f881204881227aab7f519f315191b151f1",
  "755dd5337fbbb9d999ffffff7555d73f51b13351f13159f131519fffffff3151957155f13373b3f7f7d5b9",
  "ddf933f3b33151913773b331d19f3151913f5199e8c9ffb9d9f9a8c8f8edccfcaaeffaaaeafaffffffa8cc",
  "faafc8ffbbd9f9afc8ffafc8f9eccffea8cfffe8ccf8abeafaaaeafcb9ddf9aaeafaa8d9f8ace8ffa8c8f8",
  "a8c8f8a8d8f8"]

/-- Packed bitset 20 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask20 : Nat := sunMask% [
  "g144/efc98fffffffaf40896f4edc7f7fbbafc888g12/2ff0b82f63ffafc8f82f40896f4ffe2f419c6f448",
  "82f7faaefe6ccffdfdd2ff2af2f51a82f6faa3fc0882f40882f50886041ff206fb0b15191654cd522ffbaa",
  "ae898fffffff06fb23ff1b1ffffff2ff8f164f4ddffffff2042946246906f62b2a2e294f9ddff66e7f6255",
  "1903f71d1a8c8982040942050986447ff204291a14391654ed4ffffffa9ca98ffffffa9ce9a3f53b16647f",
  "5225af0206299644fd6246ffff046902362b2e2f29cb9df9922e2b2a8db9836629120c29021429ff153996",
  "441cf3f5191a44fa06f4cc4266ffaaec888ffffff24468f3f51bf2641f1244af0244089766ff626f3a6f44",
  "f902762a2a6f684fdddddf6e2a2f551f26460f024c0846444f4245088675fff655ff5efcffd6f4ff4676ff",
  "eedcffcffffff654ff66f4ff4674ff5654ff4674ffd654ff6754ff4654ff4676ff6e7effffddfff67eff66",
  "55fff656ff465cff4676ff6655ffcf8f9fffff191f8f2d0fdfcc4faffaef8f8c8g15/0affff1f1f8f8f0fe",
  "f6effcfff6f8f084f8fc88fff6effffffffdfdddfeffeffaffa6fdf591fcf4c5f8f0a0ffffff7b7fff3f51",
  "91bb53917f5dd5fb7fbbbbfbbbffffff3b77b33f51b5ffffff3bfbf13ff1997f5fd73b73bf7b55913b73b3",
  "bff395bbddf93bf3bb7bf1913f71917bd199bbf99d3f5199e8d9afa8c8aca8cfacedccecaaffaea8ccacff",
  "ffffa8ccaeafc8aeaac9fda8c8fca8c8afeccffea8caaeebccacebeeaeaaeaaefdddfdaaeaaea8d9afbcf8",
  "aca8cfaeaac9ecfdddfdeac98f335191a262a2674cc6226fabaaccfaffffff2244822f40a0f241f12249f0",
  "2f608d664fd6224f84f24480776fe6a2f284ffdddd22e2b226f1902f6089ffffff22428022708ff1519fff",
  "5fd5b57191f55fd5g24/bf51f1b351f1b37bf3b1519ff55fd7f151d5fffd99b373b3f3f397b9fff9b3f3b3",
  "b1519fb57191b1d191b9d999b15f99f4418ff4ff80f44290f54dc4f76faaffc988fffffff44482ff40b0ff",
  "fffff4f8f0ffc889f44fd7f662a6f466f0f773f7f6e284fddf99f7f3e2f47180ff6080f6e2aff454c4f672",
  "aaeae99fa8c8daafc998ffffffaaffbaa8d898ffffffffcd9abfc8b8fbc9f9eccdffb9f999fddfdfb8e89e",
  "e8fe9aabeabfeffedcb9dd99ffeabaa8d99cfffffffac8f8b9d999a8f898777fbf205f84af5f82655fc422",
  "7faafcff88ffffff205f822f5fa0325ff1ffffff215f89755fd72f5f86605f80g12/bddf9b66ffef225fc0",
  "f57f8020df80305f8f215f887263af30f081b04f81754cc5337fbbb8c889ffffff30448f3f40a1f241f130",
  "48f13263ab76fff7b8c88d7044813f66a3baea8fb9dd99ffffff7455c57f75d530c2813140f3315f996547",
  "cf654fc4e546c4edcecc676feefdceccfffffff746c66f46f46747f5654eff7557dd654fd66546e4edcecc",
  "6766efefefccfddfdd67e6e6ffffff6566c477f7f76546c4f556cc62419f636090f24090674fd4337fbbee",
  "cddcffffff7644d62ff2f22243ffffffff224099664fd7224f946244b023f2b2ffffffbbdf99ffffff3351",
  "91266090ffffff22409022709860f19ff04190e041d0654dd42f6fbaaafbbaffffff2045926f41bff243f1",
  "2049f0204199644fd62061946045b02363b2a2e39eb9fd9923e7b23051902463d022c1f02041f0205f98f1",
  "ff9ffffffff151f3f55dd7fffffff9d99bg14/55b3f353f3f15ff3f1519bf5ffd7f373b7f155f3ff73b3f3",
  "f397f9dd9bfff3b3f15193f57193f1f197f15193ff519b60f18f315f99a04488edddcc226faaa9c9f8ffff",
  "ff6444cf2f42a82241f92f48f821408feccffe60608c604488efefaaa2f2afb9df9933ffbf205189246f88",
  "20e088315199ffffff62539f224290a246906f4ed46f6fbaaadaf8fffffff346b22f5fb02243f1274ff022",
  "429d66ffd62242f46246902362b2a3e294bbdf9933f3b32253b066629022c2922252d8ffffff65418fffff",
  "ffa262af654ccf266fafa8c8ffffffff2f4f8f2f40afaacbfffffffff0408f755fdf20648f64448f2363af",
  "a3e2afbfffffaaeaeff051ff2f608f62e2ffffffff305f8g145/71519f335191b15191755dd7337fbbg12/",
  "355f937f55f5f3f1f1f15df5f15199fddfdf315595ffffff7f77f7ffffffb9ddf933f3b331519f3f719931",
  "d19f31f19131519d60539f3f5391a053b0655ff4237fbaa8db98ffffff2057f23f5ff123f3ff227ff26053",
  "99ecdfde6457d46057d06ff7ffa2f3d4bfffbb32f3b2ffffffbcfbb864d39024739020539871519f75519f",
  "f15191755dd5777fbbf9df99fffffff155937f51b17f55f573fbf3715199755fd77555d5755591737fb3f3",
  "f395f9dd9973f3f3ffffff757195ffffff715199715199f4f38f22f390a0f38065ffe422ffaag12/a8ff8a",
  "2ff3ff22f3f1a8fbf820f38ff5ffd720f38473f7b3abfbabe6f7c4b9ff996ff7ee20f38024f380ffffff20",
  "f38074f7cc626baf204f81b179f1654cd5ffffffb8c899ffffff2f4c832f68b12249f52048f121488f644f",
  "d7204887e8cc89237aa3e2eaa7b9dd9932fae3205fc124688124f881205a81227aaf7f519f715191b351f1",
  "775dd5337fbfb9d99dffffff7f55d73f53b133f1f131f9f531519fffffff31f1957175f13377b3fff7d5b9",
  "ddf933f3b33151913773f333d19f3151913f5199ecfdffb9d9f9f8c8f8fdfdfceafffeaaeafaffffffa8cc",
  "faffc9ffbbd9f9afc8ffafc8f9eccffea8cfffe8ccf8abeafeaafafcb9fdf9efeafea8ddf8ace8ffa8c8f8",
  "a8c8faaad8f8"]

/-- Packed bitset 21 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask21 : Nat := sunMask% [
  "g158/eg11/7g29/7fffffedfcff7fffff5fffffcffcffddg10/effdffdffdfffffffffdg13/eff6dfdfffd",
  "ffff5ffff7fffffdffddfffffffefffeg13/c6ff6g19/6g11/ccffcf6cfd4ff7fffffffdcfffffffefff7f",
  "f7fdffffffffefffef6ffd5f5ffffff4fffff7ff7ffdffdg14/cfdg20/7fff7ffdffcg13/4effff6cfd4ff",
  "fff7feffdcffdfddffeff7ffffdffffffff6fff6f76fdff5ffffffffdffffff7fffffdffffeffffffeffff",
  "cg10/ecg18/cg16/efffffddg10/d6fffddg23/e6fffef7fffdg10/7g23/dg29/dfffff7fffff5g17/7g11",
  "/dg29/7g24/edcffffeffeffeefffccg26/efffefefeeffffffffefcecfefdcg16/dg29/df5g152/dffffe",
  "fefefdcfeeffffefffffffffccfffffffffdddg16/ccfffefeefffcg11/edecfffffffeeefeffddfdfeffe",
  "ffffdfffffffffeffeefffffffdg11/77ff7ffeffef7ffffff6fffffeeg11/efefffffff77ff7f76ff4fff",
  "fffff6fdff7eff4f7efd4f77g16/7eef7g25/7ffffff5fdffffffffdfffdg44/7ff7ffffffff7fdffdfffd",
  "ffffddg10/d7g11/7ff7g14/7ffffddg13/7fffffdfffdf7g13/ddffffffffd7ddg14/5fffdg10/dffffff",
  "7fffff7f77ff7f7fff5ffffddfffff7fffdfffffffff7fffff77dd5f7ffffffeg11/cfdcfffffffefffeff",
  "dcdfffffffffcddeg13/ccdg10/dfdffcecfeffffdeg13/dddddfffeffffffdffffffffefffefffdfffdfd",
  "ffff7ffffffff7ffffdg17/dfffffffffdfdg20/77fffffffdfffdff7fddfd5g14/dfdg27/7fdffdffffff",
  "7ffff7fffffddffdf7g35/7fff7f77ff7ff7g10/ddffdffddf5ff7ff7g21/dg15/77ff7f5ffffffcfdfff6",
  "ff6g16/efffdfdfffffffff4ee6g13/54efff77fffff6g16/7fffffffffdffffddg19/7fffff76ec5f5fff",
  "fffcfdffffeffffcg11/7fffffcddfffffffff7ddg22/eg10/cfffffeg19/dg10/ddg16/cdffffdfffffff",
  "ffeeffffdffdg26/dfddg14/cedfdfeffffffefdffcedfdfcfdfdfffffffeffdfffffddffeg16/efffffee",
  "ffdg20/dg17/dg23/7fffff7g23/ddg16/ddg10/7dg16/7dfffffdffffffdffffffffdffddg25/dffdg16/",
  "dfdg13/dfdfffdfdddg13/dffddfffffffffddg16/dddffffffff7ffff7fff7g14/7g20/7fffffff77ff7f",
  "7fff7f77g16/7fff7g11/7fffffff7g17/7ffffff7g35/7g19/dg20/77fffffffdffdg12/7ffff7g29/7g1",
  "62/dg11/dfddg43/dddg15/dfdfdg19/dddg30/ddfffdffff5fffff7ff7ffdffdf7ffffff7fffffdg28/67",
  "ff6g19/6dfdcg19/eg17/efff6f67ff5g10/dff77ffffddfddg14/dfdffffffffd5dd7g11/7fffff7g10/d",
  "ff5dffdf5dfd5fffffff7ffd5fddfddg28/ddg10/dff6fff6fffffdfffffffefffeg13/dffceg19/7fffff",
  "fffdff4ffe4f7fff7fffffffeffdcffffddg28/cfffffffff6ffff66ff7fffffdf7g12/ccdg21/7ff7f54c",
  "f5ffffffffcfffffccf7fdfdddf77ffff6eeg11/ef7ff7fdffffffff7fffff67ed5f7ffffff5fdff7g18/7",
  "fffffdfdg20/7fff7f7fff7g13/5fff7f7fffff7g21/7ffffdffffffff7g160/"]

/-- Packed bitset 22 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask22 : Nat := sunMask% [
  "g170/7g41/7g14/eg14/eg32/eff6g11/5g41/7ff7g31/ddffdffffd5g26/7g19/dff7ffffffdg29/dg106",
  "/dg33/effffeg30/eg35/6g29/7g44/dg29/dfffff7g35/dg29/7g24/edcg15/ccg30/effffeg16/ddg16/",
  "dg29/dg214/dg11/cg13/ecfffffffeeffeffdfffffffeg26/dg21/effffffff7fffffeeg11/efefffffff",
  "77ff7ff7ff4ffffffff6ffffffffcffffd4g19/7eef7g25/7ffffffdfdg12/dg44/7g11/7ffffffffdffff",
  "fdg26/7g19/dg24/dg16/dfffffffff7g20/dg10/dffffff7fffff7fffffff7fff7fffffdfffff7g13/7ff",
  "ffff7ddff7g21/cfffffffefffeffdg29/dg16/efefefffffeg13/ddffdg19/efffeg158/7g52/7fff7fff",
  "fffff7g10/dfffdfffdfffffff7g38/7ffff5ffffffffdg23/efffffdg10/ee7g59/dg27/edffdg164/dg4",
  "6/dfdg13/dfdfdg23/dg68/dg54/dg17/dg29/dfffffdffffffdg60/dg13/dfffffffdddg13/dfffdg27/d",
  "dfffffffff7g23/7g107/7g35/7g41/7g10/dg17/7g29/7g162/dg59/ddg40/ddg30/dffffdffff7g29/dg",
  "29/7g113/dfdfffffffff7ff7g11/7fffff7g10/dff7dffdffffd5fffffff7fff7ffdffdg40/dg20/eg20/",
  "eg32/4ffe5fffff7fffffffefffffffffdg38/7g14/dg14/dfdg24/7g14/dffffffff7ffffddf7fffff7g1",
  "5/7ff7g10/7ffffff7fdff7g30/7g32/7fffff7g25/7g35/7g160/"]

/-- Packed bitset 23 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask23 : Nat := sunMask% [
  "g146/eg17/4fffff7g35/effeff67ffff7ffefff7fcg11/effeffeg14/57edg11/effc7ffff57g27/3ffbf",
  "fbffbffffffffb7fbg22/7fffffffff7f7bg10/7fff3g11/7f7g23/7bffff7bg147/5feg15/5cfffffffef",
  "fdcecffffffff77fffffdfffffffff77ff6fdf7fdfffffff7f7e6fffffff7fee6f7fff7g27/7fffdd4ffff",
  "ddg165/dfff6fffffff8ffecg25/efffefefffffcfffeg16/eg23/aeg10/effcffafffffffff7fffffdg11",
  "/5ff5ff7ffbg14/7ff3g17/7fffffdg23/7fffff7g11/bfffff9g20/7ffffffdfff9dg10/dddfdfbfffffb",
  "g19/dfffffffffbfffffddffffddffffddg10/bg24/ddg16/dfffffddg10/dfbffffffff7cfe6f7ffbbfec",
  "cg19/bffcdf1f6eff2fffffff7ffffffcff4fffffff7efe6fff6f6ffffffffe6b7fffdb8g13/ee6bff7f7b",
  "fff5dbfffdg44/bff77f3fb7ffbf957fffddffffbd5fffffffffbf7f3fbf7fffffffffbf7b3ff55bg11/bb",
  "f9ddbffd5fbfffcffff7g11/7cff4g20/7fbbg13/7fffaffeffbf7fff7g13/7fff7f7eff7fffffff7fff3f",
  "fffb8g10/bfffdffff77fbfffeffff8cg22/8dffcg15/efcffdffdfeeg16/eeffeffffffffeeg22/dffdg1",
  "3/9dffffdg150/6fffffffbffffffff5dfeffffffff8cfeffffffffbf7bfffffffff55fffffffffb67g23/",
  "7bffbeeg29/ebffdd5fff55fbfffffeff7g25/eeg10/7fffffeg17/7g21/7f7g15/7f6g17/7fffff6eff7f",
  "7ffff6fbfff66bfffffffff4fffff7fbfffcg12/7fffffefffff7g10/4g11/cfbg10/6bg21/7fbg16/4bff",
  "f75g10/7g36/7f7ffffffff57f7fffffffff7ffff5ff7fff7f7fffffffff7f7g15/7f7g20/dg13/bg14/5d",
  "df7fffffffdddbg21/57f3f77ffbff7ffbf5fff7f7f7b7g10/bbg16/b3fff7bbfffffffff7fffdddbffffd",
  "bffffffff3g11/dfdeffafffff9g13/7g11/5g11/7fffffffff5f5eg11/eg35/eff9f5g10/7fbff7g12/7f",
  "ffffffbffbg11/b7fbfffffffff7fffff7ffffb7ffff7fffffbg36/7fbg14/bg12/cdg17/cefff7ffffbcc",
  "g12/bffffcffffcg11/67fff75fffffe5affffffffbe7aff3e6fffffffffaeeffff55g11/7fffffffff77f",
  "bg293/bffff7bg14/3ffbg14/bfff3fffffffff7fff3fffbfbfffffdfffff5fff5g13/7f7fffffffffbf7b",
  "g16/7bbfdffbffdffbfff5dbff777bffffffff7fff5ffffbbfbdfbdffffffff77f7fffff9fff5f5fbfff3f",
  "bdff9f75ff7f7dff5fffffff3fff3g13/3fff3g19/bd7g15/6f7fffffffff5fffff7fffbg27/7fffefffef",
  "ffffffdfff7f4g15/bfffffeg15/7g15/eg12/efbff26fbffffffffdcg10/8efbg11/bbfffffbfffff7f3f",
  "ff3f95ffff44ff7f1ffb7fffffff3ffbbf7eff7fffffff2fff3ff7g16/9ffbff77g10/57g11/5ff7f7ffff",
  "fddg28/7fff7fd5g10/5fff7fffffff7g41/dffffff5g147/"]

/-- Packed bitset 24 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask24 : Nat := sunMask% [
  "g170/7g38/eff6fffff7ffefffffcg35/dg11/effeg34/3g17/b7g52/bg11/7g180/7g26/efffffeffffff",
  "ff7g17/7ff6g13/7g11/7fff7f7fff7g39/dg181/eg29/efeg227/dg17/bg41/dg23/bg81/bffeeg22/eff",
  "1ffeff2fffffff7ffffffeff4fffffff7fffffffefeffffffffeef7g32/7dg55/bfffffbf9fffffdfffffb",
  "fdfffffffffbfff3fbg11/bfff3ff7g18/dg10/eg41/7ffbg17/affeffbf7fff7g19/7eff7fffffff7fff7",
  "g25/7ffffffeffffdg27/eg23/dffeg16/eeffeg35/dg19/dg150/7g65/7g166/7g43/eg17/eg125/cffff",
  "fdg202/7ff3ff7g10/5fff7f7fff7g11/bg17/3fffffbg15/dfffffdg27/eg31/dg21/5fdg53/dg10/7g41",
  "/7g17/7ffffbfffff7g42/7g53/7g41/7ffff7g17/bg17/bffffff7g340/3g17/bg23/bg29/7g49/dffff7",
  "g20/bg14/7ff7fffffffffdf5fffff3fffff9f7fff7f7g29/7fff3g37/eg17/7g47/dfff7f4g15/bfffffe",
  "g193/dg17/7g39/7fdg11/5fff7fffffff7g196/"]

/-- Packed bitset 25 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask25 : Nat := sunMask% [
  "g146/eg62/effeffffffffefff7feg11/eg21/7g13/effeg34/3g17/bg35/7f7g11/7fff3g11/7g31/7g17",
  "9/dg27/7fff6fdg11/7fff6g13/7fff7g31/dfcg171/dfff7fffffff9g33/efefffffffffeg41/eg47/dg2",
  "3/3g17/7fffffdg23/7fffff7g11/bfffff9g27/dfff9g11/dfdfdfbg41/dg11/dg11/bg49/dg35/cg19/b",
  "ffedffffeffeg14/effdffffffffeffefff7g10/eefffffffeg27/dg63/dg13/7g13/7fff7g13/7fff7g21",
  "/dg27/5g23/bg17/effeffffffff7g23/7g11/7fffff8g26/effff9g23/9fffdg15/efcffffffffeg17/ef",
  "feg35/dg13/dfffffdg179/9g11/bg13/dfffffffffbg25/7fffbg35/dfdfffdg37/eg17/eg39/7f7g15/7",
  "feg17/7fffffeg59/eg41/eg41/cfffffdg49/7g29/7fff7f7fffffffff7f7g17/7g49/5g13/dg27/7fffb",
  "fffffbfffffff7f7g31/bfff7g15/dfdg15/bg17/afffff9g25/dg21/5f5g53/dg39/bg11/bg102/edg17/",
  "dg11/dg22/eg34/beffffbg11/ag331/7g15/3g17/bfff3g13/3fffbfbg11/7fff7g13/7g31/7fffdfffff",
  "dg155/ef7fffffffff5fffff7g53/4g15/bg37/eg161/dg15/7g55/5fff7fffffff7g41/dg154/"]

/-- Packed bitset 26 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask26 : Nat := sunMask% [
  "g170/7g38/eff6fffff7ffefffffeg32/77g13/effeg34/3ffbfffffbffffffffb7g34/7f7bg10/7fffbg1",
  "1/7g26/bffff7bg147/5g26/effffeeffffffff77g16/7ffffdg11/7g11/7fffff7g43/dg177/8ffeeg29/",
  "efefffffdfffeg217/bg17/bg41/dg23/bg60/dfbg17/bbfefeg22/cfffffeffefffffff7ffffffcg10/7g",
  "18/eebg26/7f7bfff5dffffdg47/7g10/ddffffddffffff7g11/7fffff7g16/75g70/7g23/effff7g23/7g",
  "11/7g20/bffffffff7ffbfffeffffccg22/cfffeg20/dfffffeg17/effeg55/dg150/6g65/6g24/7g45/df",
  "fffffffeg40/7g45/7f7g41/efff7ffffff6fbfff6fbg15/7fbg39/4g11/cfbg11/bg41/bg15/7g36/7g10",
  "/5g17/5ffffff7g11/7g83/dg31/bfffffbfffffff7f7g13/bg17/bfff7fbg15/dg15/bg17/afffff9g47/",
  "5f5g53/dg10/7fbg23/bffbg12/7g17/7ffffbfffff7g42/7fbg27/cdg29/cg22/cg17/dfffffedag11/bg",
  "14/aeefffffdg24/bg298/7bg14/3ffbg14/bfffbg17/bg31/7g14/bg16/7g165/ef7g15/7g47/dfffff4g",
  "15/bg199/dg17/7fffffdg36/5g10/5g11/7g196/"]

/-- Packed bitset 27 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask27 : Nat := sunMask% [
  "g164/eg41/effeffeffffffffefff7fcg47/effeg34/3g17/bg53/bg11/7g199/dg23/7g15/7fff6g13/7f",
  "ff6g13/7fff7g33/cfffffdg169/6g37/efffefefffffffffeg41/eg13/eg157/dfff9g17/bg25/dg15/df",
  "ffffdfffffdg11/bg49/dg25/6fffffffffeg19/bfffdfffffff2g17/5g11/7fff7g11/6f7fffffag27/dg",
  "53/7fffffffbf9fffffdfffffbf5fffffffffbfff3fbf7fffffffffbf7f3fff7g13/bfdfdfffdg23/7eg26",
  "/bg13/7ffffffeffbf7fff7g19/7fff7fffffff7fff7fffff8g19/7ffffffeffff9g27/cg15/efcfffffff",
  "eeg16/eeffeg35/dg13/dfffffdg150/eg40/bf7g11/7fffffffffbeg24/7fffbg97/eg39/7f7g15/7f6g2",
  "3/efffff7g11/6g35/7fffffefffff7g35/7g41/cfffffdg165/5fff7g41/bfffffbf5fff7f7f7f7g29/3f",
  "ff7g11/7fffdfdg15/bg49/5g21/5f5g53/dg51/bg29/7g72/edg17/dg10/eg18/dg16/eg22/bfffffbg11",
  "/ag331/7g15/3g17/bfff7g13/3fffffbg29/7f7g11/7g17/7g23/7fffffffff7fff5g11/dfffffffff7f7",
  "fffffdfff5fffbfff3fffffdf7fffff7g11/3fff3g13/3fff3g37/ef7fffffffff5fffff7g31/7g15/dfff",
  "ff4g66/effffaeg11/eg11/eg28/3fffff9fffffdfffff9g11/3fffff7g11/2g23/dg17/dg15/7f7g41/dg",
  "11/5fff7fffffff7g41/dg154/"]

/-- Packed bitset 28 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask28 : Nat := sunMask% [
  "g170/7g30/7fffffffaff6ffbff7ffeffeffeg32/77fbg11/effe7g10/7g22/bffbbffffbbfffffffb7ff7",
  "g17/3g13/b77g11/7b3fbg18/77g17/7bffff7g148/7g13/eefffffffefffeffffeefffffffe76eg15/7ff",
  "7g13/6f7fffffffff7fffff6ffe7g28/eefffffff7f7g10/dg23/cg11/eg11/efffffdfffffeg11/eg29/e",
  "g23/eg26/eg13/cffeeg29/efeffeffeg62/eg158/aeebeg13/affaeffffbg20/eefffffdefffddfbffecf",
  "fefffeeeg10/bffeeeeeffffffffefag14/dffeg20/377b3fffefafffffffb7fbbfbcefafffffffeeefeff",
  "fffffa67f3ff5ff2fffffff77fffffcffefffffff7g17/3eeb3g25/7f7ffff5dbfffdg48/dfbff7ff3f9df",
  "bfff7ff7fb5dfffffffffbfff3fbfff7fffffffbffb3ff7dbffffffffdffb7fffdbfffffffffedbg10/ebe",
  "g14/efaffffffffe66eeg17/effefbff7fff7g19/6e6e6g10/e7fffdbffffffff7f7affff4eff7f7ffffef",
  "fffccffefffffefffffffefffefddffeffffffffeffeg14/dffffdg11/eeefeg47/eg158/6g13/eg38/bfd",
  "fffffcffff6g10/9ecg11/7ffffeeeg16/5fffffffffdfffffff7fff5g15/7g13/7ffeffdg13/6e7g19/df",
  "ffffffff7g13/7f7g33/7fffffff6fff5g152/bfffffbg23/bg35/bg23/bg17/bg48/bg14/dffbg20/77fb",
  "ff5g10/7fff7f7f7f7g11/bg17/3fff5fbfffffff5fff7fff5fffff5fffffffff1g17/6g17/ef6efffffff",
  "fbf5fffffcffffffeffffffff5f4eg16/6eg29/effff5g10/7ffff7f7g16/7ffffbg12/7g17/7ffffbffff",
  "f7g42/77fffffffff7f7g16/ddg12/affffffff77ffffafeg10/7g10/ag11/b7faff75fffff74affffffff",
  "bf7bff7feeffffffffafeffff77fffffffff7f7fffffffff5g294/dfffff5fb7ffffbffffffff3ffbg14/b",
  "g11/bffffff7ff7ffdfbg26/7fff7g10/bg14/dfff7g14/5dfff75fbfffffbbg10/bbffdg11/77f7ffffff",
  "fff5f7fffff3ff5ffbf77ff7f75ff7g13/7f7f7g49/6f7f7fffffbfffffff7g17/efffbg29/7f4f7f7g11/",
  "bf6f7f7g15/7g28/7fbff15fb3fffffbg13/9dffbg23/7fffff3g13/3ffb7fffffff3ffbbf7fff7g11/3ff",
  "7g10/5ffffffffbff7ffffff5ffff5fff7g13/7fffffddg26/7fffff7fd5g10/5fff7fffffff7fffffffff",
  "7g11/7g174/"]

/-- Packed bitset 29 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask29 : Nat := sunMask% [
  "g170/7g41/7g11/effeg32/7g14/effeg11/7g22/bg17/b7ff7g31/bg36/7g200/effffeg10/eeg53/e7g5",
  "0/dg23/dg128/eg13/dffeg32/effeg224/efffeg16/eeg32/dg11/cg23/efeeg10/eg39/7ff7g14/7ffff",
  "feeg10/eefeffffffff7ff7ff7ff6ffffffff7fffffeffefffffff7g17/7eef7g25/7ffffff5fbfffdg50/",
  "bff7ff3ffffffff7ffffbg17/bfff7g14/7fbg11/b7ffffbfffffffffefbg12/eg14/efafffffffff6eeeg",
  "17/eg31/7eee7g10/e7fffdbffffffff7ffbffffceff7ffffffeffffccffefffffefffffffefffefddg29/",
  "dg16/eeefeg47/eg158/7g65/7g10/9fdg57/5g15/7g16/eg16/ee7g43/7g35/7fffffffefff5g324/dg84",
  "/dg17/dfffffdfffffffffdg55/dg15/dg55/dg10/7g23/7g143/7g17/7g23/7g11/7fbg14/7g29/7g306/",
  "dfffff5fffffffbffffffffbffbg14/bg18/7fffffffbg26/7g54/7g19/bbg14/7ff7g11/7fffff3ff7g10",
  "/75ff7g13/7fff7g89/bg31/4fff7g11/bg199/dg51/7fffff7g13/5fff7fffffff7g21/7g174/"]

/-- Packed bitset 30 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask30 : Nat := sunMask% [
  "g170/7g38/eff6fffff7ffefffffeg32/77g13/effe7g33/bffbfffffbffffffffb7g36/7g12/bffbg18/7",
  "7g17/7bffff7g148/7g22/efffeffffefffffffff77g16/7g16/6f7fffffffff7fffff7g41/7f7g177/cff",
  "eg30/efeg68/eg158/aeefeg13/affeeg33/efffdffffffcffeffffeeg28/eg17/eg23/bg17/bbffeeg21/",
  "eeffbfffffefffffff7ffffffeg10/7g18/eebbg25/7f7ffff5dffffdg53/7ffffddg47/7dg28/edbg39/7",
  "7g22/effff7g23/7e6g17/dg12/affffffff7f7ffffeffffccffeg13/efffefddg47/effeg206/6g65/6g2",
  "4/7ffffeeg17/5g17/7g53/7g45/7f7g41/6fff7g324/dg23/7ffbff7g10/7fffff7f7g13/bg17/bfff5fb",
  "g15/dfffffdfffffffff9g17/6g19/7fffffffffbg23/5f7eg47/effff5g10/7g23/7g17/7g22/bfffff7g",
  "42/7g52/77ffffbg12/7g10/bg12/7ffff75ffffff5bg10/7bg14/bffffff77g21/7g302/bg14/3ffbg14/",
  "bg53/7g14/bg33/5dffff7fbg17/bbg14/77g19/bff5ffbf7g23/7f7g51/eg17/7g53/4g15/bf7g197/dg1",
  "7/7fffffddg34/d5g10/5g11/7g196/"]

/-- Packed bitset 31 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask31 : Nat := sunMask% [
  "g170/7g41/6ffbff7fffffeffeg32/7g29/7g22/bg17/b7g52/bg18/7g196/efffeffffefffffffff7eeg1",
  "5/7ff7g13/eg20/e7g217/cffeg30/efeffeffeg62/eg158/eeffeg13/affeeg26/efffffdffffdfffffec",
  "ffeg34/eg42/7g20/eefffffffffeeefefffffffeeffffffff6g14/eg10/7g18/eef7g25/7ffffff7fffff",
  "dg53/7ff7fddg47/7g14/7g14/efbg39/7eeg21/efbff7g23/7efeg11/effffdg12/bffffffff7ffffffef",
  "fffccffeg13/efffefddg29/dffffdg12/effeg47/eg158/7g65/7g48/dg37/7g16/eg16/ee7g29/7g13/7",
  "g43/efff7g324/dg84/dg17/dfffffdfffffffffdg17/eg17/efeeffffffffbfffffffcg15/dffeg17/eg2",
  "9/effffdg10/7g23/7g17/7g22/bg102/7g17/7g10/bg11/b7ffff77fffff7fbg56/7g438/5fffff5fbg18",
  "/bg14/7ff7g17/3ff5ffbf77ff7g19/7fff7g49/eg71/4fff7g11/bf7fff7g188/dffffdg57/7fddg10/5f",
  "ff7fffffff7g21/7g174/"]

/-- Packed bitset 32 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask32 : Nat := sunMask% [
  "g170/7g38/aff7ffbff7fffffeffeg32/7g14/effeg11/7g22/bffbbffffbffffffffb7ff7g31/bg15/bfb",
  "g18/7g19/bg180/effffefffffffff7g56/7g217/dffeg30/efeg68/eg158/efeg52/deg10/cg37/eg17/e",
  "g45/eeg22/eff7fffff6g14/effefffffff7g18/eef7g25/7ffffff5fbfffdg50/bff7ff3fbg11/bg15/7f",
  "bg11/bffb3ff7fbg11/b7ffffbfffffffffeg41/7g52/7eeg17/dbg11/bffffcfff7ffffffeffffccg16/e",
  "fffefddg29/dg16/eeffeg206/7g65/7g48/dg21/5g32/eg18/7g43/7g43/efff7g324/dg23/7fffff7g72",
  "/dfffffdg27/eg37/dg15/dfdeg16/eg30/effffdg10/7g23/7g17/7g17/7ffffbg48/7g29/dg23/7g41/7",
  "fffffdfffffffbg14/7g11/bg29/dg302/bg14/bffbg14/bg21/7g31/7g14/bg18/7g20/7fbg17/bbffdg1",
  "1/7ff7g11/7fffff3ff7ffbfffffff7dff7g13/7fff7g49/eg71/4fff7g11/bg194/5ffffdg23/ddg32/7g",
  "13/5fff7fffffff7g196/"]

/-- Packed bitset 33 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask33 : Nat := sunMask% [
  "g144/effdffffffffafefff6f6fff7f7ffbg18/6ffdffaf6fffbfedf82f6ff97fffffafedfcff6ffa3f7ff",
  "fefeffefffffdffffffaffdfffffffe3ffffaff6dff3ffdff717fff366fffb97ff17feff53afffabfeffcf",
  "ffffff86fff3ffff9ffffff3fffff7cfffdfffffff9fffff26ff17f7ff3bfeffefffffff6eff7757ffffff",
  "ff5befffaffefff3dffff666fff666effafeff56deff4ffffffffeffcffffffb9efff3ffffd6feffffffef",
  "cg14/effff2fef63ffff7e6fefebffffd3feef7a9fffff7fff5a6fff6f56efff5ffff6f7fffff7ffffffff",
  "f6f7dfceffffeeffcfeffffff7f7eg14/ef7ff46g11/effffeffffff7f7ff7effff6fffdfdfffff7ff7dff",
  "fffeff7ffff7ff7efffffdg147/ag11/afff9fffff4fafffefffffcg25/afffafefffffeg11/afff8g17/d",
  "feg15/7fefff7feg155/9fdffffffffbffffffdfdfdbg26/dfffffdfdf9fdfdbdfffffdg11/bfffdfbffff",
  "bbfffffdfffdffffffb9fdfffdfffdbffffffffdffffffffeaedffbfffffa26ef267fff63f7fffafecfeff",
  "ffffba6cfa3ffffbff6df5226ff02ffffd7fffffe6eff4f26ff4777fffa6fefefffdfd62eef767fdfffffc",
  "fdg12/3ffffff57dffffffffb57ff3f57ff7g36/b77ff3b97ffffdfffff1fdfffffdfbb3fff3f3fffff9ff",
  "fbf3fff3f37ffffffdf7f7fff3fdfdffbdfffffdeffff7fffff5fef1f7eg14/dfffffffd6effffeef8ffff",
  "fff5feffffeff9fdeg10/76ef3f77ff7f7eef7fdfff9f7fffff57ffffffef4f7fffff57efff7ffffeaefff",
  "bfffffafeff8ffffffaefffaeffefcffffffffeffabfeef8ffeff9ecefffb9fff9fdffffbaeefef8fefabb",
  "g22/abg17/dffffbdg148/737fff37ffffbf7ffb777g21/3b7fffbffffbff7fff7f7fff3b7ffbffffffbbf",
  "fffff7ffb3f7ffbbbg28/3ffffbf7ffff77fffffdefff7f6ffff76efefdeffc7ffffeffeffcffffffffeef",
  "effeefc7ffffd756eff7d7ffd7deffff5fffdfdeefc77ffffffeffefdfffd77fefffffffffdffff77fffff",
  "56effffffff6afdfffffefffffff877ffff3ffffbeffdfcffffff7efcfeg18/2afff96fffffe2fffcf2fef",
  "af3g10/bbfff9ffffff33fffff6fefefffffffffcff7ffdffeffdffffefffefeffaffedfeafeffaeffffef",
  "fffffffeffaefffffffeffbbffdfbafefffefefffefedfefffdfabffffbafeffebffffbafeffbg12/affff",
  "affedffbffffff5g11/d7ff3f77ff7g38/7ff7fd7ffbfdfffff7fff7f57df3fffffbfffffffdfffbfffff3",
  "f7fffff5fff7f7fff7fdfdfffffdff70fdff37ffffb2fefffdfdg20/7cfffffffeff3fffff3ffdffb9g11/",
  "1fcfff3fdfffffffff2feffbdffffbfffffb9fdfffeffff36fffff5fdfffffffff27ffff6eefff26effff6",
  "fffff6g16/b6eg10/6ffff76ffffa6g10/beefffffffff37ffff3eefffbfffff3fffffb7ffffffefffffff",
  "ff77efffffffff5g10/bb7ffff7ffff7f7fffbg23/bg13/7fff7dffffb9fffff57fffffffffb3ffffbffff",
  "fbbfffff97fffffffff77g10/3g149/757dffb77fffb17ff1ffffffff7ffbg13/dffff7ffdfdfffdf1f17d",
  "f5f97ff9ffffffb9fdf5g18/bdfdf9b3fff7717dfffffdfd37fffff5ffff35fdffe3ffffbfffffaffffce7",
  "ffffebfffeg30/a2fff6eag17/2fffcffffffa2ffffbffffff6fff7fffffffefffeeefff6f6g11/3fdff77",
  "7ffffb7ff1777df57f7ffbfffffdffffffff7dffffffff7f7df57bfff3g13/7fdfff7fdf1f3fff3f3fff7f",
  "bfff9f3fff3fffffff7g12/7fff77fdfff4fffff6fffffffff0f5fffdfafffag37/8fffffdfffff8fff4f3",
  "fff3fffffffefffefffffdfffffff1fffff5fff5fffffff7fffff7ffff626fff366fffb17ff1efefffffff",
  "ffbffffdffffff3f6fff6feeff2f6ff5207ef1ffffffecefffe8fef7f8fef9b37ffbe6eeffbdfff93ffef3",
  "2f7ffffcfff567fff7f47effffffff7f7dff777fffff7ff7777ff77f7ffffffdg11/dff7fffff7ffdf775f",
  "df7fdg11/5fff7ffffff777g15/77g11/7fff7fffffff5fdfffffdg146/"]

/-- Packed bitset 34 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask34 : Nat := sunMask% [
  "g144/effdffffffffafefff6f6fff7f7ffbg18/6ffdffaf6fffbfedf82f6ff97fffffafedfcff6ffa3f7ff",
  "fefeffefffffdffffffaffdfffffffe3ffffaff6dff3ffdff717fff366fffb17ff17feff53afffabfeffcf",
  "ffffff86fff3ffff9ffffff3fffff7cfffdfffffff9fffff26ff17f7ff3bfeffefffffff6eff7757ffffff",
  "ff5befffaffefff3dffff666fff666effafeff56deff4ffffffffeffcffffffb9efff3ffffd6feffffffef",
  "cg14/effff2fef63ffff7e6fefebffffd3feef7a9fffff7fff5a6fff6f56efff5ffff6f7fffff7ffffffff",
  "f6f7dfceffffeeffcfeffffff7f7eg14/6f7ff46g11/effffeffffff7f7ff7effff6fffdfdfffff7ff7dff",
  "fffeff7ffff7ff7efffffdg147/ag11/afff9fffff4fafffefffffcg25/afffafefffffeg11/afff8g17/d",
  "feg15/7fefff7feg155/9fdffffffffbffffffdfdfdbg26/dfffffdfdf9fdfdbdfffffdg11/bfffdfbffff",
  "bbfffffdfffdffffffb9fdfffdfffdbffffffffdffffffffeaedffbfffffa26ef267fff63f7fffafecfeff",
  "ffffba6cfa3ffffbff6df5226ff02ffffd7fffffe6eff4f26ff4777fffa6fefefffdfd62eef767fdfffffc",
  "fdg12/3ffffff57dffffffffb57ff3f57ff7g36/b77ff3b97ffffdfffff1fdfffffdfbb3fff3f3fffff9ff",
  "fbf3fff3f37ffffffdf7f7fff3fdfdffbdfffffdeffff7fffff5fef1f7eg14/dfffffffd6effffeef8ffff",
  "fff5feffffeff9fdeg10/76ef3f77ff7f7eef7fdfff9f7fffff57ffffffef4f7fffff57efff7ffffeaefff",
  "bfffffafeff8ffffffaefffaeffefcffffffffeffabfeef8ffeff9ecefffb9fff9fdffffbaeefef8fefabb",
  "g22/abg17/dffffbdg148/737fff37ffffbf7ffb777g21/3b7fffbffffbff7fff777fff3b7ffbffffffbbf",
  "fffff7ffb3f7ffbbbg28/3ffffbf7ffff77fffffdefff7f6ffff76efefdeffc7ffffeffeffcffffffffeef",
  "effeefc7ffffd756eff7d7ffd7deffff5fffdfdeefc77ffffffeffefdfffd77fefffffffffdffff77fffff",
  "56effffffff6afdfffffefffffff877ffff3ffffbeffdfcffffff7efcfeg18/2afff96fffffe2fffcf2fef",
  "af3g10/bbfff9ffffff33fffff6fefefffffffffcff7ffdffeffdffffefffefeffaffedfeafeffaeffffef",
  "fffffffeffaefffffffeffbbffdfbafefffefefffefedfefffdfabffffbafeffebffffbafeffbg12/affff",
  "affedffbffffff5g11/57ff3f77ff7g38/7ff7fd7ffbfdfffff7fff7f57df3fffffbfffffffdfffbfffff3",
  "f7fffff5fff7f7fff7fdfdfffffdff70fdff37ffffb2fefffdfdg20/7cfffffffeff3fffff3ffdff39g11/",
  "1fcfff3fdfffffffff2feffbdffffbfffffb9fdfffeffff36fffff5fdfffffffff27ffff6eefff26effff6",
  "fffff6g16/b6eg10/6ffff76ffffa6g10/beefffffffff37ffff3eefffbfffff3fffffb7ffffffefffffff",
  "ff77efffffffff5g10/bb7ffff7ffff7f7fffbg23/bg13/7fff7dffffb9fffff57fffffffffb3ffffbffff",
  "fbbfffff97fffffffff77g10/3g149/757dff377fffb17ff1ffffffff7ffbg13/dffff7ffdfdfffdf1f17d",
  "f5f97ff9ffffffb1fdf5g18/bdfdf9b3fff7717dfffffdfd37fffff5ffff35fdffe3ffffbfffffaffffce7",
  "ffffebfffeg30/a2fff6eag17/2fffcffffffa2ffffbffffff6fff7fffffffefffeeefff6f6g11/3fdff77",
  "7ffff37ff1777df57f7ffbfffffdffffffff7dffffffff7f7df57bfff3g13/7fdfff7fdf173fff3f3fff7f",
  "bfff973fff3fffffff7g12/7fff77fdfff4fffff6fffffffff0f5fffdfafffag37/8fffffdfffff0fff4f3",
  "fff3fffffffefffefffffdfffffff1fffff5fff5fffffff7fffff7ffff626fff366fffb17ff1efefffffff",
  "ffbffffdffffff3f6fff6feeff2f6ff5207ef1ffffffecefffe0fef7f8fef9337ffbe6eeffbdfff93ffef3",
  "2f7ffffcfff567fff7f47effffffff7f7dff777fffff7ff7777ff77f7ffffffdg11/dff7fffff7ffdf775f",
  "df7fdg11/5fff7ffffff777g15/77g11/7fff7fffffff5fdfffffdg146/"]

/-- Packed bitset 35 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask35 : Nat := sunMask% [
  "g147/dffffffffefffffeg32/dg13/eg15/dfdg12/effffeg33/dfffffdg27/eg17/bg23/eg11/bfffffeg",
  "23/eg178/eg17/effdfeefffffeffeg26/effff6eg29/effff6g33/efffffdg163/dfffff7fafffffffffc",
  "g25/efffefeg17/efffcg43/eg298/effdffbffffffefefee7fff63fffffaffefeffffffbfffff7ffffbff",
  "fff5g19/7fffffefff577ffffaffeffffffff6ffef76ffdg20/3ffffffffdfffffffffdfffff5fff7g37/7",
  "fffbb9g11/3fdfffffdffb3fff3f3fffffffffbf7fff7g19/dfdffbdg11/7fffffdfffdf7g33/8fffffff7",
  "fffffffffbg17/7f7fff7fffff7fffffbf7g23/dg27/eg17/cg15/efcfffffdfeg17/afffffefefeg43/df",
  "ffffdg148/7fffffbg12/7g22/3bffffbg41/3fffffbbg40/77g10/7ffffffffeg35/eff7g11/7dg17/dfe",
  "ff77g16/77feg21/dg10/6ffdfffffeg14/3fffffeg35/6g20/eg14/bg11/3g20/cff7ffdfffffdg17/dff",
  "bg22/bg11/bffffffbg14/dffffffffbffffbbfffffbffffbg30/bg18/dfffff7fff7g47/bfffffff7ffff",
  "fdfdf7fffffbg11/bfffff3g19/dfdfffffdffffffffb7fffffeg37/effbg11/b9g11/5fdfffffdg45/dfd",
  "g15/6fefffefeg27/bg23/eg11/bg19/efffffffff3g58/7fffffbg23/bg24/9fffffdg10/b3ffffbfffff",
  "bbg28/3g310/dg43/3fffffbg29/7g11/7fff7g36/77fffffffffdf7fff57g10/dg18/7ffff5fbfff3g13/",
  "7fffffffdfdf3fff3g11/bf3fff3g37/6fffffffffcf5g59/dg17/efffeg42/6fffffb6fffffdffffeg23/",
  "3fffff6fffff3ffff7e3fff3g13/9g10/b3fffbe6ffffbffffb3ffff36g18/cg10/7fffff77g15/77g23/7",
  "fffff7ffff7f7fffffdg11/5fff7ffffff77g16/77g23/dg154/"]

/-- Packed bitset 36 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask36 : Nat := sunMask% [
  "g158/eg11/7g35/effaff7ffbffffffffeffcg14/eg18/dg13/eff6dfffffdffff7g17/eff7fafffbg13/b",
  "7g22/eg11/bfffff37ff3fffff3g13/eeff7ff7g17/eg173/7ffefffffefffefeffffffff7g17/7ff6g35/",
  "6g29/7ff7efffffdg159/bfff9fffff6g11/eg25/afffafefffffeg11/bg45/7feg271/dg39/eeffef7fff",
  "6ff7fffffecfeg20/6ff7f66ff6g13/7eff4f77ff7f7g17/7eef7fffdg28/7g10/dffffff7ff7g38/7ffbf",
  "bfffffdfffffbfdfffffffbfbfff3fbfffffffffbfbfff3ff7g14/7fffdg10/effff7fffffdfef9f7eg23/",
  "7g16/7fefffffffbfdg12/7ff3f7fff7f7eef7fffffbf7g23/77efff7ffffffeg11/effeg17/eg25/eeg16",
  "/eeffeg55/dg150/7g14/bf7g36/7g11/7ffbg14/7ffbfffffbg37/7fffff7g89/dfffff7g41/7feg17/eg",
  "125/cfffffdg10/effffffffbffeg26/bffffffffeffbg14/efffffedfffffdfbfffffbg11/bffeg23/eg7",
  "1/7g23/7dg47/dfffffdfffffffff7fffffbg53/bg11/5fdfffffdg45/7fdg10/7ffff7fffffbffffff7ff",
  "fff7g16/b7g11/7ffff77ffffb7g40/3ffffff7g17/7g22/bg12/7g41/7ffffdg12/7g10/3g11/bg339/cf",
  "7fffffbfffeg31/2fff6fag17/3g23/eg21/6f6g17/77ffffffff9g11/bg14/7g14/7fffff3g13/7fffff7",
  "fff3fffffff7fff7fffffbg26/7g16/6fffffffff8f7fffffefffeg43/dfffffcg17/efffeg44/6ffff66f",
  "fff9fffbffeg38/7f3fff3fffffffceffffafffffffffbf3fffbf6effffffffbfffff3ff7g16/67g11/7ff",
  "ff7g12/7ff7ff7g34/7fff7g13/5fff7fffffff7g41/7g154/"]

/-- Packed bitset 37 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask37 : Nat := sunMask% [
  "33f3b722ff2232f666f2f223fff22ff3f2f222f23af3f6a3b3fb3773fb3b2affb2ffffff23ff23aefaafa2",
  "f2f637f33333f337fafaaf22f22222ff2f2af22a26fb2fffffff2ffa6efbfbbff3f3f3f6f626f2f623fff2",
  "2ffafaaff2f222f2f6a3f3ffb7f2fa22g13/bf333fefafff2fa22f3f222f2ff66fffffff2f222f2ff2ff2f",
  "663f2f32g10/af6bbffbbabfffbabffaffbffabefffefebffaaabffaabbffafbbffbg19/afffabafffaffb",
  "ffaaabfffafffffffbffafabffaeefffefbbffafabffafffffffafffeebbf337eaf222bff737faf22ffffa",
  "afaaff22bbf733baf6a3ffffffaafa22affabaffffffaafa23aeffafaaf222abf266aaf2febafaafaaf222",
  "abff2fbbfbbbaafb2g10/e66ffff7fbff3bbaff626fff223aff22fffffffaff232bffea3fffa26affa22af",
  "f232ffffffefff67bffbbfaff232aff222bff377bff23ffff222afff2fbff333aff33fffffffaffa66bbff",
  "fb22fff3g11/32fffff3afff2a2fff2f2g10/32fff3g12/a2fff3beffff22fff223fff2f2fff6baffff22f",
  "ff222ffff2afff2f2g16/3bf7f36ff666bbfffff7f777affeef22f6622ff66336f6e3a2ff7623fe622af6f",
  "affffff3ff6f3aefeef7ff77323f662a2fee63af66f66f662ffffff66f76666f76fffffff2fff66g432/3b",
  "f33333f33333f737f7f777bff73f3ff33333f33373f7b3f3fb7f33fb33f3f33g16/bbf33fbf3f3f3333bf3",
  "3f7ff77f33f333b3ff3f3bf333bbfbbfffffff3ffb7733ff3ba2fffa26ff2ff2ff2f6fff6feaffaaaaffaa",
  "33ffbbafff2effffff22ff3affffff22ff2bbfffbf22ff2a3bff7ff3ff2e3affffa2ff2af6ff6f2aff2a3f",
  "ff2g13/33ffb322ffb222ffa6ffffa32fffaffffffff3ffb772ffa3a2ffaf62ffa222ffb6ffffff23ffa3a",
  "effafa3ffa2abffaag18/aaffafa3ffa3g12/2fffe637f37bffffff22f66ef2f26b2ff26f33fb7bf6f6fff",
  "affeba2fa6effffff2af27afffffff3f26bfefaef32f2eag12/3af26f22f26fafff7fffffff33ff7ffffff",
  "f6ffe6eg144/bffffbaffaeaaffeeefffaebaffeefffffffaffaefbffeebaffaeebffaeag12/affaebaffa",
  "efaffaeaaffaeffffaeefffeefaffaeaafffffaffaebaffbefffffffaffaef33ff3322ff263afff7f2ff63",
  "afff2fffffff22ff2277fff7a2ff262fff2f26ff32ffffff22ff23aeffffaaffaa23ff22ffffffbaffaf27",
  "ff2226ff2f32ff2222g10/2fff6633f73762f2af2ff676f2f2a3aff2bf66f67632f222ffffffa2faa6ffff",
  "fff2f2baffffffa2fff3fefeefffffff23f22a22f22e3af22f22f2f222ff2f33f33322f72fffffff2ffa77",
  "f3fb33f2ff32f2ff36faf233fff2fff3f232f2f372f2f6b3f2fa36fafabffff232fffffff3f233fefebff2",
  "f232f3f632g13/6f676faffbff2f672f2f33g12/677f7773bf3f337f73ff3f3333fff3fffffff33f33333f",
  "fb3fbfb3733fb3333f333ffffff33f333bffbbf33f33b33f33333f3373bf37f33ff3333ff3f33f33333f33",
  "fffffff3fff77bffbbbaffabafffffffffeefaffaafafffeaaffaaabffeabaffaaebffaaaeffabaffffffa",
  "ffaebaffaafaffbfaaffaaefffffffffaafaffaaabfffbfaffababffbffffffffaffbee3ff373ffffff66f",
  "666f2f223eff66f22f22222f2f233ffa7b2fa2f22fa22g12/22f223aeffaf22f222ffffff62f22f3af62f3",
  "3f3332aff2ff2f22222f3ag13/33f33322f22233f737fefaab2fff2fa2f62222f2623ff6a3a3fb262afa3a",
  "e2f632ffffff22f6abaeffaf66f666f3f222ffffff7af2ff26f22223ff2f22f22223f3ag13/bbffbba2f63",
  "faafeaef2f62faff62faff666b3f733b2f6a3a2fe26f3ff33a3f672ffffffa2fe23fefeafa2f62ba3f622a",
  "ff6f6baf62ff6f666a2ff2fa2f722f2f72g13/bbfffbfff373g15/77fbbf373fff777fbfffbbbfbfffffff",
  "fbbf3fbffffffbbf773bffbffbbf3f3ffffffbbff7fbbf37fbbf373bbff7fbbfbfbg12/bffbf7ffffff32f",
  "26f67f666f2f273aff26f22f26222f26236f6efffffff2ffe6222f27ag12/aefaef6ff26223f262ffffff7",
  "af26f23f662f2ff6f32f262aaffefffffff2ffae673f3f3eafbea72fff6f3f3736ff2fff2f26666f66673f",
  "ee3e2fe6e66fe6662f27affffff62f663ffffff63f26263f2fa63fa6e7eff6f73fff36aff6f62f3e266f76",
  "fffffff6ffa6633f33b26f22a32f63efff22baffaaf33f33b22f2fa32f6bba2faae2ffa2a22f23g13/affa",
  "ff26fa2f67f76e33f33f7ef66ff2f2aaaeffaf22f73a22f32fffffff2ffa6ebff3b32ff2a22ff6a6fff2a3",
  "2ff2afffffff2ff6a23ff6e3affaaf3ffba22ff3b6ffffff3ff3b3effeefffffff3ff2b22ff2a6ffffff3f",
  "f3ffafffaf2ff2a32ff3ffffffff6fffe637ff3326f62226f626f6f623aff62ff6f63226f632fffffff6fe",
  "ff26fe2226f632ffffffaefeabeefeaf37f73337f632f6f62f3ef62f66f626a7ff2f26f62266ff2fffffff",
  "2ffee7"]

/-- Packed bitset 38 in the quad geo8r03pos x certificate. -/
noncomputable def certificateQuadGeo8R03PosXMask38 : Nat := sunMask% [
  "33f33322ff2222f626f2f223fff22ff2f2f222f232f2f6a3b3fb3733fb3322ff32ffffff22ff23aefaaf22",
  "f2f233f33333f337bafaaf22f22222ff2f22f22222f32fffffff2ffa66fbfbbff3f3f3f2f626f2f223fff2",
  "2ffafaaff2f222f2f6a3f3fb37f2fa22g13/3f333fefafff2f222f3f222f2ff26fffffff2f222f2ff2ff2f",
  "223f2f32g10/af6bbffbbabfffbabffaffbffabefffefabffaaabffaabbffabbbffbg19/afffabafffaffb",
  "ffaaabfffafffffffbffafabffaaefffefabffababffafffffffafffeebbf333aaf222bff737faf22ffffa",
  "afaaff22bbf333baf6a3ffffffaafa22affabaffffffaaf223aeffafaaf222abf222aaf2f6bafaafaaf222",
  "aaff2fbbfbbbaaf32g10/e66ffff7fbff333aff626fff223aff22fffffffaff232bff6a3fffa26affa22af",
  "f232ffffffefff67bffbbfaff232aff222bff337bff23ffff222afff2fbff333aff33fffffffaffa66bbff",
  "fb22fff3g11/32fffff22fff222fff2f2g10/22fff3g12/22fff3aeffff22fff223fff2f2fff63affff22f",
  "ff222ffff22fff2f2g16/33f7736ff666bbfffff7f777affeef22f6622ff66332f6e3a2ff7622fe6222f6f",
  "2ffffff2ff6f3aefeef3ff77323f66222f6663af66f22f662ffffff66f66666f76fffffff2fff66g432/33",
  "f33333f33333f737f7f7773ff33f3ff33333f33333f7b3f3fb3f33fb33f3f33g16/bbf33f3f3f3f33333f3",
  "3f7ff77f33f33333ff3f33f333bbfbbfffffff3ffb7733ff3b22fffa22ff2ff2ff2f6fff6faaffaaaaffaa",
  "33ffbbafff2effffff22ff3affffff22ff2bbfffbf22ff2a33ff3bf2ff2e3affff22ff2af2ff2f22ff2a2f",
  "ff2g13/33ffb322ffa222ffa6ffffa32fffaffffffff3ffb332ffa3a2ffaf22ffa222ffb2ffffff22ffa3a",
  "effaf22ffa2abffaag18/aaffaf22ffa3g12/2fffe633f37bffffff22f66ef2f26b2ff26f33f37bf6f6fff",
  "afeeba2fa6effffff22f27afffffff2f26bfefaef22f26ag12/3af26f22f26f2fff7fffffff33ff7ffffff",
  "f6ffe6eg144/bffbfbaffaeaaffeeefffaebaffaefffffffaffaefbffeebaffaeeaffaeag12/affaebaffa",
  "efaffaeaaffaeffffaeefffeefaffaeaafffffaffaebaffbefffffffaffaef33ff3322ff2222fff7f2ff23",
  "2fff2fffffff22ff2276fff7a2ff262fff2f22ff32ffffff22ff23aeffffaaffaa23ff22ffffffbaffaf22",
  "ff2222ff2f22ff2222g10/2fff6633f33322f22f2ff636f2f2232ff23f66f67622f222ffffffa2fa26ffff",
  "fff2f232ffffff22fff3eefeefffffff23f22222f2263af22f22f2f222ff2f33f33322f32fffffff2ffa77",
  "f3f333f2ff32f2ff36f2f233fff2fff2f232f2f232f2f6b3f2fa36fafabffff232fffffff2f233fefabff2",
  "f232f3f232g13/6f676faffbff2f232f2f33g11/7677f77733f3f333f73ff3f3333fff3fffffff33f33333",
  "ffb3f3fb3733fb3333f333ffffff33f333bffbbf33f33333f33333f3373bf33f33ff3333ff3f33f33333f3",
  "3fffffff3fff77bffbbbaffabafffffffffeefaffaafafffaaaffaaabffeabaffaaeaffaaaaffabaffffff",
  "affaabaffaafaffafaaffaaafffffffffaafaffaaabfffbfaffababffbbfffffffaffaee3ff333ffffff66",
  "f666f2f2236ff66f22f22222f2f232ffa3a2fa2f22fa22g12/22f223aeffaf22f222ffffff22f2273af22f",
  "33f33322ff2ff2f22222f32g13/33f33322f22233f737fafaab2fff2f22f22222f2223ff6a3a2fa2622fa3",
  "222f232ffffff22f223aeffaf66f666f3f222ffffff3af2ff22f22222ff2f22f22222f32g13/bbffbba2f6",
  "3faafeaef2f62faff62faff622b3f733b2f6a3a2fe26b3ff33a2f632ffffffa2f623fefeafa2f623a3f622",
  "aff6f6baf62fe6f666a2ff2fa2f622f2f72g13/bbfffbfff373g15/77fbbf373fff777fbfffbbbfb77ffff",
  "ffbbf3f3ffffffbbf373bffbffbbf3f3ffffffbbff7fbbf37fbbf373bbff7fbbfbfbg12/bffb77ffffff22",
  "f26f66f666f2f2732ff26f22f26222f26232f6efffffff2ffa6222f272g12/aefaef2ff26223f262ffffff",
  "3af26f22f262f2ff6f22f262aaffefffffff2ffa6673f373eafaea62f6f6f3f3736ff2fff2f26266f66672",
  "f6e3e2fa6666fe6662f272ffffff62f263fffbff62f26263f2f262f2667eff6f73ff7362ff6f62f26266f7",
  "6fffffff6ffa6633f33b22f22a22f63efff22baffaaf33f33b22f2fa32f6bba2fa2e2ffa2a22f23g13/aef",
  "aff22f22f67f66e33f33f7ef66ff2f22aaaffaf22f23a22f32fffffff2ffa6e3ff3b32ff2a22ff6a6fff2a",
  "32ff2afffffff2ff2a23ff6a3affaaf2ffaa22ff2b2ffffff3ff3b3effeefffffff2ff2b22ff2a6ffffff3",
  "ff3bf2fffaf2ff2a32ff3ffffffff6fffe637ff3326f62226f626f6f6232ff62ff6f63226f632fffffff6f",
  "eff26fe2226f632ffffffaefeabaefeaf37f73327f632f6f62f3ef62f26f62226ff2f26f62226ff2ffffff",
  "f2ffe67"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g4320/"])
private noncomputable def m2 : Nat := certificateQuadGeo8R03PosXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo8R03PosXMask1
private noncomputable def m2c450 : Nat := certificateQuadGeo8R03PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R03PosXMask3
private noncomputable def m3c0 : Nat := certificateQuadGeo8R03PosXMask4
private noncomputable def m4 : Nat := certificateQuadGeo8R03PosXMask5
private noncomputable def m5 : Nat := certificateQuadGeo8R03PosXMask6
private noncomputable def m6 : Nat := certificateQuadGeo8R03PosXMask7
private noncomputable def m7 : Nat := certificateQuadGeo8R03PosXMask8
private noncomputable def m8 : Nat := certificateQuadGeo8R03PosXMask9
private noncomputable def m9 : Nat := certificateQuadGeo8R03PosXMask10
private noncomputable def m10 : Nat := (sunMask% ["g4320/"])
private noncomputable def m11 : Nat := certificateQuadGeo8R03PosXMask11
private noncomputable def m12 : Nat := (sunMask% ["g4320/"])
private noncomputable def m13 : Nat := certificateQuadGeo8R03PosXMask12
private noncomputable def m13c0 : Nat := certificateQuadGeo8R03PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R03PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo8R03PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo8R03PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo8R03PosXMask17
private noncomputable def m18 : Nat := (sunMask% ["g4320/"])
private noncomputable def m19 : Nat := certificateQuadGeo8R03PosXMask18
private noncomputable def m19c0 : Nat := certificateQuadGeo8R03PosXMask19
private noncomputable def m19c450 : Nat := certificateQuadGeo8R03PosXMask20
private noncomputable def m20 : Nat := certificateQuadGeo8R03PosXMask21
private noncomputable def m21 : Nat := (sunMask% ["g4320/"])
private noncomputable def m22 : Nat := (sunMask% ["g4320/"])
private noncomputable def m23 : Nat := certificateQuadGeo8R03PosXMask22
private noncomputable def m24 : Nat := (sunMask% ["g4320/"])
private noncomputable def m25 : Nat := certificateQuadGeo8R03PosXMask23
private noncomputable def m26 : Nat := certificateQuadGeo8R03PosXMask24
private noncomputable def m27 : Nat := certificateQuadGeo8R03PosXMask25
private noncomputable def m28 : Nat := certificateQuadGeo8R03PosXMask26
private noncomputable def m29 : Nat := certificateQuadGeo8R03PosXMask27
private noncomputable def m30 : Nat := certificateQuadGeo8R03PosXMask28
private noncomputable def m31 : Nat := certificateQuadGeo8R03PosXMask29
private noncomputable def m32 : Nat := certificateQuadGeo8R03PosXMask30
private noncomputable def m33 : Nat := certificateQuadGeo8R03PosXMask31
private noncomputable def m34 : Nat := certificateQuadGeo8R03PosXMask32
private noncomputable def m35 : Nat := certificateQuadGeo8R03PosXMask33
private noncomputable def m35c0 : Nat := certificateQuadGeo8R03PosXMask34
private noncomputable def m36 : Nat := (sunMask% ["g4320/"])
private noncomputable def m37 : Nat := certificateQuadGeo8R03PosXMask35
private noncomputable def m38 : Nat := certificateQuadGeo8R03PosXMask36
private noncomputable def m39 : Nat := (sunMask% ["g4320/"])
private noncomputable def m40 : Nat := certificateQuadGeo8R03PosXMask37
private noncomputable def m40c0 : Nat := certificateQuadGeo8R03PosXMask38
private noncomputable def m41 : Nat := (sunMask% ["g4320/"])
private noncomputable def m42 : Nat := (sunMask% ["g4320/"])
private noncomputable def m43 : Nat := (sunMask% ["g4320/"])
private noncomputable def m44 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [9950]
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 24 30 m1 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [69608, 9975, 93926, 63110, 284600, 269587, 38835, 301749, 127362, 111516, 34494, 108346,
    107773, 115382, 34550, 293772, 38786, 293735, 103067, 266358, 199450, 298993, 103026, 128570,
    70011, 42639, 66881, 49305, 46036, 129683, 27146, 100703, 139311, 43707, 94460, 48515, 27119,
    287316, 70165, 125148, 222468, 243123, 10817, 333720, 109311, 27344, 150385, 293797, 27409,
    298984, 104294, 175748, 104357, 10525, 160772, 222483, 282321, 27439, 376004, 37762, 168409,
    27377, 45813, 37799, 199509, 208174, 107794, 235454, 250100, 100889, 199562, 208526, 53811,
    28027, 94901, 103337, 139883, 94785, 115807, 1070, 11110, 136336, 11732, 163058, 39470,
    104152, 255608, 187500, 222590, 1305, 163834, 124942, 302159, 37824, 12033, 104530, 254343,
    196111, 80478, 268155, 112214, 317534, 193493, 261050, 95549, 27956, 94741, 64658, 71504,
    95487, 2282, 28518, 291513, 64909, 27459, 259161, 269621, 139348, 36013, 64882, 39618, 169575,
    1173, 115810, 150989, 140323, 61817, 108377, 299123, 187050, 199246, 129928, 37882, 195356,
    101008, 28259, 280390, 12075, 35272, 64171, 35418, 129986, 53800, 1213, 198634, 43933, 272340,
    71002, 280366, 1739, 28397, 158405, 95414, 161522, 199781, 49948, 79720, 46117, 95391, 150616,
    40581, 282408, 46738, 54797, 44164, 299437, 62212, 176044, 36290, 317589, 151210, 290876,
    200283, 38313, 211720, 383517, 72056, 147318, 175897, 116007, 158348, 161955, 254473, 282378,
    68411, 28749, 147342, 28774, 200872, 208874, 253732, 12742, 62186, 80762, 142858, 104789,
    377559, 127757, 364387, 168490, 250285, 290114, 28880, 217773, 38253, 71785, 338070, 12997,
    104886, 64860, 189235, 29681, 64992, 71344, 291547, 243608, 291555, 103351, 109524, 272629,
    65027, 217962, 253983, 101851, 335528, 14952, 254510, 71426, 140137, 267034, 96569, 54549,
    30978, 54564, 17795, 222267, 95926, 54947, 80869, 103444, 338014, 236445, 96640, 180632,
    272509, 117481, 113126, 140677, 126109, 339695, 259404, 310237, 365410, 118066, 117748,
    137299, 36533, 65520, 149236, 117099, 117115, 319533, 236934, 294937, 117172, 29167, 206153,
    39813, 38537, 47144, 47172, 132759, 348759, 193514, 196150, 85607, 255687, 200900, 249505,
    43005, 269645, 180584, 340045, 81804, 71130, 128756, 81827, 277918, 200140, 299363, 13767,
    176021, 223208, 36255, 158525, 13842, 151131, 211101, 101765, 372195, 39742, 46183, 277943,
    175887, 293514, 242333, 54427, 151366, 164099, 195861, 255725, 50532, 54472, 40720, 244218,
    29835, 299481, 158641, 50144, 168926, 72134, 270920, 81593, 195397, 162107, 109806, 50643,
    220523, 73306, 218267, 316135, 14410, 250418, 170301, 190361, 117641, 277996, 82568, 193738,
    244041, 343695, 42830, 50728, 304782, 74398, 250435, 102137, 40833, 84615, 131883, 170060,
    140736, 261618, 50918, 116984, 290092, 74520, 41036, 105561, 187175, 4385, 130925, 125948,
    68451, 158769, 288330, 117832, 105643, 309111, 371589, 181058, 152547, 69055, 17058, 113347,
    73879, 167202, 175978, 273578, 212679, 143618, 132518, 85282, 205774, 47072, 320676, 17458,
    242925, 322671, 30403, 267738, 322247, 30435, 139152, 29224, 105220, 5025, 109975, 262263,
    256017, 131401, 237016, 16274, 261503, 206183, 131552, 5132, 127687, 112407, 136666, 178242,
    180444, 29534, 81822, 293491, 293653, 294190, 46809, 81971, 97548, 312182, 28985, 101870,
    13283, 50591, 250414, 229653, 315612, 170220, 294523, 73219, 308993, 14365, 235012, 96767,
    143847, 325780, 97723, 163442, 322755, 163189, 97731, 292519, 152306, 222907, 278157, 384832,
    143336, 40240, 223374]
private theorem eq2c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (2, -1, -1) (0, 1, 1)
  c2c0 = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [97879, 185968, 112813, 195875, 166297, 165997, 105492, 369148, 131987, 113221, 188496, 340087,
    117053, 117069, 187816, 341026, 190477, 171217, 381376, 325066, 229869, 380280, 152913, 62449,
    85297, 218471, 196662, 98326, 237203, 226716, 117244, 67583, 304993, 103846, 31879, 30517,
    85512, 72729, 84229, 141067, 56245, 178411, 49854, 123491, 267204, 189948, 310305, 339874,
    158976, 97481, 193563, 303241, 110126, 102077, 4170, 278201, 200456, 294833, 15838, 227824,
    177475, 222692, 85562, 330398, 16344, 152107, 322821, 97255, 398623, 295091, 18214, 110375,
    41376, 126473, 352020, 398632, 300768, 300799, 282830, 397565, 47202, 352117, 388334, 398642,
    331801, 218645, 320750, 102422, 18517, 111952, 268844, 282867, 171574, 362504, 354215, 133090,
    352170, 288511, 139633, 133128, 300808, 383571, 285566, 398662, 248579, 171681, 268897, 18785,
    398682, 373947, 320815, 267251, 398701, 341484, 326711, 311271, 295507, 133296, 398717,
    398734, 251108, 305348, 369291, 274188, 316242, 378968, 247872, 344415, 251133, 6064, 313327,
    213354, 323043, 206940, 262837, 110483, 133655, 352323, 334956, 330996, 398749, 19791, 344682,
    305666, 376331, 398755, 141275, 398780, 230645, 274564, 32294, 376346, 118697, 114230, 114249,
    398785, 344819, 251368, 202534, 383744, 227115, 374209, 98837, 194588, 398815, 189407, 196879,
    234232, 241157, 335246, 323332, 207206, 214012, 66674, 331472, 20424, 296165, 241554, 106227,
    57807, 274798, 390217, 32583, 325948, 387712, 283280, 74681, 159662, 398822, 178022, 306081,
    398836, 20879, 310981, 390884, 300986, 98966, 263689, 227280, 278306, 376503, 398850, 338575,
    323768, 183187, 183211, 251765, 398870, 398894, 7464, 32789, 251797, 371184, 326474, 367717,
    372916, 58301, 398911, 172901, 398926, 356051, 192213, 58753, 368746, 119812, 398934, 291909,
    207515, 22164, 208372, 33138, 203153, 296778, 154822, 398945, 345383, 398972, 173116, 173124,
    192352, 328243, 390119, 59067, 356165, 364001, 33207, 347139, 389628, 360731, 360742, 311849,
    192384, 398987, 214976, 306760, 275801, 361347, 231790, 283742, 275890, 364768, 398996,
    120272, 242989, 399012, 328382, 243252, 108166, 399036, 89730, 215132, 296996, 369925, 22725,
    399044, 399064, 399075, 360795, 318491, 341963, 341975, 120475, 368524, 365154, 235075, 89881,
    399088, 128218, 354571, 314073, 371725, 114501, 106546, 59381, 22959, 22965, 392331, 399118,
    184114, 399128, 347408, 128283, 215468, 297189, 392676, 340507, 395099, 399144, 90386, 76594,
    120834, 90453, 363338, 76674, 349472, 173903, 184248, 155612, 399155, 192681, 76742, 336473,
    199094, 280610, 203433, 284079, 355081, 399180, 322401, 33459, 121027, 197328, 194959, 346209,
    353256, 47659, 372347, 241777, 45037, 69552, 399186, 76976, 257443, 281917, 297459, 23890,
    384085, 203955, 330604, 342393, 399212, 176564, 232311, 216013, 318752, 91164, 33655, 396262,
    193074, 370264, 321151, 174430, 179839, 399225, 399236, 193165, 397773, 329051, 91365, 399258,
    121550, 60510, 287152, 196373, 399275, 232456, 399286, 397309, 160156, 179875, 399310, 257697,
    60624, 365043, 333244, 399327, 384245, 168817, 278708, 146303, 324503, 216397, 42121, 399338,
    141446, 246556, 121845, 257788, 297913, 276888, 146327, 77699, 350728, 265220, 399352, 149684,
    356516, 121924, 91970, 24935, 399366, 354130, 331265, 174909, 399378, 216514, 42145, 265347,
    257841, 385925, 399397, 265377, 399409, 290647, 174965, 51980, 216642, 134623, 314476, 394270,
    255490, 370384, 42330, 386647, 78187, 232787, 399431, 219860, 78253, 216781, 129315, 146525,
    278886, 219908, 252426, 293410, 284382, 219920, 161167, 156987]
private theorem eq2c450 : m2c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (2, -1, -1) (0, 1, 1)
  c2c450 = m2c450 := by decide +kernel
private noncomputable def c2c900 : List Nat :=
  [25369, 298174, 146591, 238881, 210541, 377016, 185261, 399450, 160364, 324730, 346485, 168231,
    25491, 389357, 240683, 285946, 216823, 141619, 277257, 377815, 399459, 232945, 399473, 301479,
    399494, 370533, 374549, 343018, 25961, 111218, 303567, 291456, 399517, 350165, 395529, 334822,
    139790, 204797, 277531, 330940, 374513, 399524, 374636, 399540, 26083, 233309, 370636, 343057,
    124313, 266059, 122710, 228002, 205059, 329494, 373435, 226326, 277662, 122839, 185543,
    371350, 399559, 399577, 205198, 330305, 279144, 48436, 280079, 353726, 61494, 399584, 136138,
    26487, 279170, 399609, 357439, 93879, 271321, 168375]
private theorem eq2c900 : m2c450 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (2, -1, -1) (0, 1,
  1) c2c900 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (2, -1, -1) (0, 1, 1)
  ((c2c0 ++ c2c450) ++ c2c900) = m2 := (fastChain (fastChain eq2c0 eq2c450) eq2c900)
private noncomputable def c3c0 : List Nat :=
  [26580, 157773, 26703, 37541, 101, 48472, 43607, 61594, 169395, 94091, 195239, 139824, 124466,
    78894, 157856, 242100, 34540, 27292, 160726, 94030, 776, 112232, 94226, 10243, 103110, 107001,
    26846, 44552, 44724, 34746, 38848, 429, 169436, 402, 43727, 243502, 26756, 285988, 69853,
    61582, 79165, 139853, 140002, 100771, 310423, 78971, 94131, 11817, 94211, 136399, 228047,
    70246, 28205, 199402, 46080, 139966, 11315, 147192, 189460, 312805, 338046, 37869, 114861,
    64050, 163782, 79845, 27683, 70878, 311570, 80146, 53675, 123145, 100916, 63606, 128615,
    80307, 368295, 79293, 70060, 11141, 287237, 268098, 150518, 80323, 249558, 115562, 115788,
    28213, 107970, 1165, 115889, 37895, 40539, 11029, 80261, 68495, 30708, 1381, 150842, 28124,
    268478, 272172, 28590, 189553, 222569, 290983, 28085, 38967, 70598, 150537, 321357, 82055,
    262348, 17868, 267147, 261030, 11691, 95114, 293910, 266624, 70816, 29282, 44084, 1813,
    266649, 38981, 96154, 80650, 149059, 62148, 286921, 346532, 185812, 61903, 206510, 270907,
    50082, 221375, 39764, 96620, 317650, 176072, 44247, 159240, 189773, 261995, 189785, 268398,
    15523, 194268, 5520, 15555, 46632, 178183, 206137, 212113, 30451, 63476, 53185, 363976,
    334920, 124572, 142830, 128636, 80502, 39404, 158266, 68533, 28693, 158289, 38121, 218187,
    80900, 130300, 170677, 13538, 261099, 252824, 35521, 68599, 187102, 97553, 226787, 236568,
    399628, 12461, 95874, 13219, 14184, 136694, 83050, 229359, 149164, 208278, 270807, 223652,
    304107, 84417, 179082, 223346, 160966, 72314, 189757, 143220, 236797, 35698, 239692, 322617,
    84529, 311610, 131751, 97752, 179092, 312740, 83571, 294797, 167496, 66805, 248959, 374445,
    140818, 209616, 357818, 137394, 151743, 250687, 84879, 3274, 170916, 17076, 3293, 31668,
    399647, 31680, 15906, 212783, 171026, 206736, 255991, 223449, 380291, 291716, 31784, 82761,
    117263, 153547, 148713, 54709, 123919, 116562, 162374, 171251, 346795, 262410, 270839, 282474,
    74096, 67620, 97236, 62091, 95458, 70682, 80537, 150810, 11501, 79962, 10950, 36034, 71045,
    104577, 2353, 272435, 354386, 96229, 292453, 188311, 294054, 355292, 112949, 143035, 29470,
    180574, 130152, 81096, 211677, 71532, 71155, 166982, 96272, 292294, 81871, 221489, 71266,
    54312, 310196, 151118, 185776, 12946, 12980, 13950, 209106, 36285, 46838, 2216, 228184,
    127563, 29724, 303160, 167006, 5341, 71989, 80819, 272108, 226861, 167362, 130541, 31110,
    130611, 128892, 340969, 247183, 368832, 117524, 167139, 29948, 127100, 280109, 82514, 124734,
    55102, 262114, 281052, 43187, 255339, 139479, 316559, 151774, 125995, 15478, 73842, 194212,
    311646, 374448, 15809, 17308, 226950, 240769, 271575, 164388, 123436, 136895, 103809, 288345,
    208958, 201417, 16121, 85856, 16191, 181176, 63799, 67607, 149373, 378416, 14688, 44343,
    338222, 153052, 63260, 16360, 208312, 244378, 355378, 85948, 351993, 18492, 399651, 295558,
    188640, 262828, 399678, 399683, 213662, 213672, 357260, 369749, 240535, 399710, 305711,
    145901, 399722, 350278, 326921, 392898, 141381, 399730, 356968, 224230, 172025, 399759,
    399770, 194740, 182949, 399787, 249810, 41704, 399792, 21364, 313754, 251917, 346667, 172657,
    341862, 378747, 358556, 356101, 110842, 22242, 394734, 399815, 356188, 352883, 371301, 89392,
    330216, 399826, 297013, 102708, 399851, 366112, 347324, 120506, 99366, 399866, 399878, 240892,
    399893, 354264, 8966, 188987, 241803, 276241, 342284, 156287, 111078, 91151, 399915, 33632,
    336745, 66063, 24070]
private theorem eq3c0 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (4, -1, -1) (0, 1, 1)
  c3c0 = m3c0 := by decide +kernel
private noncomputable def c3c450 : List Nat :=
  [197218, 99821, 165453, 156365, 384173, 399935, 399941, 121493, 339505, 399963, 169076, 156502,
    399976, 24225, 193279, 63929, 24358, 77195, 399997, 77301, 370336, 297779, 300195, 356443,
    149664, 238553, 400008, 185044, 24695, 350703, 24780, 353415, 134371, 400030, 299827, 253443,
    400045, 400063, 232885, 377038, 400078, 400085, 47984, 25455, 315649, 366628, 378633, 400099,
    235948, 122506, 353581, 388866, 126867, 135714, 125422, 267601, 93529, 93588, 373448, 205095,
    68188, 333643, 400112, 363814, 354918, 285411, 136035, 357703, 123003, 175675, 157641, 157675]
private theorem eq3c450 : m3c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (4, -1, -1) (0, 1, 1)
  c3c450 = m3 := by decide +kernel
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (4, -1, -1) (0, 1, 1) (c3c0
  ++ c3c450) = m3 := (fastChain eq3c0 eq3c450)
private noncomputable def c4 : List Nat :=
  [48109, 266318, 38761, 63133, 166771, 77, 43599, 26980, 193336, 248193, 104187, 26770, 26736,
    68304, 272224, 293632, 27009, 107855, 124425, 37601, 115395, 10325, 10710, 44000, 10999,
    69891, 79311, 139868, 112059, 11658, 205486, 49450, 66388, 104320, 26712, 12217, 94176, 27939,
    266474, 35126, 125226, 45771, 66342, 311052, 1581, 11153, 112546, 43936, 1482, 129975, 136610,
    193457, 63319, 260895, 180504, 260165, 189624, 112587, 54759, 327240, 36180, 82038, 187433,
    2105, 222852, 62279, 50132, 160934, 72175, 273053, 212488, 16886, 85239, 147540, 325232, 3536,
    159560, 12192, 28511, 69440, 42644, 279593, 95229, 150857, 162037, 28554, 267673, 39860,
    272694, 196489, 81740, 12373, 248883, 178958, 281496, 40033, 151351, 337841, 261368, 196441,
    30973, 14151, 38333, 81566, 200355, 195686, 167417, 340981, 117628, 383524, 69242, 273429,
    72590, 368310, 170905, 400138, 273178, 368572, 181032, 212367, 294655, 126320, 368902, 45574,
    127901, 241447, 350491, 309299, 400158, 5933, 268942, 19169, 400172, 47315, 400177, 400194,
    251410, 118812, 87628, 388378, 41596, 367941, 23916, 371762, 330618, 62759, 102871, 400210,
    121578, 286503, 317023, 99995, 193301, 232584, 286553, 246503, 100099, 400234, 368091, 259143,
    156853, 330700, 134501, 279041, 233219, 400252, 333536, 226284, 93538, 26155, 308694, 149859,
    329928, 271274, 26457]
private theorem eq4 : m3 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, -1, -1) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [100622, 160685, 69628, 166771, 260645, 78789, 63133, 157751, 69645, 52577, 45195, 48210, 69725,
    10400, 78841, 193336, 27216, 160761, 78920, 69826, 139059, 199380, 26770, 26996, 193324,
    248193, 26886, 220101, 66896, 27264, 293746, 10657, 66340, 34605, 10999, 10180, 205600, 37818,
    169447, 303817, 10710, 44014, 303893, 37601, 125532, 80449, 125651, 112059, 109178, 272224,
    610, 101544, 39846, 71069, 54064, 217615, 209401, 369529, 299057, 261018, 28329, 70982,
    103213, 13604, 206319, 26712, 311052, 72789, 63317, 49597, 158956, 208701, 364361, 180504,
    239765, 170154, 206375, 193692, 62227, 30918, 96514, 212488, 16886, 51116, 4971, 35028, 11157,
    129975, 150857, 30733, 142188, 293028, 158285, 66998, 1189, 136520, 195265, 101255, 292427,
    54759, 180800, 103428, 261525, 304673, 299386, 30870, 2042, 71306, 2798, 209153, 198565,
    13124, 195309, 247757, 71414, 38333, 222666, 50608, 127848, 270021, 65197, 36500, 181032,
    152530, 85721, 218458, 171044, 40438, 62445, 322800, 267185, 244184, 181645, 107558, 101509,
    16310, 50396, 278241, 355350, 357501, 380155, 86130, 292558, 372623, 202295, 213969, 283253,
    291732, 161065, 341647, 286096, 296670, 166184, 99299, 326104, 400261, 155787, 238493, 281260,
    168088, 225341, 400276, 246409, 125403, 400234, 121859, 276933, 400302, 156853, 175532, 26459,
    169139]
private theorem eq5 : m3 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, -3, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [160685, 266314, 45153, 260645, 157751, 78789, 48210, 77, 49222, 26736, 199388, 78920, 78826,
    78841, 193336, 248193, 100670, 160761, 68304, 26770, 104187, 69826, 10325, 139059, 26996,
    293632, 37615, 115405, 340017, 94176, 303893, 124425, 10180, 44000, 66388, 112256, 109178,
    303817, 10710, 94976, 125651, 26886, 93993, 205600, 10657, 10781, 266474, 79999, 104569,
    11658, 139868, 28511, 39846, 80449, 104129, 311052, 369529, 320572, 12217, 101544, 95229,
    54064, 52885, 123238, 158956, 103213, 49480, 272681, 200805, 112394, 13604, 158396, 101212,
    279597, 267673, 49953, 364361, 107305, 304120, 357477, 268122, 270866, 36180, 243700, 103428,
    206354, 209153, 13069, 169930, 16886, 313108, 325756, 17292, 62445, 3536, 163955, 136382,
    260916, 150857, 64917, 68389, 54759, 327177, 12373, 72802, 304673, 299386, 300594, 2798,
    198555, 198565, 201090, 337841, 261368, 195309, 14151, 130473, 136575, 222666, 167382, 195686,
    167417, 46908, 340981, 117628, 123389, 273429, 273176, 368572, 105066, 51116, 15925, 218458,
    337895, 97196, 101509, 227880, 391294, 292558, 372623, 247316, 242948, 389858, 251410, 62599,
    395197, 87628, 41596, 341647, 109092, 33321, 400261, 375715, 225341, 102871, 400317, 91346,
    330096, 100099, 400234, 219628, 156853, 391257, 298809, 136091]
private theorem eq6 : m3 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, -1, -3) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [48109, 100622, 266318, 38761, 69628, 69645, 63133, 166771, 45195, 78789, 70208, 27216, 77,
    63971, 114844, 248193, 139059, 38916, 293746, 10710, 66896, 26770, 360, 205600, 44000, 10999,
    109178, 34676, 620, 37601, 66943, 94176, 34765, 112059, 11658, 69824, 272224, 79311, 69386,
    52722, 297, 136382, 311052, 299057, 129975, 42644, 79909, 205541, 10325, 1581, 27943, 270040,
    217615, 209401, 51185, 66340, 11157, 150857, 112546, 63317, 37918, 260895, 101255, 82038,
    71839, 209153, 163180, 212488, 368562, 65255, 45771, 261018, 71069, 163873, 1189, 70982,
    160806, 74280, 49597, 127416, 36089, 272694, 220401, 292427, 196489, 46764, 142137, 13923,
    178958, 198555, 187433, 281496, 107924, 101839, 195309, 38333, 272667, 127572, 341116, 273053,
    85641, 107415, 166343, 343709, 72590, 170905, 315741, 46987, 273178, 181036, 64227, 212367,
    212626, 132560, 3536, 36825, 127901, 74016, 3633, 181645, 101509, 316722, 327379, 218634,
    309299, 230431, 372623, 400172, 213708, 400329, 256481, 326104, 336484, 155787, 238493,
    281260, 41931, 246409, 193301, 342539, 368091, 276933, 259143, 280648, 400302, 169139]
private theorem eq7 : m3 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, -3, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 24 30 m7 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [34317, 78774, 160685, 69641, 69628, 26675, 260645, 48210, 66782, 78789, 157751, 26703, 37541,
    101, 45195, 195239, 242100, 94030, 69826, 124466, 79165, 27216, 48472, 44724, 139059, 78841,
    52577, 34426, 10400, 94131, 109178, 69725, 160726, 94385, 27264, 78920, 61594, 100810, 94091,
    161297, 94063, 34540, 39264, 169405, 10243, 107100, 199380, 26886, 44588, 44636, 402, 160761,
    226452, 26996, 42675, 78971, 100771, 301598, 310423, 10318, 10188, 64050, 247085, 37869,
    94641, 129440, 376027, 27693, 103102, 37818, 71069, 11919, 101028, 293632, 79289, 79238,
    10657, 287354, 400350, 70060, 163049, 72789, 53685, 228045, 303893, 108791, 311052, 369529,
    303817, 610, 10999, 261030, 39846, 35974, 139899, 287213, 100916, 80537, 11149, 101544,
    208831, 37978, 103213, 208701, 39591, 123145, 288002, 43739, 64558, 261018, 1658, 281637,
    205690, 284663, 79982, 11315, 150518, 180229, 52719, 584, 35919, 95114, 1381, 125643, 49656,
    80204, 364361, 303064, 68471, 35028, 290983, 70816, 112533, 293028, 54064, 79960, 269905,
    266553, 205854, 311570, 368295, 37895, 270782, 209106, 160934, 26712, 80492, 115788, 95497,
    80629, 158037, 70844, 158289, 71008, 71045, 260896, 158956, 235295, 209017, 209447, 206281,
    13604, 206375, 127435, 82915, 62227, 400352, 303160, 195309, 247757, 71973, 71414, 29009,
    161951, 262348, 17868, 83385, 3124, 15343, 125930, 248058, 205487, 272032, 128636, 150857,
    196112, 70598, 158285, 63317, 266649, 303697, 125651, 101255, 200805, 220401, 299169, 142841,
    239765, 68421, 12735, 3867, 72802, 206319, 103428, 185776, 71306, 322224, 206481, 127801,
    189166, 228184, 107924, 321362, 101839, 95874, 351900, 40118, 371264, 222666, 54962, 284744,
    50608, 317650, 82500, 127848, 287890, 278065, 176072, 143226, 239692, 322617, 147732, 16681,
    279385, 116920, 73585, 83571, 16886, 310476, 15380, 168625, 85721, 198252, 319356, 40410,
    51116, 178394, 126046, 344199, 291716, 131343, 211041, 4949, 162374, 45599, 14688, 53185,
    17630, 270839, 101509, 50396, 70579, 150810, 38967, 28124, 38121, 38983, 142121, 68560,
    292427, 188311, 130142, 193523, 272710, 222758, 322493, 81096, 12373, 71532, 29519, 71579,
    346532, 261525, 179352, 178821, 198366, 128778, 103612, 304673, 123589, 299386, 35521, 169612,
    2668, 280454, 28938, 2042, 268302, 400377, 36285, 209153, 242400, 300428, 243749, 13219,
    272848, 80819, 130271, 153108, 140644, 261941, 233893, 29948, 35698, 127100, 241240, 84555,
    97752, 270021, 170315, 312740, 357798, 83335, 315074, 294776, 131902, 125898, 335614, 288193,
    304479, 188354, 186420, 259272, 300651, 65197, 179520, 83597, 125995, 212740, 3274, 4561,
    152530, 319419, 55296, 177471, 118137, 350385, 171044, 227976, 124998, 190534, 200623, 294673,
    223449, 288345, 209696, 322800, 67316, 116562, 36825, 30540, 107558, 85547, 278241, 355350,
    357501, 195738, 394277, 111443, 85973, 400395, 351993, 41370, 86130, 127915, 400404, 177536,
    18620, 118540, 400417, 372623, 230432, 267292, 376256, 68849, 400445, 146197, 133989, 102519,
    172025, 291732, 161065, 263723, 400462, 313698, 346667, 400474, 224808, 306616, 400480,
    173063, 275641, 352883, 166184, 356740, 400503, 99299, 363242, 366126, 297054, 89944, 393183,
    400526, 326104, 321222, 342076, 114556, 398099, 314157, 284032, 162683, 400539, 400548, 8966,
    238493, 281260, 400276, 33689, 121430, 165453, 333210, 156484, 259514, 297779, 125403, 400008,
    269365, 276933, 227598, 249484, 400562, 400582, 25302, 386256, 204671, 366731, 330985, 204828,
    175532, 175675]
private theorem eq8 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (4, -3, -3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private noncomputable def c9 : List Nat :=
  [26580, 100622, 63133, 193336, 61582, 139824, 285988, 43727, 70208, 78949, 129705, 10710,
    268098, 63192, 66896, 243502, 140002, 254650, 128615, 268478, 66798, 355272, 112059, 220092,
    78826, 139853, 34605, 136382, 101626, 847, 914, 67453, 293746, 66340, 49321, 115562, 266850,
    80502, 150842, 70878, 158133, 29335, 180800, 206354, 294473, 236568, 383523, 67620, 125532,
    376, 129975, 1434, 142188, 158266, 180504, 2527, 130152, 221489, 316113, 236532, 29724, 40702,
    143828, 393636, 5436, 209616, 15478, 5507, 212783, 201417, 128972, 63260, 355378, 144752,
    86509, 353976, 153711, 341647, 286096, 399792, 186150, 120132, 225341, 238553, 185044, 400234,
    134371, 400302, 216959, 26459, 123003]
private theorem eq9 : m8 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, -5, -5) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [9950]
private theorem eq10 : m8 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, -7, -7) (0, 1, 1) c10
  = m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [0, 63068, 34369, 285601, 93978, 193336, 233544, 43599, 285988, 53410, 129705, 79114, 140002,
    43846, 78826, 188222, 107980, 150994, 199344, 220092, 115405, 103110, 115913, 158133, 12916,
    139853, 43727, 279279, 70878, 208252, 847, 104223, 334900, 310220, 206354, 236568, 187105,
    383523, 340017, 34605, 266850, 101006, 1285, 125702, 140025, 151065, 142188, 140105, 124921,
    66998, 112566, 28692, 129915, 147430, 28294, 12674, 148763, 170154, 69419, 54830, 365491,
    393636, 31198, 149186, 131943, 5436, 161587, 201417, 5254, 144752, 400594, 400612, 153711,
    341647, 399792, 379577, 225341]
private theorem eq11 : m8 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, -5, -7) (0, 1, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [9950]
private theorem eq12 : m8 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, -7, -5) (0, 1, 1) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 24 30 m12 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c13c0 : List Nat :=
  [26580, 160685, 45153, 260645, 69641, 48210, 157751, 78789, 26701, 169395, 195239, 43607, 10400,
    94091, 61594, 242100, 199388, 340017, 220092, 78841, 109178, 78826, 44724, 157856, 124466,
    193336, 26770, 27292, 285988, 220101, 103110, 26996, 79165, 115405, 94131, 69826, 160761,
    125532, 169436, 34605, 140002, 43727, 402, 63144, 78920, 139853, 42675, 79025, 78971, 293632,
    26712, 94385, 10180, 26886, 188222, 249503, 100771, 161376, 64050, 44014, 37869, 303893,
    70246, 247740, 10710, 161402, 70878, 1434, 228047, 27264, 114861, 243158, 112154, 303817,
    39591, 205600, 128615, 66388, 27693, 142188, 364361, 79289, 847, 125651, 53685, 222509,
    101544, 261030, 52885, 107980, 208831, 12059, 27839, 150518, 115889, 103213, 80204, 311052,
    369529, 68471, 150949, 310435, 70844, 293028, 54064, 49411, 249558, 115788, 150797, 70927,
    28329, 101212, 140025, 30733, 79960, 71008, 80449, 158956, 180229, 222569, 68495, 80537,
    35919, 299325, 158396, 95114, 125643, 158285, 158289, 272172, 49656, 200805, 112394, 29335,
    354386, 206354, 2631, 209106, 2798, 12421, 13069, 62227, 50082, 351900, 228220, 96616, 262348,
    17868, 179092, 189773, 300651, 266786, 44911, 17292, 178183, 278047, 270839, 80492, 28072,
    150810, 290983, 39846, 158037, 189546, 1813, 70598, 64917, 101626, 303697, 80900, 221445,
    272681, 304120, 96225, 188311, 294054, 239765, 269995, 268122, 170154, 81096, 12373, 71532,
    243700, 103428, 304673, 71306, 313157, 226797, 209153, 236568, 303160, 167006, 30918, 169930,
    195309, 221371, 40118, 107364, 14205, 136720, 40702, 272848, 136575, 400628, 270807, 72126,
    31086, 167382, 317650, 31108, 17853, 340973, 176072, 160966, 261941, 127077, 393636, 190037,
    312740, 83571, 5436, 262114, 65197, 316706, 16886, 310243, 334473, 151743, 5507, 151877,
    369552, 48670, 51116, 293533, 124998, 62445, 291716, 201417, 267185, 53185, 400643, 200672,
    101509, 159576, 355350, 67620, 357501, 70579, 11691, 30708, 163799, 35256, 66998, 38981,
    71045, 95688, 180504, 101255, 54759, 292453, 299169, 222758, 327177, 180574, 252824, 185814,
    50445, 123589, 299386, 169612, 2668, 280438, 2042, 268302, 185776, 400377, 316113, 322224,
    308970, 13950, 36285, 71317, 101798, 206481, 72969, 198565, 189166, 228184, 243749, 101839,
    13219, 226587, 159143, 29009, 371264, 222666, 142144, 130271, 304107, 209229, 170758, 153108,
    130611, 143836, 123389, 311610, 310476, 179520, 73732, 209616, 250687, 267069, 194212, 152530,
    73866, 55296, 319356, 399647, 31680, 290255, 350385, 227976, 206777, 392913, 16191, 18137,
    149373, 17650, 244184, 261898, 107558, 262410, 227880, 152075, 243368, 244378, 218535, 391294,
    400669, 86130, 292558, 18451, 375864, 400672, 247316, 242948, 305638, 19731, 305711, 399720,
    344754, 218972, 392898, 57594, 210030, 213969, 138178, 207229, 283253, 102585, 153711, 189178,
    400697, 368972, 341647, 399792, 21131, 400716, 346667, 296670, 58721, 224926, 306616, 400480,
    296792, 399815, 75695, 89330, 352891, 356204, 330216, 225055, 33321, 400499, 400724, 22718,
    347324, 365001, 393183, 399866, 400261, 49032, 400539, 8966, 188987, 215632, 174034, 289630,
    400739, 225341, 393328, 376875, 348047, 66063, 156340, 121430, 384173, 156484, 259514, 232439,
    400760, 193279, 100015, 252216, 138213, 125403, 269365, 185044, 400232, 100122, 216456,
    238586, 24829, 134369, 299861, 156853, 382843, 25302, 122217, 219980, 216959, 175350, 391257,
    149818, 204828, 267601, 122669, 93529, 333613, 78532, 135960, 359304, 298809, 136039, 400774,
    217428, 142006, 93822, 308811]
private theorem eq13c0 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (4, -1, -3) (0, 1, 1)
  c13c0 = m13c0 := by decide +kernel
private noncomputable def c13c450 : List Nat := [106951]
private theorem eq13c450 : m13c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (4, -1, -3) (0, 1,
  1) c13c450 = m13 := by decide +kernel
private theorem eq13 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (4, -1, -3) (0, 1, 1)
  (c13c0 ++ c13c450) = m13 := (fastChain eq13c0 eq13c450)
private noncomputable def c14 : List Nat :=
  [63068, 34369, 66782, 160726, 101, 26736, 26846, 150266, 139059, 233544, 10243, 64457, 310423,
    93993, 44552, 39334, 49222, 94211, 79114, 61582, 321382, 53587, 48476, 10781, 94976, 205876,
    11315, 95229, 150884, 268478, 115562, 320572, 35028, 80548, 40539, 123238, 150994, 49953,
    188234, 80146, 53675, 37895, 247978, 334900, 261995, 200700, 12217, 28412, 28693, 267673,
    266649, 208252, 311570, 255594, 368295, 109355, 28197, 222032, 270866, 37941, 299420, 14184,
    143220, 97752, 313108, 198252, 212783, 131343, 30451, 70060, 100903, 150857, 288033, 28124,
    269905, 68389, 104569, 107305, 299330, 357485, 142841, 195648, 177317, 272729, 221489, 282630,
    201090, 12461, 109558, 160856, 195686, 223346, 254957, 72314, 44247, 280109, 365452, 55102,
    5520, 319508, 252912, 337895, 267155, 123919, 105809, 284913, 363976, 335690, 153052, 334920,
    326511, 381599, 400790, 145354, 389858, 213662, 369164, 400445, 87628, 191546, 182949, 399787,
    110718, 400462, 119986, 264205, 231762, 394781, 159969, 192536, 89978, 393221, 342284, 121138,
    400814, 165453, 400827, 24695, 297880, 280030, 400839, 60912, 284499, 61504, 175675]
private theorem eq14 : m13 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, -1, -5) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [63068, 69628, 100642, 34369, 66782, 34317, 52577, 160726, 45195, 123047, 101, 161297, 233544,
    150266, 310423, 93993, 243502, 139059, 44588, 103102, 44552, 44636, 64071, 43846, 208665,
    79114, 108791, 222023, 37818, 321382, 150994, 11315, 79865, 293846, 163049, 49953, 37978,
    217615, 11615, 27216, 94030, 64558, 28294, 37895, 334900, 181032, 344199, 70060, 35028,
    101006, 150857, 266553, 79982, 260896, 375408, 321362, 66454, 123665, 254957, 31198, 270021,
    186041, 45599, 43739, 205487, 10999, 142830, 100903, 125702, 196112, 150884, 1189, 28412,
    284663, 63317, 38121, 266649, 208252, 49597, 147430, 311570, 368295, 142841, 80724, 54830,
    128778, 101155, 177317, 37941, 282630, 97517, 280454, 82915, 400352, 187105, 161951, 233874,
    143226, 105413, 239692, 322617, 97752, 168625, 319508, 113441, 177471, 171044, 327344, 250568,
    85547, 278241, 168679, 201544, 354836, 146199, 102519, 224808, 360693, 173063, 196981, 400856,
    400276, 187976, 165453, 297779, 400827, 400008, 242884, 366749, 389683, 61308, 266245, 175675]
private theorem eq15 : m13 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, -3, -7) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [63068, 100642, 69661, 34369, 66782, 78774, 157735, 69883, 9989, 161297, 26736, 123047, 150266,
    124489, 93993, 39334, 44552, 331045, 49222, 208665, 79114, 222023, 79865, 285626, 45742,
    64071, 321382, 205876, 28294, 94976, 163049, 247677, 150857, 49953, 1697, 217611, 43846, 644,
    10781, 293846, 210940, 80548, 40539, 247978, 334900, 13686, 313108, 115562, 205487, 199721,
    29251, 12217, 101006, 69447, 288033, 150994, 208252, 79982, 188234, 124536, 109355, 282388,
    37941, 314985, 221489, 299420, 360461, 321362, 66452, 123665, 105398, 193718, 113258, 243936,
    344199, 30451, 181224, 201544, 150884, 123522, 255594, 43961, 104569, 357485, 195648, 272729,
    12849, 282630, 71287, 97517, 82915, 71839, 187105, 304020, 14150, 31198, 365452, 286271,
    273425, 5520, 36576, 319508, 113443, 252912, 294956, 337895, 327344, 5023, 335690, 153052,
    168679, 381599, 310925, 369164, 188739, 146268, 153774, 182949, 269145, 340453, 119986,
    231762, 394781, 393221, 400856, 225412, 400814, 216158, 174815, 280030, 366602, 389683,
    302974]
private theorem eq16 : m13 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, -1, -7) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [69628, 34369, 66782, 52577, 37541, 160726, 45195, 101, 26846, 139059, 243502, 34540, 310423,
    10243, 139824, 44588, 66896, 94565, 44636, 63606, 108791, 103102, 37818, 37978, 260896, 11315,
    11615, 48472, 299057, 268478, 37895, 217615, 123145, 27216, 94030, 61582, 64558, 10781, 11141,
    71069, 266553, 334900, 13604, 206375, 181032, 198252, 100916, 115562, 35028, 150857, 29282,
    208252, 79982, 49597, 368295, 208701, 206319, 294473, 95874, 50608, 127848, 143220, 239692,
    322617, 270021, 125930, 109900, 212783, 131343, 4949, 30451, 45599, 17630, 205487, 10999,
    70060, 1364, 158266, 1189, 38121, 266649, 311570, 82805, 104577, 220401, 292427, 29417,
    142841, 130152, 312048, 71579, 195648, 178821, 128778, 101155, 177317, 221489, 35521, 280454,
    63365, 127801, 400352, 71973, 71414, 71989, 38333, 161951, 195686, 127100, 241240, 268651,
    97752, 5520, 118137, 171044, 40438, 132556, 322800, 148713, 85547, 278241, 355378, 394277,
    400790, 372623, 213662, 394292, 235027, 68849, 400445, 102519, 172025, 182949, 20987, 286096,
    400462, 275641, 166184, 99299, 363242, 366126, 284032, 400856, 168088, 210343, 400276, 165453,
    297779, 400827, 400008, 24695, 354280, 378633, 122506, 175532, 284499, 175675]
private theorem eq17 : m13 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, -3, -5) (0, 1, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 24 30 m17 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [9950]
private theorem eq18 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (4, -3, -1) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [45153, 66864, 48138, 53389, 48210, 260645, 43607, 301757, 111516, 108346, 48476, 44724, 124425,
    94211, 64457, 169436, 26756, 193336, 103065, 199450, 94091, 61594, 49222, 293772, 115369,
    26770, 45742, 107855, 93993, 293632, 279561, 136235, 220101, 115395, 26736, 70011, 106963,
    48224, 49253, 286000, 44552, 107833, 222023, 70186, 175738, 109373, 303879, 270728, 258421,
    178036, 115562, 320572, 10710, 46080, 235440, 44000, 103369, 94976, 107233, 312805, 338046,
    104357, 160778, 52633, 52674, 147212, 128615, 49330, 11292, 243574, 27839, 27377, 111301,
    37799, 208174, 217529, 249558, 61689, 250100, 70579, 80492, 35418, 12217, 175804, 37824,
    35919, 115730, 27983, 235121, 376027, 115807, 1070, 104490, 103234, 49480, 287972, 228047,
    70246, 303782, 64171, 39153, 94787, 199358, 104569, 80146, 115672, 68495, 107970, 12073,
    68389, 199597, 104308, 150518, 129468, 311570, 255594, 189534, 317534, 39470, 27557, 104192,
    847, 166235, 266670, 109355, 70549, 112214, 104530, 40539, 129930, 64917, 272032, 269621,
    28511, 12295, 128723, 29282, 35126, 95487, 140333, 163902, 108377, 35276, 37882, 39846, 1414,
    293028, 44084, 35254, 66998, 267673, 38983, 10950, 1213, 1179, 12033, 108806, 272172, 107305,
    260219, 12373, 322535, 36180, 198634, 188400, 80900, 180504, 68415, 222032, 269995, 46760,
    327240, 272603, 178242, 200110, 29534, 81872, 2631, 123585, 72905, 268275, 261171, 299420,
    189235, 384894, 384865, 270907, 201090, 167006, 50082, 71989, 14184, 54551, 31007, 67450,
    69230, 29335, 304120, 143013, 261081, 299330, 357477, 217653, 28774, 170133, 270866, 13538,
    136666, 158976, 123552, 81822, 195648, 151259, 346532, 200140, 193563, 221489, 97503, 101315,
    400866, 198204, 163868, 13842, 38245, 71785, 211101, 71799, 197406, 35568, 61903, 198527,
    2105, 177348, 12421, 220511, 39742, 71839, 198565, 81372, 151351, 62261, 103669, 337841,
    300424, 143067, 136983, 239593, 267034, 229359, 159143, 136575, 17779, 17795, 50132, 139413,
    81566, 304107, 397525, 303241, 126109, 170275, 17860, 290093, 5436, 16886, 248959, 108036,
    313108, 341151, 35728, 55882, 44911, 55406, 320676, 62445, 218471, 220859, 117244, 201417,
    28749, 147342, 221462, 80650, 302497, 117952, 3898, 110018, 68584, 211779, 81898, 197631,
    46813, 220771, 233622, 187102, 49762, 341058, 101798, 46838, 247156, 239568, 400894, 226797,
    228184, 196441, 136694, 169764, 40720, 400896, 140619, 270807, 108980, 272891, 272509, 400912,
    195397, 158704, 195686, 273319, 40164, 286961, 103778, 170228, 299509, 15084, 131726, 304401,
    110126, 268626, 290894, 280109, 16604, 320163, 338125, 74390, 83370, 44282, 50918, 16767,
    241289, 223049, 365418, 262114, 131991, 273153, 201265, 30064, 250687, 400138, 4526, 294833,
    111605, 151841, 5520, 167202, 159490, 55987, 47018, 83713, 218099, 36705, 261750, 113431,
    85124, 117099, 319508, 236934, 325756, 293693, 17438, 15989, 337895, 267155, 303296, 82761,
    206151, 40475, 30451, 16191, 181176, 363976, 72729, 97196, 153052, 150121, 67620, 107280,
    226742, 101285, 103428, 361617, 29023, 222666, 17853, 137062, 179082, 109806, 233856, 300434,
    131678, 14383, 247184, 261927, 180869, 143828, 273023, 130675, 235014, 250418, 44247, 241241,
    149186, 143307, 65376, 42830, 304782, 105450, 40833, 286984, 131866, 152409, 170062, 123744,
    54998, 229945, 223425, 124762, 163568, 243887, 229700, 278168, 4320, 180671, 188496, 140818,
    153322, 357818, 139479, 316559, 72582, 370714, 130975, 117069, 273176, 49196, 17056, 311646,
    250508, 301957, 143447]
private theorem eq19c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [83667, 98092, 385196, 140920, 131106, 17214, 190211, 98099, 320086, 170497, 31561, 179568,
    96964, 151952, 98131, 158816, 266828, 15723, 66853, 198764, 294655, 109900, 326870, 399647,
    117150, 17292, 31680, 171217, 271575, 241016, 15925, 273578, 85282, 176974, 123436, 98326,
    222694, 291716, 16079, 261850, 148713, 54709, 123919, 282598, 304993, 284913, 147581, 17650,
    302573, 43327, 241431, 335690, 262410, 340811, 153067, 208971, 16360, 322821, 199993, 66625,
    258449, 35381, 130558, 72284, 105398, 193718, 229693, 129194, 147732, 140400, 223399, 304479,
    97955, 97989, 212077, 285745, 248972, 137327, 65520, 130925, 105066, 4766, 198741, 322220,
    168643, 45565, 17147, 181082, 102221, 38056, 143502, 31539, 315098, 170471, 152623, 267889,
    3438, 152007, 368902, 55365, 290255, 381376, 226950, 240769, 36776, 206765, 152913, 392913,
    233832, 47156, 143691, 227882, 147593, 161646, 244378, 98463, 218535, 287018, 18279, 400669,
    292539, 400934, 400954, 132999, 113741, 369604, 355450, 190874, 291404, 400961, 293063,
    373934, 127136, 383581, 144993, 310568, 5762, 393761, 400983, 305278, 401005, 379475, 145064,
    401014, 401028, 5959, 368359, 316242, 401044, 145321, 213354, 400686, 86627, 201916, 262837,
    145332, 256301, 341536, 295626, 401065, 244792, 311289, 249649, 401085, 378978, 256377,
    401095, 202098, 57107, 317993, 253841, 274425, 19615, 305560, 171851, 194575, 393802, 356912,
    206977, 138012, 309582, 369164, 213672, 401109, 369749, 47315, 334688, 305666, 240535, 376331,
    337209, 399720, 19913, 352353, 114194, 305772, 209937, 401132, 207065, 401138, 382722, 401155,
    213829, 202545, 323220, 356958, 87453, 271044, 20213, 326921, 256542, 171931, 274670, 194607,
    57594, 57612, 224211, 352471, 202683, 224230, 32523, 146225, 194677, 6829, 401180, 167651,
    332287, 87768, 353957, 274836, 341592, 51284, 302047, 119032, 376430, 401186, 401214, 32649,
    153774, 354005, 182949, 281127, 98968, 391742, 44946, 393052, 401227, 351231, 389267, 306184,
    75091, 172399, 339731, 331167, 214368, 166885, 401238, 318246, 183109, 367655, 227340, 401253,
    7311, 58167, 154264, 269158, 401278, 401289, 7344, 119594, 88445, 259836, 381050, 21281,
    32797, 401304, 245430, 401324, 370880, 67869, 346667, 283440, 270498, 154400, 401339, 88666,
    346961, 177129, 231389, 346984, 357399, 252043, 21639, 401359, 401372, 315372, 210117, 259855,
    401380, 395309, 7762, 328002, 286355, 281412, 172789, 330966, 33045, 379957, 172837, 172850,
    119687, 58721, 340495, 214613, 401392, 343521, 401418, 224926, 173012, 296732, 58889, 214723,
    345383, 343177, 89183, 176422, 292346, 264161, 401424, 399815, 390119, 76103, 215089, 243252,
    192536, 401447, 368496, 89730, 316806, 378182, 397135, 324139, 401463, 283823, 347324, 89881,
    120506, 237990, 89978, 328530, 247445, 238047, 401475, 401498, 192590, 309957, 337839, 128244,
    22959, 401512, 401528, 22965, 179762, 177760, 59431, 269217, 392338, 330229, 379624, 197112,
    339228, 292355, 90516, 245976, 240621, 246017, 128363, 192671, 370016, 8839, 121001, 401542,
    397174, 307146, 380838, 197328, 194959, 188987, 23505, 121070, 342284, 373120, 59911, 215705,
    59978, 401564, 114646, 60180, 215934, 23928, 33627, 184643, 401580, 336745, 156291, 204092,
    225466, 401597, 234559, 197218, 400814, 307657, 401604, 33741, 401623, 400317, 399941, 121493,
    99898, 60510, 339529, 169076, 394325, 196373, 396515, 265030, 24316, 286503, 397309, 246385,
    348321, 317023, 77195, 99995, 307833, 91606, 401637, 204370, 347839, 9888, 401661, 321589,
    225712, 252216, 300195, 401675, 100099, 138213, 185044, 24695]
private theorem eq19c450 : m19c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (2, 1, -1) (0, 1,
  1) c19c450 = m19c450 := by decide +kernel
private noncomputable def c19c900 : List Nat :=
  [401688, 350686, 219628, 401704, 330665, 238586, 401721, 174815, 146356, 401738, 134369, 100152,
    77779, 265309, 156853, 401750, 156894, 269771, 252426, 25302, 160278, 122238, 219958, 160322,
    219980, 210541, 269474, 400078, 146632, 399450, 401772, 279750, 204550, 92649, 308257, 240333,
    92665, 135101, 342919, 301479, 334545, 135188, 401777, 334157, 258161, 100226, 401793, 290720,
    356558, 109156, 401808, 335360, 301509, 356609, 317445, 320547, 401828, 298451, 333490,
    108253, 271263, 401842, 388253, 356630, 301583, 342970, 254298, 175350, 241911, 135603,
    321971, 374549, 353581, 353597, 357423, 401866, 290772, 401876, 204828, 401900, 100357,
    267601, 233309, 401911, 100420, 401922, 93529, 333613, 334190, 93538, 350232, 350257, 266104,
    127227, 239373, 226372, 124329, 217332, 146980, 234998, 53348, 377272, 401942, 78565, 401955,
    333690, 61504, 385067, 302974, 392042, 240390, 266275, 324994, 281393, 208100, 271321, 157675]
private theorem eq19c900 : m19c450 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (2, 1, -1) (0, 1,
  1) c19c900 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (2, 1, -1) (0, 1, 1)
  ((c19c0 ++ c19c450) ++ c19c900) = m19 := (fastChain (fastChain eq19c0 eq19c450) eq19c900)
private noncomputable def c20 : List Nat :=
  [111275, 267827, 266314, 63068, 34321, 260661, 93934, 69334, 107773, 100771, 37589, 52564,
    34648, 124489, 317, 94254, 94152, 104187, 37541, 208670, 199388, 37615, 107001, 484, 94131,
    112232, 27099, 272136, 10325, 129675, 63180, 69749, 94385, 10247, 26846, 94284, 111323,
    226451, 61600, 78997, 10459, 322422, 63110, 169405, 61568, 109485, 37846, 10358, 34947,
    266392, 37628, 10637, 330949, 287987, 79018, 208138, 150279, 277827, 195251, 189472, 333720,
    260916, 66388, 94335, 402, 114851, 140027, 315680, 220322, 124587, 150926, 94813, 361399,
    205564, 149902, 129741, 66964, 95229, 101574, 151017, 80478, 217558, 109382, 300218, 79199,
    369527, 12158, 70796, 158266, 266610, 260149, 12305, 53842, 44747, 28412, 158168, 892, 37895,
    101705, 38893, 584, 260766, 136382, 108366, 103514, 38969, 142178, 266474, 112301, 80606,
    104133, 142858, 255622, 68217, 66464, 35191, 150949, 95358, 158248, 123238, 129897, 44073,
    38121, 53675, 82814, 272583, 229384, 142871, 206421, 379857, 304941, 199721, 49891, 261030,
    53779, 158396, 260949, 28327, 293910, 290983, 68500, 94609, 150884, 62097, 95262, 161522,
    269905, 112383, 357775, 109661, 124950, 12719, 116675, 117387, 139401, 39684, 325657, 378055,
    52952, 293653, 185812, 330280, 14792, 71756, 312890, 236415, 29004, 71426, 181270, 137021,
    54937, 38373, 97623, 170220, 226866, 16524, 190036, 137110, 197666, 51016, 82676, 236906,
    46563, 273203, 344252, 152699, 315042, 36693, 181135, 17279, 5612, 85165, 131229, 126320,
    117172, 85273, 132466, 261811, 147244, 103497, 45227, 52812, 189308, 61699, 35940, 10934,
    28346, 300280, 101022, 11501, 28397, 198148, 28693, 101626, 49948, 49953, 149069, 55598,
    236465, 299194, 62190, 96272, 13726, 111411, 113034, 270885, 28932, 206523, 304059, 176051,
    130473, 14221, 254942, 187773, 164219, 229655, 96620, 201713, 105349, 56288, 200387, 317650,
    54979, 142325, 244239, 131621, 83073, 294762, 74366, 73256, 247169, 162124, 46910, 44895,
    117628, 290077, 151671, 84582, 16635, 357805, 131814, 105434, 250440, 143367, 374596, 105498,
    193623, 140756, 73640, 149223, 389560, 16843, 65157, 143996, 4350, 14451, 337878, 230033,
    62307, 55127, 322025, 368310, 84879, 368572, 54657, 317458, 140867, 109874, 218374, 401971,
    55944, 131097, 105731, 370676, 309155, 108329, 300695, 132228, 320096, 254996, 164696, 138826,
    144249, 144265, 242453, 240507, 401997, 109950, 325193, 117157, 233805, 144335, 252912,
    164388, 15957, 164733, 206073, 98302, 55460, 206104, 325232, 322246, 252958, 126460, 273851,
    133022, 258573, 133266, 379501, 380360, 402006, 402031, 396802, 243401, 334663, 369730, 87167,
    6659, 32278, 402037, 396867, 330449, 402050, 133770, 20527, 32626, 87849, 402067, 389948,
    106241, 292209, 57872, 315844, 352663, 229181, 224645, 402094, 191726, 402100, 231090, 402115,
    402137, 364578, 376501, 20997, 402149, 32716, 360595, 402174, 374924, 380267, 58519, 390035,
    362992, 253685, 385149, 357011, 172805, 159892, 383918, 186786, 378747, 177699, 58788, 231632,
    173135, 59017, 402182, 318876, 141441, 297880, 128384, 169329, 402206, 246607, 333433, 384358,
    386000, 279012, 100270, 386030, 377142, 333474, 308520, 271957, 387044, 400252, 175437,
    395533, 42495, 221037, 207973]
private theorem eq20 : m19 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (4, 3, -1) (0, 1, 1) c20
  = m20 := by decide +kernel
private noncomputable def c21 : List Nat := [9950]
private theorem eq21 : m20 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, 7, -1) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [9950]
private theorem eq22 : m20 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, 5, -3) (0, 1, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 24 30 m22 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [108712, 78833, 63132, 78971, 157751, 37668, 285626, 63965, 127362, 260259, 34795, 68273, 167,
    298912, 284, 243483, 124466, 101055, 100634, 42929, 94064, 63139, 70024, 64649, 123093,
    148657, 129990, 115889, 10817, 11056, 180182, 53449, 189444, 199205, 42792, 46054, 124448,
    357743, 124921, 208242, 125691, 199665, 300323, 35952, 107954, 193457, 150767, 54030, 158417,
    61772, 94741, 359957, 96154, 81048, 97392, 46795, 13656, 178943, 164018, 151537, 176089,
    233952, 115383, 12117, 11691, 80638, 112542, 95373, 53800, 163878, 64941, 129796, 293954,
    250115, 292427, 209049, 180574, 140227, 180453, 112644, 206354, 299363, 50445, 81975, 322007,
    223310, 72207, 81612, 170758, 130621, 181342, 180849, 109833, 97821, 102109, 140725, 140736,
    159339, 243936, 139515, 30157, 200553, 143530, 375457, 151949, 235683, 187134, 361662, 17342,
    351014, 212679, 144807, 118271, 182508, 263553, 74901, 338407, 402218, 402225, 360588, 362893,
    323826, 313721, 256986, 306505, 22029, 326072, 357314, 398420, 185130, 298422, 331287, 334446]
private theorem eq23 : m20 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, 7, -3) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 24 30 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [9950]
private theorem eq24 : m20 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, 5, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [267827, 160687, 100642, 43537, 9983, 63068, 69661, 78789, 157751, 157735, 93934, 26701, 266358,
    78971, 94152, 100703, 199388, 284600, 34494, 100771, 123047, 140002, 285988, 285626, 169405,
    68273, 78841, 103110, 34550, 129691, 61600, 10180, 195239, 94131, 124489, 124466, 139853,
    66881, 43727, 150266, 53410, 530, 10358, 298993, 79114, 402, 34947, 242100, 293735, 38786,
    107100, 157856, 147119, 79165, 27117, 148657, 49385, 279279, 94588, 160761, 195801, 10817,
    196419, 260739, 163049, 330949, 1023, 127362, 53449, 222468, 333720, 11732, 360393, 94385,
    104294, 1434, 189472, 66388, 188234, 115889, 243544, 79025, 188222, 129986, 94741, 53685,
    334900, 108290, 584, 270741, 321382, 303850, 247978, 149902, 217546, 66464, 150949, 43933,
    199781, 80478, 43961, 103205, 27693, 300216, 259182, 189308, 195356, 198148, 158289, 208242,
    12059, 112383, 45974, 268155, 114861, 311052, 2282, 28518, 139348, 79960, 101626, 299123,
    64951, 80307, 49398, 81975, 278233, 199721, 101544, 261030, 69447, 53985, 140025, 288033,
    30733, 54072, 52885, 150884, 28397, 150905, 150994, 205876, 222569, 96154, 288074, 292453,
    81779, 170154, 180574, 125801, 383517, 71426, 164225, 104973, 113126, 236797, 370676, 151949,
    131146, 320112, 103497, 115788, 80548, 11691, 158396, 30708, 310435, 70844, 112542, 64882,
    53800, 1813, 112301, 80449, 303697, 49953, 266685, 189975, 282388, 327177, 12742, 81827,
    293491, 304673, 299386, 282630, 176023, 223206, 13859, 197270, 12946, 101839, 211720, 217962,
    40118, 140137, 130473, 108401, 13283, 103444, 81593, 322747, 393636, 189773, 365452, 312740,
    16843, 218305, 209616, 62307, 266786, 105643, 105691, 181058, 82676, 143530, 200574, 344252,
    164354, 300703, 18045, 55278, 334596, 252912, 293533, 351014, 132518, 294956, 128636, 80537,
    150810, 79720, 290983, 46117, 279597, 123522, 70598, 158405, 71045, 364361, 195265, 294162,
    54797, 12397, 339874, 71532, 252824, 151395, 299363, 50445, 294190, 223195, 96366, 402254,
    2042, 185776, 82899, 13950, 36285, 176044, 13976, 209153, 360461, 62227, 236568, 54472, 71956,
    35632, 206523, 54564, 80819, 72081, 72134, 338014, 105349, 103752, 167382, 54983, 105389,
    130611, 14365, 340973, 247183, 123389, 193738, 97821, 325294, 73393, 178303, 83393, 374596,
    311154, 162256, 322775, 56399, 286255, 334473, 273425, 179520, 73732, 113258, 4490, 244091,
    5472, 267069, 5507, 4590, 151877, 201328, 132106, 48931, 261667, 170517, 218116, 151999,
    61972, 187816, 190477, 401997, 290047, 143618, 124998, 227824, 55460, 381599, 341167, 351993,
    149465, 292558, 171530, 118288, 149520, 171574, 237298, 327504, 213208, 392800, 352240,
    145095, 18886, 145171, 313327, 247316, 145354, 402258, 247385, 148171, 182336, 402273, 305580,
    305638, 230645, 305711, 358066, 330449, 146024, 398818, 341647, 376501, 371184, 326474,
    398911, 385566, 402289, 361929, 327976, 58559, 21698, 154563, 402310, 283643, 306505, 340453,
    326072, 400480, 296996, 235075, 365001, 393183, 129059, 66703, 155504, 51656, 76526, 90453,
    402324, 246235, 393301, 225341, 399909, 216030, 393328, 348047, 321151, 384173, 269365,
    216456, 77699, 219716, 350728, 141485, 280030, 308174, 382843, 122217, 156987, 366602, 160364,
    308253, 111164, 367217, 176733, 330711, 366902, 377166, 351479, 265909, 93101, 402338, 138559,
    302138, 139013, 402353, 395529, 308677]
private theorem eq25 : m19 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (4, 1, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private noncomputable def c26 : List Nat :=
  [26580, 266314, 93947, 78774, 100634, 26846, 64649, 37541, 37668, 34321, 104187, 471, 37615,
    112232, 210940, 309, 272136, 49352, 95358, 95229, 104129, 68217, 10158, 64569, 109382, 317568,
    187500, 260916, 12117, 53842, 35952, 300280, 62097, 53675, 100938, 312632, 142858, 97619,
    40182, 73306, 16524, 51016, 287955, 100922, 68500, 101574, 266474, 124921, 80606, 37895,
    208749, 96272, 2798, 104886, 340048, 199914, 196070, 261209, 304059, 142235, 181270, 137021,
    54937, 223310, 125235, 31036, 162124, 402378, 368572, 131004, 273203, 212398, 138820, 181135,
    5612, 319533, 41219, 164733, 102585, 186786, 281748, 215124, 184814, 381294, 279012, 100270,
    260022, 271957, 402387, 292805]
private theorem eq26 : m25 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, 3, -5) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [26580, 93947, 37505, 78774, 34369, 161236, 27264, 208665, 220092, 43846, 115383, 38835, 49305,
    69826, 34605, 150053, 293846, 79865, 471, 210940, 125532, 27146, 150385, 39591, 161227,
    243158, 199509, 644, 175748, 11110, 70401, 243483, 100839, 43899, 29251, 35213, 95549, 1697,
    254473, 46729, 268122, 142858, 13686, 179092, 101006, 35956, 68500, 208831, 71008, 27956,
    208749, 220789, 299169, 288098, 101765, 209106, 2798, 104886, 277943, 189166, 321362, 14150,
    304387, 46908, 218267, 31198, 96767, 82568, 83571, 118066, 65197, 343702, 137394, 15536,
    131134, 212398, 319533, 206777, 55449, 402401, 86130, 310925, 177588, 188739, 102585, 269145,
    398894, 372916, 231337, 172901, 306616, 203153, 402422, 215124, 364829, 370264, 276888,
    299861, 246753, 160271, 324730, 139790]
private theorem eq27 : m25 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, 1, -7) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [100634, 78774, 34369, 26614, 161232, 111287, 64649, 112232, 69826, 272136, 161227, 37668,
    310416, 220092, 42638, 37846, 34321, 37541, 115383, 11883, 44613, 70066, 150053, 210940,
    45779, 64603, 68217, 34563, 266392, 269905, 11903, 260916, 317568, 45184, 125532, 39272,
    147244, 29251, 12117, 53842, 95229, 80606, 27956, 109382, 272583, 288098, 101765, 2798, 51016,
    227976, 136382, 287955, 43899, 35189, 101006, 80502, 70796, 35956, 68500, 196083, 266474,
    124921, 158285, 250115, 208749, 220789, 12674, 253621, 167040, 40000, 255705, 340048, 321362,
    196070, 54160, 14150, 181270, 223310, 125235, 72317, 16524, 140725, 164264, 83571, 65197,
    383524, 343702, 55127, 212398, 138820, 5612, 361662, 41219, 147825, 54697, 132466, 164733,
    55449, 118271, 188739, 402149, 186786, 281748, 306616, 402422, 364829, 184814, 24136, 246753,
    160271, 324730, 333433, 100270, 260022, 292805]
private theorem eq28 : m25 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, 3, -7) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 24 30 m28 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [26580, 93947, 37505, 26846, 37541, 37615, 220092, 125532, 27292, 112232, 38835, 69826, 49305,
    210940, 115382, 10469, 471, 175748, 10158, 27146, 61582, 150385, 27409, 95229, 11110, 53675,
    37895, 187500, 158525, 261995, 287955, 35956, 266474, 266649, 95549, 208749, 268122, 142858,
    35521, 73306, 143220, 179092, 63110, 136382, 369527, 260916, 68500, 101008, 64909, 28124,
    158285, 269905, 27956, 46738, 96292, 209106, 104886, 206510, 277943, 273299, 304020, 14150,
    304059, 181270, 30978, 137021, 187769, 50144, 304387, 46908, 218267, 82568, 83571, 118066,
    65197, 383524, 113221, 137394, 131004, 113347, 131134, 5612, 117115, 319533, 341026, 190295,
    206777, 208958, 402401, 177588, 389858, 102585, 398894, 372916, 172907, 215124, 365154,
    102871, 370264, 381294, 100122, 276888, 324730, 52194, 139790, 399540]
private theorem eq29 : m25 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, 1, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [267827, 111287, 43537, 9983, 100642, 63068, 34321, 100634, 69661, 63132, 78785, 157751, 93934,
    157735, 37541, 52564, 64649, 94152, 199388, 37668, 37615, 260259, 124489, 285626, 94064,
    124466, 78971, 115383, 68273, 78833, 45184, 112232, 94407, 94131, 195239, 61600, 272136, 284,
    38786, 285988, 78997, 402, 101055, 107100, 43727, 300218, 293735, 10180, 243483, 139853,
    79114, 140002, 125147, 69812, 279279, 107051, 68217, 37846, 175769, 150053, 94588, 148657,
    10821, 226451, 266392, 163049, 236371, 115889, 243544, 64603, 333720, 196419, 187500, 217644,
    222468, 195356, 269905, 1739, 129796, 140032, 158061, 11883, 111323, 104320, 260766, 45807,
    188222, 312133, 70796, 199205, 43961, 317568, 136382, 80606, 11100, 109382, 11903, 334900,
    94385, 189444, 150949, 140027, 158407, 199781, 64951, 66388, 125691, 100938, 149902, 169405,
    10459, 260916, 95229, 129990, 158248, 300280, 142747, 94741, 221058, 209049, 114861, 277827,
    100922, 53842, 95358, 68500, 30733, 150884, 95262, 79960, 892, 266610, 27693, 27344, 199721,
    66464, 35191, 53779, 53985, 35952, 124921, 198148, 151017, 28693, 38121, 101626, 208242,
    205876, 112383, 292453, 81048, 180574, 74302, 14150, 187769, 17372, 293533, 351014, 54697,
    147244, 12305, 12117, 101544, 189308, 69447, 80548, 11691, 158396, 38969, 107954, 54072,
    62097, 129889, 112301, 150926, 61772, 250115, 266685, 312632, 96225, 12674, 272583, 170154,
    320603, 46795, 12849, 81975, 253621, 2798, 36285, 166282, 4079, 140137, 181270, 130473,
    125235, 97623, 31036, 103444, 167382, 16524, 107483, 209616, 62307, 322025, 113312, 143530,
    255852, 164354, 235683, 138820, 360529, 131229, 361662, 17342, 252912, 132466, 294956, 322246,
    70682, 80537, 261030, 125702, 28346, 310435, 70844, 112542, 266474, 53800, 28389, 80446,
    49948, 104642, 294162, 198511, 327177, 12397, 180453, 116191, 299363, 330280, 50445, 211807,
    325036, 167040, 12946, 13950, 176044, 217783, 340048, 209153, 64992, 222852, 360461, 199914,
    48344, 196070, 261209, 116399, 14932, 169930, 101839, 54160, 315001, 312890, 206523, 223310,
    151537, 96620, 130271, 54979, 142325, 131621, 170758, 104973, 322747, 181342, 247169, 162124,
    140679, 402382, 190036, 189785, 16635, 97821, 147714, 279367, 178303, 72427, 140725, 189837,
    226935, 125268, 374596, 311154, 159339, 16843, 105561, 383524, 402438, 337878, 55127, 367390,
    368572, 243936, 139515, 51016, 268408, 36576, 261667, 140887, 370676, 151949, 300703, 17279,
    5612, 187816, 401997, 41219, 178214, 143618, 164733, 55449, 330362, 149465, 300799, 118271,
    149520, 327504, 341324, 213208, 379501, 148169, 402273, 288763, 305711, 352346, 213822,
    288860, 376503, 402149, 398911, 367768, 334731, 402451, 362992, 306505, 186786, 231675,
    326072, 402422, 393183, 129595, 238029, 247767, 155504, 8663, 324413, 348047, 307505, 121342,
    184814, 193125, 24136, 174753, 357314, 216456, 219716, 24840, 280030, 246753, 242078, 382843,
    160271, 122217, 301434, 391541, 402475, 100270, 377166, 298422, 139009, 400252, 175437,
    395533, 324823, 292805, 326629]
private theorem eq30 : m19 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (4, 3, -3) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [266314, 78774, 52692, 104187, 34648, 69334, 94335, 317, 208670, 10325, 34628, 10247, 287987,
    208138, 210940, 100771, 150266, 27099, 38893, 11738, 63110, 180182, 123093, 63139, 94773,
    45989, 94254, 37628, 484, 217546, 293860, 361399, 361408, 519, 66964, 402493, 402503, 64573,
    101574, 163878, 193457, 150767, 54030, 158168, 96154, 193537, 139401, 331641, 187747, 71426,
    105731, 181135, 304636, 199509, 52812, 290983, 28669, 95373, 11029, 64941, 208834, 94813,
    104133, 359957, 205564, 82814, 81626, 255622, 253641, 96366, 164018, 344280, 217798, 279316,
    137021, 54937, 164219, 72207, 193709, 153134, 137110, 84582, 102109, 226684, 73640, 163243,
    54657, 140867, 273203, 108329, 14653, 109960, 351993, 391561, 87167, 133770, 355693, 75367,
    323826, 88826, 383918, 396281, 174882, 279012, 333474, 271957]
private theorem eq31 : m30 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, 7, -5) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [26614, 78774, 284600, 160687, 161232, 104187, 34550, 26701, 310416, 27099, 129691, 34494,
    210940, 150266, 147119, 272007, 584, 11732, 360393, 108290, 315975, 311052, 217546, 330949,
    28057, 242100, 79165, 160761, 46117, 158289, 53685, 44613, 287955, 142722, 139348, 290024,
    1434, 80449, 361399, 96154, 288098, 13894, 55278, 103172, 43899, 115788, 52885, 43933, 70598,
    103205, 130309, 253641, 96366, 255705, 180623, 217962, 71956, 142235, 268567, 108401, 81593,
    72317, 140867, 200574, 273203, 61972, 334596, 147825, 132518, 244133, 313327, 145643, 188739,
    323826, 383394, 364829, 393328, 121418, 375813]
private theorem eq32 : m30 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, 5, -7) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [266314, 78774, 48814, 160687, 161232, 52692, 26701, 104187, 180182, 309, 34550, 79165, 150266,
    44613, 210940, 11732, 27099, 38893, 272007, 208138, 46117, 108290, 94335, 290024, 45989,
    303726, 27264, 310416, 37628, 63139, 217546, 28057, 158289, 361399, 53685, 396015, 311052,
    402503, 64569, 101574, 163878, 70598, 193457, 150767, 158168, 96154, 331641, 108401, 105731,
    34628, 97302, 52812, 290983, 1434, 11029, 104129, 103205, 359957, 205564, 81626, 301866,
    149069, 255622, 253641, 402517, 255705, 147391, 142235, 208264, 54937, 72207, 193709, 340969,
    153134, 72317, 84582, 226684, 143384, 153276, 218357, 54657, 140867, 30229, 108329, 149301,
    334596, 152908, 244141, 344563, 188739, 355693, 114212, 323826, 383394, 174882, 402543]
private theorem eq33 : m30 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, 7, -7) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 24 30 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [266314, 78774, 284600, 160687, 52692, 69334, 104187, 34550, 26703, 94335, 309, 10247, 100703,
    10325, 150266, 103110, 10813, 208138, 210940, 11732, 27099, 38893, 46117, 1023, 108290, 44613,
    147119, 70141, 330949, 94254, 37628, 311052, 1434, 361399, 229384, 584, 66964, 217546, 287955,
    402503, 64569, 101574, 158289, 53685, 96154, 331641, 187747, 71426, 164219, 137110, 181135,
    79018, 199509, 115788, 52812, 290983, 43933, 70598, 104129, 205564, 294054, 81827, 96366,
    402254, 268567, 108401, 54937, 72081, 193709, 130611, 340969, 222932, 322775, 140867, 105731,
    273203, 170517, 149301, 334596, 132518, 304636, 313327, 145643, 87167, 253685, 51656, 269365,
    279012, 271957]
private theorem eq34 : m30 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, 5, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35c0 : List Nat :=
  [26580, 93947, 43537, 266314, 93934, 157751, 26703, 37541, 266358, 140002, 78971, 100703,
    285988, 104187, 68304, 107001, 10325, 37615, 103026, 309, 195239, 169395, 112232, 10158,
    100670, 26980, 103110, 26846, 100771, 139853, 115382, 42559, 94131, 471, 38786, 61600, 43727,
    107773, 10247, 61568, 94176, 272136, 175748, 94533, 10817, 139952, 298984, 127385, 196419,
    104294, 208138, 45753, 127362, 188222, 64569, 330949, 10813, 80307, 229038, 112256, 115889,
    94741, 147194, 312133, 333720, 125691, 53675, 114861, 94595, 123238, 66388, 37895, 187500,
    147119, 277827, 80478, 268155, 293979, 222590, 27683, 103134, 222569, 104129, 255608, 300216,
    136382, 158248, 104507, 369527, 27330, 1305, 95229, 266474, 198148, 2300, 38121, 104154,
    260916, 287237, 28213, 150842, 129986, 142188, 94609, 43936, 70598, 158266, 101626, 39618,
    163782, 70878, 195356, 158405, 79962, 266649, 199781, 282388, 142858, 164225, 325232, 115788,
    150810, 11691, 30708, 103514, 38969, 101574, 95262, 11501, 28397, 64909, 150989, 81019, 54759,
    292453, 30785, 180574, 2242, 38373, 72126, 81593, 317650, 31110, 143220, 137110, 127100,
    117628, 190363, 17908, 261995, 190477, 267147, 131221, 126320, 212783, 212679, 341041, 31784,
    117263, 147244, 70682, 128636, 261030, 2282, 79720, 293910, 1102, 101008, 1813, 28124, 28693,
    96154, 272681, 369129, 2420, 211629, 149059, 143035, 81762, 243700, 81827, 96272, 292294,
    293653, 185814, 364387, 71222, 223206, 81975, 223239, 300594, 50043, 12946, 104886, 198555,
    206510, 222852, 290876, 151366, 71956, 97615, 71426, 130473, 137021, 54937, 50144, 130497,
    54979, 294523, 229124, 167417, 128892, 73306, 29955, 116874, 159240, 362120, 312740, 189785,
    151743, 84879, 195726, 98114, 108095, 315042, 31624, 319533, 55325, 56120, 31668, 178183,
    144335, 164388, 117172, 206736, 132518, 190315, 255991, 31795, 84091, 3536, 256017, 159560,
    376098, 30576, 141067, 38560, 44354, 74248, 80502, 290983, 30733, 269905, 321273, 96191,
    299194, 211650, 71532, 325657, 13604, 293491, 299363, 35521, 255379, 54312, 151289, 97548,
    74309, 178943, 185776, 2052, 36285, 64992, 199914, 127563, 236568, 242333, 303160, 12461,
    261368, 383517, 304059, 181270, 54564, 348620, 222267, 268187, 167382, 130611, 340969, 247183,
    368832, 162124, 340981, 140677, 393636, 170257, 311610, 118066, 143996, 186007, 117748,
    260295, 164284, 31289, 209616, 125948, 16974, 368310, 5472, 206652, 113275, 117030, 389183,
    117832, 368572, 131004, 14536, 151877, 132106, 261667, 152596, 55944, 143530, 236912, 320112,
    209335, 181135, 5612, 117115, 187816, 164370, 303229, 227824, 380291, 206793, 304636, 206823,
    31821, 322246, 261471, 29224, 102333, 31879, 171251, 143660, 400643, 47172, 65789, 383032,
    334920, 206859, 348704, 62091, 351993, 391286, 45626, 18492, 190834, 5933, 313327, 402006,
    374275, 65874, 334663, 62572, 6659, 389858, 334956, 32278, 337923, 305711, 355643, 402548,
    251410, 118812, 327790, 354869, 41596, 387712, 371995, 371414, 292209, 376501, 249810, 323735,
    338575, 360595, 183187, 384578, 367674, 383918, 398926, 341862, 378747, 22086, 402562, 22242,
    186953, 59067, 402589, 296996, 129016, 366112, 242230, 339213, 203955, 330604, 342393, 179798,
    345637, 174321, 348047, 102871, 165453, 384173, 399935, 91346, 399963, 402602, 24225, 193279,
    24358, 160156, 47804, 333244, 340396, 399327, 47833, 193301, 318876, 402614, 381294, 134294,
    265220, 330700, 253443, 319053, 314656, 386000, 351428, 395509, 402338, 335087, 271957,
    402387, 139013, 122506, 391257, 351490]
private theorem eq35c0 : m19 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (4, 1, -1) (0, 1, 1)
  c35c0 = m35c0 := by decide +kernel
private noncomputable def c35c450 : List Nat :=
  [402628, 325569, 354167, 34192, 205059, 329494, 319275, 333643, 354918, 329928, 308776, 390486,
    168332]
private theorem eq35c450 : m35c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (4, 1, -1) (0, 1,
  1) c35c450 = m35 := by decide +kernel
private theorem eq35 : m19 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (4, 1, -1) (0, 1, 1)
  (c35c0 ++ c35c450) = m35 := (fastChain eq35c0 eq35c450)
private noncomputable def c36 : List Nat := [9950]
private theorem eq36 : m35 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, 3, -1) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [69608, 69661, 78789, 94152, 63068, 269587, 101, 109178, 293735, 124466, 78894, 78826, 199388,
    77, 52564, 298993, 79165, 284600, 34494, 340017, 242100, 10358, 34947, 34550, 38835, 1165,
    27146, 26996, 139868, 78841, 157856, 53587, 39334, 199562, 66881, 321382, 37762, 11315, 402,
    79293, 10781, 139883, 10180, 79114, 139348, 52885, 150884, 45974, 53811, 28205, 26886, 311052,
    27409, 66464, 28518, 54072, 247978, 334596, 63110, 310423, 100922, 101544, 254343, 53985,
    140025, 53800, 95549, 334900, 299437, 82055, 294473, 103752, 113126, 72314, 252912, 290047,
    218458, 199721, 142830, 189308, 80548, 158396, 150949, 199246, 193493, 266624, 163834, 1434,
    11029, 64882, 158289, 80449, 299123, 49953, 364361, 360393, 218187, 112407, 255687, 54797,
    327177, 12742, 180584, 206354, 127757, 304673, 299386, 282630, 217773, 13950, 209153, 277943,
    175887, 117433, 5341, 116007, 30978, 105349, 84417, 223346, 46908, 117524, 123389, 82568,
    189773, 105561, 62307, 110207, 113347, 15906, 124998, 55460, 30435, 127901, 5132, 325312,
    310305, 163955, 126473, 290975, 145354, 230645, 330449, 395197, 341647, 369195, 20997, 326474,
    398911, 326072, 225341, 399909, 321151, 99821, 402644, 365043, 276888, 77699, 350728, 400774,
    357439]
private theorem eq37 : m35 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, 1, -3) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [267827, 69661, 78789, 94152, 63068, 52564, 180164, 34321, 284600, 199388, 78826, 260661,
    124489, 69334, 34494, 68273, 94335, 34550, 10358, 34947, 94254, 45184, 37628, 148657, 52692,
    285678, 322422, 78841, 49352, 195251, 79018, 100938, 149902, 157856, 100922, 129796, 10180,
    139348, 70796, 193493, 44647, 402, 66964, 53779, 12158, 95358, 140027, 208242, 334900, 201713,
    113126, 26886, 311052, 66464, 189308, 53842, 53985, 163834, 53800, 80606, 80446, 1317, 61772,
    12742, 320603, 142871, 29004, 14305, 151949, 252912, 218458, 15957, 294937, 293533, 199721,
    52812, 101544, 158396, 150949, 46117, 68500, 1434, 112542, 54072, 300280, 64882, 43933,
    151017, 150926, 205876, 112383, 45974, 96229, 294162, 55598, 180584, 127757, 272729, 217773,
    299437, 209153, 196070, 116399, 4079, 54500, 206523, 72081, 367314, 96620, 105349, 103752,
    142325, 46910, 226866, 16524, 56399, 230033, 237144, 62307, 55127, 4590, 218374, 401979,
    164354, 300703, 320096, 254996, 149301, 401997, 41219, 178214, 230014, 166426, 164733, 261811,
    55460, 126460, 145354, 402031, 57125, 288763, 227100, 330449, 20997, 377602, 186786, 231675,
    326072, 24808, 350728, 100270, 265909, 93101, 384436, 387044, 175437, 221037]
private theorem eq38 : m35 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, 3, -3) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 24 30 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [9950]
private theorem eq39 : m35 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (8, 1, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40c0 : List Nat :=
  [48109, 69608, 166771, 38761, 157773, 26675, 101, 37541, 63971, 160726, 293735, 34650, 103065,
    94030, 66943, 78894, 293746, 107005, 114844, 27140, 34676, 139824, 38916, 34540, 107833,
    42639, 272224, 66881, 49253, 44552, 26712, 66342, 10325, 45771, 61582, 243502, 142061, 186650,
    115562, 310709, 10880, 302470, 142101, 125623, 27612, 79215, 10999, 236298, 193368, 27330,
    235440, 115472, 243123, 210776, 327132, 64708, 870, 54011, 282359, 163058, 365057, 42960,
    115683, 217568, 37795, 70062, 10525, 115589, 235409, 266570, 319315, 11777, 147192, 48266,
    28197, 11658, 136382, 79909, 123145, 125226, 302316, 289942, 52722, 266624, 12075, 28085,
    28213, 29282, 45377, 71504, 28518, 39404, 70816, 260895, 37882, 1414, 44073, 11248, 11691,
    129930, 150842, 163873, 44086, 268098, 268478, 95402, 150756, 160806, 63319, 42644, 38967,
    28111, 299077, 28693, 95456, 53951, 95391, 127416, 115788, 80502, 136436, 271388, 139034,
    260949, 48595, 129975, 279593, 70549, 95646, 280390, 142830, 287237, 35076, 53800, 112546,
    101022, 299123, 79536, 12192, 44799, 321273, 369121, 189624, 130300, 211614, 242395, 62123,
    292427, 199817, 180338, 200872, 64843, 222738, 143027, 3818, 261099, 180584, 62186, 40033,
    116315, 303160, 95874, 140185, 36368, 200355, 36089, 272435, 5318, 85609, 112407, 54797,
    40638, 36180, 103572, 64860, 236516, 178958, 350443, 17772, 300428, 399628, 116382, 200283,
    217676, 54922, 62301, 29835, 82475, 167362, 72175, 54604, 272505, 260165, 143013, 96219,
    196489, 354394, 149059, 170133, 299194, 130152, 312182, 36287, 166316, 64992, 71344, 109524,
    261366, 222051, 158574, 346180, 71989, 82371, 38333, 312852, 147318, 38373, 50144, 229655,
    223652, 12564, 272108, 315612, 130271, 71501, 110126, 16604, 190108, 217857, 304436, 402662,
    84615, 16681, 249766, 131902, 176156, 140736, 212005, 153253, 129213, 304486, 140757, 259272,
    255339, 239890, 304503, 280996, 170905, 14536, 170916, 5551, 4716, 346285, 46632, 15894,
    181561, 166441, 190315, 206073, 152913, 56155, 131300, 206088, 334352, 242925, 208958, 56183,
    222694, 30403, 137623, 85422, 4971, 201441, 51185, 63476, 322840, 74016, 117907, 137643,
    248078, 273267, 5187, 178232, 208312, 193514, 104577, 222711, 360403, 127771, 248883, 104697,
    197406, 281496, 243749, 292432, 5341, 168511, 30951, 128875, 49776, 109558, 254510, 31036,
    236435, 226594, 130621, 137062, 229885, 14383, 137094, 179474, 127572, 29948, 268626, 239692,
    262344, 273053, 159240, 17876, 249586, 193738, 16557, 212488, 243356, 83344, 109846, 223374,
    189811, 97879, 347849, 194188, 212523, 223399, 382698, 105492, 40928, 193622, 241311, 285732,
    116984, 83571, 65212, 117784, 140816, 343709, 136860, 132002, 250687, 41077, 4526, 117832,
    31455, 15523, 171026, 255991, 97061, 261844, 205820, 41273, 181176, 51212, 378416, 346795,
    193835, 128947, 3633, 340811, 261503, 138868, 16292, 31951, 63260, 193855, 267204, 198555,
    97665, 128892, 340969, 143906, 102023, 261995, 303271, 273076, 137205, 109577, 338140, 188354,
    222998, 50860, 339681, 310237, 65490, 72518, 278003, 200464, 84879, 209645, 73887, 151877,
    30362, 117263, 201417, 123919, 67607, 233832, 47156, 141067, 273634, 131552, 178411, 310305,
    149415, 181784, 355378, 181794, 85948, 402685, 190624, 287915, 218617, 132900, 352107, 368863,
    18492, 47206, 190872, 393683, 402700, 316224, 295323, 118320, 196795, 282881, 5683, 133090,
    373934, 133152, 402714, 56706, 335814, 197857, 56779, 402721, 393541, 248579, 268911, 18806,
    5834, 353929, 373612]
private theorem eq40c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (2, -1, 1) (0, 1, 1)
  c40c0 = m40c0 := by decide +kernel
private noncomputable def c40c450 : List Nat :=
  [402748, 251056, 369628, 402754, 69267, 220882, 256238, 295532, 268952, 283014, 86655, 86695,
    69105, 19169, 400172, 320496, 213708, 288738, 19823, 258689, 389599, 402769, 237765, 344724,
    402797, 19901, 230645, 145891, 223964, 402804, 202333, 322092, 327677, 288826, 133770, 213776,
    381831, 98810, 224139, 334506, 251368, 194588, 393915, 402826, 44936, 197934, 271103, 391708,
    399730, 335246, 202677, 219096, 371895, 57729, 313493, 102499, 172025, 323365, 134020, 399762,
    102556, 118914, 118940, 32554, 402847, 378182, 313966, 399044, 401463, 155227, 375338, 89881,
    76254, 89985, 238029, 332869, 402857, 402865, 402890, 114493, 173675, 309938, 215381, 387885,
    309996, 285848, 283927, 369963, 297154, 8589, 392338, 48730, 245918, 184167, 292365, 99542,
    51681, 336442, 360878, 264434, 363344, 245976, 312037, 402901, 342190, 248130, 367953, 402913,
    240892, 402929, 399180, 121027, 370038, 174016, 289397, 402958, 339833, 155807, 241803, 59827,
    289484, 276241, 41931, 249230, 155931, 402970, 334528, 396216, 328946, 331216, 23890, 156287,
    371762, 289626, 63880, 33632, 216013, 165425, 60400, 399225, 207778, 264908, 204181, 324440,
    400210, 121493, 347714, 396515, 216161, 62809, 399275, 314317, 121578, 402981, 33785, 388707,
    91536, 246409, 204314, 347762, 121693, 370336, 402994, 386245, 184952, 9908, 193301, 318853,
    246503, 148401, 134181, 185044, 24695, 232636, 350703, 285227, 403013, 403030, 111098, 146327,
    77699, 350709, 146356, 185103, 400016, 403050, 225794, 280648, 92106, 252316, 77947, 277043,
    403058, 403074, 363488, 385921, 232737, 265377, 246609, 176615, 403103, 175008, 363585,
    403106, 246666, 286143, 403135, 345789, 392522, 392537, 246751, 373301, 292071, 78319, 232850,
    400045, 253860, 149741, 122296, 47992, 66754, 403143, 25491, 285946, 385974, 42407, 400099,
    403162, 279041, 354616, 334411, 343022, 25961, 353581, 126875, 333536, 125414, 62992, 48077,
    403168, 382914, 204989, 93468, 226284, 210650, 308690, 149863, 389707, 169380, 34244, 226372,
    387286, 208023, 160621, 175547, 210672, 285411, 327020, 78565, 324968, 350833, 308795, 398280,
    271291, 335397, 104037, 298852, 355175, 325620, 169139, 157641]
private theorem eq40c450 : m40c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (2, -1, 1) (0, 1,
  1) c40c450 = m40 := by decide +kernel
private theorem eq40 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (2, -1, 1) (0, 1, 1)
  (c40c0 ++ c40c450) = m40 := (fastChain eq40c0 eq40c450)
private noncomputable def c41 : List Nat := [9950]
private theorem eq41 : m40 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (4, -1, 3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat := [9950]
private theorem eq42 : m40 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (4, -3, 1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [9950]
private theorem eq43 : m40 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (4, -1, 1) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 24 30 m43 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [9950]
private theorem eq44 : m40 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (4, -3, 3) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 24 30 m44 maskTab R03.flagTab = true := by decide +kernel

private theorem done1 : Certified 23 29 dirs23 dirs29 (1,2,4) (2,1,1) (0,1,1) R03.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq1
    sp1
private theorem done4 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,-1,-1) (0,1,1) R03.union m3 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,-3,-3) (0,1,1) R03.union m3 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,-1,-3) (0,1,1) R03.union m3 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done7 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,-3,-1) (0,1,1) R03.union m3 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq7
    sp7
private theorem done3 : Certified 23 29 dirs23 dirs29 (1,2,4) (4,-1,-1) (0,1,1) R03.union m2 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq3 done4 done5 done6
    done7
private theorem done9 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,-5,-5) (0,1,1) R03.union m8 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,-7,-7) (0,1,1) R03.union m8 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,-5,-7) (0,1,1) R03.union m8 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done12 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,-7,-5) (0,1,1) R03.union m8 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq12
    sp12
private theorem done8 : Certified 23 29 dirs23 dirs29 (1,2,4) (4,-3,-3) (0,1,1) R03.union m2 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq8 done9 done10
    done11 done12
private theorem done14 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,-1,-5) (0,1,1) R03.union m13 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,-3,-7) (0,1,1) R03.union m13 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,-1,-7) (0,1,1) R03.union m13 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done17 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,-3,-5) (0,1,1) R03.union m13 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq17
    sp17
private theorem done13 : Certified 23 29 dirs23 dirs29 (1,2,4) (4,-1,-3) (0,1,1) R03.union m2 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq13 done14 done15
    done16 done17
private theorem done18 : Certified 23 29 dirs23 dirs29 (1,2,4) (4,-3,-1) (0,1,1) R03.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done2 : Certified 23 29 dirs23 dirs29 (1,2,4) (2,-1,-1) (0,1,1) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done8
    done13 done18
private theorem done21 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,7,-1) (0,1,1) R03.union m20 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done22 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,5,-3) (0,1,1) R03.union m20 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq22
    sp22
private theorem done23 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,7,-3) (0,1,1) R03.union m20 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,5,-1) (0,1,1) R03.union m20 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done20 : Certified 23 29 dirs23 dirs29 (1,2,4) (4,3,-1) (0,1,1) R03.union m19 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done26 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,3,-5) (0,1,1) R03.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,1,-7) (0,1,1) R03.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done28 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,3,-7) (0,1,1) R03.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq28
    sp28
private theorem done29 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,1,-5) (0,1,1) R03.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done25 : Certified 23 29 dirs23 dirs29 (1,2,4) (4,1,-3) (0,1,1) R03.union m19 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,7,-5) (0,1,1) R03.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,5,-7) (0,1,1) R03.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,7,-7) (0,1,1) R03.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done34 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,5,-5) (0,1,1) R03.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done30 : Certified 23 29 dirs23 dirs29 (1,2,4) (4,3,-3) (0,1,1) R03.union m19 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,3,-1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,1,-3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done38 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,3,-3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done39 : Certified 23 29 dirs23 dirs29 (1,2,4) (8,1,-1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done35 : Certified 23 29 dirs23 dirs29 (1,2,4) (4,1,-1) (0,1,1) R03.union m19 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done19 : Certified 23 29 dirs23 dirs29 (1,2,4) (2,1,-1) (0,1,1) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done25
    done30 done35
private theorem done41 : Certified 23 29 dirs23 dirs29 (1,2,4) (4,-1,3) (0,1,1) R03.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (1,2,4) (4,-3,1) (0,1,1) R03.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done43 : Certified 23 29 dirs23 dirs29 (1,2,4) (4,-1,1) (0,1,1) R03.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq43
    sp43
private theorem done44 : Certified 23 29 dirs23 dirs29 (1,2,4) (4,-3,3) (0,1,1) R03.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq44
    sp44
private theorem done40 : Certified 23 29 dirs23 dirs29 (1,2,4) (2,-1,1) (0,1,1) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done0 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,0,0) (0,1,1) R03.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2
    done19 done40

theorem complete : Certified 23 29 dirs23 dirs29 (1,2,4) (1,0,0) (0,1,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo8.R03.PosX
