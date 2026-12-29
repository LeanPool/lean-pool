/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R03Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R03.PosX
/-- Packed bitset 0 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask0 : Nat := sunMask% [
  "f8f854f4f03bf3f3f0f0f0f4f0f810fff0a0fffff2f4fffcfdfc88faf8fffffff2f2f2fff1f10ff0ffffff",
  "ff44f0f04ffcffffffff11f1f94ff4f4ffffff96f021b3f131f2f2affaf0f8a2f0f082ff20f7f5bffaffe8",
  "a2f430fffffff2f1b09bf131g12/c2f2ag13/b3f3fbc6f46440fab455ff30g13/4f2f8cffaf8c0ff38f5f7",
  "f5f8faf8g13/0f23057f775c3f333g12/40f2b4fffffff1f3b944f67c26fa3615f0341ff135fff034f4f0f",
  "f14f07485ff34f4ffb4fcf8fc84f134g12/37f337f5ffb7ffffff44f136g12/15f33d4ff47644fc64fcf46",
  "455f57dfffffff5f5fd44f464c4ff6cf4f4edfcfceec4f674fffffff4fc7457f575f7f677ffffff4cf4656",
  "4f4e4fffffff7f57d44fc6444fc65ffffff55f575f4f465f4f5fd45f465c4ff6df6f4edffffffc4f475fff",
  "ffff4f6f557f77567f677ffffff44f4f544f4e5ffffff77f77f44f4f5f8fb60fcf160f9f5f1f8f160f8f1f",
  "8fffffff8ff60fff5e6f8f9e8f8f9f9fffffffff370fbf1f1f9f173fffffff8f1f0fcf1e1fffffffdf57ff",
  "cf564b3ff3197ffb19bff33f7ff75fbfff9d3ff7197ff31f3ffb5fbfff993fff1fffffff3ff3193ff31f3f",
  "f3bffffffdbffbfd7fffdffffffb7ff3fd7ff75f1fb73f5f1f1f1f171f9f171f1f1f9f9f171f9fff9f3fff",
  "ff9f9f9g13/1f171f3fff1f1f17ffffffff1f171fff1f1fffffff1f179fdfd75ffff209ff8a81ff131fff0",
  "20fff0fc1ff1718fff20fffcacfffce89ff53g10/4741ff1310ff033ffffffcff828fff4f4g18/99f9b91f",
  "f13111fd35fff333f3f3ff15f17195fff5f1ffb5fff9fff1f531fffffff5f13f33f3333bff33ffffff51f1",
  "3111f1f9ffffff11f13955f57500ff2014ff2011fff1f8ffa8f2fff830ff62c4ff6ff0ffa4f8ffef8fff34",
  "fffffff0ff383fff330fff33ffffff40fff400fff0ffffff11ff3f4fff6400fa2014f02f11f139f0f021f0",
  "f1f820f06086ff20fffffff8f8e880f8f2fffffff0f030f3f13123f233g12/08f1f2ffffff11f1bffff464",
  "82f8f094f0f091f1f1f0f0f4f0f2f880f0f0a0fff0f4fef4faf8f880f4f0fffffff0f0f2b3f1f189f8ffff",
  "ffffc0f1f082f0f8ffffffd5f5fdc4fff54cfcfc54fffc11f1fbf0f0f9f1f1f923f2fa80fff8f1f5fdf8fa",
  "f988f0f8fffffff4f6fc9bf9f905f1ffffffffc0f2f800f2f8ffffff11f9f945f4fc93fd3f37f22f19f1ff",
  "f4f02ff1f0ffffffff81ff2ff0f4aff9f8ef80f03ffffffff2f23f3bf33f09f03fffffff51f13f00f0ffff",
  "ffff11f1bfffffff02ff2856ff6c13ff3ff6ff6cf2fff802ff6882ff28f2ffacfbffe882ffbffffffff2ff",
  "3c13ff39a3ff3bffffff42fff846ffecffffff13ff3d56ff7e88ffab9cf9aa11f133f1f13fffffff0ff06e",
  "f1ff33f0f4a6f8f9ef8ff0b2fffffff0ff325ff13701f033ffffff40f02211f1b3ffffff77f33fccfcef80",
  "f8209cf0a091f139f1f020f2f0f8ffffff81ff20f0f4e4f8f8ea80f030fffffffff0b0d7f575c5f47fffff",
  "ffcff8a880f0f0ffffff93ff39c4f46480f8f894f0aaf1f179f0f429f6f2fa80f068a8ffe8f2f4acf9f9f9",
  "a0f0f8g12/d3f1fb83f23ffffffff0f0f8cff4ecffffff91f139c4fc6c1ff83814ff303ff3f3f0f030f0f4",
  "ff4ff4f4ccfffcf6f6fffaf8f882f038fffffff8f03f13f13153f133ffffff40f03010f0b0ffffff11f139",
  "44f4748cf9a814f12055f577f0ff20f0f1f800f16180fff2f2f5e4f9f9e880f130fffffff0f1b0f3ff31g1",
  "2/c8f9a804f1a0ffffff11f1f966f76600f92014f46011f131f2f222f8f0f800f060fffffff0ffa4f8faef",
  "80f038fffffff0f0f013f13589f9bfffffff40f02000f8a0ffffff11fb3d44f664f8f8a8f4f424f1f131f0",
  "ff20f0f8fcf0f8e0f1ffa0f2f4acfffffff0f030g13/3f131f9f2b3fffffff0ff20f0f0a8g13/4f4f411f9",
  "3555f575fffffff5f13df1fbfd31f5f591ff3df1f5b5f9f9fd91f135fffffff3f3f71bf13511f13fffffff",
  "51f13f31f1f5ffffff11f1fdd5f57502f8ff16f02113f135f2f261f2f0f922f06192ff21fff4a5fefced8f",
  "f8f1fffffff2f43113f1310ff033ffffff46fff502f0a1ffffff53f1396ef667f0f820fcf020fdfdfdf0f4",
  "30f4f0f8f0f064f0ff60f0f4a4f8f8eff0f030fffffff0f0f0fff775f1f0b3fffffff4f022f8fffcffffff",
  "f1f139f4f47444fc6f54f0f0f1f531f6f464f0fff880f460c0ff2ff4f4ecffffff80f134fffffff4f474f3",
  "f13101f833g12/04f0a0fffffff1f939ffffff20f82235f022f1f13ff2f22ff8f8fb64ff76fffffff0fca6",
  "fafafag13/0f5323ff13365f477ffffff60f02260f8a3ffffff37f1fbf4f4e6g120/"]

/-- Packed bitset 1 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask1 : Nat := sunMask% [
  "f8f014f0f033f3f3f0f0f0f0f0f810fff080fffff0f4fffcfdfc88f8f8fffffff2f2f2fff1f10ff0ffffff",
  "ff40f0f04ff4ffffffff11f1f94ff4f4ffffff96f02193f131f2f02ff2f0f882f0f082ff20f3f5bffaffe8",
  "82f030fffffff2f13093f131g12/c2f02g13/b3f3fbc6f46440fa3055ff30g13/0f2f8cffaf8c0ff30f5f7",
  "f5f8faf8g13/0f23057f77541f333g12/40f2b0fffffff1f33944f67426fa3615f0341ff135fff034f4f0f",
  "f14f07485ff34f4ffb4fcf8fc84f134g12/37f337f5ff37ffffff44f136g12/15f13d4ff47644fc64f4f46",
  "455f575fffffff5f5fd44f464c4ff64f4f4e5fcfcecc4f474fffffff4f47457f575f7f677ffffff44f4654",
  "4f4e4fffffff5f57d44f46444fc65ffffff55f575f4f465f4f5fd45f465c4ff65f4f4e5ffffffc4f475fff",
  "ffff4f47557f57567f677ffffff44f4f544f4e5ffffff77f77f44f4f5f8f960fcf160f9f1f1f8f160f8f1f",
  "8fffffff8ff60fff5e4f8f9e8f8f9f9fffffffff170fbf1f1f9f173fffffff8f1f0f8f1e1fffffffdf57ff",
  "cf56493ff3197ff3193ff31f7ff75fbfff993ff7193ff31f3ffb5fbfff993fff1fffffff3ff3193ff31f3f",
  "f33ffffffdbffbfd7fff5ffffffb3ff3fd7ff75f1f971f5f1f1f1f171f1f171f1f1f9f1f171f9fff9f3fff",
  "ff9f9f9g13/1f171f3ff71f1f17ffffffff1f171fff1f1fffffff1f179f5f575ffff209ff8a81ff131fff0",
  "20fff0f81ff1718fff20fffcacfff8e89ff13g10/4741ff1310ff033ffffff4ff020fff4f4g18/99f9b91f",
  "f13111f131fff333f3f3fb11f17191fff1f1ffb5f9f9fff1f131fffffff1f13f33f33333ff33ffffff51f1",
  "3111f1f1ffffff11f13955f57500ff2014ff2011fff1f8ffa8f0fff810ff60c4ff6ff0ffa4f8ffef8fff30",
  "fffffff0ff301fff330fff33ffffff40fff000fff0ffffff11ff3f4fff6400f82014f02f11f131f0f021f0",
  "f1f800f06080ff20fffffff8f8e880f0f0fffffff0f030f3f13123f233g12/00f1f2ffffff11f13ffff464",
  "80f8f094f0f091f1f1f0f0f0f0f0f880f0f080fff0f0f4f4f8f8f880f0f0fffffff0f0f093f1f189f8ffff",
  "ffffc0f1f080f0f0ffffffd5f5fdc4fff544fcfc54fffc11f1f9f0f0f9f1f1f923f2fa80fff8f1f5fdf8f8",
  "f980f0f8fffffff4f4fc9bf9f901f1ffffffff40f0f800f0f8ffffff11f1f945f4fc11f93f37f22f11f1ff",
  "f0f02ff1f0ffffffff81ff2ff0f4aff9f8ef80f03ffffffff2f23f33f33f01f03fffffff51f13f00f0ffff",
  "ffff11f13fffffff02ff2856ff6c13ff3ff6ff6cf2fff802ff6882ff28f2ffacfbffe882ff3ffffffff2ff",
  "3813ff3923ff3bffffff42fff846ffecffffff13ff3956ff7e88ffab9cf9aa11f133f1f13fffffff0ff062",
  "f1ff33f0f4a6f8f9ef8ff032fffffff0ff321ff13301f033ffffff40f02211f1b3ffffff33f33bccfcef80",
  "f82094f02091f131f1f020f0f0f8ffffff81ff20f0f4a4f8f8e880f030fffffffff030d7f575c5f47fffff",
  "ffcff8a880f0f0ffffff91ff39c4f46480f8f894f028f1f139f0f029f2f2fa80f06888ffa8f0f4acf9f9f9",
  "80f0f8g12/93f1fb81f03ffffffff0f0f8cff4ecffffff91f139c4f46c1ff83014ff303ff3f3f0f030f0f0",
  "ff4ff4f4ccfffcf6f6fff8f8f880f030fffffff0f03f13f13111f133ffffff40f03010f0b0ffffff11f139",
  "44f47488f9a814f12055f575f0ff20f0f1f800f16180fff0f0f5a4f9f9e880f130fffffff0f130f3ff31g1",
  "2/c8f9a800f1a0ffffff11f1f966f76600f92014f02011f131f2f222f0f0f800f060fffffff0ffa4f8f8ef",
  "80f030fffffff0f0f013f13189f9bbffffff40f02000f0a0ffffff11f13944f464f8f8a8f4f020f1f131f0",
  "ff20f0f0f8f0f060f1ff20f0f4a4fffffff0f030g13/3f131f1f033fffffff0ff20f0f0a0g13/4f4f411f9",
  "3555f575fffffff1f135f1f1fd11f17591ff35f1f5b5f9f9fd91f135fffffff3f3f713f13511f137ffffff",
  "51f13f11f1f5ffffff11f1fd55f57502f8ff16f02113f131f2f021f2f0f902f06192ff21fff4a5fefced8f",
  "f0f1fffffff2f03113f1310ff033ffffff46fff502f0a1ffffff13f13966f667f0f820f4f020fdfdfdf0f0",
  "30f0f0f8f0f060f0ff20f0f4a4f8f8eff0f030fffffff0f0f0fff575f1f033fffffff0f022f8fff8ffffff",
  "f1f139f4f47444fc6f14f0f0f1f131f4f464f0fff800f06080ff2ff4f4e4ffffff80f130fffffff4f474f3",
  "f13101f033g12/00f0a0fffffff1f139ffffff20f82235f022f1f13ff2f22ff8f8fb64ff76fffffff0f4a6",
  "fafafag13/0f1323ff13365f477ffffff60f02220f0a3ffffff31f1fbf4f466g120/"]

/-- Packed bitset 2 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask2 : Nat := sunMask% [
  "g12/7ff3f7fffffff5f1ff5ffff5f9fffff7fffffdfdfdfbg13/bfffff5f57ff7ffffffff55f5fdg12/d9f",
  "dfdfffdfdg15/5f5fffffffeffffe7f6f4defffcf7fffffffffceff4f5g11/efff7f5g12/e6f7g20/cffcf",
  "cg30/effffff8fffffdfffffdg22/dfffffebg16/d8g11/dffffddg16/9ff3f5fffffff4f2fff4f2ff9fff",
  "f4f5fff4fdfafcc4f3f4g12/37f3f7f5fff7ffffffeefffeg18/dffeg27/7f7ffc4fef6f4fffef5fffffdf",
  "efecff6fefffffffffefed7f7f7f7f6f7ffffffccf7ffecfefeg12/ccfefeg137/1fffffffag11/afff8ff",
  "fffffbfff8fafffbg13/bfff3fbfff3fffffffefffefffff9g13/efffcg252/1ff3f1g12/1ff1f1g11/dff",
  "fcfeg15/cfc5ff1f11ff5f3fffffffffdfffffcfcg30/d5fdf7fffffff3f3ffd5fdf7dffff7fffff7fff9f",
  "ff9fdfbg12/b3f3f3g13/7f7ff9ffffbffffff99fdffddfdg14/15fff1fffffff3ffff33fff3d5fffff1ff",
  "fff9ffff9ffff5g11/87ffff30ffff3ffffffcdfffc89g10/99ffffcffffcg12/9dfbf9fffffff8fbff30f",
  "ff0dffff4fffffffffaf890faf2g11/8fbf3f133f6fbg12/dcfffeffffff99fffffffffdg12/9ffbfbffff",
  "fff8faffcdfefcf8fff8fffffcfbfaff88fef8g11/abbfbffdffeg26/ddffffcefffdg132/9df9g20/91g1",
  "6/8af8g11/bff3ff3fff9f6fffffffff5f5ff88f8ffffffff9bg22/17g11/3ffff02fff89afff8f3fffefb",
  "fff882g15/c13fff9abfffbffffff4efffdeefffeffffffdffffdfefffeg12/3g17/1g10/3fffff7g23/b5",
  "ffff7dg11/7fffff9ffffbg31/df9fffffffff6f4g13/6f5fff7fdf8faf4f0f3fffffffff8faf7f5f7f7f6",
  "g11/dfefcfafag11/bfdfdfeg13/5f1fffffffff6f2ff90fffffcfffff3fffffbf9ffb0f0g14/d3f1ff93f",
  "6fffffffff4f5ffdffcg15/efeg29/efffffdg17/8ffbff8g11/8fffffdfffffdg11/dfffffeffffffffbf",
  "fffffffdg14/55f5f7fffffffcfbff4ff5f7f0fff3f3fffff9f9f891f9f1fffffffff9f8f7fff5g12/ccfd",
  "fcfcfbf8ffffff99fdf9fefffeg13/7f9fffffffff8f2fff5fdfffffffff1fffff9fbfff8f8g11/8fff7f5",
  "fff9fdfffffffff4f5fff8fcfffffffff9fffffcfeg15/5fff1fffffff1fdfff5fdf5f1fff9f3g11/9f9f9",
  "g13/7f1f1fff7f3fffffff5fffdf9fff9g13/dfdfdg25/bfbfffbf5fd9ffffdfbfff7fbf9fdfff1f5fffff",
  "ffffbff9bf1f59bf5ffffffffdffdffbbfbfdffffffdbfdfddffffdg12/5ff9f5fffffff3f3g41/dff73f3",
  "f75ff5f3ffffff57fffdfff9g37/dfffffff4f2fff0f2fff8fff8f1fff4fbfbfffffff2g11/8fff7f5f3f6",
  "f3fffffffdfffef8fffcfffffff9fff9fdfefeg25/9ffff80g11/dg10/80g22/8bg16/ccg11/9g23/7g16/",
  "77fff7fffffffdfff7fffffeg24/75fff7fffffff4fffffcg17/cfffeg120/"]

/-- Packed bitset 3 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask3 : Nat := sunMask% [
  "g25/7fbfffffff7fbfffff7g11/bg34/77g45/7g17/7g17/efffff7g59/eg37/bg41/bg17/eg34/bffbf7f",
  "ffffffefafffefaffbffff7fffff6fffafeeefbf6g35/eg21/eg32/effff6g15/efeeffefeg23/7g12/eg2",
  "0/efeg137/3g19/bg17/afffbg13/bfff3fbfff3fffffffefffefffffbg17/eg291/efeg18/7ffff73ffff",
  "3g15/efeg35/7fffffffbfbfffffff7fffff7fffff7fffbfffbfffbg36/bffffbffffffbbg35/bfffff3ff",
  "f3fffffff3g33/3fffff3g13/bg11/bfffffffffeg12/bffffbg12/bafffeg18/bbg17/bfffbbbfffbg25/",
  "bg22/bffffbfffffffaffffeffffefbfffbfffffefbffffaafffag12/bbg181/bg39/afag14/7g23/eafaf",
  "ffffffffbg142/bg17/bg10/bg93/bfffffffff7g15/7fffffffffbfbfffff3g19/7g19/bfbg11/bg21/bg",
  "15/6g11/3fffffbfbffb2feg15/3ffffb3g11/6fffffffeg17/eg29/eg29/ag41/eg32/7ffff7fffffffff",
  "bfffffffff3fff3f3fffffbfbfbbbfbf3g39/bfbg43/afag15/3fffffbfbfffafag15/7fffffbg11/6ffff",
  "fffeg37/bfffffff7g11/3fffbg13/bfffbg13/7fff3fffff7fffffff7fffffbfffbg49/bg11/bfff7g11/",
  "7g12/bbfff7g19/bg37/bg56/7bfff7fffffbg15/bg45/6fafff7fafffbfffbf3fff6fbfbg27/3fff3g11/",
  "efbfffefffffffbfffbfffefeg30/a3g23/2g40/eeg11/bg250/"]

/-- Packed bitset 4 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask4 : Nat := sunMask% [
  "g137/7g15/7fffffffdg17/5g17/dg72/effffffag59/eg34/dffff5fffffffefefffcf6g13/4fdfefcdcf",
  "ff7g12/7ffff7g13/eg22/dg32/7ffcffef6fffffffdfffffffffecffffeg31/ef7ffeeg16/cffefeg137/",
  "5fffffffeg11/bfffdfffffffbfffcfeg21/7g13/eg27/eg252/3ff3g14/bff3g17/efeg18/7ffff7g57/d",
  "f7fffffffff7g19/7fffbfffdg21/7g30/99fdffdffdg14/1g17/bg28/5g12/7ffff3g12/cfffffag17/cf",
  "fffeg25/efffffefffcfffffeg11/cfffffeg17/dg294/dff9g20/d9g16/cefdg50/dbg142/bg17/bg10/b",
  "g30/dg23/dg38/9g11/5g15/dfff7fffbfffdf5g19/7g15/dfffffbg13/bfffdg17/1fffffffffef6ff98f",
  "ffffcg11/bfbfffcg16/dbg17/ef5ffdffcg17/eg110/bg26/dfffffffffeg11/ag15/cg23/dg12/cefdfd",
  "fffbg19/eg271/bf7fd9ffffdfffff7g25/bg16/dffdfffffbfffffffffbfdfdg18/dff9g11/7g44/7bg71",
  "/ef6fffffffffafff8fdfff4fbfffffffff6g37/bfffefffffff9fffffffefeg30/99g11/dg10/ccg53/dg",
  "129/eg120/"]

/-- Packed bitset 5 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask5 : Nat := sunMask% [
  "g137/7g12/effff4fffffeg11/cfffff5g17/dg79/eg41/bg17/ag34/dffff5fffffffcfefff4fefffffff",
  "ff5fff4fdfefcd4fff4g19/dg15/eg18/dg35/dffef7g15/efedffffeg23/7g12/eg20/efeg137/5ffffff",
  "feg11/ag11/bfffcfag17/bfff7fbfff7fffffffefffeg276/1ffbf9g12/9ffbg13/dfffefeg18/5ffff31",
  "ffdf3fffffffffdg56/d5fff7g11/7fffbfff9fffbg13/7fff7g30/99fdffdffdg15/7fff3g13/7fff3fff",
  "ffff5fffffdg27/3fffff3g25/dfffffffffcg25/effffb8fffcdffffeg11/8fafbfag13/bfff9bbfffbg2",
  "5/9g262/dg23/dg17/deg16/7g18/5ffffeeg10/dg41/83fff89afffaf7fffeffffff86g16/33fffbbbfff",
  "bffffff5effffeeg21/eg12/bg17/bg10/bg30/dfffffdg17/dg38/9fffffffff7fdg13/7fffffffffbfbf",
  "5f9f3g19/7g13/dfffffbg17/dg15/7f9g14/d5fffffcfffff7fffffbfbffb0g16/d3ffff9g12/4fdffdff",
  "cg152/dg24/bg11/bfbffdffbg32/dffffffffbfffffffffbg281/bfffd9g10/7g24/9bfff5dbfdfffffff",
  "fdffdfffbfffdfffffffffdfffffffdg12/5ff9f5fffffff7g46/73ffffdffffbffffff5ffffdg49/4feff",
  "f5fffff8fffaf7fff6fbfbg27/3fff3fffffffdfffefafffcfffffff9fffffffefeg25/dffff81g11/dg10",
  "/80g22/9bg16/ceg11/dg89/dg11/dg148/"]

/-- Packed bitset 6 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask6 : Nat := sunMask% [
  "g27/bfffffff7g33/bg67/7g17/7g23/7g90/effffffbg94/bffff7fffffffffefffefeg13/6fffefeeeff",
  "f6g12/bffff7g72/effef6fffffeg11/eeffffefffffffffefffffff7g18/effefeg12/effefeg137/3g19",
  "/bg15/afeg17/bfff3g23/bg17/eg270/bffbf7g15/efeg15/efe7ffbf7g21/efeg35/7fffffffffbg19/7",
  "fffbg44/bffffbffffffbbg22/3g17/bbg39/b7ffffbg18/abg10/bbffffeffffeg31/efffefffffeg17/e",
  "g11/eg75/afffffefffag13/afffefeg17/bg179/bg21/bg16/eefeg17/bg20/eafafffffffffbg142/bg1",
  "7/bg10/bg29/bg24/bffffbg33/bg11/eg19/7fffafffffef7fffffffffefffffff7g21/afag11/bg21/bg",
  "11/afffefffffefffffbfffffffbfffeg17/bg25/eg17/eg29/eg29/eg11/eg29/eg47/bfffffffffafffb",
  "fbfffffffbfag15/bfag27/bfeg17/eg15/bg11/bg15/bfffffffbg45/bg169/bfffbg11/bfff7g11/7g12",
  "/bbfbf7g18/bbfbfffffffffbg37/bg44/7bfbg71/afffffffffafffafbfff6g29/7g19/bfffeg15/efeg3",
  "0/aeg22/eeg183/eg120/"]

/-- Packed bitset 7 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask7 : Nat := sunMask% [
  "g136/7ffff7g11/dffffff75fff5g23/df5g78/effffffbfffffff7fffbfbg44/effag17/7ff7ffff7ffff",
  "ff7ffd7ffff57fffffffd5fffeg11/4fdfefcd5ff7g31/57f577g12/55f77d5fff76g16/7g16/effffff6f",
  "fdfffffdffeffdg13/e7g28/eeg16/eg125/bfdg11/dffff7g14/bffe4fff5e6fbfbeg16/b7g24/7ffffeg",
  "10/57ffffdeeg480/dffff5ffffff1ffffff9fffaffffffbbfffffdff6fffffe6fbffefffff75fffffffdf",
  "f79g18/cffffdabfffafffffffdff7f4fff765g18/7f57ffffffff7fffeffff7efffffffffefcfffffefff",
  "ffffffcfeg36/77f5g128/7ffdffffffffb7f1fbf9f9ffffffffe7fefff9fffefff7fff9fag38/e7f6ffab",
  "fefaffffff31fdfb67fffebg11/9ff9fff7f56g13/9bff2fffffefffffefd7ff7g31/57ff7g13/13g32/ee",
  "ffffffa3fffabbfffbfffffefbfffff7g14/7eg18/6fffffefffefffffff77ff7ff7fffe9ffffbffffffbf",
  "ffbg13/bffffffdff73fff5fffffbg15/dfff3g36/77f77fdfffff9ff9fbffffffbff9bg20/dff3bfdf4ef",
  "fffaeffdg13/cfeg18/cffcefeffafeffffff97fffbf7f46efffdfbfffffff7f1fbf5f5fbffffffc3f8fbf",
  "dfffefffffffbffffe5fffeg31/7f4ffeffefeg13/7fcfefffffbg17/affffffeg10/efffffffbfffeg13/",
  "bffbg19/efffffbfffbg34/dfffbffaag12/dbfffffffdeefffffceffffeg30/cffdedfffbafffffffdbff",
  "fbffffeg244/9f5g15/33ffffffff9fdf7fdfffdfff7f7fffbg15/bg31/bfffffffff9f5fdg18/dff9fdff",
  "f76g13/dfff75g12/cffffdg10/33g18/4ffff5g12/5ffd39g11/3g13/1fffag13/bfff0fdfef4fbfffff5",
  "fff4fffffff9fef2g19/7f6f7fbfffeg15/6f6g139/7ff7ffffffff7g11/dfff7g42/e7fff7g13/7ffffff",
  "fffeg120/"]

/-- Packed bitset 8 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask8 : Nat := sunMask% [
  "g277/bg94/7ffdg15/dfffeg11/4fffefcddg37/dg14/ddfffd5ffff6g33/efffffffffdfffffdg49/eg17",
  "/eg139/dg19/bfff6g77/eg492/1g17/bg28/dg54/4ffff6g35/efffffefffffffffefcfffffeg51/dg140",
  "/bff1fbg12/effeg15/dfeg38/effffffffefafffffff9fdfbeffffeg12/dff9g21/bg16/dg53/dbg142/b",
  "g17/bg10/3fffffffffbg80/bff9g27/dfffffffbfffdg34/dffdfffffbffffffff9ffffbfffdg17/7g14/",
  "effeg20/eg38/6fffffeg17/eg32/eg59/eg44/dg37/cg39/dfdfffbg291/9fdf7g11/7fffbg47/bffffff",
  "fff9fdfdg18/dff9g38/eg53/dffdfbg43/bfff2fdfff4g11/4g37/bfffeg15/7f6g167/7g42/eg28/eg12",
  "0/"]

/-- Packed bitset 9 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask9 : Nat := sunMask% [
  "g153/dfffffffdfffdg209/dg14/ddfffeg11/cfffefcg39/dg14/ddfffddffffeg33/effffffeffdfffff",
  "fffeffdg44/eg16/eg139/dg22/ecffffeefbffeg47/eg17/eeg492/bg17/bg15/efffffeffffffdg95/ef",
  "ffffefffffffffefcfffffeg51/dg140/bff9g33/bfbg57/dfdg20/bffbg20/9fffafffffeg61/9bg40/bb",
  "fffbg11/efbg69/eg12/bfffbg13/bg10/bfffffffffbg80/bff9bg23/bbfdfdfffffbg38/dffdfffffbff",
  "ffffff9ffffbfffdg17/9g33/bfffffdg37/cfffffeg17/cg102/bg34/dg20/dffffffffdfffffffcfffff",
  "eg30/dffdedfffbffffffffdbfffbffffeg272/9fdfffffffdfffffffffbg47/bfffffffff9fdfdg167/8f",
  "ffffeg11/cg41/eg17/eg163/dg196/"]

/-- Packed bitset 10 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask10 : Nat := sunMask% [
  "g147/dfcfff7fcfffff4fff5fffffffcfffff4g17/dg69/effefffffe2fffff7f7fffbfbg20/7ffffffbfb",
  "g15/bg13/bff6ff6g14/7ffdf5g13/4f6fcddfffdf6fff4fffefcd4fff6g19/5fff7fffffffcfdfeg12/dd",
  "fffd5ffff6g12/5ffdfdfffffffff7ffdff6f5c4fffff4f5fffffefecffffcg19/7f7f7fffffffdf5fdfff",
  "dfdg11/d4ffcf6g133/bfff5fffffffcfffcfffffff8fff4fffff6f8fffdfag21/5fbfff7fffffffefffef",
  "ffffdfffffffdg40/dffff19ffff9fffff5fffff9bg17/9ffff1g12/dg10/dg12/dffff7g13/3fff3fffff",
  "ffdfffdf9fffffbfff9fffffffdfffbg19/bfffdf1g11/5fffdfffff9fffffffdfff9g18/3ff3f9g12/bff",
  "3g11/dfdfffefcg18/3ffff33ff1f3fffffffffcfdg37/3fdf7fffffffff7ffd5fff7g11/7fffbfffffff3",
  "g13/7fff7bffffbg24/99f9ffdff5f7g12/3ffff3g11/cbffff3eg22/4g12/7ffff33ffff3g24/bfffff6f",
  "fff6g25/effffaafffcaefffafffffffffaf8fafffag13/bfff9bbfbfbg25/9fbg140/b3f1fbfffffffdf7",
  "fff7f6fef4fffff7f7fffafafbg18/bbfffb77f3fffffffff5fffefffafafffffffdfdff7ffffeg12/1bf3",
  "g20/83g11/bfbff92g35/7f5g14/9bg35/efffc82fff8fffffff6fffefbfff986g16/33fffbbbfffbfffff",
  "f46g27/eg12/3g17/bg10/3fffffffffbg20/5ffff71ff9fbg15/dg32/bff9fbfffffffff5ffffffffb5ff",
  "fbf5f5fffffbfb95g23/5f5ffffffffdffdfffffbffffffff9ffffbfffdg15/3f1fffffffffef6ffffffff",
  "ecfffff7fffff9fbffa0g16/dbffffbff3fffffffff4f4fffffcg17/dg32/efffffeefffffeg10/b3g16/3",
  "bffff73g10/6g23/7g17/dffdfffffffffefdfcffffffcafffefefdfefbfbf8cffff8g30/cefdfcfffbfdf",
  "ffffffbffffeffffeg271/1f7fdfffffdf7f7f7fffbg21/bfff5f1f1fffffffffdfdfffffffdfffffff9f9",
  "fdfffff7g12/5ffff5fffffffff5fdg15/5fffffffdg18/7bffff5ff1f3ffffff5ffffdfbfbfbffffffdbf",
  "9f9g31/cfdfef5fffffafff0f6f7f6f8fbfffffff2g19/3f3f3fffffff5f5fffbfffcfffffff9fffffff5f",
  "6g25/effffa2g11/eg10/a2g22/bbg29/bg41/7fff7fffffffcfff6g24/7fffff75fff7ffffffe4fffeg23",
  "/6g120/"]

/-- Packed bitset 11 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask11 : Nat := sunMask% [
  "g153/7fcfffffefff5fffffffcfffffcg17/dg79/6fffff7g28/7ffffffbg17/bg16/7g22/5g13/4f6fffd",
  "fffff7fff4fffefcg25/5fff7g11/eg12/ddffff5ffff7g17/dg15/6f5fffffff5f7fffffefedffffcg19/",
  "7f7f7fffffffdf7fdg21/ef6g137/5g19/afffffffff6fbfffdg23/7fbfff7fffffffefffefffffdg53/1d",
  "g10/5fffffbbg17/9ffff1g12/dg10/dg12/dffff7g132/7ff3f9g15/3g11/dfdfffefeg23/3bff5f3ffff",
  "fffffdfdg161/3g17/3g23/5g17/3fffff3g35/6g31/afffcfffffefffffffffafcfefffeg13/bfffdfbg2",
  "9/9fbg141/3f1g15/7f6fff4fffff7f7g27/bffff7ff7fffffffff5fffffffafffffffffdfdff7g17/5ff7",
  "g20/dg17/deg35/7f7g14/dg42/6fff8fffffff7fffeffffff86g16/33fffbbbfffbffffff56g27/eg12/7",
  "g28/7g30/dfffff5ffdg17/dg35/9g25/bfffffffffbfbf5g23/5f5g11/dfffffbg17/dg15/3f1g21/cfff",
  "ff7fffff9fbffb4g16/dbffffbff7fffffffff4f5fffffcg75/7g16/7fffff73g10/7g23/7g17/dffdg20/",
  "dafffffffdfffbfbffdg35/defdfffffbfffffffffbg281/3f7fffffffff7f7f7fffbg21/bfff5f3f7g19/",
  "dfffffffbfbfffffff7g151/5fffffefffaf7fff6fcfbfffffff2g19/7f7f3fffffffdfffffffffcg15/7f",
  "6g31/2g22/a6g22/bbg71/7fff7fffffffdfff7g30/75fff7fffffffdg148/"]

/-- Packed bitset 12 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask12 : Nat := sunMask% [
  "g161/5fff5g111/7fffff7f7g51/bg16/7ff7g14/7ffdg15/5fffcfffffff7fff4fffefcg39/dg14/ddfff",
  "d5g38/efff5fffff5f7g71/eg139/dg19/bfff4fffff6fbg105/b9ffff9fffff5fffff9bg59/dg137/3ff3",
  "fdg15/bg11/dfdfffefeg39/cg158/bffff3g41/dg54/6g40/cfffffefffffffffefcfffffeg49/dg142/b",
  "7f1g15/7fefff5fffff7f7g45/7fffffffefffffffffdfdff7g17/9ffbg20/93g11/bfbff97g35/7g16/9b",
  "g41/7fffbg11/efbfffba7g34/67g69/7g93/9g21/5fffbf5f5fffffbfff7g37/dfffffbg17/dg15/7f1g2",
  "1/dfffff7fffffbfffff5g35/7f4fffffcg17/dg56/bg35/eg44/dg20/dbfffffffdffffffffeg35/cffdf",
  "ffffbfffffffffbg281/1g13/7f7fffbg57/9fdfdg167/0f7fff6fffbfffffff2g31/7f7g15/dfffffff7g",
  "33/bg22/ag96/7g11/dfff6g42/eg149/"]

/-- Packed bitset 13 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask13 : Nat := sunMask% [
  "g155/cfffffefff5fffffffcfffffeg17/dg79/7fffff7f7g33/bfbg15/bg13/bff7g137/5ffdfdg15/ef5",
  "c5fffff5f5fffffefedffffcg19/7f7f7g15/dg13/dfffcg139/dg19/8fffffffff6f9fffdg23/5fbfff7f",
  "ffffffefffefffffdg53/b9ffffbfffff5fffffbbg22/5g23/dg12/dg36/9fffffbg35/bfffdfbg11/dfff",
  "dfffffdfffffffdfffdg21/3fdg15/bg11/dfdfffffeg27/1g11/dfdg161/3g17/3g23/dg17/3fffff3g67",
  "/afffceffffefffffffffafcfefffeg13/bfffdfbfbg27/9fbg141/3f1g15/7fefff4fffff7f7g26/bbfff",
  "f7ff3fffffffff7fffffffefffffffffdfdff7g17/dg23/cg17/dg36/7g59/6fff9g11/effffff87g16/33",
  "fffbbbfffbffffff46g69/7g36/7g56/9fbg19/5fffbfffffffffbfbf7g23/7f5g11/dfffffbg17/dg15/3",
  "f1g20/eefffff7fffffbfbffb4g17/bffffbff3fffffffff4f5fffffcg74/b7g22/73g10/7g23/7g17/dff",
  "dg20/cafffffefdffffffffeg35/cefdfffffbfffffffffbffffeg276/1g11/7f7f7fffbg21/bfffff3f3f",
  "ffffffffdfffffffffdfffffff9fbg159/5fffffefff2f6fff6fefbfffffff2g19/7f3f3fffffff5ffffff",
  "fffdg15/7g362/"]

/-- Packed bitset 14 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask14 : Nat := sunMask% [
  "g161/5fff5g13/dg90/effffff2fffff7fffffbg47/bg16/7g17/7ffdg15/4fefffffffff7fff4fffefcd5",
  "fff7g31/efffeg12/ddfffd5ffff7g33/efff4fffff5g73/eg139/dg19/afffcfffff6fafffffbg35/efff",
  "eg276/3ff3fdg12/bffbg11/dfdfffefcg39/dg158/3g17/bg28/5g54/6ffff6g31/efffcfefffefffffff",
  "ffefcfffffeg192/b7f1fbg13/7fefff4fffff7f7fffafafbg37/7fffefffefafffffffdfdff7ffffeg12/",
  "9ffbg20/93g16/93g35/7g16/9bg40/a2fffag11/efbfffbb7g34/6eg27/eg12/bg17/bg10/3fffffffffb",
  "g47/dg32/bff9g25/bf5f5fffffbfff5g34/dffdfffffbffffffff9ffffbfffdg15/7f1g21/cfffff7ffff",
  "fbfbffe1g35/6f5fffffcg50/eg23/bg35/eg44/dg20/dafffffffdfffffffcfffffbg30/cefdfcfffbfff",
  "ffffffbg281/9fffdfffffdfff7f7fffbg57/9fdfdfffff7g157/efff0f7fff6fcfffffffff2g41/efffff",
  "ffdfffffff7f6g30/bbg22/abg95/7fff7fffffffdfff7g42/e6g27/eg120/"]

/-- Packed bitset 15 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask15 : Nat := sunMask% [
  "g120/3f59bdffffff3f51f9ffffff3f519f2f62882fc08aef44dc2ff2fcff44f8ff44ccffffffff46983f5",
  "1992f44887f408f2f40f83f7f99afc8886f408cb8c998g18/20449f206a902042f2f444d4226ab26444d66",
  "04092ffffff2f45927151912f44b03f409f284f90717191b8c898ffffff304a9fffffffb35bd1fffffff8c",
  "a9ff062b0f8469ae446d431429064f6d4f04290g18/28469030429c284690337fbfa8ca987f4ed4364880f",
  "fffff7755d5ffffff25408f266fc024408fe454fc2f40806454dc355080g12/3773b33cc484344088acc88",
  "9bd7191acc888ff5080776ff6g18/654fff656ffc754ff6e54ff465cff4754ff465cff4ffffff774ff4757",
  "ff5efcffc754ffe6d4ff4757ff5effffeff4ffff8fb80fffffffff1f1fffffff9f28ff8f281f8f08ffcf4d",
  "6f8f080fcf290f8f080fffffff8f4f0f9f191fcf480faf488fff080f9f191faf888fff0803b5993ffffff7",
  "ff5d5ffffff3b519f3bf391bfdd9bff55d53f73bb3f539f3b5191ffffff3f55913b51917b5dd13b51997f5",
  "5d53bf191ffd9997f51b1b9dbbdg19/9ffafb9ffbdaac8aeecfcecacc8eeacc8bfa8ccacffffffb9fdfdb9",
  "dbbdecccecf8e8ace8c8acb9fbbdaccfaceff8be3248a0ffffff335191g12/3f628faac8cfee44c466f4c6",
  "2662b2224080ffffff62549033d1b12ac48fbac8883b5191fbfd99g24/b3f191ffffffb3519fb17b91f7d5",
  "d7f555d5b35995f5d591b15191ffffffb17591ffffffbdd791b15199b95199bffbfbb9d9bfff5191f4f984",
  "fffffff751d3fffffffcc88ff46282fff082f444e6f44080ff4090f551f1fffffff44492f57191fcc488ff",
  "fffffc408fff7191fcc8a8ff4480f8ca98ffffffbbd9d9ffffffa8c9bfa8ef9ca8c99aecccfcaff89aacc8",
  "98bfca9affffffa9ccfabbfbbbfffffff8c89cecccdeb9f999f9f999ffd9f9327fa2ffffff33ff91ffffff",
  "a05f8f287fe1205ff2ec5fc4325f80acdfff227fa6ffffff327fb37f5f912f5f8g13/717f91a8df8f7f5f9",
  "132faa3ffffff335193ffffff34c09f316285344087f444f5ffffffff4091335191ffffff30f4b1f951917",
  "f4491744fcd7c40813373bfb8c8f97f40c5f56ec4ffffff7757d5ffffff7557dfffffff6f46c6ef56c4e54",
  "6c4ffcedc6546c4ffffff6d47d4f55ff56d46ce7546cc6d46c4f577d5eddecf6ffec43248b0ffffffb3519",
  "5ffffff3f519f22e390aae99ae667f623409f264090a2e3b2ffffff224590bbfbbb3f5d913240992a66b63",
  "3f3b3eecefc6fc090b0c990ffffff337bbfffffff28c19f2f639f604192ffffff20419fffffff244590fff",
  "fff6fc5b031f191ffffff7c45dc6c45d4317195baebba7f51bg14/bf9dbfffffff1559ff17b9bf553b3fff",
  "ffff373b3f55993f5519ffffffff9dd9bf15193fd55dff1519bf95193f17597f9d99fffd9db30f888fffff",
  "fb351b9g12/71ff9920408af4ccce20408824449fa04488ffffff20f69831519f2fe6aa30508c284088ff7",
  "5ddecccdc6fc0983a4a90ffffffff53f1ffffff22429f26f6902e4296e6c6dcaaca98264290224afffffff",
  "f22f690335391aae6b2324398efcedcbbfbf9eecedc7f57f53fc8ffffffff33519fffffffb1519fffffffa",
  "040ffe4f4cf20c0ff2f409f20528g13/31519f68448f744ccf28428f31719fffffff6f409g121/755fd5ff",
  "ffff77ffddffffff31559fb9fb99315f93f77ff7315f913d5199317591ffffff315591315395395f91b153",
  "d9bb77b33373f3ffffff7f51913f5b90ffffff335393ffffff20f39ff073982f73d3e677f6205390255f90",
  "305bb0ffffff315791f1539f285790b8db9b285f90ffffffe8db9f6f5390715993ffffff7751b5ffffff71",
  "519ffffffff9d99ff555d57555d5ffffff715191ffffff7155917f53917b77b375519d795199717191f9d9",
  "997fd1b132fba2ffffff3ff391ffffff20f38ff0f380a8fb8af4f7c420f38426f3b230f780ffffffa8ff98",
  "33f3b3a8ff8830f38a28fb8031f391b8ffc86ff380744cc7g18/20f88f216e81ffffffeccccd2048832448",
  "b331d991ffffff755df53159913f4c813048896c4cc5317991b9d9996f4891315991g18/7dd19f31739131",
  "519bfd55d5315395ffffff3159b1ffffff7155917557d5bf5591b9d999395199ffffffbbfbfbff5193b8cc",
  "f8ffffffbbfffbffffffbfd9ffecfefce8c8faeeccfca8c8fcaefafaafc8fcffffffa8cdf8ffffffa8cef8",
  "b8d8f8bbd9f9fffdfda8c8f9efeafb"]

/-- Packed bitset 16 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask16 : Nat := sunMask% [
  "g120/3f5999ffffff3f51f9ffffff3f519f2f62882f408aef44dc2ff0f8ff40f8ff44ccffffffff44983f5",
  "1992f44883f408f2f40f83f7f99afc8886f4088b8c998g18/20409f2062902040f2e444d42262b26444d42",
  "04090ffffff2f45903151912f44903f409f284f90317191a8c898ffffff304a9fffffff335391fffffff8c",
  "a9ff06290f04292e446d420429064f6d4f04290g18/284690304298284290337fbfa8ca986f46d4344880f",
  "fffff7755d5ffffff24408f246f8024408fe444f42f40806444d4244080g12/3773b32c4480344088acc88",
  "9357191acc888ff4080776ff6g18/654fff656ff4654ff6e54ff4654ff4654ff4654ff4ffffff654ff4755",
  "ff5efcffc754ffc6d4ff4757ff5effffeff4ffff8f980fffffffff1f1fffffff8f08ff8f281f8f08ffcf4d",
  "4f8f080fcf090f8f080fffffff8f4f0f9f191f8f480f8f088fff080f9f191f8f888fff0803b5991ffffff7",
  "ff5d5ffffff3b519f3bf391bbd99bff55d53b73b33f519f3b5191ffffff3f55913b51913b55913b51997f5",
  "5d53bf191fbd9997f5191b9d9bdg19/8ffafb9ffbda8c8aeecfceca8c8acacc8bfa8c8acffffffb9ddbdb9",
  "d9bdecccecb8c8aca8c8acb9f9bda8cfaceff8bc324880ffffff335191g12/2f628faac88fe644c466f4c4",
  "2662b2224080ffffff2244903351912a448fbac8883b5191fbf999g24/b3f191ffffffb1519fb17391f555",
  "d7f555d5b15191f55191b15191ffffffb15591ffffffb95591b15199b95191bffbbbb9d99fff5191f4f980",
  "fffffff75191fffffffcc88ff46280fff082f444c4f44080ff4090f551f1fffffff44490f55191fc4480ff",
  "fffffc408fff7191fcc888ff4080b8c898ffffffbbd999ffffffa8c99fa8ef98a8c99aecccdcaff898acc8",
  "98afc898ffffffa8ccf8bbfbbbfffffff8c898ecccdcb9f999b9d999ffd9f9327fa2ffffff33ff91ffffff",
  "205f8f207f81205ff2e45fc4205f80acdfff227fa2ffffff227fb33f5f912f5f8g13/317f91a8df8f7f5f9",
  "132faa3ffffff335191ffffff30409f306281304083f444f5ffffffff4091315191ffffff30f4913151913",
  "f4491744fcd3840813373bfb8c8f97f4081f54ec4ffffff7757d5ffffff7557dfffffff6f46c6ef46c4654",
  "6c4edcedc6546c4ffffff6547d4755fd56d46c47546cc6d46c47577d5edcecf6ff6c4324890ffffff33519",
  "1ffffff3f519f226390aac99ae667f622409f2640902263b2ffffff224590bbfbbb3b55913240992a62b23",
  "373b3eeccdc6f4090304990ffffff3373bfffffff20419f2f639f204192ffffff20419fffffff204190fff",
  "fff2f459031f191ffffff7445dc6c45d4317191aaebba7f519g14/bd99bfffffff1519ff17393f15193fff",
  "ffff373b3f55193f1519ffffffff9dd9bf15193fd55dff1519bf95193f17193f9d99fffd99b30f888fffff",
  "f335199g12/31ff9920408af444cc20408824409f204088ffffff20f49831519f2f66aa3040882840887f7",
  "5ddecccdc6f4098324a90ffffffff53f1ffffff22429f22f290224292e646d4aaca982642902242fffffff",
  "f22f6903353912a66b2324398efcedcbbfbf9eecedc7f57f53f48ffffffff33519fffffff31519fffffff2",
  "040ffe4f4cf2040ff2f409f20408g13/31519f28448f7444cf28408f31719fffffff6f409g121/755fd5ff",
  "ffff77ffd5ffffff31519fb9fb99315f93f77ff7315f91355191315191ffffff315591315191395f913151",
  "993b73b33373b3ffffff7f51913f5b90ffffff335391ffffff20f39ff073902f5393e677f6205390245f90",
  "205390ffffff315791f1539f285790b8db99285f90ffffffa8db9f6f5390715991ffffff735191ffffff71",
  "519ffffffff9d99ff555d57555d5ffffff715191ffffff7155917f51917b77b3715199795191717191f9d9",
  "997f519132fba2ffffff3ff391ffffff20f38ff0f380a8fb8ae4f7c420f38026f3b220f380ffffffa8ff98",
  "33f3b3a8ff8830f38828f38031f391a8ff886ff380744cc5g18/20f88f206a81ffffffeccccd2048812448",
  "91315991ffffff755dd53159912f4c813048896c4cc5317991b9d9996f4891315991g18/31519f31739131",
  "5193f555d5315191ffffff315191ffffff3155917555d53f5591b9d999395191ffffffbbfbfbff5191b8c8",
  "f8ffffffbbfffbffffffbfd9ffecfefca8c8faecccfca8c8f8aeeafaafc8f8ffffffa8cdf8ffffffa8ccf8",
  "b8c8f8b9d9f9fffdfda8c8f9efeafb"]

/-- Packed bitset 17 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask17 : Nat := sunMask% [
  "g134/dffdg14/6g20/eff4ffcff5dfdg14/ddfdfffffcffddffff4dffff7fffffddffff5dffffcffcg26/e",
  "ffff5g23/55fdfffffffff4fffffdff5fffff6ff5ffffd4fdff77fdffdffdfffffffff4g11/dfddg19/d7f",
  "dfffffffff6ffcf4ffdcff7g22/effd4ffdffdfd5fdff77fffffdfdfff4ffdfffcf5g29/6g15/cf4ffffdc",
  "fffdf5g17/7ffffd4fffdddfffcfffffdddffffdffffce4ff7g71/5g17/5fffff7g17/5ffffffff4ffffff",
  "fffdfdg13/efef7ffffdg14/effddg13/efefffffdd5feffdg10/ddffffdf5g134/dffdg32/dg10/cfcfef",
  "ccg16/dfffffffffdfffffffffdfdfccffffdfffdfffffffffcg42/dg10/ef6f76ffef7ffd5fffffff7ffd",
  "ffffff5g10/ddff7fdg51/7fffffdfd7g11/5ffdfddff5ff5fffffffd7fdffffffffdffd5fdfffdff7g17/",
  "7ff7fffdg27/77ff7ffffd7fffffff57dffff7fddf57df5fffffff57ffffffdf5ffffddffffffff7fffff7",
  "ff7fffdffff7df5ffcefcg25/eefffffdfdg14/ccfdg14/dceg15/ddfddfcdcfffffffffdfddfffffffff7",
  "ff7g10/ddg14/7ff7f5dg10/77ffffddfffff7ff7fffffff77fffffdfd5g19/57ff7fddffffffff5fffff7",
  "ffffffffddg15/77g26/df7ddf5fffffffdfffffffdf5fffff7f55ffffdddfff77g11/5df5ff6ef4g11/dg",
  "20/5fdg15/cfdcff5g10/d5fdfffdff5fdffdfffffffff6efff57fd5ffffdffffee6fffcg10/dddg15/eg1",
  "8/cffff5fdg29/dfff5ddfff6g17/ddfffffdfdg43/cedfffffffffdfdddg15/dddfffffffdfdddfffffff",
  "ffdddg62/7fffff5fffff5dg10/dfffffddg10/5dffff5dffff7fffffdg26/dg19/dffdffffffffdfdfdfd",
  "ffdffffddffffffffdffdffffdfffffffffdfdddfffdfffffdfdfdfdfffffdg33/7fff7ff7ff7g31/7ffff",
  "fffff7ffffffff7g64/7g11/5ffffff7fdff57fdg20/dffdfff7fdffd7fdff57fdg135/dg34/dffdffffff",
  "ffdfffdffdffffdfffdfffffffddfdffffffdfdffddfddfddg20/ddfdffdff5g32/7g10/efffcf75fdff75",
  "ff5g10/dg11/d5ffdfdffe5g11/dfdfffdffcff7df7ffffffffddfdg31/77dfffffffff77ff7g16/d5ffff",
  "f7ff5fddff5dfff57ddfffffffffddfffffff6g10/ddg13/7fff7fdffdffffffff4g11/5ffd5fffffffdff",
  "dffffffffcffdcfdffdffcffdff5ffddfdffdffffff5ff4g28/76ef7g19/66g16/5dffffffdd5ffffd5f55",
  "dddff6ddff5fff7ffffffff4g34/77ff7f57fdffffffff57ff7g11/7ffffffffdfdfffdfd7ffffd7fddfdf",
  "fd5g17/5g123/"]

/-- Packed bitset 18 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask18 : Nat := sunMask% [
  "g176/6ffeg38/6fffff7g52/7g23/75fdg15/dff7g14/5fdfff7ffffdffdg44/dg17/dg41/ddg11/dg44/7",
  "g17/7fffffeg23/7fffff7g104/7g23/7g36/dfdg17/7g23/dg21/dd7g15/ddffffdf5g170/dg10/cfffff",
  "ccg16/dg23/ccffffdfffdg67/76ffef7ffddfffffff7ffdffffff7g14/7fdg51/7fffffdfdg12/dffdffd",
  "ff5ffdffffffff7fdffffffffdfffdg61/7fff7g13/57fffff7ffdf57dfdfffffff57ffffffff7fffffdff",
  "ffffff7g12/dg64/cg16/dg23/cdg10/dg145/dg15/77g28/7fdfdfffffffdfffffffdfffffff7fffffffd",
  "fdfff77g32/dg22/dg18/dg13/dfffffffff7fdg17/dffdfffffdg176/dg13/ddg16/dg23/ddg69/dfffff",
  "ddg17/dg16/ddg37/dg22/dffffffffdfffdfffffffffddg16/dg17/dfffffdfdfdfdg46/7ff7g115/7g11",
  "/5ffffff7ffffdffdg41/dg170/dffdg15/dffffdfffdfffffffdffdffffffffdfffdg68/7g10/efffff75",
  "ffff77g34/e5g13/dg21/dffdg32/7g10/77g19/dg15/5dffff7g31/ddg13/7fffffdffdffffffff4g11/7",
  "g11/dffdffffffffdfffdfffffffdfffff5ffddffffdg38/7fff7g19/77g25/d7g14/7fdff5fff7g43/77f",
  "f7f57g10/dg33/7fffff7fffffffd5g141/"]

/-- Packed bitset 19 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask19 : Nat := sunMask% [
  "g134/dffdg17/cffefeeffdffffffffdff5ffcg14/7ffdffdg11/dg20/eff67eg33/7fbff77ffff777g33/",
  "377bg14/bg14/bg141/5dfdg13/7ffe5fffffff5d4fdfff6efff7ffcg19/7f7f7fffffffd74ecfdddedfff",
  "fffffdffcff74e4g137/dg13/bffaff8ffaffcfff6f9ffbdffffb7g13/9fff5fbffb7fffffffefffeffffa",
  "dfffffffeffbg42/9ffdffbff5ff5fffffbff7g17/7ff5g14/dfffffdffdg17/3g31/9fffffbdffffdffff",
  "fdfffffddg16/9fdfdfbdg10/dfdfdfddffdg15/dg15/7d7b1g15/7bffffffffeccfcf6f6eg20/7fdb3f7d",
  "5b3ffffffffccecg55/bffbfffdfffff5df7fbffbfffffb3g13/b7fb3g13/d55g15/9ddbfff75b3g13/7ff",
  "f3g13/7fff3ffffbff74ffff7ffbfff5fb4g14/7ff3ff7fb3g14/dfbfffffffffdfffff6fb0g17/dg13/8e",
  "ffcffcffefecefcfffefffefffeg13/9fffffbg29/9g143/355g15/766eff44faff666g27/9fdbffff5bff",
  "ffffff54fefffdcaffffffffcdcffff4feg16/7g24/eg50/7f7g17/efffffeeg15/55g16/e7ffffefbfff6",
  "7g10/4fbg15/7fbfffffbfffffffff6cg17/effffccbg15/7g17/7g18/7g29/7g10/57g41/dfbg19/7fff3",
  "fffffff7f7bbf5ffbg20/755f7fffffffdddfffdg11/ddfbffffffbg13/3f5g21/effeff6fffff0fefff4g",
  "17/9fffffff5fffffffff4f4effcfcg17/dg33/7ffffffffbg14/7ffbg14/3ffbff3ffbfffffffff7g23/7",
  "g16/355bg20/acffff6f4fff2f6ffff4g34/edcffffdeg17/cbg272/1f7fffffffff7f7f7fff7bbf5ffb1g",
  "13/1ffb1f3f7bffffffffdfffff9fffdfffffff9ffffffffb1g14/5fb5g27/5fdf7f7fdg19/37fbfff57b3",
  "ffffffff57fdffffbbfffffffbddbdffffb5g31/5f7fffcfffaf6f7f6f4f7fffffffag19/7f7f3fffffffd",
  "fffefdfff9fffffffefffffff7f2g31/16fb3fffffffceg10/66fb3g19/bffbg14/cg11/9dfbfff5fb3g31",
  "/57ff7fffffffd5ff7f7g23/dfffff7fff7fffffffdffffffdg17/7ff7g120/"]

/-- Packed bitset 20 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask20 : Nat := sunMask% [
  "g137/dg17/eg20/7ffcg17/dg38/6g35/7ffff77ffff77g226/7fff7fffffff7fcfdffffffff7ffcg23/7g",
  "15/dg16/7cf4g137/dg13/bfffffafffffefff6fbfffdfffff7g13/bfff7fffff7g193/bfffffdfffffdg2",
  "3/9fffdg59/9g25/eeffcfeg23/7fff7fffff3g67/bg12/7df7fbfffffffff7g14/7ff3g38/7ff7g17/bg1",
  "3/7fff3fffffff76ffff7ffffff7ff4g14/7ffbfffff3g32/6ff4g17/dg13/eeffeffeffeffeefdg25/dg3",
  "5/dg143/bg18/7g11/7g28/bg42/7g120/eg17/dg101/cg137/dfbg23/3g11/bf5g25/dg15/dg35/bfdg21",
  "/efffff6fffff0fffff4g17/bfffffffdg17/cg17/dg33/7g23/7g17/3g83/bfffff7fffff3ffffff7g358",
  "/7fff5g13/bfffdg19/bg21/5g17/dg27/dfdf7fffdg29/3g17/bg49/7fffffcfffafefffef4g33/3g13/d",
  "fffbg17/7g151/77ff7g13/7g33/7g32/7g123/"]

/-- Packed bitset 21 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask21 : Nat := sunMask% [
  "g155/effeffeg17/eg97/7fffff7f7g33/bg17/bg177/5fffffff5f4fdfffefffffffcg19/7f7f7fffffff",
  "df5fdfffdg17/4g139/dg19/8fffffdfff6f9fffdg19/bfff5fbfff7fffffffefffefffffdg53/bfffffbf",
  "ffff5fffffbg23/5g23/dg49/9fffffbg35/bfffdfbg11/dfffdfffffdg15/dg17/7f9g15/7g10/ecfdg29",
  "/bfff5fbffffffffedfcg83/7g17/7g15/5g15/dfdfffff5g19/3g17/3g23/cg17/3fffff3g32/eg20/dg1",
  "3/afffcffeffeffeffcfffefffefffeg13/bg35/9g143/bf5g17/6fffcfffffef6g27/bfffffff5fffffff",
  "ffdfffffffefffffffffdfdg23/7g75/7f7g23/eg95/dg23/cg137/dfbg19/7fffbg11/bf5g23/7f5fffff",
  "ffffdfdg39/3f5g21/efffff7fffff9fffff4g17/bfffffff7fffffffff4f5fffffcg75/7g23/3g55/dg21",
  "/aeffffefdfffbffffffeg36/dg23/dg273/1f7fffffffff7f7f7fffffff7fff3g13/3fff1f3f7ffffffff",
  "fdfffffffffdfffffff9g161/5f7fffcfffaf6f7f6fcfffffffffag19/7f7f3fffffffdfffffffff9g15/7",
  "g153/7fff7g11/7g31/7fff7fffffffdg148/"]

/-- Packed bitset 22 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask22 : Nat := sunMask% [
  "g155/eg20/7ffeg53/eg43/77ffff777g36/bg29/bg170/ddcg10/7ffeg21/7g17/dg13/eff7ceeg154/ef",
  "f8ffbffcfffef9ffffffffbg14/9ffffffffbg26/effbg164/bg17/dg17/9g23/dg36/dfbbg15/7g15/eg2",
  "3/7fffbffd7bbg74/dfffffddg28/7g34/dfdffff7g34/7g11/7fffff7ffffff7fbg15/7fffffffbg17/bg",
  "15/6g34/efffeffcffeffcffeg25/dg35/dg143/bfdg16/66effcfffffe66g27/9fffffff5g17/cfffffff",
  "ffefeffff6feg118/eg16/dg17/efffffefffff6g11/5g17/7fffffffbg33/eg84/7g53/dfbg19/7fffbg1",
  "1/bf5g25/5g15/dg35/bfdg21/efffff6fffff0fffff4g17/bfffffff5g15/cfcg17/dg42/bg14/7ffbg23",
  "/bg51/ddg21/acffffefcfffaffffffcg41/deg17/cg295/bf5ffbbg13/1fffbffffbg26/9g161/7f7fffc",
  "fffbfefffff4g31/7fbg13/dfffbg182/5g53/dg17/7g123/"]

/-- Packed bitset 23 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask23 : Nat := sunMask% [
  "g137/dg17/cffeffeg11/dfffffcg17/dg79/7fffff7g35/bg17/bg157/dfdg17/5fffffff5f7fdfffefff",
  "ffffcg19/7f7f7fffffffdf5fcfdfdg17/cf4g137/dg19/afffffefff6fbfffdfffff7g13/bfff7fbfff7f",
  "ffffffefffeg175/9fffffbg11/dg23/bfffdfbg11/dfdfdfffffdg15/dg17/7f1g15/7g11/dfdfffeg25/",
  "3fff5f3fffffffffdfdg71/7g11/3g13/bfff3g13/df5g15/9fdfffff7f7g13/7fff3g13/7fff3fffffff7",
  "g15/4g17/3fffff3g32/eff4g17/dg13/8fffcffeffefffffffffefffeg17/bg35/9g143/bg19/6fffeeff",
  "ffee7g27/bfffffff7g10/effffffeg16/eg18/7g75/7f7g59/7g11/7g47/dg23/cg137/dfbg23/bg11/bf",
  "5g23/7f5fffffffffdfdfffdg35/3f5g21/efffff7fffff9fffff4g17/bfffffff7fffffffff4f5fffffcg",
  "75/7g17/3fffff3g77/aeffffefdfffbg43/dg297/3f7fffffffff7f7f7fffffff7fff5g13/bfff5f3f7g1",
  "5/bfffdg17/5g17/5g27/5fdfffffdg19/3fffffff7f3g11/dfffffbg49/5fffffcfffaf6f7f6fdg29/7f7",
  "f3fffffffdfffefdfff9g15/7f6g31/3g11/ceg10/6eg22/bg17/cg11/9g41/7fff7g43/7fff7fffffffdg",
  "27/7g120/"]

/-- Packed bitset 24 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask24 : Nat := sunMask% [
  "g137/bg17/ag20/6ffeg17/bg11/affffffff67g13/eff6g35/7fbff77ff7g13/77ff7f77ff7g11/bfffff",
  "3fffffbffffffff7g13/bg158/77ff7g20/7ffef77ef6g17/7fefffefffffffeg15/eff7ee6g32/eg17/ef",
  "ffffeg41/cg55/e7fcffeffffffffdfffffffff6fefff7fffffffdfff7fffff7feg23/eg167/acffefffff",
  "ffceffffccg16/9g23/8cg18/ebeg13/bdfbbg31/efffff76ff2f7fee6fffffff3ffb7ffdff3fbg12/57g5",
  "1/b7fbfffdg10/bfffffffff7fdddf7ffffffff7fb3fffffffdg23/dfdffff7fb3g31/7f7f7ffffa6fffff",
  "ff4efffff6ff6f575f7fffffffd7ffffffff7g14/ecbg10/cfeff6ca6g31/eeffeffcffeg14/cfffffeefe",
  "fffffffdg23/eg11/dg143/bfdg15/366effdffeg20/7fdfffffffff1fffffffdg15/d74fffffffffdfcff",
  "ff6eeg41/effffffffdg13/6effffffffdfffffffff7g25/dfefffffeeg137/bg138/bf7fff3g11/bf55ff",
  "3f55dg16/ddfffdg11/d55g33/bg23/6ffeffffffff0fffff4fffff4f4eg16/dg17/4fffffffffcfcfffff",
  "dg75/3g59/bfdg21/2dg10/0ffffffdffff456g16/ddg15/8deg17/cbg279/7g16/55ff7f55ff7fffffff1",
  "ffbfffdg16/d5g10/9ffbfffffb7g14/ddbg33/7g10/755f7g10/bffffff3g14/55bg10/dbfffffb7g17/b",
  "g13/7f7fffcfffbfffffff4g11/6f7f7fffffffdfffbfffff3fdfffbfffffffdg21/3g31/3fff3g13/57ff",
  "ff77ff3f5dff7g17/bg14/5g17/7g34/77ff7f57g22/77ff7ffffffff7ff7fffff7g14/5g17/7g123/"]

/-- Packed bitset 25 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask25 : Nat := sunMask% [
  "g137/bg38/6ffeg29/bffffffff6g14/eg43/77g22/77g20/7g14/7g176/7g23/eg23/7g29/efffee6g155",
  "/7fcffeg18/eg13/dfffffffff7g193/acffefffffffeeffffccg16/9g23/8cg76/76ffef7g11/7fffffff",
  "ff7g14/7g53/7fffffdg10/bg12/dg11/7fbffffffffdg33/3g31/7fff7ffffaefffffff4efffff6ffff77",
  "dfffffffffd7ffffffff7g14/eebg10/cfefffcbeg38/cffeg14/cg16/dg23/eg11/dg145/dg15/77g28/7",
  "fdfffffffff9fffffffdg15/dfdg93/dfffffffff7g25/dfefffffeeg297/dfffffddg16/ddg16/ddg33/b",
  "g35/9g11/dfdg17/dg17/dfffffffffdfdfffffdg75/bg83/3g11/1g11/dg56/bg279/7g16/55ffff55g10",
  "/1ffbg20/d5g10/dffbfffffbg15/dfbg33/7g10/77g35/5dg11/dbg24/bg13/7fffffcfffbfffffff4g11",
  "/7g11/dg11/dfffbfffffffdg21/7g157/57g44/7g14/5g141/"]

/-- Packed bitset 26 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask26 : Nat := sunMask% [
  "g155/eg20/7ffeg38/eg14/eff6g40/77g73/bg158/7g24/7ffeg37/eg15/eff7eeeg154/effcffeffffff",
  "ffdfffffffffeg13/dg35/eg167/acffefffffffefffffccg16/9g23/ccg18/efeg16/bbg31/eg23/7ffbf",
  "fffffbg68/7fffffdg35/7g34/dfdffff7g34/7f7ffffffbffffffff7ffffff7g17/7g24/ebg15/ecag32/",
  "eeffeffcffeg14/cg16/dg35/dg145/dg16/66efffffeg40/dg17/cg11/cg119/efffffeeg278/7fffbg11",
  "/bf5g24/ddg15/ddg34/bg23/effeffffffff0fffff6g25/dg17/cg17/dg137/dg21/bdg10/3ffffffdg60",
  "/dbg296/5g17/1ffbg20/dg11/9ffbg21/dfbg59/bffffffbg16/bg10/dbg38/7fffffcfffbfffffff4g33",
  "/bg13/dg21/bg194/7g23/dg17/7g123/"]

/-- Packed bitset 27 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask27 : Nat := sunMask% [
  "g137/bg38/7ffeg38/7g14/eg43/77g16/77ffff77g35/7g197/7ffeg23/7g13/eg15/eff7ee6g157/effe",
  "ffffffffdfffffffff6fffff7fffffffdfffffffff7g193/acffefffffffefffffccg16/9g23/ccg77/eff",
  "ef7fff7g17/7g74/dg20/7ffdff7ffffffff7g41/7ff7g40/affffffff4ffffff6ffff77dg35/ebg10/eff",
  "ffeebg39/cffeg14/cg16/dg23/eg11/dg145/dg47/dg17/dg17/dg11/dg91/7g27/efffffeeg297/dffff",
  "dddg16/ddg15/dddg33/bg23/effeffffffff8fffffefffffdfdg17/dg17/cfffffffffefeg81/bg83/bg1",
  "1/3g68/bg375/dfbg44/75dg34/7g12/dbg44/cfffbfffffff4g11/7fff7g17/3g13/dg21/3g157/dg23/7",
  "fff7ffffffff7ffffffff7g14/5g17/7g123/"]

/-- Packed bitset 28 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask28 : Nat := sunMask% [
  "g137/bg38/6ffeg56/6g35/7ffff77g44/3g191/7g20/7ffeg23/7g32/7ee6g157/cffeg18/7g13/dfffff",
  "ffff7g193/acffefffffffdfffffccg16/9g23/ccg18/eg51/eg23/7fffffffff7g68/7fffffdg10/bffff",
  "fffff7g14/7fbg39/7fb3g31/7ffffffffbffffffff7ffffff6g17/7g23/ecbg10/dffffecbg32/eeffeff",
  "cffeg14/cg16/dg23/eg11/dg143/bfdg15/77ffffdg35/9fffffffdg17/dg16/7g43/eg42/7g33/eeg297",
  "/5g23/ddg16/dg34/bg23/effeffffffff8fffffcg25/dg17/cg17/dg75/3g83/3dg10/1ffffffdg40/9dg",
  "19/bg296/5g17/1ffbg20/dg11/dffbfffffb7g14/ddbg59/bffffff3g53/bg13/7fffffcfffbfffffff4g",
  "23/dfffffffff3g13/dg21/3g151/77ff7g47/7g14/dg17/7g123/"]

/-- Packed bitset 29 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask29 : Nat := sunMask% [
  "g132/3f7df9ffffffff7dffff7ff8fffffbef7fff6ffffeff6df8g14/7ff93ffdfb6f6ffc7f6g15/bffdfb",
  "ef6dfeg24/7f6fffbffffff57ffff46ff4776ffag18/3f7ff373fff7fffff4ffefffb8fff8ffffffbdfffb",
  "g18/b37ff5fffffffeeefff06efff9fffff4fff4716efc64fef4g24/6c7ef6fffffcecfefcg14/7ef5g12/",
  "7f7dfdffffff7f7dff6f7ff4ffffffef7efd6ffcfc7f7cfcg23/77ffcf4ff7dfceffdfdfffffffffdffff7",
  "cf4g137/1g19/bfffffefff6fbfff8fefff3g13/bfff3fbfff3fefff6fefffeg23/6g145/9g11/bfffffdf",
  "ffffdfdffbdg16/bbfffdb9g11/dfdfdf9fffdffffffbdfffffffdg14/337ff1g24/ee6efcfffcfeg18/73",
  "fff533fdf36eecfffeedfcg54/b57ff7f7fff7f57ff7f3fdfffdfdf7g12/b37ff3fffffffdfff7f57dffbf",
  "fffbg14/7g16/77ff3fffffffdeefff7fff3fffff7f56efff56effff6ef0g13/77ff3fffff3fdeefcfffff",
  "ffdfefffffffffdffffff6ef4g12/bbfff9g12/a8effcbffffbefeefdffffffacfeg15/bfffbbbfffbg12/",
  "ecg11/9fffbfffffdg132/bbfffbfffffff7ffff337fff777ffff77g14/bg12/bbfffbfffffb7f7fff777g",
  "16/bfffbff7g15/777ffdg18/7fffffff7efeffffffffeefcg12/7f7ffdffffff7dfefffffffffdfefcg15",
  "/eg17/dfdffffff7ffdffabfff8bbfffbf6fffe67fcff26fcf9g12/33fff9bbfffb7ffdfd76fdfdeefeg17",
  "/dfdg12/bg11/efefffafeffffffffbffffffefedg29/dg10/edfeg12/bg26/dfbfffffff57dg13/3g11/b",
  "f57ff3g19/5fdfffdfdfffd7dfffdfffbg15/dg14/b3fdg21/dfffff4feff71fcff34fcg14/b3ffff35fdf",
  "f7ffeff74fdffbffcg17/cg27/2eefff6fefffffffff6eefffffffff66eg15/3fffff3fffffeeeffff7fff",
  "fffeg16/7g15/777g10/9g11/17ffff5ffff71ffff3f7g27/7d7fff7f7fffb9g18/7g135/77fffdfffffff",
  "37dffb9fff9317ffbf77fff717ff93d7df9g12/bffff17ffff77d7ff5f5fffdbbfffbg14/7df5g31/2fffc",
  "bffff7f7fff7ffffffe7fff4g12/bbfff5f3g17/afffdg12/effff4g12/7f7df5ffffff737dg19/5777dfd",
  "g18/737ff17ffff37f7ff7777ffdfffdf9g15/dg19/1fffffff0fffff0fff6f9fffbf4fff4f3g29/3fff3f",
  "cfffcf5fffef8fff8fffffff9fffbfffff4g30/a16ef1ffffffeceefdfffffff46ef3g18/b9fffbff6ef5f",
  "fffffecfefdfffffff9fffbg30/7dfdff757ff775g10/777g27/75fff7fffdfffdfdfffdfdg16/7dg122/"]

/-- Packed bitset 30 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask30 : Nat := sunMask% [
  "g135/dfdg17/cg17/efffffcg17/dg39/dg81/bg17/ag157/dfdg17/5g11/dfffefefffffcg23/7fffffff",
  "ffdfceffdfdg15/cf4g137/5g19/bfffffffff6g11/7g13/bfff7fbfff7fffffffeg280/77fff1g25/efff",
  "cfffefeg23/737fdf3fffffffefdfdg55/5g15/7g11/7g12/b3fff3g13/5fdg39/7fff3g13/7fff3ffffff",
  "f5fffffdfffffffff4g17/3fffff3g13/dg11/dfffffffff4g17/dg13/8fffcg19/eg17/bfffffbg29/9g1",
  "43/bg17/7g11/7g29/bg17/7g40/7g59/7g24/dg37/dg14/afffffbg14/effaffdg14/3fffffbg11/7ffdf",
  "feffeg17/dg32/bg50/dg11/dg41/dfbg23/3g11/bf5fff3g19/7g11/dfdg39/3fdg21/dfffff7fffff3ff",
  "ffb4fdg14/b3ffffbg12/4fdfffffcg63/eg11/6g17/7fffff3g19/eg32/77g23/3fffff7fffff1ffffbg4",
  "1/b9g293/3fffdbffffff7fff7fffffff7fff5g12/bbfff5f3g17/bfffdg17/5g12/7ffdf5g31/7g22/73f",
  "fff7ffff3ffffff7ffffdfffdf9g49/5fffffdfffbf6fff6f7g29/7fff3fffffffdfffefcfff8g11/bffff",
  "f6g30/a1fff3fffffffcg11/4fff3g18/b9g16/ecg11/9fffbg36/77fff7g13/7g28/75fff7fffffffdfff",
  "ffdg142/"]

/-- Packed bitset 31 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask31 : Nat := sunMask% [
  "g135/df9g17/ag17/eff6ffcg21/dg10/eg20/bff6g40/7g45/7ffffffffeg20/bg161/7g17/eff7ffcg23",
  "/7ffffffff7dfcfffdg16/7cf4g137/9g19/bg21/3g13/bfffffffff3fffffffeg185/bg11/dg23/bg17/d",
  "fdfdg21/dg19/dg35/eg27/df7ffffffffedfcg56/7g16/bfffffffff7g13/b7g16/d7dfffffffbg14/7g2",
  "0/bg13/7fff3g13/5ffffff6ff0g13/77ffffffff7g15/eg16/6ef4g17/dg13/eeffeg73/dg143/bfffbg1",
  "3/77g40/bg17/77g23/7g20/dg41/dg57/eg17/dg77/dg23/dg83/dg10/edg41/dg40/7g24/dg11/dg39/b",
  "fdg21/dg11/1fffff4g17/3fffffffdfffffffff4fdfffffcg17/dg33/7g41/3g18/7g64/3g11/1ffffff7",
  "g40/9g293/bg23/7fff4g13/bg23/ag21/4g15/dfdg31/7fffdg29/3ffffffff7ffdfffdfbg35/9g13/7ff",
  "fffdfffbfffffff7g33/3fffffffdfffefdfffbg11/bfffff7g31/36ff3g19/66ff3g91/77ff7g13/7g33/",
  "7fffffffdfffffdg18/7g123/"]

/-- Packed bitset 32 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask32 : Nat := sunMask% [
  "66f666g13/3f3b3aff223aff262aaffaa26ffaff2f2f2aaffbaf6ff666af22ag12/33f33337f37b22f2b2g",
  "12/affeaaf6ff66f2f223ffffa2f3f3bfffff32faffe3faffaaffffb3f2f2f2f6ff77faff22faf22af2ff2",
  "2f2f232f3f333fbf37ff6fef7fef66ef2f2f6fffaaaeffffeabffaeafffaag10/abaffffaabffaaabffaae",
  "bfffaabffbbfbffaaffffaaabffaaabffaabbffbbg10/eeefffeeabfffabffffaeef676aaf322afff22fbf",
  "3b3aff262faf262faff22eeffe6aaf2ffaeff32feff66fff22aaaf222ffffffbbf333bbf3fbaaf2a2eef66",
  "ebbf333effaabeff666aff622ffffa2ffffffaff222eff666bfff22affff2aff2f2afff32ffff2aeff22aa",
  "ff722fff222bfff33bff37faff2f2eff66eaff233affaaa67fff6aafffaf6fff2fbfff3affff2a2fff232f",
  "ff232fff222fff222fff2f6fff66afffa26fff622fff2bbfffbb3fffbb7fff36efffe32fffaaffffa6ff66",
  "ea2fe7226ff62f3f7f3affeeaffffff33ff7f66ffef22fef222ff72f2ff6fffffffa3fe6222f6623ff7733",
  "bff7f22f6e3ffffff26f67feffeeag360/77f777bbfbbb37ff33fff3b3fff333ffffff77ff7733ffb337f3",
  "ffbbffbbfbff33g12/33f33333f3333bf37b33f7f37ff77f33f333bffbbb66ff6ebfff3b26ff2ffbffbfaf",
  "ff2aa3ff6e22ff2aa2ffaaffffff22ff3ef6ff2a6aff2a22ff2affffff77ff7fb3ffff22ffaa6eff6e32ff",
  "3eafffaa66ffe6aaffaf26ffa2f3ffb3ffffffa2ffe2e6ffe622ffafffffff22ffb2ffffa26affaa66ffe6",
  "22ffae33ffb3ffffff22ffa3eefffe22ffb2ffffff66f76ea2f2ea3fffeaf3f3fbaff27aa2f26a2aff7aae",
  "ffea22f2fa62ff7af2ff6a6af66e22f26e32f26a37f37bb3fb7f22f2ea6ef66e26fa7abffbg122/effeeea",
  "ffbeaaffffafffbfbaffaebbffffbafffebafffeabffbfbaffffbfffffaeffaeaaffaeafffaeebffbfbbff",
  "bfbaffaebefffefaffafaffffff66ff66a2ff2237ff33f3ffb7afff22eeff6622ff3222ffa22afff23bff3",
  "ff2ff626eff2a22ffa222ff2f37ff333bfffb22ffa2ffff6e26ff32ffffba6eff66b3f33b27ff22f3f3b3f",
  "ff333a2f26f22ff2222ffa226f2f3bffffbf2ff226afa2a22f322f6fe663ff3f333f37b23f3a3fef66e22f",
  "236afffaaf7f676faf232f6ff7af3ffb3fff237f2f273fffffff6fff6f2f2f2ffff32f2ff32fefafafef23",
  "2f7ff76f3f33bfbfbfbfffaf2fef67ff2f232fffabf77f777b3f3f33fff7bf3f3b3bff333f7f7f73bffb3f",
  "3ffb333f3f333fff3f3ff337bfbbb33f3b333f33333f333b3f37b77f7f77ff77ff7ff77ffffffeffefeaff",
  "aaefffffffffbbbaffaafbffffbafffaeafffabaffffaafffbfffffaafffabaeffaeaaffaafbfffbbbffbf",
  "bbffaaaffffffefffbaeffefeeefeeeffffff66ff22ffffffaffaaaf6f26222ff6222ffaf22f2f222ff32f",
  "2fff27bfa2a22f222eaffaf33f33373fb7bf2f2a6fff66effffffaffaaeeefefef2f262aeffaaf3f3b3aff",
  "22aa2f2f232ff2262fff222f3f2faffbaf2fff27af23a66f766fefaaa33f33337f37fa2f2a26efeef76f67",
  "6effeeeeefefea2f622a6ff22f3f7b3effe66eefeeea7ff22ffffffa2f6f2aaffbaf2ff32eefeaba2ff22a",
  "ff622b3f733b3f77fa2f6a2fff77fa2fff2ffffbbfff777bbf373fffffffff3fbbff373fbf373fbff73bbf",
  "ff3fff7f7bfff73fbff73fff37bbbf373bbf373bbf373bbfb7bbbf3f3fff77fbffbf3bffffb6ff66eaaffe",
  "a26ff62f3fbf3aff262a2f26223ff62aaffee22f2faf2fff2faffea6af66f2bf26f22f2e233f373fffffff",
  "6f2ef6ef66efff272affaea67f6e6eefaeef6ff62f3f3f3eff262e3f266eaffee62ffe262f3f2f2ff72fff",
  "fff6af26f63f26262f26273f773ffffff63f2e2eff66f62f272effaea6fffeea2f22b26ff2ag12/a2f2faf",
  "fffff22ffaaf3f3ff22ff3ef2ff2a6af62b22f22af2f22a33f33b33f37b66f6eeeeffef22f23abffbff6ff",
  "6e6afffa6ffffa2fff7b3effeeeafffe22ffff22fffe22ff2f32fffb2ffffa2ffffff2ffaa2ffffff3ff3b",
  "3fff3ff2ff2aa6ff6ee3ffbb7affaaa66f666a6f6a226ff2affffffaff6f2a6f662beffaa26ffa226f6f63",
  "7ff33f6ffa26efe2a26f67726f63237f73337f77b7ff7f76ffe6eaefebbbfffbb"]

/-- Packed bitset 33 in the quad geo6r03pos x certificate. -/
noncomputable def certificateQuadGeo6R03PosXMask33 : Nat := sunMask% [
  "66f666g13/3f3b3aff223aff262aaffaa22ffaff2f2f2aaffbaf6ff666af22ag12/33f33333f37b22f2b2g",
  "12/affaaaf6ff66f2f223ffff22f3f3bfffff32f2ff63faffaaffffb3f2f2f2f6ff77f2ff22faf22af2ff2",
  "2f2f232f3f333f3f37ff6f6f7fef66ef2f2f6fffaaaeffffeabffaaafffaag10/abaffffaabffaaabffaaa",
  "bfffaabffbbfbffaafbffaaabffaaabffaabbffbbg10/eeefffeeabfffabffffaeef676aaf322afff22fbf",
  "3b3aff222faf262faff22eeffe6aaf2ffaaff32feff66fff22aaaf222ffffffbbf333bbf37baaf2a2eef66",
  "ebbf333affaabeff666aff222ffff22ffffffaff222eff666bfff22affff2aff2f2afff32ffff22eff22aa",
  "ff322fff222bfff33bff37faff2f2eff66eaff233affaaa67fff6aafffaf6fff2f3fff3affff2a2fff232f",
  "ff232fff222fff222fff2f2fff26afffa22fff222fff2bbfffb33fffb33fff36efffe32fff2affffa6ff66",
  "6a2f67226ff62f3f7f3affeeaffffff33ff7f66ffef22f6f222ff72f2ff6fffffff23f66222f6623ff7733",
  "3ff7f22f6e3ffffff22f67faffeeag360/77f777bbfbbb37ff33fff3b3fff333ffffff77ff7733ffb333f3",
  "ffbbffbbf3ff33g12/33f33333f33333f37b33f3f37ff77f33f333bffbbb66ff6ebfff3b26ff2ff3ffbfaf",
  "ff2aa3ff6a22ff2a22ffaaffffff22ff3af2ff2a6aff2a22ff2affffff77ff7f33ff7f22ffaa6eff6e32ff",
  "3eafffaa66ffe6aaffaf26ffa2f3ffb3ffffffa2ffe266ffe622ffafffffff22ffb2ffffa26affaa66ffe6",
  "22ffa633ffb3ffffff22ffa3eefffe22ffb2ffffff66f76ea2f26a3fff6af3f3fbaff27aa2f26a22ff7aaa",
  "ffea22f2fa22ff7af2ff6a6af26a22f26a32f26a33f37b33f37f22f2ea6ef66e22f27abffbg122/effeeea",
  "ffbeaaffffafffbfbaffaebbffffbafffebafffeabffbfbaffffbfffffaeffaeaaffaeafffaeebffbfbbff",
  "bfbaffaebefffefaffafaffffff66ff66a2ff2237ff33f3ffb3afff22e6ff6622ff3222ffa222fff233ff3",
  "ff2ff226aff2a22ff2222ff2f33ff3333fffb22ffa2ffff6e22ff32ffffba66ff66b3f33327ff22f3f3b3b",
  "ff333a2f26f22ff2222ffa222f2f3bffffbf2ff226af22a22f322f6f6663ff3f333f37b23f3a3fef66e22f",
  "236afffaaf7f676f2f232f6ff32f3ffb3fff233f2f273fffffff6fff6f2f2f2ffff32f2ff32faf2faf2f23",
  "2f7ff76f3f333fbfbfbfff2b2fef67ff2f232fffabf77f777b3f3f33fff33f3f3b3bff333f7f77733ff33f",
  "3ffb333f3f333fff3f3ff337bf33b33f33333f33333f33333f37b77f7f77ff77f77f777ffffffeffefeaff",
  "aaafffffffffbbbaffaafbffbfbafffaaafffabaffffaafffbfffffaafffabaaffaaaaffaafbffbbbbffbf",
  "bbffaaaffffffafffbaeffefeeefeeeffffff26ff22ffffffaffaaaf2f26222ff2222ffaf22f2f222ff32f",
  "2fff27bf22a22f222aaffaf33f33333f37bf2f2a6fff66effffffaffaaeeefefef2f222aeffaaf3f3b3aff",
  "222a2f2f232ff2222fff222f3f2faffbaf2fff27af23a66f766fafaaa33f33333f37f22f2a26ef66f76f67",
  "6effeeeeefefea2f622a6ff22f3f7b3eff666eefeeea3ff22ffffffa2f6f2aaffbaf2ff32eafeaba2ff22a",
  "ff622b3f733b3f77fa2f6a2fff77fa2fff2bfffbbfff777bbf373fffffffbf3f3bff373fbf373fbff73bbf",
  "ff3fff7f7bfff73fbff73fbf37bbbf373bbf373bbf373bbf37bbbf3f3fff77fbbf3f3bffbfb6ff666aaffe",
  "a26ff62f3f3f3aff262a2f26223ff62aaffea22f2f2f2fff2faffea6af26f23f26f22f26233f373fffffff",
  "2f2ef6ef66efff272affaea67f666eafaeaf6ff62f3f3f3eff262e3f262eaffea62ffe262f3f2f2ff72fff",
  "fff6af26f63f26262f26273f373ffffff63f2e26ff66f62f272effaea6fff6ea2f22b26ff2ag12/a2f2faf",
  "fffff22ffaaf3f3ff22ff3af2ff2a6af22b22f22af2f22a33f33b33f37b66f6eeeeffef22f23abffbff6ff",
  "6e6afffa2ffffa2fff3b3effeeeafffe22ffff22fffa22ff2f32fffb2ffffa2ffffff2ff2a2ffffff3ff3b",
  "3fff3ff2ff2a26ff6ee3ff3b7affaaa66f666a6f62226ff22ffffffaff6f2a6f662beffaa26ffa226f6f23",
  "7ff33f6ff226ef62a26f63326f63237f73337f77b7ff7f76ff66eaefebbbfffbb"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g3600/"])
private noncomputable def m2 : Nat := certificateQuadGeo6R03PosXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo6R03PosXMask1
private noncomputable def m3 : Nat := certificateQuadGeo6R03PosXMask2
private noncomputable def m4 : Nat := certificateQuadGeo6R03PosXMask3
private noncomputable def m5 : Nat := certificateQuadGeo6R03PosXMask4
private noncomputable def m6 : Nat := certificateQuadGeo6R03PosXMask5
private noncomputable def m7 : Nat := certificateQuadGeo6R03PosXMask6
private noncomputable def m8 : Nat := certificateQuadGeo6R03PosXMask7
private noncomputable def m9 : Nat := certificateQuadGeo6R03PosXMask8
private noncomputable def m10 : Nat := (sunMask% ["g3600/"])
private noncomputable def m11 : Nat := certificateQuadGeo6R03PosXMask9
private noncomputable def m12 : Nat := (sunMask% ["g3600/"])
private noncomputable def m13 : Nat := certificateQuadGeo6R03PosXMask10
private noncomputable def m14 : Nat := certificateQuadGeo6R03PosXMask11
private noncomputable def m15 : Nat := certificateQuadGeo6R03PosXMask12
private noncomputable def m16 : Nat := certificateQuadGeo6R03PosXMask13
private noncomputable def m17 : Nat := certificateQuadGeo6R03PosXMask14
private noncomputable def m18 : Nat := (sunMask% ["g3600/"])
private noncomputable def m19 : Nat := certificateQuadGeo6R03PosXMask15
private noncomputable def m19c0 : Nat := certificateQuadGeo6R03PosXMask16
private noncomputable def m20 : Nat := certificateQuadGeo6R03PosXMask17
private noncomputable def m21 : Nat := (sunMask% ["g3600/"])
private noncomputable def m22 : Nat := (sunMask% ["g3600/"])
private noncomputable def m23 : Nat := certificateQuadGeo6R03PosXMask18
private noncomputable def m24 : Nat := (sunMask% ["g3600/"])
private noncomputable def m25 : Nat := certificateQuadGeo6R03PosXMask19
private noncomputable def m26 : Nat := certificateQuadGeo6R03PosXMask20
private noncomputable def m27 : Nat := certificateQuadGeo6R03PosXMask21
private noncomputable def m28 : Nat := certificateQuadGeo6R03PosXMask22
private noncomputable def m29 : Nat := certificateQuadGeo6R03PosXMask23
private noncomputable def m30 : Nat := certificateQuadGeo6R03PosXMask24
private noncomputable def m31 : Nat := certificateQuadGeo6R03PosXMask25
private noncomputable def m32 : Nat := certificateQuadGeo6R03PosXMask26
private noncomputable def m33 : Nat := certificateQuadGeo6R03PosXMask27
private noncomputable def m34 : Nat := certificateQuadGeo6R03PosXMask28
private noncomputable def m35 : Nat := certificateQuadGeo6R03PosXMask29
private noncomputable def m36 : Nat := (sunMask% ["g3600/"])
private noncomputable def m37 : Nat := certificateQuadGeo6R03PosXMask30
private noncomputable def m38 : Nat := certificateQuadGeo6R03PosXMask31
private noncomputable def m39 : Nat := (sunMask% ["g3600/"])
private noncomputable def m40 : Nat := certificateQuadGeo6R03PosXMask32
private noncomputable def m40c0 : Nat := certificateQuadGeo6R03PosXMask33
private noncomputable def m41 : Nat := (sunMask% ["g3600/"])
private noncomputable def m42 : Nat := (sunMask% ["g3600/"])
private noncomputable def m43 : Nat := (sunMask% ["g3600/"])
private noncomputable def m44 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [9070]
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 20 30 m1 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [54776, 35269, 30936, 63093, 9111, 75446, 75498, 158859, 102346, 50722, 100619, 136895, 104168,
    100677, 50776, 232490, 50856, 114060, 242812, 30962, 242775, 82091, 219462, 164330, 246945,
    38345, 33599, 52913, 22751, 82050, 103402, 55099, 34283, 75788, 37651, 111551, 242908, 131584,
    31213, 146682, 152859, 214965, 91606, 185104, 271062, 102395, 55243, 9783, 9959, 76009,
    131355, 546, 9935, 75865, 158986, 500, 88850, 127979, 56135, 240884, 89528, 154152, 1483,
    54015, 75898, 109699, 222267, 76501, 89366, 263246, 29984, 130285, 30147, 1618, 64254, 153564,
    200889, 243068, 23354, 23368, 89567, 170307, 23925, 83752, 211736, 41387, 104537, 23602,
    117990, 99966, 23411, 185134, 10948, 131138, 172830, 31662, 10452, 250799, 10998, 109680,
    137303, 99946, 1005, 112082, 10014, 11041, 51164, 38500, 219617, 102534, 76401, 214025, 41139,
    76533, 82265, 91695, 23579, 926, 164522, 112027, 248910, 65056, 229987, 221820, 121394, 12357,
    131110, 24022, 318238, 11826, 243517, 143300, 57174, 261461, 76883, 100983, 287253, 118019,
    271282, 226313, 80869, 64939, 41629, 41640, 28483, 145917, 190115, 303295, 103840, 82622,
    85933, 243426, 92774, 28228, 164974, 235752, 251735, 219823, 151971, 152906, 56455, 54437,
    183631, 236886, 14214, 112220, 104904, 281788, 66050, 109992, 138455, 93040, 92308, 242342,
    159455, 177347, 184242, 145985, 93880, 262338, 154345, 267517, 110221, 165686, 24809, 81525,
    82454, 225183, 263465, 25930, 188841, 101468, 112367, 165998, 165255, 65751, 76701, 134219,
    188899, 23771, 185236, 161607, 219771, 258102, 28201, 84133, 249460, 120781, 1879, 137467,
    25193, 166123, 261294, 164940, 50444, 39261, 177204, 32251, 147193, 56944, 161575, 34555,
    121498, 190227, 11321, 175704, 121179, 121189, 165529, 121237, 165563, 267444, 58038, 185961,
    250955, 161310, 138494, 207268, 163465, 263366, 98910, 12642, 290887, 138121, 4422, 42436,
    177314, 93166, 145974, 148009, 231802, 54663, 200286, 307489, 114578, 159546, 58984, 175783,
    93922, 335493, 119260, 101812, 284436, 152237, 186291, 308883, 171566, 25802, 68267, 316358,
    106590, 320548, 81512, 24830, 94022, 170929, 243833, 122743, 110298, 114883, 92485, 52136,
    166652, 94055, 161334, 103007, 133834, 323269, 2238, 80647, 242259, 170596, 12258, 185268,
    76914, 34962, 130470, 40370, 226216, 183602, 243176, 315124, 101232, 12559, 152771, 58000,
    164047, 122104, 252996, 76742, 89690, 147361, 210174, 147873, 77035, 153618, 290866, 177299,
    66754, 77555, 81420, 14372, 14407, 186016, 211030, 89780, 66801, 4405, 147904, 308852, 58197,
    58241, 78320, 215784, 243561, 250518, 181586, 93733, 303758, 138182, 266110, 78356, 122317,
    105430, 84254, 106277, 89031, 156415, 177430, 220308, 170858, 305922, 192378, 172918, 181821,
    43701, 57528, 200998, 106770, 3126, 130563, 42015, 313025, 131886, 77114, 163669, 2379, 11980,
    84165, 211067, 90119, 144521, 263275, 209270, 153478, 14321, 82646, 223649, 196233, 58270,
    148266, 114556, 112695, 112753, 203455, 242157, 88606, 327554, 115637, 294032, 156859, 261964,
    335514, 139152, 335529, 244003, 177721, 275911, 335536, 282844, 212001, 242403, 216408,
    285516, 107211, 154586, 69705, 227326, 253667, 210289, 318737, 258227, 271418, 261326, 178100,
    44119, 212133, 270391, 335559, 211147, 182121, 178409, 335578, 335587, 244512, 119437, 107580,
    335600, 178423, 186587, 99171, 167642, 293579, 119017, 227808, 16912, 295392, 313624, 162606,
    149476, 335620, 332615, 278510, 305078, 123350, 264039, 186809, 293649, 335644, 217069]
private theorem eq2c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (2, -1, -1) (0, 1, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [249757, 335659, 304223, 304944, 32901, 311646, 335674, 152367, 251315, 327736, 313983, 316439,
    217157, 140292, 328608, 217183, 45272, 335681, 193453, 287828, 287859, 335696, 306570, 17606,
    301754, 193534, 6817, 316457, 244925, 17699, 59929, 154805, 308741, 289567, 217331, 208601,
    209692, 95615, 302829, 172083, 82928, 335721, 168136, 288037, 132891, 100201, 232280, 335739,
    172163, 217660, 288098, 228568, 72232, 150169, 327338, 18114, 140733, 18164, 88004, 306150,
    228651, 46112, 245205, 323750, 60158, 323152, 81847, 292038, 228666, 18358, 290334, 305222,
    228681, 46285, 194022, 245330, 327436, 145678, 330013, 315704, 18474, 252005, 305505, 179295,
    86199, 335745, 184457, 233985, 335762, 184078, 163910, 334533, 245447, 254703, 82999, 283688,
    334954, 234082, 46368, 335778, 60992, 179573, 96477, 331363, 245685, 61401, 311623, 335805,
    52335, 308200, 8321, 335813, 204978, 279347, 335835, 267147, 158537, 280875, 308230, 335849,
    150707, 46656, 335871, 264516, 96916, 335872, 172973, 182643, 331703, 311338, 335891, 326188,
    310307, 230413, 241151, 335918, 180009, 245917, 286364, 311348, 272094, 331739, 269359,
    335931, 19970, 248434, 150976, 335951, 335953, 218446, 221145, 281076, 160403, 261182, 297119,
    324015, 205255, 61947, 265670, 299085, 223974, 107848, 107861, 110746, 103307, 73897, 194491,
    269530, 260276, 141968, 130197, 188032, 180318, 74023, 335980, 246195, 316660, 335994, 260295,
    324079, 62278, 333195, 335388, 20527, 201129, 213313, 20529, 231103, 326366, 218838, 97621,
    321246, 250679, 336001, 74273, 199467, 202427, 180491, 308427, 62490, 239875, 294655, 199536,
    111429, 205903, 110864, 274744, 214564, 108504, 231012, 296820, 169429, 202057, 281250,
    102090, 314862, 151322, 319787, 21202, 250699, 133276, 336016, 262923, 272582, 97880, 261688,
    316696, 74789, 269782, 336042, 111019, 169629, 316966, 99481, 327368, 281400, 21808, 188357,
    142733, 336050, 335427, 229862, 296394, 336069, 109261, 321410, 142838, 195107, 201268,
    336094, 126707, 336105, 336123, 336143, 188527, 297279, 219384]
private theorem eq2c450 : m2c0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (2, -1, -1) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (2, -1, -1) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat :=
  [22260, 27425, 230809, 27445, 127021, 22383, 85, 54860, 63197, 134805, 29845, 75607, 91417,
    40300, 100730, 83080, 202228, 235956, 429, 31120, 203550, 27930, 712, 402, 23100, 111885,
    63389, 111938, 34239, 137148, 54973, 127280, 22628, 34744, 48270, 80369, 83190, 111844, 75694,
    256856, 309316, 241985, 160455, 9608, 185207, 120297, 41355, 99538, 160542, 120278, 257842,
    91745, 308615, 30087, 185161, 64389, 64563, 41048, 75828, 56005, 64202, 64546, 23539, 98505,
    63246, 64155, 76437, 64581, 10793, 86332, 38572, 55972, 76614, 119732, 64211, 111998, 88877,
    222231, 120408, 56037, 109759, 10563, 190031, 117848, 55382, 23197, 11642, 232785, 191664,
    138640, 317307, 161854, 221784, 3282, 219997, 225756, 225078, 128048, 215700, 147168, 112158,
    42317, 121147, 36013, 181673, 77016, 176512, 143327, 105196, 110024, 258819, 215891, 202541,
    122375, 316398, 42915, 106620, 156465, 156490, 165904, 30292, 10187, 55729, 76332, 98593,
    91782, 88702, 80600, 213720, 275323, 275342, 336158, 315118, 176449, 206734, 247080, 12169,
    23647, 171140, 2424, 82425, 215472, 145880, 28527, 267524, 56375, 42211, 159419, 121054,
    53127, 127785, 170744, 122878, 258548, 136941, 42360, 121993, 137564, 11393, 232697, 85626,
    93661, 147822, 93673, 25583, 176528, 24574, 165593, 216036, 209323, 67925, 249127, 42887,
    190305, 66327, 238244, 336166, 248793, 251823, 92450, 13949, 238309, 68887, 122804, 114968,
    284640, 131727, 89340, 159389, 325873, 260798, 92640, 189924, 24369, 256907, 41455, 171128,
    2403, 137427, 211349, 166069, 12279, 131101, 281765, 12309, 42098, 1864, 2462, 308629, 101547,
    25232, 320086, 284863, 197854, 200841, 206389, 12410, 235004, 12539, 318892, 147519, 106052,
    93808, 12793, 77676, 35013, 253361, 112490, 106709, 48626, 137023, 15025, 94086, 82733,
    136657, 25961, 147753, 273037, 336189, 275887, 183934, 263514, 94364, 238460, 276555, 16115,
    312091, 336199, 252482, 336223, 70306, 116708, 336228, 175952, 336255, 291427, 332047, 155380,
    160079, 70830, 59282, 336270, 299698, 39764, 321745, 336278, 315548, 6517, 123715, 336288,
    123743, 220670, 276787, 228263, 95530, 222981, 318317, 95589, 187103, 45814, 217635, 228551,
    95693, 324537, 325625, 273783, 86597, 7334, 251552, 292021, 96073, 18542, 268891, 336315,
    152552, 199139, 158499, 199187, 141472, 96985, 336329, 336336, 284811, 336361, 194369, 61555,
    274201, 97282, 191037, 234331, 218688, 62126, 130875, 328637, 151215, 318425, 229620, 142335,
    324438, 241519, 111245, 211605, 151462, 201222, 277835, 286703, 75025, 142766, 286808, 109203,
    151786, 133532, 196579]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private noncomputable def c4 : List Nat :=
  [37181, 219406, 49469, 82039, 40795, 22608, 158888, 83531, 9493, 22954, 206193, 22578, 22573,
    29889, 85887, 225984, 173132, 89147, 100362, 48176, 242672, 120571, 160509, 38929, 83312,
    22552, 257066, 234866, 23597, 63788, 247057, 232145, 81066, 52564, 52550, 53936, 41076, 31180,
    112226, 1562, 89396, 24290, 127998, 10433, 163074, 252318, 134639, 48549, 92001, 101231,
    121557, 100328, 102987, 163335, 87555, 175621, 243735, 285220, 173660, 55043, 85859, 104512,
    112242, 30135, 34263, 127436, 226169, 104482, 76350, 120611, 2155, 38759, 170511, 10989,
    64758, 64791, 153162, 137502, 222540, 100027, 38013, 258634, 138388, 115097, 52046, 148066,
    14911, 211825, 170918, 78672, 320261, 165895, 115558, 145728, 136783, 336369, 216299, 181930,
    113146, 113209, 293723, 172951, 186566, 149467, 178636, 150395, 296671, 277153, 336396,
    298776, 187570, 47003, 275740, 321142, 336413, 301547, 328155, 88250, 102175]
private theorem eq4 : m3 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, -1, -1) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [40256, 80222, 49469, 126983, 37266, 63125, 214789, 82039, 91387, 222115, 40845, 22816, 158888,
    158876, 35307, 27773, 48176, 129417, 54946, 170059, 38714, 9380, 29889, 234866, 63272, 275248,
    242839, 22578, 296682, 229961, 22758, 170101, 305257, 246897, 176293, 183148, 100955, 241176,
    37951, 89147, 144943, 206193, 52548, 131665, 112226, 127567, 1562, 55831, 38759, 173181,
    181343, 2053, 181437, 163335, 260926, 138767, 22552, 31180, 64272, 120538, 155470, 127436,
    56169, 63854, 100787, 134093, 109916, 303834, 137443, 171184, 252318, 65924, 100328, 200335,
    253168, 115111, 105263, 13490, 51522, 177581, 175826, 106767, 198101, 94066, 225984, 146735,
    1021, 51301, 136924, 170381, 102421, 147467, 137502, 2074, 38013, 77427, 25456, 100038,
    101254, 32297, 40506, 297707, 247527, 111207, 276501, 106221, 128479, 243630, 225129, 171575,
    253096, 253128, 134672, 81544, 81556, 41999, 66419, 181840, 40572, 184696, 336369, 300358,
    113146, 309207, 113209, 182285, 149645, 285938, 336429, 45982, 315678, 46214, 95960, 7837,
    152944, 336435, 134464, 218472, 250640, 172523, 52381, 102113]
private theorem eq5 : m3 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, -3, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [219402, 126983, 63125, 37266, 82039, 214789, 22608, 75641, 9493, 40845, 38278, 158888, 129417,
    222115, 48176, 206193, 22578, 170059, 22573, 9380, 63272, 54946, 29903, 321811, 242837,
    305257, 246897, 83531, 242672, 22758, 1021, 134093, 176293, 63854, 83585, 41076, 120538,
    100955, 219645, 76133, 83401, 38552, 134053, 146735, 112226, 127567, 112242, 23597, 63788,
    76350, 241176, 257066, 2053, 122122, 111207, 53936, 31180, 104923, 64272, 155470, 127681,
    127436, 104482, 56169, 64303, 252613, 56291, 53325, 171184, 252318, 48549, 87236, 101231,
    51522, 166351, 260926, 123172, 243735, 78672, 165895, 66419, 64002, 51301, 164709, 55831,
    38759, 170381, 52564, 100787, 89280, 65019, 102421, 147053, 78043, 147465, 121282, 336451,
    155762, 38013, 258634, 173817, 200335, 25431, 58732, 336472, 100038, 115097, 276501, 132043,
    42866, 14911, 211825, 242053, 93359, 81544, 81556, 68837, 198101, 100087, 99054, 154434,
    68973, 336369, 161896, 267854, 113146, 172951, 186567, 336482, 149467, 328425, 157284, 319990,
    71113, 26382, 6801, 59875, 273754, 72266, 45982, 290297, 95960, 336435, 277153, 134464,
    187570, 266567, 275740, 134519, 321142, 218472, 61677, 292597, 250640, 102175]
private theorem eq6 : m3 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, -1, -3) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [37181, 80222, 40256, 219406, 91387, 49469, 143020, 110, 35307, 22816, 63125, 249, 27757, 63867,
    54944, 29889, 48176, 22578, 360, 120571, 38929, 54602, 89147, 31180, 118002, 9493, 234866,
    241176, 81066, 206193, 225984, 48360, 131665, 63788, 136924, 64229, 181343, 170197, 159060,
    109916, 39246, 134639, 100328, 251060, 40506, 87555, 260926, 138767, 52959, 52548, 55328,
    85859, 64272, 1562, 226169, 155270, 76350, 127998, 56169, 37951, 10410, 206350, 102421,
    153162, 137502, 77383, 266069, 326512, 38013, 122019, 100038, 247209, 115097, 115111, 163335,
    276501, 51520, 260897, 225129, 253096, 93252, 170918, 253128, 42939, 122727, 136783, 326602,
    309207, 113209, 152944, 277255, 141228, 279523, 201995, 277410, 79845]
private theorem eq7 : m3 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, -3, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 20 30 m7 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [230811, 50672, 40256, 27517, 22286, 37266, 126983, 52750, 214789, 63110, 22383, 63125, 22387,
    85, 29845, 91387, 90929, 54860, 48194, 40300, 40882, 83119, 35307, 54946, 75694, 75665,
    202228, 160455, 34844, 40898, 63389, 22816, 246897, 127237, 402, 34796, 99538, 82158, 63272,
    129417, 33843, 9486, 271098, 76380, 76023, 85436, 22758, 275248, 242839, 230626, 38572,
    296682, 83190, 9388, 127338, 146751, 318942, 31312, 229961, 153117, 160542, 38759, 257842,
    309316, 80369, 170360, 196607, 120278, 146821, 308615, 242672, 41061, 262246, 31180, 160584,
    64002, 64272, 159332, 63854, 64268, 48360, 1063, 241176, 145522, 134093, 41285, 173181,
    305257, 31383, 40479, 98505, 181307, 1021, 38714, 155270, 155291, 219645, 23401, 76385, 30087,
    252318, 166781, 55280, 80551, 51281, 1675, 89340, 100955, 23549, 237922, 144182, 230041,
    100328, 89918, 120579, 91052, 98593, 170396, 315099, 10563, 100787, 10751, 80580, 252613,
    86711, 111979, 12279, 82425, 39246, 185548, 215517, 43186, 232697, 13173, 266082, 115111,
    163335, 214097, 266828, 276501, 295176, 14676, 14702, 138767, 106767, 22552, 222231, 63825,
    251592, 80600, 275323, 137995, 336158, 28465, 65195, 247275, 315118, 332935, 24369, 3374,
    144943, 183058, 137443, 240325, 101547, 171184, 120802, 152061, 181437, 42211, 56425, 76970,
    2117, 99741, 41723, 127777, 236006, 77427, 87445, 170766, 166281, 85626, 220171, 128194,
    67669, 247527, 105196, 112612, 192283, 3588, 39480, 43817, 114565, 13490, 138878, 225129,
    67980, 260926, 147641, 215891, 261505, 271213, 84352, 175826, 43721, 235716, 132178, 59115,
    265793, 112226, 170381, 190029, 206350, 105005, 102421, 119116, 325873, 171045, 211300, 65656,
    256240, 31706, 211349, 78100, 147467, 57720, 12309, 234989, 76707, 266305, 92839, 57191,
    101254, 32297, 40506, 297707, 231481, 105175, 105263, 37675, 106052, 24574, 159457, 192290,
    248962, 68496, 176564, 39492, 93758, 289279, 203799, 3752, 232747, 2884, 66898, 106221,
    181783, 257906, 13584, 48607, 14775, 177643, 171573, 253113, 253128, 284892, 42939, 156663,
    106690, 238308, 137023, 165904, 66419, 181840, 210906, 40572, 121905, 106856, 106879, 184696,
    68973, 326576, 263514, 139126, 184715, 336503, 275899, 295222, 309207, 336255, 149467, 254089,
    336514, 242420, 336530, 268104, 336544, 17495, 336562, 228551, 277032, 72221, 285938, 336429,
    268542, 324537, 220925, 45982, 46214, 95960, 60205, 190866, 336581, 152944, 336435, 319603,
    294823, 304548, 315778, 61088, 168571, 282167, 231583, 174705, 141292, 292408, 282684, 336601,
    248394, 333467, 20113, 327822, 276055, 151256, 230952, 205424, 336613, 196694, 62538, 336630,
    50543, 74556, 201222, 52381, 102113, 169578, 319850, 277827, 49450, 336640]
private theorem eq8 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (4, -3, -3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22260, 27445, 80222, 27425, 82039, 49469, 82068, 100730, 75607, 127037, 158888, 63867, 63221,
    111885, 9608, 48270, 55328, 1562, 34239, 27773, 112242, 297608, 89147, 235956, 38313, 799,
    946, 112158, 181673, 143327, 176528, 106205, 68887, 52548, 376, 131727, 234866, 56005, 136924,
    49560, 3282, 226267, 120911, 336660, 53127, 121993, 57271, 78614, 317307, 316398, 166575,
    30288, 228263, 254552, 286236, 264706, 134519, 8805, 73959]
private theorem eq9 : m8 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, -5, -5) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [9070]
private theorem eq10 : m8 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, -7, -7) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [0, 27445, 82039, 235617, 27425, 27489, 40920, 158888, 111885, 63322, 91847, 75482, 34239,
    27773, 83455, 127037, 164357, 23718, 799, 38771, 235956, 243010, 279044, 226267, 98567, 53325,
    1924, 65812, 93726, 1106, 131727, 112242, 249237, 131130, 164192, 114361, 181673, 78614,
    317307, 67286, 68887, 139139, 116018, 113146, 254552, 314105]
private theorem eq11 : m8 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, -5, -7) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [9070]
private theorem eq12 : m8 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, -7, -5) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [22260, 27425, 230809, 27445, 82039, 126983, 37266, 214789, 63125, 22381, 54860, 83119, 75607,
    40845, 222115, 40300, 48176, 127037, 75665, 129856, 27773, 158888, 111885, 202228, 63389, 402,
    54946, 22573, 22578, 111938, 235956, 49592, 129417, 34239, 33843, 137148, 23100, 111867,
    63361, 22758, 99538, 242672, 82198, 229961, 146735, 170059, 242839, 246897, 31180, 9380,
    63272, 9608, 91847, 160455, 127280, 22552, 91052, 243010, 38759, 120278, 160542, 146821,
    185161, 41285, 56005, 76437, 63854, 64268, 38771, 305257, 38572, 51301, 799, 134093, 185149,
    23549, 1021, 112226, 127436, 75836, 100955, 56169, 56037, 87091, 219645, 31383, 104229, 38714,
    127567, 120538, 159332, 112242, 222231, 119732, 134623, 23519, 100787, 55382, 65812, 230041,
    317307, 160584, 64002, 24290, 23597, 131130, 64202, 52564, 190031, 252613, 226225, 315118,
    53325, 12279, 308629, 2053, 147176, 112158, 181673, 100038, 110011, 143327, 105196, 111207,
    128276, 266828, 276501, 166332, 68638, 89077, 316398, 238244, 253361, 175826, 161854, 66419,
    131727, 104923, 80551, 55729, 155470, 127681, 10989, 91782, 170381, 88702, 91745, 65019,
    332921, 137995, 102421, 119106, 78043, 295077, 24369, 41455, 173380, 56291, 211349, 183058,
    137443, 101547, 171184, 82425, 252318, 173774, 42211, 41723, 170744, 35783, 206373, 235777,
    232697, 56630, 200335, 25420, 336472, 57271, 128240, 181718, 24574, 3752, 138217, 2884,
    114565, 132043, 135262, 106205, 295176, 14676, 260926, 147641, 215901, 271213, 156633, 123172,
    84352, 67286, 134672, 166575, 42915, 106620, 92450, 106709, 137023, 68887, 198101, 181840,
    84038, 80406, 120408, 35831, 63825, 80600, 28465, 114361, 171045, 260798, 247080, 231429,
    288948, 225078, 137427, 120912, 147465, 224855, 41658, 76707, 215472, 2074, 284863, 336660,
    56537, 206389, 206355, 38013, 12410, 53143, 112169, 235697, 171306, 51269, 318892, 15258,
    101254, 32297, 138071, 147582, 258787, 106221, 171573, 78614, 42866, 211825, 305907, 30521,
    231217, 13949, 238308, 43721, 235716, 68837, 122804, 210906, 30288, 184696, 68973, 336369,
    311700, 207616, 94364, 243994, 161896, 113146, 70344, 334632, 186567, 149467, 157284, 319990,
    182285, 70938, 233515, 268104, 129771, 190704, 71113, 123715, 123743, 336678, 311202, 318317,
    273754, 285938, 336429, 286817, 324537, 298477, 72266, 45982, 254552, 336692, 79438, 95960,
    60205, 190866, 152944, 336435, 124737, 336716, 277153, 174705, 336734, 141472, 333499, 266567,
    145308, 264706, 275740, 321142, 73598, 97282, 218688, 117117, 201082, 130875, 151174, 318425,
    151256, 336736, 250640, 311396, 241519, 262997, 201222, 52381, 328155, 278526, 281607, 75025,
    286795, 151786, 49450]
private theorem eq13 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (4, -1, -3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private noncomputable def c14 : List Nat :=
  [22286, 27489, 52750, 85, 224845, 75641, 38278, 22608, 63322, 111844, 241985, 34744, 83190,
    321811, 86865, 50745, 119834, 48270, 134079, 308615, 206090, 279044, 41189, 55831, 41355,
    41076, 134053, 211770, 30087, 165895, 41048, 257830, 257842, 64546, 31494, 86923, 121282,
    56375, 336451, 302590, 53129, 136993, 101231, 115097, 110024, 14911, 336166, 39724, 147753,
    23250, 83401, 275323, 3282, 336158, 118927, 219997, 303392, 155762, 99741, 42265, 122878,
    136941, 42360, 25427, 135133, 122122, 302604, 106052, 166503, 192059, 243735, 248793, 115478,
    67461, 105855, 273037, 336255, 160860, 328425, 59282, 336270, 275485, 134464, 146396, 336765,
    50543, 252526, 299371, 196579]
private theorem eq14 : m13 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, -1, -5) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [40256, 50672, 27517, 22286, 52750, 27489, 85, 98428, 224845, 75641, 35307, 34844, 34796, 34744,
    83190, 275248, 63322, 318942, 134079, 86865, 308615, 22816, 82158, 183148, 80369, 279044,
    119834, 75694, 296682, 41189, 241176, 30087, 309316, 23250, 257842, 10639, 275323, 181437,
    85626, 115111, 112612, 13490, 138767, 9775, 236174, 23657, 1675, 23718, 34521, 181343, 86711,
    256240, 144943, 137355, 78100, 165337, 155762, 42265, 87445, 293965, 166781, 220171, 40506,
    67669, 297707, 159132, 105175, 302604, 105263, 106052, 261505, 93324, 94035, 106767, 40572,
    139139, 309207, 336255, 160860, 336775, 336270, 336562, 228551, 168571, 231583, 134464,
    146396, 73959, 50543, 176284]
private theorem eq15 : m13 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, -3, -7) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [54813, 22286, 27489, 52750, 9125, 63110, 224845, 75641, 38278, 98428, 22608, 63322, 34744,
    119834, 55035, 321811, 318942, 206090, 91864, 279044, 99561, 235642, 35502, 134079, 1675,
    41189, 263177, 91564, 91667, 211770, 181339, 165895, 41048, 23250, 154058, 34521, 31494,
    64457, 86923, 121282, 314508, 181437, 336451, 136993, 101231, 85626, 253168, 115097, 52002,
    13490, 94035, 9775, 214953, 257830, 23657, 104560, 23718, 99672, 118927, 215439, 219997, 2354,
    144943, 137355, 78100, 83783, 303392, 165337, 155762, 136941, 293965, 220171, 247174, 25427,
    135133, 122122, 302604, 166503, 243735, 248792, 115478, 174012, 139139, 209466, 116783,
    273324, 160860, 328425, 336270, 275485, 280601, 336562, 228551, 320976, 168571, 146396, 73959,
    53867, 50543, 252526, 126962]
private theorem eq16 : m13 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, -1, -7) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [40256, 50672, 22286, 52750, 27489, 85, 29845, 34844, 35307, 34796, 111844, 80356, 83190,
    275248, 318942, 82158, 48270, 308615, 22816, 183148, 80369, 279044, 75694, 241176, 30087,
    181437, 203550, 41048, 76614, 257842, 10639, 98505, 3282, 303834, 144943, 53127, 85626,
    115111, 110024, 163335, 112612, 13490, 336166, 138767, 132178, 309316, 1675, 10563, 173181,
    181343, 86711, 275323, 105005, 336158, 325873, 219997, 256240, 12169, 99741, 87445, 166781,
    220171, 147519, 147822, 40506, 67669, 297707, 176512, 247527, 105263, 106052, 225129, 94035,
    106767, 59115, 40572, 106879, 273037, 300358, 336503, 309207, 336255, 228551, 168571, 134464,
    151215, 50543, 74556, 277827]
private theorem eq17 : m13 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, -3, -5) (0, 1, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 20 30 m17 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [9070]
private theorem eq18 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (4, -3, -1) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [82039, 27445, 230809, 52896, 37194, 40781, 37266, 214789, 49488, 22573, 102346, 246897, 75607,
    91417, 48176, 50745, 137148, 22628, 158888, 82089, 164330, 38278, 242812, 91497, 22578, 35502,
    85887, 75641, 242672, 235920, 38293, 85363, 37248, 22608, 55099, 34744, 85833, 321811, 242837,
    146735, 642, 214994, 164413, 22954, 134079, 9608, 100930, 252296, 40993, 271060, 52773, 41189,
    242993, 500, 41076, 226026, 119732, 55946, 127436, 23597, 222231, 112242, 257066, 56037,
    103964, 995, 134927, 11055, 185207, 257842, 211770, 155502, 83401, 64155, 56151, 55972, 30135,
    24290, 131130, 38759, 120278, 134203, 89366, 263246, 91864, 190031, 100808, 75898, 170307,
    63825, 91782, 23925, 170512, 799, 164605, 10684, 64546, 31662, 86923, 234867, 31291, 75836,
    82162, 219550, 38552, 237908, 23429, 143084, 29984, 55382, 160542, 91698, 23503, 31601, 76403,
    164206, 91695, 203574, 83386, 23138, 315099, 926, 83428, 23519, 10000, 196353, 98514, 104560,
    76254, 76874, 147053, 226513, 11125, 104785, 102577, 85453, 202464, 32209, 104813, 171063,
    210054, 166024, 76701, 266413, 236205, 23991, 188899, 161607, 90045, 131101, 53329, 152731,
    65795, 82425, 285154, 25232, 215472, 252318, 11646, 82622, 257361, 222509, 221820, 284863,
    197854, 197979, 133738, 24022, 11769, 336791, 247454, 206389, 136941, 206615, 210042, 235004,
    241242, 121557, 80600, 213720, 49667, 93537, 232601, 189924, 238037, 336806, 87180, 41569,
    89996, 25139, 247080, 2379, 2403, 128000, 308654, 100380, 266349, 147465, 303392, 12279,
    121282, 281773, 101547, 54430, 261719, 90079, 120983, 25286, 41674, 2104, 2688, 177204,
    261644, 201625, 136237, 104680, 25343, 42265, 41723, 215545, 100027, 92001, 43217, 101231,
    42360, 112169, 173817, 232697, 112302, 84165, 181673, 283026, 181698, 207256, 76742, 122122,
    290811, 111207, 189093, 135262, 29275, 177430, 30521, 253361, 225183, 278748, 25889, 64791,
    114278, 42086, 64939, 225739, 161094, 53097, 41455, 137427, 1890, 234989, 101038, 42143,
    53345, 249338, 128080, 336660, 54462, 39305, 12410, 258634, 80944, 247174, 12531, 267542,
    66060, 188999, 222396, 291000, 110011, 115097, 128240, 14396, 115197, 39488, 189148, 177314,
    138536, 143233, 253033, 3803, 106205, 162419, 132468, 148066, 138685, 272873, 53483, 121774,
    123048, 222601, 138971, 213816, 144414, 145719, 42792, 4194, 24740, 12791, 183652, 78651,
    68279, 30498, 89031, 190309, 317281, 13898, 242053, 89060, 82454, 238244, 134672, 78672,
    123259, 94086, 49759, 100087, 105855, 43045, 25961, 30288, 81081, 78244, 318892, 200337,
    105958, 144521, 135173, 114433, 247539, 24574, 58177, 43318, 31986, 58270, 147608, 112680,
    110073, 176896, 201335, 112476, 43819, 78356, 114546, 58350, 101774, 132043, 93852, 177548,
    138640, 215901, 122373, 121729, 314580, 118360, 138735, 220286, 78570, 67096, 166937, 156361,
    66285, 122498, 173888, 39618, 123086, 311092, 276427, 42915, 243735, 67349, 93359, 112490,
    192378, 200976, 165895, 81602, 50042, 314883, 103638, 303881, 121905, 25431, 177271, 114451,
    88493, 77565, 138217, 166332, 48771, 138920, 200290, 283099, 216066, 135309, 4157, 128561,
    148178, 13769, 13777, 253113, 85698, 183677, 115478, 43701, 162545, 156530, 58587, 42015,
    148247, 12971, 307561, 26012, 336369, 154469, 336179, 161872, 162819, 320109, 320500, 227196,
    267679, 336829, 69331, 309419, 69431, 107142, 177946, 237373, 279975, 315256, 336841, 300731,
    116171, 204191, 224123, 212115, 307723, 259196, 212133, 44228, 148813, 207901]
private theorem eq19c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [309779, 5300, 52239, 279058, 240536, 280116, 157060, 208036, 223892, 107407, 167297, 336859,
    336870, 273309, 335578, 101952, 172951, 178423, 84572, 116834, 238749, 291427, 301973, 70517,
    291452, 44617, 118668, 37790, 336883, 157230, 333048, 149419, 157272, 149467, 91287, 17066,
    198781, 336904, 167773, 333577, 163817, 123333, 132624, 264035, 186809, 29458, 336924, 79233,
    336930, 217069, 186836, 336945, 329166, 59338, 289350, 212415, 336971, 336270, 70938, 182308,
    336544, 32903, 335674, 17424, 251325, 71113, 336977, 182324, 336996, 132703, 285779, 287751,
    59501, 337009, 6124, 337035, 267087, 59583, 6259, 140191, 307853, 146138, 337050, 337070,
    302712, 71364, 178906, 228139, 157426, 146176, 334825, 228152, 337075, 313441, 187086, 337103,
    272326, 123725, 256628, 193410, 193437, 149745, 26382, 193443, 217197, 337116, 276787, 59856,
    311552, 95519, 310797, 123794, 230205, 319035, 157607, 337121, 217331, 208601, 209692, 300555,
    261084, 145644, 211250, 208627, 318806, 167926, 167973, 128877, 240922, 278216, 280601,
    337141, 18078, 187150, 174533, 217635, 232280, 335739, 337153, 288115, 286817, 337180, 245025,
    337197, 304426, 308070, 124647, 292128, 337209, 196477, 245367, 179267, 194054, 135658,
    150395, 337229, 271896, 96104, 293361, 72657, 33026, 294322, 136379, 319607, 234004, 277153,
    82999, 337243, 320435, 337251, 60600, 96262, 79583, 310172, 337275, 337282, 337309, 60809,
    198942, 304548, 234140, 8003, 130700, 269218, 248327, 274972, 18963, 277169, 337323, 316549,
    336315, 19191, 277237, 234199, 49175, 277280, 96660, 26708, 168650, 336386, 52335, 8321,
    184474, 46614, 204988, 241881, 158499, 199187, 203023, 290011, 336734, 172973, 73382, 272022,
    19788, 255034, 332204, 337329, 34696, 145308, 280947, 187726, 287030, 264706, 311348, 337356,
    218327, 331751, 47110, 61559, 321142, 206529, 234265, 97194, 229242, 281068, 187777, 234285,
    125931, 305741, 73598, 274201, 37794, 303187, 261168, 191037, 333155, 195921, 337374, 292603,
    294592, 277609, 99423, 337380, 107848, 180213, 187961, 260263, 130875, 188028, 326929, 180318,
    199395, 151227, 318425, 39977, 316276, 336413, 250167, 319774, 21116, 225545, 27102, 325215,
    337394, 126336, 218981, 47544, 27145, 272197, 172495, 200697, 241519, 219033, 262997, 52381,
    126407, 47610, 133935, 250226, 85172, 137111, 126604, 293189, 288800, 275631, 334688, 126619,
    250725, 151650, 292882, 319837, 229757, 180880, 315021, 180903, 260596, 180948, 240983,
    180989, 337410, 200712, 321378, 316066, 337437, 322777, 252526, 281400, 200023, 75025, 29702,
    188414, 316115, 142766, 319907, 274447, 275671, 337445, 256058, 185044, 21940, 219301, 323382,
    126782, 126797, 281664, 337471, 33484, 22057, 337480, 297540, 169894, 48120, 133613, 49439,
    196579, 337490]
private theorem eq19c450 : m19c0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (2, 1, -1) (0, 1, 1)
  c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (2, 1, -1) (0, 1, 1) (c19c0
  ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat :=
  [88363, 221763, 219402, 75400, 22286, 75454, 29845, 40795, 110, 163212, 75498, 27537, 22858,
    22813, 27522, 40882, 27778, 100698, 83117, 54884, 30037, 75665, 119863, 49516, 340, 40898,
    48272, 99561, 9398, 88427, 75928, 29903, 9493, 63354, 136891, 27688, 9531, 256884, 35281,
    83531, 269, 133627, 134053, 184803, 63333, 28019, 104141, 127384, 104107, 48256, 109699,
    38500, 76614, 56182, 181382, 41355, 31117, 257040, 22904, 247071, 1090, 237891, 83589, 86966,
    700, 219602, 303367, 170220, 119534, 226005, 104923, 104512, 23250, 64254, 30087, 127245, 402,
    101077, 103988, 83333, 52564, 121930, 75711, 119959, 24265, 86332, 222017, 35611, 32178,
    63845, 54015, 75981, 242015, 173735, 64006, 63788, 127998, 56005, 160509, 76262, 1296, 100994,
    28876, 220014, 39185, 231194, 24369, 232960, 41746, 143306, 207418, 250955, 225047, 290700,
    290962, 55587, 80306, 82319, 80488, 89396, 100926, 55638, 183531, 88917, 10276, 28433, 76133,
    38929, 77220, 64775, 88949, 1724, 276266, 138013, 173712, 89755, 131892, 155728, 236223,
    128044, 144242, 122878, 251763, 241631, 13151, 112523, 226841, 227001, 102987, 197984, 77016,
    138494, 163526, 154177, 83910, 115315, 148122, 114685, 123035, 131464, 258865, 110257, 106507,
    119789, 165799, 175672, 14911, 226688, 166575, 28036, 130281, 236702, 10836, 55831, 86840,
    1613, 31598, 160515, 11456, 98780, 78043, 12988, 185217, 56291, 297623, 220043, 65484, 38814,
    53129, 196759, 11321, 200862, 104710, 138388, 284183, 147805, 90135, 112418, 279305, 13218,
    337508, 159132, 253020, 147384, 198203, 276215, 12642, 258772, 226880, 3574, 247563, 203143,
    88510, 196822, 186226, 222557, 155119, 106078, 248924, 153333, 232729, 191365, 200267, 270946,
    51966, 58279, 138517, 147960, 92410, 232741, 54663, 258787, 161705, 200286, 39054, 177488,
    223619, 176986, 42630, 78384, 171447, 13660, 266840, 66187, 66205, 138952, 249384, 238137,
    3019, 279866, 221498, 32475, 67189, 115396, 25802, 156633, 156411, 247624, 38137, 29315,
    24862, 290166, 89077, 248793, 159693, 273037, 294032, 181933, 106998, 334753, 154562, 253648,
    259064, 302245, 233359, 116675, 227550, 320804, 103118, 184009, 94962, 247886, 232444, 326014,
    186817, 143472, 264147, 294222, 291722, 337530, 251338, 257759, 304250, 59538, 300955, 178828,
    88618, 228376, 337551, 273645, 261097, 161486, 337566, 214542, 183096, 187089, 337577, 309456,
    225438, 337594, 258257, 337609, 280626, 124212, 231595, 213255, 97472, 251450, 205375, 299096,
    316660, 33299, 292826, 308505, 264890, 126523, 229721, 264937, 133400, 21500, 142503, 337623,
    337643, 329713, 337655, 327368, 221249]
private theorem eq20 : m19 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (4, 3, -1) (0, 1, 1) c20 =
  m20 := by decide +kernel
private noncomputable def c21 : List Nat := [9070]
private theorem eq21 : m20 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, 7, -1) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [9070]
private theorem eq22 : m20 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, 5, -3) (0, 1, 1) c22 =
  m22 := by decide +kernel
private theorem sp22 : fastSparse 20 30 m22 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [80201, 9074, 27425, 126983, 203531, 160, 80543, 53969, 49468, 242908, 50714, 235473, 38414,
    27907, 195, 246928, 40973, 28347, 158859, 146646, 98453, 99632, 34504, 214691, 27707, 57635,
    89347, 207011, 35686, 222351, 56742, 85955, 99538, 40953, 55729, 170998, 100891, 91745,
    302229, 34396, 121103, 33759, 104690, 289240, 177081, 253135, 235642, 40400, 38706, 104931,
    63767, 135069, 91054, 120419, 76437, 144856, 104340, 243042, 80818, 127715, 163124, 195354,
    28270, 121209, 109808, 231468, 306170, 185609, 209270, 105196, 186016, 36305, 90240, 105469,
    68638, 165717, 191975, 144728, 66971, 166445, 13751, 215589, 13822, 24781, 77696, 113146,
    162613, 327215, 146532, 172023, 275485, 30679, 337671, 332480, 320984, 72240, 292696, 196564,
    117518, 229761, 47713, 102137]
private theorem eq23 : m20 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, 7, -3) (0, 1, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [9070]
private theorem eq24 : m20 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, 5, -1) (0, 1, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [221763, 63095, 9119, 27425, 30936, 34145, 22286, 35269, 54813, 63125, 75454, 126983, 22381,
    40300, 54860, 136895, 83119, 119894, 158859, 235956, 219462, 235642, 9398, 9380, 34239,
    246945, 63322, 111885, 52913, 28019, 48272, 53969, 111938, 99561, 160455, 85436, 22749,
    117791, 202228, 63389, 127280, 314619, 242775, 119834, 30962, 40973, 263177, 100237, 402,
    242908, 22758, 99538, 75665, 185161, 305257, 203624, 214899, 63518, 240884, 89528, 120408,
    206090, 119534, 28347, 130285, 38500, 55831, 879, 52564, 252650, 76501, 10948, 279044, 23549,
    40953, 129417, 112226, 127567, 120538, 23602, 76133, 154058, 64254, 35670, 38518, 151916,
    63500, 236160, 104923, 39148, 76614, 76437, 1483, 64211, 34521, 91745, 134085, 31193, 38572,
    55729, 127681, 91052, 41387, 170381, 41285, 86354, 105196, 131727, 82319, 56135, 155470,
    23250, 56005, 88917, 91847, 222267, 302537, 118019, 295077, 183058, 183631, 170744, 122878,
    100038, 163467, 266828, 253227, 84352, 248792, 64002, 38706, 154152, 109699, 134623, 155472,
    161555, 80818, 261461, 190081, 118927, 100983, 260798, 173712, 82562, 134219, 219771, 128044,
    211349, 53325, 337680, 232772, 260857, 121394, 120863, 230041, 53129, 105046, 184204, 243176,
    314804, 176426, 56630, 200335, 152771, 90119, 101254, 138494, 143327, 159132, 302604, 198203,
    93726, 58402, 258787, 14676, 68638, 177627, 144728, 66187, 78531, 253335, 166416, 48834,
    13733, 253096, 78614, 123172, 316398, 110298, 63361, 101077, 100966, 88702, 154090, 65019,
    28465, 138013, 215439, 78043, 24369, 225078, 56291, 120912, 299543, 41629, 195410, 65812,
    229987, 303295, 314508, 28228, 336451, 42211, 155762, 65484, 136993, 11321, 28270, 205664,
    121189, 293965, 147346, 284183, 12559, 211067, 164047, 250953, 14321, 210174, 128276, 81420,
    43303, 82646, 186226, 211038, 308852, 94178, 195449, 190289, 148266, 266110, 57362, 3715,
    54663, 83910, 159546, 112753, 147641, 93955, 135282, 112834, 192200, 211914, 200387, 128548,
    110257, 14862, 25764, 12765, 92422, 115396, 42866, 156633, 67217, 211825, 320548, 220310,
    317307, 89077, 166503, 170931, 106620, 106709, 222065, 327554, 294032, 261964, 161896, 52180,
    253648, 113146, 337703, 315315, 337713, 5492, 116708, 70344, 216884, 241092, 319990, 335659,
    337737, 304944, 123743, 322968, 318317, 337747, 167862, 193633, 329513, 220775, 228376,
    167903, 129795, 225395, 307967, 278196, 275485, 172083, 273754, 179086, 298444, 320976,
    308840, 275208, 336435, 140867, 184457, 337769, 319644, 269165, 296871, 269178, 254962,
    141472, 152663, 310307, 218688, 151174, 191132, 330137, 333195, 337783, 214564, 287048,
    169498, 117378, 88188, 301497, 201222, 47616, 331143, 264937, 184833, 224805, 231658, 316088,
    111019, 281607, 246751, 336069, 202130]
private theorem eq25 : m19 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (4, 1, -3) (0, 1, 1) c25 =
  m25 := by decide +kernel
private noncomputable def c26 : List Nat :=
  [22260, 80201, 75435, 219402, 63110, 29845, 27778, 100698, 261, 83531, 27537, 9358, 327, 75498,
    50722, 183147, 195, 133627, 41355, 30087, 35296, 86332, 80306, 164709, 83585, 86966, 153564,
    173165, 63788, 230883, 86840, 32178, 76262, 263184, 155177, 201461, 258562, 241631, 25802,
    29903, 134053, 55587, 40400, 266030, 82506, 77220, 89755, 131167, 78095, 137503, 131110,
    81338, 138388, 263275, 102987, 290700, 68267, 156411, 24781, 253135, 166539, 146051, 336168,
    106960, 195579, 59282, 264147, 296671, 286048, 187570, 141924, 317984, 327368, 221249]
private theorem eq26 : m25 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, 3, -5) (0, 1, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [22260, 75435, 29809, 98428, 63110, 27489, 100619, 75498, 131584, 129876, 327, 170059, 203531,
    80327, 38345, 41048, 173165, 54946, 10998, 222115, 27773, 64457, 55489, 1021, 91667, 31383,
    76883, 307376, 35783, 145397, 82198, 134053, 40400, 159332, 27846, 35831, 219645, 332921,
    226225, 171045, 219997, 231429, 78095, 83783, 165337, 80478, 28539, 131110, 240353, 109808,
    135133, 32297, 101784, 106273, 131215, 175672, 177418, 101380, 146051, 175826, 94364, 209466,
    302105, 178409, 111423, 39790, 217183, 334057, 45467, 324537, 298477, 73959, 199331]
private theorem eq27 : m25 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, 1, -7) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [80201, 22294, 88375, 63110, 27489, 27778, 100698, 129872, 195, 29845, 50722, 29872, 54884,
    33598, 38737, 27537, 98390, 235660, 34885, 317395, 203531, 54946, 35507, 215043, 164005,
    207011, 222115, 226007, 133627, 1021, 219602, 10735, 173165, 35296, 275242, 40400, 91667,
    230883, 86840, 32178, 100994, 2527, 258562, 231203, 185350, 131215, 138307, 27603, 55587,
    63788, 134153, 35831, 1613, 86966, 263184, 10939, 117934, 89755, 131167, 83783, 266305, 65964,
    251735, 35783, 240353, 109808, 102987, 231502, 143356, 185757, 114565, 130008, 290700, 303822,
    220296, 171573, 156415, 253135, 166539, 101380, 146051, 175826, 122772, 302105, 233351,
    337795, 123853, 124151, 324112, 221249]
private theorem eq28 : m25 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, 3, -7) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 20 30 m28 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [22260, 75435, 29809, 100619, 29845, 9358, 75498, 50722, 327, 131584, 23100, 38345, 41048,
    104229, 41355, 173165, 54946, 10452, 260700, 256856, 86332, 10998, 30087, 153564, 222115,
    29903, 48270, 9509, 160584, 1021, 63788, 164709, 3946, 25802, 134053, 99946, 27846, 104537,
    3282, 76883, 171045, 80869, 219997, 89755, 78095, 120781, 188921, 147176, 131110, 35783,
    53406, 58732, 135133, 263275, 102987, 200286, 106277, 260926, 131215, 68267, 175672, 89866,
    336168, 122743, 175826, 311700, 94364, 59282, 287828, 59899, 217281, 302829, 324537, 187570,
    142023, 231012, 327368]
private theorem eq29 : m25 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, 1, -5) (0, 1, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [221763, 9119, 88375, 34145, 80201, 27425, 75400, 22286, 35269, 54813, 49468, 63121, 126983,
    29845, 75454, 27778, 155138, 100698, 119863, 136891, 195, 83117, 27522, 22813, 158859, 160,
    235642, 54884, 99561, 48272, 54916, 53969, 80543, 29903, 75767, 35296, 34239, 235660, 160455,
    9380, 31427, 203531, 235956, 63322, 83211, 27537, 214691, 99538, 111885, 85436, 146666,
    100237, 242775, 215043, 314619, 133627, 235473, 256884, 35295, 63333, 28347, 40973, 181324,
    30962, 111938, 226005, 127176, 35611, 153564, 127567, 164005, 279044, 75665, 88427, 236160,
    160509, 207011, 76501, 203624, 23549, 119534, 402, 9531, 31193, 76437, 55831, 32178, 104340,
    52564, 112112, 100891, 10939, 10735, 82506, 260798, 82319, 55729, 63788, 23250, 76133, 34521,
    91745, 86966, 219602, 117934, 104923, 24265, 38706, 104931, 222017, 170998, 134153, 88917,
    86840, 23602, 114123, 127581, 201461, 238136, 25802, 84352, 40400, 234844, 127681, 236702,
    100926, 55638, 91052, 56001, 91847, 266030, 31598, 161555, 263184, 700, 11179, 36142, 313369,
    155728, 128044, 232772, 38632, 80478, 103841, 137503, 3512, 155762, 104656, 252340, 28270,
    81338, 200862, 251763, 263275, 105196, 198201, 276215, 235802, 4087, 106507, 48834, 221498,
    175814, 156411, 24781, 226688, 253135, 166503, 316398, 248792, 110299, 55587, 131727, 215160,
    1613, 28433, 85387, 183842, 65019, 80818, 118927, 138013, 173712, 166699, 89755, 207197,
    56742, 236219, 232960, 82287, 76707, 65812, 57788, 121412, 231739, 42211, 65484, 206355,
    41746, 11923, 121189, 138388, 122019, 105916, 284183, 90119, 289240, 185609, 207418, 100038,
    102987, 159132, 2742, 43303, 93726, 207160, 94178, 191367, 58279, 215820, 185757, 58402,
    258787, 90240, 83910, 105469, 313344, 93955, 176986, 144728, 13660, 66205, 123035, 138952,
    290700, 128548, 43623, 110257, 138307, 161818, 92422, 165799, 89077, 77696, 166539, 122736,
    113073, 198396, 111230, 113146, 216577, 337815, 302245, 337795, 337826, 212267, 253931,
    216824, 332000, 216884, 337551, 273645, 315629, 275485, 191312, 337594, 124212, 320976,
    308840, 296671, 286048, 269178, 141472, 213156, 337852, 141924, 317984, 337861, 299096,
    191132, 47518, 21228, 265711, 49293, 334195, 278337, 292826, 21500, 21507, 196564, 136009,
    237628, 27229, 21572, 142503, 117518, 229769, 308559, 221249]
private theorem eq30 : m19 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (4, 3, -3) (0, 1, 1) c30 =
  m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [63110, 163212, 219402, 38414, 50714, 75845, 22858, 40324, 146646, 27688, 29872, 184803, 83531,
    269, 127384, 27907, 63354, 170220, 75711, 340, 9493, 237891, 83589, 303367, 185348, 31117,
    57635, 109699, 303376, 100994, 121930, 104690, 112418, 190150, 119834, 98453, 49587, 80306,
    89396, 103988, 76614, 120419, 247071, 83333, 127463, 10954, 35701, 302229, 39185, 185217,
    83783, 322019, 247121, 122878, 11321, 121209, 143306, 241631, 122896, 135194, 196822, 243592,
    68638, 249384, 247624, 29315, 251831, 159693, 295230, 337886, 241844, 332480, 280696, 187570,
    316660, 126523]
private theorem eq31 : m30 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, 7, -5) (0, 1, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [63095, 22294, 54860, 63110, 30936, 225687, 129872, 22381, 83531, 117791, 120408, 34885, 83297,
    38572, 29872, 119894, 57635, 41387, 303367, 41285, 202228, 63389, 130281, 155470, 109699,
    38518, 302537, 295077, 185348, 122990, 78531, 270306, 119834, 261607, 275242, 164754, 112226,
    170381, 64211, 134085, 10948, 83783, 247121, 176426, 101254, 135194, 243592, 68638, 220296,
    122772, 116018, 16349, 337713, 5492, 123743, 266870, 332480, 231658, 246751]
private theorem eq32 : m30 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, 5, -7) (0, 1, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [54799, 37838, 163212, 63110, 219402, 30936, 34885, 22858, 146646, 225687, 40324, 261, 83531,
    63389, 127384, 22381, 129872, 170220, 119894, 75711, 134863, 303367, 134085, 41285, 121546,
    251759, 31117, 275242, 1021, 127463, 236567, 295077, 104690, 303845, 190150, 119834, 49587,
    83297, 80306, 155470, 103988, 159010, 120419, 170381, 83585, 10948, 35701, 86354, 302229,
    83783, 131908, 247121, 176426, 241631, 135194, 196822, 243592, 68638, 216203, 249384, 220310,
    29315, 159693, 295230, 16349, 256478, 5492, 337886, 337888, 266870, 241844, 332480, 337913,
    337923, 126523]
private theorem eq33 : m30 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, 7, -7) (0, 1, 1) c33 =
  m33 := by decide +kernel
private theorem sp33 : fastSparse 20 30 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [63095, 63110, 54860, 30936, 75498, 22858, 261, 34885, 40324, 29872, 22383, 83531, 75711,
    117791, 120408, 63354, 219402, 119894, 109699, 41387, 83585, 303367, 41285, 170220, 9493,
    86332, 38572, 80306, 879, 38518, 100994, 295077, 127245, 119834, 56135, 130285, 247071, 64211,
    10948, 65155, 247121, 122878, 11321, 147346, 241631, 227001, 135194, 196822, 78614, 159693,
    294032, 181933, 123743, 60642, 187570, 152663, 337938, 316660, 231658]
private theorem eq34 : m30 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, 5, -5) (0, 1, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [22260, 63093, 75435, 27425, 219402, 34145, 35269, 75454, 126983, 22383, 29845, 40795, 75498,
    54860, 158859, 40300, 221451, 235956, 219462, 9358, 83531, 29903, 9493, 82050, 53936, 111885,
    34239, 261, 160455, 111938, 48256, 327, 100237, 133627, 131584, 34240, 131637, 50722, 134053,
    242908, 256884, 152879, 215031, 48272, 40991, 120408, 38500, 30962, 63518, 76350, 185161,
    41048, 109699, 243099, 211736, 117791, 240886, 76614, 170511, 83585, 91745, 41355, 30087,
    23539, 256856, 200889, 56135, 104512, 64254, 76501, 83754, 234844, 23602, 76133, 52564,
    185134, 84091, 120538, 89528, 130285, 55729, 63788, 160509, 104537, 10989, 163074, 161555,
    64211, 111984, 89280, 100891, 153564, 80306, 101077, 127998, 91847, 1483, 266030, 64202,
    191294, 122878, 143306, 13949, 86332, 88877, 215160, 164709, 117850, 64775, 119754, 260798,
    261277, 155762, 112158, 170744, 53406, 58732, 102987, 138494, 110024, 276215, 25802, 42887,
    110298, 173660, 48954, 38572, 76437, 55831, 222267, 159389, 165255, 166069, 164940, 303295,
    121346, 145880, 92774, 42211, 131110, 24034, 83832, 11321, 315124, 296886, 137564, 241631,
    105916, 263275, 143327, 210174, 106398, 106409, 13718, 249127, 175672, 14911, 211825, 320548,
    146050, 336168, 248793, 81011, 66371, 115558, 39133, 99054, 131727, 56005, 88702, 89755,
    171073, 24369, 256907, 207197, 171128, 211349, 185268, 195326, 12309, 137467, 76944, 12357,
    336451, 295144, 251735, 121189, 138388, 152771, 275855, 90131, 192245, 250953, 14321, 54663,
    90240, 83910, 200286, 236328, 52046, 173854, 175783, 263388, 136282, 118316, 30482, 301691,
    131464, 253335, 43623, 3019, 138301, 133776, 136304, 14862, 78624, 156633, 166539, 285220,
    106709, 52136, 122824, 284640, 15143, 210153, 271254, 24239, 273037, 68945, 68973, 295210,
    294032, 106960, 261964, 113146, 5285, 159977, 227453, 263839, 337963, 116708, 336480, 328425,
    118686, 178622, 295480, 264061, 59282, 264147, 337980, 123743, 6529, 318317, 302829, 187103,
    146249, 145192, 327436, 330686, 179295, 296671, 286048, 335762, 286078, 187570, 141472, 96985,
    218267, 310307, 336329, 284811, 272094, 172410, 8805, 337997, 321191, 47252, 47335, 292656,
    130197, 110800, 328637, 316660, 333195, 117482, 21572, 338007, 265006, 250739, 111005, 299296,
    327368, 338017, 255873, 221249, 271047, 282798, 133490, 248625, 321428, 40737, 129363, 297279]
private theorem eq35 : m19 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (4, 1, -1) (0, 1, 1) c35 =
  m35 := by decide +kernel
private noncomputable def c36 : List Nat := [9070]
private theorem eq36 : m35 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, 3, -1) (0, 1, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [54776, 30936, 54813, 63125, 22286, 85, 9398, 28019, 114060, 63389, 202228, 176293, 104229,
    242775, 246945, 22758, 63246, 279044, 100677, 63322, 257830, 206090, 305257, 9380, 102395,
    31494, 164522, 402, 52913, 55243, 112226, 247057, 170381, 35670, 302537, 112027, 100038,
    99538, 127280, 104923, 127567, 41387, 10563, 41139, 23197, 138013, 206734, 23647, 53325,
    230041, 25583, 123172, 89866, 106620, 99946, 64002, 30147, 10452, 88917, 65019, 76883, 171045,
    112367, 215439, 219997, 173712, 134219, 337680, 76707, 65812, 229987, 56375, 147168, 53129,
    11826, 38687, 53143, 81338, 284183, 197984, 159132, 163465, 105196, 198203, 58402, 258787,
    260897, 42866, 220310, 225921, 89077, 166503, 243833, 251823, 122743, 222065, 39724, 311700,
    306241, 161896, 267854, 338033, 157284, 319986, 304944, 287828, 6801, 59875, 275485, 281954,
    273754, 228551, 217660, 124212, 324537, 336435, 140867, 184457, 336765, 191132, 336069,
    336105, 277999]
private theorem eq37 : m35 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, 1, -3) (0, 1, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [221763, 75400, 30936, 54813, 22286, 63125, 22858, 100698, 27778, 83117, 195, 27537, 28019,
    9398, 35296, 183147, 119894, 75711, 99561, 279044, 119534, 40324, 63354, 247071, 9380, 402,
    24265, 38706, 23250, 127280, 53969, 104923, 112226, 55638, 41387, 76262, 80818, 138013, 65812,
    137503, 201461, 81338, 165799, 68267, 253135, 55587, 64006, 82319, 91052, 88917, 86840, 1613,
    160515, 104340, 34903, 82506, 77220, 65019, 215439, 173712, 134219, 128044, 78095, 121412,
    231739, 230041, 65484, 53129, 183631, 28270, 13092, 284183, 209270, 159132, 163465, 105196,
    302600, 198203, 58402, 87078, 258787, 290700, 119789, 48834, 221498, 175814, 13822, 42866,
    67217, 89077, 166503, 306241, 161896, 253648, 216873, 304944, 275485, 124212, 140867, 338055,
    191132, 47616, 264937, 142503, 231658, 210723]
private theorem eq38 : m35 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, 3, -3) (0, 1, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 20 30 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [9070]
private theorem eq39 : m35 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (8, 1, -1) (0, 1, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40c0 : List Nat :=
  [37181, 54776, 127021, 22387, 85, 29845, 110, 27908, 9183, 142, 169965, 134805, 75694, 52959,
    63246, 242775, 27690, 82089, 54880, 219409, 83117, 100730, 136895, 52729, 143020, 153142,
    85833, 52550, 9493, 34744, 22552, 48176, 232490, 33599, 225984, 52913, 38293, 203550, 113789,
    48270, 454, 131355, 49551, 31160, 9608, 242883, 31193, 500, 80369, 91606, 185118, 63612,
    111833, 230626, 31180, 242945, 129901, 250940, 240198, 118002, 98505, 100362, 34263, 226169,
    64229, 272812, 51044, 982, 41227, 232551, 131138, 10769, 305889, 91827, 181392, 234866, 85859,
    30135, 104498, 28759, 33664, 117848, 37338, 23189, 104537, 197425, 219562, 10410, 265283,
    77195, 55955, 119734, 81066, 120571, 221784, 10433, 170511, 89340, 127998, 51672, 75883, 1562,
    49576, 120611, 136924, 37951, 99946, 53997, 76332, 163074, 1514, 64006, 55860, 88702, 89528,
    237114, 112082, 183209, 102577, 34957, 153162, 65795, 25232, 229997, 145878, 28527, 40396,
    243517, 82635, 53412, 112220, 226148, 23602, 49981, 154090, 146870, 64791, 170405, 226251,
    109916, 206734, 206417, 265355, 4358, 87160, 43137, 42143, 131935, 137502, 230689, 222041,
    121394, 290653, 65924, 200816, 159419, 197854, 134639, 197956, 258548, 171284, 121147, 121179,
    127515, 42360, 121219, 121557, 181529, 183883, 121257, 29113, 165563, 154152, 1618, 170530,
    137624, 221550, 51740, 105005, 114361, 100983, 215471, 25265, 162738, 231739, 56400, 33720,
    215700, 131524, 260755, 222540, 57878, 183631, 39307, 50384, 42317, 137837, 121993, 137566,
    197874, 90117, 93651, 115047, 100038, 189064, 31930, 176512, 138854, 207268, 290810, 159455,
    106083, 106104, 315201, 177530, 93922, 93956, 202541, 58542, 87642, 93252, 42887, 13898,
    170918, 156490, 90362, 15039, 165904, 145728, 262731, 82706, 131886, 219905, 224448, 185940,
    101232, 243375, 122019, 15243, 122095, 251060, 93673, 293616, 185961, 89690, 176528, 115097,
    263362, 242340, 163335, 192290, 230070, 14415, 222557, 51502, 14480, 181586, 68517, 112476,
    110084, 215822, 13434, 222580, 232741, 144538, 93808, 58910, 106235, 48763, 37435, 87555,
    152210, 87297, 115315, 101808, 41868, 28645, 230729, 170878, 173618, 305922, 154406, 48626,
    12877, 118431, 148219, 24144, 137023, 68862, 251159, 272882, 67378, 15555, 36490, 161854,
    130563, 57555, 77811, 153979, 148247, 105854, 162442, 30292, 210245, 163654, 147745, 91158,
    104855, 104014, 251763, 156566, 198183, 284201, 307533, 147519, 284322, 226785, 25456, 163141,
    25472, 66050, 147527, 293900, 2742, 88493, 81412, 43795, 232819, 223649, 115197, 4422, 270946,
    250514, 106113, 131422, 338069, 271197, 211085, 52621, 216060, 13769, 338081, 177086, 122637,
    77676, 81525, 110298, 105765, 172926, 52992, 159311, 136783, 25961, 164086, 273037, 26002,
    249545, 222616, 156715, 159727, 102273, 90448, 327564, 238331, 211465, 296476, 94322, 262352,
    106930, 183934, 216299, 115725, 184955, 338105, 227151, 181930, 338115, 139169, 192588,
    328744, 227168, 275911, 212001, 286933, 186382, 192598, 207737, 282551, 338139, 338147,
    212035, 279951, 312695, 338172, 227280, 139460, 338184, 315240, 272289, 90559, 178035, 338196,
    338209, 216509, 312091, 336199, 214495, 54688, 148790, 216755, 113209, 295361, 331328, 300851,
    278143, 204288, 202180, 330521, 244512, 186566, 36632, 291410, 113246, 167667, 338224, 149336,
    157130, 338253, 87913, 313624, 332047, 155380, 227908, 26181, 17033, 70687, 320878, 110705,
    333577, 298105, 326668, 317701, 251985, 327438, 271856, 338271, 152944, 338282, 293669,
    296586]
private theorem eq40c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (2, -1, 1) (0, 1, 1)
  c40c0 = m40c0 := by decide +kernel
private noncomputable def c40c450 : List Nat :=
  [316721, 18542, 259871, 338294, 145262, 335745, 184457, 96104, 152517, 179350, 136379, 335762,
    136391, 258302, 338307, 338330, 228809, 150520, 234033, 338346, 254785, 245553, 60916, 254812,
    302972, 305557, 331363, 269216, 245685, 125141, 61174, 154933, 46450, 163941, 286211, 141200,
    311621, 201933, 241881, 46651, 223139, 187580, 79734, 338354, 254962, 96985, 73402, 325087,
    326188, 19788, 309519, 205135, 143782, 325862, 255071, 50061, 269312, 272069, 26882, 150945,
    134511, 338379, 141571, 241151, 335918, 336361, 331714, 277483, 248434, 172977, 61520, 293747,
    256994, 79845, 174972, 8864, 338397, 338404, 338423, 29629, 153103, 73733, 286435, 99423,
    73868, 62126, 110775, 308346, 20401, 260295, 119440, 62256, 324079, 85077, 20482, 338435,
    338457, 229498, 189837, 99448, 338468, 205415, 202015, 260416, 142174, 292796, 20816, 210819,
    325188, 338487, 208815, 240740, 292811, 338510, 62523, 239898, 74392, 237571, 240763, 74400,
    97832, 338518, 229620, 225545, 225566, 311396, 255460, 194767, 302343, 194776, 264846, 338536,
    62663, 235414, 261688, 246498, 50127, 277835, 301547, 331193, 74892, 328155, 143975, 301570,
    331204, 338558, 230567, 246751, 195065, 113630, 338561, 30870, 75042, 195111, 338585, 335477,
    327141, 175281, 219313, 62872, 311429, 338598, 318197, 338608, 338636, 126928]
private theorem eq40c450 : m40c0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (2, -1, 1) (0, 1, 1)
  c40c450 = m40 := by decide +kernel
private theorem eq40 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (2, -1, 1) (0, 1, 1) (c40c0
  ++ c40c450) = m40 := (fastChain eq40c0 eq40c450)
private noncomputable def c41 : List Nat := [9070]
private theorem eq41 : m40 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (4, -1, 3) (0, 1, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat := [9070]
private theorem eq42 : m40 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (4, -3, 1) (0, 1, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [9070]
private theorem eq43 : m40 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (4, -1, 1) (0, 1, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 20 30 m43 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [9070]
private theorem eq44 : m40 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (4, -3, 3) (0, 1, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R03.flagTab = true := by decide +kernel

private theorem done1 : Certified 19 29 dirs19 dirs29 (1,2,4) (2,1,1) (0,1,1) R03.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq1
    sp1
private theorem done4 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,-1,-1) (0,1,1) R03.union m3 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,-3,-3) (0,1,1) R03.union m3 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,-1,-3) (0,1,1) R03.union m3 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,-3,-1) (0,1,1) R03.union m3 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq7
    sp7
private theorem done3 : Certified 19 29 dirs19 dirs29 (1,2,4) (4,-1,-1) (0,1,1) R03.union m2 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq3 done4 done5 done6
    done7
private theorem done9 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,-5,-5) (0,1,1) R03.union m8 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,-7,-7) (0,1,1) R03.union m8 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,-5,-7) (0,1,1) R03.union m8 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,-7,-5) (0,1,1) R03.union m8 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq12
    sp12
private theorem done8 : Certified 19 29 dirs19 dirs29 (1,2,4) (4,-3,-3) (0,1,1) R03.union m2 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq8 done9 done10
    done11 done12
private theorem done14 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,-1,-5) (0,1,1) R03.union m13 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,-3,-7) (0,1,1) R03.union m13 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,-1,-7) (0,1,1) R03.union m13 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done17 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,-3,-5) (0,1,1) R03.union m13 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq17
    sp17
private theorem done13 : Certified 19 29 dirs19 dirs29 (1,2,4) (4,-1,-3) (0,1,1) R03.union m2 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq13 done14 done15
    done16 done17
private theorem done18 : Certified 19 29 dirs19 dirs29 (1,2,4) (4,-3,-1) (0,1,1) R03.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done2 : Certified 19 29 dirs19 dirs29 (1,2,4) (2,-1,-1) (0,1,1) R03.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done8 done13
    done18
private theorem done21 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,7,-1) (0,1,1) R03.union m20 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done22 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,5,-3) (0,1,1) R03.union m20 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,7,-3) (0,1,1) R03.union m20 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,5,-1) (0,1,1) R03.union m20 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done20 : Certified 19 29 dirs19 dirs29 (1,2,4) (4,3,-1) (0,1,1) R03.union m19 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done26 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,3,-5) (0,1,1) R03.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,1,-7) (0,1,1) R03.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,3,-7) (0,1,1) R03.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,1,-5) (0,1,1) R03.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done25 : Certified 19 29 dirs19 dirs29 (1,2,4) (4,1,-3) (0,1,1) R03.union m19 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,7,-5) (0,1,1) R03.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,5,-7) (0,1,1) R03.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,7,-7) (0,1,1) R03.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,5,-5) (0,1,1) R03.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done30 : Certified 19 29 dirs19 dirs29 (1,2,4) (4,3,-3) (0,1,1) R03.union m19 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,3,-1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,1,-3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done38 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,3,-3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 29 dirs19 dirs29 (1,2,4) (8,1,-1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done35 : Certified 19 29 dirs19 dirs29 (1,2,4) (4,1,-1) (0,1,1) R03.union m19 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done19 : Certified 19 29 dirs19 dirs29 (1,2,4) (2,1,-1) (0,1,1) R03.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done25
    done30 done35
private theorem done41 : Certified 19 29 dirs19 dirs29 (1,2,4) (4,-1,3) (0,1,1) R03.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (1,2,4) (4,-3,1) (0,1,1) R03.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done43 : Certified 19 29 dirs19 dirs29 (1,2,4) (4,-1,1) (0,1,1) R03.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 29 dirs19 dirs29 (1,2,4) (4,-3,3) (0,1,1) R03.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq44
    sp44
private theorem done40 : Certified 19 29 dirs19 dirs29 (1,2,4) (2,-1,1) (0,1,1) R03.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done0 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,0,0) (0,1,1) R03.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done19
    done40

theorem complete : Certified 19 29 dirs19 dirs29 (1,2,4) (1,0,0) (0,1,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo6.R03.PosX
