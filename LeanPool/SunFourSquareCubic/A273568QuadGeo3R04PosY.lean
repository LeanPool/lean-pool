/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R04Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R04.PosY
/-- Packed bitset 0 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask0 : Nat := sunMask% [
  "84af0d99bfd0823f12f32f20f02f19d13ff2a0af26ff6f6ffffff4cd6fcfc4ef4ffffff2aa2ff0802ff0f0",
  "2ff0f6af09802f0880af877f7f7aabafaffffff2f22f22a22f2b6a2fffaaafa777ff7a222f22222f2222af",
  "2aaeafe6222f232f2ffffffff2f2af2b222f2a222f2ffcff2ffddff0f80f22ff2fa2f82f28f80ffff82ff6",
  "fe6f7bf91f74fcff62f88f28f88ffeffafa0f80ff4fc4ff4f89f3bfa2f38f80f222faf2eefefe223af22f3",
  "ef2fb3bf3b73bff67fef6677ef6f23af22a3af2223af2eabffa2afaf2ffffffeabaff2ffaf3ffffffa2bbf",
  "21142f0dcdefc1002f03f22f2988af9f513ff3002f2f666f6ff8af81102f0100af09a8af8b222f210f3ff1",
  "812ff1f0ff0900ff49012f4d955f1dfddfd9115f1ff37f3999dfb9dfdffb117f3fffffff777f79515f1b99",
  "dfd999df9bf77ffb115ff991dff9ffdffdd55f5ffffff8bcaf8ffffff8a8affafebfa988aff8c8affa88af",
  "ag12/cccefc9d9bfbcdcefcaaaafa988aff889aff8f8ff89a8af988faf8995df199fdf9991df1ff77f7fff",
  "fff9d15ffbb37f3ff77f7b915f1999ffbdd5df5999df9bb37f79d9dff9915ff9ffdf1b915f19915f111dff",
  "ff999fff991ffffb3ff9991ff9d91ff31f3ff77ffffb191ff51d1ff1199ff9d99ff33b3ff11f1ffffffff1",
  "fb9ffdfd5ffb1f9ff1040f28c98f84444f46f66fe0800f08400ff3313f76666f6a000f02000f0aefafa8c8",
  "ff8ffffff0000fff800g14/a108f00040f0a898f82a62f22f32f208f0f2ffffff20f2ff6e66ffa000f1100",
  "0f000a8f08888f8222ff20003ffffffff0f88f0ffffff8080f20140f48898f80202f0afeafa0f00f0c444f",
  "f2002f27777f7a801f0644ff4444cf48889f82a22f20000fffa2fff1f19f19001f48200f008f4f088fcf84",
  "2f4f02ff6f248f4f084f4ff20f6f266f6f6f0f4f801f4f000fff488fdf876f6f698fcff08f4ff2ffefad0f",
  "cf2a0f4f0aaeffaaabffaeeaffaafafffffeffabeaffffaaffaeeeffeeafffaaaaffabbbfffeeeffeabaff",
  "aaaaffffaafffffaffabaaffabbbffb0440f89db9ff0408f92f22fa0c00f88500ff240afee666fea409f88",
  "40ff91519f9fc8cff67a2fefc8affaeeaff0f08f8b622fa9403f8ffffff999dfd0010f03f22f2f88ffffff",
  "fffa88afa7777f7a000f00140f00008f0ccccfc2222f22322ff5d55ff4f0ff0b226f2c454f4465ff6fabaf",
  "e0a12f03f32f21b1ff18ef8ff32f2f6eefefff210ff8210f00218f0aa98f8f232f20210ff0a10g14/8f30f",
  "0g114/c89cf84800f1efeefe48f0f4c400ff7082fa666ef6fc8ff84400f0ffffffcc89f86f22ff7111ff48",
  "20ff4f08f0d00ff0ffffff4040f18898f94400f36f66f70800f19511ffffffffe666f7a000f1ffffff000f",
  "f18898f92f22f32222ff2808ff0f0ff1bf22f38f28f10060f088b8fc0f20f12f22fa0821f0846fff2222f2",
  "6e66f6f0f0f122f2f380a8f088adf8ffffff446fff0820ff0f2af0d020f08022f04fc2f0cf9af85f42f46f",
  "22f24f02f0ef0fff6f02f2efeffeef02f86f02f04ffbf0cfcefe6f23f26f03ff4f02ffff0af8df22f0df8e",
  "f85544f4ccdcfc4c44fc6f76f64c44f4e676ff65c6f6efeefee454fc4454f4444cf4cfccfcffffff4544ff",
  "ffffff6f4df6f766f6cfccfcf2e3f2fabafaf22af2ffeefefa22f2f623fff222f6feeefef22ff2f262f2g1",
  "3/aa2f3f666fffa22fffffafaf2a2f2f222ffa040f8a999f8e000f4ef66f6ffffffa400ffb00af2e76ff6f",
  "fffffa200f8b119f1ffffffff7ff7a400ffb931ffaf18f4b0fff0aaaafa9050f38f9af9e272f3af32f3881",
  "0f1849fffb113fbe676f7b090f1f010f184f8f1989fffa232f38f90g14/9898f98011f108f8ff8a98ff881",
  "8ffafbafffffffffe18ff281afffe7effffffff0f58ff0818ffc898ff2a3aff88f8ff0818ff0ffaff9818f",
  "f9819fffacaf8aa9af9624ff02f22f22a02f0a60fff3202ff66f6f6a212f16e6ff5231af0aa8af82222f22",
  "a0afffa02ff6f4efcf242f0a246f2524fffce98f8ea88ffffa2f24af0f1ce80ff6202f27676f6ea00ffcaa",
  "8f84208f6ca88f86622f242f0ffffffff6f08f0d60ff0d351f1ff44f4ffffff8f88ff2f62f21f11ffbf11f",
  "f2fa2f2ef6ef6ff44f40ff0f00f08ffffffff2f22f21f80ff4f20ff0f08f09f02f08f10f4"]

/-- Packed bitset 1 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask1 : Nat := sunMask% [
  "842f0999bf90803f12f22f20f02f19d13ff2802f26ef6f6ffffff4c46f4fc4ef4ffffff2a22ff0802ff0f0",
  "2ff0f0af09802f08802f07777f7aabafaffffff2f22f22a22f2a622fffaaafa7777f7a222f22222f2222af",
  "2aaaafa2222f222f2ffffffff2f2af2b222f2a222f2ffcff2ffddff0f80f22ff2f20f80f28f80ffff82ff6",
  "fe6f7bf91f34fcff60f88f28f88ffaffafa0f80ff4fc4ff0f89f3bfa2f38f80f2227af2eefefe223af22f3",
  "af2fb3bf3b73bff66fef6667ef6f23af2223af2223af2aabffa22faf2ffffffaabaff2ffaf3ffffffa23bf",
  "21042f0dcdefc1002f03f22f2988af9f513ff3002f27666f6ff8af81002f0100af0988af83222f210f3ff1",
  "802ff1f0ff0900ff09002f09155f1dfddfd9115f1bf37f3999df99dfdffb117f3fffffff777f79115f1999",
  "df9999df9bf37ff9115ff9915ff9ffdffd555f5ffffff88caf8ffffff888affafabfa888aff8c8affa88af",
  "ag12/cccefc999bf9cccefcaaaafa888aff888aff8f8ff8988af988faf89955f199fdf99915f1ff77f7fff",
  "fff9d15ffbb37f3ff77f7b915f1999ff9dd5df5999df9bb37f3999dff9915ff9ffdf19915f19915f111dff",
  "ff999fff191ffffb3ff1991ff9591ff31f3ff77f7ffb191ff1191ff1199ff9999ff33b3ff11f1ffffffff1",
  "f99ffdfd5ff91f1ff0040f08898f84444f46f66f60800f08400ff3113f36666f6a000f00000f0aafafa888",
  "ff8ffffff0000fff800g14/8000f00040f08898f82222f22f22f208f0f0ffffff20f2ff6666ffa000f1000",
  "0f00008f08888f8222ff20001ffffffff0f08f0ffffff8000f00040f08898f80000f0afaafa0f00f0c444f",
  "f2002f27777f7a001f0444ff4444cf48889f82222f20000fffa2fff1f19f19001f08000f000f4f088fcf80",
  "0f4f02ff6f208f4f084f4ff20f6f266f6f6f0f4f000f4f000fff088fdf866f6f688fcff08f4ff2ffef290f",
  "4f080f4f0aaeffaaabffaaaaffaafafffffaffaaeaffffaaffaeeeffeaafffaaaaffabbbfffeeeffeaaaff",
  "aaaaffffaafffffaffabaaffabbbffb0440f89d99ff0400f92f22fa0c00f88400ff2402fa6666fea401f80",
  "40ff91519f9fc88ff2622fafc88ffaeaaff0f08f8b622fa8401f8ffffff9999f90000f02f22f2f88ffffff",
  "fffa88afa7777f7a000f00000f00008f0ccccfc2222f22222ff5d55ff0f0ff0b222f2c444f4465ff4fabaf",
  "a0210f02f32f21b1ff18ef8ff22f2f2eefeffa210ff0210f00218f08a98f8f232f20210ff0a10g14/8f10f",
  "0g114/c898f84000f1efeefe48f0f0c400ff6002f26666f6f88ff84000f0ffffffc889f86f22ff5111ff48",
  "00ff4f08f0d00ff0ffffff0040f18898f90000f16f66f70800f19511ffffffff6666f7a000f1ffffff000f",
  "f18888f92f22f32222ff0800ff0f0ff1bf22f38f00f10060f088b8f80f20f12f22f20821f0842fff2022f2",
  "6666f6f0f0f122f2f30028f088a9f8ffffff446fff0820ff0f28f09020f08020f04f42f0cf9af84f02f06f",
  "22f24f02f0cf0fff6f02f2efeffeef02f04f02f04ffbf0cfcefc6f23f24f03ff4f02ffff0af0df02f0cf8a",
  "f84444f4ccdcfc4444f46f66f64c44f4e666ff6446f6efeefee444f44444f4444cf4cfccfcffffff4444ff",
  "ffffff4f4df4f666f6cfccfcf262f2fabafaf222f2ffeefefa22f2f623fff222f2feeefef22ff2f222f2g1",
  "3/222f3f666fffa22fffffafaf222f2f222ffa040f0a898f8a000f0ef66f6ffffffa400ffa002f2e66ff6f",
  "fffffa000f0b119f1ffffffff7ff7a000ffb911ffaf08f0b0fff0aaaafa8050f18f98f9a232f3af32f3881",
  "0f1841fffb113f3e676f7a010f1f010f180f8f1889fffa232f38f10g14/9898f98011f108f8ff8898ff081",
  "8ffafbafffffffffc18ff281afffe7effffffff0f18ff0818ff8898ff2a3aff88f8ff0818ff0ff8ff9818f",
  "f8819fffacaf8aa9af9220ff02f22f22a02f0a60fff2202ff66f6f6a202f1664ff5220af0aa8af82222f22",
  "202fffa02ff6f4ef4f202f0a202f0424fffca98f8ca88ffff22f24af0f1c600ff6202f26666f6e200ffca8",
  "8f84208f0ca88f86222f242f0ffffffff4f08f0d20ff0d311f1ff44f4ffffff8f88ff2f22f21f11ff9f11f",
  "f2f02f26f66f6ef44f40ff0f00f08ffffffff2f22f20f00ff0f00ff0f08f09f00f08f00f0"]

/-- Packed bitset 2 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask2 : Nat := sunMask% [
  "g26/8ffdg17/6ffffffffdffcg30/9ffff1ffag149/e3g11/6g10/dff6ffcfffffecfffffefefffffffffe",
  "ffff99fbffe7fffffcfffffff7g20/bg24/efefffaf2bfbg44/2fffff7g18/bf8ffdff9g14/7ffffffff9f",
  "f03f8fffdfefffffeff6ffffffbg13/9ffffffff5fff7g20/bfbffffffdg26/bfdffffffdg14/bg13/d5g1",
  "61/7g13/bg11/dg23/dfff5fffffdg28/b1ffffb1ffffffff7fffffffddfffff9ffffffffdfffffffb7g14",
  "/5ffdg11/9fffff7g26/efe7g11/7f7ffeffeffd1f0afffffcfeffcg33/df1g27/0feg15/7ffffccfdfff0",
  "f85fafffffecfdffaffag12/5ff9f9g11/ag24/afaafeffcg15/efedfcg17/cffbffbg18/dfedfffffff9g",
  "29/e8g11/7ffffefffffdfffff8g11/efffff6ffffffafffffbg43/efffffefffffffffeg17/bfbfffefff",
  "ffffeffbg14/bffbbfag173/d9ff5fdffffffdg20/5fffffbfbg14/7g18/bf9fff8ffcffffffffeffeffff",
  "fcfffff0g19/3ffffffbffbg17/cg137/8fccff8g11/ef6fffffffffcffffffffdffffcg12/effbfffffbf",
  "7dg35/bf99ffdfddg11/effefeg11/bfffcffcg17/bff9f9fffbfbffffff8g26/afb1ffbg20/cffffffffa",
  "fbg21/effbg11/6fffffag113/7g22/c5g14/efffffffddfffff5ffffffffefedg20/7fffffffe7fffffdg",
  "152/eg53/bffffffffag28/90ff8f9g12/6g10/90ffeg13/b2g29/9g68/eg17/eg26/eg20/6ffffeefbfff",
  "ffffffeff7f6effeffffffffafbffffffefeffb3g11/ag17/ef2g32/e6ffffffff7ff6f6ffeefffffefe7f",
  "efffefeefeffeef6g29/7g108/"]

/-- Packed bitset 3 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask3 : Nat := sunMask% [
  "g26/8g32/cg35/9ffeg176/7g32/9ffbffeg14/7g20/bg30/bf2ffbg69/bfbg32/27fdg14/6g20/dg12/7g",
  "22/bffffffdg28/dg21/bg13/d5g211/dfff5g34/b1fffff3g16/ddfffff9g16/bg15/dffdg44/eg19/eff",
  "efff9f0g75/1g22/cdfffff1ff5fag27/5g41/bfbg21/effdfcg20/bffbg59/e8g16/efffffdfffff8g17/",
  "6g12/bg43/eg15/eg17/bfbg14/bg17/bbfag174/bg32/7fffffbfbg35/dfffeffdffffffffeffffffffdf",
  "ffffdg187/ecg16/eg36/effbfffffbf7dg38/dffdffdg14/efeg81/bfb1ffbg20/dg221/5g40/e7g158/e",
  "g53/bg38/5ffag26/5ffeg14/3g116/eg52/eg32/bg261/"]

/-- Packed bitset 4 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask4 : Nat := sunMask% [
  "g47/eg11/cg201/6g13/6g15/efeg15/bfffff7g65/bfbg47/eg59/ag17/eg33/7g80/bg14/5g161/7g13/",
  "bg39/7g50/7g14/bg32/5g70/efff9f0ag46/7g27/4feg15/7fffffcfffff0f87g16/ag12/5ff9g13/eg48",
  "/effdfeg23/bg18/dg10/dg29/eg12/7ffffeg11/8g17/6ffffffafffffbg59/eg17/bg16/bg18/bg176/b",
  "g32/7fffffbg53/effefffffcfffffcg185/cfcg15/ef6fffffffffcg26/effbfffffbffdg38/dg17/effe",
  "g56/cg26/eff5g23/cffffffffag38/eg143/5g23/dfffff5g41/7fffffdg152/eg53/bffffffffeg29/4g",
  "17/6g11/4g17/2g116/eg70/7g59/6g216/"]

/-- Packed bitset 5 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask5 : Nat := sunMask% [
  "g59/dg35/1g153/3g25/7g15/eg17/9fbg69/afbg47/bfffff7g18/bffffdg29/5g17/7ffffffbg22/5fff",
  "7g29/dg50/bg14/dg175/bg35/dfffdg35/3g29/bg32/7g14/bg32/eg26/bf3g47/3g27/0g29/0f9g17/bg",
  "12/7g16/bg24/affeg20/effdg55/dg30/8g28/9g17/7ffffffag65/eg34/bg17/bbg176/bg32/7fffffbg",
  "16/7g24/cffcffffffffeffffffffcfffff8g19/3g165/affcffcg50/effbffffffffdg38/dffdffdg14/e",
  "g41/dg47/bg20/cg32/effbg11/eg119/7g23/7g14/eg14/7g32/7g167/eg53/bffffffffbg29/0ff8g26/",
  "0g17/2g29/bg86/eg26/eg83/eg19/7g51/efffffeg17/ef7g29/7g108/"]

/-- Packed bitset 6 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask6 : Nat := sunMask% [
  "g29/dg29/dg35/5g153/3g25/7fffffffffdfffffeg17/9g19/7g51/af7g77/dg29/7g17/7g33/7g20/bff",
  "ffffffdg50/bg14/dg211/dfffdg35/7g47/7g89/9fdffffffdffffdg63/0g29/0g11/dg62/affeg20/eff",
  "dg115/dg17/7g72/eg53/bg176/9g11/dg20/5fffffbg35/bg17/effffffffcfffff8g185/efffffeg50/e",
  "g11/dg35/bff9fffffdg14/eg17/dffdg20/bfffffbg62/cg35/bg11/eg119/7g23/7g29/7g200/eg92/0g",
  "29/0g17/2g116/eg65/efffffeg275/"]

/-- Packed bitset 7 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask7 : Nat := sunMask% [
  "g17/7g29/eg11/eg41/0fffff8g123/cfefffffffff6f6fffffffff3fffffef7fffdfffffff6fff8g11/af",
  "ag15/9fffffaf3fff5g14/bffefag21/efeg11/efffafabg11/affffag29/afffff5g11/2ffffffdg22/7f",
  "ffffefffffa5g16/6ffffffbg11/bffff4fffff4fff5ffffffff9g14/dg11/7g20/bffdg32/dffdg121/7f",
  "fffffdffff1g21/7f7fff7f7g11/bdg40/3fff5f7g39/3ff7fffffbg23/3g52/6g21/bf7ffffffbffffeff",
  "fbf3ag26/bg19/eg12/2ff6f2fffffffff6f6g12/7ff7g11/6f23g11/effffeg12/affeg13/2fffcfdg18/",
  "eff6f6g18/affffefffff7g12/2ffff2g18/dg14/dfdg23/4g11/a7ff6f6fffffffff4f2g12/7ff6f6ffff",
  "ffaffeffaffeffdffff2g47/beg29/affffbg18/bg14/dfdffffff3ffbfbffffff7ff5fdfffffffffbg19/",
  "bg12/7g11/bffbfffffdffbffbfbg47/bffffffbg10/73ffbffffffff3ffbf3g18/bffff3g11/7ffffffcf",
  "fefeffffffdffff7fffffffffafeeffefffffcfffff8ffcg14/ef2ffffffeffbg17/cf7g123/df1ffffff5",
  "ffcf4fffffffffbfbfffef6fffffffff8g26/effbffdff9ffdffff5g117/cffffffffcff5ffffffff4ff5g",
  "23/cfffff2ff8ff8g32/dff8g11/7ffffffff7ff7f7g42/7ffbg11/3f7g15/bg13/bfff7ffffffff5ff7fd",
  "ffffffdffdfdfffffffff7f7ffffffeffdfffff5f7g30/eg128/5fdffffffeff6f4g23/6eg53/bffff0fff",
  "efafff4ffffffffeff6g11/4g11/3fffff6g11/0g14/eff2g29/7fffffcffffffffaffag23/afffffeg11/",
  "8g14/bffaffffffffeffefffffag11/dg41/3fffff7f6g15/bg43/6g12/effeg29/efeeffefffffefe4ffe",
  "ffffffffeffffeg27/7f5g108/"]

/-- Packed bitset 8 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask8 : Nat := sunMask% [
  "g17/7g227/efffffffff7fffffef7g11/6fffag11/efeg15/bg53/eg13/efffbfbbg64/eg42/dg16/eg29/",
  "dfff7ffffffff9g26/7g20/bg38/dg121/7ffffffdffff9g21/7fffff7f7g11/bg87/7ff7g82/6g21/bf7g",
  "11/efffbf3ag59/affffafffffffff6feg15/7g11/6fa3g16/eg12/bg16/bfffeg20/eff6f6g18/effffeg",
  "83/6g17/7g11/2g15/7f6ffffffbfffffbg59/eg34/bg18/bg160/bg17/7g36/bg16/7g23/7g12/effefff",
  "ffdfffffcg175/9fffffffffcf4g15/ef7fffffffffcg35/bffdg131/cg11/eff5g23/cffffffffaffeg56",
  "/7ffff7g42/7ffbg11/3f7g15/bg26/7g14/dg11/7g11/dfffff7g161/7g38/eg53/bffffffffeg14/eg14",
  "/4g11/3fffff6g11/4g17/2g29/7fffffeffffffffag44/ag17/ag71/3fffff7f7g15/bg43/7g216/"]

/-- Packed bitset 9 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask9 : Nat := sunMask% [
  "g107/dg137/eg17/7g29/eg23/7g18/bffffag23/eg11/effffffbg71/dg28/eg23/eg23/dfffffdfff7g3",
  "5/7g181/7g11/1g21/7f7fffff7g53/7g45/7ff7fffffbg76/eg21/bffffffffbffffffffbffag59/aff7f",
  "afffffffff7feg27/7ff3g16/eg12/bg41/eff7f6g18/affffeg23/6g59/7g17/7g36/bg16/3g48/eg214/",
  "bg18/3g35/bffff7g11/7g18/dffff7g12/eg197/5ffff4g17/7fffffffffbg32/dffbffdffff5g126/cff",
  "7ffffffff4ff7g29/3g53/7g56/7g14/3f7g15/bg31/dg11/dfffffffff7f7g186/eff7f6g23/7eg53/bff",
  "ff3fffffbg27/7g29/7g17/3g29/7g14/ag134/3fffffff7g15/bg43/7g60/6g155/"]

/-- Packed bitset 10 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask10 : Nat := sunMask% [
  "g231/eg29/ef7g11/7fffeg11/eg25/7g45/eg17/bfbg12/affffbg29/bfffff7g11/3ffffffdg22/7g11/",
  "bg17/7g18/bffff5fffff5fff7ffffffffdg26/7g181/7g11/1g29/7g11/bg41/3fffff7g39/7ff7fffffb",
  "g23/3g74/bffffffffbffffffffbfbg60/aff6g11/6g29/7g14/eg20/eg38/eff6f7g18/ag23/2ffff7g18",
  "/dg40/5g12/7ffef7g11/3g24/bffeffag10/3g47/beg34/bg18/bg35/7ff7fdfffffffffbg19/bg12/7g1",
  "1/bg64/bg17/7fffbffffffff3ffbf3g18/bffff3g11/7ffffffdg11/dg17/effeg29/efbg27/ef7g132/d",
  "ffef5g15/ef7fffffffffbg38/dffff5g126/cff7ffffffff4ff7g23/efffff3g41/bg11/7g71/3f7g29/b",
  "fff7ffffffffdffffdg11/dg27/7f7g30/eg137/eff6f5g23/7eg53/bffff1fffefbfff7ffffffffeff6g1",
  "1/7g17/eg11/3g17/2g29/7g14/ag59/bg82/7g15/bg43/7g12/eg32/effeffeg11/eg152/"]

/-- Packed bitset 11 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask11 : Nat := sunMask% [
  "g107/dg135/eg11/3fffffef7fffdfffffff7g15/afbg15/9g53/eg17/afbg47/bfffff7g41/7g11/bg17/",
  "7g29/5fff7g217/7g39/7f7g11/bg45/5g41/3ff7fffffbg98/bf7ffffffbffffffffbf3g75/6g14/7ff7g",
  "11/6g32/bg16/bfffeg20/eff6f7g18/ag28/7g18/dg40/7g11/bg17/3g17/7ffffffafffffbg59/eg34/b",
  "g18/bg160/bg17/7g36/bg16/7g23/7g12/effefffffcfffff8g19/3fffffffffbg155/cf5g15/ef7fffff",
  "ffffcg26/effbffffffffdg143/effdg23/cfffff6g41/eg11/7g71/7f7g15/bg17/7g53/7g200/eg53/bf",
  "fffffffeg29/4g11/3fffff6g11/0g17/2g29/7fffffeg41/eg11/8g17/affffffffeffefffffbg11/dg47",
  "/7f7g59/7g45/efffffefffffeg47/7f7g108/"]

/-- Packed bitset 12 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask12 : Nat := sunMask% [
  "ffffffddfffdg17/5ffffffaffff3g12/cdfffffdg10/effffff9ffffefffffcfffffd9fff99ffff9f7f7f",
  "ffffeffffffff3ff3ff6bf2fbfffffffffafb7fffffb3f7fbg21/2fb33g16/bffbg35/2f3fffffffff2fff",
  "ffef7fff5f7fffff7fff8g11/afbg15/9fbfffbfbfffffffffafffffeffffffffaffefffffbfbffffff6ff",
  "eff6ffefffffffb6ffafbg12/2ffbfbg24/affffbf7f3f7dffeffffffff7ff6fffdfafbffffff3df3fff7f",
  "6f7ffffff5df6f7f5fafffffffff7f7f711ffffbbfbffffffffbdffff9ff7f7fff7ffdffdg11/7fffbg13/",
  "7fffffffff7f7fffffffffbfdg11/7ffb3ffffbg41/bffbfffffaffffffffbdfbfbg12/cdfefffdfbfffff",
  "fffabfaff9dffffabfeff8ffffd9bfff989fff9fffff799fdfdfffffffff7g14/bffffffff7f7b9f5f3d9f",
  "ffbfdfdffffffffbbffff9dg13/dfdb9fdfb99f5f1fffffffffbg17/3ffffffff3ff3ff7fffffbff7g20/3",
  "ff3ff3g23/bffffff7ffffaffaffffffff6ffeff6bfbf3ffffff3ffbf767fef7affef76ffaf3fffag14/23",
  "fffffbfag14/a3fff3ffffffa9f8fdffffff6ff6fff9f0fbg12/7ff7ffb1f5fb59f0fff3faffffffffafff",
  "fb89g13/8fbffffff91fdfbfffaf78ff8fdffffffbg23/77f7f7a9fdg20/2bfff72g11/9ffbfdddfdfdfff",
  "ffffff6f7abfeffffffff6ff6ffe9f4f1ffffff2df6fbf7f6f7ffffff49f4f3f1g10/77fff7ffffffabfef",
  "faffffbd9fffbeffff9ffffffabg10/ag22/befffffebfffbfffffffbg10/abfffbaffffffbg10/bbffffb",
  "bfffbfff2ffdg11/2ff3ff6ff0f9ffffff2dfafffff6ffffffffcdfffbfdf9ffffffff6ff2fffdffffaffa",
  "ff8ff8ffbffbfb9df7ffffffffbbg10/3ff7fffbg15/bf7ffffe7fff7fbf7f3f3fbffffffff23f3f323g10",
  "/efffffbbfffbe7f7f7fffff7g18/7ffff1ffffff7ffff7eg11/dffff3g17/34fffffbg17/cffff5g114/c",
  "9g10/effefffff0f5fffffffdfffbf7fef7ffffffcdf8g14/effafff3ffffebfaffffffffddfffdg117/af",
  "f89fcfdffffff2ff2ffedfdfdg19/1f4f76bf2fff5g16/4ffffffbfaff8ffaffddfdfdfffffffff2f7eg11",
  "/6ffag14/effag11/6fb6ff2fffffbffffffffeff7f76ffffffffafffffafbfffffbfffffbf7f6ffcdg10/",
  "6ff6fffdg10/edfffffffeffe5f7ff4df6g20/55g10/eg11/dg114/7f2ffbdg28/bdfbffe7g10/eg23/b5g",
  "16/bdffffaffffff7f2ff8ffaffffffffaffffffff0ffffffffbff3fffff6fffffffffbf0fff7fcfffffff",
  "febf2ff8g17/9bf9ffabf7fffffaffcffcffffffffaffag14/adfafffffeffffffffcff8g14/affaff89ff",
  "ffabfaffcffaff99f9fffdfdg20/2fffff6bfbf3ffffff3fffff67f7f7b7fff3fffff7f3g16/3bg10/efff",
  "fffffbfbe3fff3f7g43/effeff6ffeffefffffeg26/effefffffffff7f7f7g108/"]

/-- Packed bitset 13 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask13 : Nat := sunMask% [
  "g29/dg11/bg42/efffffdfffffdg10/dfff7g20/7ff3g11/afb7fffffbffffbg21/afbg57/2f7fffffffff",
  "3fffffefffffdfffffff7g15/afbg15/9fbg39/bg11/eg13/bfffafbg47/bfffff7g53/7g17/7ffffffbg2",
  "2/7fff7g80/bg50/ag13/bg15/eg17/bffffffffeffeff9fffffdg10/9g45/7g13/bg35/dfffdfffff7g29",
  "/3g11/3ff7fffffbg98/bf7ffffffbffefffffaf3g47/bg27/0g14/7ff7g11/0g19/bg15/9g13/bfffeg38",
  "/7fffffag28/7g59/7g11/bg17/3g17/7ffffffag10/bdg10/bg41/beg10/bg23/bg57/dfdfffffffffbg1",
  "9/bg27/bg61/bg17/7g15/bf3g35/7g23/7g11/7eg34/3g29/7g135/ag13/bfffeg38/effbffffffffdg12",
  "2/eg47/cfffff6g38/dffdg11/7f7g33/bg35/7f7g15/bfbg15/7g41/effeffffffff6g197/bffeg92/0g1",
  "1/3fffff6g11/0g47/7fffffeg41/eg11/8g17/affffffffeffefffffbg38/6g17/6ff7ffbffffbg53/3g4",
  "8/effefffffeg47/7f7g108/"]

/-- Packed bitset 14 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask14 : Nat := sunMask% [
  "g72/eg11/efffffcg20/7g20/7ff3g11/afb7fffffbg47/bffbg35/2g11/3g11/dfffffff7fff8g13/bg15",
  "/dfffffbfbg33/bg11/efffffeg11/bfbg12/2ffbfbg29/bfffff7g71/7ffffffbg11/bg10/7fff7g35/7g",
  "23/dg71/bg35/bffffffffbg11/afffff8fffff9ffff9fffffbfffff7g39/7g13/bg41/bfff5f3g27/bg11",
  "/3ff7fffffbg23/3g74/bffffffffbffefffffbf3g27/bg47/6g14/7ff7g11/7fffffeffffffffeg20/eg1",
  "9/7g42/ag23/2ffff7g59/5g15/6g13/3g12/7ffff7ffffffafffffag10/bfffff9g41/bg30/bffffbg18/",
  "bg14/7g23/dg11/bfffff7g26/7g11/bffbfffffdg11/7g43/bffffffeg10/7fffbffffffff3ff3f3g12/e",
  "fffffbffffbg48/eg34/bg29/7g135/bf5g15/eg11/9g26/eg11/dffffdg138/eg26/efffff7g53/7f7g45",
  "/eg23/7f7g29/bfff7g44/effffffff7g32/eg164/bffeg53/bg14/7g23/1g11/3fffff6g11/5g14/eff2g",
  "29/7g41/ag17/dg14/bffaffffffffeffffffffeg11/dg26/6g17/6ff7g61/7g45/effeffeg11/eg26/eff",
  "eg122/"]

/-- Packed bitset 15 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask15 : Nat := sunMask% [
  "ffffffddg28/eg17/ddfffffdg17/9ffffefffffcffffffbffff9g23/bffbffebfffbfffffffffafbfffff",
  "fbbg28/bbg16/bffbg35/7g11/3g19/7fff9g29/dfbfffbfbg15/effffffffag17/6ffeff7g10/b7g47/af",
  "fffbfffffffffeg11/efffdfefbfffffffffbg21/dfag14/9fffffbg12/dffff9g11/dffdg11/7fffbg13/",
  "7g39/3g46/bffbg32/ddfffffdfbg14/9dffffag11/9bfff9bffffbfffff79dfdfdg33/7ffb9ffffd9ffff",
  "fffdg14/9dg15/db9fdffbdf7f5g27/7g11/3ff7fffffbg29/3g23/bg14/affffffff6ffeff6bg13/bffff",
  "ffffafffff7ffbf7g18/33g22/ag11/b9f9fdffffffeffefff9f5fbg12/7ff7ffffffff59f1fff7fag14/8",
  "9g13/efbffffff95fffffffff7cffeg33/7f7fffdg40/dg22/7bbg17/9fff1g13/7g10/7ffff7f7g22/bg1",
  "0/bf9fffbfffff9ffffffbg11/bg22/bg11/bg24/bg17/bfffffbffffbg18/affbffeffdfbfffffffffbg2",
  "1/df9g15/dffffafffffeffcffffffffbdg10/bbg10/7ff7g21/7ffffe7g11/7fbg14/33g10/efffffbbff",
  "fbeff7f7g24/7ffff9ffffff7ffff7g60/cffff5g114/d9g10/effeg19/bf7g10/ddg23/3ffffeg11/ddff",
  "fdg120/9bfdfdffffff3ff7g27/3ffff7bf7fff7g16/5g11/9fffffdffdfdg24/effag14/effeg38/eg14/",
  "eg15/7fffffdg10/6ff6fffdg22/e5ffff7df7g32/eg126/7ffffbg32/bfff7g52/bfffffag11/9ffaffff",
  "ffffaffffffff5g11/3g17/5fff7fcg14/8g17/9bfbfffff7g11/cg11/eg17/ag17/dg21/9g17/9f9fffdg",
  "22/6fffff6g11/7fffff7fffffbffffbfffff7g18/bbg19/bfbeffff3g90/effeg122/"]

/-- Packed bitset 16 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask16 : Nat := sunMask% [
  "g29/7g11/7g12/eg29/eg22/bfff7g25/bfffffffffafbffffffbg26/2fbbg56/3f3fffffffffbg19/7g17",
  "/bg15/dfbg15/ag14/bffefffffbg11/eff7g10/b6ffag44/affffbg21/efffffafbfffffffffbg38/9fff",
  "ffbg17/9g26/7g53/7g50/bffbfffffag11/bfbg12/effeg17/affffffffefffff9fffffdfffff9ffff9g4",
  "5/7ffffffffdg23/9g14/dffffffffbff7g29/3g11/3ff7fffffbg26/7ff3g23/bg26/eff7ffbg11/bf77f",
  "ffffbfffff6ffaf7g18/3g23/bffff3g21/efffff0fbg12/7ff7ffffffff5ff0g19/b9g14/dfbffffff9ff",
  "ffbfffef7g36/7g34/7g35/7g23/1g11/bg17/7g17/7g17/bdg10/bg18/ag22/bg11/bg23/bbg28/bfffag",
  "17/bfffff9fbfffffffffag35/ag50/3g56/bfbg59/bg11/7g12/dffff7g17/3ffffffbg17/dffff7g126/",
  "effeg19/bg12/cg20/effffffffeg11/dg137/6ff6g32/6ff2g20/5g17/dffdg11/2f7g12/effag17/eg13",
  "/b6ff6g17/7f77g47/6ff6g26/efffff6ff6g197/bg14/eg47/ag23/affffffff0g29/0g20/9g17/dffdff",
  "eff7g20/affag17/eg14/cffdg17/bff9fffffefffffdfffffdffdg26/6fffff6ffbf3g12/7ff7ffbg29/b",
  "g23/effff3g105/7f7g108/"]

/-- Packed bitset 17 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask17 : Nat := sunMask% [
  "g20/3ff3ff1g11/1fff6g11/cffffdg18/dfffff6fffff1ffff1df9fffcf9ff97ff7g14/6f76ff3f33ffbf",
  "bfffffbaffff7fffbfbffbffffff7f7fffbffbffff32fb7g20/eg26/6ffffb7ff3ffcfaaffff9bffffe6f7",
  "ffdfff5ffff77f9fffdff9fffffeff5f9fffffffff5ff9fbffefffcfcfff2ffef7g12/af3ef3ff3bffbf3b",
  "fffffeff6f7ef7ffbffb2ffaf73f3ffffffffbfffbf3g12/3ffbf3ffffffafbff3g20/76f7bf8affff1bff",
  "ff0bg14/3ffff53f0fffff9bffff22f35fffff1ff3g10/dfff9f33f5fff7g16/3fffbfbg33/bf9fffff9ff",
  "fff77ffff3fff9ffdfffffdffffddg26/bffbffff8ag10/9bg14/effefd9f9fffdfdffdffaaffffffffcff",
  "eff9f9ffb9f8fff8ffbf9g21/7ffffffffbffffffff7fffff7ffffffffbg11/bg20/7fffffdfdfffdffbff",
  "7fdbg19/bbffffb3ffbfbffffff3ffffffffbfbffffff3ffbfbfffffbbfffff7g26/bffbff3ff3f7g15/ef",
  "f3f73ffaffaffff73ff6f66f7bfffff2ffaf7g18/7f7ffffffeg14/bf7ff36ff2g17/6ff7ff0g11/2ff6ff",
  "6ffffffff5ff0fd7fafffff9ff9ffaffbdf9g11/9ffbffffffcfc3fbag17/affeffaf8cffdfcg15/af8dff",
  "ffffffdfdfffffdffdffbfffdfdfffffffffbfbfffffffff9f9ffd2ffff7g17/36fffff8g22/b8ffffdg11",
  "/9fffff7ffffff6g10/bffffffeffffbeg17/ag13/efffffefffefeffffffffbefffffbg16/bg17/bbfeff",
  "ffffffbfffag23/8fffffafffffafffffefffffdfffffffdg15/bg11/ag11/efffffbfdg18/3f3ffbg30/1",
  "ff9f5ffffffdfddfdffbbfbg12/5ffff5bfbfffffffffeg17/bf3ff7bf1fff8ffefffff3ffeffeffffbcff",
  "8ff0f79fffffbfbbfbfffff3ffffff9ff5g14/df77f7g126/effeffeffaffcfdeffffdbffef7ef7ffcffbc",
  "g25/5fffcff9ffffffffdfeg27/6f76ff3f30ffdf5g11/67ffafbfffffffff1fffff9f99ffffffff7f7fff",
  "fff9ff3f1fffffffff8f2bff6ffbf7g12/6ffeffffffffbffffffff2g11/cfb2ff2f79g17/5fffff4ff2ff",
  "ffffffdffcff9ff3ff6ffaf7g12/6f3afb7f37ffefefffff23ffefefffffaefb6ff6g16/27f77f3fff6ff6",
  "fffffbg10/bfff7ff7g14/6f76ffff4effff7fffffdfffefeeffefdeff4ff6ff5fcfffdfdfffffffffdg11",
  "/7fffffffefffcfcg129/effeffffffffefeefffffbffefefffffffffeffag29/9g14/efabg20/af3af7ff",
  "10ff8fbfffff13fffff7f7ff9dfffff0f59fffff9f9fffff3ff7df9g15/9fdcff8f17f5eg17/ag35/8g23/",
  "dfffffafffff9g11/9ffffffffbg14/af73ff2fdbffafffffff5fff6ff7f7afdfffeffffdbf5fffffdbfbf",
  "fffff7fdffffff7g10/dfffef57f37g20/2f3ffffffffbbffffa2ff7ff7f7ffaeffeffaff7fag11/aaf7g2",
  "7/7f7g108/"]

/-- Packed bitset 18 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask18 : Nat := sunMask% [
  "g23/7g35/dg30/bffff5dg29/7g47/bg74/ag25/7fffffffff9fffffeg17/9g19/7g21/bg14/eg14/af7g7",
  "1/7fffeg31/5g15/ef7g54/bg50/7g17/dg32/bffffffffag29/efdffffffdg23/9fffff9g106/dg39/7g4",
  "7/7g143/2g23/0g29/0g68/bfffffaffcg23/dg19/dg59/77g34/dg17/7g48/bg23/eg53/bg137/3g38/bf",
  "5fffffffffdfdg18/5ffffdg36/bg17/effffffffdfffff9g242/eg11/dg35/bff8g38/dff9g17/bffbg20",
  "/bg47/dg35/affffffffdffcg119/7g14/7g23/eg14/7ffffffffdg23/7g167/eg44/bg38/bffffffff0g2",
  "9/0g68/bg65/ag50/bg14/eg26/bg254/"]

/-- Packed bitset 19 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask19 : Nat := sunMask% [
  "g23/3g18/eg16/dg24/efffffdffff9dg10/dg18/6fffff3g52/b7g56/3fffffafffffbfffff6f7g11/7g1",
  "5/eg17/9fbg30/affefbfffbfffffbfffffeg17/ag49/bg23/7bg34/5g17/75fffffbg22/5fff7g20/bg59",
  "/bg14/dg26/bffbfffffag29/efdg15/bg11/eff9fffffdffffffffbf9g39/7fffff7g49/dfffdfffff7g2",
  "9/3g11/3g17/bg17/7g29/bg23/eg11/efffffbg17/ag49/bg27/0g17/7g11/0g19/bdg16/bg11/bg24/ef",
  "feg20/effdg79/3eg34/dg17/7g29/bg18/ag23/eg34/bg17/bg11/bg126/3ffffbg33/9f5g30/dffffdg3",
  "5/7bg17/effffffffdfffff9f7g17/3ffffffbg22/7g126/effefffffafffffefffffbfffffef7g36/eg11",
  "/dg29/effffffffcg20/eg62/bg14/effeg29/cfffff6g20/dffffffffaffffffffdffcg119/7g14/6ffeg",
  "23/eg11/6g176/effeg17/bffeg62/bg20/affffffff0g17/7g11/0g20/dg26/7g20/ag59/dfffffeg47/6",
  "g17/6ff7f7eg10/dg18/7g28/3g51/efffffeg47/7f7g108/"]

/-- Packed bitset 20 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask20 : Nat := sunMask% [
  "g23/7g66/bg20/7g14/effeffbg23/bg17/bffffffff7g23/eg35/3g19/7g11/7fffffffff9g23/9g14/6f",
  "fef7g21/bfffffbffffffff6ffef7ffffff2ffaf7g42/affff7g21/efffffeg50/dg23/dg29/bg50/7g50/",
  "bffbfffffag26/effefdffffffdffffdg12/efffff9fffffdfffff9ffffdg45/7ffffffffbg38/dfffffff",
  "fbff7g29/7g47/7g140/6ff2g17/6ff7ff0g14/7ff7ffffffff5ff0g13/dffffffdg23/cff3ffeg47/eg29",
  "/dg29/3ffff7g17/77g34/dg11/dfffff7g30/eg17/ag23/eg68/ag23/cfffffbg11/eg13/dg15/bg23/ef",
  "ffffbfdg18/3g38/bf5ffffffdffdfdfffbg14/dffffdg12/eg17/bfffffbg17/eg11/cg29/bg17/dg131/",
  "effeg23/ef7ffffffcg29/eg11/dg29/efffffbff8g20/ag20/9g20/bg11/bffbffeffbg14/6ffeg32/2ff",
  "6g20/5g17/dffcffbff3ff6ffaf7g12/effag32/6ff6g17/7f77fffffeffffffffbg32/6ff6fffffeg17/e",
  "ffefffff6ff6g176/effeg11/effffffffeg11/effag44/effbg20/affffffff0g29/0ffffffff9g11/dg1",
  "7/dffcffaff7g20/ag35/cg23/dfffffafffff9g11/9g23/effffffffbg14/6ff7f7afffffeg14/bffffff",
  "ff7g23/effff77g104/7f7g108/"]

/-- Packed bitset 21 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask21 : Nat := sunMask% [
  "g108/7g17/7g107/7g13/eg11/efffffdg11/bfffdff9g20/dffbg14/7ffff7g36/eg16/7bg74/eg56/dg4",
  "3/bfffbfbg33/bfbg12/7g11/dfffffdffffdg27/bfffffffaag32/bfbfffdg23/9fffffdfag102/dg41/7",
  "g29/7g17/7g140/6ff2g20/7ff0g17/eg11/0g10/9g23/dg39/efceffffdg17/dg57/3g22/77g34/dg17/7",
  "g48/bg215/3f3g36/bf5ffffffdfddg38/eg17/bf3fffbf3g30/dffbg23/dffdg152/eg17/effeg38/dg49",
  "/b8ffffdg35/99g17/dg20/7ffbf7g12/7g38/eg29/6ffffffffdffcg134/7f7fffff4effff7g11/eeg11/",
  "6g10/dg29/eg149/eeffffffffeg14/ag29/9g38/bf7fffff50g22/dffffff0ffbfffff9fdg57/bg65/aff",
  "fffbg37/7ffffffbg32/bf7ffffffbg38/7g22/7ffffffffbbg28/ag12/bg140/"]

/-- Packed bitset 22 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask22 : Nat := sunMask% [
  "11f0df99f1df16f0ff00f0df42f1ff11f5dfaefbff36f2fffff2fff9f5df24f8dffff2ff0ff0df6af3ff6c",
  "f1ff88fcdf73fbff9ffcdf40f0c0bbf3f3ffffff31f1df40f0e08ff8c827faf204f0c400f0c0f9f1d3e0f8",
  "c1fff6e7ffffff2af3ef2ef1e088fccf11f9f100f6e000f0cf88f0c304f4d621f0cf40f0e200f8ca26f2f2",
  "04f8c720f0c2f9f1d320f8f3fff3ff00f0e2faf3ef2cf1ea88fcef11f9d300f5c2f4f2c0fdf0c004f0d404",
  "f0cfc4f0e084f0d066f6f204f4c484f1d8fdf1d335ffd1fff2e304f0c02ef3efacf9e8g12/8cfdc803f0cf",
  "ccf4ef2ff2ff00f4cf4cf0ef00f0df26f2ff04f0fffffffff9f1dff0f8cffff2ef00f4cf2af3ef3df1ffff",
  "ffff11ffdf08f4cf00f0e18af0e004fff450f0eff0f8e088ffe8a6f2f2f4ffe402f0e0ffffff20fae1fff3",
  "f3ffffffaaf3ef2cf1e0f8fcef11fff122f6e2ffffffabf2e20cf0d519f1fffff1f148f0c0ffffff0ff0c4",
  "08f0c0fdf5d728f8c5fff2e308f4c0aaf3ef2cf1e099ffdf19fbd1fffffff0f2c0f8f0c0f5f0d4f8f8cff1",
  "fff9f4f0c0f6f2f2f4f0f4f0f0d0f9f1d3f2f8c1fff2e3f0f0e4fafbeffcf1e0f8fccff3fbf3f0f5c0ffff",
  "fffaf3e22efff622f7fff3f3f3fffffff6f3f23ff3f726f3effff7f722fbeffff3e322f3e62efbef2ef3e2",
  "aaffef33fbf32affefffffffbafaeaaefafeaafaefeaffefeefeefbefafabffbffaffaeafffbfbaaffebff",
  "faebffffffaafbffaffbfag12/abfeeeffffffccf4fcf4f4fc45f4eff5f5ff44f4fcffffff44f5ec55f5fd",
  "fdf5ff64fceffff6ef44ffec6ef7ef6ff5efeefeff55fdfd54ffefffffc48ff8c4ffffff80f9cf62f2e600",
  "f0c627f2f60ff0c6fffffff9f5dg10/2ef21f4c42ef3ef2cf1e48afccf15f9d500ffc460f4c1aaf6e724f5",
  "d564f4cfe8f5e160f4c3ffffff2ff6e7fffffff9f5d320ffc1fff6e328fce52af7ef2cf5e1a8fccf71ffd3",
  "24fcc1ffffffe8f0c1ffffff23f0cff2f0e9f0f0c3f6f2f325f0d520f0c3fbf3ff75fdd5fff6f330f4c12a",
  "f3efacf9e9ffffff31f9df28f4c300f4dffcf1d106f0d540f1df46f1f000f1d026f2f604f4f4fffffff9f1",
  "fb20f8d3fff3f310f8f42af3ff2ef1f0cffcdfffffff11f5ffffffffaeffe226fff626f3ffffffff26fff2",
  "26fff2f7f3ff26f3e6fff3f326fbf3fffbf326f3e22ff3ef2ef7faeeffef37fff32ef7e254f4c4dff0c0f4",
  "ffd444f0cf45f0e0fcf1c066fff644f0c544f8c0ffffff6ff8c1ffffffccf8c86ef7effcf1e0ffffff57ff",
  "d14ff4e4g108/aafaeaffffff66feff22f2ef62f2f222f2e626fff2f6f2e6f2ffeafbfbfb22faf3fff7e7a",
  "afaeb2af3ef2ef3e2aaffef73fff3g114/13f1f59bf1f51ff1f513f1ff57f1f557f5f5fffffff7f3f513f3",
  "f5fbf3f7f3f9f5fff3f713ffff3ff3ffffffffdfffff13f9f5ffffff40f4d1ffffff54f0d544f1dfffffff",
  "60f4d1ffffffccf8dd50f0d1ffffff66fef7fffaf348f1d16af3fffcf1f1c8fcdf7fffff40f4d100f4c0c8",
  "f4c18cfefc00f4cff8fcec00f4e027f6f2ffffff00f4c0f9f5d3fffffffff6e302f4d0aaffefffffffaafe",
  "ff51fdf3fffffff1f0c4f8f0c4fcf8d4f0f4cff0f8f4f0f3c4f6f2f6f4f0c4f0f2c4fff5d7f8f8fdfff2ef",
  "f8fccdfaf7effdf5e5f8fccffffdd5f9fcecffffffe8f4c024f0d4ffffffe8f8e828f0d426f2f224f0c660",
  "f1c0ffffd321f8c1ffffe338f0c12af3eg13/33f9d1a8fcc882f0c68af4cccff0d48affcfcaf1f4c6f0c4a",
  "6f2f687f0c6fffffffbf1d7e6fcc5fff2e782f0ccaffbefffffff8ffccf97f9dda2f5f60fffc28affc906f",
  "fd440ffcfc8ffe800ffc036fff204ffc400ffd0fdffd720ffc1ffffeb88ffc02fffef2cffe088ffff19ffd",
  "101ffcf22f2e2aef3ea26fafe22f2ef62ffef22f6e226faf626f2f677fff7fff7f7aafaebffffe3f2fee3a",
  "afbeg13/37fbf322f6e2ffffffeaf2f366fafffafeeffffffffbfffbffffff66f2f662f2e2fbf3f362faf3",
  "fff2e377f3f3fffbef6ffbe2eafeeff3fff3ffffff04f2d0aff2d00cfad414f3df44f2f034f3d027f2f69c",
  "fadc0ff2d0fdf3f3e4fed1ffffff04f2f02ef3ff2ef3f0fcfedfffffff04f7d2"]

/-- Packed bitset 23 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask23 : Nat := sunMask% [
  "f0df99f1df04f0df00f0df40f1ff11f1dfaefbff26f2fffff2fff9f1df20f8dffff2ff0ff0df2af3ff2cf1",
  "ff88fcdf33fbff8ffcdf00f0c0bbf3f3ffffff11f1df40f0e08ff8c826f2f204f0c400f0c0f9f1d320f8c1",
  "fff6e7ffffff2af3ef2cf1e088fccf11f9f100f4c000f0cf88f0c304f0d600f0cf40f0e200f0c226f2f204",
  "f0c700f0c2f9f1d320f8f3fff3ff00f0c2faf3ef2cf1e288fccf11f9d300f5c2f4f0c0fcf0c004f0d404f0",
  "cf44f0e004f0d026f2f204f0c404f1d0fdf1d335ffd1fff2e304f0c02ef3efacf9e8g12/8cfdc800f0cfcc",
  "f4cf2ff2ff00f0cf40f0ef00f0df26f2ff04f0fffffffff9f1dff0f8cffff2ef00f0cf2af3ef3df1ffffff",
  "ff11ffdf00f4cf00f0e188f0e004fff400f0eff0f0e088ffe826f2f2f4ffe400f0e0ffffff20f8e1fff3f3",
  "ffffff2af3ef2cf1e0f8fcef11fff122f6e2ffffffaaf2e20cf0d519f1fffff1f108f0c0ffffff0ff0c408",
  "f0c0fdf5d728f8c1fff2e308f0c02af3ef2cf1e099fddf19f9d1fffffff0f0c0f8f0c0f4f0d4f8f8cff1ff",
  "f1f0f0c0f6f2f2f4f0f4f0f0d0f9f1d3f0f8c1fff2e3f0f0c0faf3effcf1e0f8fccff3fbf3f0f5c0ffffff",
  "faf3e226fff622f3ff73f3f3fffffff6f3f237f3f722f3effff7f722fbe3fff3e322f3e22af3ef2ef3e2aa",
  "ffef33fbf322f7efffffffaafaeaaefafeaafaefeaffefeefeefaefafabffbffaffaeafffbfbaaffebfffa",
  "ebffffffaafbffaefbfag12/aafeeaffffffccf4fcf4f4fc44f4eff5f5fd44f4fcffffff44f5ec55f5fdfd",
  "f5ff64fceffff6ef44ffec6ef7ef6ff5efeefeff55fdfd44ffefffffc48ff0c4ffffff00f1cf62f2e600f0",
  "c426f2f60ff0c4fffffff9f1dg10/2e700f0c42af3ef2cf1e488fccf11f9d500ffc420f4c1aaf6e324f5d5",
  "64f4cf60f5e120f4c1ffffff2ff6e7fffffff9f5d320ffc1fff6e320f4c12af7ef2cf5e1a8fccf31ffd120",
  "f4c1ffffffa8f0c1ffffff20f0cff0f0e1f0f0c1f6f2f324f0d520f0c1fbf3ff75fdd5fff2f320f0c12af3",
  "efacf9e9ffffff31f9df20f4c100f0dff8f1d104f0d500f1df40f1f000f1d026f2f204f0f4fffffff9f1f3",
  "20f8d1fff3f300f0f02af3ff2cf1f0cffcdfffffff11f5dfffffffaeffe226fff626f3ffffffff26fff226",
  "f3f2f7f3ff26f3e2fff3f326fbf3fff3f326f3e22ef3ef2ef3f2aeffef37fbf326f7e244f4c4cff0c0f4ff",
  "d444f0cf44f0e0f4f1c066fff244f0c544f0c0ffffff6ff8c1ffffffccf8c86ef7effcf1e0ffffff55ffd1",
  "4ff4c4g108/aafaeaffffff26f2ff22f2ef62f2f222f2e226fff2f6f2e6f2ffe2fbfbfb22faf3fff7e7aaf",
  "aeb2af3ef2ef3e2aaffef33fbf3g114/13f1f59bf1f51ff1f513f1ff53f1f557f5f5fffffff7f1f513f1f5",
  "fbf1f7f3f9f5fff3f713ffff3ff3ffffffffdffdff13f9f5ffffff40f0d1ffffff44f0d540f1dfffffff40",
  "f0d1ffffffccf8dd40f0d1ffffff66fef7fff2f340f1d16af3fffcf1f1c8fcdf7ffbff40f4d100f4c088f4",
  "c18cfcdc00f4cff8fce800f4c026f6f2ffffff00f4c0f9f5d3fffffffff6e300f4d0aaffefffffffaafeff",
  "11fdf1fffffff0f0c4f8f0c4f4f0d4f0f0cff0f0f4f0f1c4f6f2f6f4f0c4f0f0c4fdf5d7f8f8fdfff2eff8",
  "f8cdfaf3effcf1e5f8fccffffdd5f9fcccffffffa8f0c024f0d4ffffffe8f8e820f0d026f2f224f0c420f1",
  "c0ffffd320f8c1ffffe320f0c12af3eg13/31f9d1a8fcc882f0c48af0c48ff0d48affcfc2f1f482f0c4a6f",
  "2f686f0c4fffffffbf1d7e6fcc5fff2e782f0c4affbefffffff8ffccf93f9d582f5f40fffc088ffc104ffd",
  "400ffcfc8ffe800ffc026fff204ffc400ffd0fdffd720ffc1ffffeb00ffc02fffef2cffe088ffff11ffd10",
  "1ffcf22f2e2aaf3e226f2f622f2ef62ffef22f2e226f2f226f2f677fff7fff7f7aafaebffffe3f2f2e3aaf",
  "beg13/33fbf322f6e2ffffffeaf2f366f2fffafaeffffffffbfffbffffff66f2f662f2e2fbf3f362faf3ff",
  "f2e373f3f3fff3ef6ff3e2eafeeff3fbf3ffffff04f2d08ff2d004f2d404f3df44f2f004f3d026f2f28cfa",
  "dc0ff2d0fdf3d324fad1ffffff04f2f02ef3ff2cf3f0fcfedfffffff04f7d0"]

/-- Packed bitset 24 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask24 : Nat := sunMask% [
  "g10/dg47/dg161/cg12/eg28/e7ffffeeffffd7fffff7g11/6g23/7g10/edffffcf1ffbddffffffdffffdf",
  "ffffffffefeffffff8ffffcfffbdfbfffddffffff2ffffeg24/ag152/2g23/ag24/eg16/6g14/affeg32/8",
  "ffee8ffffdfbffbdfffffffbffffbffffffbfffffdfffffbffbfbg10/effff3e6fffff4g21/6f3fffef7g1",
  "1/bfffef5fffffffffafeg10/eg10/bf3g15/3ff3g26/7ff7fffffag23/2g17/ag11/2g11/bffbeafffafe",
  "g18/bffbfbffffffbffffbfffbfbaffffbg36/affeg17/6fefffffffff7g29/7ff6g11/effffeg12/effef",
  "fffffff7fffffffffedaffbc4g12/eff6f6g27/7dg13/2ffff6g12/9fffffdg16/daff7f73ff7d5fffffff",
  "ff7f5g12/6ffef7g10/d3efffdfffffffeg11/bfffffag10/32ffff9ffffffeffbfbg15/eg11/effeffeff",
  "fffeebg23/bg18/bffbffbfffffffffdfffffd9g12/effffcffffff3ff2fe6ffefeg11/bg12/7ffffeffff",
  "ffbfffffeffeg24/eeg24/bffffaffffffefffeefff7f73ffbf3ffffffaffbfag12/efffffbffff7g17/2f",
  "ffffeffffff5g16/eeffeg14/6ffaf3fffffffffafag23/34ffef7g123/effffffff7ff6f7ffffff7fffff",
  "fffef6g11/bg28/eg12/7g119/d9ff7f55ff7f5ffffff5ff7f5g18/9ffffdfff3f7fffff5g102/7ffff7ff",
  "fffffff3f3g27/7f3ffffcdcfffefcffefcg11/cffffff7ff7f6ffffffcfffecfff7d7g30/effefffffff7",
  "g120/eff7f0eff6f4ffffffeffeffffffffbffbf3effff6fffff9g42/bffff1affefbffffff8g20/7g14/e",
  "ffeg11/3g17/2g14/cffffffffbffaff7ffffffff8fffffag23/3fffffeg29/ag23/9fffff3g44/bffffff",
  "f7fffffffff7fffffbg13/7g29/7g12/7g29/effefeeffeffffffff6ffef7ffffff7ff7f7g10/efeffeeff",
  "ffff7g12/affff40g23/7ffff6fffffe9ffffcfffff3fffff5ffffff2ffff2g24/0ffff7"]

/-- Packed bitset 25 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask25 : Nat := sunMask% [
  "g233/eg29/7g29/eg23/7g11/dffffff9ffffdg23/effffffeffffeffffffbg11/affffeg371/5g23/3fff",
  "ff7g53/3g48/7fffffbg23/3g52/eg23/bffffffbg11/ag107/7g11/effffeg35/dg18/effff6g42/2ffff",
  "6g35/dg23/5g12/effff7g24/eg28/3fffff9g42/eg107/7g29/7g11/bg64/bg18/bg11/bffffbg18/bfff",
  "f7g47/eeg34/eg29/7g132/7ffff7g17/7g53/7g126/dg11/5g143/7g64/dg11/dg11/7g59/7g126/effff",
  "4g24/effff7g48/bffff1fffffbg90/dg29/ag59/ag112/7g29/7g12/7g35/eg11/6g11/7ffff7g23/7g11",
  "4/"]

/-- Packed bitset 26 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask26 : Nat := sunMask% [
  "g220/eg12/eg28/efffffefffffdffffff7g11/6g23/7g11/dg11/dffffffdffffdg11/effffffdffffcg1",
  "8/bffffeg226/eg131/eg12/5g70/eg12/7g48/7g29/3g17/bg34/eg18/bffffbg23/bg144/7g34/6g47/6",
  "g59/5g71/7g150/3ffffe7g29/7ffffeg66/bffffag10/eg12/bffffffbffffag18/bg35/7g16/eg35/eg2",
  "4/5ffff7g132/7g11/7g64/7g131/5ffffff5ffff5g18/dffffdg11/5g107/7g41/7g17/cg11/cg22/edff",
  "ffdg42/7g131/4g78/bffff1fffffbg90/dg53/3g35/bg29/7g82/7g29/7g65/7ffffff7ffff7g10/eg12/",
  "7g42/7ffff6ffffffdffffcg11/5ffffff3ffff3g24/5ffff7"]

/-- Packed bitset 27 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask27 : Nat := sunMask% [
  "g263/7g10/d7fffff7g35/7g10/edg11/dg11/dg11/eg394/eg12/4g29/7g40/eg12/7g48/7g47/bg11/7g",
  "22/eg23/bg23/bg59/eg227/7g12/7ffff7g10/dg43/7g101/bg15/dg31/7ffffe7ffffeg101/ag17/7fff",
  "ffbg66/5g16/eg23/3g35/35ffff7g132/7ffff7ffffff7g10/6g11/bg41/7g131/5ffffff7ffff7g35/5g",
  "154/ddg11/cg11/cg11/7g16/d7g41/7g131/4g29/7g48/bffff1g96/dg53/7g59/bfffff7g52/7g59/7g4",
  "7/eg17/7g35/7g42/7ffff6fffffeg11/3fffff5g36/5ffff7"]

/-- Packed bitset 28 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask28 : Nat := sunMask% [
  "g233/eg29/7g11/7g17/eg23/7g18/3g26/efeg11/efffbg14/2ffffeg24/eg152/3g23/bg169/5g29/7g5",
  "3/7g45/7ff7fffffbg23/3g50/ag23/bfbffffffbffffffffbfbg42/effeg17/6fefffffffff7g29/7g14/",
  "effffeg12/effeg19/dg66/2ffff6g35/dg21/7f5g12/effef7g11/bg12/eg11/bfffffag10/3effff9g77",
  "/bg18/bg35/effffcffffff7ffafe6ffffeg11/bg12/7ffffeffffffbfffffeffeg55/ag11/efffff7fffb",
  "ffffffffaffbfag12/efffffbffff7g23/effffff5g16/eeffeg29/afag24/cffef7g123/effffffff7ff7",
  "f7ffffff7ffffffffef6g53/7g126/5ff7ffffffff5ff7g29/3g125/3f7g29/bg12/cffefdg11/cffffff7",
  "ff7f6ffffffeg10/7g30/eg10/7g126/eff6f4g24/effff6g48/bffff1effefbg27/7g14/effeg11/7g17/",
  "2g26/eff7g38/7g35/ag82/7g15/bg13/7g29/7g45/efeeffeg11/eg37/7g114/"]

/-- Packed bitset 29 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask29 : Nat := sunMask% [
  "g106/dg113/eg11/deffffdg18/6ffffe7g10/d7fffff7g16/eg18/7ffffd7ffffecg16/dfdffffcg11/eg",
  "16/dg23/eg19/dg195/efffffeg65/eg12/7fffff5g16/eg29/eeg10/d4ffffdg24/eg10/d7g28/eg12/7f",
  "fffd5g42/7g35/bfffefbfffefbfffffbfffff7g22/eg23/ag23/bg18/bg40/eg84/7g34/6g11/6g65/5g2",
  "9/7g12/7ffff7g30/bg23/7g27/dg42/5g22/efffffffbfffffffffd7ffffdg17/dg13/bffffe7ffffeg11",
  "/bg84/bffffag17/7g18/bfffff7g17/7g29/5ffff5g11/eg23/7g35/75ffff5g132/7ffff7ffffff7ffff",
  "6fffff6g11/bfffffbg16/ef7g16/3g131/5ffffff5ffff7g35/5g58/ddg47/7g36/7ffff7ffffccg11/cg",
  "11/eg11/3g16/d3g41/3g10/eeg23/7g11/eg17/7g22/efffffeg12/7g23/4g29/7g17/7g30/bffff1g10/",
  "dg17/dg41/dg13/bg17/bfffdg31/dg11/3g41/bfffffbfffff9fffff3fffff7g41/3fffff7ffff6g30/bg",
  "23/7ffff7g59/3fffff3g16/ef7fffeg12/3g10/dcg10/d5g29/eg11/3ffffd5g12/bfffff7fffffffffdf",
  "ffffff5ffff7"]

/-- Packed bitset 30 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask30 : Nat := sunMask% [
  "g220/eg12/eg28/eg11/dg53/edg18/dg16/eg394/eg12/4g83/7g48/7g47/bfffffbg28/eg23/ag23/bg1",
  "79/eg330/bffffe7g101/bffffag90/7g16/eg59/7g138/7g11/7ffff6g59/7g131/5ffffff5g40/5g107/",
  "7g46/ddg11/cg11/eg28/dg42/3g131/4g47/7g30/bffff1g150/3g59/3g47/3fffff7g130/3g35/3g71/5",
  "g42/"]

/-- Packed bitset 31 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask31 : Nat := sunMask% [
  "g233/eg94/edg23/eg11/eg394/eg12/4g83/7g48/7g41/bfffffbfffffbfffff7g22/eg23/ag83/eg84/7",
  "g112/dg29/7g72/7g149/bfffff7g106/eg90/7ffff7g11/eg23/7g35/75g137/7g11/7ffff6g191/5ffff",
  "ff5ffff7g35/dg155/dg11/cg11/eg71/3g47/eg83/4g47/7g30/bffff1g138/dg11/bg59/3fffff7g41/3",
  "fffff7g59/7g106/3g10/ddg58/d5g28/dfffffff5fffff"]

/-- Packed bitset 32 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask32 : Nat := sunMask% [
  "g233/eg47/7g46/edg35/eg40/eg287/eg18/5g16/eg29/eg12/4ffffdg78/7ffffdg79/bfffefbfffffbf",
  "ffffbfffff7g22/eg23/ag42/bg40/eg131/6g65/dg78/bg23/7g27/dg42/5g30/bg47/bg112/eg36/bfff",
  "ff7g47/7ffff7g11/eg23/7g35/75ffffdg132/7ffff7ffffff7ffff6g40/ef7g148/5ffffff7ffff7g35/",
  "dg58/dg95/edg11/cg11/eg71/3g47/eg83/4g47/7g30/bffff1g10/dg59/dg35/dg31/dg53/bg11/9ffff",
  "f3fffff7g41/3g65/7g87/eg29/dg11/d5g46/d5g28/dfffffff5fffff"]

/-- Packed bitset 33 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask33 : Nat := sunMask% [
  "g106/dg125/dg30/7g10/dffffff7g35/7ffffd7ffffecg18/dffffdg11/eg394/eeg10/d4g29/eg10/dg4",
  "2/7g48/7g47/bfffffbfffff7g22/eg23/ag83/eg300/7g101/bg10/7ffffdg31/bfffff7g106/eg60/7g2",
  "9/5g16/eg23/7g35/75ffff7g132/7ffff7ffffff7ffff6fffff6g53/7g131/5ffffff7ffff7g35/5g144/",
  "7fffffffffecg11/cg11/eg28/dg42/3g131/4g29/7g17/7g30/bffff1g10/dg59/dg31/bfffdg43/bg59/",
  "3fffff7g41/3fffff7ffff7g59/7g88/eg12/3g53/eg17/5g36/5ffff7"]

/-- Packed bitset 34 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask34 : Nat := sunMask% [
  "ddffdfdffffff7g10/dg11/bg18/dffdff5g17/bg17/7ffffdfffdffffffeg13/dffdf5ffffdffffff77ff",
  "fff7fffed5g34/7g11/75fffd55fffddfffff9ffffbg12/5g11/7ffffbbfffff7g10/bg24/7g11/3ffffb5",
  "fffffffffecffffecg10/cfdfffecffffff7ffffeffffec9ffffeg16/efffffffbfffeg25/dfffdfddg11/",
  "bffdf5g11/37ffff95g11/bg29/dg10/37ffdf5fffdg12/df7g15/dfffffff7fffbfffffff3g41/bfffffb",
  "fff9f7g11/bffeffffffff9g26/eff9fffffdfffffffffdffffeffffffffbffeffdg26/cefdffecfffffef",
  "fffcg18/ef5fffcf7ffffffffdg11/eg20/dg11/5ffdg11/eag30/bg35/bfffffffffefbfffffbffffb7g1",
  "2/bffebg16/efffffffbffffbg28/ebfffffffbg45/eg29/eg71/cg29/efffffefffffff9g35/bg15/dfff",
  "ffffbg11/7g35/bg22/bbffff7fffffbbfffffbffff77g15/bfffffff7ffdffffffdfffffff7fffff5fffd",
  "bffffbfffffff5fffdfffffbg13/dg10/b7g14/dffffffff7fffffbffdg13/bfffffd7g17/7g28/dfffdff",
  "fffff57g10/bffffbf7fffef7g17/7fffeffffff77fffefffffff7fffffffffbffffffbfffef7g17/7g16/",
  "eg10/df5ffffcffffff7ffffedffffdfffffeg11/dg36/5ffffdg132/7g11/37fffaf7fffef3fffffbfffb",
  "f7ffffffffeffffffffbffef7fffffbbfffff3fffbg120/dffffdg12/7g22/d57g11/7fffdg61/5g23/dff",
  "ff55g11/7g23/dffffddffdfffffff5dffdfddffecfbffeffffffeg10/eeffffff3ffffbffffff13ffffff",
  "ffdbg10/ebffffffbbffefffffffbbffff7ffffbg11/efffffcg10/dffffffcg11/efffffcg10/dg35/dff",
  "fffdg18/cf7fffeg11/cg12/b5fffef1fffafffffbf7fffffffffbffffffbbg16/b3fff9g10/cefbffeeg1",
  "0/cfdffffcfffffff7fffeb7ffeeg10/dff7ffddg16/efffffff9fffdfb7ffdff7ffffdfffff9bffe9ffff",
  "fff1ffdfdfffedg13/dffed3ffffffdfffff7ffffffffebffffffbfffeffdffef9bffff39ffdb55ffdffff",
  "fefbfffeffffffef3ffeg13/3fffffb7fffe77g20/ebfffffffbffeg13/37fffbf7g11/bfffbf7fffffbg3",
  "5/bfffbf7ffffffffebg10/effffffffbfffff3g10/dfffdefffff9fffffeffffff7ffffcg12/9ffffc9ff",
  "ffefffffbffffddg18/7fffffffffdfffffff5fffff"]

/-- Packed bitset 35 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask35 : Nat := sunMask% [
  "fdffdg50/dfffff5g44/dg25/5g18/7g53/dffff55g116/ecg16/cfdffffdg11/eg187/7g23/7g65/7g23/",
  "bg26/effffffffdfffffffffdg46/ceg11/effffcg20/dfffcg10/dg32/dg11/dffdg43/bg47/bfffffbff",
  "fff7g46/bg83/eg29/eg107/efffffffbg35/bg35/7g110/dg42/dg30/bg15/dg17/dg13/bfffffdg47/dg",
  "36/7g21/eg42/7g17/7g29/5ffffdg11/eg60/5ffffdg132/7g11/77fffef7fffefffffffbfffbg24/7fff",
  "fffbg148/7g40/dg61/7g41/7g40/5dffdffdffecg11/eg11/eg11/bg16/dbg31/bfffffffffbg11/eg35/",
  "eg79/7fffeg24/bdfffeg48/bbfff9g10/dg17/dg14/7g23/7ffdg25/dfffffbfffdff7g23/7g23/dg11/d",
  "fffff7g28/bbffffb9ffff75g23/3ffeg13/3fffffb7fffeg55/7g17/7fffffbg35/bfffbg31/bfffffbg3",
  "4/7g17/bffffeg11/bfffffdg18/7g17/5fffff"]

/-- Packed bitset 36 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask36 : Nat := sunMask% [
  "g55/dg41/7g34/5g71/75ffff55g28/dg11/7g47/7g11/7fffff5g10/cg23/dg11/eg187/7g23/7g53/bg1",
  "1/7g59/dg23/bfffffdg27/eg11/eg29/cg43/dg11/5g82/bg11/bfffffbfffff7g46/bg83/eg29/eg101/",
  "efffffefffffff9g35/bg15/dg19/7g35/bg22/bg12/bfffffbffff77g23/7g45/dg19/dg10/b7g46/bfff",
  "ffdg47/dg36/7g17/7fffeg36/bfffff7g17/7g245/7g11/37fffefffffefffffffbfffbg19/bffff7ffff",
  "fbbg148/7g22/dg17/dg61/7g82/ddfffffdfffcg11/eg11/eg11/bg17/bg19/bg11/bfffffffffbg11/eg",
  "35/eg162/b3g47/7g65/7g23/7ffffdg30/dg22/bg11/9bffff39ffff75g23/7g16/3g10/eg31/bg23/7g1",
  "7/7g41/bfffbg31/bfffff3g15/eg23/eg12/dffffeg54/5fffff"]

/-- Packed bitset 37 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask37 : Nat := sunMask% [
  "ddg22/dg11/bg18/dg46/dg24/dffffdg11/77g59/dffff57ffffdg23/5g76/bg11/cg23/cffffff7g71/d",
  "fffffddg16/5g11/bfffff9g12/bg40/bfffff5g18/7g15/dfffffff7fffbg59/df7g11/bg11/dg35/dg23",
  "/bg35/dfffdg35/dg43/dg11/5g15/ag30/bg35/bg11/bfffffbfffff7g12/bfffbg24/bffffbg37/bg45/",
  "eg131/eg121/bg22/bbg17/bg21/bg53/dg30/bg47/bfffffdg59/dg24/7g17/7fffeg36/bg23/7g245/7g",
  "11/77fffeg13/bg23/bg17/bg124/dffffdg12/7g22/dg17/dg61/5g82/ddffffddfffcfbfffffffffeg11",
  "/effffff3ffffbg36/bbg10/bg22/eg23/cg11/efffffdg138/bg17/bbg15/efffffeg17/cfffffff7fffe",
  "g23/dg37/7g11/bg11/5fffffffffdg17/dfffffffdg41/bfffbf5g21/ef7g16/7g66/7g15/bf7g83/bg10",
  "/dffffeg18/7ffffeg12/bg59/5fffff"]

/-- Packed bitset 38 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask38 : Nat := sunMask% [
  "ddg11/7g10/dg30/dg23/bg22/dg10/eg13/dffffdffffdg67/dfffd5dfffddg35/7fffffbfffff7g47/bf",
  "fffbg11/cg23/dffffff7ffffeffffffbg78/bg17/7g17/bg65/7g23/7g77/bg11/9g35/dg23/bg33/efdf",
  "ffcg29/efffffff7g53/5g15/ag30/bg35/bg11/bg11/7g12/bfffbg29/bg29/bfffffffbg45/eg101/eg4",
  "3/bg107/bg22/bbg10/bffffffbg21/bg17/dg18/bg16/dfffffbg24/bg53/dg47/dg11/5g11/bffffbfff",
  "ffff7g17/7fffeffffff77g21/bffffffbg23/7g245/7g11/77fffeg13/bg23/bg17/bg124/dffffdg12/7",
  "g40/dg61/dg70/dg11/ddfffffdfffcfbg21/effffff7ffffbffffff33g40/bg22/efffffdg29/eg108/bf",
  "fffff7g28/bg17/bbg47/7g65/7g11/bfff9fffffff5g35/dg15/bg25/9fffbf5g23/3g16/7fffffbfffff",
  "77g21/bfffffffbg16/bffffbf7g11/bfffbg59/bg25/bg34/7ffffcg12/bg22/dg36/5fffff"]

/-- Packed bitset 39 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask39 : Nat := sunMask% [
  "fdffdfddffdfdg11/cg11/efffffbg12/dffdffdg22/efffffcffffffbffff9fffdfffffeafbfbfbg12/41",
  "f8f1fffffffffafa75f9d541f8c2g43/df9f941fee0fdg11/5f5f7fffffff1f1fffffffff7f3fff5ffd7f5",
  "f5d7f9fff3f1f9f3fff3g23/dfff9f9dbf1f5ffffffc8fffccc2ffaf6fffffffff9f1ffffff6ffef6fffcc",
  "48ff9dafffff3g10/e3g30/afffeaffffcfdffeff3ff2ffffffffddfaffffffff77f3ff35f2fffffffffbf",
  "3fffdfacffff2eg25/bdffdf1ff6cfffffffdffdffd7g11/bfdfffffffff7f7fffffffff3f7fffffffffbf",
  "ffffff7g50/affag11/bg27/dfffffdfbfdfffaeg13/ag11/bbfbf9fffffffdffccfdfcccfdf4d4fffffff",
  "dg13/efefdf4f4fdffd6fdfddffffcf5fff6e7g16/effffceffffffffdf5d4fffffffffbfb3ffff7ffffff",
  "fff3f3fffffffff3f33ff3f73ffbg17/7f7g18/bfffffbffbfb3g11/bbfaebbffaffffffffebg13/bfbfff",
  "fffaffaeffffbfbfbffebfffffbg30/abfeefffffffddfdfdfff6fefffffff7f5g14/7df7fc55f5fffdf5f",
  "ff7feg20/effffffffeffffffff55g10/8ff9ccg24/7ff3f7fff0c7fffffff9ffdg10/beg19/8ffceffdfd",
  "ddfffffffdfffbabfeef75f5d7ffffffe9f5f3g12/6ff6f7fffffff9f5dbf3ffc7fff7f3g12/afffefafff",
  "eff9fffbadfecbfffffffff9d9g15/9f9fffffffffbfbbff9fdbff9dbfffffffffdfdfffffbg24/bff9fff",
  "ffdfffdffdfffffdf0ffff5ffffff4ff1feffffff6ff2f66df5f4g13/df9d7fff7g14/afffffcffcffffff",
  "ff1df5ffffffffafffea27fff6g23/af7ffff77fff6fffff7f7fbfbfffbfbg12/bfffffefffffbffffb2ff",
  "7e2ffffccffffeaffffd4ffffff5ffff9ffffff7ffff6g10/c7g10/e1g22/eg12/b4fffe4g123/efffffff",
  "f7ff3f3ffffff77fffaf7f6e6fffffffffbfbfffffffff7e7g150/9bfdfdfff5f5ffffff77f7f7g18/b3f7",
  "f7fbf7fffffff5fff7f7g18/dg65/77f2fffffffff7fefffffeg23/effffffffebfefffdfffcfdfffdddfe",
  "fdfffffffdfffcffffff77f7f6ffffff55fffffdf7f7fffffffff7f7g21/eg128/effccag12/eff8ffffff",
  "fff7fffaa5f8ceg10/dbf7faffffffebg24/bfffd9affeeaffffff8ffecfcff4dg10/1ffffffffe7f2ffaf",
  "f0cg10/5dff7fccfffffeg19/cffcefbff9dfa7f7ffffffcfabffcg25/77fffff5ffdf3fffdffdffdg11/e",
  "g17/efafffffb9ffdf75ffdfffffefaffbefaffffeffffff67g10/6fffff27f3f677fff7fff7f7fbfffbff",
  "ffe3g24/bffbfba3fff2g12/effeg29/efe67f6g11/ef7fff6e7g18/effeeg22/afe8ffafcffffff4ff2f2",
  "ffffff6ff2f6bffafe3ff2f6fff3f3fffef1g18/bffffffffeffffffff0ff7f6"]

/-- Packed bitset 40 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask40 : Nat := sunMask% [
  "g12/dg11/dg11/eg21/dg43/9g29/cffefdfffffffffefe7ffff7dg52/dfffff7g15/7f7fffffffff7g11/",
  "7fffffff7g11/7g52/efffffff7ffefeg21/efefffeeefffffefffffbg42/affffbffffeg19/dg11/7g27/",
  "dg31/bfffff9g44/7g80/effeg47/bg20/bg11/bffffbg23/5g27/7f7g57/7f5g39/7ff7fffffbg41/bg11",
  "/bg20/eg23/bfbffffffaffefffffbfbg42/affeg17/6fefffffffff7g14/7ff7g11/7fffffeg29/eg104/",
  "9g29/7ff7d7fffffffff7f7g15/6f7g10/dbffffdg19/bfffffag10/baffefbg53/bg42/bg23/6ffffdfff",
  "fffeffffeffffff6ffafe6ff7feg36/bfffffeffeffffffffbff7g43/ag11/efffff7fffbg26/efffffbff",
  "ffbg10/eg11/d6ffffff5g16/eg10/eg48/bcffff7g123/eg11/7f7g15/6f7g11/bg171/7f5ffffff7ff7f",
  "7g27/7g101/eg41/eg11/eg14/dffefdg11/cg11/effffffdffffffff7f7g33/eg164/efffeeg48/bffff9",
  "affefbg12/eff6g11/7g14/eff6g11/7g38/bfffffaff7ffffffeg31/7g21/dg29/efffffffbg15/efffff",
  "ffeg23/7fffff6ff7f6g54/affff7g15/eg29/efeeffeg11/eg26/effeg122/"]

/-- Packed bitset 41 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask41 : Nat := sunMask% [
  "ffffdfffffdg47/dg47/dfffffeg19/dffffdg17/7dg52/d5ffffdg17/7g29/7g11/7fffff7g34/dg11/ed",
  "ffffccbg16/dg11/effffee9ffffeg382/efffffeefffff6g23/efffff7fffffeffffdg29/eg17/d5g12/b",
  "g29/3g47/bg11/7g15/ebbg28/bffffffbg16/bg59/eg101/cg138/7g15/dfffffdg25/bg15/dg12/bg17/",
  "dg12/bg10/bg42/bg15/dfffffffbg23/7fffff7g59/7g15/eeg29/ag11/efffff7fffffbg36/7ffffffff",
  "fefffffeafffff7ffffff5ffffdg11/eg23/5g22/eg12/b5ffff5g132/7ffff7ffffff7ffffefffff6g11/",
  "bg162/9ffffdfffff7ffffff7ffff7g18/bg16/5g155/dg23/cffffff7ffff7ffffffdg10/7g166/eeg30/",
  "bfffeeg48/bffff9g12/9fffdg31/bg21/dg25/dfffffbfffdg11/cfbfffcg25/7g11/bg47/bfffdf7fffd",
  "fffffefffffffbg23/7fffff3ffff6g59/7g47/eg71/ebg11/7g17/bffffebffffefffff3fffff1g36/5ff",
  "ff7"]

/-- Packed bitset 42 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask42 : Nat := sunMask% [
  "fdffffdg35/bg12/dfffffdg40/dg29/dffffdfffffffffefe7fffffddfdg45/dfdfd5dfffdg113/efffff",
  "eg24/7ffefeffffffbffbg19/bg42/dffffffff7ffffffffdg11/77ffff35f3fffffffffbfffffffbfffff",
  "3g26/bfffff5ff7g11/dfff7g25/7fffffffff3g11/bfffffff7g93/dfffffffbfdfffbg43/cfdfdfcfff7",
  "feg23/efdg13/dfffffdfdfff7g33/dfdg11/bfbg15/7g14/3ff3g44/bfffffbffbfb7g16/bg29/bffffff",
  "bffefffffffffbfffbfffffbg33/eg17/6fefffffffff7g17/7fffff7g11/eg29/eg20/dffbfcg24/7ffbg",
  "29/bg20/dffffffdg11/dg25/7g27/dg34/bg12/dfeg13/bg17/dg18/bg16/dfffffbg24/bg12/dg22/5ff",
  "7ffffffff7ff3ff7df7g15/dfdfffff7g20/dffcffffffff5df5ffffffffbffffaf7fffeg23/effffff77g",
  "11/7fffffffbfbg30/7ff7g13/ag12/5ffffdffffff7ffffeg23/dg35/b5ffffdg123/effffffff7ff7fff",
  "fffff77fffbf7g25/7g152/9bfffdfff7ffffffff7ff7g20/b3f7fffff7g32/dg80/efffffeg23/eg11/ef",
  "ffdfffcfffffffffeg13/cg18/57fffffff7g35/eg133/eg15/eg13/ab5fbg15/7g34/bffff9g21/7g21/7",
  "g19/5fff7fdg26/dffdffbffbfffff7g45/dg11/dg41/9fffff5g13/bg26/7fffff37ffff77fffffff7fff",
  "bfffbfffffbg24/bffbfbf7g121/bfffffefeffffff7ff6feg12/bffbfffffafffff3fffffff9g27/effff",
  "ffff5fffff"]

/-- Packed bitset 43 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask43 : Nat := sunMask% [
  "ffffffddg34/bg12/dfffffdg35/bffffdg12/bfbg14/cffffdfffffffffaff7df9dfdbf9g45/df9fdg21/",
  "7g11/7g11/7g11/5g11/dfbg27/dfffffffbg15/eefeffeg13/bffffff6ffeffffffeffffbfbg48/eg14/e",
  "fffff6ffffffffdffeffffffff77f3ff35f3g17/acg31/bdffdfdff6dfffffffdffdfff7g25/7fffffffff",
  "7f7g68/effeg39/dfffffdfbg37/dg13/dfdddg31/df5fffdfffffdffdffffdfdg27/dfffffffffdf5ddg2",
  "7/7g11/3ffffffff7g41/bfffffbffbg17/ag14/eg14/bfbffffffaffag13/bg36/effeffffffffddfdfdf",
  "ff6g11/7g14/7df7ff55f5fffdf5fff7feg29/effffffffd5g10/cffbcg34/bcg43/dg26/eeff7f7g11/7g",
  "17/7g12/dff7ffcg23/efbfffeffdfffffffedg30/bg12/bg10/bg42/bg21/dfeg11/eg11/7ff3fffdf5g1",
  "5/df9dg25/effcfffffffffdf5ffffffffbfffefe7g34/77g11/7fbfbg24/eg11/eff7g12/eg18/9ffffff",
  "7g27/edg35/bcffffdg123/eg20/77fffbf7ffeg10/bg164/9bfffdfff7ffffffff7ff7g21/3f7fffbf7g3",
  "2/dg110/eg11/efffffffffdfffdfffeg13/dg18/75fffffdf7g35/eg132/dg26/7ffffa5ffcg11/dff7g3",
  "8/dfeffeffffffffdfffcfeff7g11/7ffffffffe7f3fffff9cg10/5dff7fdcg31/bffbdffff7g12/cg32/d",
  "ffdg11/dg29/effffffff9ffdffdffdg13/eg11/6g11/7fffff2fffff7g16/bg33/bfbeg17/effeg47/eg2",
  "6/effeg38/5ff7ffffffff7ff3ffbffbfffff3fffff3fffffff9g36/dff7ff"]

/-- Packed bitset 44 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask44 : Nat := sunMask% [
  "55ffffcdfcfff7g13/5ffffffff33f3ff11f3ff03f0ff4df4fffffcff21f0ffffffff09f8ffeg11/89f8ff",
  "45f4ff47fffcabfafaf7f6fec1f2f8cffff8ffffff23f2fa01f1ff01f0g26/09f0fcdffff9ffffff8df8f9",
  "45fcfcdffffddffdfdfff7ff9ff7f91ff5ffffffff3ff7fbbffdff3ff5f91ff7fd5ffdf9bff5f9ffffff5f",
  "f5fddffff91ff5f99ffdf9fff5fd55fffdadf8f8f7f6fefffffffff4f8ffffff67f6fe05ffff05f0f82fff",
  "fe4ff8f8f5f4f8ffffff0df2fcddfff90ff0f8fdfffd45f4fe45ffffaff8fff7feff93faff4ffdffffffff",
  "a3faff01f9ff45fcff09fafffff8ff21f8ffffffff6dfcffcdffff0ff8ff8dffff45fcff57ffff9bfdf9f7",
  "f7ff93f7f91ffdf9ffffff33f7fb13f5ff13f5fd9bfdfddffdf977f5fdfffffffff5fdffffff1ff5ffdffd",
  "fd57f5fdd5fffdbbfafaf7f6fe81f3f8g18/81f3ffffffffcdf4fecff9f8f1f0f8ffffffabf2fecffff9ff",
  "ffff99f8f9dff5fd45fffc8df9f8fff7fea1fbf80ff5f9ffffffaffbfa55f5ff11f1f909f1ff4ff9f8a9fd",
  "faffffff4bf1fccdfffd4ffbf889f9f96df5fcffffff8bf8f8f7ffffa3f6f80ff4f9ffffff33f2fa03f1ff",
  "4ff4ff8bf8fdfff8f8g12/0ff8fccffff98ff8f88bf8f957fffc55fffdfbf8f8f7f7fe81f2f82ff6faffff",
  "ff23fafa41f1ff81f0f84df4fc4ff8f8g12/19f2fccdfff9fff4fc9ff8f945f4fcc5fffc99f9f9f7f6fe8f",
  "f2f89ff5f9ffffffa3fafa81f1ff93f0ffcdfcfddff9f9aff1f8ffffff89f0fccffff9fffafa89f8fdc5f4",
  "fcfffffff9fbf8fffffff9faf8g13/3f3fbf1f3fff5f6fdfffffefffaf8f1f3f8g13/dfff9fff2f9f9faf9",
  "ffffff65fffffff8fff7f7ffa1f2ffaff4ffffffff67f6fff5f5fff1f8ff2ff0ff6ff8ff21f0ffffffff29",
  "f0ffedffff2ff1ffebf8ffedfcff5fffff9ffdf9fff7ff9ff3f91ffdf9ffffff7ff3fb1ffbff1ff1f91ff1",
  "fd5ffdfd3ff1f9ffffff3ff1fddffffdffffffbffbff7ff7fff5g11/7f6ffc9fbff8ff5ffffffff33f3ff5",
  "5f5ff45f4ff0ff0ff4ff8ff27f2ffffffff99ffffcdffff0ff4ff8ff8ff45f4fff5ffffa9f8f8f7fffe81f",
  "2ff0ff4f9ffffff67f6feffffff15f8f8cdf4fc4ffcfc29fff8ffffff09fffccdfff90ff0f889f8f94df4f",
  "c45fffd8df8f8f7f6fec1fffc0ff4f8ffffff23f2fafffffff1f0f889f8fc4ff8fcf1f0ffffffff4df4fcc",
  "dffff0ff0f889fcf94ff4fcfffffffffcf8f7f6fef5f6f8fff4f8fffffff7f6fafdf7fff5f4f8fdfcfcfff",
  "dfdf5f4fafffffffdf4fcfffff9fff6fcfdfff9fff4fc77ffffbbfafaf7f6feffffff3ff6faffffff73fff",
  "af3f3ff33fafabbfafe7ffbfa7ff6feffffff3bfafeffffff3ff2fabbfafb7ff6ff4ffffc89f8f8f7f7fe8",
  "1f2f80ff4f8g13/1f1ff21f8f80ff0fccffaf8a9f8ffffffff09f0fccffffd0ff0ff89f8f945f4fcf5ffff",
  "89fcf8f7f6ff8ff6ff4ff4faffffff23f6fa01f5ff81f4f809f4fffffcf821f5f8ffffff09f4fcfdfff94f",
  "f4fd99fdf9g12/cdfffffffeff8dfag14/abfefff9f9ff8ffffff9f8ffeffafff9f8ffffffffa9faffcdff",
  "ff9ffcff89f8ffcdfcfff7fffeabfbfafff6fea3f2feaffefaffffffbbfbfbabfbff23fffa2bf2fe6ffaff",
  "23f3feg12/effffb2ff2faaffaff6ff6fefffffefff8fcfffefefff6fcfff5g13/efff1fffff0fcfff0fcf",
  "ffffffff0fcg17/dfff2fffffffdfffefe65fffeaffaf8g12/2ffef8ffffff2ff2fa21f3ff65f3f82bf6fe",
  "7ffffba9faf8ffffff29fafcedfffd2ff2f8abfaf965f6fe45fffcfff9faf7f7fe89f3f88ffdf8ffffff23",
  "f3faffffff65fdfc4df5fe4ffdf821f1f8ffffff09f1fecffff94ff1f899fbfb67f7fef5fffcf9f8f8f7f7",
  "fff1f6f8fff4f8fffffff7fefef1f1fff1f1f9f9f0fffff9f8f1f1fffffffff9f0fcfdfffffff0f8f9f9f9",
  "f5f5fc55fffcfdfaf8f7f6fe81fff80ff4f8ffffff33fbfb01ffff01f0f809f4fc4ffcf821fff9fffffff9",
  "f8fceffffb9ff9f989f8f945f4fcffffff99f9f9fffefeffffff0ff4f8fffffff3f3fb09f1ffffffff4df4",
  "fc6ffefeaff8f8ffffff09f8fcffffff0ff0f8f9f8f967f6fecdg13/efe81f2f82ff4f8ffffff23f2fa89f",
  "9ff01f0fc09f0fc4ff8f861f0f8ffffff5ff4fdddffff0ff8ff89faff4df4fc"]

/-- Packed bitset 45 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask45 : Nat := sunMask% [
  "55ffffcdfcfff7g13/5ffffffff33f3ff11f3ff03f0ff4df4fffff8ff21f0ffffffff09f0ffeg11/89f8ff",
  "45f4ff47fffcabfafaf7f6fe81f2f88ffff8ffffff23f2fa01f1ff01f0g26/09f0fcdffff9ffffff89f8f9",
  "45f4fcdffffddffdfdfff7ff9ff7f91ff5ffffffff3ff7fbbffdff3ff5f91ff7fd5ffdf93ff5f9ffffff1f",
  "f5fddffff91ff5f99ffdf9fff5fd55fffd8df8f8f7f6fefffffffff4f8ffffff67f6fe05ffff05f0f82fff",
  "fe4ff8f8f5f0f8ffffff0df2fcddfff90ff0f8fdfffd45f4fe45ffff8ff8fff7feff93faff4ffdffffffff",
  "23faff01f9ff45fcff09fafffff8ff21f8ffffffff6dfcffcdffff0ff8ff89ffff45fcff57ffff9bfdf9f7",
  "f7ff93f7f91ff5f9ffffff33f7fb13f5ff13f5f99bfdfddffdf977f5fdfffffffff5fdffffff1ff5ffdffd",
  "fd57f5fdd5fffdbbfafaf7f6fe81f3f8g18/81f3ffffffffcdf4fecff9f8f1f0f8ffffffabf2fecffff9ff",
  "ffff99f8f9dff5fd45fffc89f9f8fff7fe81f3f80ff5f9ffffffabfbfa55f5ff11f1f909f1ff4ff9f8a9f9",
  "faffffff0bf1fccdfffd0ff3f889f9f965f5fcffffff8bf8f8f7f7ff83f2f80ff4f9ffffff33f2fa03f1ff",
  "4ff4ff8bf8fdfff8f8g12/0bf0fccffff98ff8f88bf8f957fffc55fffdfbf8f8f7f7fe81f2f82ff6faffff",
  "ff23f2fa01f1ff01f0f84df4fc4ff8f8g12/19f2fccdfff9fff4fc9ff8f945f4fcc5fffc99f9f9f7f6fe8f",
  "f2f89ff5f9ffffffa3f2fa81f1ff93f0ffcdf4fddff9f9aff1f8ffffff89f0fccffff9fffafa89f8f9c5f4",
  "fcfffffff9fbf8fffffff9faf8g13/3f3fbf1f3fff5f6fdfffffefffaf8f1f3f8g13/dfff9fff2f9f9faf9",
  "ffffff65fffffff8fff7f7ffa1f2ff2ff4ffffffff67f6fff5f5fff1f0ff2ff0ff6ff8ff21f0ffffffff29",
  "f0ffedffff2ff1ffabf8ffedfcff5fffff9ff9f9fff7ff9ff3f91ff5f9ffffff3ff3fb1ff3ff1ff1f91ff1",
  "fd5ffdfd3ff1f9ffffff3ff1fddffff9ffffffbffbff7ff7fff5g11/7f6ff89fbff0ff5ffffffff33f3ff5",
  "5f5ff45f4ff0ff0ff4ff8ff23f2ffffffff19ffffcdffff0ff0ff8ff8ff45f4fff5ffff89f8f8f7fffe81f",
  "2ff0ff4f9ffffff67f6feffffff11f0f84df4fc4ffcfc21fff8ffffff09fffccdfff90ff0f889f8f945f4f",
  "c45fffd89f8f8f7f6fe81fff80ff4f8ffffff23f2fafffffff1f0f889f8fc4ff8f8f1f0ffffffff4df4fcc",
  "dffff0ff0f889f8f94ff4fcfffffffffcf8f7f6fef5f6f8fff4f8fffffff7f6faf5f7fff5f4f8fdfcfcfff",
  "df9f5f4fafffffffdf4fcfffff9fff6f8fdfff9fff4fc77ffffbbfafaf7f6feffffff3ff6faffffff33fff",
  "af3f3ff33f2fabbfafe7ffbfa77f6feffffff3bf2feffffff3ff2fabbfafb7ff6ff4ffffc89f8f8f7f7fe8",
  "1f2f80ff4f8g13/1f1ff21f0f80ff0fc4ffaf8a9f8ffffffff09f0fccffffd0ff0ff89f8f945f4fcf5ffff",
  "89fcf8f7f6ff8ff6ff0ff4faffffff23f6fa01f5ff01f4f809f4fffffcf821f5f8ffffff09f4fcfdfff94f",
  "f4fd99fdf9g12/cdfffffffeff89fag14/abfafff9f9ff8ffffff9f8ffeffafff9f8ffffffffa9faffcdff",
  "ff9ff8ff89f8ffcdfcfff7fffeabfbfaf7f6fea3f2faaffefaffffffbbfbfbabfbff23fffa2bf2fe6ffaff",
  "23f3fag12/effffb2ff2faaffafb6ff6fefffffefff8fcfffefefff6fcfff5g13/efff1fffff0fcfff0fcf",
  "ffffffff0fcg17/dfff2fffffffdfffefe65fffeaffaf8g12/2ff6f8ffffff2ff2fa21f3ff21f3f82bf2fe",
  "7ffffba9faf8ffffff29f2fcedfffd2ff2f8abfaf965f6fe45fffcfff9faf7f7fe81f3f88ffdf8ffffff23",
  "f3faffffff65f5fc4df5fe4ff9f821f1f8ffffff09f1fecffff90ff1f899fbfb67f7fef5fffcf9f8f8f7f7",
  "fff1f2f8fff4f8fffffff7f6fef1f1fff1f1f9f9f0fffff9f8f1f1fffffffff9f0fcfdfffffff0f8f9f9f9",
  "f5f5fc55fffcf9faf8f7f6fe81fff80ff4f8ffffff33f3fb01ffff01f0f809f0fc4ff8f821fff9fffffff9",
  "f8fceffffb9ff9f989f8f945f4fcffffff99f9f9fffefeffffff0ff4f8fffffff3f3fb01f1ffffffff4df4",
  "fc6ffefeaff8f8ffffff09f0fcffffff0ff0f8f9f8f967f6fecdg13/efe81f2f82ff4f8ffffff23f2fa89f",
  "9ff01f0f809f0fc4ff8f821f0f8ffffff5ff4fdddffff0ff0ff89faff45f4fc"]

/-- Packed bitset 46 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask46 : Nat := sunMask% [
  "ddffffcdg19/5fffffffffbf3ffb9fbfffff0ffcdf4fffffefffff0fffffffff9ffffeg12/bfbffdff4fff",
  "ffffdfffbfffffeg13/dfffffffffafffff9fffff8g47/9fdfffcfdg15/7ff9ff7fffff7ffffffff7ff7ff",
  "ffffff7ff5ff1ff7fffffdfbfff7fbfffffffff7fffffffb9ffdfbbffffbffffff5ffffdfffcfdfff6g11/",
  "5f9ffffff6ff6ff3fffffcff8ff2ffffffffaf9fffff9ffffff0ff3fffffffbg12/eff6ffc7fffffffafff",
  "ffeffbbfeffeg11/e3ffffb5fbg17/afffffaffffffffedg10/9fffff9dffffc5feff57ffff9ffffdf7f7f",
  "fb3f7ff9ffdf9ffffff7ff7fbf3fffff3f7ff9bfdfffffdf9fff7fdfffffffff7g14/dffffdg12/bffafff",
  "ffeffbbfbg20/bffbffffffffcdfcfffff9f9fffcfdffffffabfbffeffffbffffffdffffddffdfd45fffdc",
  "dfdfdffffffedffff4ff5ffffffffefffff75f5ff55f5ff4df5fffffdfdfffdffffffff4ff7ffefffffcff",
  "ffdddfdffedf5fdg27/7fbfffffffffbfb3ff7ff7ff7g26/3ffbffffffffbffffbbffbfbg15/8fdf7f7fff",
  "fffff2ff6fbffffff73fbfb73f1ff81f0ff6ff6fffff8f9g12/19f3ffeffffbffffff9ffff9e5f4ffd5fff",
  "dddfdfdf7f6ffcff6ffdff5g15/df7ffd7f5ffcdfcfffffdfdfffdfdfffffffdf7g11/effddfdfdd5fffdf",
  "ffffffffbg11/bg15/3f3fff5f3fff5f6g11/afffffbfdg23/dfffbfdffffff77fffffffafff7f7ffb3f2f",
  "fbff6fffffffff7f6fff7f7ffffffff3ff2fffffafffff2fffffffffbfbffffffffbffffffbfbfffffeff7",
  "fffffbg11/bg10/9ffffff7ffffb3fffff3fffff3g10/dfffff9ffffff3g17/bg12/dg13/effe9fbffaff5",
  "ffffffff7bf3fffdf5ff7dfdffaffffffff8fffff6ffffffffb9ffffefffffaffefffff9g14/affaffffff",
  "ffeff6g14/effeffffffff7ffeffeffffffffeg14/3g11/affefbffffffeffeffcffffdg12/cdfffffffff",
  "9ffffff6g12/9ffff89fffffffffdg12/4dg15/999fff9cffffdfffffffffdfffffefffffefffffcg11/eg",
  "11/cfffffcfffffdfffffcg23/eg14/77g13/eg20/77fffbf3g10/bffag11/7g20/bffeffbbfbfbfffeg11",
  "6/9bfdfdfff7ff9ff7ff7ff7ffffffff77f7ffbbfdffd3f7ff1bf7g11/5fdffffff1ff7ffffffffdfffff9",
  "bfdfdg12/cdfffffffeffcdfag15/bfefffbfbffcg14/efffff8ffffffffe9fbffefffffdffcffdbffffcd",
  "fcfff7g13/efff7feg26/77ffff7ff6fffffeg29/eg11/6g11/afffffefffffefffff5g17/9fffff0fffff",
  "4g11/0g23/efffffffdfffeff65g22/affefdffffff6ffffb35fbff65f7ff2ff6fffffffbg12/3ffbfffff",
  "fffaffef9fffffdffffff45fffffff9fff7f7ff89ffff8ffdffffffff63f3ffffffff65fdff4df5fffffdf",
  "ffff5ffffffff0ff3ffffffffcffdff99fbfffff7fffdfffff9f8fffff7fff1f6g15/7fefff5f5fffff1ff",
  "fdf4g37/bf9f9fbf5f5ff77fffffffafffffeffe7ffff2ff7fbffffff73fffb33ffff37fbff6bfffffffef",
  "bfffffbfffffffbfbffffffffbffffbfffbfbe7feg17/effffffff7ff7g35/eg14/eg11/effeg38/3ff5f9",
  "ffffff7ff3fbbffbfffff3ff1ff1fffff9f9g12/5ff7ffffffff9ffdffffffffdff5fd"]

/-- Packed bitset 47 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask47 : Nat := sunMask% [
  "ffffffddg34/bbg35/9ffffeg12/bffffdg14/bfffffeg13/dfffffffffafffffbfffffbg47/bg23/7g11/",
  "7ffffffff7ff7ffffffff7ff7ff7ff7fffffffbfff7g11/7g13/bfffffbg15/efffffeg13/bffffff6ffef",
  "f7ffffffffbff7g16/bffffff7ffbg20/efffffeg14/effbbfeffeg11/efffffbdfbg17/afffffafffffff",
  "fedg17/dffffcg18/7f7fff3f7ffdg14/7fff3fffff7f7g17/7g53/effbbfbg41/bfdfffefdffffffaffbf",
  "feg11/dffffdfffffff7fffffdfdg33/7f5fff5f5g11/dg39/df5g29/7fbfffffffffbfbffffff7g29/3ff",
  "bffffffffbffffbfffbfbg15/afff7g10/6g11/77fbfbffffffa3faff7ffffffffafbg12/3bfbg20/effef",
  "fffffffddfdfdfff6ffeff6ffdff7g15/df7g25/dfffffffdf7g11/efffdfffdd5g41/7f7fff5f7g71/eff",
  "f7f7ffb3f6fffff6g15/7f7g11/7g11/6fffffffffbg10/bffffffbfffffffeffffffffbg11/bg22/b3fff",
  "ff3g16/dfffffbffffff3g17/bg125/ag11/eg17/eg41/bg11/eg11/efffffeg17/eg10/9ffffff7g28/dg",
  "12/4g22/9cffffdg144/77fffff3g10/bffbg164/9bfdfdfff7ffbff7ff7ff7g21/3f7ff3bf7g11/5fdfff",
  "fff1ff7ffffffffdfffff9bfdfdg24/effag17/eg23/efffffeffffffffeg14/eg11/efff7g13/efffffeg",
  "26/77ffff7ff7g35/eg11/7g110/e7g22/effeffffffffefffffb5g10/bg23/bffbg26/e7fffffffbfff7f",
  "7ffabffffcg11/e7f3g17/7fffffdfffff5ffffffff8ff3ffffffffefffff99fbfffff7fffffffffdg11/3",
  "g17/7fffff5g53/9fffff5fffff7fffffffbffffffffe7ffff6g11/77fffb33ffffb7fffffbg15/bffffff",
  "fbfbg17/bfbe7g19/eg47/eg26/effeg38/7ff7f9ffffff7ff3ffbffbfffff3ff7ff7fffff9f9g12/5ff7g",
  "20/dff7ff"]

/-- Packed bitset 48 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask48 : Nat := sunMask% [
  "ddffffddg19/7g11/bffbffbfffff0fffff7fffffefffff0fffffffffbg19/bfffffeg31/dfffffffffeg1",
  "1/cg47/dfdfffffdg15/7ffbff7fffff7ffffffff7g11/7ff5fffff7g11/7g11/7ffffffffbfffffbffffb",
  "g11/dfffcg19/9ffffff7ffeff3fffffdff9g19/9ffffffdg29/dffffffffaffffffffbbfeg15/7ffffbff",
  "bg17/efffffafffffffffdg16/bfffffdffeg15/7f7fffff7g17/7g11/7g29/7g35/bfffffffffbg43/dff",
  "fffdfffffffffbfbg31/dfdfdfdg15/7g21/7fdfffff7fffffdfdfffdg33/dfdfdg27/7fbg12/7ff7g32/3",
  "ffbffffffffbffffffffbfbg15/ag29/bfbffffffbffag26/bbg25/efffffffffdfdfdfff6fffff6fffff7",
  "g17/7fff7f5g11/dfffffdfffffffffdf7g11/efffdfdfdf5g13/bg11/bg17/bfffffbg17/efffffbfdg27",
  "/bfdg19/7f7g11/7g41/efffffffffbg10/bffffffbfffffffeffffffffbg11/bg10/9g11/b7fffff3g16/",
  "dfffff9ffffff3g17/bg12/dg17/dfbfffff7ffffffff7ff3fffff5g17/dfffff7fffffffffdg10/bffeg2",
  "0/bffbg68/bg29/dffffdg12/dg10/9ffffff7g41/5g17/bffffbdffffdg123/eg41/bg164/dffffdfff7f",
  "fdfffff7ff7g21/7f7fffff7g11/dfdffffff5ff7ffffffffdg35/ddfbg26/dg14/efffffdfffffffff9fb",
  "g11/effffffffddfcg17/eg32/77fffffff7g35/eg23/bg11/eg23/bfffff0fffff7g11/0g23/eg11/eg29",
  "/eg14/bffbfff5g28/bffbg35/dfffff7ff9bffffdg11/77fbg17/7fffffdfffff5ffffffff1ff3fffffff",
  "fdffdffbffbfffff7fffffffff9g11/1g77/bfffbf5g23/7g16/77ffff7fffff77g53/7g136/7ff7fdg12/",
  "bffbfffffbfffff3fffffffdg12/5ff7g20/dfffff"]

/-- Packed bitset 49 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask49 : Nat := sunMask% [
  "ddffffdffffff7g22/bfffff9g12/dg22/9bg33/efffffeffffffddffffdg11/77g10/7g35/dg12/dffff5",
  "7g10/dg11/bfffff5g11/bffffbbfffff7g35/dffffb1fffffbffffbffffffdffffdg23/cg12/dg28/cfff",
  "fffdg29/dfffffbg11/bbg16/bfffff9g12/bg23/dfffffdffffdfffffbfffffd5ffffdfffffdffffff7ff",
  "ffdg10/9ffffff77fffbg13/bfffdg11/dg29/d57fffdffffffbbg10/b1g22/bg35/bbg17/dg15/dfdfffd",
  "g37/7g15/dg53/ag12/bffffbg48/bg23/7g12/bfffbg12/bffffbffffffbffffbdg16/dfffffdg12/bbff",
  "ffddfff9ffffffbffff9g11/cfdfffdf7fffeg11/dg19/7g21/efffffffdg17/dfffdf5g15/ag29/bg29/8",
  "g13/dfff9fffffffdfff9g19/7g10/bg24/bg28/bbg10/3ffffffbg16/bffffbffffffbg10/9g11/bfffff",
  "f3g16/dfffff9ffffffbg17/bfffff7ffffffdg11/7ffffd9g16/bfffffdfffff77g28/ddffffdfffff7g1",
  "1/75g15/afffffeg23/eg29/affffffbg10/bg258/3g11/77fffefffffff3fffffbg23/bg16/bbffff7g24",
  "/7g29/7g53/7g10/dffffdg12/7g11/77ffffdg28/dffffffdg10/d7g35/9dg28/bg29/bdffffddffff9ff",
  "fffbfffffddfffffffffeg11/effffffbffffbffffffbffffbffffff33g21/eg30/7g10/eg11/eg23/eg17",
  "/dg29/dg54/bfffffbffffff7fffffbg22/bffffffdffffbfffffbbg11/dfffcfffffafffffef9ffffffff",
  "f8fffffff7fffafffffff7fffffdfffffffffdfffff8g17/9fffffffdfffbf7g11/9fff9fffffff5ffffff",
  "fff9g25/dg41/bfffbf5g21/ef7g16/77ffffdfffff77fffffffffdfffffdg13/dg17/dfffd55fffdfffff",
  "ffbfffbg17/bg49/bg17/bg10/dg23/3ffffcg12/bg22/dg12/dfffffdg17/5ffffd"]

/-- Packed bitset 50 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask50 : Nat := sunMask% [
  "ddg11/7g28/bg36/bg52/dg101/bg71/bfffffbffffbg11/dg23/dg41/eg36/dg17/bbg22/bg12/bg40/bf",
  "ffffdg18/7g15/9g11/bg13/bg45/dg13/bg11/9g59/bg33/dfdfffdg37/7g69/ag17/bg48/bg23/7g16/b",
  "g29/bg36/bbg39/dfffffeg83/dg17/eg59/eg25/dfffdg84/bbg10/bffffffbg16/bffffbffffffbg10/9",
  "g11/bffffffbg16/dg30/bg12/dg16/d9g70/7g28/bfffffeg23/eg36/bg341/bbg124/dffffdg12/7g11/",
  "77g52/7g35/ddg70/dg11/ddfffffffffeg42/77g21/eg41/eg35/eg115/7g28/bg48/bg17/7g11/7g65/9",
  "g11/5g77/bfffbf5g21/ef7g16/77g10/77g53/7g11/bfffbg85/bg34/7ffffcg12/bg22/dg36/5fffff"]

/-- Packed bitset 51 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask51 : Nat := sunMask% [
  "ddg11/7g22/bfffff9g12/dg22/bbg33/eg13/dffffdg11/77g59/dffff57g28/7g16/bg47/bg11/bg11/d",
  "g23/cg78/dg35/bfffff9g12/bg40/bfffffdg18/7g15/dfffffff7fffbg13/bg47/7fffdfffffffbg11/d",
  "g59/bg35/dfffdg198/7g12/bfffbg24/bffffbg37/bfffffffffbg25/dfffdf7fffeg79/dfffdf7g15/eg",
  "85/dfffdg84/bbg17/bg16/bffffbg17/dg35/dg30/bg29/dg17/bfffffdg41/dg17/77g15/bfffffeg23/",
  "eg36/bg10/bg275/eg13/bg23/bg17/bg124/dffffdg12/7g17/dg83/ddg82/ddfffffffffeg30/bffffbg",
  "71/eg35/eg17/dg29/dg96/bg34/efffffafffffeg11/cfffffff7fffeg23/dg23/9g11/bf7g11/dg11/5f",
  "ffffffffdg25/dg47/5g21/ef7g16/77g65/7g101/bg10/dg23/7ffffeg54/dg17/5fffff"]

/-- Packed bitset 52 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask52 : Nat := sunMask% [
  "333f37bbbfaf33bffbff7f67667f67737f33223f23a37f23623f3beabfef223f23233f2366ff67fabfab66",
  "7fe7bbbfbb223fb3223f2364c6c5cada8d0fff01000f21200f01142a210010012b00419a8f9g13/0310095",
  "1111131f111050f05998a8f000811g12/cfd8cd4ffff14fff69ff22a34f0f014ff081ffffff4f0f194f51f",
  "55f51f14f10414f880f4f0001df5f55cfa8894f88f16f6f23311b15f8988d208f01dccced311911201a014",
  "09c0121f801f00f19081805100f81038809290f11040a090c8f09abaaabffffff000f21b8af8fffffff988",
  "f8f9a8abfb88e8ff88a8f989acfbd8aff988f9fffffffb98a8fdbca8f988e8f98aa8f9c8fff99affffccfd",
  "f99ffaf38df4f9898ef10ff4f32b2ff30bf4fb89adff1f04f31924f54df5ff898ff1890cf57d44f50914ff",
  "8d8cff49f4fd999cf70df5f159fffa88acdffffff888ff9bbfbfba888c9f88fc98898c9g10/d9a8dccfb99",
  "9d9cfcccdaaaaef8c88c9aeafeb89ffc9888fd998fae9204a0f88998f888f8f20002f2400ff004a0f00190",
  "f23000f000f1f88988f00000f0b000f2b22af00000f444f4fcffecf80083f20022f3ff39ddfdfdd5f9f91f",
  "f55f5ff11933f3bb31f1193ff1f911f5f99df5dd55f11911f11911f11913f73b3ff1ff1ff9b991ffb911f3",
  "fb1322327fbbaaff6ef67622227222263626aa3323227232223222f3f2f3227262333ffffff22f22332222",
  "3362ff3ffffff2f2f3323222322223799999d22bf3320003120f011040ff133fb3331f211644f5d4850150",
  "00011030f11100011000111fffffff9889b1008f1004231655645ccfecf44dfdddddffdef5745d55f55677",
  "76765565fccdfdf6f7667445645ffffff445f45g12/dddfdf5f7f5544766531020599988d118f011100217",
  "12001110a41f13005318001ffffffff1085130005978001554f45998889754fffbbaaab998899732aa3681",
  "f0f889f8f4cdf6d081ff9681f0f081f89f8df89291fc9081f196f1f0d081f890b1f0b08ff290f1f191c1f9",
  "9a99f890c1f1908ff29aaaaafffffffa89f89a988a9f8889bf88a89a8f88df98cc9ffffffaa988db9f999a",
  "b8c89a88889a88a89bc8f89a98c8faa889ba88aa9ffffff889f8d008f63000029644445445f45001001210",
  "041040f1908120d888889ffffff8888c933af23040f13898989080811119f33218b15cdddfd208f31052f3",
  "1202f91001b11645555210111000ff9ccd5d5800915338111100111000111040f518989b9000d11014331f",
  "f13ffffdccff08f0ff0002ff00f0ff00a0ff0100ff1000ff31ffff8100ff0000ff3000ff00f0ff00f1ff40",
  "f0ff9c88ffd5f1ff0122f73f205c89a8f51bf11444465632223400f01421023610801440f19c819054f008",
  "14b0045e08001733333450f01efaaaf400f31fffffff8aa8da8988decffcda8b8ffa8a889a88a89a89889a",
  "98989ac9fd9a8fc8da88889ab88a9ffffffa88889fccfcdabf88faaaafba88aa920020788d88d008f01000",
  "021200001444f45001001654447800f19081005811f81f300c10201010f0021fc8f898f8889554c550f022",
  "f280ff58898cd089f838f88a93911918a0f8ff810812ba2a3080ff90810852902830f00810801a1080f890",
  "e0f8589f8ad080891889aaff2623faafbffaaefbf22623f666eff626a3f33737fbbeabf267fff2a72ff226",
  "23f2b623f22723fffffff26ff3fabeabf226a3f6666g110/200a0f9999df44cf4f00002fa8988f044a8f08",
  "100f210f0f444f5f08100f11111f8bff8f000f0f9f999f042f2f9999ff00fc1f08032fffffff88fa8f008f",
  "1f001f2fa0000f888a8f00100fffffff008f1f0cf00f00802f17151f888f9f0f004fffffffc98f8f898a9f",
  "74666fffffffcefccd828f81822021ff2081820a01f65445a70423cf4f5dce54ffffffff838f0593f11182",
  "1001860f118b888b8219119313f1ff6667afbaafefafbb6f6e672f2223afaa633f3f332f2223af2f3b2f3f",
  "272f62ff2fa263ffffff2f22232fff23afbaabff2a336f22f3666645cededf46cf4df6f675ff4755464f45",
  "5f5645ffdffdg12/464f45ffffffeececdffffff5fff75cfcefd464e55c64665311337ffffff51ff319319",
  "31311139111b3111b131b11131555f7d1911351313311f1f3111513511f131151f33ffffff191931111331"]

/-- Packed bitset 53 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask53 : Nat := sunMask% [
  "333f37aabfaf33bff36f7f67667f67333f33223f23233f23223f3baabfaf223f23233f23667f67fabfab66",
  "7f67bbbfbb223f33223f2364464588988d0fff01000f21200f01000a01001001210001888f9g13/0300011",
  "1111111f111040f0189888f000811g12/cf988d4ffff14fff216f22234f0f014ff001ffffff4f0f194f10f",
  "55f11f14f00014f000f4f00015f5f55cf88894f08f16f2f23311b15f8988d008f01cccced311911000a010",
  "0180121f801f00f19081805000f01030801000f01000801040f01abaaabffffff000f21b88f8fffffff988",
  "f8f988aafb88a8ff88a8f989a8fb98aff988f9fffffff988a8f9b8a8f988a8f988a8f9c8fff998fffdcced",
  "f98ffaf309f4f9898cf10ff4f32b2ff309f4f989acff0f04f31904f54df5ff898ff10904f57d44f10904ff",
  "898cff49f4f9998cf109f5f119f7fa88acdffffff888ff9bbbbfba888c9f88fc98898c9g10/d98898cd999",
  "9d9cfcccdaaaaeb8888c9aeafeb89ffc9888fd988fae920020f88988f888f8f00002f2000ff000a0f00100",
  "f21000f000f1f88988f00000f03000f22222f00000f444f4fcdfccf00081f00022f3ff395dfdddd1f9f915",
  "f55f53f11913f3bb31f1191ff1f911f1f995f55d51f11911f11911f11913f33b3ff1ff1ff99991ff9911f1",
  "fb1222227aabaaf66ef67222223222223222a23223223232223222f3b2f3227222223ffffff22f22322222",
  "3262ff3ffffff2f2f3322222322223799999d22af3300003120f011000ff133f33321f011444f5d0810150",
  "00011030f11000011000011fffffff988990008f1000231645645ccdecd44df45dddffd6f5645555f55667",
  "66765564fccdfdd6e7667445645ffffff445f45g12/dddfdd5f5f5544566531020599988d118f011100213",
  "10001110a01f11001310001ffffffff1005110001130001554f45998889554ff5bbaaab998899332223281",
  "f0d889f8d4cdf4d081ff9281f0f081f09f89f89291f09081f190f1f0d081f090b1f0908ff090f1f090c1f0",
  "9899f89081f1908ff29aaaaafffffffa88f89a888a9a88889f88a89a8f889f98889ffffffa8988db9f999a",
  "b8889a88889a88889ac8f89a9888fa88899a88aa9ffffff889f8d008f01000021644445444e45001001210",
  "001000f19081005888889ffffff888889222f23040f01898889000811111f31200315ccdddd008f11000f3",
  "1200f11000b11445555210111000ff94c5555000111030111000111000111040f11898999000911000331f",
  "f13ffffdccff08f0ff0002ff00f0ff00a0ff0100ff1000ff11ffff8100ff0000ff3000ff00f0ff00f0ff40",
  "f0ff9888ff11f1ff0022f60f205c8988d519f11444465622223400f01401001610001400f194810054f000",
  "1430001400001733333440f01ebaaab400f11ffffffa88a8da8988decffcda888ffa88889a88a89a89889a",
  "98889a88f99a8f88da88889ab8889ffffffa88889eccfcda9f88faaaabba88aa920020588988d008f01000",
  "021200001444e45001001654445000f19081005000f01f300010000010f0001fc8f898f8889444c550f022",
  "f280ff588988d088f818f88a9391191080f8ff810812b22a3080ff90810850800810b0081080081080f810",
  "c0f8189f889080891888aaff2623faafabfaaefbf22623f66667f226a3f33733fabeabf226fff2a72ff226",
  "23f23623f22623fffffff26ff3fabeabf226a3f66667g109/20020f99999f44cf4f00002fa8888f000a0f0",
  "0100f210f0f444f5f08100f11111f8bff8f000f0f9f999f040f0f9999ff00f81f00022fffffff88f88f008",
  "f0f000f2f20000f888a8f00100fffffff000f1f08f00f00000f13111f888f8f0f000fffffff898f8f88889",
  "f44466fffffffcedccd828f01820021ff0001820a01f65445a30001cf4f5dce54ffffffff830f0193f1118",
  "20001860f018b88898208119313f16f6667afbaafafafab6f66672f22232f2a233f3f332f22232f2f3b2f3",
  "f272f22ff2f2223ffffff2f22232fff23afaaabff2a332f22f3664645cedecd46cf45f6f665ff4645464e4",
  "54f5645ffdfddg12/464f45ffffffcececdffffff57ff55cfcecd464e55464665311335ffffff11ff31111",
  "131311131111b31111131311131555f7d1911351111311f1f3111113111f131151f31ffffff11193111133",
  "1"]

/-- Packed bitset 54 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask54 : Nat := sunMask% [
  "333f37bbbfaf33bffbff7f67667f67737f33223f23237f23623f3beabfef223f23233f2366ff67fabfab66",
  "7fe7bbbfbb223fb3223f236446c5cada8d0fff01000f21200f01142a210010012300419a8f9g13/0310095",
  "1111131f111050f05998a8f000811g12/cfd8cd4ffff14fff69ff22a34f0f014ff081ffffff4f0f194f51f",
  "55f51f14f10414f880f4f00015f5f55cfa8894f88f16f6f23311b15f8988d208f01dccced311911201a014",
  "01c0121f801f00f19081805100f81038809210f11040a09048f09abaaabffffff000f21b8af8fffffff988",
  "f8f9a8abfb88e8ff88a8f989acfbd8aff988f9fffffffb98a8fdbca8f988e8f98aa8f9c8fff99affffccfd",
  "f99ffaf30df4f9898ef10ff4f32b2ff30bf4fb89adff1f04f31924f54df5ff898ff1090cf57d44f50914ff",
  "8d8cff49f4fd999cf70df5f159fffa88acdffffff888ff9bbfbfba888c9f88fc98898c9g10/d9a8dccfb99",
  "9d9cfcccdaaaaef8c88c9aeafeb89ffc9888fd998fae9204a0f88998f888f8f20002f2400ff004a0f00190",
  "f23000f000f1f88988f00000f03000f2322af00000f444f4fcffecf00083f20022f3ff39ddfdfdd5f9f91f",
  "f55f5ff11933f3bb31f1193ff1f911f5f995f5dd55f11911f11911f11913f73b3ff1ff1ff9b991ffb911f3",
  "fb1322327fbbaaff6ef67622227222263626aa3323227232223222f3f2f3227262333ffffff22f22332222",
  "3362ff3ffffff2f2f3323222322223799999d22bf3320003120f011040ff133fb3331f211644f5d4850150",
  "00011030f11100011000111fffffff9889b1008f1004231655645ccfecf44dfdddddffd6f5745555f55677",
  "76765565fccdfdf6f7667445645ffffff445f45g12/dddfdf5f7f5544766531020599988d118f011100217",
  "12001110a41f13005310001ffffffff1085130005178001554f45998889754fffbbaaab998899732aa3681",
  "f0f889f8f4cdf6d081ff9681f0f081f89f8df89291fc9081f196f1f0d081f890b1f0b08ff290f1f191c1f9",
  "9a99f890c1f1908ff29aaaaafffffffa89f89a988a9f8889bf88a89a8f88df98cc9ffffffaa988db9f999a",
  "b8c89a88889a88a89bc8f89a98c8faa889ba88aa9ffffff889f8d008f63000029644445445f45001001210",
  "041040f1908120d888889ffffff8888c933af23040f13898989000811119f33210b15cdddfd208f31052f3",
  "1202f91001b11645555210111000ff94cd5d5000915338111100111000111040f518989b9000d11014331f",
  "f13ffffdccff08f0ff0002ff00f0ff00a0ff0100ff1000ff31ffff8100ff0000ff3000ff00f0ff00f1ff40",
  "f0ff9c88ff55f1ff0122f73f205c89a8f51bf11444465632223400f01421023610801440f194819054f008",
  "1430045608001733333450f01efaaaf400f31fffffff8aa8da8988decffcda8b8ffa8a889a88a89a89889a",
  "98989ac9fd9a8fc8da88889ab88a9ffffffa88889fccfcdabf88faaaafba88aa920020788d88d008f01000",
  "021200001444f45001001654447000f19081005011f81f300c10201010f0021fc8f898f8889554c550f022",
  "f280ff58898cd089f838f88a93911910a0f8ff810812b22a3080ff90810852902830f00810801a1080f890",
  "e0f8589f8ad080891889aaff2623faafbffaaefbf22623f666eff626a3f33737fbbeabf267fff2a72ff226",
  "23f23623f22723fffffff26ff3fabeabf226a3f6666g110/200a0f9999df44cf4f00002fa8988f044a8f00",
  "100f210f0f444f5f08100f11111f8bff8f000f0f9f999f042f2f9999ff00fc1f00032fffffff88fa8f008f",
  "1f001f2f20000f888a8f00100fffffff008f1f0cf00f00802f17151f888f9f0f004fffffffc98f8f898a9f",
  "74666fffffffcefccd828f81822021ff2081820a01f65445a70423cf4f5dce54ffffffff838f0593f11182",
  "1001860f118b888b8219119313f1ff6667afbaafefafbb6f6e672f22232f2a633f3f332f22232f2f3b2f3f",
  "272f62ff2fa263ffffff2f22232fff23afbaabff2a336f22f3666645cededf46cf4df6f675ff4755464f45",
  "5f5645ffdffdg12/464f45ffffffeececdffffff5fff75cfcefd464e55464665311337ffffff51ff311319",
  "31311139111b31113131311131555f7d1911351313311f1f3111513511f131151f33ffffff111931111331"]

/-- Packed bitset 55 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask55 : Nat := sunMask% [
  "g108/7ff6fffffeffffffff7ffffffebfffffbfffefffffffbfffbfbg16/7bffff7b7ff37f7ffag11/eefe",
  "g17/8ffffffff7fffffffb2ffff7g17/5fff5ff5ffffffffdff9ffffddff5f55ffffffffcff8ffefffffef",
  "7fff7ffff7febeg14/bf3bffff3bffefffff67fef7f73fff2efff7ffffffbfbffffffff7363affbeg16/a6",
  "3ff7g21/efffdfefffffeffdcfffffffeg27/dffffdfffffdcg11/effffddg12/9dg11/7ffbfbg30/dg16/",
  "d5g17/dffffdg27/bffbfffcaaffffffff9dbffdg24/dffffdfeefff9dbbffeeffff8dffffccaffd9cfffd",
  "3g17/7ff7g14/bfffff77f5ffb7ffffbdg28/7g17/b7f7g10/dg11/77ffff55ffff7fffdfffffff5ffdff5",
  "ffffffdfdffffffdf5dfdff57fffff7g10/dg14/dg108/2ff2g16/76ff3cf0ffff5fffbfffff7df6fdffff",
  "ff4ef1ffffffff979ffdf401fd8403fffffffffd9ffffccffd8443ffffffffdcfeg16/dfffffdfffefffff",
  "fddfffefdg23/dg27/ccfffdg108/efffff9cg10/bfffffecg11/cfffdfdfffdfdffffeg11/9ffffffdfff",
  "d8fffff9fffffadfffdccfffffdfffdfffag17/afffcf8fffffbfffcfffdfdfcfdfffffffefffdg13/df9f",
  "dfcfafffcfffdfdfffffefafffcfbfdffffffbd9ffdffffff3f3g21/6f3ff5ffffff1cf3fdg14/99fd3fbg",
  "16/c9ffd9dfff7affbg14/bf3ff7bc3fffff9bfffcfffded99fde59fffccfdf5ffffffb79bfdf419f5b63b",
  "ff9ffffdfdfbfdffffff8f7bf5g115/dg16/eg17/e5faf7fdffffccfff7g15/5fff7f3ffddfff7g38/baff",
  "fca8ffffcefffcfffffdf9fffd9g17/99g15/dg17/c8bff6ffaf79ff8fdffffff7ff6f7g12/ag17/2ff3g1",
  "1/dfdffffff1ff1fffffffd8ffaffdffcfd8ff3ff2ffff79cg10/bfffff3dg11/cffff6ffff7bfffff2fff",
  "f7ffffffbg10/72dffff4ffff7cdffffdcffff9dg10/beg10/3f77fffe6effff7fffbfffffffeeffef7fff",
  "beg10/bg18/effffafefffeeefffeeeg111/efffffddbg16/eb8ffffeeffccffffedffffedefffccf9g23/",
  "dffccg10/ccfcffccabffffffffddg10/bf7fffff53g20/b5dfffddf3ffffffff975ffffddfff9f53g14/d",
  "ddbfffd77fffffffffefffdffffffbffeg11/efffffffdf7g10/cffdffffffffdffffdf7fdf5ffffffaeff",
  "ff8ffeffcefdfd9ffffdfffffffffbffffffff7f7ff7ffebffffefffbfffff6f67f7af6fffaffff7ffffff",
  "fffbffffffff3f6bfffffff7ffffffffefffef6bf7fffff7fefeg11/6f7g49/eeg15/efeg10/7f7f7fff3f",
  "7g14/bbff7d11ffff1bffffbffff591f7ff7g15/dffffffd5df75fffffddg12/9bfdf773f7"]

/-- Packed bitset 56 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask56 : Nat := sunMask% [
  "g108/7ff6fffffeffffffff7ffffffebfffffbfffefffff7fbfffbfbg16/7bffff7b7ff37f7ffag11/eefe",
  "g17/8ffffffff7fffffffb2ffff7g17/5fff5ff5ffffffffdff9ffffddff5f55ffffffffcff8ffefffffef",
  "7fff7ffff7febeg14/3f3bffff3bffefffff67fef7f73fff2efff7ffffffbfbffffffff7363affbeg16/a6",
  "3ff7g21/efffdfefffffeffdcfffffffeg27/dffffdfffffdcg11/effffddg12/9dg11/7ffbfbg30/dg16/",
  "d5g17/dffffdg27/bffbfffcaaffffffff9dbffdg24/dffffdfeefff9dbbffeeffff8dffffccaffd9cfffd",
  "3g17/7ff7g14/bfffff77f5ffb7ffffbdg28/7g17/b7f7g10/dg11/77ffff55ffff7fffdfffffff5ffdff5",
  "ffffffdfdffffffdf5dfdff57fffff7g10/dg14/dg108/2ff2g16/76ff3cf0ffff5fffbfffff75f6fdffff",
  "ff4ef1ffffffff979ffdf401fd0403fffffffffd9ffffccffd8443ffffffffdcfeg16/dfffffdfffefffff",
  "fddfffefdg23/dg27/ccfffdg108/efffff9cg10/bfffffecg11/cfffdfdfffdfdffffeg11/9ffffffdfff",
  "d8fffff9fffffadfffdccfffffdfffdfffag17/afffcf8fffffbfffcfffdfdfcfdfffffffefffdg13/df9f",
  "dfcfafffcfffdfdfffffefafffcfbfdffffffbd9ffdffffff3f3g21/6f3ff5ffffff1cf3fdg14/99fd3fbg",
  "16/c9ffd9dfff7affbg14/bf3ff7bc3fffff9bfffcfffded99fde59fffccfdf5ffffffb79bfdf419f5b63b",
  "ff9ffffdfdfbfdffffff8f7bf5g115/dg16/eg17/e5faf7fdffffccfff7g15/5fff7f3ffddfff7g38/baff",
  "fca8ffffcefffcfffffdf9fffd9g17/99g15/dg17/c8bff6ffaf79ff8fdffffff7ff6f7g12/ag17/2ff3g1",
  "1/dfdffffff1ff1fffffffd8ffaffdffcfd8ff3ff2ffff79cg10/bfffff3dg11/cffff6ffff7bfffff2fff",
  "f7ffffffbg10/72dffff4ffff7cdffffdcffff9dg10/beg10/3f77fffe6effff7fffbfffffffeeffef7fff",
  "beg10/bg18/effffafefffeeefffeeeg111/efffffddbg16/eb8ffffeeffccffffedffffedefffccf9g23/",
  "dffccg10/ccfcffccabffffffffddg10/bf7fffff53g20/b5dfffddf3ffffffff975ffffddfff9f53g14/d",
  "ddbfffd77fffffffffefffdffffffbffeg11/efffffffdf7g10/cffdffffffffdffffdf7fdf5ffffffaeff",
  "ff8ffeffcefdfd9ffffdfffffffffbffffffff7f7ff7ffebffffefffbfffff6f67f7af6fff2ffff7ffffff",
  "fffbffffffff3f6bfffffff7ffffffffefffef6bf77ffff7fefeg11/6f7g49/eeg15/efeg10/7f7f7fff3f",
  "7g14/bbff7d11ffff1bffffbffff591f7ff7g15/dffffff55df75fffffddg12/9bfdf773f7"]

/-- Packed bitset 57 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask57 : Nat := sunMask% [
  "g108/7ff7fffffeffffffff7fffffffbfffffbg11/bfffbfbg17/bg27/effeg26/7g13/7g17/5fff5ff5ff",
  "ffffffdff9g26/eg53/67fff7f7ffff2ffff7ffffffbg10/7g24/a7fff7g21/efffffeg56/ddg46/bfbg48",
  "/7g17/dffffdg27/bffbfffdeeg38/dg17/efffff9fffffcfafffbg26/7g23/dffffffffbg47/bff7g22/7",
  "7ffff55g16/5fffff5ffffffdffffffffdfddfffff7g140/6ff2g16/76ff7ff0g14/7ff6ffffffff4ff1g1",
  "0/9ffff7g18/9fffffcfffe7e3g28/dfffffdg10/ddfffffdg171/bg47/eg41/eg14/ag21/df8fffffbg25",
  "/dg13/dfbfdg36/bfbfffffffff3f3g33/1df3fdg15/bfdg24/bffff7eg17/bfffffbd3g16/d99fff59fff",
  "cdfdffffffffbf9bfff5g10/dg17/bf7bg134/eg18/5fbf7fdffffcg29/ddg47/da9ffffcg16/d9g17/d9g",
  "15/dg18/bbff7ffbf7fffaffffffff7ff7f7g75/effbff3g116/bg11/3f77ffff6effff7g11/eeffffffff",
  "bg11/bg23/bfffffefefffefeg111/efffffffbg18/9ffffeeffffffffeg11/cdf9g26/cdg10/cdffffeff",
  "bg20/bf7fffff53g21/5dfffddf3ffffffff9fdg27/dddfffff77g20/bg35/cg18/7fff7ffffffafffff9g",
  "26/bg10/7fffffebffffefffffffff7f67f7bf7fffaffff7fffffffffbg28/efffef6bf7fffffffffeg11/",
  "6f7g79/7f7f7g108/"]

/-- Packed bitset 58 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask58 : Nat := sunMask% [
  "g111/7g22/bfffffbg11/bfffbfbg22/7b7ffb7g19/eg26/7ffffffff2ffff7g21/5ffdffffffffdff9fff",
  "fffff5f5g21/ef7fff7ffff7g30/efffff77fff7f7ffff2ffff7g17/737g22/a7fff7g21/efffffeffffff",
  "ffddg40/dg23/ddg12/ddg14/bfbg48/7g50/bffbfffdaeffffffffddbg27/dffffdffefffffffffefffff",
  "9fffffdfafff9dfffdg43/7f5ffffffffbdg46/bff7g29/7g47/7g140/6ff2g16/76ff7df0g14/7df7ffff",
  "ffff5ff1g10/9ffdf52bffc50g11/9ffffdcfffc5c3g28/dfffffdg10/ddfffffdg165/efffffbg11/bg35",
  "/eg23/ag32/ag21/df9fffffbfffdfffffdfdg27/dfbfdfdg19/afffdfbfdffffffbd9ffdffffff3f3g33/",
  "1df3g16/bbfdg20/bfff9dfff7eg19/3fffbd3g10/dfffffd9ffff59fffcdg17/53ffff77fffbg17/df7g1",
  "18/dg35/5fbf7ffffffcdg19/7fff7g53/da9ffffceg15/ddg17/99g33/d9bff6ffaf7fff8fdffffff7ff6",
  "g14/eg17/2ff3g11/dfdffffff1g11/dfffffdffcff9ffbff6ffff7g41/7ffffff6g22/7ffffffeg41/7f7",
  "7ffff6fffff7g15/eg49/efffefeg111/efffffddbg18/9ffffeeffcdg16/effbg26/eg11/ddffffcdfbff",
  "ffffffdg11/bf7fffff53g21/5dfffddf3ffffffff9fdfffffffff9fdg15/dddbffff77g20/bffeg11/eff",
  "fffffff7g10/cffdffffffffdffffff7fff7g18/dffdff9g14/bg10/7fffffebffffefffffffff7ff7f7bf",
  "7fffaffff7fffffffffbffffffffbfeg17/efffef6bf7fffffffffeg93/7f7f7g32/5g11/bff7ff7g23/7f",
  "f75g25/73f7"]

/-- Packed bitset 59 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask59 : Nat := sunMask% [
  "g111/6g46/bg24/7g59/6g29/7g11/bg11/7g20/eg41/effffff7fffff7ffffeffff7g17/7f7g22/eg26/e",
  "fffffeg88/bg12/7g53/7g50/bffbffffeeg50/bfbbffefffffafffffffbfffbfffffbg47/b7g52/bg25/7",
  "g54/7g143/2g23/6g17/7g11/7fffffffff7bffff777fff72g23/ebg11/eg206/eg23/eg29/eg23/eg11/e",
  "g143/bf3g33/bff3g40/bfffbg28/7g25/7bffffffff7fffffff7bffff77ff7f77fffbg17/ag156/7fbfff",
  "fffffeffff7g19/7f3fffffff7g122/bbffffffffbffbg26/eg41/bffbffffffffag11/bffbffeg83/eg43",
  "/77ffffeg21/ef7g39/efefffffffffefeg111/efffffffbg18/effffffffeg17/effbg26/eg17/efabg20",
  "/bf7ffffff7g20/bffffffff3ffffffffb77fffffffffbf73g17/bg29/eg55/7g39/bg10/7ff7g20/7fffb",
  "fffffaffff7fffffffffbg32/effbg11/eg80/efeg53/bg38/7g27/bff"]

/-- Packed bitset 60 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask60 : Nat := sunMask% [
  "g111/6fffffeg69/7g17/efeg17/cg17/6g22/5fff5ff5g11/dffffffffdf55g14/eg18/eg34/77fffff7f",
  "fff6ffff7g17/7f7fffffeg16/eg26/efffffeg45/dffffdfffffdcg30/ddg11/7g53/7g22/dg80/dg18/d",
  "fffffddg31/7g27/7fffffdg28/7g31/dg11/77g25/dfffffffffdfdffffffffddfdff7g17/dg126/6g16/",
  "76fffff5g15/df7g11/5g10/dffff57ffffccg16/ccg15/ddg35/ddfffffdg189/eg29/eg23/eg17/eg14/",
  "eg21/efeg31/dg13/dfffdfcfefffcfffdg38/7g33/5cf7fdg17/dg19/cdg52/dfffff5fffffcg17/c7fff",
  "f77g142/dg35/5g10/cefff7g19/7f7fffdfff7g45/dg21/ddg18/dg15/dg130/7fffffdeg16/7g52/7fdf",
  "fff5ffff7dfffffddg17/eg12/77ffffeg28/eg29/eg10/eeefffeg113/efffffddg17/efcg21/dffffccf",
  "dg23/dffccg10/ccfcffeg11/ddg12/7fffffd7g21/ddfffddf7g10/dfffffffffdf77g14/dddg63/cg22/",
  "7g18/dg34/7ffeg15/7g11/effff7g20/effffffff7g12/eg12/efeg11/6f7g49/eg37/7f7g67/d7ff7dff",
  "ffffdg12/dfffffffff"]

/-- Packed bitset 61 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask61 : Nat := sunMask% [
  "3f7f3g15/7fffffffff7f7fff7bbfffbb7fffffffffebfffffbbfbf3bffff6ffffffbbfbfefffffbfffbff",
  "bbfffaf3f3fffe6fffffbbdfffffdff3fbbff8ff9ffeefdffdffdff1bdfff8f9g15/1319ff57ddfffb1fff",
  "bfbfffffffffbbg20/5ffffd7fff7bff37fb5f5ffd5g11/7fff5f5ff1ffff59f9fff37b5fdfff5fd19g11/",
  "b9ffbbfbff7f3b777f7ffffeff7fff7ffffffffb3fff777fff67ffff73ffbffbbfbb6bfe3ff33fbbf3bf3b",
  "ef7fff673a3fefbg15/e73f3bbfefbfffffffdfdfffbfbeffb98efffdceffd99fffbd9bg15/98a9ffbfb9f",
  "dddfdf9ffadfbfbfff9faffffddfdf9dffbfbfffffdfddffd7ffdff7b7ffbbbg16/39ffff7fffffbfdfffb",
  "9ddff7ffdfdfd5g21/bg10/efeeffffffffdffffdbffbfbf98ef9fdcffdg18/edfedff99bd9ffdfddefeef",
  "f8d8affaffffb8ffff9db9fd99dfbf927faff8f999ffddfdf27fa3fffffff454eff415fff77d5ff111f5f8",
  "9fc9ff518ffffffff6f66ff89889fefffffcffeffffffffad037f3fffbfffffff7g13/b7fbffffffffbffb",
  "ffbfbf3fffbfffffffffbbbf7ff7fffff7ff3ffbbfffffffffbfbbfffbfbbfffbg10/abff7ff7f67767f2b",
  "66fb676eff737fff3373bff37f3ffffa3fffebfbg12/37627ffffffbg12/a7633b27623f99999d7fff7f6f",
  "f67f29f5fbf54ffdffffff7df7dfffffff4df09ff33b3bbb9fd9f544df81031g10/cbbdd99fd85c33bf776",
  "7ffffedg20/57ffff77ffff577dffdffdg20/57fddg138/6f7f3f899fff5ddffd2f3fff6fffff7d5ffdf9d",
  "ff9391fdf093f1b6fff1ff91ffd3b1ffb5dfffd8f1f1fbfffbbffffffdd9fd98dfffbafeabffffffffddfd",
  "daffabbf98dfbfdcefde9fffdf99ddg11/9ff9f999fffffffdccddf98f9fbfffbbaf8cbffbbbbbg12/999f",
  "9d7fff7f2f3f3bffffff5d5ffdffffff3d1fff4d4fff19fffff988d9g12/3bafffffffffcfcdfdfbbfbb9d",
  "9f3beffffffddffd7ddf7d67ff3bf93ff965fffdf5fffdbdff9ff11ffbcdffdff51f1df39f19555ffd455f",
  "5fbfbffbff9fb9d9bf9d8f5f39g114/c99e9fdfffdfeffeg14/471ffb711b9fffffffcdf91fffffff7f1ff",
  "dedcfdf73333fefbfbbg20/eabfa9d89ffdffddffffffa9aff9edcefdf9fff9b999ffeddg10/9fa99bb99b",
  "dg30/ad8bf9ff6e3f8ff89ddfff5d2f323bffffff4f6ffd6f3ffbffffffffaf1b2ff23fff3f9fff35d9fff",
  "fff1f313fffbfbb8faef9dffddd9fabbf6f7fffc99fff5dffdfefbaffffffffcf5ffff91ffffbb7ff5f9ff",
  "ffbf0fff95eff7f11dfcf55ff691fdfefbffffffcffd99fdfcd9ffff7f67feg11/67767fffefff677g15/6",
  "77fff6ff6fff7ee7f7f777g19/efeeffffffffef67g110/276a3f9d9fdf77g10/affcff45ffff4d1fff35f",
  "f9f454f5f2ff67ff519ffffffff4f4fdf9f999fffffff9f9dffddffdf8d03bfffffffcffadfd5ffffa73f3",
  "faf14ffcddfffc1g10/819f1f8df09ffdfcffb7151fcddfdf8f125g13/d9dbdfff777g10/cfdf7fffdf7f2",
  "fbfffffffffefff7fffdf7f5g11/4g15/7f5fdg17/bfbf9f9f7f7ffffffffaffbbfffffff6fffff2ffffbe",
  "fffff7ffffb3fffbfbfffbb2fffbfffffff7ff3fbffffffaffbbg16/bbbeffbfb67ef7g25/77g29/7ef7ff",
  "fffffefeeg14/efeefffffffff7f77g13/dffffdbfff3b3f15f95f5ffd7fbffbbfbbbfff7f7f5ff57fff1b",
  "393fffbb5ff5ff1ff13fffbfbg13/9f93fd"]

/-- Packed bitset 62 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask62 : Nat := sunMask% [
  "3f7f3g15/7f7fff7fff7f7fff7b3fffbb7fffffffffebfffffbbfbf3bffff6ffffffbbfbfefffffbfffbff",
  "bbfffaf3f3fffe6fffffbbdfffffdff3f3bff8ff9ff6efdffdffdff13dfff8f9g15/1319ff57ddfff31fff",
  "bfbfffffffffbbg20/5ffffd7fff7bff37fb5f5ffd5g11/7fff5f5ff1ffff59f97ff37b5fdfff5f111g11/",
  "b9ffbbfbff7f3b777b7ffffeff77ff7ffffffffb3fff777fff67ffff73ffbffbbfbb6bfa3ff33fbbf3bf3b",
  "6f7fff673a3fefbg15/e73f3bbfefbfffffffdfdfffbfbaffb98efffdceffd99fffbd9bg15/98a9ffbfb9f",
  "dddfdf9ffadfbfbfff9faffffddfdf9dffbfbfffffdfddffd7ffdfb7b7ffbbbg15/b39ffff7fffffbfdfff",
  "b9ddff7ffdfdfd5g21/bg10/efeeffffffffdffffdbffbfbf98ef9fdcffdg18/edfedff99bd9ffdfddefee",
  "ff8d8affaffffb8ffff9db9fd99dfbf927faff8f999ffddfdf27f23fffffff454eff411fff7755ff111f5f",
  "89f89ff118ffffffff6f66ff89889fefffffcffeffffffffa5037f3fffbfffffff7ffffffff7ffffb7fbff",
  "ffffffbffbffbfbf3fffbfffffffffbbbf7ff7fffff7ff3ff3bfffffffffbfbbfffbfbbfffbg10/abff7ff",
  "7f67767f2b66fb676eff737fff3373bff37f3ffff23fffebfbg12/33627fbffffbg12/a7633b27623f9999",
  "9d77ff7f67f67f29f5fbf54ffdffffff75f7dfffffff49f01ff33b3bbb9fd9f544df01031g10/cbbd999fd",
  "85433bf7767ffffedg20/57ffff77ffff577dffdffdg20/57fddg138/6f7f3f899fff5ddf7d2f3fff6ffff",
  "f7d5ffdf9dff9391fdf093f1b6fff1ff91ffd3b1ffb5dfffd0f1f1fbfffbbffffffdd9fd98dfffbafeabff",
  "ffffffddfddaffabbf98dfbfdcefde9fffdf99ddg11/9ff9f999fffffffdccddf98f9fbfbfbbaf8cbffbbb",
  "bbg12/999f9d7fff7f2f3f3bffffff5d5ffdffffff391fff4d4fff19fffff988d9g12/3bafffffffffcfcd",
  "fdfbbfbb9d9f3baffffffddffd75df7d27ff3bf93ff965fffdf5fffdb9ff9ff11ffbcdffdff11f1df39f19",
  "555ffd455f5fbfbffbff9fb9d9bf9d8f5f39g114/c99a9fdfffdfeffeg14/431ffb711b9fffffffc9f91ff",
  "fffff7b1ffde5cfdf73333fefbfbbg20/eabfa9989ffdffddffffffa9aff9edcefdf9fff9b999ffeddg10/",
  "9fa99bb99bdg30/ad8bf9ff623f8ff89d5fff5d2f323bffffff4f6ffd6f3ffbffffffff2f1b2ff23fff3f9",
  "fff35d9ffffff1f313fffbfbb8faef9dffddd9fabbf6f7fffc99fff5dffdfefbaffffffffcf5ffff91ffff",
  "bb3ff5f1ffffbf0fff91aff7f11df4f55ff691fdfefbffffffcffd99fdfcd9ffff7f67feg11/67767fffef",
  "ff677g15/677fff6ff6fff76e7f7f777g19/efeeffffffffef67g110/276a3f9d9fdf77g10/affcff45fff",
  "f4d1fff35ff9f454f5f2ff27ff519ffffffff4f4fdf9f999fffffff9f9dffddffdf8d033fffffff8ffadfd",
  "5ffffa73f3faf14ffcddfffc1g10/819f1f8df01ffdfcffb7151fcddfdf8f125g13/d99bdff7777g10/cfd",
  "f7fffdf7f2fbfffffffffefff7fffdf7f5g11/4g15/7f5fdg17/bfbf9f9f7f7fffff7ffaffbbfffffff6ff",
  "fff2ff7fbefffff7ffffb3fffbfbfffbb2fffbffffbff3ff3fbffffffaffbbg16/bbbeff3fb67ef7g25/77",
  "g29/7ef7fffffffefeeg14/efeefffffffff7f77g13/dffffdbfff3b3f15f95f5ffd7fbffbbfbbbfff7f7f",
  "5ff57fff1b393fff3b5ff5ff1ff13fbfbfbg13/9f13fd"]

/-- Packed bitset 63 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask63 : Nat := sunMask% [
  "g111/7g22/effbg39/bfffff7g50/7ffffbfff7fbg24/5ffdffff5ffffffbg10/dg14/bffffffff7ffb7ff",
  "ffffffeg26/efffff7g10/b6ffeffff7g15/6f7fffeg17/effffbg21/effb9deffffffffd9fffffddg16/b",
  "dffffffbffffffffbfffffbg13/dfff9dg12/ddg11/7ffbg37/dg12/7g32/effeg14/bffbfff9eeg26/edf",
  "eg13/dffefff8defffefffff8ffffbdbfff99dfbf93g17/7g18/bffff7ff5ffbbffffb9g46/bff7ff3g26/",
  "7fbg11/bffffffbg26/7ff3g23/bg113/2ff2g17/6ff29f5fbg12/7df7ffffffff5df0fffffffffbdff9f7",
  "67ff814g14/bfddffd95c3fbfff6fffffeg33/5fffffdg166/efffffabg10/ag18/bfffb7g10/bg24/ag22",
  "/bfffffbfffag17/afbfdfdfbfffffffdfffffdfdg33/dg19/bfbg12/b9dffdffffff3f7ffbg18/7f7ffff",
  "fffff19fffffbcg15/7feg16/bfffb9dfffbeg17/6ffffbf9fff9fffffffdfffffdfffff15fffddfffff7d",
  "g10/77fff455fffbg10/9ffffffcf7ffdg114/c9dfffffffffeffeg16/dffbf55fffffffffcdg18/effff3",
  "7fffeg137/8ffcfdffffff6ff6g31/b2ff6g11/df9ffffff5g11/8ffeffdffdfdffffff6fffffcg11/effa",
  "g35/6g17/7ffffffffeffffffffeffdfffffdg23/6f77ffffeg21/e77fffeffefff7eg27/efeg11/eg111/",
  "afffffbdg19/cffffffffddfffffdg10/ag41/ddffffafebffffffffdffbffffffffbf7fffffd7g20/b1df",
  "ffddf3ffffffffb75fffffffff9f5g15/d9dbffff77g23/eg21/7g13/dg39/bfdfff7g10/bffbffffffff6",
  "g10/bg12/7fffffbfffff2g14/bfbffffffbg23/effbfbg61/7eg27/efeefffffffff7f7g25/bg17/bffff",
  "ffff7g11/5g15/5g26/3ff"]

/-- Packed bitset 64 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask64 : Nat := sunMask% [
  "bg53/eg24/bffffeg12/bffffbg76/dfffffffffbg17/bg35/7g20/7fffff5ffffffffdfffff7fbfffffff",
  "ff7g13/bg11/b7ffffffffeg26/6fffff7g10/b6ffeg13/bffffff7ffbffeg17/effffbbg17/bffefff9fe",
  "g15/dg17/dfafffffbffffffffbffbffbg12/dffff9dg23/7f7fffbg17/7fffff7g13/dg62/bffbg32/edf",
  "efffdfbfffffffdffffffaffbffeffffbffffffdbfff9bffffbb7ffff9ffdg33/7f7ff91g13/dg14/9dg22",
  "/bdf7g29/7fbg11/bffffff3g29/3ffbg13/bfffbfbbg14/affffffff6ffeffebg10/77ffff77fffff3fff",
  "ffffafffffbg14/37fbfffffffbg12/a7fffbffffff99f9fdffffff6ff6ff69f5fbg12/7df7ffffffff4df",
  "4fff7fbffbffff9ffffff89f3g11/efbfdfffd95f7fff7fffffffeg27/7fffff5f7fffdg166/6fffffag11",
  "/2g22/b7fffff2ffffbg12/3ffffbffffffag28/bg114/bbg10/7g29/6g14/ag14/3bg10/effffffbfffbb",
  "ffffbeg17/6g10/9g48/4g10/bffffffdfffffcffffdg115/bg29/7fffbf7g178/9ffdfdffffff3ff7g31/",
  "b3ff7g11/5f9ffffff5g10/b9fffffdffdfdg12/eg11/effag35/afffffeg14/eg14/eg15/7g16/77f6g26",
  "/77ffff7ff6fff7ffff7ff7g23/eg122/a7ffff9g20/eg15/5g10/affffff7g16/9ffbg14/dfffffaff7ff",
  "ffffffdffaffffffffa7fffffff5ffffffffe7g11/5ffffcdf4fffdfcffbg11/8ff3g14/d9fbfffff7g11/",
  "cg11/eg15/7fffff7g13/cg39/bf9fff7g13/bffffffff6fffff6g11/7ffffb7fffffbfffff6g11/7ffffb",
  "fffffffffbg17/bfbeffffbg61/7g28/effeg32/bg17/7ffffbg12/5ff5fffffbg14/5ff7g20/9ff7fd"]

/-- Packed bitset 65 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask65 : Nat := sunMask% [
  "g131/bg21/bg53/bg31/bfff7g29/7g13/bfffffffff7g13/bg21/eg26/eg16/beg29/eg17/eg23/bffeg1",
  "5/bfffffffbg17/efffffbg14/bfffffbg30/7fffffff7g21/3fffff7g76/bffbfbg54/affbffaffffbfff",
  "ffffbfffbffffffefffffag11/e7g16/effffff7f7ffb3g28/ebffffeg17/eff7g29/7g50/bffbg13/bfff",
  "bfbg114/eg23/eff7g17/7ffffffffeff7ffffffffbffffbfffffffbf3g11/efbfffffff7f7g11/eg33/7f",
  "7g170/efffffag11/ag29/ag17/bg11/afffffbg149/ag35/bbfffffffeg33/bfffbg24/eg59/eg16/bfff",
  "fffeg120/bg35/3fbg11/bg272/eg11/effbg15/bg19/bg21/bffffeg41/e7f7g26/e7ffffeffffffffeg3",
  "8/eff7g116/bg36/7fffff7ffffbff7g20/bffbffffffffbg26/bffffffffbg30/7fffffff7ffffffffb7g",
  "10/bff3g15/bfbfffff7g23/6fbg21/7g49/bfffbfbfff7g11/bffffffffefffffeg23/bfffffeg14/bfbg",
  "27/bfbeg98/eg11/7g20/bffffbg21/bg11/7g13/bg33/7ff"]

/-- Packed bitset 66 in the quad geo3r04pos y certificate. -/
noncomputable def certificateQuadGeo3R04PosYMask66 : Nat := sunMask% [
  "g111/6g46/bg20/bg14/bg48/7ffff7g24/7g23/7g16/bg11/7ffffffeg21/7ffffeffffff3fffffbbffbe",
  "bg11/bbg10/73bffffbg15/efbffbbfeg15/bfbeffffeefffffffffbbfffffbbg21/bfbffffffffbffaffb",
  "fbg15/bg26/7g22/bg81/bffbffffeeg50/bfbbffeffffbfffffffbbffbbffffbbfffffbg12/7g11/7g16/",
  "b3g52/bfffffbg26/7g10/bffbg36/bffbg10/bffbg122/62g23/7fff77g12/7g11/7g10/bffbf77ffff33",
  "g14/bffffffffebfbfff6fffffeg21/7g11/7g172/efffffeg11/efffffeg29/eg23/eg155/ag35/bbg41/",
  "bbffbbffffbg18/e7fffbg25/33ffbg13/3bffbf77fffe77g14/bffffffaffffbg114/ebbfffffffffeffe",
  "g16/bffbf33bffffffffeg24/333ffffbffbg20/eag22/eg10/bfffffbfbg58/abffffffffag29/effffbg",
  "11/bg17/bffffffbg11/bg17/efffffebg10/effbg15/bfffffbg13/bg21/bffffeg12/bg16/eg11/e7f7g",
  "26/efffffeg47/eg113/afefffbfbg18/effffffffeg11/efffffag23/bfbbffffffffbfbfffffffffafab",
  "g20/b73ffffff7g29/7ffffffffb73fffffffffbf33g15/bfbg29/ag77/bg17/bffffffffeg22/bffffffb",
  "fffffag14/bg31/beffbfbg92/eg47/7fffffbffbffffffff7ffffff7g13/bg33/bff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R04PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R04PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R04PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R04PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R04PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R04PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R04PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R04PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R04PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R04PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R04PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R04PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R04PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R04PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R04PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R04PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R04PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R04PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R04PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R04PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R04PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R04PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R04PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R04PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R04PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R04PosYMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R04PosYMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R04PosYMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R04PosYMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R04PosYMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R04PosYMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R04PosYMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R04PosYMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R04PosYMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R04PosYMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R04PosYMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R04PosYMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R04PosYMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R04PosYMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R04PosYMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R04PosYMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R04PosYMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R04PosYMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R04PosYMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R04PosYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R04PosYMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R04PosYMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R04PosYMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R04PosYMask48
private noncomputable def m47 : Nat := (sunMask% ["g3240/"])
private noncomputable def m48 : Nat := (sunMask% ["g3240/"])
private noncomputable def m49 : Nat := certificateQuadGeo3R04PosYMask49
private noncomputable def m50 : Nat := certificateQuadGeo3R04PosYMask50
private noncomputable def m51 : Nat := certificateQuadGeo3R04PosYMask51
private noncomputable def m52 : Nat := (sunMask% ["g3240/"])
private noncomputable def m53 : Nat := (sunMask% ["g3240/"])
private noncomputable def m54 : Nat := (sunMask% ["g3240/"])
private noncomputable def m55 : Nat := (sunMask% ["g3240/"])
private noncomputable def m56 : Nat := certificateQuadGeo3R04PosYMask52
private noncomputable def m56c0 : Nat := certificateQuadGeo3R04PosYMask53
private noncomputable def m56c450 : Nat := certificateQuadGeo3R04PosYMask54
private noncomputable def m57 : Nat := certificateQuadGeo3R04PosYMask55
private noncomputable def m57c0 : Nat := certificateQuadGeo3R04PosYMask56
private noncomputable def m58 : Nat := certificateQuadGeo3R04PosYMask57
private noncomputable def m59 : Nat := certificateQuadGeo3R04PosYMask58
private noncomputable def m60 : Nat := certificateQuadGeo3R04PosYMask59
private noncomputable def m61 : Nat := certificateQuadGeo3R04PosYMask60
private noncomputable def m62 : Nat := certificateQuadGeo3R04PosYMask61
private noncomputable def m62c0 : Nat := certificateQuadGeo3R04PosYMask62
private noncomputable def m63 : Nat := certificateQuadGeo3R04PosYMask63
private noncomputable def m64 : Nat := certificateQuadGeo3R04PosYMask64
private noncomputable def m65 : Nat := certificateQuadGeo3R04PosYMask65
private noncomputable def m66 : Nat := certificateQuadGeo3R04PosYMask66
private noncomputable def m67 : Nat := (sunMask% ["g3240/"])
private noncomputable def m68 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [20090, 94356, 136949, 36322, 25332, 154042, 38719, 76650, 230852, 35127, 118931, 20341, 47600,
    203203, 145174, 8299, 31732, 51768, 48376, 51158, 118949, 150910, 185594, 203227, 20502,
    36552, 29097, 214118, 95147, 70159, 79609, 33490, 8607, 224087, 248223, 249733, 206574,
    271502, 204535, 673, 27353, 59462, 39284, 129310, 293026, 173467, 180604, 165497, 192725,
    163268, 52424, 1567, 9192, 9307, 60015, 1020, 70789, 218206, 9183, 82273, 76873, 9733, 27535,
    205903, 9863, 151114, 121644, 231949, 84774, 213101, 243901, 70869, 25941, 92529, 1144,
    144452, 222679, 46223, 92726, 197208, 39675, 247954, 184086, 36601, 70689, 203492, 228312,
    104209, 204570, 77047, 282536, 9787, 33321, 118196, 59853, 154775, 123140, 52881, 85455,
    163302, 150957, 83002, 110171, 194212, 59764, 122339, 77019, 104511, 128242, 9280, 1047,
    38772, 47219, 31713, 36494, 308130, 33263, 80557, 189852, 107486, 75978, 70754, 27563, 3096,
    81961, 47410, 35637, 80819, 249269, 142539, 29159, 142240, 151241, 168900, 71806, 151249,
    107620, 110488, 198962, 86826, 93088, 60606, 263751, 91544, 246050, 61047, 280330, 48793,
    243999, 257581, 48625, 131315, 138356, 237590, 110903, 1865, 10517, 110827, 219554, 96166,
    35317, 157672, 112077, 185788, 123995, 59585, 197023, 143046, 50165, 258742, 10079, 124225,
    296494, 232084, 92504, 92516, 72544, 145985, 4829, 181917, 104628, 10896, 136292, 239400,
    27612, 146771, 80855, 95216, 147474, 83533, 94609, 222393, 120401, 61406, 122401, 235020,
    122104, 199064, 246237, 118274, 186015, 40164, 173940, 61504, 29589, 84960, 110841, 104580,
    276504, 96305, 110860, 199215, 26233, 10678, 131456, 107633, 245425, 61599, 224559, 230477,
    23254, 23367, 194276, 111420, 75456, 40250, 23481, 224742, 78101, 211272, 117254, 175676,
    22668, 124445, 62535, 61688, 22014, 185942, 175357, 151654, 102150, 199336, 13535, 143488,
    105423, 252518, 261251, 83385, 85693, 40462, 60904, 60571, 100638, 53183, 60959, 212113, 2245,
    136312, 48778, 259149, 40153, 146866, 122359, 232048, 190592, 119800, 10176, 37297, 248302,
    154991, 152180, 116923, 197090, 53710, 216417, 100792, 63119, 229352, 34136, 229581, 124898,
    169337, 118760, 54816, 269299, 189233, 12053, 276744, 40262, 3909, 189836, 206429, 3965,
    55236, 13896, 152236, 236959, 182293, 33866, 163689, 129807, 175534, 81028, 243904, 87342,
    107680, 36005, 30520, 259625, 152317, 145034, 124473, 72848, 120561, 205931, 206666, 116687,
    103476, 13976, 22773, 124807, 259322, 46440, 46452, 62834, 97608, 253399, 97630, 62852, 11582,
    77745, 71614, 111222, 224980, 97700, 78272, 257187, 4655, 83912, 188403, 55748, 21919, 11235,
    87201, 48016, 94680, 163565, 248804, 254092, 184187, 163457, 122634, 55137, 199268, 217955,
    46326, 108952, 77297, 123244, 96585, 4990, 4209, 111687, 249801, 155285, 295217, 175705,
    111151, 62618, 49646, 193264, 62649, 143075, 63485, 105348, 173531, 223432, 46175, 12818,
    190626, 112672, 63661, 138859, 87155, 169180, 41839, 83920, 103539, 138892, 13730, 37843,
    228360, 228298, 231473, 95312, 80888, 232418, 83714, 2785, 152441, 203634, 86727, 105425,
    41090, 216377, 199395, 112059, 97771, 225089, 23754, 292887, 101058, 97848, 240602, 241032,
    254122, 239547, 289117, 225172, 320881, 91790, 139301, 320898, 319459, 269451, 223847, 186228,
    101128, 64655, 299919, 214774, 245702, 282581, 320912, 320930, 276161, 232753, 14600, 105912,
    204363, 238057, 249228, 159390, 263927, 307732, 237195, 298701, 310777, 232822, 299060]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [65009, 200377, 188564, 176252, 311704, 109183, 301900, 47832, 318164, 152892, 108220, 301679,
    132691, 244891, 148071, 290253, 314776, 236493, 176357, 296554, 225710, 237227, 200499, 14920,
    23983, 23991, 159774, 302222, 65633, 186546, 98684, 312497, 268607, 233041, 106346, 15044,
    320945, 293226, 231586, 203728, 108336, 282944, 320975, 106400, 193903, 65859, 84264, 109418,
    42609, 320982, 15136, 139722, 94410, 240303, 31033, 103714, 5938, 320999, 88082, 319149,
    46608, 92643, 144266, 133125, 81428, 266963, 88139, 66092, 293262, 286118, 321010, 190794,
    56167, 261985, 130041, 298052, 225913, 222247, 310259, 66340, 218520, 312904, 75673, 119300,
    298411, 84354, 186898, 66541, 285490, 56586, 274794, 239978, 318649, 197806, 140235, 304695,
    190847, 276439, 272743, 80086, 310511, 220371, 153090, 130117, 207557, 197292, 298216, 155621,
    308174, 153227, 266329, 258209, 88729, 315861, 258232, 113467, 204503, 283159, 246962, 16205,
    321026, 121000, 155768, 240907, 121032, 279366, 275056, 259972, 126388, 88905, 233709, 302105,
    226451, 128603, 226477, 319238, 78655, 321045, 113591, 7127, 113652, 228600, 126480, 301360,
    278545, 299424, 126512, 89047, 283300, 238664, 242981, 81589, 161166, 126617, 126665, 182789,
    189483, 312980, 57013, 318292, 228630, 231781, 113971, 281055, 187434, 252239, 304047, 57468,
    273663, 134215, 44159, 283090, 51148, 122906, 126886, 187620, 245064, 134396, 68013, 265503,
    80144, 260181, 302144, 321066, 75734, 281208, 119537, 321073, 290710, 264689, 84612, 226995,
    17334, 302914, 177693, 303665, 264795, 297322, 279973, 266565, 161750, 292362, 285110, 157287,
    114730, 247369, 68310, 231659, 44688, 293664, 129248, 114879, 285234, 284083, 179911, 260915,
    319321, 127191, 306511, 273177, 210307, 260342, 301818, 235668, 120157, 57970, 68525, 68568,
    17863, 24803, 258534, 44844, 190656, 321100, 127251, 177994, 318102, 316024, 321110, 321123,
    161967, 278857, 99049, 18066, 321147, 219060, 300117, 321162, 188019, 239766, 253499, 298265,
    179978, 24840, 168564, 156107, 118877, 99378, 281298, 321177, 115265, 196069, 106952, 183321,
    78981, 320397, 285938, 255901, 190415, 297888, 202765, 127692, 81757, 247709, 311550, 241156,
    127737, 178368, 290112, 234548, 284550, 35009, 27186, 307650, 108434, 196151, 320703, 279397,
    319436, 234580, 234595, 291785, 307676, 251647, 183367, 49377, 183380, 282423, 192527, 90893,
    303631, 315653, 180162, 321189, 210901, 173583, 227904, 288187, 296780, 171635, 69551, 247845,
    293892, 127990, 293911, 221511, 49418, 104111, 272165, 69715, 271764, 241671, 100088, 297547,
    69781, 150675, 315945, 321209]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [39, 58941, 27246, 25243, 92289, 28276, 20099, 115849, 69922, 25434, 25469, 69949, 58960, 51631,
    165411, 203145, 129777, 48291, 91141, 47153, 277974, 8238, 228164, 203166, 206550, 184421,
    51604, 207919, 27284, 192647, 58997, 224065, 82269, 70102, 217489, 240404, 184033, 32870,
    25816, 142198, 393, 28453, 198505, 33522, 52764, 74717, 28446, 228206, 142811, 82801, 218171,
    118657, 91159, 25386, 25448, 181794, 59392, 28540, 102678, 102565, 79239, 59839, 21651, 59092,
    47213, 71099, 1896, 80516, 283221, 218096, 50895, 249176, 47283, 110062, 75997, 978, 123797,
    82934, 33668, 116161, 94503, 245991, 116237, 151168, 224114, 49980, 71685, 131126, 52635,
    70469, 165799, 181592, 287157, 54712, 50323, 13675, 151055, 198699, 52394, 60375, 52471,
    52845, 213638, 181843, 75094, 47232, 119832, 21077, 181869, 75198, 157735, 22248, 294006,
    61005, 131223, 10387, 244442, 40122, 208079, 260669, 3510, 216403, 55845, 124919, 147035,
    77573, 107861, 87026, 29954, 27445, 29412, 39588, 1386, 21367, 145636, 244784, 31913, 173770,
    1551, 52934, 151202, 52816, 145658, 228870, 96219, 22217, 93560, 288997, 77868, 228895,
    204994, 194410, 85753, 171983, 152003, 216323, 71841, 116427, 61432, 71417, 244449, 119150,
    240569, 138575, 63871, 40739, 111658, 61657, 50123, 105286, 138746, 236185, 116735, 41115,
    208235, 49847, 129618, 4553, 41612, 120849, 272280, 83944, 62980, 36561, 48732, 997, 45815,
    93047, 70903, 39546, 1368, 20848, 294281, 137048, 91523, 60700, 3149, 151828, 142523, 60878,
    10891, 158164, 53240, 29529, 63057, 50963, 29566, 71866, 50980, 48764, 53504, 271516, 22400,
    82288, 204676, 166710, 91451, 85956, 163525, 229339, 72039, 193368, 26790, 3927, 29873, 13320,
    54043, 179128, 181039, 143850, 87311, 263430, 232572, 23561, 26904, 158425, 163968, 79471,
    208314, 39038, 63558, 141684, 12810, 4530, 72363, 287543, 32573, 75569, 73058, 23692, 86792,
    208247, 120844, 112018, 3036, 232355, 63699, 214528, 291893, 284312, 254231, 159355, 306798,
    317063, 306806, 105957, 176201, 321227, 179466, 317090, 291946, 214897, 137495, 138056,
    200729, 132960, 31007, 5897, 235903, 209258, 191948, 160099, 190131, 139757, 15441, 300714,
    312280, 299380, 277705, 166320, 292049, 160548, 318229, 321235, 201485, 302119, 238568,
    155786, 76429, 31172, 113617, 174377, 117707, 161044, 56974, 272975, 258345, 262501, 318678,
    282170, 179811, 7708, 24649, 222078, 128716, 44731, 114981, 318758, 202249, 90279, 58227,
    296393, 34874, 115128, 162220, 290230, 19816, 305936, 107391, 120246]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [20139, 79167, 25260, 115777, 204295, 8150, 8386, 20877, 102557, 20523, 153978, 45736, 49933,
    33968, 75918, 115935, 100350, 28778, 143030, 93417, 9662, 736, 26040, 110005, 32886, 81933,
    110155, 130388, 122290, 81991, 138272, 123888, 86990, 147149, 242252, 118374, 101048, 75046,
    22191, 107556, 110141, 9412, 9847, 48425, 26547, 305204, 146108, 214081, 199181, 165760,
    34127, 303755, 229417, 206173, 204927, 190777, 278163, 318448, 136394, 321250, 43870, 272887,
    117686, 318482, 270204, 275412, 149313, 277197, 198326, 161975, 295549]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [51551, 79167, 8121, 8150, 140, 8191, 59033, 115935, 150804, 153978, 241832, 20523, 49933, 8386,
    75918, 217095, 110155, 32920, 9662, 81991, 736, 26040, 121685, 123867, 107569, 235716, 216444,
    178979, 145371, 53130, 22191, 110089, 26451, 291303, 154094, 146738, 29190, 146108, 214081,
    123888, 165760, 303755, 244029, 12249, 229417, 130885, 87141, 190777, 318448, 236904, 270204,
    252190, 295549, 202721]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [51551, 75777, 79167, 74586, 115777, 51967, 272305, 8322, 8386, 244571, 92354, 153978, 59640,
    141189, 217095, 137999, 893, 32920, 9662, 49933, 26038, 1112, 92404, 26049, 26073, 70946,
    163250, 86976, 151605, 178979, 145371, 110141, 231971, 9847, 52181, 76183, 151480, 86873,
    229417, 194089, 122641, 278163, 236904, 296164, 308709, 15819, 275085, 197347, 134246, 218901,
    275412]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [51551, 25260, 75777, 74586, 115777, 203175, 20146, 84, 8146, 8322, 115935, 92354, 272305,
    59640, 206330, 20877, 137999, 150791, 75918, 93417, 28421, 736, 26040, 217095, 1112, 92404,
    151147, 26073, 70439, 71322, 86976, 118374, 29987, 145371, 107556, 81933, 110141, 9847,
    110124, 48425, 1787, 144475, 297689, 129450, 151605, 111625, 122641, 236904, 56621, 43870,
    275085, 140543, 317702, 275412, 149313, 156276]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [51551, 39, 92289, 20099, 28276, 79167, 8121, 69922, 35553, 25469, 165411, 51631, 27284, 59033,
    69949, 58960, 277974, 203188, 140, 228164, 51604, 224065, 76931, 217489, 82269, 303, 58997,
    184033, 70102, 26038, 74717, 393, 153978, 70424, 38757, 82236, 82801, 229192, 123764, 109821,
    141189, 8322, 49933, 142198, 81941, 100257, 21420, 39815, 79217, 39798, 102678, 80516, 217095,
    52635, 95974, 283221, 32920, 94503, 59999, 151168, 49980, 20832, 168068, 310104, 119832, 9662,
    29412, 997, 47213, 198699, 50895, 26049, 21367, 70674, 224114, 138188, 52181, 48732, 59839,
    249176, 121685, 110062, 39902, 71218, 53130, 978, 100416, 1484, 52764, 181592, 287157, 277951,
    13675, 224139, 100403, 52394, 60375, 31913, 75997, 213638, 27690, 39553, 91340, 102847,
    145658, 165799, 60254, 893, 137046, 10387, 49600, 75414, 85949, 216403, 268553, 54712, 138575,
    102085, 34156, 100842, 29873, 232444, 41747, 55389, 208235, 130885, 83944, 30670, 249717,
    60109, 178979, 39588, 21651, 1386, 93047, 71099, 192705, 39546, 1199, 168769, 20848, 104616,
    151828, 35296, 288997, 131380, 146738, 198087, 197068, 11744, 61323, 71841, 71305, 244442,
    50980, 116872, 116431, 206777, 136602, 2456, 154709, 185353, 29610, 82288, 33567, 288711,
    85956, 80653, 23392, 147035, 11471, 40650, 229417, 239436, 179301, 120844, 120863, 62980,
    269339, 118657, 36561, 21668, 9667, 145371, 77809, 173770, 1551, 52934, 102824, 76848, 231971,
    308513, 283525, 60878, 10891, 291303, 204994, 214273, 216323, 230459, 138270, 123888, 181687,
    185120, 198109, 247968, 111264, 166710, 157866, 11295, 53104, 276317, 91451, 199017, 86309,
    102940, 138631, 12249, 3927, 55286, 80959, 236796, 23518, 96531, 87030, 56007, 75005, 75569,
    73058, 23692, 278163, 261682, 268773, 64682, 159355, 306796, 280562, 176116, 236904, 186419,
    246481, 232832, 287584, 159510, 321227, 200714, 31007, 235903, 209258, 272254, 139757, 189355,
    209307, 299681, 312891, 308709, 15563, 216650, 239990, 229898, 279261, 7003, 317815, 226614,
    255033, 321265, 321287, 252019, 314278, 287951, 264590, 318691, 49861, 313116, 295916, 318665,
    58227, 252190, 106755, 229053, 296011, 78960, 257361, 202721, 99608, 156288, 305936, 251864,
    219025]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [91141, 20457, 115849, 8150, 203166, 203145, 91159, 150804, 277985, 165, 142811, 48291, 28453,
    95864, 247940, 203296, 123867, 33668, 20523, 20759, 258823, 145636, 1598, 9102, 23338, 193476,
    107861, 82877, 151055, 47283, 154364, 107569, 294002, 61432, 71417, 271715, 30228, 216444,
    144538, 214485, 261653, 50323, 51441, 218096, 52845, 71685, 21157, 96048, 22191, 70469,
    207955, 228870, 21077, 156442, 124144, 83445, 151895, 268530, 154094, 228895, 53240, 146041,
    29529, 146108, 135330, 271516, 261586, 224403, 48854, 111339, 119150, 11887, 86001, 199078,
    244029, 77573, 41771, 263430, 83194, 56018, 63558, 116735, 87141, 32573, 214622, 284312,
    64874, 176201, 317804, 201485, 76429, 218407, 228645, 135711, 270204, 318678, 185475, 238963,
    193649, 34954, 120248, 20003]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [20137, 38691, 231873, 203166, 115849, 115880, 150804, 277985, 240403, 95864, 135781, 213065,
    35587, 203145, 20523, 525, 247940, 59066, 258823, 71195, 145636, 1598, 166601, 33668, 147018,
    128999, 165, 59092, 206321, 77368, 47283, 91490, 1614, 70469, 207955, 60269, 271715, 110946,
    30228, 230911, 232455, 231352, 51441, 8433, 29430, 21157, 52670, 22191, 36189, 163250, 51460,
    156442, 151385, 169504, 155124, 208141, 228893, 116818, 29529, 61950, 229119, 135330, 271516,
    21947, 48854, 129919, 11887, 244031, 193476, 205093, 40682, 214485, 244767, 116735, 50323,
    5897, 31015, 170154, 226582, 135817, 283956, 270204, 217436, 276225, 234314, 318715, 120248,
    20003]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [75777, 38691, 74586, 240403, 39178, 115880, 118606, 203145, 213065, 247940, 145254, 154805,
    33668, 206321, 47186, 71199, 32768, 9102, 110946, 147018, 128999, 35587, 85138, 55796, 10731,
    230911, 205093, 249195, 232455, 41771, 83194, 8433, 92404, 29430, 70917, 52845, 21157, 52670,
    36189, 163250, 21077, 151385, 228893, 229119, 203583, 135330, 11195, 21947, 129919, 185842,
    117006, 185881, 244031, 217181, 242173, 214485, 204864, 244767, 180470, 13345, 272280, 64874,
    292715, 46586, 319057, 285213, 31015, 215010, 201485, 251113, 177900, 302704, 213267, 193649,
    120248, 20003]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [58941, 75777, 74586, 91141, 203166, 115849, 203145, 8238, 207919, 47153, 142811, 28453, 92404,
    145636, 137999, 33668, 91159, 218096, 228895, 271715, 10731, 116502, 30228, 216444, 244031,
    249195, 261653, 192647, 47283, 52845, 123884, 163250, 21077, 268530, 29529, 274220, 146108,
    203583, 129859, 271516, 55796, 48854, 111339, 119150, 185842, 240439, 77573, 263430, 13434,
    63558, 116735, 37823, 284312, 321301, 176201, 138056, 5897, 31015, 201485, 218407, 258345,
    243093, 57642, 318678, 34874]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [51551, 58941, 25292, 75777, 79167, 8121, 35553, 69922, 20272, 74586, 27284, 58960, 51631,
    203145, 92354, 58997, 74620, 82236, 31788, 82269, 49498, 142198, 393, 74717, 49933, 184033,
    192647, 141189, 136056, 59564, 122030, 145215, 142811, 52032, 39368, 244571, 70424, 123764,
    38757, 70342, 26021, 35587, 8322, 25609, 91159, 217095, 39815, 28712, 178979, 59999, 81941,
    26049, 20832, 91354, 79217, 48470, 91330, 32920, 28453, 92396, 92404, 213638, 27690, 1199,
    102847, 137999, 9662, 181869, 192705, 154594, 70745, 110257, 222183, 33668, 21077, 198699,
    249178, 10054, 151168, 71218, 100416, 52635, 145565, 110144, 80493, 154584, 31913, 224114,
    52605, 52845, 145658, 257431, 116427, 49600, 75414, 107670, 118661, 52394, 21651, 60375,
    76835, 110062, 173770, 71099, 21267, 163250, 74754, 50963, 71841, 151480, 203583, 236577,
    169293, 246358, 248149, 185091, 116502, 91451, 29877, 205093, 204878, 78130, 83215, 137359,
    297714, 4463, 105453, 21668, 1386, 1551, 71685, 59606, 52896, 151377, 35296, 288997, 145741,
    83470, 218741, 155137, 291303, 29190, 2173, 216323, 230459, 244442, 71866, 246083, 116904,
    2436, 261508, 29610, 82288, 166710, 156774, 55796, 10731, 85949, 112093, 216403, 246368,
    185393, 95542, 299145, 214419, 54712, 102081, 244031, 242173, 236796, 249195, 188365, 13385,
    121520, 131677, 112446, 86639, 40975, 298635, 147279, 41046, 223627, 147686, 239950, 41530,
    46487, 175760, 62957, 37823, 103059, 62980, 5126, 54235, 47397, 70891, 145371, 156840, 28739,
    20848, 173798, 102041, 137228, 221657, 194224, 2067, 152036, 48764, 118691, 53504, 40496,
    181687, 129859, 26608, 110791, 122377, 246255, 185842, 37362, 86001, 55906, 72039, 166235,
    11471, 48135, 240439, 217181, 194089, 189954, 80738, 263430, 26849, 49028, 86713, 154191,
    147338, 96829, 282860, 141684, 2937, 23692, 120844, 37788, 37807, 13711, 120849, 272280,
    55661, 203483, 3079, 186354, 191640, 236904, 261931, 186419, 176166, 219957, 264006, 219977,
    311650, 132593, 308574, 258906, 321322, 106387, 176503, 142747, 138056, 47551, 254548, 176515,
    308681, 321332, 246615, 294356, 153063, 317566, 139757, 117460, 296164, 321352, 125892,
    281479, 215245, 126182, 285553, 316004, 310306, 201485, 279261, 16483, 321370, 267412, 321265,
    187348, 73802, 281032, 113901, 257642, 243093, 255216, 44193, 287951, 210097, 114525, 187600,
    57784, 262580, 285053, 302657, 114669, 262618, 234129, 307287, 272059, 171025, 143443, 149702,
    255520, 321391, 121178, 177870, 206933, 267589, 261373, 278771, 313116, 219136, 215816, 8044,
    252190, 99074, 296011, 270772, 106916, 257361, 202719, 216784, 181449, 290107, 268261, 251668,
    271437, 251688, 315740, 135225, 58835, 216224]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [39, 92289, 20099, 28276, 165411, 277974, 203166, 203188, 8238, 47153, 51604, 91141, 207919,
    224065, 218171, 33474, 228164, 51804, 303, 100210, 218096, 76931, 59839, 52764, 51830, 51967,
    50895, 26073, 52934, 53130, 978, 59640, 287157, 224775, 151605, 997, 47213, 1112, 121685,
    21367, 47283, 39902, 52816, 165799, 116161, 80836, 50980, 138575, 111469, 263464, 229417,
    261653, 70102, 27445, 36561, 9667, 93047, 123884, 893, 181592, 137046, 151368, 131804, 151869,
    10891, 34004, 10935, 29529, 274220, 206777, 285090, 247968, 111282, 47387, 53104, 85956,
    80653, 111339, 62102, 100842, 3927, 40650, 23518, 79420, 203631, 87030, 208235, 122641, 75569,
    83944, 159355, 246481, 321227, 235903, 299681, 186645, 15819, 317815, 255033, 197347, 258345,
    57642, 68407, 58227]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [39, 92289, 20099, 28276, 165411, 277974, 203188, 51604, 224065, 39178, 303, 218171, 47186,
    228164, 51804, 118606, 59033, 48439, 229192, 85138, 109821, 997, 47213, 50895, 9684, 52764,
    95799, 32768, 1112, 21367, 53130, 21157, 138188, 119832, 228893, 55389, 71199, 36561, 29412,
    59839, 70674, 39902, 70917, 39553, 1484, 27589, 165799, 116111, 131806, 80836, 266287, 50980,
    116872, 120103, 85956, 40650, 229417, 286374, 232434, 55286, 214485, 208235, 13690, 100403,
    45814, 9667, 118215, 93047, 26073, 52930, 102824, 52670, 60254, 36191, 231971, 236060, 893,
    181592, 137046, 49991, 60926, 96108, 110451, 146738, 116818, 71305, 291324, 229119, 51359,
    46043, 206777, 145828, 285090, 247968, 21947, 11295, 100387, 230244, 129919, 218118, 100842,
    117006, 3927, 80959, 80983, 23518, 62337, 12318, 87030, 75005, 83944, 109108, 246481, 292715,
    200714, 235903, 299681, 56292, 265709, 15813, 317815, 226614, 251113, 164877, 58227, 213267,
    202721]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [31648, 28365, 39178, 51778, 27317, 150803, 75851, 164, 150939, 207919, 85171, 118606, 123727,
    92331, 27379, 25669, 51804, 100210, 52105, 59657, 9252, 85138, 120314, 59385, 51755, 26073,
    92715, 121741, 95799, 70055, 1112, 9524, 50904, 60255, 9914, 102628, 217038, 211198, 51967,
    71199, 32768, 198630, 207960, 70606, 110451, 52813, 70917, 154359, 53130, 21157, 27589, 59640,
    36191, 116111, 212310, 154867, 3267, 116818, 46043, 247968, 100387, 232135, 100842, 237094,
    117006, 55286, 151605, 151698, 263811, 237021, 246313, 119072, 45815, 118215, 39902, 70942,
    59714, 47630, 1356, 151206, 84847, 52816, 76856, 224176, 893, 104557, 145696, 96108, 3260,
    138534, 147463, 26547, 71305, 229119, 51359, 206777, 32844, 40187, 261098, 230382, 241434,
    11296, 230244, 129919, 11921, 269149, 144541, 3927, 80928, 80983, 103362, 146371, 63900,
    48181, 104942, 100709, 77761, 78248, 37830, 182352, 199412, 102207, 123503, 292715, 264030,
    238074, 305340, 233160, 15237, 106556, 108383, 56300, 194844, 321402, 56638, 220517, 233620,
    302447, 76408, 226614, 113941, 295437, 305668, 140866, 177797, 277295, 217431, 221130, 213267,
    297501, 255945]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [39, 20099, 203166, 203188, 8238, 51778, 27317, 47153, 164, 150803, 91141, 51830, 207919, 85099,
    51901, 33474, 85138, 51804, 236035, 100210, 52105, 218096, 92715, 51604, 27379, 9252, 102628,
    51967, 36561, 59640, 52816, 207960, 224775, 151605, 146371, 13434, 1112, 50895, 198630,
    203259, 47283, 93371, 154359, 26073, 137811, 1495, 22180, 74747, 165799, 208024, 168976,
    110800, 10166, 232135, 237094, 286374, 63586, 199386, 71210, 50904, 52813, 70942, 74854,
    52934, 47630, 1356, 123884, 107556, 137048, 60700, 60747, 169515, 169227, 173734, 274043,
    80836, 10935, 124592, 122386, 50001, 51359, 144499, 157932, 32844, 230382, 152175, 10783,
    318441, 230244, 111339, 304479, 269149, 263464, 80983, 79420, 4957, 79434, 55448, 122641,
    83349, 78252, 75569, 199412, 172648, 208947, 264030, 235260, 320279, 15237, 66038, 204251,
    186645, 56300, 76408, 321413, 135924, 113941, 57562, 262501, 281093, 305668, 74082, 295676,
    68407, 58227, 221130, 213267, 294838, 294862]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [39, 58941, 75777, 20099, 69922, 58960, 20272, 203145, 102557, 184421, 51631, 25785, 84, 8238,
    203188, 92354, 203166, 47153, 51604, 74655, 85099, 32872, 91141, 207919, 51830, 213925, 28446,
    192647, 82269, 240404, 50739, 8322, 25448, 141189, 79239, 109857, 70102, 79225, 52105, 59564,
    27445, 38757, 59315, 102565, 244571, 142811, 8714, 217095, 85244, 218096, 92404, 51967, 39272,
    92396, 21651, 39815, 9987, 123835, 47232, 131109, 82656, 9847, 110124, 145509, 28453, 81941,
    50895, 10054, 151147, 48470, 26073, 33602, 294283, 100210, 36561, 1112, 39588, 145371, 26049,
    116237, 21367, 75046, 59640, 107556, 123821, 163250, 33668, 116161, 137048, 48417, 198699,
    52471, 74854, 71685, 71218, 39600, 52635, 52816, 1368, 123797, 137999, 266594, 287157, 39727,
    74754, 21077, 224152, 45815, 198630, 71099, 20836, 123884, 20848, 191006, 9435, 80493, 181592,
    118681, 208024, 216323, 261508, 110800, 143657, 100403, 50030, 203259, 49556, 52934, 39546,
    1356, 32792, 165799, 169515, 76183, 100495, 173734, 274043, 63057, 244442, 208079, 168976,
    2436, 224361, 318441, 75429, 224775, 77573, 151605, 55297, 77618, 83215, 111658, 77695, 50123,
    12810, 13675, 55661, 199412, 54235, 91159, 48732, 151168, 116341, 52845, 151202, 91523, 60700,
    75198, 189880, 91229, 60878, 145696, 131388, 145741, 169227, 80836, 10891, 158164, 194410,
    129831, 26547, 265525, 71866, 61432, 124613, 145800, 166209, 40122, 10166, 185393, 11366,
    240569, 54712, 172511, 263464, 86976, 143160, 36171, 249195, 81022, 104814, 279458, 156979,
    111089, 72187, 26904, 51021, 22730, 132075, 105301, 167265, 122641, 199744, 49847, 287543,
    37823, 22935, 120849, 272280, 172648, 26294, 198641, 76835, 35259, 31913, 28739, 96219, 1955,
    1991, 205916, 199144, 151869, 221657, 34004, 10935, 198043, 79703, 29192, 254038, 61948,
    29566, 152036, 288976, 122386, 246083, 48764, 50001, 304942, 116904, 189315, 10138, 244449,
    53576, 166660, 248149, 53595, 204184, 119821, 82288, 120531, 288797, 55796, 152175, 151587,
    230246, 111339, 216403, 299145, 304479, 296891, 193368, 244031, 48133, 199250, 54043, 181039,
    143850, 87311, 111625, 263430, 4957, 168497, 13434, 23561, 13442, 204927, 62630, 282780,
    55448, 116735, 141437, 63586, 41530, 4530, 129618, 4553, 101048, 55612, 147404, 75569, 208247,
    63699, 124861, 14058, 321435, 159355, 306798, 282604, 219929, 317063, 236904, 244098, 186419,
    235777, 321301, 219957, 236239, 176201, 258906, 176219, 317090, 280640, 139514, 5651, 291728,
    81374, 274079, 235260, 138056, 292739, 321332, 191948, 160099, 190131, 42642, 268675, 66038,
    296164, 186645, 256751, 113122, 125955, 56621, 15819, 31145, 318221, 264373, 187089, 254834,
    6846, 37990, 321245, 201485, 43868, 275085, 16269, 24529, 280244, 140543, 31172, 321413,
    279270, 113617, 117707, 321440, 255033, 135924, 89063, 321265, 187348, 281032, 299957, 183949,
    297220, 272975, 134246, 218901, 258345, 257642, 243093, 262501, 281093, 275412, 282170,
    123335, 317869, 222828, 300028, 313067, 140936, 157245, 187695, 308348, 177870, 206933, 74082,
    267589, 44731, 68407, 130259, 7959, 318758, 187960, 292407, 307315, 58227, 296393, 34874,
    252190, 222860, 213960, 290230, 262978, 24916, 202719, 221323, 216061, 216784, 197186, 181449,
    286351, 244717, 207776, 123402, 310095, 74279, 312096, 230191, 300407, 156276, 298869, 315740,
    150588, 150622, 156324, 268725, 58868, 216228]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [51551, 25260, 165411, 20146, 25243, 47958, 74586, 203175, 27284, 115777, 25434, 20220, 28276,
    115849, 230873, 58997, 184033, 8146, 8519, 224031, 28421, 272305, 48291, 393, 198505, 74717,
    47213, 249176, 150791, 76899, 107861, 29987, 20474, 25513, 217489, 20877, 47727, 47283, 70903,
    49980, 1896, 36642, 102678, 1075, 74950, 118769, 208235, 41162, 118661, 71210, 59839, 145636,
    213638, 81933, 52180, 52247, 228870, 181869, 288997, 157735, 71322, 75338, 3510, 166710,
    268346, 240439, 3927, 218007, 79434, 4962, 141666, 83349, 120844, 62980, 4683, 5126, 98199,
    285279, 139757, 15441, 283774, 272842, 238568, 317702, 187600, 44744, 289638, 271154]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [51551, 165411, 277974, 79167, 25434, 74586, 203175, 27284, 115849, 224065, 48291, 58997,
    206330, 8519, 82236, 184033, 74717, 142198, 198505, 393, 32920, 8386, 28553, 33474, 1075,
    27379, 47213, 249176, 978, 91330, 1199, 145658, 52181, 75414, 217489, 178979, 145636, 47283,
    49980, 110005, 100416, 137811, 52764, 59606, 228870, 288997, 77868, 83470, 147035, 78130,
    208235, 4683, 59999, 52394, 1386, 93047, 213638, 207960, 181869, 185746, 151368, 151377,
    131804, 157735, 2067, 10387, 274220, 50980, 116427, 129859, 260669, 49600, 166710, 85956,
    119150, 185842, 13790, 3927, 203631, 87026, 188365, 257182, 239950, 105453, 120844, 62980,
    5126, 264006, 225474, 321227, 285279, 294356, 139757, 56974, 267412, 317702, 57642, 126865,
    187600, 57784, 278771, 202249, 296011, 120246, 58835]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [51551, 20146, 20220, 51708, 74586, 203175, 164, 393, 51778, 150803, 28421, 82236, 236035,
    150791, 31788, 74717, 58997, 27379, 198504, 597, 9252, 184033, 25513, 142198, 33474, 36642,
    207960, 76899, 102628, 59606, 138194, 75414, 62957, 29987, 51901, 59999, 249178, 47283, 93375,
    102847, 22180, 110144, 110089, 288997, 81984, 83470, 91451, 12318, 175544, 118769, 188365,
    78138, 199386, 118661, 71210, 52394, 52580, 232079, 173770, 47630, 110390, 1495, 224176,
    181869, 224262, 291303, 237066, 75338, 51359, 174891, 285090, 152107, 49608, 166710, 10783,
    214419, 185842, 144127, 240439, 146371, 79434, 239950, 83349, 300613, 225474, 106387, 320279,
    294356, 153063, 302346, 139757, 283774, 6880, 57642, 187600, 44744, 187946, 296011, 294838,
    294862]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [25260, 25243, 165411, 25434, 20156, 28276, 20220, 47958, 203175, 115777, 198460, 464, 115849,
    80359, 48291, 49459, 230873, 224031, 150791, 198504, 28421, 109824, 8519, 20492, 150803,
    82236, 27379, 294340, 118661, 59143, 48485, 47213, 51778, 74709, 597, 26381, 122290, 20474,
    8405, 25816, 8452, 33474, 1896, 1075, 74950, 239950, 29987, 20877, 203332, 232079, 92804,
    31806, 93375, 217201, 36642, 22180, 52180, 123926, 118769, 131937, 83349, 41162, 51901, 32723,
    59258, 142843, 71210, 249176, 145636, 47727, 47283, 102408, 110062, 100350, 110005, 1057,
    110390, 1495, 145688, 81933, 93417, 224176, 75094, 207960, 60362, 61244, 224283, 1772, 222728,
    305204, 61391, 71322, 174891, 3555, 152107, 49608, 31871, 268346, 214419, 240439, 128443,
    12318, 175544, 79434, 121542, 62595, 118374, 22103, 147412, 2981, 4683, 98199, 5551, 172821,
    285279, 225837, 294356, 214950, 279591, 308770, 283774, 142989, 317702, 57642, 74012, 222051,
    141025, 271154, 276036, 227513]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [51551, 84750, 39155, 35553, 94356, 35587, 39178, 25320, 59020, 123727, 82236, 74620, 59033,
    35129, 28396, 204096, 165411, 92331, 192647, 118661, 144390, 49933, 141189, 8322, 118522,
    240403, 206321, 95147, 8433, 32723, 118606, 51667, 183634, 25669, 25721, 136056, 213527,
    293026, 157494, 39368, 248238, 48439, 50789, 123764, 85138, 100261, 224085, 95850, 70294,
    144165, 288315, 70342, 288396, 130991, 39256, 70424, 121667, 135781, 93047, 9684, 213638,
    192705, 27690, 110369, 52670, 70974, 52896, 60109, 116220, 102824, 102833, 204131, 110062,
    224114, 168769, 21420, 46221, 253928, 121741, 205903, 121644, 893, 33668, 71681, 21267, 95956,
    181886, 154594, 48581, 70745, 204626, 231949, 1386, 145658, 33201, 228240, 189037, 189859,
    10000, 83009, 151007, 154351, 81961, 192725, 32768, 38772, 70946, 52635, 84847, 110183, 60044,
    308130, 128233, 221553, 9435, 71199, 1043, 27589, 100618, 9192, 36191, 163250, 45792, 198699,
    47397, 21651, 21668, 184086, 100416, 1484, 21157, 151206, 178979, 249176, 1144, 76856, 283221,
    166601, 33263, 38914, 27498, 39667, 39902, 123785, 121685, 70917, 71099, 1199, 45814, 70869,
    52580, 91330, 59764, 151377, 137228, 35296, 77858, 76183, 29468, 96108, 138534, 10960, 11131,
    248795, 1020, 145957, 131362, 124225, 151828, 151241, 72529, 311383, 198928, 221657, 218741,
    304511, 146738, 116818, 204994, 120379, 208036, 33793, 75305, 10387, 32824, 257431, 30118,
    145828, 260669, 104580, 271271, 246255, 21947, 47474, 107633, 86873, 152180, 254006, 152205,
    85949, 230911, 274116, 62032, 29336, 55326, 78138, 13345, 163706, 23566, 112446, 13555,
    184613, 282860, 132043, 4741, 129195, 173798, 92504, 104628, 147463, 203429, 53504, 229119,
    48625, 181687, 138356, 281570, 10517, 157660, 169010, 11235, 163392, 204676, 47387, 208083,
    128341, 112093, 122530, 86309, 163435, 100842, 138631, 124921, 147035, 105182, 3965, 175339,
    93730, 107670, 163693, 204864, 41771, 105226, 87030, 191384, 13978, 12539, 266766, 315227,
    174952, 72273, 96706, 245047, 147686, 158479, 199744, 108071, 136274, 139061, 216377, 2952,
    86792, 120844, 87155, 182352, 4659, 56070, 278163, 218989, 56101, 135491, 203483, 284613,
    166614, 3416, 271891, 11802, 51359, 47659, 40203, 84960, 53595, 230382, 96129, 29646, 155278,
    11296, 129919, 278028, 11939, 82498, 248806, 136992, 237094, 189233, 128999, 93642, 144512,
    230766, 3732, 163903, 182149, 235066, 240439, 276746, 217955, 55286, 236796, 194310, 83754,
    13360, 179301, 12350, 263701, 72218, 152499, 128384, 11493, 143488, 172598, 147278, 112481,
    131998, 223627, 276064, 208356, 96765, 169653, 2941, 207021, 41120, 231352, 37788, 272280,
    83920, 62980, 124860, 228360, 216323, 48750, 71305, 118691, 71451, 46088, 22495, 32029,
    142701, 166736, 37362, 219661, 103203, 258867, 72075, 163635, 3677, 219668, 86485, 2593, 3726,
    228976, 54964, 41361, 278032, 55023, 138658, 13873, 80720, 76290, 55065, 11471, 194089, 87289,
    120588, 86639, 62816, 105409, 142590, 138892, 167368, 298492, 312419, 101058, 93865, 225172,
    320881, 223847, 97924, 144731, 266804, 164152, 299815, 284628, 230529, 219832, 246400, 231363,
    319361, 98032, 321465, 310889, 167418, 42023, 301097, 307712, 276114, 159216, 191578, 321480,
    274382, 321500, 186338, 299919, 311626, 245702, 64682, 225388, 105912, 238057, 290860, 203682,
    236904, 155409, 321516, 223139, 298701, 98286, 300622, 292715, 264030, 98303, 311480, 321521,
    317080, 311650, 65005, 105993, 321539, 14683, 169828, 87834]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [225710, 148189, 259458, 14920, 292621, 132772, 148281, 65702, 299158, 106346, 98722, 321556,
    46573, 81398, 272549, 148341, 193588, 298925, 170012, 42573, 282944, 321581, 176503, 142745,
    272586, 88008, 285213, 321332, 88073, 317566, 160051, 193726, 209283, 176618, 257472, 266963,
    302826, 217598, 268371, 88158, 299951, 24157, 15356, 263110, 317902, 56165, 282671, 66239,
    223748, 222264, 170351, 66293, 129535, 254655, 310263, 84292, 312902, 245252, 223988, 196599,
    250407, 42736, 314820, 164561, 42815, 321585, 309389, 278433, 196654, 144836, 6379, 230567,
    285488, 43136, 56638, 308792, 6572, 265709, 235850, 318742, 239990, 291139, 289350, 220519,
    321600, 136400, 222023, 265324, 262232, 250708, 302447, 140459, 276959, 316004, 67182, 38049,
    246926, 126269, 264526, 88855, 321026, 195259, 259959, 67240, 177364, 239672, 113591, 7127,
    275196, 211504, 67426, 226614, 283300, 287131, 215385, 238664, 187382, 31254, 174457, 183866,
    57003, 189483, 312980, 161201, 318639, 89156, 252035, 161575, 215521, 118424, 134215, 184765,
    134269, 50515, 182961, 297274, 314472, 243106, 164877, 314105, 16979, 256203, 293538, 190197,
    38257, 255244, 287951, 89768, 114453, 303216, 119494, 283499, 187595, 126865, 142064, 318691,
    189094, 321631, 300009, 215639, 262538, 262580, 285053, 44482, 121134, 305736, 127048, 279975,
    234155, 34816, 68329, 237373, 255623, 68355, 121178, 153633, 121194, 285696, 44709, 90182,
    284083, 267589, 179911, 319731, 321645, 57962, 294937, 321662, 127217, 114996, 251365, 129290,
    144971, 316717, 68568, 24803, 301487, 321664, 17897, 215824, 35810, 141139, 184357, 273247,
    118859, 90344, 38389, 171320, 247455, 115108, 299792, 253799, 219081, 171384, 106746, 103903,
    18293, 134838, 258639, 156107, 223895, 321681, 69074, 118478, 321711, 230138, 18772, 106903,
    284955, 78955, 257361, 104008, 18914, 282386, 271423, 318768, 234509, 90805, 298309, 212435,
    178303, 297888, 58625, 321714, 297501, 19401, 286362, 243794, 193185, 317326, 253374, 76629,
    268454, 45442, 282494, 107221, 222932, 292988, 253188, 203000, 321728, 221509, 128106, 128125,
    156288, 178781, 91060, 196300, 100102, 272259, 58835, 315949, 318585, 39136]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [39, 8121, 38691, 92289, 28276, 25471, 79167, 58960, 32251, 230852, 51604, 27284, 136949, 393,
    36322, 154042, 165, 81941, 214118, 140, 51661, 45736, 197999, 26038, 109765, 521, 31896,
    82269, 48376, 74717, 51768, 228164, 82206, 70159, 213065, 108736, 247940, 79298, 94435, 38757,
    249733, 76931, 79217, 49544, 142198, 31732, 31882, 153978, 184033, 275738, 154805, 277985,
    47186, 266588, 109821, 115880, 31913, 70684, 165799, 32920, 118949, 82801, 31765, 240925,
    77809, 163268, 20832, 168732, 546, 36561, 59999, 3096, 39553, 116131, 104209, 59845, 93390,
    21367, 988, 91490, 168068, 287533, 80444, 231971, 194212, 39233, 224139, 77368, 75997, 52930,
    35645, 9330, 52531, 169504, 151168, 52881, 1551, 156840, 118196, 52181, 107486, 143042,
    131806, 288997, 72544, 145999, 165731, 154683, 10161, 147018, 11995, 269299, 232455, 56009,
    208235, 29412, 245991, 52394, 70891, 60375, 92529, 49980, 59714, 228314, 145565, 60254,
    197023, 104616, 142240, 248351, 155124, 151249, 3267, 224421, 278052, 71841, 122104, 206777,
    2456, 251893, 110946, 82288, 219554, 248302, 75414, 11295, 157672, 120105, 230918, 240243,
    268553, 111420, 124898, 232214, 117006, 179099, 40650, 29873, 229417, 239436, 78101, 131677,
    169497, 4600, 75569, 120863, 30670, 269339, 25941, 70754, 145371, 173770, 71218, 59593, 52764,
    85455, 8966, 52768, 1567, 20848, 9981, 80560, 109565, 83416, 131380, 74911, 86163, 242001,
    155137, 10896, 110488, 128326, 93571, 198087, 61031, 61323, 230459, 2218, 50980, 61406,
    136312, 30096, 173840, 135982, 135330, 198109, 61504, 29610, 166710, 47361, 214298, 288711,
    30244, 228897, 216403, 62098, 34136, 105014, 112215, 277303, 297997, 188344, 3778, 248713,
    102963, 96491, 155018, 23481, 217181, 3927, 242173, 232434, 205093, 214485, 83714, 27873,
    108952, 180470, 87342, 111079, 2914, 12818, 252518, 111222, 29399, 130885, 87180, 83944,
    64253, 232616, 175888, 23776, 105733, 184159, 290847, 5318, 214812, 176116, 64874, 176166,
    264006, 319057, 125474, 94410, 139757, 170154, 133163, 225915, 170481, 250511, 321755, 281966,
    310306, 279439, 283827, 301360, 317815, 135817, 95433, 251113, 289495, 67701, 243147, 155868,
    264590, 234011, 114525, 321773, 284009, 142150, 319321, 313116, 306511, 302704, 255710,
    276225, 258534, 321783, 58231, 212831, 321162, 213267, 106755, 103911, 296011, 285938, 202721,
    135229, 293971, 305936, 91101, 120248, 251864]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [69872, 20099, 20090, 69922, 277974, 69949, 51631, 231873, 203188, 258823, 303, 217489, 70102,
    39798, 95974, 59066, 95864, 217095, 59462, 203203, 20523, 229192, 997, 59839, 1520, 27704,
    96000, 80864, 188403, 8316, 9307, 1107, 1325, 52424, 1598, 22191, 207955, 137046, 156442,
    296494, 151862, 198945, 245106, 244442, 232048, 111259, 111264, 10176, 61124, 276317, 118381,
    13675, 190626, 138859, 31007, 31015, 238185, 189355, 226582, 321265, 217436, 90247, 219025]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [69872, 217021, 20097, 69949, 168026, 231873, 51803, 123753, 48291, 74586, 20386, 92344, 20523,
    39227, 27704, 198681, 22191, 8316, 59066, 997, 102669, 39798, 145695, 96000, 189010, 70604,
    156442, 736, 9951, 9307, 39588, 1520, 21533, 70797, 38867, 1598, 74745, 82611, 91406, 198945,
    245106, 22347, 111259, 111264, 61124, 10731, 83565, 118745, 111466, 54976, 83176, 118381,
    191515, 315238, 256676, 184643, 6353, 226582, 321265, 217436, 79779, 307554]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [69872, 217021, 20097, 31648, 47078, 168026, 8190, 74586, 85171, 130481, 217038, 198494, 26310,
    20386, 70053, 39535, 102669, 21533, 27704, 38867, 91354, 145695, 189010, 252452, 266287, 8299,
    736, 48034, 108764, 52022, 247954, 1598, 74745, 28638, 82611, 236060, 146725, 145696, 163342,
    22378, 157640, 252497, 61124, 10731, 36888, 54976, 248319, 55115, 118381, 103539, 184643,
    236512, 88590, 217436, 79779, 79549, 296398]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [20099, 20090, 69922, 69949, 51631, 74586, 123753, 150910, 217489, 145174, 95799, 26310, 85171,
    248223, 91354, 39798, 203203, 8299, 229192, 27704, 49600, 217095, 52022, 59462, 9307, 39588,
    123140, 59839, 52424, 91475, 232048, 10731, 41747, 63661, 188403, 79609, 154775, 997, 47213,
    52845, 221570, 296494, 60926, 11744, 244442, 46043, 10176, 185788, 54712, 37352, 40634, 46326,
    40682, 80983, 249195, 190626, 138859, 105627, 219948, 91937, 103714, 321265, 49861, 296398,
    255901, 36119]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [69872, 39, 217021, 8121, 31648, 47078, 20097, 25471, 230852, 69995, 79167, 168026, 36322,
    27284, 74586, 32251, 8190, 81941, 214118, 74709, 98, 39227, 20386, 393, 198559, 8629, 154042,
    79298, 140, 51158, 33273, 109765, 94435, 277985, 70159, 74696, 26038, 108764, 228164, 266588,
    521, 31882, 52022, 32920, 82741, 736, 27704, 116131, 38867, 171871, 115880, 29412, 93390,
    39535, 102669, 1333, 118196, 252452, 194212, 109821, 21533, 988, 1598, 9097, 168046, 70990,
    189010, 70604, 70655, 27754, 118988, 131606, 20523, 224139, 1107, 60375, 75047, 70684, 49980,
    39553, 8966, 168068, 154813, 1567, 145695, 138162, 168732, 107486, 141478, 206025, 40025,
    119861, 61323, 252497, 75414, 11295, 157672, 222743, 34136, 105014, 232214, 117006, 12055,
    118381, 95481, 76088, 100403, 60015, 9524, 213357, 25941, 145371, 50899, 71218, 59593, 52652,
    85455, 1647, 240800, 91490, 74745, 20850, 60254, 231971, 83416, 151862, 146725, 145696, 96084,
    60926, 72544, 242100, 104573, 128326, 93571, 151956, 83497, 156881, 121438, 223508, 13032,
    61406, 208061, 50001, 240988, 2272, 216394, 30096, 206777, 157640, 135982, 253982, 53662,
    47361, 131457, 184076, 10731, 123967, 147018, 36888, 288711, 199783, 83565, 55913, 86451,
    30332, 192841, 271288, 53799, 277303, 212998, 41335, 37409, 297997, 54976, 3788, 76282, 96489,
    5062, 232305, 12818, 87180, 120863, 199943, 175888, 219766, 132242, 184643, 237319, 170198,
    139863, 296746, 281966, 6353, 310306, 161147, 251113, 142150, 217436, 319321, 321799, 17808,
    103796, 58227, 79549, 296398, 212831, 227303, 253624, 58257, 74454, 48285, 285193, 91101,
    120248]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [25260, 28276, 231873, 51803, 92289, 58960, 28487, 59392, 184033, 211142, 82815, 59052, 49544,
    52531, 20668, 198681, 20832, 80888, 269299, 208235, 79217, 8316, 198494, 59066, 20400, 48368,
    47203, 163268, 1520, 35645, 228314, 52768, 80444, 145999, 198945, 34004, 163342, 245106,
    230459, 50980, 118628, 221823, 294236]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [28276, 231873, 51803, 92469, 92289, 28487, 28508, 82815, 184033, 74561, 70131, 211142, 59052,
    49544, 70053, 20668, 77368, 142844, 198681, 20832, 91354, 165469, 243948, 80888, 269299,
    208235, 8316, 198494, 59066, 48368, 59158, 35655, 47203, 145413, 35637, 9393, 165799, 34004,
    231992, 245106, 50980, 232055, 222402, 111466, 221823, 238318, 294236, 202343, 68687, 262728,
    174801, 234804]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [231873, 51803, 92475, 28508, 82815, 269029, 74561, 70131, 9393, 8316, 70053, 20668, 142844,
    198681, 91354, 165469, 173697, 243948, 112099, 124898, 95799, 59158, 95182, 35655, 145141,
    48034, 1512, 138217, 109962, 118215, 36650, 218676, 269258, 145999, 231992, 266287, 245106,
    11144, 144499, 232055, 222402, 119141, 103121, 3857, 237960, 66404, 321818, 238318, 271845,
    202343, 68687, 262728, 174801, 234804]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [28276, 231873, 92289, 58960, 184033, 217038, 52531, 74561, 70053, 77368, 59158, 95182, 59999,
    198681, 20832, 91354, 52768, 165799, 243948, 80888, 269299, 208235, 95799, 8299, 79217, 48368,
    48034, 109962, 145413, 35645, 228314, 9330, 96302, 145999, 231992, 224421, 163342, 266287,
    230459, 50980, 124898, 225915, 238318, 294236, 36090, 68687, 213267, 268220, 234804]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [69872, 25292, 217021, 20124, 8121, 31648, 51571, 69995, 25481, 74561, 8190, 228164, 168026,
    109765, 92988, 29099, 184936, 82741, 20386, 8299, 33273, 188998, 74586, 109821, 245079, 8629,
    28508, 269029, 25609, 25855, 198559, 140, 51946, 521, 26310, 277987, 31765, 175176, 217103,
    118547, 25624, 20502, 26021, 171832, 95481, 59158, 31882, 39227, 49498, 108764, 52022, 102376,
    9393, 145078, 71046, 110257, 28407, 145005, 235877, 21457, 95799, 70053, 213357, 70942, 27704,
    240800, 70990, 168732, 217038, 48034, 39535, 52605, 218177, 221570, 171871, 279485, 219294,
    120676, 20523, 95182, 93390, 102669, 230674, 1335, 70608, 70655, 181869, 224421, 259507,
    61277, 242027, 136610, 119861, 13032, 22764, 175747, 76088, 9524, 247954, 109962, 92462,
    21533, 48468, 52921, 82945, 59585, 116793, 171947, 52652, 38867, 141224, 74745, 145695,
    107486, 4822, 48619, 231992, 128326, 21772, 138272, 278052, 151952, 297682, 266287, 83529,
    11743, 206043, 240988, 241916, 10138, 144499, 243948, 217514, 122377, 252497, 184076, 37352,
    163592, 222743, 135872, 230719, 86687, 253456, 231506, 77739, 175592, 138851, 13688, 249306,
    100403, 60375, 31713, 109995, 39540, 145413, 53128, 91354, 85455, 8966, 1647, 91475, 9097,
    248660, 60838, 185828, 189887, 145696, 60926, 80847, 197029, 207825, 151885, 189732, 242001,
    171887, 3267, 285291, 93571, 239400, 269291, 199471, 163342, 53329, 40062, 121424, 22378,
    11144, 11782, 46043, 206777, 157640, 237590, 203583, 266622, 135982, 163812, 91567, 188326,
    47361, 100333, 10731, 111297, 10797, 155004, 147018, 261586, 36888, 119141, 112099, 86388,
    84996, 105014, 191333, 112215, 214350, 86451, 119883, 30332, 277303, 213365, 237715, 37409,
    297997, 3778, 76282, 284805, 137345, 87044, 104205, 48181, 86080, 183761, 22818, 12679, 22062,
    104942, 105425, 182229, 163775, 5062, 147391, 123474, 108646, 111996, 271921, 122660, 37155,
    119072, 71657, 208764, 103607, 132252, 184647, 316809, 237319, 312474, 15364, 321828, 296153,
    259745, 66404, 262073, 281935, 82353, 238318, 281966, 187183, 321853, 113442, 262294, 173034,
    223775, 321863, 292863, 241202, 181623, 250952, 95433, 195385, 123508, 302657, 243287, 302262,
    234225, 321799, 202131, 321874, 321898, 74301, 192523, 222923, 210940, 273723, 251746, 157458,
    268220, 128036, 74440, 48285, 285193, 123702, 171751, 234804, 269023]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [20097, 47078, 28276, 32251, 79167, 92354, 393, 211198, 51158, 74717, 79298, 8425, 27284, 81941,
    240925, 277756, 154584, 58997, 266578, 115880, 214118, 736, 26038, 47622, 988, 75089, 85501,
    224139, 29412, 45941, 168068, 52768, 168046, 118196, 128242, 40025, 22329, 230459, 248149,
    112077, 232214, 70159, 94435, 59225, 59999, 52394, 70754, 75047, 49980, 71218, 52531, 33321,
    141478, 173808, 92516, 96084, 72544, 145999, 83497, 156881, 310453, 41200, 222393, 47464,
    253984, 53662, 11295, 157672, 55913, 54976, 158591, 62753, 137280, 118381, 87180, 120863,
    175888, 219766, 105614, 254945, 296272, 251113, 142150, 217436, 17808, 251688, 154483, 156261]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [20091, 47078, 20097, 32251, 20265, 33424, 47102, 79167, 91159, 154042, 74709, 736, 32288, 8425,
    27284, 115880, 81941, 79825, 277756, 29412, 214118, 26038, 224139, 142844, 229210, 51158, 988,
    168068, 40025, 50001, 112077, 20955, 1512, 138217, 82923, 27730, 154813, 20850, 165469, 9570,
    276703, 141478, 96084, 145999, 242100, 53204, 310453, 216394, 2302, 232055, 96307, 253984,
    224388, 37331, 23267, 55913, 281604, 40975, 122640, 87180, 175888, 310306, 271230, 251113,
    17808, 156261, 163102]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [20091, 47078, 92354, 33424, 47102, 20265, 27317, 75851, 91159, 183656, 39404, 79167, 184033,
    32288, 184055, 79825, 52105, 145181, 8425, 229210, 145518, 211198, 8810, 168068, 122320, 1619,
    59935, 222393, 281364, 248149, 284263, 102920, 257285, 20955, 59999, 92410, 84874, 26094,
    27730, 168336, 154813, 36492, 3234, 240142, 50190, 40025, 22329, 11065, 29540, 122484, 216394,
    2302, 75352, 77242, 29589, 232055, 22477, 112182, 124898, 55913, 224605, 97630, 203457,
    122640, 103539, 112059, 285456, 88666, 254945, 73759, 271230, 264794, 297342, 129250, 267600,
    156261, 183543]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [20091, 51804, 92354, 33424, 47102, 20265, 75851, 91159, 32762, 25369, 20341, 184033, 74717,
    85171, 58997, 81941, 79825, 52105, 32688, 51755, 156840, 311446, 211198, 50904, 1551, 168068,
    1619, 52768, 59935, 154584, 248149, 189947, 110996, 197679, 257285, 138873, 20955, 59999,
    154771, 92404, 36599, 228314, 59606, 26094, 27730, 168336, 9570, 75118, 33321, 173808, 145999,
    175257, 3234, 22329, 146836, 29540, 122484, 222393, 216394, 75352, 47464, 22477, 185788,
    124898, 203457, 96829, 259648, 103539, 36826, 13772, 105614, 105627, 254945, 73759, 271230,
    161097, 264794, 309206, 46751, 47578]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [8121, 31648, 92289, 25292, 28276, 58960, 230852, 109765, 92354, 74586, 164, 28365, 76650,
    27284, 81941, 393, 82269, 79217, 26310, 214118, 20341, 8299, 217038, 51768, 74717, 31788,
    142198, 95799, 31732, 48376, 25609, 203203, 184033, 85171, 70789, 211198, 36601, 168336,
    122030, 59999, 266578, 20502, 26021, 52022, 20745, 52605, 58997, 70053, 49498, 240925, 35645,
    91354, 116111, 217095, 48468, 104209, 52531, 168446, 59845, 128242, 163268, 45941, 91475,
    156840, 27535, 282536, 110257, 151114, 154584, 154775, 10054, 151168, 1551, 221570, 70990,
    39815, 71022, 35232, 130481, 137999, 75089, 236060, 222183, 240481, 212310, 154683, 93390,
    21533, 71218, 145695, 28638, 222627, 75118, 189852, 71806, 10896, 224421, 151952, 168110,
    75414, 37590, 70891, 60375, 60119, 228314, 52768, 1567, 171871, 122339, 33321, 181869, 173808,
    145999, 3267, 228368, 266287, 91544, 83529, 120676, 10138, 232048, 248149, 157672, 112077,
    147018, 232214, 55236, 78103, 182293, 131901, 22638, 175747, 4601, 118649, 138851, 37830,
    13688, 185989, 92404, 9524, 247954, 53130, 107486, 80560, 32507, 142240, 60926, 72544, 155137,
    29190, 297682, 163342, 2173, 129961, 230459, 71841, 222393, 11161, 206777, 203583, 61504,
    110827, 122377, 219554, 166710, 248302, 10731, 61599, 23254, 185788, 155004, 261586, 216403,
    194276, 37352, 34136, 124898, 54816, 117006, 135872, 86451, 117136, 124355, 102963, 23481,
    217181, 13900, 199268, 236955, 27873, 2785, 80738, 12318, 131677, 137359, 137280, 41046,
    147391, 252518, 120863, 122660, 52394, 70754, 118215, 173770, 59593, 74747, 219294, 9280,
    301024, 258742, 29159, 144603, 151249, 291303, 110488, 92565, 95224, 22329, 146836, 122091,
    291324, 48778, 40496, 46043, 237590, 54453, 266622, 110903, 185120, 11195, 166673, 166559,
    237603, 37297, 116923, 214419, 63125, 163457, 2473, 13206, 2513, 265393, 54864, 61616, 313502,
    303785, 158560, 107806, 37409, 100901, 188344, 248359, 3809, 221631, 3876, 55115, 205093,
    80983, 3995, 189954, 249195, 87342, 48181, 86713, 86080, 253399, 104942, 147338, 96829, 62852,
    4463, 123474, 11589, 271921, 169180, 103539, 102207, 166808, 35767, 105593, 105627, 139331,
    184643, 316809, 200146, 193523, 159390, 166876, 219948, 176166, 219957, 264006, 166925,
    132593, 186435, 94410, 91937, 103714, 170100, 320999, 319149, 15261, 125544, 5981, 112736,
    226019, 56292, 15596, 246708, 281935, 222777, 6270, 170481, 125892, 201034, 140235, 266329,
    233620, 153321, 316835, 140548, 301360, 33126, 161147, 161166, 95433, 251043, 281032, 289495,
    283090, 255216, 275442, 302657, 114669, 114730, 143443, 247369, 227068, 177797, 142150,
    114888, 269184, 321100, 235937, 31437, 210412, 296398, 321162, 213267, 115171, 296011, 80189,
    234466, 251688, 99902, 296780, 293911, 268220, 231388]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [39, 20099, 38691, 69922, 79167, 51604, 140, 51631, 154042, 145174, 224065, 36322, 51661,
    203145, 168004, 184936, 248223, 49544, 546, 70159, 277985, 115880, 247940, 39233, 38757,
    36561, 32920, 82801, 31765, 39553, 20832, 168068, 60254, 189887, 29412, 123140, 165799,
    194212, 143046, 55796, 232455, 63661, 228164, 109821, 79601, 245991, 213357, 31913, 70674,
    49980, 27704, 52652, 52424, 25996, 287533, 80444, 21077, 246207, 76212, 11295, 120105, 22477,
    208235, 37823, 87180, 118949, 150910, 91175, 521, 52845, 52881, 52764, 231971, 9981, 288997,
    85693, 107620, 278052, 93571, 263751, 61406, 135330, 268553, 105014, 277951, 72062, 112244,
    3778, 244031, 48135, 232434, 46326, 214485, 108952, 56009, 190626, 75569, 83944, 188403,
    263927, 106408, 5938, 66003, 170154, 209307, 288871, 251113, 47841, 58227, 78981, 255901,
    202721, 150675, 319991]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [69872, 39, 217021, 79167, 32251, 51604, 8190, 51571, 36322, 92988, 140, 277985, 59158, 95182,
    70159, 198559, 33273, 184940, 20386, 48034, 26038, 82801, 25624, 150920, 32920, 108764, 31765,
    115880, 1335, 168068, 52544, 60254, 168732, 51946, 29412, 39535, 102669, 27704, 145565,
    168046, 287533, 11743, 61031, 13032, 61323, 251893, 11295, 22477, 109821, 521, 245991, 70674,
    49980, 82945, 39553, 20832, 52652, 38867, 231971, 189887, 288997, 145696, 92516, 189732,
    165731, 278052, 93571, 156881, 41200, 136610, 22378, 157640, 217514, 199783, 268553, 80888,
    105014, 269299, 277951, 3778, 208235, 75569, 87180, 37155, 119072, 232616, 321919, 257791,
    225915, 82353, 321920, 281966, 282725, 251113, 234281, 68687, 58227, 313121, 268724]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [20091, 20124, 217021, 140, 8190, 51571, 29099, 45736, 51804, 168004, 109821, 184936, 79601,
    76783, 25481, 150910, 277987, 108736, 32688, 75851, 52105, 217073, 85204, 150920, 28407,
    25624, 1335, 100361, 224167, 51755, 49839, 118966, 85501, 22378, 95182, 102376, 48034, 70942,
    82945, 47622, 171947, 224178, 311446, 55796, 115880, 59158, 39535, 145413, 9097, 100442,
    74873, 118309, 136610, 71410, 188326, 36888, 2743, 214485, 55306, 117242, 103362, 214373,
    62807, 249306, 228164, 521, 76092, 213357, 144452, 166092, 92462, 47434, 39540, 52652, 25996,
    194187, 9981, 246207, 143042, 189887, 145696, 154867, 80847, 189732, 171887, 278052, 242027,
    41200, 11743, 13032, 138337, 135982, 243948, 169293, 217514, 154937, 54558, 241434, 47361,
    46096, 22477, 119141, 268553, 105014, 105128, 54028, 62308, 62353, 79419, 282766, 104205,
    71165, 86687, 172609, 183761, 147678, 112520, 307572, 182229, 163775, 259648, 55661, 36826,
    37155, 119072, 105614, 132252, 304512, 314317, 279600, 321402, 84399, 193042, 311078, 187183,
    113442, 262294, 173034, 223775, 282725, 243287, 321874, 313466, 18860, 222113, 268261]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [20124, 75777, 79167, 51571, 8190, 29097, 203145, 168004, 25481, 118949, 145166, 150939, 150910,
    145174, 75851, 92988, 198559, 76783, 85204, 248223, 52105, 28712, 163183, 150912, 9252, 79609,
    25624, 123140, 70942, 236930, 51804, 51755, 247940, 120314, 1112, 145565, 49835, 22378, 91159,
    95182, 70159, 35654, 52845, 154359, 20832, 92715, 224178, 60255, 145594, 85501, 9914, 80557,
    311446, 143046, 194224, 76212, 55796, 91175, 39535, 213357, 52424, 194187, 74865, 246207,
    154867, 53181, 208146, 120103, 244031, 214485, 117242, 103362, 259648, 63661, 23692, 37807,
    97728, 30627, 55661, 228164, 1443, 36494, 207960, 118309, 142539, 1754, 71293, 157640, 118274,
    243948, 169293, 261098, 241434, 10697, 79406, 22477, 224403, 105014, 169337, 72063, 112244,
    46326, 83714, 108952, 62353, 146371, 71165, 46452, 237021, 112520, 307572, 246313, 41098,
    190626, 37823, 37155, 119072, 123503, 263927, 261931, 314317, 106400, 246615, 5938, 106556,
    133163, 279600, 225913, 194844, 321402, 193042, 126182, 213749, 282725, 140845, 321942, 57970,
    84731, 78981, 268261]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [20091, 51543, 25292, 20124, 31648, 8121, 123727, 51571, 8190, 168004, 228164, 164, 92354,
    76648, 51804, 28365, 20341, 20265, 25481, 184033, 168026, 75851, 95139, 45767, 20386, 245,
    144390, 95799, 8299, 217038, 70053, 59158, 95182, 32723, 118598, 51755, 188998, 211198, 29099,
    150939, 224085, 79634, 76783, 25669, 25624, 20967, 157494, 39370, 245630, 52105, 109847,
    130375, 32284, 25855, 35232, 70942, 36599, 166502, 92462, 60119, 49835, 224167, 33263, 36191,
    48468, 59606, 36650, 9524, 10054, 21277, 36494, 194187, 224178, 110257, 116111, 135318,
    151114, 145594, 52252, 52273, 178979, 47622, 45941, 39540, 9183, 27589, 8966, 145328, 189037,
    52605, 218177, 75130, 47397, 213357, 50904, 237027, 76972, 154351, 52813, 84847, 27758, 59999,
    101684, 110183, 247954, 31713, 102833, 91354, 168336, 21420, 168819, 145695, 110444, 291303,
    221701, 163342, 11131, 248795, 271891, 169267, 208146, 243948, 103345, 3950, 175331, 219692,
    111213, 108646, 4601, 208252, 103539, 55661, 118215, 104557, 124582, 142539, 1726, 40435,
    41178, 145696, 29468, 155137, 3267, 231992, 21772, 147463, 136226, 110595, 284786, 222393,
    47756, 11144, 118701, 241916, 11782, 75352, 46043, 206777, 189978, 157640, 138358, 237590,
    61970, 231470, 116432, 266622, 54467, 77259, 144499, 213664, 110903, 129353, 122377, 248149,
    54558, 108844, 249286, 96156, 47474, 96166, 55796, 10731, 86344, 129976, 81972, 306458,
    130437, 55892, 269149, 234968, 291663, 104789, 29376, 276744, 236955, 3995, 27875, 117242,
    103362, 223073, 23548, 204864, 146371, 188365, 77618, 175575, 80033, 61801, 142590, 78248,
    235611, 102184, 231352, 41559, 139061, 97700, 73041, 112676, 271921, 36826, 249306, 119072,
    124122, 124570, 71657, 207374, 60792, 144595, 60838, 154867, 173808, 1754, 102780, 242001,
    166192, 242116, 1764, 285291, 269291, 138293, 120379, 254040, 119861, 3416, 2196, 120690,
    71410, 30118, 29589, 11815, 107543, 155278, 45872, 166710, 131440, 154741, 46096, 85949,
    111297, 230479, 23254, 185788, 61145, 265558, 111348, 216417, 166720, 62079, 111372, 11969,
    191441, 214419, 205075, 163435, 110996, 117006, 12078, 296904, 124315, 22600, 299017, 13360,
    4137, 121520, 172586, 13976, 130006, 23617, 224918, 63963, 246159, 48181, 237021, 62807,
    120798, 147678, 97630, 104942, 203457, 96829, 263246, 257285, 174013, 4463, 239950, 63613,
    4564, 120844, 37823, 49123, 37155, 13772, 72384, 49591, 61169, 60858, 10842, 263181, 48619,
    83033, 151952, 206043, 71126, 61391, 291324, 246083, 229278, 40157, 157660, 249631, 230382,
    37297, 224341, 22477, 123967, 163525, 230257, 86309, 229386, 119883, 2743, 143075, 246275,
    22764, 257740, 111846, 169115, 152499, 87044, 73022, 22062, 256292, 124992, 315720, 290312,
    109016, 239528, 97857, 129484, 315777, 109053, 14186, 319459, 132252, 64655, 249202, 81315,
    193523, 204363, 159390, 166866, 108663, 257867, 236458, 203682, 5447, 264030, 240841, 311480,
    311650, 232822, 282786, 105993, 314317, 132593, 186435, 106421, 51273, 141884, 98842, 289236,
    170045, 65859, 125392, 233160, 91937, 321955, 317566, 276282, 133137, 144804, 101185, 261963,
    170198, 321828, 174267, 139790, 164529, 271333, 181247, 176631, 139863, 259745, 122704,
    186908, 321402, 125951, 294017, 84399, 205414, 287797, 294166, 283748, 137663, 207058, 235413,
    236362, 15800, 24326, 113278, 220517, 311078, 220571, 262236, 88703, 120972, 88778, 177299,
    321861, 16217, 164706, 76408, 88907, 247050, 56795, 303176, 228583, 239674, 241202, 181623]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [43988, 285303, 187293, 305488, 129069, 73759, 188931, 247099, 255047, 161099, 226661, 282725,
    95433, 307962, 251120, 299966, 272976, 135692, 321969, 57607, 187557, 255216, 244690, 257411,
    134334, 273007, 305668, 140866, 126865, 303241, 302657, 114669, 127048, 292341, 309206,
    149737, 177765, 153633, 121194, 251311, 277295, 284083, 142148, 278756, 78801, 315646, 180544,
    321658, 134777, 267600, 202237, 255723, 260414, 292399, 316719, 68584, 314172, 293820, 304402,
    321681, 205839, 292830, 69074, 210674, 150029, 230638, 24899, 230641, 121314, 150063, 227538,
    104008, 321996, 184290, 288880, 221307, 127672, 234509, 294838, 234540, 322001, 297501,
    154475, 306199, 247779, 210940, 99916, 306236, 247845, 128087, 162985, 251847, 135267, 231388,
    203058, 256596, 239348, 58835]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [75777, 35553, 28396, 58997, 74586, 204096, 118661, 31788, 49935, 82236, 35587, 118526, 74620,
    31732, 26310, 20439, 32688, 192647, 8322, 142198, 79609, 145166, 92331, 223961, 203203,
    248223, 82741, 28712, 20502, 50789, 35129, 85171, 27467, 25609, 85138, 74717, 74594, 217118,
    20745, 48376, 49498, 27317, 141224, 9252, 70424, 154359, 71022, 282536, 60255, 249178, 52301,
    308130, 121741, 224140, 1551, 71681, 151206, 110253, 38914, 189859, 163250, 212310, 189852,
    181869, 76092, 154775, 59764, 39902, 92715, 76856, 231949, 9920, 145285, 154584, 71199, 39535,
    39755, 45927, 144452, 93371, 27690, 228314, 100618, 236930, 222183, 21102, 22378, 78103,
    30627, 45792, 70871, 52394, 1199, 52896, 151007, 116818, 83529, 71293, 100333, 147035, 158396,
    199274, 22638, 175747, 259641, 105453, 259648, 118649, 2952, 138873, 74808, 21668, 163268,
    1443, 100416, 156840, 137228, 151249, 311375, 194224, 224421, 53181, 172214, 266287, 137307,
    143800, 48793, 229098, 40496, 51359, 181687, 203583, 129859, 32844, 40187, 217514, 261098,
    110827, 196938, 75414, 157672, 10260, 155004, 261586, 244031, 166235, 158382, 144541, 46326,
    80983, 62353, 55326, 214373, 12328, 78138, 62433, 249516, 248745, 143502, 131998, 112520,
    147686, 41530, 72332, 108071, 132043, 83920, 63699, 117449, 37847, 123503, 1043, 1386, 70754,
    49556, 9059, 52768, 74747, 28739, 143046, 155088, 258742, 151352, 173798, 203506, 35296,
    145999, 83470, 221657, 189049, 143056, 158176, 61277, 142880, 92565, 95216, 22329, 29222,
    40469, 52997, 271244, 229119, 47657, 259528, 10138, 110513, 110791, 146911, 194245, 180418,
    11824, 166559, 237603, 184345, 152201, 116923, 11296, 10797, 230911, 224403, 46119, 230244,
    32029, 234947, 124898, 63125, 97106, 48133, 240439, 55137, 205093, 249195, 112446, 151698,
    62816, 72273, 185521, 105409, 208356, 307572, 105425, 246313, 41098, 51046, 207021, 37807,
    41807, 34404, 203483, 238049, 307732, 273545, 264006, 257447, 190046, 176503, 142747, 182590,
    305340, 65976, 246647, 117460, 122679, 310263, 15596, 194844, 285488, 56621, 6502, 303957,
    308792, 315851, 265709, 201034, 279698, 43590, 266329, 235640, 133768, 220719, 259959, 240907,
    321047, 285039, 161044, 16501, 284690, 210060, 282129, 283090, 258372, 321942, 142064, 285053,
    121929, 247369, 255520, 227108, 114743, 202024, 262647, 255633, 303301, 187856, 267589,
    204019, 114923, 90247, 296011, 45019, 285139, 196069, 234466, 255878, 58593, 288566, 45129,
    181449, 202755, 268261, 296780]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [115854, 165449, 8433, 58960, 39178, 82269, 203145, 240403, 141189, 79217, 94364, 25332, 150910,
    27379, 81941, 36427, 70342, 154594, 205903, 9662, 91159, 26021, 136056, 85204, 213638, 70789,
    59853, 150803, 51901, 245079, 142843, 110369, 26073, 53130, 39815, 231964, 145509, 107486,
    49944, 36552, 52354, 198699, 21533, 71218, 91330, 21157, 104209, 122339, 33338, 81961, 214118,
    135850, 92396, 1020, 45814, 92404, 21651, 173770, 71099, 35645, 52635, 29115, 110451, 146738,
    206030, 29190, 152036, 189310, 55906, 232305, 199386, 97728, 192725, 1112, 39667, 76835,
    116311, 232079, 102400, 224114, 70917, 1567, 145658, 59935, 9280, 137159, 142868, 198829,
    104628, 146763, 199471, 53279, 75305, 36771, 26547, 48778, 169293, 61504, 247968, 248302,
    239382, 129919, 248806, 11966, 100842, 237094, 2695, 193360, 63267, 55968, 13320, 36171,
    217955, 107670, 194089, 108952, 182192, 87030, 83754, 83215, 12351, 137359, 116713, 2941,
    252518, 175760, 190626, 63661, 87155, 205259, 236904, 261931, 166925, 106400, 321332, 319149,
    108383, 24157, 250321, 320508, 27971, 286729, 140235, 143359, 201485, 279261, 122825, 31254,
    183866, 164910, 307287, 315092, 46751, 68568, 118478, 80189, 318563, 293911, 49418, 104111,
    298531]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [217021, 165411, 33424, 109765, 240403, 183656, 165449, 74561, 206321, 141189, 94356, 8433,
    59033, 39178, 95481, 85204, 521, 81941, 26021, 48034, 136056, 154594, 52022, 70342, 26094,
    184936, 20955, 205903, 59845, 213638, 110369, 1335, 39815, 252452, 107486, 230459, 130967,
    49944, 91159, 245079, 192705, 91330, 21157, 100361, 100442, 253928, 70745, 60109, 116220,
    93390, 32768, 1020, 92404, 21651, 21533, 82945, 171947, 52635, 52652, 240800, 204131, 145658,
    33321, 52170, 118309, 11665, 146738, 216394, 285326, 282766, 137359, 197679, 77731, 158479,
    192725, 110062, 71099, 20979, 71218, 145413, 53128, 35645, 1484, 1614, 9097, 46221, 52656,
    9570, 59935, 219294, 253946, 181974, 29159, 104573, 3234, 54269, 128326, 83497, 199471, 53279,
    242027, 120676, 224301, 152036, 240988, 48778, 34025, 154937, 53595, 263198, 188326, 47387,
    40596, 129919, 248806, 142701, 237094, 179100, 105128, 193360, 63267, 55187, 147070, 217953,
    55286, 214485, 83754, 37590, 263701, 147278, 183761, 12679, 276064, 184613, 163775, 62852,
    190626, 87159, 129195, 109642, 236904, 98303, 317080, 166925, 249553, 24157, 31075, 15718,
    233500, 193042, 311066, 187183, 209700, 223775, 122825, 275196, 250952, 305687, 321631, 44482,
    243287, 46751, 321874, 313466, 255835, 18827, 239801, 222113, 150105, 318768, 293911]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat := [8093]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [8093]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [69872, 217021, 47102, 33424, 165411, 25369, 74620, 28396, 59033, 35129, 94356, 204096, 74586,
    32688, 49935, 48494, 8433, 183656, 95481, 118526, 102571, 154515, 91159, 79825, 184936, 20955,
    8322, 145141, 192620, 20502, 8629, 70294, 52022, 136056, 269029, 39178, 74561, 36431, 26310,
    25609, 192647, 59083, 49944, 206321, 49498, 48034, 308130, 36735, 121741, 38914, 145181,
    82741, 8386, 211909, 244420, 28784, 107486, 92331, 1335, 171947, 52652, 141224, 100618,
    145005, 221570, 151007, 21102, 9489, 59764, 240800, 26094, 76856, 59935, 70608, 181869,
    235716, 129409, 158479, 76092, 77363, 39535, 92410, 109962, 49556, 47434, 52921, 100416, 1191,
    151206, 38867, 46221, 204131, 219294, 11665, 50190, 146738, 248677, 77207, 180263, 53400,
    116404, 29540, 22378, 240988, 243958, 184066, 32029, 224605, 179100, 86451, 143488, 175747,
    72273, 231506, 12679, 77739, 122213, 199744, 259648, 216377, 83920, 117449, 71199, 21218,
    93390, 1043, 45814, 249176, 138217, 38772, 198716, 39902, 217203, 75065, 82945, 71681, 102824,
    84874, 145466, 1484, 118242, 27730, 91475, 1614, 9097, 52656, 52896, 9570, 178998, 311375,
    60926, 80847, 3234, 54269, 116818, 93571, 143056, 172207, 61277, 199471, 180631, 297682,
    22329, 242027, 266287, 29222, 11743, 40090, 120676, 50947, 169237, 199054, 3448, 51359,
    203583, 10138, 223679, 47464, 40187, 110791, 217514, 53595, 116489, 284263, 47387, 116923,
    10797, 155004, 261586, 62032, 129919, 112099, 11939, 175441, 248806, 234947, 29724, 136992,
    191333, 63125, 189233, 128999, 135872, 112215, 152544, 86687, 62816, 232287, 197679, 232289,
    183761, 276064, 105409, 152621, 254096, 147686, 105425, 184613, 93516, 163775, 51046, 155360,
    123474, 111996, 2952, 132043, 87159, 34404, 218261, 83366, 228360, 228301, 310868, 256751,
    31075, 125644, 66185, 285456, 15603, 84294, 88666, 43590, 187183, 265324, 252886, 204488,
    209700, 160706, 316258, 259959, 133803, 293440, 285039, 275196, 271230, 44482, 121134, 243287,
    264794, 44709, 46751, 267589, 179911, 227198, 320429, 157458, 183543, 315949]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [74717, 58997, 25320, 118661, 85171, 165449, 102376, 521, 20745, 70342, 59020, 130967, 163250,
    231949, 31732, 223961, 51946, 35553, 245079, 224140, 1020, 70745, 214157, 154771, 9059,
    192705, 228314, 145658, 222183, 70655, 102924, 137345, 61830, 141189, 60109, 21651, 45927,
    1551, 27690, 1443, 52635, 52768, 25996, 154584, 27498, 145999, 4822, 138534, 219339, 122484,
    71293, 224301, 235015, 77242, 30213, 241434, 36888, 124898, 237094, 128384, 112520, 307572,
    169180, 138873, 123503, 129195, 291889, 103607, 105627, 304512, 24157, 310263, 266329, 211504,
    247369, 321799, 321645, 268261, 268220, 19823, 123095]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [47078, 79167, 140, 25320, 32288, 118661, 141189, 521, 82236, 184055, 79194, 130967, 70745,
    214157, 163250, 145518, 51946, 229210, 71046, 231949, 35553, 8810, 1020, 91340, 156829,
    145658, 71293, 214230, 137345, 60109, 121685, 47220, 27704, 27498, 70655, 4822, 138534,
    278052, 239398, 219339, 203534, 11065, 122484, 224301, 165516, 271445, 77242, 135982, 212142,
    36888, 141512, 105014, 112192, 102924, 128384, 172598, 5062, 122640, 2941, 129195, 103607,
    310263, 312902, 262073, 322028, 211504, 321799, 202131, 8051, 268220]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [8093]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [8093]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [8093]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 30 m54 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [8093]
private theorem eq55 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, 4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [75777, 58960, 82236, 76648, 164, 51778, 20457, 118661, 245, 141189, 236035, 142198, 27379,
    198504, 100210, 48376, 150803, 145166, 203203, 29097, 45767, 79609, 74709, 91159, 74598,
    51901, 81941, 25833, 49498, 82269, 32723, 28453, 59284, 33310, 181794, 39488, 204535, 59418,
    33465, 154002, 168675, 84810, 8668, 51967, 39272, 59352, 20745, 142811, 655, 25669, 223810,
    100257, 85244, 151168, 52605, 39368, 192725, 92396, 1047, 9059, 48470, 1495, 9196, 28712,
    52105, 59385, 59564, 25941, 47630, 1443, 52816, 9252, 76145, 27535, 119783, 141292, 221527,
    76835, 52813, 116237, 118196, 145509, 166502, 27690, 28638, 145073, 52531, 150957, 104161,
    196986, 184086, 49556, 232079, 76974, 28739, 70990, 1075, 185693, 219265, 123821, 60421,
    221598, 60362, 21581, 96018, 70891, 26049, 93371, 35645, 104209, 156424, 110089, 60255, 74754,
    50904, 154359, 29115, 192705, 28778, 52354, 70942, 59853, 70871, 36494, 224176, 282536,
    310108, 294002, 60959, 50202, 2055, 146769, 61915, 54312, 50963, 136312, 119099, 144499,
    129859, 281570, 130573, 80622, 229524, 119800, 49600, 10166, 61135, 75414, 230479, 80560,
    173784, 203506, 10079, 72435, 60747, 1974, 142539, 29159, 142248, 100495, 145999, 221657,
    1772, 198962, 222728, 60987, 156734, 158194, 172214, 206993, 116861, 137307, 91544, 124592,
    26547, 71866, 116904, 48793, 51359, 174891, 246237, 46061, 35923, 26608, 32844, 146866,
    110791, 232039, 248595, 29571, 1865, 169293, 77534, 110841, 252497, 189922, 71468, 119821,
    306263, 108846, 96166, 152201, 29651, 252121, 218676, 248666, 205916, 151869, 61244, 83470,
    198829, 194224, 175417, 10935, 110622, 40469, 52997, 54388, 180406, 2182, 61391, 122386,
    48764, 11790, 181687, 259528, 152085, 266649, 229542, 261098, 3555, 232048, 96305, 123637,
    248288, 288797, 156774, 241434, 124095, 10783, 100901, 37458, 237734, 55968, 225004, 232422,
    30467, 158396, 36171, 205093, 108952, 63335, 263430, 146371, 78138, 83215, 62433, 124445,
    119930, 103014, 199338, 49646, 175712, 62661, 143502, 86639, 122181, 145929, 101036, 63661,
    41799, 87155, 71724, 258720, 142235, 143046, 258761, 41178, 145696, 22991, 92508, 302946,
    3267, 83035, 116375, 246083, 212113, 118274, 131440, 152180, 155004, 230911, 224403, 75429,
    214209, 97060, 2473, 117102, 271288, 83625, 271077, 221754, 83655, 158560, 3732, 54931,
    251925, 29812, 182149, 138658, 62262, 128360, 55092, 244031, 224742, 48135, 240439, 122466,
    122638, 103345, 224775, 242173, 239437, 87255, 93730, 236796, 46326, 182192, 81028, 77618,
    12351, 56025, 79434, 105261, 30520, 163946, 122132, 156979, 131937, 121542, 242190, 61667,
    120575, 103454, 204913, 249819, 108987, 137966, 180979, 242218, 282780, 4410, 186117, 124518,
    224914, 263166, 62786, 29908, 46471, 97608, 241987, 48697, 41098, 4463, 239950, 118628, 83357,
    199386, 180307, 34404, 13711, 63690, 138888, 203483, 13772, 72425, 208114, 224399, 111339,
    129976, 185393, 93621, 11966, 191441, 269149, 36159, 55906, 138613, 230837, 75489, 183727,
    102418, 86497, 199643, 13844, 72789, 212649, 102110, 91675, 276380, 104789, 105140, 2695,
    193368, 22600, 158382, 55145, 29877, 80928, 249195, 175534, 218007, 87323, 232250, 175544,
    199093, 145034, 2824, 135458, 199135, 51038, 97423, 175357, 4330, 182310, 165746, 100986,
    144689, 248745, 62706, 151698, 93771, 237021, 62816, 175747, 104890, 246388, 22846, 256292,
    155360, 78252, 105453, 152676, 37807, 97728, 183789, 41594, 41839, 208625, 11628]
private theorem eq56c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [94748, 63699, 138873, 13730, 54235, 269339, 119072, 228298, 12985, 11921, 62149, 97106, 229386,
    119194, 3589, 41361, 117171, 2674, 276744, 87289, 117254, 194310, 83219, 4225, 40921, 77725,
    111789, 151682, 252749, 120584, 147240, 62807, 12810, 182379, 257784, 246400, 184159, 312451,
    14275, 49143, 221861, 274332, 78318, 172673, 172697, 200201, 312474, 216540, 185550, 98147,
    194523, 274382, 132372, 322040, 219888, 165912, 232753, 105912, 207482, 256074, 164260,
    283582, 249312, 244098, 159450, 263958, 200304, 314488, 132593, 280617, 258910, 176219,
    132647, 207489, 301020, 232879, 14764, 200386, 264090, 257587, 244889, 280640, 205296, 106185,
    196516, 232938, 139591, 125319, 232964, 32620, 5728, 159685, 225710, 290966, 302201, 87844,
    273414, 300651, 14920, 159730, 246533, 174752, 256128, 174781, 98726, 284855, 308614, 200617,
    264181, 322061, 109406, 172814, 257985, 322078, 203732, 5759, 320279, 320289, 139664, 258859,
    286295, 302779, 141926, 305340, 233160, 250246, 302693, 297031, 308663, 246615, 294356,
    170100, 174201, 193726, 92643, 204251, 249650, 316593, 286118, 322090, 164506, 322099, 296170,
    24207, 307794, 306860, 250321, 229709, 176631, 228504, 285433, 233327, 229729, 252875, 56300,
    285216, 245563, 180672, 321352, 194844, 66404, 242774, 112950, 88429, 133254, 305014, 176718,
    6051, 284396, 294910, 56412, 293277, 269661, 306947, 226197, 271572, 193624, 314517, 43074,
    193021, 117548, 321402, 316175, 259829, 84399, 43165, 56586, 294166, 274826, 272710, 283774,
    201038, 264306, 140235, 215245, 66790, 192177, 316611, 142480, 312280, 120926, 292939, 220375,
    317195, 298216, 274968, 192365, 126127, 37990, 142989, 38011, 321245, 51130, 302419, 238460,
    193133, 322118, 258173, 66956, 43606, 130140, 195194, 279759, 256493, 233622, 282003, 78589,
    213749, 143359, 220662, 16176, 173076, 67196, 321861, 247009, 262330, 67240, 76408, 201485,
    279261, 56770, 16269, 293434, 179731, 313326, 136420, 226451, 16344, 67275, 31172, 73719,
    321413, 94953, 113574, 117707, 248620, 209835, 285303, 174408, 212001, 135924, 161044, 244987,
    215350, 170772, 187348, 56982, 161104, 282725, 161166, 281032, 312980, 209910, 57013, 170946,
    67741, 220741, 16729, 79771, 313581, 205536, 57230, 314335, 195516, 226826, 161392, 161412,
    258273, 299471, 134198, 16870, 284935, 279172, 307705, 294708, 308912, 307611, 182923, 215507,
    89513, 272976, 321969, 314097, 282129, 283098, 212769, 318334, 258372, 38257, 89768, 292292,
    236433, 222828, 126896, 293597, 195642, 135727, 314600, 201772, 149348, 34812, 226983, 24649,
    201801, 165669, 322139, 291193, 288022, 7822, 273141, 289598, 81633, 128712, 304067, 68234,
    180891, 243232, 322153, 243254, 320350, 89905, 307287, 114695, 270374, 17491, 157287, 259258,
    244535, 227078, 231659, 149737, 227108, 202024, 303289, 253034, 316697, 295970, 255633,
    177870, 206933, 142138, 142148, 318052, 219136, 210311, 7959, 315146, 322169, 216748, 141064,
    215798, 127217, 260990, 119612, 68509, 322190, 68525, 216759, 58059, 17871, 234271, 322192,
    292407, 162007, 187998, 171244, 300076, 175098, 322219, 221130, 313120, 213962, 253499, 99126,
    243520, 318714, 282314, 293715, 183172, 238989, 99190, 95594, 127453, 95118, 127465, 222877,
    322236, 211714, 227386, 243590, 262905, 178144, 310349, 310534, 258602, 18580, 211755, 202568,
    215979, 58536, 297452, 162490, 258639, 221254, 213448, 106912, 255840, 183321, 184290, 271389,
    221323, 322242, 241578, 109314, 322268, 81757, 81786, 202787, 197884, 123402, 74265, 46906,
    268432, 107054, 202844, 304203, 239867, 234568, 227640, 320703]
private theorem eq56c450 : m56c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 2, 1) (1, 0, 1)
  c56c450 = m56c450 := by decide +kernel
private noncomputable def c56c900 : List Nat :=
  [284571, 293848, 279397, 222154, 312096, 27225, 282423, 298562, 193176, 189136, 312824, 150272,
    309242, 180162, 272196, 306199, 150382, 222923, 25112, 309090, 104111, 193666, 192545, 119758,
    69705, 108730, 69715, 178787, 45548, 271770, 234784, 298531, 231388, 100086, 19948, 156364,
    183561, 302594, 322285, 251864, 273856]
private theorem eq56c900 : m56c450 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 2, 1) (1, 0,
  1) c56c900 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 2, 1) (1, 0, 1)
  ((c56c0 ++ c56c450) ++ c56c900) = m56 := (fastChain (fastChain eq56c0 eq56c450) eq56c900)
private noncomputable def c57c0 : List Nat :=
  [20090, 25277, 49424, 58941, 20156, 53, 20220, 94364, 35516, 198460, 25332, 203166, 203175,
    184421, 92354, 51708, 45710, 28446, 145174, 150910, 50739, 102557, 185594, 84, 8263, 432,
    25816, 123741, 79239, 25448, 20800, 8570, 118931, 74655, 8452, 47600, 464, 25785, 192647,
    150791, 48485, 35127, 32872, 27445, 185615, 51830, 59462, 28421, 25928, 115960, 248223, 59436,
    230873, 304255, 217095, 33474, 206574, 95901, 9863, 59258, 181817, 151202, 9987, 110124,
    203332, 39815, 191002, 204626, 122290, 597, 163157, 173467, 9307, 39755, 46176, 243870,
    102565, 244571, 8714, 293026, 79340, 74854, 1356, 116801, 9759, 82656, 151114, 138194, 26421,
    51768, 50030, 59640, 28878, 84774, 110141, 1230, 249178, 206346, 26073, 71218, 33602, 26381,
    33668, 60320, 104511, 181509, 21077, 137048, 8299, 224152, 198699, 92529, 217201, 85455,
    109969, 52897, 80493, 52180, 154775, 142843, 77817, 3096, 59593, 137811, 1567, 84791, 9733,
    60208, 61866, 83428, 95295, 221688, 80738, 203145, 45815, 123140, 92404, 10054, 151147, 92804,
    165497, 52635, 77122, 122339, 145285, 81961, 9280, 80819, 53183, 208024, 80855, 33646, 2436,
    276504, 35317, 230498, 167321, 40262, 86976, 49627, 118769, 4957, 232476, 51021, 208325,
    46440, 55448, 259645, 11580, 54118, 29987, 41162, 1112, 245991, 71210, 21651, 247954, 35259,
    102408, 228312, 22180, 1368, 145688, 39727, 48417, 168900, 71806, 145741, 198041, 79703,
    92565, 135950, 29566, 50001, 10113, 237066, 61432, 219161, 208077, 168976, 110800, 206085,
    152107, 281629, 33725, 166700, 116936, 224559, 123995, 263464, 151605, 78101, 62342, 78175,
    13385, 54068, 175676, 13434, 237676, 274141, 124473, 4990, 62595, 232505, 2889, 62618, 13976,
    283239, 26961, 263811, 154128, 169131, 224928, 97587, 141666, 190626, 75569, 22117, 257187,
    272280, 124860, 118392, 145371, 144452, 52845, 71685, 36642, 197023, 124144, 96219, 102041,
    144595, 216284, 296494, 168920, 76183, 109434, 60571, 81984, 217224, 4829, 154095, 93088,
    197044, 261575, 95216, 55756, 275960, 95527, 265525, 151463, 263731, 71365, 199064, 10138,
    154701, 146126, 151266, 110903, 40122, 40539, 123926, 122359, 11235, 253984, 82288, 46088,
    10668, 26233, 154991, 48016, 230246, 246368, 100792, 214419, 136993, 185842, 108635, 144127,
    22585, 199250, 101817, 40634, 199268, 83714, 3995, 129807, 211272, 87311, 81022, 36005, 77297,
    111089, 96585, 22730, 103476, 175705, 225063, 158797, 120600, 46452, 174952, 219414, 120798,
    168866, 199712, 146513, 11556, 232184, 116713, 199744, 77761, 4534, 197628, 216377, 138859,
    54168, 120849, 218258, 172648, 165556, 36827, 141699, 259152, 228360, 112059, 261251, 321435,
    225432, 14600, 176105, 300613, 282899, 206843, 290253, 281780, 322292, 274560, 23983, 23991,
    15044, 321552, 98773, 200653, 106400, 200700, 172821, 138056, 269572, 47537, 301341, 198162,
    159964, 159977, 322315, 274628, 292739, 214950, 65999, 268675, 88139, 266978, 190794, 56157,
    112802, 186645, 135531, 312518, 288403, 194778, 160209, 220195, 160383, 186898, 66541, 285490,
    317183, 274794, 299117, 6455, 205469, 190847, 320528, 6846, 218369, 187183, 262210, 88703,
    148936, 201330, 318255, 153321, 121032, 88905, 226444, 140543, 319238, 187283, 57562, 44159,
    285653, 284001, 220841, 44437, 269177, 166407, 258481, 68407, 141025, 270467, 171149, 120157,
    187960, 318102, 197855, 313872, 296011, 115265, 294953, 320397, 202719, 244717, 322331, 19141,
    19235, 69363, 300407, 19318, 268261, 19502]
private theorem eq57c0 : m56 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 4, 3) (1, 0, 1)
  c57c0 = m57c0 := by decide +kernel
private noncomputable def c57c450 : List Nat := [104049,296780,315740,150622,268725,318585,100196]
private theorem eq57c450 : m57c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 4, 3) (1, 0, 1)
  c57c450 = m57 := by decide +kernel
private theorem eq57 : m56 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 4, 3) (1, 0, 1)
  (c57c0 ++ c57c450) = m57 := (fastChain eq57c0 eq57c450)
private noncomputable def c58 : List Nat :=
  [28276, 25292, 69922, 25434, 25243, 166044, 123584, 49459, 47153, 118949, 8405, 20492, 93300,
    224031, 70198, 38719, 39546, 91319, 26410, 91141, 240404, 109824, 21259, 1896, 47232, 75978,
    230852, 20341, 20877, 70159, 52409, 1057, 46234, 218096, 192754, 999, 47219, 9695, 52934,
    203492, 32792, 156832, 120641, 81933, 52301, 91416, 86826, 3417, 40164, 84960, 86860, 23481,
    266719, 111151, 224899, 32775, 39675, 21367, 71099, 70789, 110005, 224264, 91523, 60878,
    60904, 10855, 84930, 240133, 107620, 136292, 276056, 48115, 71322, 235020, 61504, 166660,
    268346, 54712, 172511, 75456, 77573, 168497, 123658, 232286, 71183, 12818, 141437, 4553,
    147404, 147412, 83920, 103539, 208427, 285181, 176201, 235260, 225837, 80077, 266329, 67094,
    276929, 173040, 286434, 280244, 317684, 195603, 282170, 233984, 74012, 78757, 114621, 201904,
    294123, 311550, 108495, 154475, 285798, 58868]
private theorem eq58 : m57 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 8, 7) (1, 0, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [25292, 20272, 118949, 8322, 27317, 58997, 47153, 20492, 79225, 31788, 231949, 93300, 190984,
    116136, 673, 165799, 213101, 91141, 31732, 47232, 184033, 38719, 20386, 39546, 52301, 20341,
    20502, 85171, 203259, 76899, 109824, 45792, 52580, 70789, 1057, 59606, 156840, 52768, 75978,
    102628, 254040, 23530, 70424, 180604, 85138, 59999, 138217, 47219, 52934, 203492, 32792,
    137228, 86826, 118701, 304942, 231269, 40164, 230382, 23481, 266719, 208314, 111151, 208236,
    49106, 285181, 52394, 59764, 71099, 1551, 102847, 92715, 224264, 151377, 60904, 10855, 240133,
    107620, 291303, 276056, 22329, 216323, 3417, 48115, 30068, 235020, 94540, 173840, 61504,
    166660, 80636, 146211, 13108, 299145, 54712, 12003, 254092, 172511, 75456, 12328, 168497,
    155285, 80773, 105301, 97630, 175599, 12818, 63586, 4553, 4601, 271921, 169180, 83920, 103539,
    264006, 42139, 264030, 225474, 190046, 274079, 235260, 139722, 308768, 272727, 266329, 67094,
    173040, 322342, 286434, 254992, 233984, 260181, 290710, 301818, 260364, 292399, 33146, 188019,
    294123, 134939, 181449, 294838, 311550, 234548, 154475, 58868]
private theorem eq59 : m57 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 8, 5) (1, 0, 1) c59 =
  m59 := by decide +kernel
private theorem sp59 : fastSparse 18 30 m59 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat :=
  [35102, 25292, 240041, 141, 32660, 8120, 35587, 27317, 115854, 48034, 20492, 231949, 8211,
    75851, 31732, 31788, 214134, 9883, 20439, 104463, 33338, 70055, 85171, 151099, 91319, 203351,
    74745, 109824, 223961, 20386, 178940, 52409, 59606, 118242, 21286, 95274, 52768, 123806,
    70169, 45792, 70789, 39540, 1646, 122321, 156840, 104473, 22249, 118701, 304940, 182027,
    86860, 175487, 224899, 85138, 21668, 92460, 52853, 82945, 1057, 116136, 92715, 52343, 120641,
    224264, 206602, 137228, 189978, 94540, 110768, 75456, 144541, 4931, 103366, 61650, 35265,
    96593, 191396, 208314, 72930, 2877, 62852, 49106, 235611, 4601, 264006, 190046, 274079,
    308679, 88149, 260181, 205714, 292399, 33146, 117946, 69074, 90695, 181449, 294838, 239183,
    320676, 153795]
private theorem eq60 : m57 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, 8, 5) (1, 0, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [81880, 166044, 25243, 32660, 8120, 27317, 118949, 47153, 70198, 20629, 48034, 8405, 93300,
    190984, 74686, 8638, 224031, 192673, 109847, 38719, 130375, 214134, 104463, 91141, 206545,
    20341, 70169, 203351, 116136, 104473, 59805, 194205, 240404, 211193, 20439, 91319, 39540,
    21259, 52343, 122321, 52301, 168738, 156671, 22249, 10594, 86860, 31788, 109824, 20492,
    178940, 32775, 52409, 203259, 9695, 82945, 1057, 118242, 120641, 81933, 26143, 29469, 240133,
    91445, 72930, 115931, 192754, 52394, 138217, 71099, 110005, 1551, 92715, 21286, 32792, 91522,
    72386, 154383, 142874, 72544, 80836, 276056, 299145, 102940, 4931, 229410, 282757, 40791,
    61650, 218713, 224899, 223469, 86690, 211956, 208236, 246326, 55732, 264006, 65475, 174111,
    308606, 287641, 235260, 308679, 88149, 80077, 246788, 288669, 179677, 276929, 173040, 113509,
    34700, 90505, 117946, 69074, 90695, 294123, 320676, 74333, 153795, 198392, 276293]
private theorem eq61 : m57 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, 8, 7) (1, 0, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62c0 : List Nat :=
  [228149, 25292, 53, 20124, 94364, 8211, 115814, 168004, 150910, 51708, 25332, 74586, 58997,
    92354, 51667, 184033, 266578, 35587, 8322, 27317, 203145, 102557, 84, 31732, 20439, 192647,
    79239, 20502, 20320, 159, 35129, 185615, 20341, 428, 75851, 51804, 223961, 20386, 217038,
    31788, 79301, 150939, 248223, 70055, 59657, 122030, 33474, 85171, 104417, 35574, 47311, 8714,
    85138, 33490, 224087, 1551, 197200, 244571, 240925, 122010, 102400, 110257, 79340, 85455,
    231949, 130375, 163268, 1356, 59640, 151206, 21267, 294283, 213101, 189852, 70424, 217095,
    224140, 92715, 128986, 92529, 145635, 35259, 26073, 71685, 110390, 76856, 33338, 45792,
    142843, 71210, 224115, 165497, 218206, 27589, 102847, 39815, 76873, 84774, 222183, 9280,
    173467, 47397, 52768, 1567, 203276, 145285, 81961, 8299, 118606, 59999, 249178, 39755, 3096,
    156840, 103102, 151114, 95908, 39727, 86826, 154775, 123140, 120359, 92404, 10054, 50030,
    1144, 71218, 228312, 21286, 9733, 122339, 231964, 29190, 11165, 77259, 2436, 87201, 224559,
    224152, 45815, 52394, 21668, 1386, 116311, 1199, 59606, 100295, 53181, 158176, 254040, 26536,
    152036, 118701, 53504, 203583, 146126, 110827, 122377, 237603, 4601, 144452, 52845, 91354,
    77399, 93088, 146763, 80855, 95216, 3368, 189310, 94540, 10138, 110903, 61504, 80636, 199215,
    196938, 35317, 55796, 185788, 261586, 230244, 86485, 107806, 117136, 82031, 4931, 13320,
    80983, 78101, 80738, 4957, 121520, 61650, 232476, 143657, 62595, 235753, 232517, 62630,
    259641, 73041, 235088, 190626, 12878, 146646, 30627, 124120, 1112, 1020, 70754, 36601, 52635,
    80819, 102041, 1726, 60838, 76183, 60571, 155137, 92565, 22329, 33646, 135950, 2173, 138358,
    219161, 173940, 48803, 230382, 60634, 278074, 47474, 85949, 23254, 234947, 124898, 30332,
    13206, 212998, 199592, 3704, 37409, 248359, 101776, 172104, 13287, 124350, 224492, 166235,
    144541, 3950, 138975, 103362, 97352, 13385, 175676, 36005, 61688, 35265, 51021, 13476, 208314,
    37633, 232505, 103476, 111151, 80773, 207428, 224899, 152451, 107735, 139008, 13976, 263811,
    203634, 120798, 112520, 146513, 223432, 87358, 97630, 96808, 62852, 71614, 78268, 235611,
    5099, 54168, 124860, 55661, 37847, 118215, 137228, 1754, 80422, 4829, 291303, 71293, 71365,
    46088, 112077, 163353, 22477, 166720, 62079, 100790, 13108, 81972, 128999, 111487, 169604,
    91471, 93662, 96454, 2566, 13838, 37439, 63784, 123195, 3792, 163903, 158095, 211390, 124746,
    93492, 223446, 37493, 63216, 23481, 286374, 199268, 55326, 223073, 211272, 87311, 12328,
    63896, 77297, 111089, 13442, 119262, 152346, 79914, 302869, 205923, 4364, 240588, 128375,
    167250, 143075, 154128, 105348, 48181, 249906, 87085, 307580, 175599, 54118, 101021, 102184,
    259648, 271921, 49123, 213376, 182352, 272280, 103539, 97754, 98253, 264006, 264030, 238074,
    190046, 315440, 256100, 290243, 274079, 138056, 88008, 285213, 274630, 321332, 46608, 194735,
    263110, 190794, 312518, 160209, 225996, 254655, 310259, 164554, 229792, 278353, 300766, 42815,
    274776, 285490, 308768, 133445, 274794, 283748, 205469, 189435, 272727, 291646, 240352,
    180833, 153169, 266329, 67146, 153321, 16205, 246978, 254992, 88905, 239674, 117693, 67332,
    284456, 301360, 190168, 278560, 188931, 321370, 123269, 130352, 289472, 187382, 262401,
    113941, 170936, 314263, 114028, 262462, 89286, 209927, 322365, 16746, 279784, 322372, 82712,
    161351, 238836, 67967, 7443, 273663, 134215, 44159]
private theorem eq62c0 : m56 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 4, 1) (1, 0, 1)
  c62c0 = m62c0 := by decide +kernel
private noncomputable def c62c450 : List Nat :=
  [255216, 281063, 273007, 281105, 295437, 164910, 142064, 122906, 57758, 317871, 300028, 265503,
    315083, 245005, 134498, 68217, 89924, 89974, 266565, 161768, 161787, 247369, 234162, 211675,
    74065, 262647, 319321, 294228, 164970, 166417, 292399, 68568, 84731, 33146, 316734, 180007,
    262837, 318373, 305842, 264942, 183268, 213852, 296011, 69074, 90695, 262978, 320397, 202719,
    181449, 294838, 300221, 244717, 284153, 311550, 239183, 310095, 45281, 45308, 115426, 35485,
    307676, 210802, 268261, 154475, 19549, 296780, 180195, 127990, 293911, 150511, 69663, 315740,
    135225, 306243, 162985, 219025]
private theorem eq62c450 : m62c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 4, 1) (1, 0, 1)
  c62c450 = m62 := by decide +kernel
private theorem eq62 : m56 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 4, 1) (1, 0, 1)
  (c62c0 ++ c62c450) = m62 := (fastChain eq62c0 eq62c450)
private noncomputable def c63 : List Nat :=
  [20090, 35104, 8121, 20220, 35553, 58941, 136949, 20272, 198460, 8238, 118949, 35516, 145174,
    154042, 27445, 28446, 51631, 203166, 432, 36552, 25448, 25609, 123741, 185594, 74655, 8570,
    51830, 171821, 181817, 116136, 116801, 50739, 25928, 206574, 191002, 230852, 214118, 8452,
    203332, 74854, 82656, 47600, 8263, 52580, 26381, 33321, 104511, 597, 104463, 9307, 46176,
    70789, 116111, 9863, 26421, 181509, 198699, 21651, 206346, 151147, 31806, 137811, 109969,
    60208, 77047, 128242, 95295, 235020, 29987, 180604, 59462, 178979, 173770, 91330, 77122,
    22180, 143025, 1230, 20930, 21077, 10896, 216323, 94609, 29566, 304940, 168976, 276504,
    166700, 246368, 54816, 167321, 263464, 86976, 151605, 78175, 13434, 55448, 77761, 49106,
    108071, 75569, 22117, 218258, 83920, 172648, 77817, 59764, 71099, 59585, 74747, 107556,
    308128, 151377, 189880, 107620, 154095, 261575, 279503, 265525, 244442, 122401, 48778, 199064,
    122359, 261508, 110800, 246358, 82288, 36936, 248804, 237081, 304479, 111420, 34136, 22585,
    40634, 107670, 83714, 2785, 79420, 54068, 237676, 274141, 4990, 49028, 224928, 62744, 253456,
    116713, 12818, 4553, 257187, 120849, 102207, 118392, 208947, 282899, 106387, 106400, 176503,
    47537, 308679, 139722, 320999, 81428, 98904, 88139, 186645, 190847, 320528, 155576, 187183,
    201330, 153287, 56795, 201519, 187283, 269953, 187360, 183949, 281093, 255499, 114728, 68407,
    270467, 318102, 294953, 134939, 241156, 322331, 135037, 19963, 100196]
private theorem eq63 : m62 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 8, 3) (1, 0, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [51551, 20091, 8121, 31648, 35553, 58941, 115854, 154042, 26021, 123727, 49933, 28365, 145174,
    51631, 79217, 25609, 211198, 92331, 74620, 123764, 70342, 144390, 51755, 120314, 136056,
    71022, 28396, 50789, 217118, 9524, 45927, 52853, 70789, 116136, 35232, 38914, 145594, 9662,
    75970, 214118, 36552, 145658, 116111, 9863, 104511, 107486, 198699, 59764, 84847, 21077,
    181869, 110451, 71199, 178979, 39667, 21651, 52580, 92460, 70917, 173770, 71099, 91330,
    110183, 194187, 236930, 10896, 221701, 36771, 216323, 11144, 46043, 206777, 169277, 246368,
    54816, 167321, 175331, 55236, 107670, 259694, 223627, 108646, 108071, 83920, 36826, 213357,
    222679, 237027, 109969, 52896, 308130, 212310, 197023, 142868, 199148, 96108, 3260, 21772,
    147463, 151952, 279503, 204657, 248795, 222393, 29566, 291324, 122401, 48778, 11802, 40496,
    189978, 237590, 40187, 122359, 246358, 71915, 276504, 79406, 10731, 173885, 48016, 129919,
    304479, 111420, 100842, 237094, 117006, 206429, 151605, 83754, 104942, 116713, 141684, 2941,
    207021, 12818, 257187, 120849, 63717, 205259, 292715, 106400, 176503, 142747, 320999, 289252,
    81428, 106556, 112736, 305404, 207058, 220517, 56795, 303176, 16483, 255047, 140845, 140866,
    297322, 90159, 68407, 204019, 134939, 251668, 74426, 251784, 135271, 212376]
private theorem eq64 : m62 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 8, 1) (1, 0, 1) c64 =
  m64 := by decide +kernel
private theorem sp64 : fastSparse 18 30 m64 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat :=
  [35102, 51543, 20091, 240041, 20220, 8165, 35553, 115854, 31648, 8190, 74561, 141, 8121, 28365,
    198460, 123741, 25609, 26021, 224060, 95901, 115960, 181817, 228164, 8263, 70169, 20265,
    25660, 211198, 258822, 35232, 35516, 50789, 129812, 45927, 145594, 151099, 52853, 95274,
    116815, 9721, 224167, 9863, 51755, 9524, 9546, 60119, 11144, 304940, 241916, 46043, 169277,
    251890, 72332, 36826, 49485, 157494, 76092, 92804, 217203, 82945, 20979, 116136, 8966, 237027,
    168336, 84847, 52897, 59921, 142874, 263181, 95527, 222393, 29564, 216394, 271244, 48778,
    189978, 135977, 122359, 129353, 246356, 166700, 46096, 130437, 304465, 111420, 291663, 40634,
    78175, 54068, 263701, 175575, 97587, 111950, 77739, 55450, 269369, 49106, 83920, 102207,
    55722, 240841, 282899, 106400, 308679, 235306, 91937, 187360, 299966, 140866, 255483, 68310,
    78801, 180544, 204019, 216005, 291268, 306236, 302568]
private theorem eq65 : m62 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, 8, 1) (1, 0, 1) c65 =
  m65 := by decide +kernel
private theorem sp65 : fastSparse 18 30 m65 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [35102, 20090, 240041, 25277, 20220, 141, 115854, 198460, 145174, 32660, 50739, 82183, 432,
    8452, 123741, 35516, 48034, 27445, 8570, 48485, 95901, 240088, 181817, 9883, 20364, 25448,
    8263, 203166, 25650, 115960, 118242, 59258, 70169, 211198, 178936, 258822, 104463, 9863,
    138194, 49944, 91319, 145594, 26421, 20930, 181509, 597, 21651, 151099, 28878, 122321, 116815,
    52897, 104473, 84791, 33602, 163237, 116111, 83428, 71322, 304940, 182027, 169277, 51755,
    102565, 9524, 206340, 151147, 52853, 203351, 95274, 84847, 22180, 9725, 142874, 232017, 95527,
    94609, 110800, 86860, 49627, 175487, 13434, 36826, 58941, 49485, 217203, 74854, 82945, 39540,
    137811, 116136, 1646, 197023, 124144, 265525, 122317, 305204, 48778, 189978, 122359, 206085,
    10668, 166700, 154991, 48016, 246368, 124278, 304479, 291663, 144127, 22585, 101817, 40634,
    151605, 62342, 79420, 78175, 54068, 237676, 274141, 4990, 72930, 2877, 22730, 40900, 117407,
    225063, 224928, 175575, 97587, 219414, 111948, 86745, 74977, 116696, 246326, 49106, 75569,
    22117, 29987, 218258, 55722, 282899, 176290, 192935, 106400, 269574, 308679, 187360, 183949,
    270205, 220841, 260181, 123683, 68407, 270465, 318102, 117946, 291268, 153795]
private theorem eq66 : m62 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, 8, 3) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [8093]
private theorem eq67 : m56 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, 4, 1) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [8093]
private theorem eq68 : m56 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, 4, 3) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,4,-1) (1,0,1) R04.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,4,-3) (1,0,1) R04.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,4,-3) (1,0,1) R04.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,4,-1) (1,0,1) R04.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done43 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,8,7) (1,0,1) R04.union m57 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done59 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,8,5) (1,0,1) R04.union m57 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq59
    sp59
private theorem done60 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,8,5) (1,0,1) R04.union m57 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,8,7) (1,0,1) R04.union m57 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done57 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,4,3) (1,0,1) R04.union m56 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,8,3) (1,0,1) R04.union m62 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done64 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,8,1) (1,0,1) R04.union m62 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq64
    sp64
private theorem done65 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,8,1) (1,0,1) R04.union m62 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,8,3) (1,0,1) R04.union m62 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done62 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,4,1) (1,0,1) R04.union m56 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,4,1) (1,0,1) R04.union m56 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,4,3) (1,0,1) R04.union m56 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done56 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 17 29 dirs17 dirs29 (2,1,4) (0,1,0) (1,0,1) R04.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 17 29 dirs17 dirs29 (2,1,4) (0,1,0) (1,0,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo3.R04.PosY
