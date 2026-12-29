/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R04Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R04.PosY
/-- Packed bitset 0 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask0 : Nat := sunMask% [
  "g18/2f32f20800f0cf00ff3006f26666f6ecccfc3222ff0008f1c888fa2232f6444g15/b100f08100f0915",
  "5f1f8d9f90061ffff62f31840f98440ffffffffeeffffa460f50040f1ffffff98cff9236ff72263ff08c0f",
  "f0f58f39044f5ffffff26e3f68898fcf000f4ff22fe0800f4b551ffbffafe666ef6a000f4ffffff8888fca",
  "888ff2226f600f0ff4c44ffff08f6f222ff8044f4aeeffaaabffaeeaffaffaffbaaaffaaeaffffbbffbeee",
  "ffeafaffaeffffeaaaffafeefffefeffeaaffffaaefffefbffebaaffafbbffbf4d4f48f98fc0092f42f32f",
  "68898fc8410ff2012f66676f6a232f68898fc8058f4a898fcabbafe0418ff2910ff0f18f49f90f4a232f65",
  "17bffccdffe060af26f6ff6080af0951bffffffff777ff7a40af4010af0000af0888ef86faff2000aff4c4",
  "fff0f2af0dc0ef08f8af80141ffabbfff8100fffffaff0980ff8504ff23a2ff676ffff131ff1300ff454cf",
  "fa988ff2ff2ff11f1ff4908ff4ff8ffb3f2ffb326g14/5180f03fa2f2ffffff9591ffb0faf2f6eff7b0c0f",
  "f10c0f01199f1ffffffbaaafa1088fff880ff1f99f1dcc4f49080f08040f0aabafaf2a2f2ff22f28800ff8",
  "400fff446f6e666ffa00ff08000f08088f0ffffffa222ff8840ff88f0ffcf4cf4b200f48000fafffffffc9",
  "ff8010ff02faff2f8fff0840fff311ff3eeeffeffffff120ff0ffffffcccfff333ff3c44fff180fff0f4ff",
  "2900ff19ffff1a8d8ffa89cfaa898faffffffb9b9fbbc98fffcdefeeefefeac9efaa898fab999fbffffffa",
  "abafab898ffaf98ffaf98fabaf8faffffff0068f288f9fa2028f22f22f2ffffff84a0ffacabfaf777f7b12",
  "0f20420f2ffffffedecfe6f66f6f4f4ff0820ff0ffaf29020faffffff544ef4dcfcfcffffffff7ef65c6cf",
  "fd44fff744ef677eef7f44cf5544cfcf45cf4dccdfc776ff654ffff5d5dff5f4cf4df5ff4ff6ef6f248fff",
  "cdcff444cff2f2bff4808ffa408ffff0aff766fffffffff00f8ff1f19ffafaaff2f3aff0008fff92aff4f0",
  "8ffb22fff8808ff88c9f8a898f81018f0ef6ef61b19f1a408ff208af2666ef6b119f34008ff0108f08888f",
  "8222af2444effffffff0f08f09028f1g12/aabafffaaaffffffffeaaaffeeeeffeeefffeeeeffbaaaffaaa",
  "afffeefffaeaaffafaaffaafaffbbbfffffffffbfeaffaaeeffa1f8f1f8f8f9f4f4f5aff3fff8f0f1a6f2f",
  "fa8fafbe6f6f7e0fff1a1fff1a1ffffb8fffbbaffffa8f0ffa8f0ffbff9f1b0f4fff8f0f11f40f1df99f94",
  "f00f02faefa0f0ff0cf01ff2f22f27ff7ffbf00f00f00ff0f08f4bf88f86f32f60f00ff0f00ff0f0ff09f0",
  "ff09f81f001f0f2ffffff26f2f2aff2f20af8ffa6f2ffa8fafe6ff6f6a0f0f100fff000f8f089faf823f2f",
  "222f2ff88f0ff0ff8f090f0f080f0f1f0f0f4ffffff00f0f02ff2f208f0f295f1fff4f6ffffffffa0fff00",
  "0f0f000f9f8ffffff62fef200f2ff0ff8ff0ff8f4f1f1f180f0f0"]

/-- Packed bitset 1 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask1 : Nat := sunMask% [
  "g18/2f32f20800f08f00ff3002f26666f6ecccfc3222ff0008f18888fa2232f2444g15/b100f08100f0115",
  "1f1f8d9f90061ffff62f31840f18440ffffffffeeffffa060f10040f1ffffff98cff9236ff32263ff0840f",
  "f0f58f39040f5ffffff2263f68898fcf000f4ff22f60800f4b511ffbffafe6666f6a000f4ffffff8888fca",
  "888ff2222f600f0ff4c44ffff08f6b222ff8000f4aaeffaaabffaaaaffaffaffbaaaffaaeaffffbbffbeee",
  "ffeafaffaeffffeaaaffafeefffefeffeaaffffaaafffafbffabaaffafbbffbf454f48f98fc0012f42f32f",
  "68898fc8410ff2012f66676f6a232f68898fc0018f4a898fcabbafe0010ff2910ff0f18f49f10f4a232f61",
  "17bffccdffe020af26f6ff6080af0951bffffffff777ff7a00af0010af0000af0888af82f2ff2000aff4c4",
  "fff0f2af0900af08f8af80141ffabbfff0100fffff2ff0900ff8500ff2322ff676ffff131ff1300ff454cf",
  "fa988ff2ff2ff11f1ff0900ff0ff8ffb3f2ffb322g14/1180f03fa2f2ffffff9591ff30f2f276eff7b080f",
  "f1080f01199f1ffffffbaaafa1080fff880ff1f99f1d4c4f49080f08040f0aabafaf222f2ff22f28800ff8",
  "400fff446f6e666ffa00ff08000f08008f0ffffffa222ff8000ff88f0ffcf4cf4b200f48000f2fffffff89",
  "ff8010ff02f2ff2f8fff0840fff311ff3eeeffeffffff120ff0ffffffcccfff333ff3444fff180fff0f0ff",
  "2900ff19ffff1a8d8ffa898faa898faffffffb9b9fbbc98fffcdefeeefefea89afaa898fab999fbffffffa",
  "abafab898ffaf98ffaf98fabaf8faffffff0060f288b9fa2020f22f22f2ffffff8420ffa8abfa7777f7b12",
  "0f20020f2ffffffedecfe6f66f6f4f4ff0820ff0ffaf29020f2ffffff544ef4dcfcfcffffff7f7ef65c6cf",
  "fd44fff744ef6776ef7f44cf5544cf4f45cf4dccdfc776ff654ffff5d5dff5f4cf4df5ff4ff6ef6f248fff",
  "cdcff444cff2f2bff0808ffa408ffff0aff766fffffffff00f8ff1f19ffafaaff2f3aff0008fff92aff0f0",
  "8ffb22fff8008ff88c9f8a898f81018f06f6ef61b19f1a408ff200af2666ef6b119f30008ff0108f08888f",
  "8222af2444effffffff0f08f09028f1g12/aabafffaaaffffffffaaaaffeeeeffeeefffeeeeffbaaaffaaa",
  "afffeefffaaaaffafaaffaafaffbbbbffffffffbfaaffaaaaffa1f0f1f8f8f9f4f4f5aff3fff8f0f1a6f2f",
  "fa8fafbe6f6f7a0fff1a1fff1a1ffffb8fffbb2ffffa0f0ffa8f0ffbff9f1b0f0fff0f0f11f40f19f99f90",
  "f00f02f22f20f0ff08f01ff2f22f27f77ffbf00f00f00ff0f08f0bf88f82f32f20f00ff0f00ff0f0ff09f0",
  "ff09f01f001f0f2ffffff22f2f22ff2f20af0ffa6f2ffa8fafa6ff6f6a0f0f100fff000f8f089faf823f2f",
  "222f2ff08f0ff0ff8f090f0f080f0f1f0f0f0ffffff00f0f02ff2f208f0f295f1fff4f6ffffffffa0fff00",
  "0f0f000f9f0ffffff22f2f200f2ff0ff0ff0ff8f4f1f1f180f0f0"]

/-- Packed bitset 2 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask2 : Nat := sunMask% [
  "g24/6ffffceg11/7ffff6effffeg12/cffffeg24/bg10/1g111/7f7g24/bff1g16/ddfdffffffcf8fffefe",
  "fffffe6f7ffffffeffeg17/cfdg24/bfafffffag15/eg11/bfbg11/eg17/bg18/eg26/effeffffffff6ff6",
  "f6effefeffbbfeafffffeffefeg12/effefffffff7ffb6fffffafeg111/7g23/2ffffeeg26/7fefffffeeg",
  "17/bfffffbg44/dff5g25/c1g14/ag11/eff1ff9f5dff4fffff9f4g26/80ff8fa0g16/efffff90f48fcg11",
  "/a3ffffffffbffbffffddf5bfa6g37/dff9fffffffffeffffeffffffff9ff9ffffffcg10/3ffffffbfffff",
  "7ffff79f9g33/bfbbffbfbbg22/9bfabf9g11/bbfaffffffaffbg50/8faag11/7fffffefffff2fafffffff",
  "feefeg18/5ffffbffe6g119/eg20/6fecffefccffffffff7g14/cff5fdg12/eg11/eff5fddffffeg143/bf",
  "ffefeg29/eg11/efffffffffbg13/eg39/bff3ffffffffefffffeg11/eg29/bffbf3fffffffffbf3fff6f7",
  "g18/2faffefff3ffffffff7ff7ffffeefeffbg12/efffff7f7ffffffaffag17/bfag24/effcffbff3fffff",
  "fffeg17/cfffffdffffffff2ffffffffaffbfffff9ffdff5g32/3ff0fefff5g23/0fcg15/efag12/5ffffd",
  "fffffffffbf9"]

/-- Packed bitset 3 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask3 : Nat := sunMask% [
  "g24/effffceg16/eeffffeg165/7f7g27/1g16/ddfdffffffcf8g12/7f7ffffffeg49/ag21/eg13/bg11/e",
  "g17/bg62/efffffefffbfebg37/b7g143/3g32/7feg24/bfffffbg44/dff5g25/c5g14/bg14/1ffff5dff5",
  "g34/81ff8ff1g23/1f4ffcg11/abg11/bffffddf5ffa7g37/dg12/effffeg11/9g24/bg10/79g35/bfbbg2",
  "9/bfabf9g11/bbfaffffffag80/3fag39/7g140/7ffffffffdg23/dg32/dfffffffeg143/bfffeg31/eg11",
  "/efffffffffbg13/eg120/7f7g18/afaffeg20/eg24/7f7ffffffag50/dfffff7g41/7g17/dfffff5g32/3",
  "ff3fefff7g23/3g19/ag12/5ffffdg12/"]

/-- Packed bitset 4 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask4 : Nat := sunMask% [
  "g24/effffcg17/eeffffeg53/5g111/7f7g45/dffffffffcg14/7f7g27/cfdg48/eg11/bg50/eg38/6ffef",
  "7effefefffbfeag26/eg11/6fffffefeg135/6g32/7g26/bg79/d5g26/eff1ff9ffdff4fffffdf7g27/6g2",
  "9/2f4g15/3g11/bffffffffbff6g37/dg17/eg11/9g24/bfffff7fffff9g68/bfbbg23/ag68/7g11/3fag3",
  "9/7g119/eg20/6g17/7g14/eg17/eg11/eg212/bg65/efffffeg44/bg13/7fff6f7g18/6ffffeg12/7ff7f",
  "ffffeg23/7f7ffffffaffeg47/dg14/eg17/cg14/2ffffffffaffbfffff9ffdff5g32/7ff4g29/0feg15/e",
  "fag12/5g16/d"]

/-- Packed bitset 5 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask5 : Nat := sunMask% [
  "g24/effffdeg17/eg47/bg10/9g111/7f7g27/9g17/dg23/7f7ffffffeffeg19/dg48/eg62/eg26/effeff",
  "ffffffefffffeffeg32/eg10/7fffefffffbg137/2fffffeg53/bfffffbg44/dff5g25/dg27/eff1ffff5d",
  "ffdfffffbfdg27/0ff8ff8g23/0f7g15/3ffffffffbffffffffdf7bffeg37/dg12/eg16/9g17/bffffffbf",
  "ffff7ffff7bg35/bffbffbffbg23/bfbg24/ag53/affbg23/3fbg159/eg20/7ffffffffcg23/eg17/eg11/",
  "eg158/eg53/bg53/bff3ffffffffefffffeg41/bffbf3g15/7f7g18/ag26/eg23/7f7ffffffaffeg47/dff",
  "bff3ffffffffeg41/affbfffff9ffdffdg32/3ff0fffff5g23/0g19/bg12/5ffffdfffffffffbf9"]

/-- Packed bitset 6 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask6 : Nat := sunMask% [
  "g29/dg18/eg17/dg29/bg122/7f7g27/3g41/6f7ffffffeffeg68/eg62/eg29/effffffffefffffeffeg32",
  "/eg14/eg119/7g23/2fffffeg53/bfffffbg47/5g25/dg15/ag11/eff1ffff5dffcg35/0fffff8g23/0f7g",
  "15/bffffffffbg14/eg37/dg12/eg16/dg24/bg10/7bg35/bffbfffffbg23/bg17/bffffffffaffbg77/3g",
  "32/7g128/eg20/7ffcfffffcg23/cg17/eg11/eff5ffdg206/bg56/bffffffffefffffeg44/bf7g15/7f7g",
  "18/ag50/7f7ffffffaffeg47/dfffff7ffffffffeg23/dg17/affbfffff9g38/3ff0fffff5g23/0g32/5ff",
  "ffdg12/"]

/-- Packed bitset 7 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask7 : Nat := sunMask% [
  "g24/dff4f4fffffffff6f26ff6f6effcfefff2ff8ffag32/bff8fffff5f1g12/6ff7ffffffff7ff6g14/ef",
  "ffffeffeg20/2g17/effefffffeg11/7f7g21/5f5fffffffffafefffffffffdffffffff8g11/aff7f6g15/",
  "8g11/4f4g12/effffbg11/eg11/bfffffeaffffefffffebg11/effffeg12/eg10/afffffbfffcfdffffff1",
  "ff2f4ffffffdffffdfffffffff2f76ff6f6affefefff8feaff8ffffffffeffbfeg12/afffffbff8f6fffef",
  "eg17/6ffffffcffef4g17/7affefefffaf69g11/effff6ffffffefffff8ffaffdffffffffefcg15/0g11/4",
  "g11/ag11/dfffff4fffffcg23/bfffff8g11/6g17/8f1g21/af2ffffffbffcfffffffb1ff9ffffffffbfff",
  "fafffffffffaff9ff9ffdffcf4fff5f1g15/2f6ffffffdff6g11/6f6g15/2f69ffaffffffffaff3fffffff",
  "fbffbffcfffffbffaf4g35/cg11/7effffeg11/bg12/3ffff3ffffffbfffff9fffff9g10/1fffeffffffff",
  "effffag21/eg17/afbbffbg20/affeg25/7ffffff2ffbf2g23/afff7f7bffffefff7f6g24/eg134/dfffff",
  "fff4ffcffffffff4g14/eff7g14/eg14/6ffeg11/efffffeg11/cg14/dg34/7g12/dg16/7g12/dg10/5g21",
  "/bg29/effbffffffffag14/effeffffffffbg11/bffafffffeg17/7f7g21/bffffffffeg23/bg11/affbg1",
  "7/7f3fff6f7fffffffff2g25/afff7fffffefefffbg17/6f7fffffffffag13/afff7fffff4ffffffff2ff2",
  "ffffffff5ffdg11/affefffffbffcffffffff4g11/3ff2ffffffffaffbffeff9ff9ff9g32/5ff5g11/6g13",
  "/efff0f21ff9g11/efbg12/cffcfffff9fffffcf8"]

/-- Packed bitset 8 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask8 : Nat := sunMask% [
  "g27/df4g11/befffffeffffeg53/1g24/7ff6g14/efffffeffeg47/eg11/7f7g54/8g14/7f7g27/4f5g12/",
  "eg35/eg11/bg50/effffffff3ffff7g21/3f76ffef7effefefffbfeaffeg11/bg23/efffffeg137/6g11/a",
  "g23/eg61/dg21/ef7g18/5ffbg26/9ff9ffdffcfffff5f7g17/6fffffffff6g11/6f7g15/2f6fffag11/3g",
  "14/dfffffbffeg37/dg11/7g17/bg24/bg11/bg10/1g12/effffag41/bbffbg20/bg28/7ffffff2ffff2g2",
  "3/bfff7f7fffffefff7f6g168/5g11/6g17/7g14/eg17/eg17/eg206/bg62/bffffffffeg35/bg20/7fbff",
  "f6f7g35/bfff7fffffefeg21/7f7g33/effffffffag14/dg11/ag20/cg14/2ffffffffbffffffff9ff9ffd",
  "g32/7ff5g29/0fe1ffbg11/eg14/dffeg14/"]

/-- Packed bitset 9 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask9 : Nat := sunMask% [
  "g29/6g11/36ffff7effffeffffffaffbg43/1g24/7ff7g14/eg68/7f7g21/7g32/ag14/7f7g15/bg11/7f5",
  "g12/effffbg11/eg11/bffffffaffffeffffffbg46/bg12/3ff3f7g21/3f77ffff7affffeffffffaffbg11",
  "/bg23/bf7g141/7g11/bg17/7g65/bf1g21/bfaffffffbg11/7ffbg26/9ffbffdffff5fff7g17/3f6fffff",
  "ffff7g11/7f6g15/3fffffbg11/bg23/bf7g35/dg11/7g35/3ffffffbg11/bg10/1g12/effffeg42/bffbg",
  "20/bg28/7ffffff3ffbf3g23/afffff7fffffffff7g170/5g11/4g17/7g77/dg88/5g21/bg32/bffffffff",
  "bg26/bg11/bffbg23/7g23/bffffffffeg35/bg20/7fbfff7f7g35/ag11/efffbg17/7f7g27/7fffff7g11",
  "/3g23/bg35/3g17/bfffffbg32/7ff7g29/7ff3g29/dg17/"]

/-- Packed bitset 10 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask10 : Nat := sunMask% [
  "g24/dff6f5fffffffff6ff6ffef7effefffff3fffffag32/bffbfffff7f1g42/efffffeffeg20/2g38/7f7",
  "g21/7g44/affff7g15/eg11/6f5g12/effffbg23/bffffffag23/eg17/eg16/bg12/3ff2f7g21/2f77ffff",
  "7affeg11/affffffffeffbg20/bffbf7fffeg26/cffef5g18/affefffffbg32/affeffdffffffffefdg27/",
  "7g11/ag23/eg29/eg29/ef5g21/eg50/dfffffdg26/2f7fffffffff7g11/6f7g15/3f7fffag11/bg23/bf7",
  "g47/7eg16/bg12/3ffff3ffffffbfffffbg29/effffbg21/eg17/bfbfffbg20/bffeg32/3ffbf3g23/bfff",
  "ff7bffffffff7f7g168/5g11/4g17/7g29/7ffeg11/efffffeg26/dg64/7g23/5g21/bg29/eg11/bg14/eg",
  "11/bg11/bffbfffffeg17/7g23/bffffffffeg23/bg38/7f7g35/bfffffffffefffffbg17/6f7fffffffff",
  "eg13/bfff7g14/affag23/affffffffbffeg20/bg11/bg11/9ffbg32/5ff7g11/eg17/7f3g30/cffeg14/"]

/-- Packed bitset 11 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask11 : Nat := sunMask% [
  "g27/dfdg12/efffffeffdg44/bffdfffffff9g111/7f7g33/ag11/dg23/7f7g27/4fdg41/bffffffag58/b",
  "g39/3f76ff6f7affefffffbg47/eg137/6g11/ag47/bfffffbg53/ef7g45/eff9ff9ffdffdfffffdfdg27/",
  "6g11/6f7g15/2f7g15/3g23/eg37/dg11/7eg16/bg17/3ffffffbg11/bg10/1g57/bfbg24/ag28/7g35/bf",
  "ff7f7fffffffff7f7g180/6g17/7g14/eg17/eg11/eg176/bg35/bg62/bffffffffeg62/6f7g35/bfff7ff",
  "fffeg23/7f7fffffffffag23/eg23/dg11/affeg41/affbfffff9ff9ffdg32/7ff5g11/6g17/0g19/bg12/",
  "dg14/cf9"]

/-- Packed bitset 12 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask12 : Nat := sunMask% [
  "g21/bffeff9f9ffffffbdffffefffffedfdfffffbfffdf9ffffffffaffbg20/bff9f99dfdf9f7f7f7fbfbg",
  "11/6fffbfafbg12/efffffe7f6f76ff2f3g12/23fff723g16/bbg13/3f79bf8fdfffffffff2ff69f9fffff",
  "fffbffaff6ffef7edf4f7fffffff9g10/2ff6f709ffffeffefffff8ffffffff89f5fdffffffabg17/bfffb",
  "g11/befffffaffffbeffffffbg10/eg11/bbffffeffffffbfffbfbfffbffffffaff8ffffffffag17/6ff2f",
  "7eff6f7abf6f7c9fffffbf8fffffffffbfbff0dffffabfffffffafd9ff9ffbbf7f7fffbffcg11/6fffffef",
  "faf5g12/7fffffaffef7cffafffffbg14/1fffffefffffaffafddfffff8ffffdg25/df5g11/6fff7fffff5",
  "f5g11/cg23/efffffefffffffff7f7g39/dfefffffff7ffffff5df4f7f5fdg14/77fffffffeffffffffddf",
  "dfdddfdfdfffffffffeg15/9f0fffffffffdf6f7fff6fff1fffff9f0f7f9f8fffffffffbf2fffffffffbff",
  "fffffcfffbf9g26/6ffffffbg10/3ffff3eg12/bfff3g12/3bfff3efffffbfffffbffffbbbfffbffffffff",
  "fbffbbg17/bfbfbfffffffdg17/9f9fbfbf9g14/bfffffbffbg21/7fbf789f9ffffffffeff7g14/adfffbf",
  "7f7f7b1f5ffcdf5f7g12/eg11/bffbff9ffbfbbffbfbg115/7fffffdfcffffffff7fffff7dfcg14/77g10/",
  "5dfefffffdffffffff7ffeff55fffffffefffffeffffffffddfdg116/affeg17/affffffffefffffeffeff",
  "ffffffebfag14/effefffbffffbbg10/bffbffabfffff7fbfff9fdfdffffffaffbfffff1f9fffffffdfffb",
  "f7ffffe9fffbf9fffbg12/bbffffa9ffffeffffffffdfdb9g13/2f7dffbfdffffffaffeffeffff9ffffffa",
  "ffafbfff7ffbff6f7cffag14/eff6f78fffffaffaff8ffffddffff99ff7f1fffag14/aff2g14/affaff6ff",
  "7ffaffcff4ffffffff9ffffffff3fffff3fffffaffafffff8ffbffbfffffffff7f3g14/2ff3ff69f0fffff",
  "ffffdfeffffffffabfff349f0fff1fbffffffff7ffff703ffffaffaffcffcfdf9f9f989f5f1"]

/-- Packed bitset 13 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask13 : Nat := sunMask% [
  "g27/dfdg12/efffffeffdfffffbg17/bg23/dfffffff9g111/7f7g33/bg35/6f7ffffffeffeg17/7g43/bf",
  "fffffeffffbg53/bg39/3f7eff6ffaffeg23/bffffffffag10/ddffdg32/effaf7g12/7fffffeffffffffe",
  "g26/efffffbffbg41/7g11/6g47/eg17/7g41/eg17/dg29/effffffffdffdfffffffdg27/0g11/6f7g15/0",
  "f7g15/2g17/dg55/7eg16/bg17/bffffffbg50/bg29/bfbg24/bffbg25/7g35/bfff7ffbffffffff7f7g18",
  "3/dg14/7g14/eg17/eg11/eg155/bg29/ag17/effffffffbg71/effffbg57/7f7g18/effffdfffffffffaf",
  "bfff7ffbffeg23/6f7ffffffaffeffbfffffdg10/9fffeg35/aff6g41/affbfffff9g38/7ff0g11/eg17/0",
  "g32/dffffdfffdfffff7f9"]

/-- Packed bitset 14 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask14 : Nat := sunMask% [
  "g27/9fdg12/efffffeffdfffffbfffffbg32/bff9fffffdf9g27/bg14/efffffeffeg20/2g62/9g11/ag11",
  "/dg20/ag20/cg11/dfdg41/bffffffag23/eg17/eg10/bfffffbg39/2f7fff6ffaffeg11/8g11/bg17/eff",
  "9ff9g35/af7g12/7fffffaffefffffbg32/affeg41/dg11/eg11/dg11/cg29/eg11/7g41/eg67/dg27/5g1",
  "1/6f7g15/5f7fffdg11/eg17/dg55/7eg16/bg12/3ffff3ffffffbfffffbg44/bg29/bfffffbg20/bg64/b",
  "fff7ffbffffffff7f7g12/eg167/7g17/7g29/7ffeg17/eg11/dg137/ag17/eg11/bg14/effeffffffffbg",
  "11/bffbg35/7g20/eg23/bg11/eg26/7f7g33/afbfff7fffffefffffbg17/6g11/bg13/9fff7g41/aff6ff",
  "fffaffcg20/3g11/affffffffdffbffbg32/7ff0g11/eg17/3fffffbg26/cffcfffff9fffff5f1"]

/-- Packed bitset 15 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask15 : Nat := sunMask% [
  "g29/bg66/bffffbbffffbg114/bg14/affeg14/bffffffffeg35/effffffffeffffffffeg11/ebg17/bg22",
  "/eg41/effffffbg46/6ff2fffff7ffffffffd9fffffffag15/dg13/eff9ff9fffff7ffffffffeg11/6ffff",
  "ffffef7g12/7fffffaffffffffbfffffbg14/7g11/affeffffffffag54/dg13/eg41/7g41/eg14/ddf7f7f",
  "7g17/7g16/dfffffddfffdfffffffffeg15/df7g11/6f7g13/df5f7fdg31/dg32/6ffffffbg10/7ffff3g3",
  "6/efffffbfffffbffffbg18/bbg17/bfffbg25/9f9fffffdg14/bfffffbg29/abg28/effffbfff7ffbbfff",
  "ffffff7g163/dfdffffffff7ffffffdfdg14/7g11/ddg22/7dg22/ddg121/eg17/eg27/bfbg38/bffbffag",
  "32/7fbg11/bffffffeffffbg24/afffffeg11/bg16/7g12/affeg14/effafbffffffbg29/afffffbg11/df",
  "fff99ffff9g21/2g20/7ff7ffag29/3fffffeffffffffcffbffbg26/2ff3ff6ff4g20/abfffbfbf7fff5fb",
  "g14/23g10/cffffdf9fdf98dfff1"]

/-- Packed bitset 16 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask16 : Nat := sunMask% [
  "g24/effffdg18/eg53/9ffff9g111/3f7g15/affeg14/bg35/6f7bfffffeg20/7g50/efffffeg92/3fffff",
  "fffbfffffcg20/bffffffffag11/dffdg11/bg14/6ffffffffag14/7fffffafffffeffag26/efffffbg11/",
  "ag44/7g65/7g56/dg23/7g17/dfffffdffffdg27/0g11/6f7fff7g11/0f7g33/dfffffdg26/6g22/bg17/7",
  "g17/bg33/bg23/bfbg27/dg20/bfffffbg28/7g15/7g19/bfff7ffbfffffeffdf7g30/9ffffbg138/7ffff",
  "ffffeg14/7g14/eg17/eff7g164/ag26/effag17/effffffffbg17/eg23/bffbg19/bffffffeffffbg24/b",
  "g32/3f7g12/affeffeffff9fffffffffafbfff7ffbg26/6f7bfffffag11/dfffff9ffff9fffeg17/6g20/7",
  "fffffag29/3fffffeffffffffdg17/3g14/2ff3ff7ff0g20/affffbcff0g20/bfffffafffffdffdfdfffdf",
  "f8ffff9"]

/-- Packed bitset 17 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask17 : Nat := sunMask% [
  "g23/befffffcg17/efffffbg11/dffffbg24/bfffff9ffff9g108/aff7f7g14/3affffffffbffbfffffbff",
  "fffeg16/bfffbfbbfffff6f7ffffffeff6g16/77ffeg22/bffafffffafffffbfffffffffefbffbefffffff",
  "bg11/eg32/bg21/affffffffcf7effff73ffeffeffaffeff8ffdffbf5fffbffffffffaffdfdfff2ff6ffff",
  "5dffdfdcg116/7g23/6ff4ffcffefffff6ff6ffffffffdffdfffff5f5fffffddffffffffdffffffffcff5f",
  "fdg10/77g20/7ffef7ffffffdfdffffffeffffefffffffffdffdfd5fdg11/eeff5fdffffff6ff5ffff5dfc",
  "cffdfdffdg21/3f3fff0ff8ffafffff6ffeff6ffffffff8ff0f79g17/dfffff9ff5fffffdf7bfffff8ffff",
  "bg18/6g11/af0fffff3fffefeg14/5ffffffffdfffffbffbffffff3fffff7f5ff7bg11/affbg20/bfb9ffb",
  "fbbffffdfffffffffefdffffff9ffbf9g11/bbffff9fffaff9ffffffffbffdffffffff6ffff7g12/2ff2f3",
  "ffffffaffafffffbfffff7ffbffefffff2f7g15/6f7ffffffbffbff3ffff3bffeg11/eg16/7fffff6effff",
  "efffff4eg17/dffff5ffffffdfdff6g12/dffff5dg10/6ffffffeg14/7ffffffffefffffeg23/eg17/eff7",
  "ffffffffeff7g151/bfffefefffffffffefffffbfbfffafffffffeg11/afffffffffbg13/efffffefffaff",
  "ag14/affbfffffcfffffbfffffaffeff6ffeffffbg12/bffffbg15/4ffbff9fbbffcffffffffbff3f7g12/",
  "afbefbaf8fffff1bffff22fffff7ffffccffdfffffff8fffbf9df9fff7f7ff3fff8ff4ffffffffdfffff9f",
  "8ff9effeg14/eff6fffffdg11/aff6ff6g14/1fffff9ffbfffffbff7fffff8ff1ff5ff9ffffffffaff3fff",
  "ff6g14/2ff3ff3ff0g26/8ff0g19/bffffff0ff8ff1ffbfdfffdff8ff3f9"]

/-- Packed bitset 18 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask18 : Nat := sunMask% [
  "g24/eg41/dg29/bg122/7f7g27/bg32/bffffffff7f7g171/effffffffeg14/dffffffffbg17/eg14/cg14",
  "3/6fffffeg92/7ffff7g35/dg15/eg11/eff5ffff5dffcg31/7fff0g29/0f7g24/bg11/bg53/eg16/dg35/",
  "7bg14/bg20/bffbfffffbg23/bg17/bffffffffaffbffffffffbg29/3g14/eg23/2g17/eg11/bff7ffffff",
  "ffeg119/eg14/7ffffffffefffffeg23/eg17/eg11/eff7g209/bg26/ag14/bg14/bffffffffeg23/bg23/",
  "bff9g17/3f7g12/bfffffaffffffffbg41/7f7ffffffaffeg47/dg14/eg23/9ffbg17/bff7ff9g17/eg14/",
  "3fffff3ff0g29/0g26/affaff5ffffdg12/"]

/-- Packed bitset 19 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask19 : Nat := sunMask% [
  "g24/eg23/eg58/9g111/7f7g15/ag11/bfffffbg35/6f7ffffffeffeg17/7g50/eg80/ag11/efffff3ffef",
  "feffeffefffffdg20/dfffffag11/dffcg143/6fffffefffff6g47/eg17/7g20/7ffeg17/eg19/dg15/eff",
  "5ffffffffeffdffffddffdfffffffdg23/7fff0fffffafffff6g17/0f7g33/dg32/eg23/eg16/dg17/bfff",
  "fffbg26/bg20/bffbfffffbg23/bg17/bffffffffaffbg38/3ffbfbfffffffffbg11/7g11/3g29/bffffff",
  "fbg123/eg14/7ffffffffefffffeg23/eg17/eff7ffffffffeg212/bg26/bg14/affbg11/bfffffbffefff",
  "ffeg44/dg17/3f7g12/affefbaffffffffbfffffafffff7fffffeg23/7f7ffffffaffeffffffffdg10/9g1",
  "8/effefffffdg11/aff6g41/affbfffff9g32/2ffbff3ff0g29/0g32/dffffdfffffffffbf9"]

/-- Packed bitset 20 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask20 : Nat := sunMask% [
  "g24/eg23/efffffbg11/dg35/9ffffdg108/aff7f7g15/ag11/bg11/eg20/bffbfffff7f7ffffffeg20/7f",
  "feg47/efffffeg74/ag11/effffffffefffffbfffffcffdg17/bffffffffag11/dffcg143/7g77/7g20/7f",
  "feg32/dffffdg18/7g17/dfffffdffffdg21/3f7fff0g17/eg11/0f7g66/eg23/eg16/7g48/bffbg20/bff",
  "bfffffbg50/bg23/effff7g12/bff3f7fffffffffbg11/7ffbffffffff3f7g24/bfffffbg20/eg23/eg29/",
  "dg11/dfdg21/dg32/7ffffffffefffffeg23/eg20/7g179/efffffbfffffag29/bg41/affbg11/bfffffff",
  "feg50/dfffffdffffffffbff3f7g12/affeffaffffffffbg11/7g25/dfff7f7ffffffag17/9ffffdfffeg1",
  "7/6fffffdg14/6ffeg20/9ffbffffffff7g14/dg17/6g14/2ff3ff3ff0g26/8ff0g26/afffff9ffbfdfffd",
  "ff8ffffd"]

/-- Packed bitset 21 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask21 : Nat := sunMask% [
  "g24/eg191/bff7f7g27/bg28/bfffbfbbfffff7f7g30/eg25/afffffag29/bg78/eg23/dffbg14/bffffff",
  "ff2ff6fffffdffdffcg116/7g26/6g34/7g24/eg38/7ffff7g35/dg27/6ffffffffdffeg31/7fff0g14/ef",
  "feg11/0f7bg23/9ff5g52/0fffffffffefeg63/bffbg20/bfbbffffbbg16/dfffffffffbfbg12/bfffffff",
  "fbff9g20/6g17/3g14/eg23/2g26/bffbffbffffffffeg11/eg16/7fffff6eg29/dffff7ffffffdfdg20/d",
  "dg32/7ffffffffeg29/eg29/eg160/eg29/eg21/bg13/eg27/bg14/bffffffffeffeg41/5fffffdg17/7f7",
  "g12/bfbfffaf8fffff5bg32/bf9dfffff7f7ffffff8ffcg62/effeg20/9ffbfffffbg11/bfffffbg17/6g1",
  "4/3fffff3ff0g29/0g26/0ff8ff9ffbfdfffdffffffff"]

/-- Packed bitset 22 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask22 : Nat := sunMask% [
  "g12/8cfadffff0df42f0f000f0d126f6f30df0d400f2d4f9f1db28f8f1fff6f300f0d02bf3ff3ff3f38fff",
  "df1ff9d911fff100f2e088f3e624f2f400f2efc8fbe820f2e0f6f2f284f2fc44f6f4g15/2f700f2e02af3e",
  "fffffff89ffef93fbf300f6e02ff3e68ff0c40ffff46ff2ff4ff1ef1ff9d53ff2f65ff4c44ff4c4fff5d72",
  "ff8c5fffae71fffc4ffffff2ff1e4fffccf5ffdd54ff4f400f0f0aaf2f24ff1f420f8fff0f1f022f2f226f",
  "3f204f4f40ff8f0fdf5f720f8f3fff2fb02f0f02af3ff2cf1f0ccfcfff1f9f130f4f0f8f0d0a8f0d00cf0f",
  "408ffdf48fff108f3d86ff2f21cf2f408f8d0f9f1d328f8d1fff2f3cbf0d03af3fffcf1f0b8fcdf19f9d33",
  "af6f205f0d5ccf0c4ffffff24f4dff6f0e444f8d426f2f6f4f0c406f0d4fdf1d724f8c5fff2e704f0d42ef",
  "3ef7cf5ec8cfccf15f9d52ff4c4f0f0e0faf2e2fffffcf0f0eff0f1e0f0f0e0fefafafffffff0f0e2f9fff",
  "3f0f8f1fffeebfffffffaf3effcf9fafafeeff1f9f1f1f5f180f0c088f0c80ff8d400f8cf41f4e000f0c8a",
  "efafa04f0c608f4c0f9f1d32ff8c1fffaeb88fac82af7ef2ef3f2ccfccf11f9d108f4cc6ff5cfecf4c466f",
  "6f4fcffcf75f5ff7df5f566f6f666f6f6e4f4c4fdf5df6cfcc5fff6effcfeccfeffef6cf5e4fffddg13/aa",
  "f2e2g12/49f0cf4af0e808f0c03ff3f38cf8dcfffffff9f9dbfffffffff3e308f0c02af3ff2cf1f098fccf",
  "5dfdd5ffffff01f0f08affc00cffd444f6cf62f2e201f0c126f2ff26f2e6fffffff9f1d320f8c1fffff300",
  "f1c03bf3ff2cf1ef88fdcfffffff00f4f02af3f2aafff23ffbf76ef7ffeaf3f22af3f22efbf2fef3f73bf3",
  "f3fff7f73bfbf3fff7f72ffbf2ffffff6ff7f6g12/2afff2bafaefdcfccc14f8d491f8ef54f8e232fae236",
  "faf2ffffff10f9c3fdfdd778fac9ffffe310f8e03afbeg13/91f9d172feeaf2f5c188ffc144f4d500f4df4",
  "0ffe100f4f1ffffff14f6c500ffc1f9f7d3fffffffff7e34ff4c12bf7effcf7e1c8fccf11fdf388fcc944f",
  "4cfccf4cc55ffd5c4f4df44f4ecfef6e666f6f6fcf4cc44f5cffdf5d765fcc5fff6e776f6e66ef7eg13/55",
  "fdd5f4f4cf22f2e2aaf2e2a6f3f62ff2ef62f2e222f3e226fff2aefafefffffffbf3ff26fbe3fff2e3ffff",
  "fffaf3ef3ff3f3bbffff33fbf322fee2f3fae2faf6e226f2f6ffffff62f2e2fffffffefafa3ff3f7aafaea",
  "fbf7f3fffffffff3f33bf3ffaafbef2ef3f2aafeff77fff7fffffff0f2c0f8f2d1f4fad4fcf2cff8faeff8",
  "f2c0f6f2f2f4f3c5f0f2c0f9f3d3f4fec5fff3e3f0fac4fafbfffcf3e0f8ffcff1fff1f0f7c000f0f288f0",
  "c204f2d600f2cf73f3ff80f4c2aefafa0cf0c600ffcbf9f1d320ffc3fff7ef10f8c32affefacfdfaa8fccf",
  "11fbd388fccg13/04f0d440f0cf40f1ef00f0c026fef204f0c408f8c0fbf3f320f8c1fff2f35ff4c42af7e",
  "f6cf5e488fecf11f9d100f4c0"]

/-- Packed bitset 23 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask23 : Nat := sunMask% [
  "g12/8cfadffff0df42f0f000f0d126f6f305f0d400f2d4f9f1d320f8f1fff6f300f0d02bf3ff3ff3f38fff",
  "df1ff9d111fff100f2e088f3e624f2f400f2efc8fbe820f2e0f6f2f204f2f444f6f4g15/2f700f2e02af3e",
  "fffffff89ffef13fbf300f6e02ff3e68ff0c40ffff42ff2ff4ff1ef1ff1d53ff2f65ff4c44ff4c4fff5d72",
  "ff8c5fff2e71fffc4ffffff2ff1e4fffccf5ffdd54ff4f400f0f0aaf2f20ff1f420f0fff0f1f022f2f226f",
  "3f204f4f40ff0f0fdf5f720f8f3fff2f302f0f02af3ff2cf1f0ccfcfff1f9f130f4f0f8f0d0a8f0d00cf0f",
  "408ffdf48fff108f3d02ff2f21cf2f408f0d0f9f1d328f8d1fff2f30bf0d03af3fffcf1f0b8fcdf19f9d33",
  "af6f205f0d58cf0c4ffffff24f4dff6f0e404f0d426f2f6f4f0c406f0d4fdf1d724f8c5fff2e704f0d42ef",
  "3ef7cf5e48cfccf15f9d52ff4c4f0f0e0faf2e2fffffcf0f0eff0f1e0f0f0e0fefafafffffff0f0e2f9fff",
  "3f0f8f1fffeebfffffffaf3effcf1f2fafeeff1f9f1f1f5f100f0c088f0c00ff0d400f0cf41f4e000f0c0a",
  "efafa04f0c600f4c0f9f1d32ff8c1fffaeb88fac82af7ef2ef3f2ccfccf11f9d100f4c46ff5cfecf4c466f",
  "6f4fcffcf75f5ff75f5f566f6f666f6f664f4c4fdf5d764fcc5fff6e7fcfeccfeffef6cf5e4fffddg13/2a",
  "f2e2g12/09f0cf4af0e008f0c03ff3f38cf8dcfffffff9f1d3fffffffff3e308f0c02af3ff2cf1f098fccf",
  "5dfdd5ffffff01f0f08affc004ffd444f6cf62f2e201f0c126f2ff26f2e6fffffff9f1d320f8c1fffff300",
  "f1c03bf3ff2cf1ef88fdcfffffff00f4f02af3f2aafff23ff3f76ef7ff6af3f22af3f22ef3f2fef3f73bf3",
  "f3fff7f73bfbf3fff7f72ff3f2ffffff6ff7f6g12/2afff2bafaefdcfcc414f8d411f8ef54f8e232fae236",
  "faf2ffffff10f9c3fdfdd730fac1ffffe310f8e03afbeg13/11f9d172fee2f2f5c188ffc104f4d500f4df4",
  "0ffe100f4f1ffffff14f6c500ffc1f9f7d3fffffffff7e30ff4c12bf7effcf7e1c8fccf11fdf388fcc944f",
  "4cfccf4c455ffd544f4df44f4e4f6f6e666f6f6f4f4c444f5cffdf5d765fcc5fff6e776f6e66ef7eg13/55",
  "fdd5f4f4cf22f2e2aaf2e226f3f62ff2ef62f2e222f3e226fff2aefafefffffffbf3ff26fbe3fff2e3ffff",
  "fffaf3ef3ff3f3bbffff33fbf322f6e2f3f2e2faf6e226f2f6ffffff62f2e2fffffffefafa3ff3f7aafaea",
  "fbf7f3fffffffff3f333f3ffaafbef2ef3f2aafeff77fff7fffffff0f2c0f8f2d1f4f2d4f4f2cff8faeff0",
  "f2c0f6f2f2f4f3c5f0f2c0f9f3d3f4fec5fff3e3f0f2c4fafbfffcf3e0f8ffcff1fff1f0f7c000f0f288f0",
  "c204f2d600f2cf73f3ff00f4c2aefafa04f0c600ffc3f9f1d320ffc3fff7ef10f0c32affefacfdfaa8fccf",
  "11fbd388fccg13/04f0d400f0cf40f1ef00f0c026f6f204f0c400f0c0fbf3f320f8c1fff2f35ff4c42af7e",
  "f6cf5e488fecf11f9d100f4c0"]

/-- Packed bitset 24 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask24 : Nat := sunMask% [
  "g16/dfffffffdff6f4ffffff3ff6f36ffef68ffefcfffbff2ffaf1g18/bg11/bffbfffffff1ffffeffff3e",
  "g37/effeg20/2g17/afffeffffff7g10/ef8ff3c5g12/5ff7g11/eff7ffff7g12/afffddffffff3ffff7g1",
  "5/eefdfffff4ff6f5fffffdaffffa6ffff5g11/6g11/2fffff6affff8fffff7bffff7ffffffeffff2g12/e",
  "g10/93ffff1ffffffeff7f73ff2f6ffffff7g11/7ff2f7ffffffaffefeffffffaffaffffffffeffbfeg12/",
  "bfffffbffbf7bff6ffffffffcff3e7g15/ef4g16/e68ffefefff3f7fffbfdffffffeff2f6g10/ef8ffeefd",
  "fffffeff6f5g39/afeg11/bfffffffffefdg33/bfdfff7f9g12/1ffaf4ffffff5ffeffffffffbffafaffff",
  "ef9ffeeffff7f73ffbf1g24/dfffffdffff51ff7fdffffffeff7f66ff6f6ffffff7ff7ffffffff7ff6f6g1",
  "5/7dfeffedg67/4ff6fcffffff3ff3f7effefefffffffffbdbg12/aff2f3ffffffbfffffbffeeg19/afffd",
  "aeffffeg18/bffafffffeeeg10/dbbffbf9g18/bfffefefffefffffffeffef9g12/3ffbf7ffffffeff7f6g",
  "11/afffff7bffffbfff7f73ffbfbffffffeffffag142/dfffffff5ff7ffffffff4g17/7fffeg10/7g14/7f",
  "f6g17/eefffffffcffeffffffdfffffccdfffd5g27/efedfffffffffd7efffd5fffffffffef6g23/5g12/b",
  "ffffffffbg41/bg26/bg11/bfffffbfffffffffeffff7f32ff3f6g21/bfaffffffafffeafff7f3g12/3ff3",
  "ffffffffbg28/dfff3f1fffffdg23/bg11/bfffbfffffff5g11/7g27/7g14/aff2g11/7g11/affffffff9f",
  "fffffffbdfeg11/bffaffffffffbg11/9ffbg32/5ff7ffffffff7ffef6g11/8fff7f33g14/eg14/cffeff9",
  "ffff54ff6f1"]

/-- Packed bitset 25 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask25 : Nat := sunMask% [
  "g29/6g11/37ffff7affffeffffff2g23/bg22/1g72/2g28/7g66/ag59/6ffff5g11/6g11/3fffff7affffe",
  "ffffffbg16/6g29/1g137/4g17/7affffeg18/effff6g12/9fffffdg10/dg125/5ffffff7g23/bg11/3g29",
  "/dfffffdffff5g23/6g23/6g95/cg11/7g30/affff3ffffffbg35/effffeg42/bg23/bg35/3ffff7g29/7b",
  "g179/5g11/4g17/7g29/7g47/dg64/7g23/5g126/7ffff7g30/eg23/3g11/bg64/bg35/7g162/7g35/3g47",
  "/"]

/-- Packed bitset 26 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask26 : Nat := sunMask% [
  "g29/effffff3fffff7g10/eg11/3g18/bg27/eg67/bg17/bfffeffffff7g10/eg59/dg29/efffffffdg22/",
  "5g11/eg11/2g11/dg11/7g11/6g23/9fffff1g137/eg16/effffffeg34/efbfffeg12/7g65/dg59/5fffff",
  "f5g23/dfffeg12/dg24/dg10/55g22/6ffffff7g11/7ffff6g90/7ffffcffffff7ffff7g16/dg18/7g47/e",
  "g28/eg11/dffffffdg22/efffffeg30/7g11/eg190/dg19/5g17/7fffeg25/7g29/dfffffffffdg11/dg31",
  "/dg15/d5g11/6g23/5g118/eg12/6g23/eg11/eg18/3g11/bg189/dg73/7g71/bg11/"]

/-- Packed bitset 27 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask27 : Nat := sunMask% [
  "g29/effffff7fffff7ffff7g17/3g18/bg22/7g90/bg10/7g10/eg19/dg39/dg37/dg22/5g11/eg11/3fff",
  "ff6g11/7g41/97ffff7g137/6g16/e6g40/efbg16/7g41/eg23/dg35/dfffffdg17/4ffffff5g21/eg12/7",
  "fffff5g24/dg10/7dffffdg17/6g23/6g16/dg78/effffff7ffff7fffffeg118/dffffffdg59/7g11/7g17",
  "/7g11/7g180/5g17/7fffeg65/dg11/dg47/dg168/6g23/eg17/3g53/dg11/dg23/bg23/5g100/dg73/dg1",
  "6/eg17/bg30/dfffffbffffdffffff"]

/-- Packed bitset 28 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask28 : Nat := sunMask% [
  "g27/6f6ffffff7ff6ff6ffef7effefefffbfffffag32/bffbfffffff3g72/2g17/ag10/7g30/dg68/effff",
  "ffffcg10/dffffff6ffff5g11/eg11/3fffff6affffefffff7g12/effff6g12/eg10/9fffff1g12/bff2f6",
  "g18/7ff2f7ffffffaffefefffffffffaffffffffeffbfeg12/bfffffbffbf7fffeg29/ef6g17/6affefeff",
  "fbfffffbg26/affeffffffffeffeg41/afeg21/eg35/bfdfff7fbg12/5ffef4ffffff5g14/efefffffffff",
  "eg38/dg10/7dg20/6f6fffffffff7g11/6f6g15/7fffffeg73/effffff7ffff7effffeg11/bg12/bffff3f",
  "fffffbg62/bg23/bg20/bg35/3ffbf7g23/afffff7bffffffff7f7g168/5ff7ffffffff4g17/7g14/7g14/",
  "7ff6g17/effffffffcffeg14/dg110/bg41/bg65/7f7g21/bffffffffeffffffff7fbg12/bg40/dg35/bg1",
  "5/bg47/7g14/aff2g23/affffffffbg23/bg11/bg11/bffbg32/5ff7g11/eg13/efff7f3g30/cg17/"]

/-- Packed bitset 29 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask29 : Nat := sunMask% [
  "g29/effffff3fffff7ffff7g11/bfffff3g18/3g11/7g15/eg36/7g48/bg10/37ffff7ffffeg19/dg39/dg",
  "29/dfffffdfdg10/eg23/effffffbffff3fffff6g11/7fffff3g12/bfffff7fffffdg10/37ffff7g137/6g",
  "11/6ffffe6g11/7g18/bfffefffffefbg10/7fffff7g29/7g11/ag23/1g35/5fffffdffffccg11/4ffffff",
  "dffffeffffffbfffff7g16/7g18/bfffef3fffffdfffdf3ffff55fffddg17/6ffffdf7g16/6g16/dg25/7g",
  "45/df5ffffeffffff7ffff7fffffeg10/dg31/dg22/dg11/6g11/6g16/e6g10/d7fffff7g28/dg12/7g84/",
  "7g17/7g117/dg19/5g17/7fffeg31/bg15/dfbg15/dg11/d5ffffffdg16/7fffffeg11/7fffff7g16/eg17",
  "/d5ffffdg126/6ffffff7ffff6g11/ag17/3g18/bfffef3g148/6g23/eg16/dffffff7g16/eg11/df7fffd",
  "g31/dg11/bffffafffffeg11/bfffffdg24/dfffffbg11/"]

/-- Packed bitset 30 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask30 : Nat := sunMask% [
  "g29/effffff3fffff7g22/3g18/bg27/eg85/bg10/7g155/3g23/7g35/3g143/eg11/6ffffeg43/bg10/7g",
  "47/ag23/5g35/5g23/5ffffffdg17/7g47/dfffff7ffff7g23/6ffffff7g16/6g16/dg73/5ffffeffffff7",
  "ffff7g16/dg54/dg11/6g28/eg11/dffffff7g28/dg233/dg19/5g17/7fffeg47/dfbg15/dg12/5g23/7g2",
  "3/7g35/5g131/6ffffff7ffffeg11/eg42/bg335/bg11/"]

/-- Packed bitset 31 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask31 : Nat := sunMask% [
  "g65/7g18/bg27/eg85/bg10/7g108/dg70/7g35/3g143/eg11/effffeg43/bg58/eg23/5g35/5fffffdg42",
  "/7g41/bg11/bfffff7g29/7g107/5ffffeg83/dg11/6g28/eg47/dg233/dg19/5g17/7fffeg47/dfbg15/d",
  "g95/d5g131/6ffffff7ffff6g11/eg42/bg148/eg23/eg102/bffffag54/bg11/"]

/-- Packed bitset 32 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask32 : Nat := sunMask% [
  "g65/7g18/3g64/7g48/bg10/3g10/eg19/dg75/dfdg70/7g35/3g155/6g48/bg58/eg23/5g35/5fffffdg1",
  "7/6g11/eg100/dg109/7ffffeg83/dg11/6g11/6g16/eg18/7g28/dg253/7g21/eg31/bg15/dfbg15/dg19",
  "/dg57/eg17/d5g131/6ffffff7ffff6g11/eg36/bfffffbg148/eg23/eg90/dg11/bffffag23/dg30/bg11",
  "/"]

/-- Packed bitset 33 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask33 : Nat := sunMask% [
  "g36/3g28/7g18/bg11/7g101/bg10/7fffff7ffffeg19/dg75/dfdg10/eg23/eg11/7g23/7g35/3fffff7g",
  "137/eg11/6ffffeeg40/efbg16/7g41/eg23/5g35/5fffffdg17/4ffffffdg17/7g47/dfffff7fffffdfff",
  "ddg17/eg23/6g16/dg73/7ffffeg17/eg65/dg11/eg11/eg16/eeg10/dg289/5g17/7fffeg49/bg15/dg42",
  "/eg17/7g34/d5g131/6ffffff7ffff6g11/eg191/6g40/dffffff7g66/dg16/efffffeg17/dg24/dfffffb",
  "g11/"]

/-- Packed bitset 34 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask34 : Nat := sunMask% [
  "g36/37ffffbfffff3bfffefffffbg24/7g11/7fffff77g11/bfffffffffeg10/eefffffff7fffafffffff7",
  "fffeg24/bg11/bbfffffbfffbf7ffffffffef9g17/dg11/bfffffdfffeg23/eg29/dfdffffffdfffdfbfff",
  "bfffffff1fffffffffdg17/dg13/5fffffffffbfffffffbfffffdfffffdfffff3fffbf7fffffdffdffffff",
  "efffffefdffdf5ffffdffffff7ffffeffffffddfffeg31/dg11/dffdg18/eg24/77fffefffffe3ffffefff",
  "ffff7g28/bfffff7fffff7ffffffdfffcg11/ef3g21/efffffff1fffbfffffff5fffdfffffbfffffffbg11",
  "/bfffff1fff9fdfffdddffccddffecfffffeffffffdfffecg11/effffeeddfffeg16/eg11/efffffffdfff",
  "dfffffffddffddg22/dg35/dfffffdg29/dg60/eg36/7g11/7g12/dfffcffffeefffffeg10/eeg16/eefff",
  "ffffdffdg26/dfffffdffdg134/7fffeg11/efffffff7fffafffffff3fffbg17/bg25/3fffbg25/1ffff5f",
  "ffeg13/d5ffef11fffff9g22/bbg10/d9ffdf3g11/ddffcfddfffdfffffffdffdf5g22/eg10/dg11/eg11/",
  "eg13/75ffddg10/eebffffaf7ffffffffef7fffefffffff37fffabffffefffffffbfffff7fffffffffbfff",
  "ffffbffff7g11/33fffb7g18/7fffeffffff7fffeeg11/ebfffffbffffeg24/bfffeg30/dfbfff9f7fffff",
  "dg21/efdfffdf5fffefdfffbf5fffdfffffbg25/1fff9fdfffffdg11/7fffeg23/edfffffdffffffdffdff",
  "5g20/effdfffffdffdff7fffffdffdg25/dg11/bffffa9dfffcbdfffffffffbfdfffdg19/dffffddffdfbd",
  "ffffddffff"]

/-- Packed bitset 35 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask35 : Nat := sunMask% [
  "g37/7ffffbg16/bg24/7g40/eg11/efffffff7fffeg48/bbfffffbfffbf7ffffffffeg19/dg17/dg57/dfd",
  "g10/dg13/3g27/dg13/dg29/dfffffbfffbf7g153/efffffeg13/7g28/bg18/dfffcg35/eg19/5fffdg31/",
  "dfffdfdfffdg17/effffffdffffeg11/effffeeg42/dg11/ddffddg22/dg35/dfffffdg90/eg61/dfffdg1",
  "1/eg11/eg16/eefffffffdffdg32/dg251/3ffff5g17/d5ffeffffffff9g35/9ffffbg15/cg19/dg22/eg5",
  "2/ddg127/7fffeffffff7ffffeg11/ebg174/dg11/7fffeg24/dg12/dffdff7g29/dg40/dg11/bffffabff",
  "ffeg11/bfdfffdg24/ddffffbdffffddffff"]

/-- Packed bitset 36 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask36 : Nat := sunMask% [
  "g37/7g46/7g11/7g28/eg19/7fffeg48/bbfffffbfffbg30/dg17/dg59/dg10/dg13/7g77/bfffbf7g153/",
  "eg48/bg18/dfffcg13/7g21/eg23/dg13/bg17/5fffdfdfffdg17/eg11/eg233/eg77/eg11/eg17/efffff",
  "ffdg29/dg262/7g17/dg12/dg22/bg11/d9ffffbg35/5g22/eg48/7ffffdg131/effffff7ffffeg11/eg36",
  "/bg138/dg11/7fffeg23/edg12/dg29/dfffffdfffff7g34/dg11/bffffadffffcg11/bg36/bg11/"]

/-- Packed bitset 37 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask37 : Nat := sunMask% [
  "g37/7g87/eg11/efffffff7fffeg36/bg18/bfffbg12/9g17/dg11/bg78/bg71/bg17/bfffff7g15/effff",
  "fffdfffffffffdffffff7g60/dg21/eg29/eg48/bg18/dfffcg35/eg23/dg13/bg17/dfffdfdfffdg11/eg",
  "29/eg287/efffffefffffeg37/dg173/7g15/efffffff7g63/bg30/7g17/dg12/9g22/bg12/dg16/dfffff",
  "dffffdg12/5g76/dg131/effffff7ffffeg11/ebg186/7fffeg23/eg13/dg35/dg11/dg28/dg11/bffffab",
  "g53/bfffffdfffff"]

/-- Packed bitset 38 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask38 : Nat := sunMask% [
  "g48/7g53/77g21/eg11/efffffff7fffafffffff7g47/bfffbf7g10/9g17/dg77/dffffffdfffffbg71/bg",
  "17/bfffff7g23/dffff5ffffdg67/dg21/eg24/7ffffeffffff3g41/bg11/7ffffffdfffcg35/efffffffb",
  "g15/dg13/bg17/dfffdfdfffdffffffddfffcg12/dffffdg11/eg60/ddfffdg217/dfffffffffefffffeg1",
  "1/eg25/dg292/7g17/dg12/9g40/bg11/ddffffdffffdfffffffdffff5g72/dfffdg12/bffffeg29/ebg12",
  "/bg23/bg16/bbg23/7fffeffffff7ffffeg11/ebfffffbg72/7fffffdg21/efffffff7fffffdfffffffffd",
  "fffffbg25/dfff9fdg17/7fffeg37/dg76/dg16/bbfffffbg16/dg30/bfffffdfffff"]

/-- Packed bitset 39 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask39 : Nat := sunMask% [
  "g24/77f2f2ffffff67f6ff2ff2f727fff6fffbfffffaf3fff7f7g12/bg11/bffbfb37fff3fffffbebfbef2",
  "ff2f6fffffffbfbfafffffff7f2f2affffe67f6f6g42/bbfffb33f7f3ffffee9ff9ddaffffcffffffcff9g",
  "11/afefffcceeffcceg10/cdfffaeg22/cffffffdfcffdfcfdfff8abfafa6ff1f4fffffff1f1f8ffffff77",
  "f3f725fff42ff8f6fdf5f7f9f8g20/afffffeffcfff9f9fb31fef0g12/0ff0f4ffffff49fff9ffffff6ff2",
  "f3fdf2g15/9f8f9fffafbg18/bffeffbff9db3bf6f2ffffffeffaeeg13/7f2f6ffffff67f6f6f7f2e62ffa",
  "f6fffbfff7fbf7g22/efaffeefbfffff2ff6e6fdffe8g11/cg21/afafffffff1f1f3fbfff3f5fcf5g28/ef",
  "f9f9f9f3f7f3ffffffcdffcc4ffef4ffffff55f7f5ffffffeffefe6fffe7fffffffdf7d7fffff5fffeeg19",
  "/dg11/ddffddfffffffdfcccfff6f4fffffff5f7fffffffff7f6f6g13/df5dffdfdcg23/effffdg39/bf2f",
  "fffffff7ff3f3affefefffffffbfbfbfffffffff7f7g12/bfffffbffeg15/dffffbbffdbbdffddfffffffb",
  "fbfbfffffffffbffbffbfffffffff9f9dffbf9d9g18/bfffffbffdg20/abfffabffbf7g18/effffafff7f7",
  "bbfffbfffff7fbfbf3fff7f7g30/bbfffbg115/9ffcf4dfcffffffff41g16/35ffeffffffff9g14/eg22/e",
  "efb9ffff89fcdffdffcfcffedf55ffdfffffff57f7g17/eeffffffffdf7dff5fecffffeeg26/dg16/affef",
  "efffbfeffffffebfafeffffffeffffeaffafefffffffbfbfffffbfffffag14/bg11/bffbffabfefeg11/b6",
  "7f7feffffff6ff7fag11/a3ffbffafffeafff7g26/eg24/dfff9f9fbd9f5fbddfffffff9fbg11/afaf5f3c",
  "ff5f6c6f9fbdff5fee5fff3e3g22/effdfff9f1f7c0fffffa8ffaca2ff2feg18/effaff3ff0ce8ffffbfff",
  "1dbfffffbffffeg13/affffffffcefbffbfbg30/41f1ffffffff77fef2ffffff09f8c2fbf3f3f1ffc9ffff",
  "f3g16/efcfffffb9f9d901f4c0"]

/-- Packed bitset 40 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask40 : Nat := sunMask% [
  "g27/efefffffffffeffeffeg11/bfffffag32/bffbffbffffbg12/6ff7g26/efffffeffeg60/eg19/dg14/",
  "ag53/effffffffcffffdg12/eg16/eg17/eaffffeg36/eg10/bfffffbg15/6f6ffffff7g11/6ff2f7fff7g",
  "17/ag26/bfffffbffbffbff6g29/ef6g16/efaffefefffbfffffbg24/efaffeefffffffaffeg41/efeg21/",
  "eg30/effffffdfff7g14/dffef4ffffffdffff5fffffffffefeg15/7f7g42/dffffdg15/6f6fffffffff7g",
  "11/6f6g15/7dfffffdg79/7ffff3effffeg11/bg24/bg86/bg20/bg40/7g18/effffafff7f7g11/7g168/4",
  "ffeffffffff4g17/7fffeg47/efffffffcffeg14/dfffdg28/eg12/dg73/effeffffffffeg20/bg26/bg11",
  "/bffbffaffeg17/7feffffffeff7feg11/affffffefffeafff7g67/dg21/afafff7fffffefefffbfffffeg",
  "37/9fff7g14/effeg20/effaffffffff9fffffffffdg25/bg11/bffbg32/5ff7g11/effffffffaffffafff",
  "7f3g30/cg10/d8ff6f1"]

/-- Packed bitset 41 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask41 : Nat := sunMask% [
  "g29/6ffffff7fffffbfffffbffffeg11/3g36/7ffff7g12/bffff7g94/ef9fffdfbg11/dg75/dfdg10/dff",
  "fffag17/effffff7ffff77ffff6g11/7g41/b7ffff7g17/6ffffff7g11/7ffff7g76/eeg17/7g11/effffe",
  "ebffffeg34/efbg16/7fffffdg35/eg11/bg11/5g35/dg23/effffffdffffdg11/e7fffeg18/dg24/dg11/",
  "dfffddg17/6g23/6g16/dfffffdg90/eg118/dffffffdg59/7g23/bfffff7fffffbfffff7fffffbg174/5g",
  "17/7fffeg49/bg15/dfdfffdg53/dg49/bg89/bg28/effffff7ffffeg11/ebfffffbffffeg59/dfffff9g2",
  "9/ag11/eg11/5g35/9g54/dfffffffffdg73/dg23/bg10/bfffff9g24/dfffffbffffddfffff"]

/-- Packed bitset 42 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask42 : Nat := sunMask% [
  "g29/eg12/bg58/bg13/bfbfffff6feg11/efffffff7f2fafffffff7f6g45/bfffbf7f7ffffffff9ff9g14/",
  "dg44/bg23/cffffffffdffdfffdfffffbfbfffff7g20/7ff3ff75ffff7ff8fffdf5fffdf8g29/cfffbfbff",
  "77g28/5ffffdffffff7ff7g23/eg35/dff7ff6g13/eg15/7ffffffff7ffefefffbff3ffefffffbfffffbg2",
  "6/bffeffffffff7ff6fffdfffcg11/eg23/efffffff5f7g11/efdg31/dfffdg12/ddfffcfffffeffffffdf",
  "fffdfffffffffefeg15/7g11/eg32/ddfffdg15/6fefffffffff7g11/7feg15/5fffffdg29/dg123/dffff",
  "bbfffbg27/bffbffbfffffffff9fffffbfbfbg24/bffdg21/bfffag29/afff7g15/bfffbg157/9fffffffe",
  "ffffffff5g17/75g11/9g37/effbg12/dffffdffffff7g10/5ff7g29/7fff5fffffffeg27/dg16/bffffeg",
  "15/eg13/ebg12/bfffffffbfffffbg26/bffffffffeg15/7f7feffffff7ff7feg11/e3ffbffbffffffff7g",
  "55/df9fbf9f7g25/efef7fbfffdfefff9fbfff5fefdfffbfbg25/dfff9f5g10/dffbfbfff6feg21/afffff",
  "bffdffffffff1fffffffbg27/cfffffbg32/dg23/9g16/9g24/dfffffbffff9dfffff"]

/-- Packed bitset 43 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask43 : Nat := sunMask% [
  "g29/bffffffefffffag53/bffffbg12/ebfbefeff7g13/bfffffff7f2ffafffff67f7g44/bbg16/9ff9ddg",
  "12/cg14/afffffdffeffcg13/dg27/effffffffcffdfdffffffebffffeg29/efffffeg41/effffffbg22/e",
  "ff6ffffffff5ffff9ffffff6ff2fbfdf3g17/afbg24/bffeffbff9dbfff6g12/eg16/effffffffeffeffff",
  "fbef2ffafffffbfffffbg24/efaffeefffffffeffeg51/5f7g11/efdg28/effdfffdf7f7g17/effffffffd",
  "ff7fdfffffffffeg15/df7g44/ddfffdg15/6g11/7fffffffff7f6g15/df5dffdfddg28/dg56/ag47/bg23",
  "/bbg21/bg12/bffbfffffffff9f9fffff9d9g48/ebg28/effffbfff7fffbg173/dffdffffeg26/75ffefff",
  "fffffdg38/effdffffddfcdfffffffdffedff7g10/dg21/effffffffdffdff7feg33/dg16/affeg14/effe",
  "ffffffffeg18/bg40/bffbffeffeg29/7fbg11/bffffffeffffbfff7g63/7g25/efff7fbfffdfefff9fbff",
  "f5fefdg31/dfff9f5g16/effeg20/effaff3ff3ff8ffffffff1dg34/ceffffbg32/4ff7fffffffff7g10/0",
  "bfffbfbf7fff5fff9g24/cffffff9f9f9c5f5fd"]

/-- Packed bitset 44 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask44 : Nat := sunMask% [
  "fdfffcabfafafff6fee3f2fa0ff6f8ffffff23f2fa89fbff89fafe1df2fc4ffaf821f2ffffffff49f2fccd",
  "fff90ff2f889fff955ffff67fffeabfafffff6fea3fffa2ff6faffffff33f2fa23f7ff67f6fe3bf3ff6ffb",
  "g14/2bf2fffffffbffffffabfefb77f7ffeffffc9ff9fdfffefe8ffbfc0ff4ffffffff3ffafe0ff1ff6ff0",
  "fc0ff4fc4ff8fc2ff1fcg12/cffffdffffff8ff8fd4ff4fcf5ffffc9f9fff7f7ffcff3fffff5ffffffff63",
  "f3ff41ffff41f1ff49f1ffcff9ff75g11/9f9ffcdffff4ff1ffc9ffff67f7g20/89fafc0ff4fcffffff2ff",
  "2fefff1ffffffff2fffff6ffafeg12/1df0fcddfffd2ff2fe89f9ff4df4fcfffffffffefef7f6feaff2fa3",
  "ff7fbffffff2ff2faabfbff23fefa2bf2feeffafag12/2bf2feffffff2ff2faffffff67f6fe4dfffcfffff",
  "ffffefec9fafcg12/67f3feffffff51f3fd49f2fc5ffbfdg12/cbfefcefffff6fffffc9fafd45f7fcd5fff",
  "c89f9f8f7f6feffffff9ff5f9ffffffa3fffa8ff1fffffffff9f1fdffffffa1f0f8ffffff89f1fccffffbf",
  "fffff8bf8ffcdf4fc65fffcfffffff7f6fefdf7fd6ff6fcffffffe7f6fee5f5ffffffff6df4fc6ffdff65f",
  "4fcffffff6dfffcedfffd6ff4fcg12/effffefffafaf7f6fea3f2faaff6g14/23f7fff3f3ff6ffefe7ffef",
  "ea3f3faffffff2bf2fefffffb3ff3fbfbfafb6ff6fecdfffcabfafafffefe89fff88ffcfaffffffabfafa8",
  "9f9ffcdfcfcffffffcff8f8bbf9f9ffffff89f8fecdfff99ff9f9abfafbg12/89f8f8f7f7ff9ff2fc9ff5f",
  "9ffffffa3f2fad5f5ff91f0f889fffccffff8e5f4fcffffffcffcfcffffff8ff0f88dfaf9fff4fccdfffc9",
  "9faf8f7f6fe91f3f90ffef8ffffff23f2ffffffff91f3fbf9f2fc4ffaf8g12/09fafeffffff4ff2fd8bfaf",
  "94dfefcf5fffc89f8f8f7fefeaffaf80ffcfafffffffffafa55g10/09f8fceff8f831f9f9ffffff09f8fce",
  "fffff0ff8f88dfcf967fefe55fffecbf8f9f7f6fe81f6fc0ff4ffffffff23f2fffbfbff11f1f909f8fc5ff",
  "8f9a9f8f8ffffff4df4fccffff90ff0f889f8f9ffffff67fffe89faf8fff7fe91f2f80ffef8ffffff23f2f",
  "a01f3ffffffff29f6fc4ffaf8b9f3f9ffffff29fffccdfff9fff3f999faf945fefcffffffbffbfbf7f7fea",
  "ffbfa2ff7faffffffaffffa2ffbffaffbfa3ff3ff6ffbfa37f3faffffffeff7feeffffb2ff3faaffbfb6ff",
  "7feffffff89f8f8f7ffff89faf81ffdf9ffffff67fefef3f9ffcdfcfc29f8fc4ffcf821f8f8ffffff09f8f",
  "ccdfff90ff8f88df8f945fcfcf5fffc89faf8f7f6fef1f2ff3ffffaffffff23f2fa33f3ff81f0f889f0fcf",
  "ffaf8g12/09f0fceffffb6ff4fcfbfaff67f6feeffffeddfdfcffffffa3f3f88ff5f8fffffff7f7ffb3f3f",
  "f81f1f889f5fccff9f8f1fff8ffffffabf3fefdfff98ff1f889f9f9c5fdfc"]

/-- Packed bitset 45 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask45 : Nat := sunMask% [
  "fdffffag17/8ffff9ffffffefffffbg11/9dg28/efffff8fffff9ffff9ddffff77ffffebfafffff6ffa3ff",
  "ffaffffbfffffff3f2fb3bffff67f6ff3ff3g20/2bg16/bbfffbf7ffffefffff9ff9fdfffefffffbff8ffc",
  "g11/affbff9ffeffcff9ffdfffff8fdfff9fdg12/eg11/dffdfdcffcfdf5ffffe9f9fffff7g11/5fffffff",
  "f73f3fff1ffff65f9ff69f1fffff9g20/efffffeffdfff9fffff7g22/89faff0ff4fdffffffeffafffff3f",
  "fffffffaffffffffag15/df3ffffffffbffeff99f9ffcff6fdfffffffffeg17/7ffffffff7ff2ffbffbff2",
  "ffeffaffafffffag14/7ff7ffffffffaffeffffffffe7f6ffedfffdg30/eg11/5df7ff5g23/dfffffeffff",
  "fefffffddfffdddf7fdd5fffdddfffdg12/dff7fdffffffeg18/df7g11/effffffffeff7g20/cdfefdf5g1",
  "1/7fffffdfffffff7fffffffff7f6fff5f5fffffffffdf4fffffdfffffcfdfffffffdg13/cg14/eg14/6ff",
  "eff2ffaff6g14/3bf7fffbfffffffefffffefffff3fbffffff2ff3ffffffffbffffbg12/ddfffdbbg10/99",
  "ffffbffffbfffffffbfbfbbbfbffdffdg26/9dfbffffffff9ffdf9bbfbfbg12/abfbg26/effffbfff7ffbf",
  "ffffeg10/bfff7g25/bg12/efffffbbfafff7g10/2ffeffffffff63f2ffffffffb7f3fffbf2fffffafbg12",
  "/2bfbffffffffeffeffffffffeffefffffffff9fcfff7feffbffefffffcg14/75g10/19feg11/dg26/ddfd",
  "fff7feff55ffffcff8ffffffff85f6ff8ff5g26/6dfcfffff8fffff8ffffffff6ff7ffefffff8ffcff9df9",
  "ffffffffe7fffffffafdfff7ff91f2ff0ffefdfffffff3f2ff31f3ffffffff2bf6fffffafdfffbfdffffff",
  "f9g15/d99fbfde5fefdg15/7ffbffbffaff7fbffffffeffffbbffbffaffbfffff7g13/bffffffefffffeff",
  "fffefffffbg17/89f8fdf7ffff89faff9ffdffffffffe7fefff7fdffcdfcffa9f8fffffcfdfff9f9g17/b9",
  "ffdf99df9f9c5fcfdfffffd8ffafdfff6fffff2g14/effaff3ff3ff8fffffcff4fffffff9g12/0fffffeff",
  "ffffffcfdfffbffeff6ffefffffddfdfdffffffa3f3ff8ff5g20/83f1ffabf7fffffff9fffffdffffffabf",
  "3fffffffbcffffd99fdf9c5fdfd"]

/-- Packed bitset 46 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask46 : Nat := sunMask% [
  "g24/effffbffffffefffffbg11/bg41/bffffbfffffff7ffffebfffffff6ffa3ffffeffffbfffffff7f2fb",
  "bbffff67f7ff7ff3g20/6bg16/bbfffbf7ffffefffff9ff9fdfffefffffbffcg14/afffffdffeffcg13/df",
  "ff9fdg12/eg17/cffcfdffffffebfbg29/bfffbffffeffbg11/bg26/effffffbg28/abffff4ff6ffffffff",
  "effafffff3ffffffffbffffffffag15/dfbffffffffbffeff99f9fffff6g38/7fffffbffbff2ffeffbffbf",
  "ffffbg14/7g11/affeg63/df7g45/dfffdfff7fff7fffffdfffdg15/7g29/7g44/ddfffdg13/7g13/7ffff",
  "fffff7f6g17/7g21/dg13/dg32/eff2fffff6g14/bbg19/efffff7ffffffff6ff7ffffffffbffffbg18/bb",
  "g21/bg12/bbfbfffffdg26/bffbg32/eg29/effffbfff7g23/7g153/9fdfffffeffbffffffffeg14/7dg10",
  "/3bg13/dg26/ddfdfffffeffffffffdffaffffffffbffeffdg29/7ffffffffafffffaffffffff7g11/9ffe",
  "ff9ffbffffffffeffffffffeg11/affeffeg14/bffbffffffffbbg13/bg26/bbfbffeffeg17/7g11/7fbff",
  "ffffeffffbffffffaffffffff7g13/bffffffeg11/efffffbg24/7fffffffag17/efff7fdfffdfeg11/cfd",
  "fff9f9g25/dfbf9f5fdfdffffff8ffafffffefffffag20/3ff3ff8ffffffff7g20/2fffffeffffffffcfff",
  "ffbffeff6g20/a3f3ffcff7g20/83fffffbf7fffffff9g24/dffffff9fdf9c5fffd"]

/-- Packed bitset 47 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask47 : Nat := sunMask% [
  "g42/bg47/bg26/bfffff6ffbg10/bfffffff7f2fbfffffff7f6g26/bbg16/bbfffbf7g10/9ff9fdfffffff",
  "ffbffdg14/afffff9fffffcg17/9fdg27/dfddffdfdfdfffff9fdfffff7g20/7ff3ffffffff7ff9fffff7f",
  "ffffdg29/dfffbfffff7g23/dffff5ffffdg33/eg29/efffdfdfffffeg11/eg17/7ffffffff7ffafffffbf",
  "f3ffefffffbfffffeg14/7ff7ffffffffbffefffffffff7f7fffdfffdg43/df7g45/dfffdg12/ddfffdg12",
  "/dffffdg27/7g11/eg11/7g20/ddfefdg13/7fffffdg25/dg17/dfffffcfdfffffffdg13/dg35/2g20/bg2",
  "0/efffff3fbffffff3ff3g26/ddffffbbg10/ddg19/bffbfffffdffdg26/9dfbffffffff9g58/bfff7g23/",
  "7g153/9fffff7feffbffeg20/7g12/bg13/dg29/dffffffffddffffdffcffffffffddfeffdff7g35/dffff",
  "fcffffffff7ff7g15/dfdg17/afdffffff9ffaffdffefdg12/bg12/bfffffffffdfffbfdfffffffbg16/bb",
  "fffdfffefdg15/7g11/7g14/bffbffbffbfffff7g63/7fffffdfag17/efffffdfffdfcfffbfbfffffcfdff",
  "f9f9g21/dfffdfff9f5fdffffffffdffbfffff7g29/bffdffffffff7g20/7g14/dfffffbg32/dg23/9ff9g",
  "13/dg30/bffdf9dffdff"]

/-- Packed bitset 48 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask48 : Nat := sunMask% [
  "fffffebbfffag12/7ffffeffffffbfffffbfffffbbg40/3ffffffbffff77g21/effffffbffffaffffffb7f",
  "ffafffffff7g28/bbg17/bfffbf7g10/9ffffdfffffeffffff9g11/bffffeg17/dg11/cg12/dffffdg11/d",
  "fffffffdfffff9g40/73g29/9g10/7ffffffbffff77g23/dffffdffffdg54/ddffff7ffffffdffff5ffffd",
  "g18/bg10/bg18/3g41/3g12/7ffffddfffcg11/efbg21/efffffffbg15/dg12/dbg10/7ffffff9fffd55ff",
  "fdfdfffdfdfffcg17/dfffffff7fffeg17/dg11/eg31/dfffdg13/7fffffdg35/dg15/dfffffffdfffffdf",
  "ffdg35/effffffbg17/bg28/effffffbg11/7g17/ddfffebbfffaffffff99ffff9g11/bffffa9g35/99fff",
  "fddffff9fffffbbfffbg125/af7fffeg11/afffffff7g11/7g51/bg13/9fffff7ffffbfffff3g17/dg12/9",
  "g34/1g17/ddfffedffffdf7ffffddffff5g34/dfffffdfffffeg25/dfffdg12/9ffff8ffffff9fffff1fff",
  "f9ffffff37fffa9g12/bfffffffffdfffff9g12/dffff9ffffffbbfff95ffffdg17/effffff7ffffefffff",
  "fbffffebfffffbg72/7fffffdg21/eg13/9fffdfffffdfffff8fffffffdfffffffffbfffffffdfff9f5g10",
  "/dffffaf7fffeg23/afffffffbfffff9g22/d9fffffffffbfffffffbffff77g10/dg17/9ffff9g12/bffff",
  "fbg22/8g17/dffffffbffff9dfffff"]

/-- Packed bitset 49 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask49 : Nat := sunMask% [
  "g125/eg11/afffffff7fffafffffff7g28/bg18/bfffbf7g10/9ffffdfffffeffffffdg16/eg29/eg29/df",
  "ffffffdfffff9g40/73g29/bg10/7ffffffbffff77g23/dffffdffffdg60/7ffffffdffff5ffffdg18/bg2",
  "9/3g41/3g12/7fffffdfffcg11/eg23/eg23/dg31/dfffdfdfffdfdfffdfdfffcg17/dg11/eg29/eg31/df",
  "ffdg179/eg18/7g17/ddffffbbfffbg30/bg35/bg11/9g136/af7g23/7g11/7g65/9fffff7g41/bg52/ddf",
  "fffdg11/ddffff5g72/dg16/9ffffcffffff9fffff5ffffdfffffff7fffebg12/bfffffffffdg30/bbffff",
  "7ffffdg17/eg11/eg11/ebfffffbg72/7fffffdg21/eg13/bfffffffffdfffffag25/dfff9f5g15/bf7fff",
  "eg84/77g28/dg17/bfffffbg22/ag24/bffff9dfffff"]

/-- Packed bitset 50 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask50 : Nat := sunMask% [
  "g102/77g21/eg11/efffffff7fffag36/bg18/bfffbg12/9ffffdg12/dg11/bffffeg17/dg41/dfffffffd",
  "fffffbg71/bg17/bfffff7g23/dffffdffffdg67/dfffffffffdg90/bg12/7ffffddfffcg11/eg23/eg23/",
  "dg13/bg17/9fffdddfffdfdfffdfdfffcg17/dg73/dfffdg443/af7fffeg11/efffffff7g63/bg30/7g17/",
  "dg12/9g34/bg17/dfffffdffffdffffffdfffff5g76/dg131/effffff7ffffeffffffbffffebg186/7fffe",
  "g23/eg13/dg46/77g28/dg17/bg46/dffffffbfffffdfffff"]

/-- Packed bitset 51 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask51 : Nat := sunMask% [
  "ad8f8fafbfaf9d8ff9afbfabadaf89cdcffd8f9f89af8f898d8f999ddf8d9daf8fefcfedfd8f8d8d8f99ff",
  "ffff8d8f898d8ff98dafa92f0245cf9f8f0f8fff0f14212f00011f1a0f2f100f2f04014f6f5d0f10158f00",
  "014f4f552f80f52f2f230f0ff18f88f90f08112f22212fb227bffbaf2fff33ff3a232f3a232f3a6f3ff333",
  "6ff6676f7f3bfffa272fb2a32f32233ff2a33ff2f36f3f2fffffff2f3a336f7667e2232feabbefeaefaf62",
  "232ff223ff72ff2ff2332febafef6f3f3f6f332f62232f67676f6f232fffffff762f6fefffef622bbf6323",
  "2f2ff20ffefcff1fff3f88f8af20f0ff00fa0f2ff2ffa1ff0f02ff1f08f40f22ff2ff3f80f10f00ff2f22f",
  "0fff8f89f8ff00f85f04f22ff3fa37eabaaf22af23fffffffa2a2332ae23223a2b232a23222f3b2a3a273b",
  "3b37232a23ffffff766e67262f23ebaaabffffffaaaaabfc1a0ff99e8ffc9f4fffffffff130fff1a0ff813",
  "fff91f0ff81f1ffa32fffa120ffff64ff8f20ff8920ffc3f1ffbbaaff89ffffaf22f6fe6f7fddffdf6eff7",
  "46ccff77f7f744fef5ccdffd7ff6f744ffffccf4f554d4f5ffffffccdcff44c4f74ceff5ffffff46cdf5cc",
  "defd20fa0788f88f22ff3700f12320f08302fb0310f20321f00300ff1b08f00702ff038bf88b44ff4700f0",
  "2314ff23adf88f00f91700f223a222f7ffffff66eff72f2ffb222ff3ffffffbabafb2322f3ffffff2a32f7",
  "6666ff23f2f33b3bf366f6f7262ff3bbbbfb226af3a2faf3b1931dbbbfbf91df1f91b139b3b33bb3bb3b91",
  "9139b9b9f9d5df7dffffffb1951993ff19f5d55d9f919995df99ffffffb3bb3b9f93f9e44f458c988d808f",
  "81900021bf1111c4ce458410f1a11005800f19a81085ffffffc30485808801880001951f1189c8c9900811",
  "ffffff20424588b88d0c8f0f111131280001005e09011001ff1511111f19f91085080f010308010f0f01ff",
  "ffff440f0189a889ffffff400221ffffff88dcfd088f09280039f80029280a09ffffff290009ffffff0812",
  "0dffffff3b1f190f00892af23f1c0f19c98fcbcc5c5d090229g108/23a22fabbaafffbf2f23232f23f22f2",
  "72b6f73333f23722f232f3f2bf2fff7666f23222f2f222fffffff272f2fabaaaf3b6a3f6766ffffffff8d9",
  "8adffffff8c88a9a60029840a2d8c1069e5c46d840f39fd113d85222fdf313b8cff298c88b98f0f2f8d98a",
  "b8408398cf229bf13f5ffffffcf8f51af0071afafd9ff1b518f1251ff80518f8ff9df54558f00718f1151c",
  "ff6558f00598f8ff9ffffff8f0851ff8bf9ffcecfafd88f8f8f8f0f802f2f880f0f8a4fffffff2f804f0f8",
  "f1fffffff4f902f8f800f0fa88f0fc04f4fff2f8fc88f2faaff2fa22f24f22d88f8ad22ffff00f0f12ff02",
  "f10fa21g12/02ff3988f02580f229ffffff44ff6522f22304ff2189f8adf0f93100ff21"]

/-- Packed bitset 52 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask52 : Nat := sunMask% [
  "ad8f8fafbfaf9d8ff9afbfabadaf89cdcffd8f9f89af8f898d8f999d9f8d9daf8fcfcfedfd8f898d8f99ff",
  "ffff8d8f898d8ff98dafa92f02058f9f8f0f8fff0f10212f00011f1a0f0f100f2f00014f6f5d0f10150f00",
  "014f4f550f00f12f2f230f0ff18f88f90f08110f22212f3227bffbaf2fbf33ff32232f32232f3a2f3ff333",
  "6ff6672f3f3bfff2272f32232f32233ff2233ff2f32f3f2fffffff2f3a336f766762232feabbafeaafaf62",
  "232ff223ff72ff2ff2332febafaf6f3f3f6f332f62232f67676f6f232fffffff762f2fefffef622b3f6323",
  "2f2ff20fdcfcff1fff3f88f8af20f0ff00fa0f2ff2ff21ff0f00ff1f08f00f22ff2ff3f00f10f00ff2f22f",
  "0fff0f89f8ff00f81f00f22ff3fa37aabaaf22af23fffffff22a23322a23223a23232a23222f3b2a3a2733",
  "3b33232a23ffffff766e67262f23abaaabffffffaaaaabf8120ff99a8ff89f0fffffffff130fff1a0ff813",
  "fff91f0ff81f1ff832fff8120ffff64ff8f20ff8120ffc3f1ffbbaaff89ffff8f22f6fc6f7fddffdf6eff7",
  "44c4ff77f7f744fef5ccdffd77f6f744ffff4cf4f554d4f5ffffffccdcff44c4f744eff5ffffff44cdf5cc",
  "defd20f20788f88f22ff3300f12320f00300fb0310f20321f00300ff1b08f00700ff038bf88b44ff4700f0",
  "2314ff2389f88b00f91300f2232222f7ffffff66eff72f2ff3222ff3ffffffbabafb2322f3ffffff2a32f7",
  "6666f723f2f33333f366f6f7262ff3bbbbfb222af322f2f3b1931dbbbfbf919f1f91b139b3b33bb3bb3b91",
  "9139b1b1f9d5df7dffffff91911993ff19f5d55d9f9119959f19ffffffb3bb3b9f93f9e44f4588988d808f",
  "01900021bf1111c44e458010f1a11001800f19881005ffffff830001800001800001951f11898889900811",
  "ffffff20020588988d008f0f111131200001001a01011001ff1111111f19f91005000f010300010f0f01ff",
  "ffff040f0189a889ffffff000221ffffff8898fd088f09080039f80029080a09ffffff290009ffffff0812",
  "0dffffff1b1f190f00092af23f1c0f19898f8b4c5c5d090229g108/23222fabbaafffbf2f23232f23f22f2",
  "32b2f33333f23322f232f3f2b32fff7666f23222f2f222fffffff272f2fabaaaf332a3f6766ffffffff8d9",
  "8adffffff8c88a9a40029840a29841029e5446d840f39fd113d85222f9f313b84ff298c88b98f0f2f8d98a",
  "b84083984f229bf13f5ffffff8f8f518f0071afafd9ff1b518f1251ff00518f8ff9df54558f00718f1151c",
  "ff6558f00518f8ff9ffffff8f0851ff8bf9ffcecf8f988f8f8f8f0f802f2f800f0f8a0fffffff2f800f0f8",
  "f1fffffff0f902f0f800f0fa00f0f800f0fff2f8f888f2faaff2fa22f20f22588f8ad22ffff00f0f12ff02",
  "f10fa21g12/00ff3908f02500f221ffffff44ff6522f22304ff2189f8a9f0f93100ff21"]

/-- Packed bitset 53 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask53 : Nat := sunMask% [
  "ffffffffbg11/bfffedffffffcfffafbg10/ddfff9ffffdffffffffdg27/ed8ffd9dfffdg108/2ff3f7g18",
  "/6f7efffffaffbffffffff6f7g18/bf3bfffff3f73ff2ff6g17/ef77ffeffffffebg16/eag10/ebfffffbf",
  "ffefbfffeg19/bg10/effffefffffeeafffffffff2ff2g14/bffag11/eg14/b7ffff0cf5fffffffff7f9ff",
  "f6f1fffff2ff2ffffffffcffcffcg11/bfffeg17/e2affffbfffbfffff773bffaf2ffffefff7g19/eeeff7",
  "efff7efaaffffffffaeabg29/7fffffffffdfffffdffffffdg30/efffdfffffffeg11/7g23/eg14/cffffd",
  "7ff6f7g11/5g18/4fc7fffffff7ffffffcffffdcfdffdfffbfffdfcg11/3f7fcf0fffffffffcfffffff8ff",
  "f5fffffff5f7g13/cfffffff1fffcfff7fdfffffef9fff4fff7g18/7fbffffeg10/bfbfffefag12/3f7fff",
  "fffbffbffffbfff66f7fffefff7bfbbfffefbffffffffbffbg16/bbffbfbbffffbbfffddffffdf9fffddg2",
  "2/dddffbfd9ffbg13/bbffffffffeffff7bdfbffffffffbffaf7bff3fffffeffadfffffff3ffadfffffdf3",
  "f7fffffff7fffffdfffffdf2ffbdffffadfffffdfaffffffff6ffeffbffaffffffff3f73ff2f62ffff7fff",
  "ffdffdff55fdfffffffff1ffffffff9f79fdff6ffdffffff6fffff8fe8fdffffffef63g11/effffffff3ff",
  "bfffffafffffbg20/bg11/bffffffffbff7ffag154/bfffbffaffffefffffffffeffaffbfbfffaffbfffff",
  "fffbfbbffffafffffffffag13/eaffefefffffffffbdfcffffffffbffag11/affaeffffe5f4fdf5g19/9ff",
  "fdfffdacf8ffffffffaff9ffeefcfdfffffffff7f7g12/bffaffag16/dfff1f7ffffffdff5f5ffffff9ffd",
  "fdfff7f5afffff8ffffdffffffeff8fdfffffdfffefffff8ffffffffbff2ffafb8g14/6ffaffef9g15/9f9",
  "bffffb9ffaff2ffffffff8fd8ffffffffafb3ff7ff6ffbffaffffffff3ff3ff2ff2fffffeg20/aff3g20/a",
  "7f2ff2fffffaffaffffffffafffff"]

/-- Packed bitset 54 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask54 : Nat := sunMask% [
  "ffffffffbg11/bfffedffffffcg16/ddfffbg13/dg27/edffffbg113/bff7f7g27/bg32/bfbbfffff3f7g2",
  "6/77ffeg53/eg41/eg11/2ff2g14/bffag11/eg14/b7ffff8dfdg15/7fbffffffff2ffffffffdffcffcg14",
  "3/7g15/dg41/dg19/7g23/eg20/7ff6g13/5g36/dfffffeffffffffbfffffeg11/3f7fdf0g29/5f7g13/dg",
  "29/7g46/efag14/7ffffffbg23/bfbg15/bffbg20/bfbbffffbbg15/ddg22/dg10/bg23/effff7bffbffff",
  "ffffbffaf7fffffffffeg14/bdfffffdf3f7g24/bdffffbffffffdfeg11/efffffeg10/77ffff77g17/7g1",
  "1/5g11/dfdfffffdg15/dg10/6g12/effffffff7ffffffffeg220/efffffffffefffffbfbfffbg11/bfbg1",
  "5/bg13/efffffeg12/effffffffbffbg11/bffffffffe7f4fdf5g23/dfffdg12/bff9ffeffcg11/7f7g18/",
  "ag20/1f7ffffffdg14/dfdfff7f5ffffff8g11/eg20/bg11/6ffeffeg14/6ffaffffbg15/bfbbfffffbg14",
  "/9ffbffffffffaffbfffff6fffffaffffffff3ff3ff7ff2fffffeg23/3g26/2fffffbffbffffffffafffff"]

/-- Packed bitset 55 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask55 : Nat := sunMask% [
  "g20/bfffedffffffcfffffbg15/bg13/dg28/dffff9dfffdg108/aff3f7g18/ef7efffffag13/7g18/bfbb",
  "fffff3f7bfffffeg19/77ffefffffffbg17/ag11/bfffffbfffefbfffeg43/ag27/bffag11/eg14/bfffff",
  "8dg19/bffffffffaffffffffdffdffcg11/bg22/2affffbfffffffff773bffef6ffffffff7g20/eg11/bff",
  "fffffffafabg29/7g15/dg61/7g23/eg14/cg22/7g18/6feg15/dfffffcfdffdfffffffffeg11/bfffdf0g",
  "21/5fffffff5f7g13/dg25/bg28/bg17/bfffffbg14/7ffffffbfffffffbfffe7g10/bfbg15/bffbg20/bf",
  "bbffffbbfffddffffdfdffffdg22/dffffbfdfffbg14/bffffffffeffff7bdfbffffffffbffaf7ffffffff",
  "feffedfffffff7ffbdfffffdf7f7g24/bfffffbffffffffag17/eg10/7fffff6eg10/dg18/dg11/dfdffef",
  "fdg15/dg10/6g12/effffffff7ffffffffeg50/7g157/bg11/eg15/bfbfffag11/bfbfffffbfffffffffbg",
  "13/efffefeg21/bffbg11/bffeffffff5fdfdf5g23/dfffdadg13/dfffffdg11/7f7g12/bffaffbg20/1g1",
  "1/5ffffffff9ffffdfff7f5afffffag14/8fffffffdfffefffff8g11/6ffeffcg14/7ffbffeg17/bffbfff",
  "fffffag14/dffffffffaff3fffff6g14/3ff3ff3ff2g26/aff7g20/a7ffffafffffbg11/afffff"]

/-- Packed bitset 56 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask56 : Nat := sunMask% [
  "ffffffffbg11/bfffeg11/efbg15/bg43/bfffbg113/affbg20/effeg17/7g20/bffbfffff7f7ffffffeg1",
  "7/eg53/efffffeg35/eg17/affag14/bffag32/ag20/7fffff2ffbffffffffeg40/eeg16/bbffaf2ffffff",
  "ff7g20/eeffffffffefaeg41/7g53/eg47/eg14/eg22/7g18/efe7fffffff7g12/effffffffbg17/bfffff",
  "7g29/7f7g29/7fffffffffbg28/bg17/bfffffbg14/7ffffffbg11/e7fffffffff7bfbg18/bg41/bg32/bf",
  "ffffbg14/bffffffffeffff7bffbffffffffbffaf7g12/eg20/7f7fffffff7g16/bfffffaffffffffbg14/",
  "bffaffffffffbf73ffeff6g17/7g11/3ffffffffbf7bg20/affeffffffffeffbg11/effffffffbffbg32/b",
  "g11/bg169/bffffffeg17/bffffbfffaffbffffffffbfbbg14/ag14/bffefefffffffffbffeffffffffbff",
  "ag14/effffff7f7fff7g28/affaffffffffeg62/3g11/7f7ffffffbffffffff7f7ffffffag14/bg11/efff",
  "ffaffffffffbff2g23/bffefbg15/bfbbffffffffaff2ffffffffaffeffffffffafbffffffeffbffafffff",
  "fffbff3ffeff6g26/aff7g20/a7f2ffafffffaffeffffffffafffff"]

/-- Packed bitset 57 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask57 : Nat := sunMask% [
  "g24/eg24/ddfffdg13/dg27/edg118/eff7f7g39/7g29/7f7ffffffeg23/effffffeg17/eg28/eg41/eeg1",
  "0/6ff6g17/eg32/cdfdg15/efffffff6ff6g11/cffcg33/eeeg14/777fffff7ffffffff7g19/eeefffeg49",
  "/7g15/dffffffdg30/efffdg43/eg20/7ff7g13/5g18/efe7fffffff7ffffffdfffffeg12/dfcg17/6g29/",
  "5f7g13/dfffffff5fffffff7g75/7f7g18/e6fffffefff7fffffffeg53/dfdfffddg22/dffffffddg26/ef",
  "fff7g15/ef7fff7g21/dfffffdf7f7g25/dg79/dg19/dg17/dg21/eg290/eg13/efffeg14/eg11/eg21/7f",
  "5fff5g43/dffeefcg11/7f7g39/5g11/5f7g15/7f7ffffffcg11/effcg11/efffffeg11/6ffeg17/7fffff",
  "ffdg17/dfffffffffeff6ffffffffdg11/efffff7ff6fffffeg11/7ff7ff6g26/eff7g20/e7f6ff6g23/"]

/-- Packed bitset 58 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask58 : Nat := sunMask% [
  "ffffffffbfffdddffdffbfbbedaff9cdcffdcf9g15/9dff9ffdaf9fffdg21/8f8fb9ff9ff98dafb9g108/2",
  "ff23fbffbbfffff7fff3afb2f3eff7ffeff7ffffb7ff7ff6f7f7ffffa3fffbefb3ff33f7ff6ffbffaffefb",
  "fbg13/ef77ffffebbfebbbg10/bfbffbag10/bbffffbbfffefbfbfefffbffbfbffffffffefeg15/effffff",
  "bbbbffffbbg13/5fff7faffabf29f4ff5fffff6fffffb9ff9fffffff09ff1ffbfffffbf91f5df4dffffa3f",
  "bfffbfaffeffddf9dfaff33ff7fbbfefffff77g11/b2eff77ffff63fffbbbbbbf2f2fbbabfafffffbbg15/",
  "eeffefffffefaebbffffffafabbbfffefffffffffddf7g10/7ffff7fffff7g10/dff7g28/eg15/dfffffff",
  "77fffe6g14/e7fefffff7ffcffffdcddffdg12/cdf6fff5dffdffffffcdfeffe7e7g14/dffffdcddffdfff",
  "ffffdfcdff7ff7ffffbfbf9f6fbfffffff5fffffff19ffffffff9f01ff3ff1ffffffffdffdfffff3ffffff",
  "bfffcbff9f9g20/77ffff6f3ffbfbfffbfffffffbbffbbbbg12/effff6eff33f3fb7f7fff67f6ffbfbffbb",
  "fbffbg12/bff33fbbbfbffddf5ff7ff3fbbb7fbf7fffff5dffdb9b9ffffdf7ffffffff39d19fffffff5dfd",
  "dbf919fbfffbbfffffffbbbbbffffffe7ff7f8dd9bff5dfffb7bb3bffffffcdcfffcd9ffbf3f3bf919f3fe",
  "dfdfffffffff3d5bfcdcdffffffffbfbfbb8fcdfbfbbbbbffffff2f6f7f8fb8dd5fdfdfbf337b2f2eff6f7",
  "fff4f1fffff15df9f1f5bfff0dfff0f593f1979cfcfddg12/8ffcf9ffffffeff37bfffffffddcff5ddfff3",
  "f3f3ff90cff7d4effffffff3d5f9fffffff99feffffffff3b3f3f5f5cdf3ffe3fffbfbfdf9fffddfddf9d0",
  "f3g109/27ef3fffbeffffff7ff7bf3f2ffeff67efff77ffff33fbbf33bf3fabfafff7ef7f3fb33f7ff7fff",
  "fffffafbg10/bfbbfe7e7g12/bfffffffbffbfffff7fbe7ffffeffffbffffffa7ff3bfff73g11/3bffffff",
  "affbbfefffffefffffffffbbffffffbf7bffffffffdfff5daf3a7bbfbffbff7ffdff3ff9ffb9df9fafffff",
  "fc5fff287dbf3979cffeddffffffafbffbffffffdfb9d9ffabf9fffeffaff89g10/23fffffffcffeffffff",
  "ff3ff3ff0g14/83fbff31f4fffdf0ff0ffefffbffffcbffffbffaff33f27fabf89f8bd77ffff27f3fb2ff4",
  "g20/03ffbb89f4bff1fbb9ffffffcffffd23f2bfafffbb8ffcfdf9fdb98dfff9"]

/-- Packed bitset 59 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask59 : Nat := sunMask% [
  "g23/bedfffdffffffeg17/bfffffffefffffdg29/dff99dfff9g108/2ff3g16/7aff6ffeg17/7g20/bffbf",
  "ffff7ffbfffffeg17/ef77ffffffffeg19/eg21/efffffeg19/eg15/eg35/affag14/effffffdg10/8dg13",
  "/9g14/bffffffffeffdffdg11/bffeg18/beeffffffffebfffbffffffaf6ffffffag22/efffefffffefeef",
  "bffffffafebfbg27/7g21/dg55/7g38/dg17/dff7ffffdg17/eg15/dffffddfdffdfffffffffeg11/bfbf9",
  "f6g17/5fffffffffbf0fffbg31/cfffbf9g26/6ffffbfbfffbfffffffbg19/effff6fffbffbffff7fffeg1",
  "1/bg17/bffbg20/bbfffbfffffffddffffdfdffffdg10/bdg15/bfdfffbg12/bfbfbffffffefffff8df9ff",
  "ffffffbffbfbg12/cdfffbf7f7ffb1ffffedfdfffffffff3fdg20/9ffffbfbfbfbffffff7ffffffffeg10/",
  "7fff7ffeg10/dfffffddg11/cffff5fffff7dfdffeg15/dffcg23/effffffff3f7ffffbeeg14/7f7ffffff",
  "fffbbfeffffffffbf7fffff7fff7g25/6g138/eg26/abfaffffefffbffbg14/bg14/bffefeg21/bffbg14/",
  "effffbg11/bg17/bffffffag47/affafbbffffbg11/bfffdffbfeffffffcffff6fffbf7df9g12/ag14/9f9",
  "ffeff9fffefffff8g11/2g20/7fffffeg17/bffbffffffff2g14/cfffffbffaff3fffffag14/2ff3fb2ff4",
  "g20/b3fffbabf6fff3g16/a3ffffafffff8ffcfdf9fdfd8dfff9"]

/-- Packed bitset 60 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask60 : Nat := sunMask% [
  "g24/effff9ffffffeg17/bg46/99dfff9g108/afffffbffbg11/affeffeg13/bffffffeg17/bffbg14/eg1",
  "7/eg11/ebfbg15/bg22/efffffeffffffffbg26/effffffbg28/affag14/effffffdg10/8g26/bffbfffff",
  "bffeffdff9ffaff7g29/effffffff6g11/2fffffaffafffffbg26/effeffffffffag54/dg47/dfffffff7g",
  "29/7g26/ddf7fff7g17/7g16/dfffffddfffdg25/df7fffffffff7fffffff5fffffffffdf4g35/cg32/6ff",
  "ffffbg15/bg15/efffffefffff7ffffffffeff7ffffffffbffffbg12/bfffffbbg17/bfffbg13/dfdg17/d",
  "g14/bffbffbffffbg24/affbg26/effffbfff7ffbbffffeg14/7g20/bffffbg127/dfcffffffff3ffffff9",
  "fcg14/7dg10/99feffffffff3g29/ddffffbg122/eg17/eg26/abfaffffffffbffbg29/bffeg23/bffbfff",
  "ff7fbffffffeffffbffffffeffffbfff7g20/affbffefffffeg35/affafffffffbg11/bfffdff9ffffffff",
  "cfffffcfffff9f9g12/affffbffffffdffbf9fffff9fffffffffag11/2g20/7ff7ff8g17/bg11/2ff3ffef",
  "fffffffcfffffbffaff7ff2g17/27f3ff6ff5g20/03fffbabf7fff5g16/23f3fffffffbcffffdf9fdfd8df",
  "ff9"]

/-- Packed bitset 61 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask61 : Nat := sunMask% [
  "g23/beg11/eg17/bg35/bffffbfffffbeg113/efffffbffbg11/affeffeg20/eg14/effbffbg32/eg42/bf",
  "ffffbffffefffffeg42/bg28/affaffeff6ffffffffeg17/ag26/bffbffffffffefffffbffeg18/7g22/ef",
  "fffffbfbffaffffbfffbg37/bg117/7g29/7ffffffffeg20/7g20/eff7g20/eg131/effffbg13/bfffffbg",
  "19/effb3fbffffffffeff7ffffffffbg60/bfbg32/bffbffbffffbg24/affbfff7ffffb7fbfbg12/efffff",
  "f7f7ffb3g17/7g22/bffffbg12/effffffffaffffffffbffbfbeffeffffffffeg20/bg32/bffeffffffffe",
  "g23/bg35/bbg10/bbg148/effffffffefffffffff7ffffeffeg17/bffffffffabfbffffffffbffbg27/bfb",
  "ffe7g22/bffbfffff7ffffffffeg11/ag22/bffffffaffbg89/efffffffbg12/affffbfffffffffbfbg12/",
  "affag11/2g23/3ffeg29/aff3g11/effffffffefffffeg17/a7f3fbeg23/a3fffbabf7g20/abf3fffffffb",
  "bg11/efffff"]

/-- Packed bitset 62 in the quad geo1r04pos y certificate. -/
noncomputable def certificateQuadGeo1R04PosYMask62 : Nat := sunMask% [
  "ffffffffbg11/bfffeg11/efbg15/bg43/bfffbg113/affbg16/3affeffeg17/7ffeffffffffbffffffffb",
  "ffbg14/eg17/eg53/efffffeg71/affag32/abg25/affbffffffffeg40/eeffffffffebfffbfbbbffaf2ff",
  "bfbfbg22/eeffefffffffaefbg39/7ffff7g48/eg44/effefffff7ffffffffeg41/efe7g20/eg26/bfbfff",
  "7g17/3g11/7g31/bg36/ef3ffbg13/bbffffbbg21/b3fbffff7fffe7f6ffffbffbbfbg18/3g15/7fffffff",
  "7fff7g11/bfbg27/7ffffbff3ffbffffbfffffffbfbfbg12/affbffffffffb7fbfbg12/effffbf3f7ffb3g",
  "17/3g16/bfffffbffffbg12/ef6fffbffaffffffffbf73fbefeeffff7g24/3ffffffffbf7bfbg18/bffefb",
  "ffffffeffbfbfffffffffeffffffffbfbg33/bbg10/bbbg17/bfffffbfffffffffbfbg111/efefffffbeg1",
  "0/bffffffeg15/bfbffbbbfffaffbffffffffbfbbg27/bfbffefeg21/bffbfffffffff7ffffeg12/7g28/a",
  "ffbg67/bffffffbg17/bffffbg12/affffbfffffffffbfbfffffbfffefffffag11/2g23/bffeg17/bffbff",
  "ffffffaff2g11/effffffffafffffefffffabfbffffffffa7f3fbeff7g20/b3fffbabf7g20/a3f3ffeffff",
  "bbg11/affffb"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R04PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R04PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R04PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R04PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R04PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R04PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R04PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R04PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R04PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo1R04PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo1R04PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo1R04PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo1R04PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo1R04PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo1R04PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo1R04PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo1R04PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo1R04PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo1R04PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo1R04PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo1R04PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo1R04PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo1R04PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo1R04PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo1R04PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo1R04PosYMask25
private noncomputable def m25 : Nat := certificateQuadGeo1R04PosYMask26
private noncomputable def m26 : Nat := certificateQuadGeo1R04PosYMask27
private noncomputable def m27 : Nat := certificateQuadGeo1R04PosYMask28
private noncomputable def m28 : Nat := certificateQuadGeo1R04PosYMask29
private noncomputable def m29 : Nat := certificateQuadGeo1R04PosYMask30
private noncomputable def m30 : Nat := certificateQuadGeo1R04PosYMask31
private noncomputable def m31 : Nat := certificateQuadGeo1R04PosYMask32
private noncomputable def m32 : Nat := certificateQuadGeo1R04PosYMask33
private noncomputable def m33 : Nat := certificateQuadGeo1R04PosYMask34
private noncomputable def m34 : Nat := certificateQuadGeo1R04PosYMask35
private noncomputable def m35 : Nat := certificateQuadGeo1R04PosYMask36
private noncomputable def m36 : Nat := certificateQuadGeo1R04PosYMask37
private noncomputable def m37 : Nat := certificateQuadGeo1R04PosYMask38
private noncomputable def m38 : Nat := certificateQuadGeo1R04PosYMask39
private noncomputable def m39 : Nat := certificateQuadGeo1R04PosYMask40
private noncomputable def m40 : Nat := certificateQuadGeo1R04PosYMask41
private noncomputable def m41 : Nat := certificateQuadGeo1R04PosYMask42
private noncomputable def m42 : Nat := certificateQuadGeo1R04PosYMask43
private noncomputable def m43 : Nat := certificateQuadGeo1R04PosYMask44
private noncomputable def m44 : Nat := certificateQuadGeo1R04PosYMask45
private noncomputable def m45 : Nat := certificateQuadGeo1R04PosYMask46
private noncomputable def m46 : Nat := certificateQuadGeo1R04PosYMask47
private noncomputable def m47 : Nat := (sunMask% ["g2160/"])
private noncomputable def m48 : Nat := (sunMask% ["g2160/"])
private noncomputable def m49 : Nat := certificateQuadGeo1R04PosYMask48
private noncomputable def m50 : Nat := certificateQuadGeo1R04PosYMask49
private noncomputable def m51 : Nat := certificateQuadGeo1R04PosYMask50
private noncomputable def m52 : Nat := (sunMask% ["g2160/"])
private noncomputable def m53 : Nat := (sunMask% ["g2160/"])
private noncomputable def m54 : Nat := (sunMask% ["g2160/"])
private noncomputable def m55 : Nat := (sunMask% ["g2160/"])
private noncomputable def m56 : Nat := certificateQuadGeo1R04PosYMask51
private noncomputable def m56c0 : Nat := certificateQuadGeo1R04PosYMask52
private noncomputable def m57 : Nat := certificateQuadGeo1R04PosYMask53
private noncomputable def m58 : Nat := certificateQuadGeo1R04PosYMask54
private noncomputable def m59 : Nat := certificateQuadGeo1R04PosYMask55
private noncomputable def m60 : Nat := certificateQuadGeo1R04PosYMask56
private noncomputable def m61 : Nat := certificateQuadGeo1R04PosYMask57
private noncomputable def m62 : Nat := certificateQuadGeo1R04PosYMask58
private noncomputable def m63 : Nat := certificateQuadGeo1R04PosYMask59
private noncomputable def m64 : Nat := certificateQuadGeo1R04PosYMask60
private noncomputable def m65 : Nat := certificateQuadGeo1R04PosYMask61
private noncomputable def m66 : Nat := certificateQuadGeo1R04PosYMask62
private noncomputable def m67 : Nat := (sunMask% ["g2160/"])
private noncomputable def m68 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [13530, 118837, 24162, 17204, 103370, 25199, 50874, 62534, 46080, 97348, 59544, 154596, 65879,
    78259, 13797, 33742, 101328, 50835, 46399, 144168, 135030, 31267, 141063, 86117, 31056, 55788,
    130741, 46442, 54647, 150181, 46468, 150055, 38921, 67002, 23932, 147812, 55976, 59642, 14497,
    60549, 465, 39286, 85838, 17644, 136902, 168981, 136094, 183326, 56065, 33271, 24330, 13942,
    34507, 49696, 25748, 171861, 51129, 194037, 46449, 19921, 6095, 130824, 18905, 6182, 197021,
    6045, 25204, 55471, 118972, 199042, 148971, 167903, 87251, 159272, 150300, 131029, 164694,
    134406, 14372, 135079, 130999, 6327, 154480, 25615, 39073, 5978, 22594, 22742, 144930, 56105,
    153228, 6175, 25279, 150279, 135047, 56045, 49426, 25226, 136562, 81822, 24381, 162778,
    149965, 114696, 14623, 162945, 111714, 131190, 60901, 32860, 162921, 134420, 8325, 177283,
    72539, 97743, 169018, 164840, 121830, 85651, 7061, 26658, 26673, 56298, 121549, 54118, 104661,
    39884, 194311, 21698, 94829, 187417, 39920, 143669, 92650, 168841, 135254, 7223, 22059, 90645,
    96130, 76792, 103389, 1424, 155517, 125483, 79196, 53148, 86072, 145421, 136020, 119755,
    14704, 119618, 92826, 124960, 47336, 40613, 125069, 72448, 136130, 79345, 149889, 166724,
    104813, 2486, 77038, 68541, 14797, 40284, 35878, 105391, 188273, 111797, 36371, 125994, 82073,
    77340, 18188, 41237, 131765, 26812, 2748, 93090, 30260, 47524, 18226, 71775, 80331, 140428,
    95697, 20948, 98824, 73871, 73059, 137415, 186172, 21683, 169002, 55096, 41629, 40350, 87280,
    174784, 47727, 30142, 39965, 101512, 40086, 87369, 97007, 150504, 102199, 41669, 35924,
    139366, 92716, 118224, 109219, 63464, 68034, 8601, 68060, 53357, 36541, 64018, 73386, 197946,
    180276, 8690, 81710, 109321, 87609, 8137, 99142, 87709, 79512, 51925, 73810, 171187, 64214,
    139422, 56941, 50516, 136841, 87053, 14926, 169078, 144209, 23132, 87789, 68190, 35710, 49752,
    51558, 87358, 105343, 24441, 183132, 213384, 59958, 68892, 8375, 73665, 36423, 87536, 31097,
    9226, 57143, 68575, 148721, 148746, 85787, 206521, 2132, 157535, 17918, 77439, 20930, 20965,
    47969, 9387, 47573, 128165, 101950, 136611, 166698, 181722, 159571, 33316, 61589, 2994, 15978,
    71059, 8220, 93045, 35690, 66293, 55568, 79448, 15900, 102389, 153345, 79585, 181635, 175981,
    53661, 115996, 184478, 217783, 64378, 61601, 9723, 157581, 174424, 171880, 146157, 174946,
    99241, 153993, 31166, 127483, 116194, 202850, 192304, 213461, 215292, 142244, 52009, 123123,
    129632, 193540, 174489, 42656, 151139, 52042, 197304, 69890, 42674, 209122, 136061, 151199,
    215522, 3628, 3664, 217795, 88215, 186622, 204336, 99464, 217812, 202348, 178679, 166855,
    217839, 102703, 211856, 151259, 183936, 217840, 106421, 210655, 204609, 102719, 194506, 67124,
    168436, 211088, 106528, 103578, 88362, 203101, 106598, 10339, 181029, 48357, 83107, 214481,
    88371, 159963, 128687, 88408, 173635, 193601, 22246, 201460, 171771, 205672, 180477, 123285,
    166903, 60979, 114960, 48372, 146530, 207692, 86704, 143873, 184065, 212944, 114414, 179589,
    188670, 91034, 201062, 88613, 125533, 176212, 144389, 10784, 142589, 74240, 116891, 116900,
    178846, 198313, 123444, 43844, 138502, 132925, 189125, 156424, 83493, 146827, 217866, 163760,
    165174, 50113, 88870, 206082, 172588, 109691, 197995, 83590, 104950, 130059, 130376, 161358,
    100006, 107246, 217873, 125693, 179911, 85701, 160418, 74874, 199877, 37232, 197462, 74915]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [62748, 37315, 194721, 183389, 176630, 202434, 165005, 154069, 163947, 176441, 163966, 172721,
    217889, 111008, 37741, 133240, 89212, 164047, 120487, 77689, 165281, 149141, 96033, 188819,
    58790, 181536, 176477, 199385, 185640, 102975, 141400, 164175, 89283, 166265, 170082, 133499,
    217918, 212487, 182511, 159220, 109905, 180743, 205892, 195700, 85431, 84197, 215374, 179424,
    200407, 129203, 123911, 113178, 176537, 205060, 125596, 75725, 144905, 217922, 117545, 50754,
    205949, 136395, 201709, 201724, 180767, 79799, 23872, 12393, 58986, 200838, 200399, 50771,
    59034, 210140, 126679, 211894, 108041, 121977, 129779, 52316, 217950, 38411, 167773, 59324,
    193122, 192943, 144064, 38487, 65525, 117757, 190477, 217963, 210845, 89801, 77762, 133975,
    108418, 157219, 173379, 199542, 78793, 195577, 111378, 89902, 194273, 208210, 65714, 173415,
    202748, 126799, 124084, 207797, 59357, 45676, 108508, 65814, 45835, 59452, 212910, 192085,
    217979, 45937, 168814, 13461, 214866, 13519]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [39, 38717, 19361, 33672, 19396, 60417, 17083, 140030, 31497, 13555, 18686, 110163, 31459,
    30721, 153583, 134158, 59589, 71924, 134219, 187366, 65897, 18724, 110609, 5694, 134245,
    33807, 121749, 50334, 46156, 25511, 121217, 38757, 153156, 33716, 136070, 39000, 134169,
    71989, 55416, 19980, 153185, 144832, 87181, 17306, 19614, 6485, 80676, 46312, 119522, 144923,
    51112, 39592, 49278, 61297, 70913, 14149, 5988, 17543, 54561, 95643, 14035, 130799, 81639,
    51188, 39712, 19867, 90530, 150173, 50962, 7213, 149915, 48069, 35642, 97685, 130839, 62047,
    62403, 61315, 47682, 34726, 5828, 134289, 136005, 52523, 130536, 62159, 98097, 9206, 119925,
    26793, 176871, 55794, 80275, 6078, 1099, 34736, 67785, 49318, 22626, 62962, 97532, 174828,
    191927, 124715, 111645, 141793, 135246, 122862, 47255, 77936, 51202, 51573, 121777, 150352,
    52623, 46694, 91328, 40569, 57052, 140735, 155055, 26493, 159592, 146084, 42139, 158219, 8665,
    41398, 20039, 154627, 158090, 20465, 67596, 61194, 135206, 39936, 40048, 68741, 2416, 102076,
    40516, 20004, 40584, 50581, 46907, 72479, 40993, 35825, 115524, 27026, 102209, 148664, 15740,
    115747, 203768, 78197, 70973, 41818, 35614, 142018, 31123, 41921, 115894, 77468, 98945, 93012,
    36304, 73913, 27332, 159688, 210525, 165475, 69742, 189824, 119262, 177431, 130432, 217998,
    163314, 199151, 183895, 10361, 10417, 203979, 205606, 109569, 212662, 184109, 196532, 184122,
    116984, 123572, 60319, 215984, 167327, 58414, 192365, 83969, 160694, 157952, 44694, 110256,
    194904, 113165, 208164, 145354, 107924, 115174, 202773, 70249, 160824, 218000, 218017, 162433,
    29404, 171516]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [13611, 17100, 52479, 134839, 17149, 76417, 67581, 61105, 61887, 34579, 191056, 25889, 38893,
    80648, 47136, 31522, 55442, 19679, 14402, 29885, 26384, 159460, 120910, 38808, 153726, 59843,
    164675, 79173, 141710, 61888, 67869, 32072, 118865, 114749, 111968, 148759, 92730, 99135,
    186451, 42023, 112112, 2274, 201575, 32328, 216034]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [33663, 5529, 52479, 38825, 5599, 124, 33293, 101471, 14210, 47136, 25889, 130929, 55442, 38893,
    2377, 98184, 64000, 148759, 140847, 59843, 111508, 79173, 144951, 14402, 61253, 15674, 69115,
    111968, 47426, 73344, 112112, 42045, 110520, 87885, 193469, 42340, 195924, 172342, 55249,
    201575, 88641, 32328, 89436, 216034, 157120]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [33663, 50273, 49306, 52479, 76417, 60434, 101471, 39692, 25889, 14402, 2695, 38808, 165627,
    34079, 19679, 6312, 2377, 120910, 64000, 148759, 140847, 76481, 183761, 79173, 144951, 655,
    29885, 189678, 162486, 178542, 51637, 114749, 113886, 68856, 159460, 36104, 154298, 2274,
    184930, 207740, 195924, 201575, 88641, 205189, 32328, 174575, 94376, 207816]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [33663, 17100, 50273, 49306, 134183, 76417, 13570, 68, 60434, 101471, 46164, 2695, 14930, 6312,
    655, 14402, 2377, 120910, 38808, 183761, 55442, 19679, 52915, 78865, 29885, 141710, 61888,
    111679, 189678, 86221, 47814, 162502, 32072, 118865, 114749, 113886, 159460, 41839, 36105,
    20345, 42023, 207740, 174575, 94376, 186502]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 33663, 19396, 60417, 5529, 13555, 52479, 110163, 31497, 38825, 124, 33807, 18724, 187366,
    17727, 65897, 154934, 134783, 38757, 33716, 17319, 153156, 134196, 121217, 21561, 153583,
    55416, 1054, 65905, 54252, 46156, 25237, 81908, 77168, 56189, 6485, 101471, 51085, 76481,
    61143, 153752, 19867, 14210, 33293, 80528, 46344, 14226, 14149, 31724, 17543, 136005, 144951,
    22329, 33417, 19880, 49278, 78150, 80676, 81639, 34427, 5828, 54561, 86624, 149915, 805,
    25889, 61313, 38893, 67785, 134289, 67674, 7213, 178186, 66109, 56561, 69115, 122271, 77959,
    15203, 18162, 96287, 66425, 27484, 119945, 22387, 62039, 130929, 5988, 111508, 1099, 49318,
    79175, 162231, 23978, 61253, 61194, 191927, 14587, 54142, 2377, 47255, 150352, 72691, 31368,
    91328, 40584, 145810, 124513, 166535, 115524, 167963, 169035, 26493, 78424, 15791, 15804,
    64000, 148759, 141180, 2778, 140847, 154627, 80060, 68170, 80283, 95498, 141793, 101686,
    40569, 50581, 76988, 35172, 40670, 121648, 27026, 66062, 128421, 171980, 130600, 57062, 70973,
    90144, 47426, 110853, 57331, 161190, 101591, 158219, 87583, 36207, 69387, 36590, 79574, 42045,
    36304, 32248, 82499, 73638, 53667, 150961, 87885, 159688, 193469, 87897, 207652, 69524, 69742,
    206110, 27666, 189824, 177431, 207740, 130432, 127330, 195924, 174671, 111320, 123161, 169450,
    175527, 205274, 33030, 123259, 57871, 198717, 132504, 145726, 181064, 201575, 58093, 88641,
    83664, 123572, 128966, 199325, 189537, 216327, 192365, 32328, 37819, 145354, 161446, 45001,
    138876, 208950, 70249, 180841, 218000, 207354, 218017, 139850, 190488, 200501, 29669]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [33672, 13913, 134158, 59589, 213, 134219, 153185, 71989, 6503, 31459, 14295, 175511, 19361,
    50334, 101531, 95643, 144832, 90530, 168448, 39000, 167700, 70913, 62808, 87181, 50972, 35642,
    134169, 76670, 59843, 55442, 34726, 34736, 34752, 5963, 187377, 54669, 98184, 146084, 73344,
    26793, 32786, 47136, 55794, 150042, 17399, 47682, 23584, 62962, 14402, 39592, 124715, 40045,
    1375, 68741, 127797, 57000, 80293, 51202, 52623, 62159, 128383, 175754, 174805, 32959, 70791,
    15189, 60723, 173552, 112112, 110520, 217998, 116229, 128548, 172342, 10719, 184109, 33461,
    167323, 94365, 89219, 113165, 208164, 216034, 208971, 164421, 157120]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [13609, 25155, 33672, 134158, 61119, 155345, 68661, 213, 23795, 134217, 90469, 168448, 62808,
    175511, 101531, 5963, 167700, 140697, 62962, 178426, 59843, 17399, 148996, 34676, 128437,
    92395, 140771, 137395, 76670, 62403, 150093, 97553, 47707, 34752, 187377, 150212, 120850,
    40045, 161833, 197132, 68741, 127797, 57000, 80293, 77936, 62159, 128383, 46934, 90958,
    118874, 32497, 35894, 109020, 60723, 73344, 173552, 36294, 110520, 215507, 82747, 172342,
    80928, 155301, 89219, 208164, 216034, 208965, 45181]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [50273, 25155, 49306, 153172, 25418, 68661, 23795, 134217, 167700, 97398, 85623, 30818, 55842,
    140697, 101531, 39692, 34676, 5963, 178426, 50972, 2695, 9257, 97685, 150042, 18828, 197132,
    127797, 178542, 29912, 73184, 131693, 140771, 32786, 62403, 150093, 50927, 134799, 34736,
    5897, 34340, 62956, 154534, 72349, 50459, 71832, 92519, 1375, 49760, 66007, 128437, 77936,
    76918, 46694, 128383, 104673, 118874, 121820, 32497, 98998, 15195, 8389, 36104, 20861, 77412,
    26793, 210503, 118264, 27767, 48328, 172342, 187839, 100606, 160834, 100855]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [38717, 50273, 33672, 49306, 134158, 5694, 30721, 38808, 59589, 140030, 71989, 134219, 6503,
    95643, 144832, 50334, 39000, 87181, 90530, 19361, 68661, 39692, 34726, 34736, 2695, 134169,
    70913, 655, 46694, 178542, 159460, 146084, 26793, 55794, 51188, 5897, 46746, 67706, 124715,
    52623, 62159, 174805, 35825, 104673, 105473, 15195, 131693, 96355, 36104, 119925, 93012,
    36294, 165475, 184930, 217998, 128548, 3783, 10719, 184109, 83969, 89219, 113165, 208164,
    202773]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [33663, 17196, 38717, 50273, 19361, 5529, 52479, 31497, 13744, 49306, 38757, 134169, 60434,
    153172, 154934, 38808, 68661, 65901, 31593, 46156, 54252, 21563, 49246, 33807, 18724, 55774,
    121217, 96614, 49260, 85623, 23795, 165627, 34000, 46566, 25816, 39692, 46312, 19832, 25237,
    6503, 49278, 136005, 144951, 95643, 101471, 19679, 111496, 67794, 141710, 805, 46344, 6485,
    22329, 103715, 14226, 150042, 34427, 34736, 34340, 39324, 81908, 80558, 97439, 54525, 72349,
    80676, 90760, 124200, 97685, 868, 97598, 39750, 18828, 111508, 134799, 5828, 14161, 46746,
    76687, 22501, 72691, 46694, 178542, 2695, 27484, 26793, 54921, 57386, 51792, 40911, 130799,
    18877, 5988, 6312, 162231, 54106, 79239, 14673, 24556, 150352, 128381, 145810, 76988, 20567,
    51619, 22773, 121820, 66062, 29904, 145902, 159460, 203768, 47434, 115680, 140771, 96355,
    102237, 26911, 69322, 98357, 155687, 66576, 57429, 53634, 5897, 46322, 61194, 1628, 154660,
    1634, 14587, 47236, 101686, 158706, 40569, 26362, 46968, 103792, 121648, 15107, 98152, 32497,
    68856, 153935, 15195, 15203, 78197, 8389, 131693, 168555, 36489, 36104, 64000, 73404, 87583,
    186656, 9369, 31148, 31898, 150882, 69066, 47611, 139937, 131601, 36590, 140847, 40941, 82509,
    42559, 127330, 64671, 218041, 146291, 99305, 137879, 163314, 123161, 192222, 169417, 10296,
    93473, 215027, 175527, 205274, 199286, 116548, 174505, 181064, 201575, 211080, 207882, 139497,
    88641, 74492, 167176, 201242, 146903, 50100, 205006, 185349, 178231, 212283, 187839, 128966,
    160448, 176305, 21336, 37776, 204020, 135512, 218058, 218066, 124575, 100606, 37979, 45001,
    90874, 133681, 202773, 59116, 218017, 100855, 29357, 212872, 180919, 105135, 200703, 199609,
    181296, 214441, 186384]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [39, 13555, 60417, 19396, 140030, 110163, 5694, 187366, 134158, 134196, 30721, 33716, 59589,
    153156, 144832, 22610, 46164, 49318, 17285, 33932, 25889, 81639, 34726, 34079, 144923, 47682,
    17543, 39000, 55416, 76481, 50334, 134289, 29885, 39592, 7213, 39936, 145982, 52623, 35825,
    115524, 27026, 119925, 70913, 1099, 80528, 19867, 96256, 47255, 189678, 77936, 147912, 40993,
    51637, 96287, 163011, 158219, 93012, 73913, 56963, 189824, 99265, 128548, 191228, 203979,
    132504, 184109, 189551, 216327, 96679, 192365, 121942, 161446, 70249]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [39, 13555, 60417, 19396, 110163, 187366, 134196, 33716, 17940, 17727, 25418, 153156, 38825,
    31607, 144923, 78104, 55842, 31724, 90565, 55416, 76481, 17285, 33932, 78150, 81639, 77168,
    153752, 69115, 134289, 17543, 30818, 19867, 7213, 32844, 76918, 20156, 115524, 167963, 27026,
    40329, 122271, 86624, 66425, 148767, 42045, 80060, 80283, 56024, 25889, 130929, 38893, 1099,
    80528, 154534, 7512, 49760, 56561, 98588, 40224, 118874, 171980, 103421, 20628, 130600,
    150388, 78424, 161190, 158219, 79574, 154627, 32248, 80374, 206110, 195924, 99253, 27767,
    93458, 142383, 57871, 203979, 132504, 58093, 189537, 216327, 212089, 32328, 70249]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [21520, 140030, 25418, 46160, 33954, 19469, 55416, 76439, 212, 18789, 78104, 76481, 17285,
    17940, 101403, 55907, 55712, 153184, 5756, 39140, 55842, 171058, 81775, 71924, 61297, 39417,
    79162, 90565, 103897, 78150, 46484, 18941, 153592, 70817, 33977, 17573, 39705, 29885, 22670,
    139934, 46546, 98588, 76918, 33932, 25889, 130804, 164673, 34079, 79148, 140057, 32609, 78424,
    63957, 66425, 36140, 35593, 112095, 96921, 22381, 82354, 73654, 56024, 6747, 17389, 97543,
    38893, 54047, 134289, 34759, 80528, 155037, 154534, 7512, 177297, 118150, 96256, 2399, 49760,
    178439, 131307, 97935, 50411, 47320, 86546, 135129, 26220, 190536, 27366, 35825, 171980,
    103421, 73184, 142012, 175599, 73355, 41299, 158062, 41541, 56963, 80374, 198182, 191228,
    106563, 93458, 132504, 93541, 79665, 28575, 202168, 203577, 187843, 218095, 110985, 172785,
    133617, 84242, 70249, 122080, 139041, 53172, 203826, 118042]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [39, 13555, 140030, 5694, 134158, 33954, 134196, 30721, 212, 18789, 59589, 71924, 17285, 22610,
    55675, 46164, 144832, 33716, 46214, 55842, 55416, 33932, 153184, 55712, 61297, 52834, 33977,
    90565, 23978, 27026, 148509, 103897, 18941, 29885, 39592, 52623, 40224, 102117, 35825, 142012,
    82354, 34759, 155037, 79148, 54710, 96256, 189678, 131307, 215219, 47320, 86546, 20156,
    135129, 190536, 103949, 7422, 40993, 215539, 2510, 115524, 137096, 51637, 67054, 103421,
    24594, 136040, 66469, 93012, 87748, 56967, 80374, 174671, 99265, 198182, 128548, 125140,
    218098, 123271, 203979, 21187, 202068, 93541, 112875, 218095, 4816, 133617, 122080, 30617,
    195055, 119139, 62491, 53180, 118042]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [39, 38717, 19361, 33672, 50273, 140030, 13555, 71961, 62778, 13744, 134245, 71924, 153172,
    134158, 121749, 134169, 49246, 65901, 5694, 30721, 68, 67581, 46164, 59589, 33716, 134196,
    46156, 33807, 17513, 153726, 55675, 130782, 71989, 60434, 141525, 46214, 158353, 38808,
    165627, 39251, 72049, 55868, 61297, 39000, 87181, 19614, 55712, 25736, 655, 141710, 46312,
    136005, 144832, 51067, 29885, 39692, 80676, 144951, 95643, 33977, 175553, 39592, 81497, 92326,
    34726, 34079, 19679, 14035, 52915, 97685, 14930, 70913, 52834, 1099, 59869, 34736, 6778,
    39324, 25237, 23978, 119925, 47682, 72349, 124617, 1510, 26405, 27026, 68813, 153951, 26793,
    3165, 82316, 68131, 205547, 48069, 40915, 130799, 61315, 6078, 34759, 46746, 6312, 154660,
    7213, 26124, 135246, 122862, 40048, 2377, 47255, 97933, 52623, 46694, 40573, 57052, 86221,
    98097, 155055, 102117, 215539, 2510, 35825, 178540, 14774, 188900, 51637, 49832, 15195, 98704,
    53531, 175611, 63651, 99135, 73599, 104731, 35642, 66597, 40941, 36304, 20465, 82354, 53634,
    17970, 62047, 39750, 111504, 67785, 5897, 46322, 61194, 124715, 141793, 135206, 118150, 96256,
    92552, 189678, 63180, 7559, 77936, 15053, 131299, 56434, 158704, 92463, 2416, 86546, 46879,
    62159, 50563, 190536, 40224, 40993, 178161, 46968, 118865, 59751, 148664, 105473, 68856,
    153935, 159460, 140285, 203768, 78197, 63898, 70973, 81546, 41818, 120910, 36104, 35614,
    90967, 91229, 150820, 47931, 54987, 41398, 154409, 93012, 154627, 73913, 24813, 155867, 60174,
    56963, 82509, 9921, 189824, 99229, 71150, 130432, 209088, 99265, 217998, 128548, 137879,
    177521, 146360, 190994, 197083, 106362, 125140, 93453, 218098, 10417, 205555, 203979, 201034,
    73939, 184109, 136676, 151729, 172486, 102812, 4607, 60319, 199325, 215984, 205189, 196988,
    96679, 174575, 163999, 138716, 94376, 37898, 190305, 157971, 124575, 113165, 145354, 115174,
    5427, 202773, 173300, 120672, 195055, 78730, 119139, 129848, 78777, 76233, 62491, 153044,
    53180, 118042, 183396, 89991]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [33663, 17100, 17083, 134183, 31254, 110163, 13570, 38757, 18724, 49306, 121217, 183761, 150015,
    19396, 31497, 154617, 50334, 150173, 31459, 61859, 80275, 19867, 76417, 51188, 49318, 51112,
    54525, 61888, 150352, 105722, 15475, 55794, 130839, 134289, 39936, 121777, 91328, 47814,
    162502, 22773, 115747, 41839, 96287, 2695, 42139, 149915, 8665, 98945, 20035, 87748, 189569,
    27332, 104078, 177431, 207740, 83664, 123572, 107924, 70249, 29404]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [33663, 52479, 134183, 110163, 187366, 38757, 18724, 54252, 49306, 121217, 154934, 22610, 6485,
    101471, 31497, 31459, 81639, 20489, 150173, 50334, 68661, 19867, 72691, 805, 51188, 134289,
    162231, 62574, 150352, 158219, 55794, 80275, 5828, 17543, 49318, 54525, 61888, 39936, 47746,
    166535, 22773, 66062, 147844, 120080, 96287, 2695, 149915, 87583, 57386, 8665, 40911, 104708,
    184930, 207740, 163314, 37415, 107926, 161446, 70249, 218017, 29404]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [33663, 212, 13570, 33884, 134183, 68661, 54252, 154934, 49306, 101471, 22610, 33954, 805,
    155037, 533, 38757, 121217, 96614, 6485, 19867, 79148, 868, 90565, 76683, 72691, 22773,
    142012, 105722, 15475, 85623, 49318, 18007, 54521, 61888, 54710, 40460, 14673, 56393, 124200,
    103949, 120080, 41839, 2695, 136040, 40911, 87748, 189569, 161242, 73072, 24847, 184930,
    146291, 21187, 93541, 207882, 107223, 218095, 75291, 182605, 94553, 30617, 218019, 143466]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [17100, 17083, 134183, 31254, 110163, 13580, 54252, 19396, 53191, 150015, 32515, 76417, 50334,
    154617, 22610, 31459, 61859, 25511, 68526, 155037, 533, 150173, 200004, 51142, 15475, 96614,
    80275, 868, 5996, 26090, 23542, 25851, 49318, 15524, 51112, 90565, 61888, 72691, 20581,
    105722, 130839, 18007, 39936, 2361, 40460, 21754, 51202, 80251, 24556, 47814, 26460, 22357,
    115747, 41839, 8665, 64130, 27235, 40911, 87748, 161242, 170843, 27332, 24847, 104078, 218127,
    114995, 194904, 182605, 207630, 70249, 52320, 65395]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [33663, 55406, 25395, 23795, 25418, 17224, 38780, 81775, 54252, 49260, 55416, 33742, 76481,
    134783, 78104, 5756, 17727, 154934, 65881, 38825, 19516, 134736, 110163, 76653, 62794, 46406,
    31607, 33237, 65909, 150277, 33843, 120834, 199042, 105174, 25816, 167918, 97685, 5828, 55471,
    101551, 80528, 60549, 195211, 55842, 195228, 46344, 120821, 81908, 17573, 90760, 141191,
    38893, 34507, 150055, 39075, 50937, 130824, 87279, 25656, 17609, 46566, 56189, 62956, 80163,
    54525, 149287, 19484, 49278, 61315, 39835, 101471, 56065, 61352, 194039, 76841, 134799, 79032,
    22329, 154480, 97506, 39692, 14226, 34427, 67596, 90469, 127915, 85088, 46614, 139920, 67794,
    113840, 111508, 6461, 80214, 60479, 24330, 153592, 25588, 5897, 150095, 54104, 56024, 18877,
    78150, 130804, 31724, 188913, 101686, 26137, 2377, 49760, 111724, 131190, 51292, 87392, 26553,
    92463, 177266, 80765, 25889, 50459, 61194, 40369, 7512, 39884, 143669, 135254, 128259, 40499,
    210971, 24556, 8318, 8321, 95529, 76918, 128383, 26362, 154364, 136154, 7452, 118874, 77024,
    98152, 178198, 35876, 102197, 32497, 29912, 72818, 200943, 47434, 78424, 77412, 122957, 36207,
    51792, 141180, 67280, 71752, 186656, 171187, 150654, 101950, 98435, 57292, 53634, 55088,
    41629, 96774, 95671, 161833, 128433, 15053, 78273, 98588, 129543, 8301, 79196, 98039, 20156,
    72440, 30179, 145810, 125069, 20567, 137292, 26460, 40284, 171980, 144474, 169052, 54892,
    15261, 90144, 140771, 110853, 36458, 36121, 66425, 26793, 15835, 158201, 148767, 90663, 20948,
    195425, 166136, 31898, 18304, 30391, 67328, 115736, 57234, 24777, 36590, 73059, 137415, 42045,
    66576, 98508, 51524, 35650, 80374, 82499, 49628, 49523, 20097, 143638, 164705, 161818, 86072,
    97741, 76988, 40215, 85031, 51329, 7466, 115241, 68856, 51351, 213384, 47840, 161858, 82073,
    77340, 67970, 118162, 168862, 73695, 40743, 47483, 36078, 128146, 36511, 157515, 164770,
    57386, 161203, 41299, 9387, 57429, 103448, 93045, 20496, 120936, 62436, 81988, 56790, 163120,
    112241, 79439, 135165, 150613, 77387, 9199, 27471, 141876, 67098, 54410, 36033, 41793, 18188,
    31148, 158062, 127442, 2994, 42278, 61601, 9723, 9729, 157586, 82747, 203005, 208499, 64414,
    110688, 22208, 151026, 215638, 214257, 163259, 69629, 209856, 3404, 110380, 135394, 27643,
    159849, 186231, 95916, 114889, 125003, 174946, 197258, 194396, 110919, 191788, 9974, 204301,
    189895, 128243, 202850, 55153, 193506, 217491, 172096, 175723, 205683, 198201, 146291, 116250,
    99307, 27767, 111320, 181957, 42660, 123161, 218140, 197308, 204547, 202352, 99528, 102703,
    106421, 57773, 27940, 212437, 197334, 183341, 106528, 175834, 216939, 192222, 57823, 169450,
    10296, 93458, 132453, 136278, 175527, 205274, 3800, 27968, 121281, 201460, 142383, 218154,
    205672, 171292, 181056, 151364, 203156, 192605, 36710, 57977, 180501, 115349, 43427, 61681,
    60651, 93592, 180150, 127528, 193702, 191039, 127553, 4173, 184111, 125533, 179622, 162815,
    132686, 88641, 33461, 134634, 132714, 83422, 4335, 165563, 10900, 128862, 10924, 190150,
    91474, 50084, 117086, 209988, 218174, 208755, 185349, 141383, 178231, 83590, 91064, 83636,
    123580, 128966, 74838, 123622, 117171, 58367, 160450, 155301, 37315, 196112, 201627, 11716,
    213989, 212089, 143051, 32358, 190247, 172776, 164053, 118523, 124546, 16509, 156751, 165289,
    100256, 12029, 117271, 135516, 173020, 84183, 176934, 176975, 52281, 113172, 176537]
private theorem eq22c0 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [140902, 45001, 218176, 90874, 174288, 84315, 133681, 81102, 187982, 58986, 207557, 60816,
    45181, 12489, 114512, 21426, 167539, 210293, 12525, 70249, 140591, 160805, 197813, 160834,
    120587, 204060, 70271, 212769, 180841, 143257, 181179, 89637, 133869, 52316, 120680, 67165,
    65395, 110571, 126765, 166077, 128059, 19323, 100855, 117687, 84656, 207816, 78728, 200280,
    139830, 65525, 139850, 117747, 178084, 108508, 182880, 105135, 208265, 200703, 100981, 103228,
    197662, 108569, 139155, 218195, 139171, 49063, 195494, 209477, 60412, 209490, 76396, 79083,
    108812, 216861, 168814, 13463, 207700, 211632, 202246]
private theorem eq22c450 : m22c0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [39, 5529, 25155, 60417, 31497, 52479, 19396, 154596, 71877, 118837, 153156, 33716, 24162,
    121217, 124, 103370, 138, 55788, 30770, 97348, 65897, 141061, 18724, 134217, 46080, 33837,
    140697, 153731, 21561, 6087, 185978, 168981, 180220, 213, 1054, 54561, 30818, 167700, 162173,
    54206, 77168, 187377, 450, 5963, 5978, 25237, 130999, 159272, 150181, 67002, 67674, 61143,
    77883, 21653, 25633, 23588, 23932, 49318, 71536, 130741, 54647, 33293, 17399, 164673, 56045,
    134289, 39032, 79125, 22742, 111557, 143622, 131029, 50972, 805, 134406, 25850, 62962, 6485,
    72355, 25279, 33417, 78118, 33271, 50927, 38921, 14497, 81871, 56147, 178426, 19880, 71832,
    47727, 1375, 7223, 177283, 167963, 121549, 69115, 35894, 80013, 125994, 68903, 53357, 136107,
    80060, 3296, 46156, 34717, 63098, 130929, 5856, 34676, 79175, 87280, 95498, 94829, 14587,
    162778, 59653, 103535, 127797, 67741, 125483, 57309, 134420, 131153, 47336, 40613, 121633,
    72448, 90958, 119071, 22773, 7061, 24456, 98678, 68541, 121648, 15127, 66062, 56298, 15203,
    183132, 86624, 130600, 70969, 27484, 163072, 140847, 73913, 175971, 2318, 35711, 46442, 80283,
    81822, 49696, 136005, 61253, 92519, 187417, 141793, 178186, 66007, 66109, 56561, 96130,
    108921, 32850, 162921, 150352, 72717, 40569, 50581, 136130, 72429, 72591, 128421, 67875,
    35924, 20281, 111797, 119813, 92716, 66293, 109238, 87536, 63464, 41758, 105672, 35445, 77360,
    27425, 59806, 27198, 173552, 55572, 148721, 119945, 87583, 53418, 69387, 79574, 40911, 87043,
    154627, 183512, 90614, 96579, 71059, 53667, 42297, 87897, 69524, 204190, 210331, 132065,
    112409, 216306, 57715, 130432, 127330, 88085, 209106, 48328, 123259, 166903, 132504, 145726,
    95022, 144765, 142444, 43410, 172412, 91034, 127851, 74155, 130059, 160353, 209552, 196093,
    197462, 213587, 216327, 209574, 204481, 37741, 196253, 218058, 37915, 143136, 177027, 37985,
    117545, 45008, 113244, 208950, 12450, 65066, 198425, 214377, 201771, 218218, 218229, 143491,
    218243, 157349, 32455, 76379, 182918, 192085, 29669]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [45984, 13530, 13555, 13546, 33807, 187366, 155345, 61119, 134196, 33406, 62808, 153752, 175511,
    86117, 71945, 68661, 39286, 14149, 147812, 6182, 23978, 186172, 68170, 17319, 153583, 81178,
    101531, 6045, 55794, 62403, 46468, 34752, 5911, 144951, 92395, 73253, 15791, 59843, 47707,
    150212, 137122, 92650, 60901, 31368, 119618, 166724, 24441, 137395, 174105, 36280, 110520,
    73638, 207652, 60979, 172342, 209921, 156538, 189537, 136393]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [45984, 144125, 13553, 13546, 31459, 111242, 155345, 33931, 49306, 33406, 76439, 22417, 17285,
    17940, 55656, 61119, 92138, 81178, 101531, 34752, 964, 53132, 71945, 33914, 76670, 34639,
    18828, 34054, 81785, 131693, 15791, 62039, 59843, 14149, 5911, 150212, 90537, 141786, 59727,
    96981, 119618, 17673, 137137, 15674, 122271, 59973, 35392, 135877, 2635, 153345, 36280, 73638,
    207652, 196038, 172342, 215972, 53935, 189537, 135549, 133763, 76025]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [45984, 144125, 30710, 13553, 21520, 111242, 49306, 13546, 5598, 17963, 80626, 71516, 17285,
    76439, 17940, 96614, 92138, 55656, 34054, 85623, 153172, 13844, 71945, 81178, 68661, 53132,
    125896, 131693, 20062, 6045, 21981, 18007, 55907, 137122, 101565, 92650, 179469, 22059, 8978,
    32844, 178542, 63201, 121820, 155485, 15674, 73253, 186172, 181376, 209921, 215972, 189537,
    129242, 187921]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [13555, 13530, 49306, 33807, 50835, 17940, 96614, 153172, 17963, 101531, 18828, 153752, 17285,
    76439, 68661, 147812, 34054, 81178, 14149, 39286, 55907, 6182, 186172, 17319, 6045, 47707,
    144951, 81785, 167903, 56105, 166724, 24441, 27026, 121820, 122271, 73665, 131693, 2695,
    68060, 85623, 71945, 13942, 46468, 34340, 148996, 120850, 92650, 63154, 90645, 32844, 119618,
    169018, 178542, 115524, 105391, 20628, 63957, 36104, 41237, 32786, 181722, 36280, 33316,
    217281, 177419, 48344, 60979, 172342, 189537, 176548, 187921, 136395, 218261, 76025, 108825]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [45984, 39, 144125, 5529, 21520, 30710, 13553, 13546, 49175, 22417, 31497, 154596, 111242,
    52479, 24162, 46059, 18724, 49306, 5598, 71945, 77859, 17285, 80626, 141061, 153731, 76439,
    13844, 180220, 6293, 103370, 71877, 71516, 124, 21561, 49288, 82, 153156, 34054, 92138, 55656,
    17940, 187377, 131071, 22742, 183467, 78118, 14248, 19880, 21981, 134289, 79175, 81871, 90537,
    33417, 60013, 805, 20062, 34639, 80283, 130929, 134856, 5911, 1054, 34676, 25277, 1375,
    179469, 125896, 150434, 77215, 57309, 169035, 15127, 201365, 15674, 122271, 119813, 70969,
    131693, 71614, 38863, 34717, 33271, 51010, 38921, 34340, 153259, 25226, 5963, 136005, 145789,
    137122, 103535, 92650, 66007, 8978, 86178, 108921, 125483, 162921, 131153, 150352, 114091,
    96826, 90958, 90078, 104672, 72631, 155485, 72852, 86624, 53160, 73253, 110365, 77073, 35392,
    112016, 41758, 105672, 27433, 60036, 2635, 73721, 51407, 123006, 167970, 24642, 27171, 79574,
    140847, 73913, 123064, 151000, 161890, 216306, 57715, 196038, 217506, 36758, 142444, 43410,
    209921, 215972, 127849, 196093, 74995, 129242, 84260, 198425, 29574, 59462, 162714]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [17100, 19396, 33931, 155345, 121217, 65897, 21611, 14497, 39712, 33406, 153172, 79098, 34752,
    60417, 19575, 139286, 61119, 59843, 23932, 67674, 137020, 54575, 25633, 56147, 97710, 32844,
    40613, 68905, 27107, 137395, 175971, 207652, 207897, 197462, 213587, 189537]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [19396, 55688, 33931, 155345, 121217, 55701, 46259, 21611, 49217, 33406, 141652, 17741, 60453,
    60417, 79098, 59676, 1134, 137020, 14497, 17753, 19681, 72574, 24609, 139978, 19575, 61119,
    54649, 59843, 33528, 964, 23932, 67674, 47170, 60483, 54575, 34279, 78142, 97710, 98179,
    128420, 155536, 68905, 127012, 137395, 207897, 197462, 209576, 213600, 108070]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [55688, 33931, 155345, 141652, 85623, 153172, 79098, 60459, 32617, 49217, 76546, 17741, 46259,
    68661, 59676, 1134, 24520, 54575, 181605, 155454, 19681, 139978, 72011, 54649, 59843, 17389,
    33528, 145341, 47170, 60483, 18007, 17753, 189683, 34279, 78142, 15025, 22059, 111754, 135129,
    72574, 72728, 72747, 128420, 115649, 137137, 127012, 27403, 158768, 144259, 209576]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [19396, 155345, 121217, 97348, 162173, 85623, 14497, 49217, 153172, 141652, 17741, 59676, 72448,
    98179, 146057, 60417, 61119, 68661, 46442, 54647, 145341, 35014, 23932, 67674, 47170, 60483,
    18007, 34279, 78142, 22059, 32844, 178542, 63040, 137137, 15203, 137603, 168394, 177372,
    197462, 209576, 37390, 187921, 107971, 108070]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [45984, 13596, 17196, 144125, 5529, 21520, 33683, 17369, 5598, 153156, 17285, 46059, 49217,
    111242, 76439, 71877, 13844, 153172, 25503, 60860, 21561, 85623, 5669, 77922, 141652, 80626,
    71945, 92138, 55656, 141061, 97348, 17599, 49306, 187379, 5731, 71516, 21653, 6293, 131071,
    124, 130782, 78163, 181605, 77859, 34054, 189683, 17940, 38863, 76546, 144959, 113784, 165799,
    150334, 81871, 90046, 39032, 115480, 17753, 196632, 34279, 171058, 32617, 144087, 33528,
    52892, 25850, 153259, 14161, 17480, 25279, 76687, 68661, 46442, 20062, 68699, 5856, 35014,
    25226, 54071, 77883, 30792, 32844, 77215, 50411, 18265, 6045, 80283, 81822, 50927, 47170,
    60483, 15512, 155037, 18007, 78142, 1375, 14622, 63340, 67741, 22059, 8978, 79239, 86178,
    178448, 39986, 108921, 7676, 1446, 96323, 35732, 90129, 124610, 15107, 122271, 41721, 178136,
    137343, 146023, 34717, 130929, 51010, 145341, 29896, 38921, 23588, 59676, 34340, 1040, 17741,
    79133, 136005, 145789, 92772, 111644, 92598, 130536, 47727, 137122, 15025, 56575, 177248,
    67846, 24543, 143710, 92145, 131155, 150352, 131369, 135129, 108995, 125020, 56668, 77992,
    104672, 72574, 72747, 63040, 66062, 41654, 69113, 161848, 20281, 131693, 71614, 115680,
    109246, 35391, 110365, 129821, 148056, 27403, 27137, 105672, 27433, 60036, 123006, 131728,
    115722, 51943, 30095, 64183, 41514, 105583, 124283, 102430, 136619, 24727, 19028, 101977,
    111869, 96103, 158768, 79574, 162301, 35711, 24847, 188221, 69493, 218276, 218303, 146153,
    218309, 87912, 158977, 168591, 106220, 151478, 212256, 124851, 205822, 191588, 91240, 119114,
    204423, 115404, 209576, 37390, 207544, 103047, 171909, 129246, 37954, 84260, 104421, 215410,
    207794, 157268, 139150, 218326, 173820, 175492, 157349, 134067, 128084, 212297]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [30710, 49175, 22417, 13553, 13546, 19396, 31497, 60434, 14497, 162173, 52479, 180210, 38757,
    29851, 98622, 805, 34639, 46322, 187276, 19880, 139978, 18724, 63098, 34676, 33417, 90078,
    72631, 63201, 137603, 73721, 51407, 15412, 70898, 140847, 151000, 36754, 43410, 215972,
    205800, 196093, 165192, 75811]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [13531, 30710, 49175, 22417, 13553, 31497, 13546, 55688, 13657, 29733, 29851, 97498, 103370,
    22080, 19880, 52479, 101210, 22560, 34639, 1288, 166441, 18724, 805, 78118, 49650, 63098,
    134856, 49369, 34676, 56368, 125896, 49567, 111754, 90078, 72591, 72631, 8386, 146057, 73253,
    15412, 180128, 139978, 174424, 151000, 43410, 198629, 196093, 165192, 217251, 211481, 173775,
    75811, 60396, 29574]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [13531, 30710, 49175, 22417, 55688, 60434, 13657, 18789, 153184, 121239, 29733, 29851, 22080,
    101210, 25948, 97498, 52479, 121217, 22560, 34639, 1288, 6122, 19880, 98622, 166441, 56741,
    86847, 19814, 150042, 34676, 60678, 19644, 46746, 33977, 150125, 87006, 63162, 125387, 56585,
    56368, 170721, 49567, 47768, 111754, 24396, 90078, 77290, 98698, 147947, 8431, 15412, 24810,
    139978, 198629, 202621, 165192, 217251, 60396, 202279]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [13531, 31497, 60434, 13657, 17257, 33932, 22304, 13797, 46080, 38757, 101210, 153184, 22560,
    134404, 92079, 1288, 70819, 55907, 98642, 166602, 121217, 29733, 51169, 46322, 33977, 150125,
    805, 49650, 864, 150042, 134856, 34676, 60678, 39140, 81721, 46746, 63272, 63162, 56585,
    56368, 98622, 47768, 111754, 24396, 51656, 7094, 137603, 20301, 15412, 73573, 150696, 140847,
    24810, 87897, 150998, 83245, 74601, 202621, 123864, 165192, 218345]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [5529, 21520, 17196, 60417, 31497, 19396, 71877, 154596, 17285, 60434, 153172, 19469, 49306,
    212, 76439, 50874, 18724, 96614, 31593, 97348, 85623, 21563, 17940, 141063, 46080, 13797,
    17963, 56045, 46484, 1054, 180210, 34736, 68661, 39140, 80558, 164673, 47170, 55907, 52892,
    134406, 162173, 90565, 38757, 121217, 50927, 92079, 805, 46442, 6045, 147812, 34054, 77883,
    14345, 6485, 51085, 31928, 134289, 35014, 14497, 46746, 111496, 72349, 34484, 144951, 171058,
    19681, 51129, 76687, 61253, 124181, 67846, 144087, 150042, 130929, 46449, 50377, 34340,
    155037, 25279, 56147, 87280, 47727, 63162, 90645, 32844, 40615, 124610, 66062, 141600, 53404,
    105697, 35515, 27484, 140809, 96295, 79448, 35690, 33271, 38921, 136562, 18007, 154534, 49696,
    136005, 20093, 187417, 14587, 92650, 14623, 177248, 67741, 22059, 7676, 1446, 125483, 92826,
    166720, 178542, 67663, 63201, 121648, 121820, 20281, 66293, 137603, 131693, 115680, 87536,
    105672, 59806, 124271, 36541, 102260, 148721, 163072, 98824, 40911, 140847, 115849, 186172,
    71063, 3296, 81822, 17389, 25204, 49752, 96888, 2399, 101512, 79239, 150352, 72691, 46694,
    124960, 108995, 78288, 96818, 129950, 98678, 32774, 15107, 35844, 56298, 111797, 150388,
    92716, 109246, 162065, 27403, 2530, 158379, 27433, 24642, 131736, 31099, 57331, 15804, 63957,
    73355, 53497, 41263, 2748, 55568, 73404, 87583, 186685, 20965, 102430, 24727, 155687, 114716,
    111869, 131601, 96921, 87043, 174424, 217281, 87897, 146157, 166162, 142134, 218309, 175765,
    97132, 168591, 177419, 99253, 203101, 106648, 126471, 166903, 132504, 151348, 154742, 176166,
    172412, 202092, 185145, 216591, 112673, 127849, 165729, 201575, 207882, 79665, 185206, 146903,
    88870, 109691, 74601, 142749, 154816, 218355, 213587, 215760, 115394, 37390, 37741, 75348,
    58738, 218058, 123864, 200458, 12430, 210140, 197053, 214377, 76025, 201771, 70345, 218371,
    218019, 197676, 175492, 129491]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [39, 13555, 25155, 52479, 33807, 103370, 124, 33716, 111220, 59544, 38808, 77922, 49246, 153731,
    55788, 65897, 50835, 187377, 67002, 23932, 134217, 101328, 150181, 23588, 130741, 17543,
    22742, 134169, 153156, 33837, 54047, 67674, 61143, 54561, 21653, 167700, 167903, 130999,
    159272, 178426, 197021, 56105, 32609, 69115, 73665, 46156, 90054, 54647, 34676, 143622, 71832,
    1375, 57309, 169035, 98998, 8389, 41237, 24162, 868, 13942, 46468, 25633, 25237, 62962, 81871,
    30792, 131029, 33417, 92519, 197132, 178186, 66109, 56561, 150441, 162921, 72717, 47336,
    164840, 24441, 86624, 203768, 70969, 109219, 35445, 111829, 175599, 27198, 26812, 135169,
    153345, 181722, 79574, 154627, 32248, 33316, 69524, 132065, 216306, 216886, 209106, 129632,
    123259, 57871, 180477, 60979, 145726, 126530, 119114, 209552, 197462, 218387, 123911, 176548,
    136395, 12450, 143491, 108825]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [45984, 39, 144125, 5598, 33683, 52479, 33716, 13844, 77922, 71945, 92138, 153731, 101496,
    25503, 80626, 130741, 55656, 6087, 187377, 22742, 147861, 124, 153156, 134217, 65897, 72198,
    71516, 29885, 24162, 60860, 5978, 79133, 21653, 34279, 20062, 150181, 59676, 23932, 67674,
    39032, 54561, 17480, 30792, 19880, 98179, 69113, 119813, 41713, 73665, 60013, 38863, 145341,
    5856, 34676, 131071, 81871, 59727, 1375, 101565, 15025, 8978, 108921, 92145, 125020, 104672,
    169035, 15127, 63040, 7845, 201365, 41654, 86624, 60036, 73721, 79574, 32248, 106210, 216306,
    43410, 192124, 215972, 119114, 209552, 196093, 197462, 209576, 123911, 129242, 12450, 65066,
    198425, 157349, 29669]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [13531, 144125, 13596, 5598, 124, 33683, 17369, 25503, 153184, 29785, 38808, 22304, 111220,
    29733, 49246, 55656, 71945, 71924, 101496, 51055, 71536, 33932, 50833, 187379, 17480, 80626,
    5731, 20062, 50438, 140057, 153156, 60678, 72198, 79148, 29885, 50415, 23588, 25850, 144193,
    55812, 33977, 34279, 30792, 32609, 78142, 15025, 86178, 77215, 56668, 104672, 169035, 63040,
    32796, 18265, 98357, 68773, 868, 1056, 54047, 5856, 59676, 104661, 92519, 92598, 63272, 63340,
    8978, 39986, 108921, 1500, 125020, 72448, 85651, 66282, 77846, 201365, 155485, 41654, 69113,
    27198, 57158, 135169, 41514, 15412, 19028, 96103, 79574, 188221, 69493, 123064, 119299,
    190944, 198182, 128549, 178589, 88663, 11247, 83749, 11660, 204481, 110416, 218387, 193111,
    44880, 16628, 129242, 121517, 100945]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [50273, 13596, 5598, 17369, 55788, 52479, 33683, 111220, 71924, 49246, 101328, 77922, 59544,
    38808, 153731, 50835, 5978, 134169, 101403, 101488, 72198, 51055, 17480, 46156, 65897, 90054,
    70817, 79162, 153184, 167903, 130999, 197021, 60860, 67633, 108959, 167700, 19832, 31817,
    19679, 79148, 29885, 140057, 50411, 110321, 153156, 150181, 80678, 46468, 54047, 59676, 55812,
    33977, 81871, 30792, 131029, 56105, 32609, 150441, 56652, 56668, 7845, 111829, 165380, 73721,
    26812, 98357, 32248, 56963, 68773, 130799, 868, 131071, 134265, 33417, 66109, 178439, 140258,
    92145, 47336, 27366, 72448, 164840, 85651, 77846, 63040, 98998, 69113, 78410, 203768, 7975,
    73301, 175599, 135169, 181722, 158768, 33316, 61589, 21683, 53723, 198182, 129646, 174489,
    71326, 77551, 126530, 158347, 205006, 11247, 197462, 172785, 110416, 136395, 100945]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [13531, 33655, 17196, 13596, 21520, 5529, 81775, 33683, 5598, 111220, 153156, 212, 60434, 50872,
    33932, 19469, 13797, 13657, 17369, 55416, 85621, 17285, 21561, 78104, 121217, 111242, 153184,
    97348, 5756, 51055, 22140, 17599, 101403, 17480, 14023, 150277, 72023, 166030, 33977, 17573,
    105174, 25818, 52802, 86583, 134785, 134404, 34736, 46484, 34438, 34452, 50377, 1056, 31817,
    6485, 25982, 60479, 14161, 864, 70913, 77883, 39140, 34264, 29885, 140057, 25960, 76687,
    46442, 130804, 31928, 34484, 26082, 101551, 67596, 59676, 47170, 39656, 51129, 49270, 14248,
    164673, 158026, 154484, 171058, 150042, 32609, 6045, 81721, 46746, 79148, 150125, 159273,
    97532, 68773, 72198, 154534, 56024, 113854, 17389, 67794, 155037, 72304, 7557, 7570, 79239,
    21754, 131307, 168912, 92145, 97741, 124610, 1510, 26354, 72448, 56668, 92404, 85651, 41263,
    134525, 69098, 15494, 98508, 115849, 1040, 60678, 124181, 1318, 1628, 92598, 130536, 20510,
    145848, 105267, 122803, 162778, 148356, 47727, 2399, 47266, 63162, 15025, 92552, 49806, 67846,
    8978, 178448, 90547, 22901, 26274, 50411, 98622, 47768, 129543, 1772, 130147, 79259, 176656,
    80317, 136020, 119755, 27366, 125020, 78288, 129950, 98152, 14796, 63040, 98179, 102197,
    163005, 71614, 8433, 73355, 131745, 162285, 53404, 105697, 57158, 54921, 96295, 66469, 8049,
    24727, 27286, 79545, 166602, 2225, 87485, 54445, 169078, 82499, 22381, 24847, 55096, 24143,
    54498, 47244, 63272, 177248, 128433, 67741, 143638, 7676, 24396, 76949, 46968, 77846, 35844,
    153935, 77290, 81988, 169052, 82145, 73184, 20281, 78392, 159500, 155529, 56741, 115680,
    140771, 109246, 128146, 2050, 8585, 158418, 57172, 73807, 73871, 15412, 101977, 98931, 158768,
    47649, 96921, 181020, 41574, 68190, 31984, 177297, 149965, 86072, 124960, 81953, 63201,
    145629, 153937, 125034, 140389, 55568, 73404, 26521, 14869, 60088, 158062, 127442, 131597,
    111861, 153614, 68593, 162301, 209824, 60912, 207719, 215618, 137634, 218276, 165473, 64652,
    69746, 71121, 128243, 119299, 99253, 71463, 88122, 198182, 123149, 111320, 202756, 112478,
    48299, 203105, 136278, 48357, 83117, 184775, 88397, 88408, 22246, 43220, 106648, 201460,
    205672, 159983, 83144, 196946, 93541, 64986, 166927, 71326, 10468, 184497, 181064, 215694,
    114987, 191475, 36710, 109571, 208021, 83190, 218400, 127259, 43660, 79665, 185206, 104918,
    28575, 132967, 201242, 167215, 11247, 136758, 50149, 74601, 123572, 213365, 112908, 218095,
    44124, 142749, 110412, 218427, 212050, 83749, 151969, 192766, 201627, 156610, 120440, 11911,
    37741, 172736, 94343, 172785, 110416, 172814, 193111, 75348, 75367, 16539, 123864, 152334,
    85611, 212487, 94489, 58855, 177909, 179428, 213129, 84260, 5427, 138925, 173227, 59244,
    133869, 127678, 81167, 152665, 52736, 126757, 218371, 218019, 121680, 194161, 152715, 119139,
    202748, 199559, 185904, 178084, 214820, 101024, 201905, 198520, 134734, 84904, 45864, 54476,
    153044, 195377, 203826, 199689, 13404, 13426, 59458, 212297, 211636, 173827]
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 2, -1) (1, 0, 1) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [50273, 49306, 76481, 71924, 23795, 19516, 38757, 54252, 5669, 134736, 153172, 49260, 31593,
    96614, 17963, 141063, 167903, 55842, 22304, 68661, 55907, 49246, 17940, 33237, 18789, 62629,
    52892, 46344, 19832, 51169, 90565, 38810, 65881, 35014, 14345, 101471, 19679, 92079, 111496,
    56147, 149287, 56045, 15512, 17988, 144190, 24213, 17970, 25204, 826, 54047, 46322, 22329,
    97506, 139934, 54106, 122957, 97685, 78150, 97598, 39750, 34340, 147812, 62956, 46546, 141710,
    56105, 98588, 76918, 66576, 103897, 56963, 23132, 73654, 39692, 111508, 38893, 34759, 50937,
    18007, 122884, 112145, 91686, 92419, 14673, 24556, 46891, 150352, 72691, 135129, 49581,
    144379, 145810, 56490, 20567, 121820, 35876, 171980, 7094, 29912, 168532, 78410, 47434, 78424,
    175599, 157515, 98256, 36541, 35515, 66425, 102260, 115881, 87583, 165435, 124763, 131471,
    140847, 9439, 40941, 30420, 80374, 35690, 6747, 18877, 34654, 5897, 104661, 51558, 92650,
    49760, 128259, 22059, 32844, 167939, 8321, 26197, 40530, 46694, 1500, 72432, 76988, 178542,
    85031, 187454, 115632, 7466, 32497, 23673, 144474, 145902, 200142, 137603, 131693, 118224,
    36458, 8006, 41793, 36493, 63957, 42148, 26793, 148721, 79448, 67280, 186656, 69066, 73826,
    102430, 69348, 82587, 180139, 30391, 115736, 40911, 87043, 68156, 35650, 15982, 53634, 93045,
    204301, 102620, 27767, 178589, 88362, 10296, 106563, 215027, 57882, 202068, 184022, 73957,
    135428, 48426, 83365, 88641, 139535, 132712, 167161, 74492, 88870, 205006, 177699, 176289,
    189144, 54351, 218438, 218458, 81344, 86350, 11537, 110985, 118523, 37828, 135512, 75536,
    164242, 18572, 16628, 16641, 195702, 171909, 133681, 200458, 70345, 100785, 19323, 189484,
    65525, 139850, 197676, 168272, 193009, 153101, 111201, 121202]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [31497, 17727, 110153, 25418, 33742, 134169, 46080, 59544, 154934, 46566, 101328, 17204, 76439,
    70817, 55812, 134265, 80678, 51010, 51085, 65901, 14226, 134289, 39075, 90760, 197021, 29852,
    130799, 61297, 46449, 18941, 130999, 131029, 22670, 27484, 26812, 55712, 33271, 153592, 56189,
    130824, 165799, 24203, 25279, 30792, 125807, 90645, 7316, 97007, 92826, 190538, 125069, 56652,
    40211, 164840, 137292, 40284, 166112, 51792, 131270, 181722, 25889, 13942, 97543, 25615,
    19921, 46468, 38921, 55471, 80528, 49696, 136005, 90522, 61253, 40353, 7512, 114021, 14587,
    118150, 131190, 47336, 136130, 24441, 66062, 98998, 142012, 36142, 2748, 41299, 26911, 137378,
    18304, 61589, 186172, 82523, 82112, 174946, 202850, 53723, 99307, 52009, 10045, 174489,
    192222, 93473, 142527, 10824, 130073, 218058, 176934, 124382, 5396, 218465, 136377, 217950,
    38411, 31019, 79083]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [144125, 31497, 110163, 22560, 110153, 25503, 17727, 46080, 29733, 38825, 46566, 25418, 49217,
    76439, 71877, 55812, 34054, 134783, 70819, 71822, 80626, 154934, 14226, 90760, 171081, 50438,
    80671, 150095, 145341, 39075, 85088, 34279, 78142, 98642, 20060, 51010, 31724, 1118, 153259,
    153592, 56189, 165799, 30792, 90645, 131190, 125069, 134369, 137292, 169035, 40284, 18188,
    158201, 126081, 90663, 101950, 101657, 80275, 49650, 25850, 5856, 18941, 130824, 80229,
    125807, 7512, 33309, 86178, 81255, 104672, 66062, 201365, 155485, 69113, 90144, 87536, 9207,
    103995, 186721, 148767, 51792, 71752, 41299, 18265, 131579, 19028, 18304, 8887, 150696, 57234,
    57292, 24810, 174946, 177419, 202850, 128549, 161932, 99307, 42660, 187699, 165905, 130073,
    37130, 204423, 167335, 204481, 31198, 215052, 176934, 129246, 176548, 212838, 38411, 121517,
    218493, 143516, 173820]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat := [5501]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [5501]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [45984, 144125, 49260, 110163, 38825, 19516, 17257, 65881, 22560, 49306, 5669, 17727, 141061,
    77859, 76439, 134783, 153172, 22304, 29733, 134736, 126844, 25418, 130782, 46406, 76481, 6293,
    49217, 34054, 25503, 90760, 103635, 181605, 61055, 171081, 30792, 34279, 87006, 50438, 70819,
    24207, 17753, 56147, 17940, 51169, 85088, 46674, 80229, 78142, 68699, 34340, 153259, 54071,
    23610, 97506, 139934, 54104, 68661, 20060, 19814, 49650, 150095, 24330, 31777, 25204, 29896,
    52892, 35014, 1134, 170721, 24543, 92419, 143710, 40992, 51656, 171980, 200943, 131693, 78424,
    8431, 91728, 20728, 18304, 85261, 183815, 24810, 86245, 80374, 35694, 39692, 97685, 80283,
    51010, 145341, 31724, 5856, 1118, 153592, 15512, 62956, 50937, 80528, 18007, 148443, 49523,
    128259, 56585, 56368, 86178, 49567, 77215, 98588, 167939, 111754, 8301, 46891, 98039, 174406,
    131369, 135129, 40225, 134369, 15107, 66062, 7094, 69113, 85226, 144960, 147947, 77340, 72921,
    67970, 35391, 20301, 118162, 110365, 36458, 115722, 49900, 30078, 64183, 41514, 103425,
    124283, 102430, 73573, 180139, 30391, 115736, 8887, 150696, 57234, 193428, 79574, 40911,
    66576, 57292, 90614, 137688, 188221, 64412, 69493, 187699, 157716, 135428, 83245, 192667,
    202621, 37130, 204423, 11537, 114465, 159191, 159220, 176934, 141409, 171909, 129246, 176548,
    133681, 81102, 200240, 200458, 141493, 173820, 170519, 218345, 113708]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [38757, 101210, 17224, 110153, 46566, 92079, 38780, 17963, 55907, 49246, 38810, 154934, 25226,
    145754, 96614, 14226, 14345, 140847, 55656, 5731, 165799, 137603, 47434, 118224, 17970, 60483,
    1288, 17741, 39075, 130824, 60549, 22329, 63340, 77198, 24556, 35732, 104672, 32497, 90144,
    186690, 118775, 30095, 30420, 56963, 189144, 75536, 119033]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [49175, 38724, 22417, 30710, 52479, 124, 54252, 101210, 13844, 17224, 29851, 5731, 22080, 55656,
    60483, 125660, 104672, 122271, 90694, 90839, 121239, 141652, 33528, 22040, 39075, 130824,
    60549, 6122, 131141, 63340, 9478, 108921, 35732, 8318, 32497, 36376, 73253, 47434, 118775,
    110853, 30095, 42045, 35650, 60396]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [5501]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [5501]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [5501]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 20 m54 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [5501]
private theorem eq55 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, 4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [19361, 50273, 54252, 50872, 33742, 85621, 17285, 101328, 46160, 153172, 38810, 96614, 46385,
    71961, 68526, 31593, 31275, 22097, 154934, 212, 33954, 13913, 65901, 86117, 55712, 144087,
    90054, 5756, 71924, 130741, 153184, 54647, 17970, 134285, 38893, 46468, 5897, 155037, 18007,
    25615, 134404, 56045, 34759, 67633, 26090, 55868, 150224, 175553, 51067, 31837, 14192, 6312,
    19778, 111496, 29885, 68773, 18828, 17988, 52834, 18941, 65905, 49490, 171058, 164694, 46546,
    141710, 25982, 46653, 79148, 21584, 166423, 183467, 97543, 22462, 72349, 39512, 56105, 76683,
    97598, 19921, 38965, 46322, 39172, 135079, 95643, 19832, 61297, 80678, 13942, 119522, 39242,
    25736, 14345, 33977, 17573, 25816, 6555, 55471, 25856, 165634, 34079, 447, 39324, 6604, 22670,
    70817, 22585, 111443, 55498, 39160, 149842, 39705, 197021, 868, 70913, 50937, 21754, 19058,
    92145, 26205, 135129, 124200, 47814, 14587, 47266, 92552, 103389, 2416, 24556, 130147, 215219,
    86546, 96993, 128381, 50563, 32043, 47336, 76949, 1510, 56652, 40211, 2510, 24441, 115632,
    98162, 67054, 154660, 194311, 49523, 130536, 47244, 26124, 63162, 79239, 131299, 56393, 50411,
    1446, 158706, 7316, 1772, 14691, 161818, 40573, 148682, 124960, 108995, 26354, 27023, 1544,
    119070, 215539, 35825, 178540, 85031, 77024, 32497, 68856, 153935, 153937, 51727, 9554, 36003,
    115793, 176835, 165410, 176849, 68060, 153832, 95557, 36140, 136040, 155815, 131489, 24042,
    112095, 114716, 63776, 181722, 161242, 69098, 1628, 148356, 118150, 96256, 122862, 66160,
    189678, 143638, 59914, 162925, 190536, 22357, 162937, 15195, 7975, 40730, 47426, 186690,
    109219, 119829, 2516, 47877, 9543, 105527, 119860, 91369, 144800, 52570, 166589, 149582,
    24662, 142012, 175599, 98256, 36104, 148509, 17881, 36123, 64018, 66455, 148746, 30260,
    126081, 166641, 131270, 197946, 47496, 72958, 128491, 150820, 109321, 64130, 150874, 27235,
    24707, 155642, 105553, 8790, 26911, 171197, 15900, 101950, 98876, 127442, 47616, 15442, 41541,
    82587, 66571, 20403, 103897, 141762, 136122, 56963, 80374, 23132, 71063, 97050, 57001, 7559,
    77846, 98998, 73203, 15241, 139366, 78410, 82389, 120080, 195233, 72921, 162065, 168862,
    168394, 35956, 114003, 186706, 124267, 126060, 66469, 35614, 63651, 80331, 99135, 127943,
    67318, 105930, 158394, 8137, 164809, 47969, 102389, 131597, 27318, 68156, 15490, 174921,
    175981, 155867, 82509, 68170, 46944, 40699, 15740, 125994, 8006, 2540, 143725, 96295, 92887,
    186656, 186681, 91219, 97242, 118251, 15918, 69348, 73573, 110787, 82112, 218309, 211788,
    156006, 161891, 203027, 209856, 3364, 186231, 127275, 21133, 125003, 174950, 142221, 9921,
    184930, 204301, 198178, 175721, 127030, 146291, 190739, 177521, 69865, 146360, 3554, 82949,
    161268, 199151, 27866, 189942, 190994, 197083, 42821, 218498, 218127, 30499, 120257, 186622,
    198562, 102668, 102676, 217840, 194484, 123220, 10283, 68231, 216939, 48299, 43160, 186132,
    93445, 93473, 215027, 199269, 199286, 121281, 106626, 172303, 218098, 88408, 99686, 28004,
    203132, 169462, 57910, 205565, 203780, 93541, 172318, 128692, 174505, 218521, 201034, 177563,
    146566, 184065, 43427, 106954, 182112, 128777, 88507, 146701, 43509, 185147, 178761, 88564,
    182164, 127553, 43644, 139497, 186044, 88641, 191152, 191566, 4385, 104875, 199003, 208089,
    218532, 218550, 169630, 80898, 43837, 88759, 109644, 138500, 161979, 213581, 16357, 11084]
private theorem eq56c0 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [146827, 218563, 163754, 28575, 79691, 83558, 88870, 205006, 44006, 191181, 177716, 205301,
    107194, 60301, 60311, 133045, 179786, 11385, 115054, 4816, 94103, 85701, 97262, 218421, 83730,
    160448, 37232, 74919, 176321, 194721, 183389, 11612, 218576, 176351, 218593, 37455, 86958,
    37472, 152113, 44404, 211385, 123707, 44565, 141116, 155319, 204466, 201669, 168751, 212708,
    37660, 37683, 107662, 75318, 94376, 23851, 75367, 84071, 178957, 204020, 184220, 184224,
    199385, 5193, 174243, 135936, 164140, 52248, 44732, 179017, 157971, 170074, 152286, 104318,
    125718, 129140, 85401, 204169, 25374, 152318, 164214, 195700, 107863, 24976, 156861, 124382,
    29106, 103500, 176975, 176529, 95188, 133617, 113199, 30578, 182605, 176599, 207630, 5427,
    170296, 23872, 207557, 200458, 111052, 210140, 111058, 177963, 84384, 173300, 59116, 199852,
    84463, 217682, 164335, 190408, 45279, 154906, 124583, 135558, 164362, 203257, 45337, 133833,
    126748, 120672, 65395, 203428, 12816, 135582, 125269, 157105, 192943, 29357, 78728, 119139,
    216166, 129848, 194070, 65583, 118730, 218615, 185857, 108428, 189651, 78793, 77819, 117847,
    173415, 202738, 171560, 175372, 218624, 108508, 214655, 182880, 100945, 157337, 199609,
    185933, 202426, 16951, 117965, 185943, 29569, 17029, 104541, 199670, 53180, 162853, 181296,
    211636, 59530]
private theorem eq56c450 : m56c0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 2, 1) (1, 0, 1)
  c56c450 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 2, 1) (1, 0, 1) (c56c0
  ++ c56c450) = m56 := (fastChain eq56c0 eq56c450)
private noncomputable def c57 : List Nat :=
  [13530, 140030, 17117, 32464, 13580, 38717, 68661, 153712, 46214, 46080, 19558, 135030, 59544,
    33407, 134183, 33884, 134158, 17204, 62778, 68, 29806, 60434, 19614, 29770, 90633, 121749,
    49246, 5719, 23724, 49426, 62845, 97348, 165627, 65879, 78259, 17513, 154617, 157447, 31056,
    46312, 206495, 22610, 39455, 67581, 92326, 533, 39286, 76584, 14035, 39692, 33271, 49318,
    127761, 171861, 135047, 96710, 81495, 39750, 31930, 119497, 136094, 91586, 6327, 52915, 51129,
    97685, 81822, 49696, 6628, 19679, 6045, 1099, 890, 15524, 14497, 199042, 167903, 39592, 40284,
    14930, 130799, 59869, 1595, 136562, 6778, 39404, 108901, 17496, 90565, 25279, 72938, 47682,
    23542, 25851, 39140, 114696, 111714, 40086, 129929, 125945, 72384, 7422, 137096, 41839, 95697,
    69322, 68131, 15475, 87748, 87053, 40941, 57266, 102513, 104035, 186172, 134169, 62047, 61315,
    46453, 38921, 55976, 19620, 6095, 60549, 144951, 148971, 104661, 61194, 135206, 111924,
    149967, 165357, 168841, 80251, 47768, 131327, 79196, 169018, 164840, 86221, 150504, 40993,
    85651, 178161, 20581, 87012, 51637, 118865, 145631, 98704, 41818, 55568, 32152, 121277,
    214705, 54987, 41398, 98824, 131568, 166155, 105966, 47611, 93012, 137415, 14926, 40915,
    41574, 73072, 24813, 137437, 34736, 62991, 128415, 39920, 2361, 40460, 191325, 63180, 15053,
    203502, 87369, 92463, 141827, 46879, 62159, 86074, 72539, 136130, 98097, 2486, 51619, 166535,
    14774, 46968, 167957, 148664, 105473, 35248, 140285, 63898, 8375, 8389, 192400, 63464, 81546,
    146084, 149915, 26793, 64092, 85787, 105722, 154391, 206521, 35593, 164907, 82316, 71775,
    106018, 148077, 105539, 87609, 92762, 101868, 131545, 51918, 73810, 105581, 102426, 47638,
    47649, 79050, 73913, 82523, 53634, 2301, 2321, 78491, 207164, 197225, 71650, 213824, 218655,
    71125, 159905, 137879, 52009, 193540, 174489, 123193, 197304, 187621, 106362, 54283, 211191,
    132355, 218664, 93461, 43205, 116548, 53087, 212944, 106810, 10784, 151729, 200417, 88741,
    172486, 102812, 142704, 189125, 112745, 165174, 83537, 201242, 50083, 74546, 107223, 130059,
    112875, 217889, 37776, 149786, 138716, 180070, 120507, 121942, 138726, 135512, 190305, 172888,
    170082, 5311, 118568, 182568, 180001, 199414, 113314, 133681, 202773, 202628, 30617, 143466,
    139041, 152731, 108410, 76233, 89902, 205496, 49032, 193161, 62491, 206967, 118042, 89999,
    45937, 13477]
private theorem eq57 : m56 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 4, 3) (1, 0, 1) c57 =
  m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [19396, 33672, 17083, 130782, 17196, 30721, 110460, 32515, 71989, 61859, 46156, 62534, 5790,
    81616, 50835, 25199, 59589, 154596, 144832, 150015, 67785, 147812, 22127, 61092, 144730,
    23978, 118850, 155055, 53542, 42199, 13797, 96847, 164675, 25226, 51142, 202050, 32860,
    102117, 26658, 49832, 111797, 18188, 53531, 119925, 134553, 39000, 61888, 39884, 40048, 63340,
    77936, 22817, 20161, 78290, 26405, 136157, 70973, 8665, 164893, 2132, 15351, 150915, 90213,
    73599, 90827, 93045, 168996, 142244, 174187, 55207, 203979, 73939, 43844, 11258, 158865,
    161358, 37898, 140982, 180767, 50771, 127669, 174600, 204092, 78777]
private theorem eq58 : m57 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 8, 7) (1, 0, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [13744, 17196, 130782, 30721, 18789, 121217, 144168, 46156, 62534, 71989, 46746, 465, 55907,
    38757, 50835, 194037, 25199, 59589, 55842, 6485, 147812, 39073, 46344, 118972, 61092, 23978,
    118850, 42199, 13797, 54047, 25226, 67794, 61888, 14673, 78185, 134420, 147912, 155055,
    102117, 136161, 26658, 144474, 36541, 53531, 53542, 40911, 18877, 207118, 130824, 136005,
    125640, 39884, 161833, 2399, 22501, 77936, 32860, 87358, 72691, 119618, 145810, 78290, 1526,
    111797, 66293, 70973, 2695, 71853, 54921, 148721, 189741, 79485, 9387, 73826, 93045, 168996,
    151177, 125136, 180477, 203979, 73939, 83515, 94002, 158865, 218095, 172785, 201099, 180767,
    174598, 218019, 59324, 23711, 157219, 78777, 192085]
private theorem eq59 : m57 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 8, 5) (1, 0, 1) c59 =
  m59 := by decide +kernel
private theorem sp59 : fastSparse 18 20 m59 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat :=
  [23502, 17196, 161529, 125, 5528, 23795, 18789, 5619, 22292, 5790, 55842, 55907, 908, 130804,
    6615, 18877, 22127, 141686, 68655, 67794, 19419, 62629, 51169, 34340, 25226, 81721, 15558,
    63040, 144474, 52848, 162275, 122963, 124791, 113854, 164673, 46484, 26077, 147812, 72304,
    118108, 177297, 161833, 2399, 76918, 72691, 145810, 27366, 77219, 19007, 26493, 73355, 2070,
    36541, 105974, 53531, 53542, 148721, 15351, 8228, 24143, 217405, 58644, 172785, 201099,
    110274, 126765, 127388, 29399, 23711]
private theorem eq60 : m57 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, 8, 5) (1, 0, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [54008, 17083, 97341, 30721, 18789, 5528, 110460, 22292, 130782, 150015, 51038, 158045, 21643,
    39000, 6302, 51140, 25199, 59589, 136065, 18877, 141686, 72023, 118850, 13797, 13926, 71989,
    5790, 908, 78157, 130804, 164675, 118108, 61092, 49406, 86583, 67794, 23978, 202050, 14673,
    122824, 78185, 19007, 26658, 42199, 62629, 51169, 96847, 26077, 22127, 72209, 125640, 68655,
    2399, 77936, 178448, 22817, 20536, 92716, 164878, 2070, 71853, 53531, 122963, 53542, 57389,
    189741, 2171, 90213, 15877, 47129, 201415, 134875, 189993, 204609, 71296, 48282, 125136,
    174187, 55207, 203979, 79679, 11258, 218095, 180856, 174598]
private theorem eq61 : m57 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, 8, 7) (1, 0, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [140030, 153141, 17196, 13596, 68661, 55416, 76454, 59544, 5619, 111220, 49246, 121217, 17204,
    38757, 33884, 144168, 60434, 49306, 180210, 18789, 29770, 23795, 68, 135030, 134169, 207,
    33843, 13872, 67581, 18877, 141063, 62629, 13797, 101403, 33932, 165627, 23766, 39750, 54047,
    49426, 31930, 49696, 55842, 22610, 55907, 68609, 150279, 72284, 25206, 46484, 119075, 709,
    39231, 6045, 49270, 46746, 30751, 104650, 19679, 80214, 67794, 39692, 164673, 147812, 6778,
    167903, 6485, 51129, 32609, 65881, 97685, 81822, 46449, 207118, 136005, 22594, 148971, 101471,
    60575, 209809, 140057, 24127, 890, 34340, 46344, 162173, 90565, 149287, 130799, 111508, 34654,
    34736, 144951, 86583, 39417, 80558, 25279, 22501, 129929, 86074, 145810, 85651, 40284, 162275,
    176136, 113854, 67596, 6087, 39891, 14673, 92463, 76918, 72691, 27366, 164840, 51619, 137096,
    63040, 144474, 27425, 59806, 54921, 18209, 189741, 95697, 69322, 47611, 40911, 186172, 22381,
    82523, 50377, 39140, 104661, 135206, 161833, 168833, 61784, 2399, 111714, 131190, 178448,
    1424, 87358, 125483, 79188, 46694, 76988, 136130, 121830, 2486, 77263, 46968, 154267, 167957,
    181710, 145902, 56741, 131693, 118224, 9127, 66310, 158379, 54410, 2695, 154298, 63547, 36541,
    26793, 154391, 57172, 127410, 124791, 71007, 104819, 79485, 80821, 101868, 41398, 47996,
    73826, 102430, 122315, 40941, 102513, 61589, 53634, 93045, 73654, 78491, 177297, 187417,
    162945, 22773, 121820, 56298, 85046, 102209, 113886, 68892, 163005, 20281, 203768, 24594,
    140771, 36423, 129820, 73695, 9142, 111829, 165380, 113906, 114223, 131728, 1998, 73355,
    55568, 32152, 148721, 85787, 165435, 206521, 30296, 121277, 71775, 214705, 141909, 3257,
    14851, 31898, 47573, 56916, 158062, 139937, 30391, 137415, 87053, 51524, 15978, 21683, 35690,
    24143, 54498, 71121, 116194, 202850, 184967, 69853, 137879, 52009, 174489, 172155, 151199,
    203101, 10347, 173645, 64972, 202068, 184497, 43383, 178723, 83287, 127849, 10784, 158347,
    136696, 151729, 79665, 213943, 88741, 102812, 189125, 74492, 201242, 146903, 148405, 28638,
    130059, 218095, 74874, 176630, 21336, 83794, 140190, 197502, 179826, 203603, 110985, 217889,
    58713, 172785, 118515, 92302, 135512, 218058, 190307, 102975, 188505, 12086, 133499, 197723,
    217249, 212487, 200213, 170207, 171909, 200571, 113314, 133681, 65315, 194266, 38411, 122080,
    126765, 218019, 143428, 194161, 152715, 139041, 29399, 23711, 76233, 212872, 180919, 195490,
    211609, 180968, 118042, 13404, 13461]
private theorem eq62 : m56 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 4, 1) (1, 0, 1) c62 =
  m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [13530, 23504, 5529, 38717, 118837, 103370, 13744, 46214, 62534, 46080, 5694, 134158, 23724,
    39073, 33807, 46312, 153712, 90633, 33271, 154596, 19614, 56065, 97348, 533, 39286, 130999,
    90908, 55788, 92326, 119497, 68655, 17496, 136094, 194037, 5719, 118972, 90809, 98588, 72384,
    169002, 31056, 38921, 134799, 59869, 19620, 136562, 14497, 113757, 154484, 54106, 61194,
    32860, 125945, 134420, 20581, 68131, 57266, 73072, 2301, 62047, 1099, 55976, 14161, 1595,
    49752, 39884, 105267, 54824, 63180, 40086, 46879, 20156, 7422, 40993, 7061, 26658, 98152,
    41669, 59958, 77340, 81546, 41810, 35593, 106018, 87609, 22894, 20965, 98824, 128165, 64279,
    47638, 15475, 93012, 87748, 24813, 104035, 2321, 197304, 3628, 54283, 169417, 123271, 116548,
    73939, 172486, 165174, 93989, 94002, 107223, 209563, 74932, 202434, 216329, 162359, 138716,
    172974, 182568, 199414, 180767, 30617, 195055, 157219, 111378, 89902, 105135, 62491, 45835]
private theorem eq63 : m62 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 8, 3) (1, 0, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [33663, 13531, 31497, 21520, 5529, 38717, 103370, 46080, 19469, 76481, 78104, 17940, 39073,
    81775, 46312, 33237, 33807, 49260, 19516, 97348, 33271, 81908, 46566, 130999, 79162, 22329,
    139934, 78150, 14226, 72198, 90760, 31817, 98588, 92826, 66425, 56024, 6747, 17389, 51169,
    130804, 1056, 38921, 134799, 14161, 136562, 144190, 97506, 7570, 32860, 20567, 53497, 60088,
    96921, 2301, 47170, 81721, 154534, 72304, 54106, 61194, 105267, 49760, 150352, 15107, 98152,
    7094, 41669, 73184, 115680, 31099, 2050, 63957, 140364, 35515, 27484, 20965, 98824, 15412,
    163104, 153614, 140847, 87748, 162301, 189569, 169417, 10296, 116548, 71326, 142527, 185206,
    202168, 218682, 130073, 209563, 74963, 218355, 94343, 136395, 105135, 45835, 54466, 193009]
private theorem eq64 : m62 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 8, 1) (1, 0, 1) c64 =
  m64 := by decide +kernel
private theorem sp64 : fastSparse 18 20 m64 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat :=
  [23502, 33655, 13531, 161529, 18692, 125, 5598, 21520, 5529, 19469, 49217, 62845, 33237, 175510,
    76584, 153156, 86132, 97348, 22113, 119497, 5719, 194037, 13657, 78150, 14226, 34452, 134799,
    14161, 150067, 105174, 31817, 92404, 23724, 17940, 6747, 17389, 130804, 34438, 1056, 59869,
    19620, 67435, 141827, 78288, 137378, 96921, 57266, 908, 51169, 54807, 47170, 1040, 56189,
    154534, 154484, 14544, 114021, 97896, 105267, 15025, 97741, 124610, 56490, 171150, 98152,
    59958, 9207, 2050, 71849, 64279, 60088, 15412, 68131, 87748, 162301, 17694, 184642, 122400,
    64986, 166927, 218458, 151969, 74932, 74967, 172707, 129062, 172814, 58855, 100666, 199414,
    113341, 133869, 212838, 38453]
private theorem eq65 : m62 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, 8, 1) (1, 0, 1) c65 =
  m65 := by decide +kernel
private theorem sp65 : fastSparse 18 20 m65 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [23502, 13530, 161529, 17117, 125, 19558, 54183, 46080, 62845, 5790, 175510, 22292, 134158,
    153712, 76584, 13725, 908, 157447, 38717, 23724, 22127, 533, 31817, 13926, 33271, 119497,
    96710, 90908, 19419, 5719, 92326, 6747, 130804, 59869, 46312, 19620, 14497, 68655, 86603,
    121782, 90633, 56024, 51169, 1056, 101551, 26077, 81721, 161560, 154484, 61194, 141827,
    135832, 178161, 57266, 73072, 2301, 1099, 25851, 150067, 154534, 72304, 118104, 51006, 105267,
    54824, 63180, 46879, 62159, 145421, 56490, 150525, 87012, 52848, 143731, 59958, 81546, 71853,
    149915, 35593, 67310, 106018, 105539, 163152, 15475, 93012, 87748, 40915, 104035, 137437,
    184642, 2321, 8228, 197304, 116548, 166927, 74932, 216329, 217405, 129062, 81050, 218688,
    201099, 170179, 89459, 199414, 30617, 195055, 139189]
private theorem eq66 : m62 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, 8, 3) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [5501]
private theorem eq67 : m56 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, 4, 1) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [5501]
private theorem eq68 : m56 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, 4, 3) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (2,1,4) (7,8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (2,1,4) (7,8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (2,1,4) (5,8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (2,1,4) (5,8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (2,1,4) (7,8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (2,1,4) (7,8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (2,1,4) (5,8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (2,1,4) (5,8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (2,1,4) (7,8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (2,1,4) (7,8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (2,1,4) (5,8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (2,1,4) (5,8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (2,1,4) (7,8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (2,1,4) (7,8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (2,1,4) (5,8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (2,1,4) (5,8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,4,-1) (1,0,1) R04.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,4,-3) (1,0,1) R04.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,4,-3) (1,0,1) R04.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,4,-1) (1,0,1) R04.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done43 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,8,7) (1,0,1) R04.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done59 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,8,5) (1,0,1) R04.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq59
    sp59
private theorem done60 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,8,5) (1,0,1) R04.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,8,7) (1,0,1) R04.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done57 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,4,3) (1,0,1) R04.union m56 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,8,3) (1,0,1) R04.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done64 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,8,1) (1,0,1) R04.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq64
    sp64
private theorem done65 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,8,1) (1,0,1) R04.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,8,3) (1,0,1) R04.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done62 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,4,1) (1,0,1) R04.union m56 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,4,1) (1,0,1) R04.union m56 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,4,3) (1,0,1) R04.union m56 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done56 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 17 19 dirs17 dirs19 (2,1,4) (0,1,0) (1,0,1) R04.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 17 19 dirs17 dirs19 (2,1,4) (0,1,0) (1,0,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo1.R04.PosY
