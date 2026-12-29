/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R07Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R07.PosY
/-- Packed bitset 0 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask0 : Nat := sunMask% [
  "fabaabg12/e8ff89c8b889dffd99f8f8ebg24/eefafbf8bb89ffffffc8b88bf8b8fbcefccdfffffffbaaab",
  "ddb8ffffffffe9b9f9g13/ba8abffffffcfa899ffeeffffffffe9f9f9f9ab89ffffffc9abc9f9a89bcde8d",
  "9fffffffbfbbg13/e8f89dcce8fdfbffbff9f9bfffffffcfe8bdf8efedffffffe8f8fdf9eb8ffaefffc8e8",
  "8df8e88g14/aaabbc8f8fdffffffeffcddc8af99d9ff9bfcecffffffffcfb899f8aabfffffffe8f8f9f8ab",
  "99ececddccfcddffffffc8f8d9fffffffaaaabg13/8b889c8a889fbffbbf8fcafffffffcfa899f8a8a9fff",
  "ffffcfcfdf8ab89e8a889c8a889f8a88beaefebffffffffeeefffbcfdffffffffb889ffaa89fffd99fff8a",
  "bffffffffaabbffaaf9fffffffff8ffffab89ffac89fff8a9ffa88bffe8cffffffffafbabc8g11/cfdffce",
  "f9fbd9fd9bf8f9fbfffffffff99ff8f9afffffffe8f9fbf8fb8bf8f98bcdfdcfffffffc8f9cbfffffffafa",
  "afcff8fdfffffff8f88fc8f889d9fd99fff8abffffffcff899f8f8a9ffffffe9f8f9fafbabf9f9fdc8f999",
  "f9f88bg13/aaaabc8b8fdffffffe8b889d8a889f9fd9bf8a8afffffffcfa999f8a8abffffffe8f8f9faabf",
  "9e8a889c8af8ffceccfc8e8c9g120/efbbffffffffefbaebefaaeffffffbffbbffffffffefaafbffaafbg1",
  "1/bfffffbefaaebffffffffbfffefeaebfffffffebfabc8b9fffffffff9bb9bffffffd9fd9bfefdeffffff",
  "fcfb99bf8b9fbffffffe9f9fff9bb9beabd8fe8b98bffffffebfbebfffffffeeeefcfb8fdffffffecb88g2",
  "5/cfa899fca8afffffffecf8fbfcab89ffffffcdb8c9fda88bcff8cbfffffffeaeafccbcffffffffefbf8f",
  "d9bd9ff9ff9ffaaeag14/8bcafffffffeffcfff8af8fffaf8fc8aefff8ac8g14/aaeefeabeg14/eaafabfb",
  "ffbbfeaeabffffffffbffffbaefbfffffffbfffbfaafabeeaeebeaaeabfaaeabeaeeeffffffffeeeeg13/e",
  "cfecfddffdfdfffdffceeefffffffcfefdffceeefffffffeefefffcefcfeceeffccffffffffdfcceeeffff",
  "ffffaaeebeafeffffffffebbeafeafefbffffbbfaafebffffffefaebbfaaeabffffffeafefbfaaffbeaaea",
  "ffffffffaaefbeaeeebfffffffaaaabc8b8fdffffffecfdcdc8a8a9d9fdf9f8a9abffffffcfe899f8a8a9f",
  "fffffeff8f9f8af89ececddc8bf89f9e88bc8e8c9ffffffffaaabebbaffffffffefb889c9f889fffffff9a",
  "8afffffffcfa8b9f9afa9ffffffe9faf9f9ab89e9a889c9a989f9e88bc9f8ddfffffffaaaabc8fafdfffff",
  "fe8baf9ffaac9d9ff99f8aaabffffffffab99f8eaa9ffffffe8faf9f8ab89e8aa89c8aa89f8aa9bc8eac9f",
  "fffff"]

/-- Packed bitset 1 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask1 : Nat := sunMask% [
  "fbffabg12/eaff89fffffffffdddf8f8eg34/be9g15/effeefdcfffffffffaaabddfcffffffffe9fff9g13",
  "/bacbfffffffcfafd9fffeffffffffeffffffffbc9g14/eeg18/bg14/afebfcdfdfdg25/8ffedfffffffdf",
  "dfdffffcg14/efeeg19/c8f9fdffffffeffcfdc9aff9ddfffffdecg10/baf9fffaffffffffe8fcg11/eg14",
  "/ccfdfffffffffaafabg13/ebeabfbaffbfffffffaffafffffffefaafbfaffag16/bebfffbbbfffffffeee",
  "efeeefefffffffffeeeg17/cdfffaf9fffddffff8ebffffffffeafbfffbfdfffffffffcfffffbd9fffcc9f",
  "fffffffefefffedcffffffffbfbbbc8g11/cfdffcff9fbfdfddffafbfbfffffffffb9ff9fbbfffffffe8ff",
  "ffffffdbfff9dbg12/ccg11/afaafcff8fdfffffff8f88fcdfcfdfffffffffcabffffffcffc99f8f8b9fff",
  "fffe9fcf9fffbeffff9fdfffffffffeeg17/efedfcfdg19/dfddffcfceg16/ceg10/cfdg21/eefecfdcg12",
  "1/effbg10/bbfbffbbg20/efbffbfffbfbg11/bfffffbffefeg13/efefeg14/afbfffffffffbbbbbffffff",
  "fffddg13/efb99bfaf9fffffffffbfdfffffbfbfffd8g26/eeefffff8fdfffffffcb88g27/a89dfcf8afff",
  "fffffcfcfbfffff9g14/effffffdg10/bfbfdcfcg10/bfafddfdfffdfffffafeag14/cfcg11/cffffffeg3",
  "3/aeefeffeg14/ebaffbg25/bfefbg20/efeg13/eeffeffffffffefeg14/ecfecfdfffffdfffdffffeffff",
  "ffffcfffdffcfeg23/eg14/ccffeffffffffaaeebfafefffffffffbbeag14/aafebg13/afeaffffffffafe",
  "g10/eeaffffffffefefffeeg11/bbffd8f8fdffffffecfdcfcfb8f9ddfdfdfab9ag10/c99f8f8a9ffffffe",
  "ffff9ffffc9fffffdfffffffffeefddfddg223/"]

/-- Packed bitset 2 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask2 : Nat := sunMask% [
  "ffffbg105/afag33/aebfffffffcfaffffffeffffffffeffffffffbeg16/eg35/effcdfdg27/cg11/dfdff",
  "ffffeg14/effeg20/eg13/cffcfeg11/eeg11/efffffeffffffffeefcg27/eg11/eafag21/eg13/ag14/eg",
  "20/eg21/efefffffffffefeg22/efffffdfffffaeg10/afffffbg11/cfffffbffffffeg11/efffefeg58/b",
  "fffffbffffffffeg158/eg21/dfffffffeeg16/dg11/cg23/eeffcffeg163/eg31/efeg15/efeg14/efbg4",
  "0/bffffef9g11/dfffffbffffffag27/eg18/ceg27/b9bffdf8fffffffffdfcg60/effdfdfffdfffffffee",
  "g14/eg13/cg40/affffffeg14/efeg30/eg22/eg48/eefdg14/effffffffdffffffffeg38/dg13/bg79/bg",
  "32/efag14/eg13/bfbg10/efffefaffffffffeg26/eg230/"]

/-- Packed bitset 3 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask3 : Nat := sunMask% [
  "ffffbg21/bg64/dffffdg13/afafffbg29/afafffffffcfag15/eg24/dg40/cfeg28/cg18/efeg14/cffeg",
  "15/ag21/cfbg11/efffffffffeg17/efffffffefffffeg29/afag21/afffffffbfffffbg17/bg17/efffbf",
  "bg15/efeg11/efffbg17/bfffffffbfffffag11/bg29/ag11/efffefeg14/eg29/eg17/dffbfffffffeeg1",
  "49/effbffebg25/bffeg17/cffbfffffffeg15/effffffffcffefddg142/efeg21/efeg29/efeg15/efeg1",
  "5/bg25/bg13/dfbffffcg24/bfag27/efeg17/eg25/cfafbffdffbfffffffefffffffeg21/dg12/effag17",
  "/effdffffffffbffeafeg14/cg24/afaffffffffdg18/afffffbg15/efag53/eg49/eg17/eg69/bg55/bg2",
  "1/bfbg27/effffeg16/cfag10/eafffffffffcfeffffeg10/efffffffefffffeg15/dceg121/affeg26/bf",
  "ffffag11/bffeffbfffffffeeffffffffefffffaffffffffcg16/"]

/-- Packed bitset 4 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask4 : Nat := sunMask% [
  "g26/bg64/dffffdg13/afefffbg57/eg24/dg126/ag21/cg13/efffffffffeg17/efffffffefffffeg29/b",
  "g55/bg21/bfbg29/efffbg31/ag11/bg29/ag11/efffefeg227/bg86/dg312/bfbg29/eg45/eg61/ag20/d",
  "g11/eafeg39/afeffffffffdg146/eg87/bg77/bfbg27/eg21/efag11/ag11/eg23/efffffeg17/eg225/"]

/-- Packed bitset 5 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask5 : Nat := sunMask% [
  "g96/dg13/ag35/ag11/ag15/eg65/dg30/cg20/eg14/cg18/ag21/cg13/eg27/eg43/bfbg29/bg171/eg22",
  "6/eg92/efddg198/efeg59/bg15/bffffeg26/ag27/efeg43/dfafbffdg18/eg55/effdg14/eg14/cg24/e",
  "feffffffffdg146/eg87/bg79/bg32/eg16/cg13/bg16/eg10/eg30/eg226/"]

/-- Packed bitset 6 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask6 : Nat := sunMask% [
  "g96/dg13/ag35/bg11/ag15/eg65/dg51/eg14/eg18/ag21/cg23/eg17/eg157/bg89/eg16/eg59/eg152/",
  "bfffbg257/eg65/bg41/bg59/efeg43/efafbg13/efffffffeg55/effdg212/eg87/bg107/effffeg16/cf",
  "eg11/bfffffffffefeg15/efffffffeg22/eeg121/ag35/bg11/bg13/efffffffffeg31/"]

/-- Packed bitset 7 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask7 : Nat := sunMask% [
  "fffffff113ff0940ff2102ff8f8fff5139ff2322ff01f0fffffffff180ffebaaff1900ff0300ff6766ff8b",
  "f8ffff52ff2323ff899cffffffff45f4f04df4f6e5f0ff4df8f351fff963f6f253f1f06ff0f0f1f1fff9fa",
  "ff55f4ff51f1f167f6f6eff8f8fff2f863f3f241f2f0ffffffcdccfdfd4cf5654cffffffff555dfd454ff5",
  "f7fef7556cf5f5ccffffffff554cf5454cf5676ef7676ef7f55efd676ff7cddcfdffffff0104f30bf4f72f",
  "04ff098cff5315fb4145f3ffffff010cf3f1fcf3a98cfb1145f34544f76776f70304f3fd4ff73337f3215c",
  "f3g12/dd55f5fffeff7feef7555dfdffffffddfcfcfffffff5c4f4ddccfc557ff55544f477f6f6dfdcfcf5",
  "4ff47767feg12/999ff8095ff0ffffff499fff519ff9899ff84dfff40f1fffffbff0899ff811fff0011ff0",
  "67fff6031ff0ffdff0abfffaf33ff2ffffff0f41f38f40fbg12/5f71ff2f60f30ffff30ff4fbffd0f3cfc8",
  "fb5f44ffff40f36f66f7ffffffff6ff32f73f34f5cf7ffffffcdcffc89cff8f98fffffffffd99ff9898ff8",
  "abfffa898ff8ff8ff8f99fff998fff898ff8ffffffcfcffcffffffabaffa899ff9ffffff8df0f73d71f62f",
  "30ffffffff5d31ff0db0f68df4f60d30f6g12/3ffff60f70f6ffffff2f31f6fd72f6af37f60d30f6ffffff",
  "0500f06f62f23500ff2faef3dd99f92500f905f0f20d02f0f582f08d88f81500f00520f47f77f70700f0f5",
  "5bf12733f22510f0ffffff67f6f62bf2f2f3f2ff3ffbf373f3fb23fff227f6f2affafaf3f2f3abfafaf3f2",
  "f223f2f267f6f723f2f2fbfbfbabfff223f2f2g18/a10fffcdcff5f73ffbaf0ff085fff0f10ff0f18ff099",
  "dff8911ff1811ff1fffff7c76ffff1cfffa3aff2a11ff0fffffff188f0f959f1f98g10/11df9f1faf0f9f9",
  "fcf3faf2f9c8fffffffff988faf10ff0f76ef6f308f0f15bfff32bf2f3bbf2ffffff1f11ff196fff3100ff",
  "1999fff193ff3180ff91fffff11ffff989ff9989ff1118ff1f20g15/9faff3f23g14/4342ff0b4fff634ff",
  "f2bc8ff5351ff0f40ff03f8ff0f40fff3e0ffafcfff1b60ffffffff6766ff2f4ffffbcaff23f3ff0350fff",
  "ffffff36ff6fffff2f3ffffffaff3f7fffff32ff2f3fff2f32ff2f3aff2fbbffff3fff2f33ff2f76ff6f72",
  "ff2f36ff2f32ff2f33ff2ffffff4547f44f47f431f3ff098bf75117f9ffffff01f3f00543f4f1f3f4898bf",
  "8110bf0ffffff6767f6fffffff943f8g18/23f2fb2bf2f3abfaff3bfef373f3fb23f2f323f2f72ff2f3f3f",
  "2f3abfaff33f2ff27f2f37ffef723f3f3f3f2f3ffffff67f7g117/342f4ffffff2142ffffeaf3515ff9814",
  "af029f2f0f542f0f9eef8f9eafc11c2f44142f0ffeefe6342f0f362f2a36ff24152f0"]

/-- Packed bitset 8 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask8 : Nat := sunMask% [
  "fffffff113ff0940ff2102ff8f8fff5131ff2322ff01f0fffffffff180ffebaaff1100ff0300ff6766ff8b",
  "f8ffff52ff2323ff899cffffffff45f4f04df4f665f0ff4df8f351fff963f6f253f1f06ff0f0f1f1fff9fa",
  "ff55f4ff51f1f167f6f6eff8f8fff2f863f3f241f2f0ffffffcdccfdfd4cf5654cffffffff555dfd454ff5",
  "f7fef7556cf5f5ccffffffff554cf5454cf5676ef7676ef7f55efd676ff7cddcfdffffff0104f30bf4f72f",
  "04ff098cff5315fb4145f3ffffff0104f3f1f4f3a98cfb1145f34544f76776f70304f3f54ff73337f3215c",
  "f3g12/5d55f5fffeff7feef75555fdffffffddfcfcfffffff5c4f4ddccfc557ff55544f477f6f6dfdcfcf5",
  "4ff47767feg12/999ff8095ff0ffffff499fff511ff9899ff845fff40f1fffffbff0899ff811fff0011ff0",
  "67fff6031ff0ff5ff0abfffaf33ff2ffffff0f41f30f40fbg12/5f71ff2f60f30ffff30ff4fbffd0f3cfc8",
  "fb5f44ffff40f36f66f7ffffffff6ff32f73f34f5cf7ffffffcdcffc89cff8f98fffffffffd99ff9898ff8",
  "abfffa898ff8ff8ff8f99fff998fff898ff8ffffffcfcffcffffffabaffa899ff9ffffff0df0f73d71f62f",
  "30ffffffff5d31ff0d30f60df4f60d30f6g12/3ffff60f70f6ffffff2f31f6fd72f62f37f60d30f6ffffff",
  "0500f06f62f23500ff2faef3dd99f92500f905f0f20502f0f582f08d88f81500f00520f47777f70700f0f5",
  "5bf12733f22510f0ffffff67f6f62bf2f2f3f2ff3ffbf373f3fb23fff227f6f2affafaf3f2f3abfafaf3f2",
  "f223f2f267f6f723f2f2fbfbfb23fff223f2f2g18/a10fffcdcff5f73ffbaf0ff085fff0f10ff0f18ff099",
  "dff8911ff1811ff1f7fff7c76ffff14fffa32ff2a11ff0fffffff108f0f959f1f98g10/11df9f1faf0f9f9",
  "fcf3faf2f9c8fffffffff988faf10ff0f76ef6f308f0f15bfff32bf2f33bf2ffffff1f11ff196fff3100ff",
  "1999fff113ff3100ff11fffff11ffff989ff9989ff1110ff1f20g15/9faff3f23g14/4342ff0b4fff634ff",
  "f2bc8ff5351ff0f40ff03f0ff0f40fff3e0ffafcfff1360ffffffff6766ff2f4ffffbcaff23f3ff0350fff",
  "ffffff36ff6fffff2f3ffffffaff3f7fffff32ff2f3fff2f32ff2f3aff2fbbffff3fff2f33ff2f76ff6f72",
  "ff2f36ff2f32ff2f33ff2ffffff4547f44f47f431f3ff098bf75117f9ffffff01f3f00543f4f1f3f4898bf",
  "8110bf0ffffff6767f6fffffff143f8g18/23f2fb2bf2f3abfaff3bfef373f3fb23f2f323f2f72ff2f3f3f",
  "2f3abfaff33f2ff27f2f377fef723f3f3f3f2f3ffffff67f7g117/342f4ffffff2142ffffeaf3515ff9014",
  "2f021f2f0f542f0f9eef8f9eafc1142f44142f0ffeefe6342f0f362f2236ff24152f0"]

/-- Packed bitset 9 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask9 : Nat := sunMask% [
  "g13/961ff61dfffffffff7b7dff636g16/3ffffefefffffffff6ff1g16/7fff67efffe9dcg17/5ffefffff",
  "7fffffdfffff6g11/6ffffffff1fffffeffdffffffff1g17/7ffffffffeffaffffffffeffefffd5fff6f7e",
  "ffffffff5dfdffcf5fffffffff5f7ffffdfcffffffff5dffff5g19/7fff6fffffeddcffffffffebg10/6f1",
  "4ff6baeffffbfff4f4fffffffffcf8cfffffeffebefff53g24/efff7f77ffeffeg15/dddg14/5d5dg21/5f",
  "fffddccffffffff5ff5g16/effff767g15/9fffff95fffffffff6bffff79dfffe9g10/6g11/e9dfff71g35",
  "/bg10/efffffff59g14/5f79ff6f6g18/bffcfc9ff5ffffffffdg26/efddffffffffedfffff9cffff9g16/",
  "cf8g28/9ffffcg25/efffebbg10/dfefffd75g14/5df5ffcdg10/7d75g20/4ff5g20/ef77fffdg10/effef",
  "fff67fff796ff7fafffdfddff6f4fffffffff4f06fff7ffffefaeff5fffff4ff5g15/77g11/9cg17/3ffff",
  "f2ff7ffbffffffff6g11/effaffffffffeffeffffffff7ff3g20/efffffeg31/efffff3fffeg12/b0ffffb",
  "fffffbdffffbg28/efefffeb9g10/9fffffbfbfff9g11/9fdfff5g11/3fafff9f8fffffffff9g29/7fffff",
  "bfbg11/bfff96fff7112fffbbbfff993ff73g11/1fffffbf9fff9d9fff1ffff5ff9g20/7f67g14/effefff",
  "b4fff6b5fff6fefff7ff7g14/6f6efff3f6fffffffffbg28/effffffbfdfffffffffbg11/3ffffffbg10/3",
  "bg10/33ffff3fffffbbffff3g24/7ffff77ffffbbg10/dg13/3fffffffffb9g16/54ffff1f3fff98bfff1g",
  "24/eg21/effaffffffffebfaff7bfeff7bffff63g10/7ffafff3faffebfbff7fffff6ffbg15/7g232/"]

/-- Packed bitset 10 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask10 : Nat := sunMask% [
  "g18/eg14/dffebg37/bg20/effffffbfeg20/eg29/effffffffbffffffffdg50/effffffffeffeg33/dfcf",
  "fffffffddffffdg42/bg10/efdcfffbafffffffffcfcfffffffffcf9efffffeffffffffdbg37/eg94/efff",
  "ffeg150/dffeg20/bffffffffdg60/dg16/cg30/dffffdg42/dfeg21/dfdffddg11/dfdg20/dg23/eg31/d",
  "effffaffffffdffffcg11/8eg77/eg29/ag82/eg22/b8ffffbg11/bg35/bbg10/dg11/dg11/dfdfffdg13/",
  "afffdf8fffffffffdg37/bg21/ddefffffffffdfffffbg11/9fffffffdfffffffffbffffdg44/effffffff",
  "efffffffeg28/bfeg38/eg236/affffffffeffeg14/ebg17/bfag266/"]

/-- Packed bitset 11 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask11 : Nat := sunMask% [
  "g18/75g10/7ffdg21/7g19/dg21/7g28/efffff7g50/dg38/effeffffffffeffeffffffffddfdg23/effff",
  "ffffddffffdg53/7fdcff7g11/5f4g11/cffffffeg38/7ffffffffeg32/7g41/7g59/eg11/eg11/eg11/eg",
  "53/eg23/7ffdff6g23/efefff7g35/eg11/eg12/dg16/cg30/dffffcg29/eg14/eg26/eg35/7g55/d7g16/",
  "5g11/dffff7g35/77g36/6g14/eg11/eg47/efffffeg31/efffffffffeg13/cg51/eg12/dg11/dg11/dfff",
  "ffdg17/dg11/dg29/7g30/defffffffffdg35/dffff5ffdg23/7g17/eg10/7fffffeffffff7g21/7f6g142",
  "/7ffff7g31/7g27/ddffff5f7ffffeffff5g46/effeffffffffeffefffffeffffffffeg20/effeg11/eg25",
  "1/"]

/-- Packed bitset 12 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask12 : Nat := sunMask% [
  "g13/bebff7g11/7bfdffff6g16/bg16/7ff7g16/7g10/bg19/5g20/7g11/7ffffffff7ffffffffdg26/7g2",
  "3/efffddg15/ddfdg21/dfeg14/dg53/7f14ffffbfffffffff5f4g11/8dfffffefffbg30/efff7ff7g22/d",
  "dg14/dffdg38/5g26/7g22/dg107/d9g14/5ffbff7g20/bfffffbff5g54/9dg21/dfeg33/dg31/bg12/eff",
  "ff77g32/7f7g71/67ffff96ffffag11/cg11/07g10/bg12/7g15/77g30/3fffff6g29/bg82/eg22/b0ffff",
  "bfffffbfffffbg35/bbg34/9fdg15/3fbfff9fbfffffffff9g29/7fffffbg18/6fffff12ffffbbfffdf3g2",
  "3/bfffffbfffdffff5ffbg20/7ff7g17/effffcfffff7g12/7g16/6ffffffeg99/77g16/7g24/7ffff7g31",
  "/3g27/7fffff7f3ffffbbg53/ag11/afffffeg27/bfffffbfbg11/bg248/"]

/-- Packed bitset 13 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask13 : Nat := sunMask% [
  "g18/eg14/dg38/eg25/effff9ddg119/eg45/dfcg14/dg30/dddffffffffeg11/efdcffffeeg20/cf8efff",
  "ffefffbfffffbg37/eg32/ddfdg21/dg16/dg42/9g23/dg29/9dffff9g35/bg10/eg26/bg23/bffffd9g40",
  "/ddffffffffedg59/9ffffdg25/eg18/eg62/eg55/deffffeg23/8eg10/bg66/eg29/ag82/eg22/b8ffffb",
  "fffffbdffffbg35/b9g10/dg23/dfdg17/afffdfbfffffffffdg60/deg11/bg15/9g11/9d9fff9ffffdffb",
  "g41/eg16/eg28/bfefffffffffbg35/bg66/bg41/bg58/bfbfffbfbg50/effaffffffffeffefffffffffbg",
  "19/afffbfbfffbfbg11/bg248/"]

/-- Packed bitset 14 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask14 : Nat := sunMask% [
  "g13/9f1ff35f3ffffffff7bf9ffbffffff5f7fffffffff3g11/9g10/7ff7g11/3fff3fbfff9fdg13/e5df5",
  "f7e5ffff6ffff7f9fffd6fffff53f3fd7ffff5f1g10/ddfffffdf3f5fffffffff9fdfff3fdffffff41f2ff",
  "ffffffeffefffdeffdedddfffffffffdfdffeg12/deffdfdcfffffffffddcffdddffffefeeffeffefffddf",
  "ffffffffcddcfffffffffbfeffffffff7f94fffbffffff9dff5g13/cffff9fffffbfefffffffff5f5ffff7",
  "6ff73fefffd6fff7bf7ff755cg14/dffdg14/5ffdffffffffdg13/cg15/5ff5ff7ff6ffdffcffffffff7ff",
  "7g19/ecg11/efffffdfdfffcffffceffffeeg10/defffffdffffddffffdfffffefffffcffdffcg18/affbf",
  "f8fedg14/5f71ff2g23/efeeff7g11/7f77g14/6fffff4f5cg13/ef9fffefdg16/dffffcfffffaffffffff",
  "efffffffffd9ffffddfff8ffffffdg12/bg19/eff3f73f7g18/6ffff6affffe7g22/6fffbf6ffffff7ffff",
  "7fffffffff7f6g15/affff6bfaff18fffffef3g11/dfdfbf2fdcff4fdfff4ffaefefd4ff0ffffffff7ff7f",
  "ffcf3fd5ffdfffffffffag17/3fff7f2ffbffffffff7ffafffffaff7ffeffffffbg11/3ffffa7g10/a3fff",
  "ffbfbffabfffff7f3g31/7ffffffeffff6effff6ffcff5ffdffffffffedfdfffcffff5fffff7g12/efffff",
  "ef5g10/bfffbfffffffddg10/95df9fffffffbfbfcf7fffef9dg10/9cffafdfffcf76efef3fcf8f15ffff3",
  "fbfbf3g10/bffbff3f6fffbf98ffbffbfffd9fffffffff9dg11/d9fffffefff9ddfff1ff9g15/dfbff3ff3",
  "g17/effffeg12/affffd7g16/efffffefffffefffffeg11/e7g17/bfffff5fffffffffbg11/7fffffffff3",
  "g13/bfff2f7fff6fbbffefbbffff3fff2f7fff3f7fff6f7fff2f37ffff3fff2f37g21/3df3ffffffff5d57",
  "fbffffff57f3f865effcf5g10/15eff8ffffff7777fffffffffdf7f8g18/efffffefffffag12/bfffbafff",
  "fbg13/bffffabffffbbffffag18/bg10/eg221/"]

/-- Packed bitset 15 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask15 : Nat := sunMask% [
  "g13/df5ff75f7g11/dfffffffff5f7fffffffff7g22/7ff7g15/7g22/5g11/7g23/7g68/efffdg17/dfdg1",
  "6/efffffefffffffffddffffdg32/eg11/eg10/dcg28/cffffdfffffffeg11/dg16/eg12/eg32/7g25/eg1",
  "5/7ff7ff7ff6g14/7g43/dg105/5f7dff7g25/eeff7g29/7ffffffffeg15/dfffffdg16/dg29/ddg49/eff",
  "7f77g106/7fffffdg28/ddffffdg11/dg12/7g11/7g30/7fffff6g136/cg76/dg11/dg17/7fffffdg11/dg",
  "11/7feg15/7g22/7f7fffffdcfffffffffddfffffffffddg18/efffddffff5ffdg23/7g17/eg22/d7g16/e",
  "fffffefffffeg18/7g75/7g17/7g11/7g11/77ffff7g31/7g10/dg10/7f7fff5fffff5g11/5g11/7f7g350",
  "/"]

/-- Packed bitset 16 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask16 : Nat := sunMask% [
  "g13/dg29/dg23/dg10/7g24/dg16/ddg41/5g17/dg29/dg132/dg11/dg17/dffffdg17/5ffffff7g22/dg3",
  "4/7g41/7fffff7g17/7g43/dg87/dg23/7g29/7g29/7fffffdfdg16/dg22/dg29/ddfffffdg46/7f7g113/",
  "dg28/ddffffdg11/ddg106/7g90/dg17/dg35/dg23/dg10/ddg16/7fffffdg11/ddffffdfffff77g16/7g2",
  "2/7f7fffffdg10/ddg10/dg24/dfff7g67/dg142/7g11/7g11/7fffff7g53/7g11/5g11/5g11/7g352/"]

/-- Packed bitset 17 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask17 : Nat := sunMask% [
  "g13/dfdg15/bfdffbg30/dg35/9fdg15/dg29/bg11/5g10/ddg35/bg121/eg10/9cg10/9dg16/cffffdfff",
  "ffbg35/bfffffdfdg17/dg14/7g25/cg15/7fffff7ffeg14/7g41/dfdfffdg29/dfffffdg50/dg20/3g25/",
  "efff7g29/7fffffdffdg15/dg22/dg19/efffffffffdg50/effff7g21/7fffffbg74/effff7fffff1eg27/",
  "dcg11/aeffff4g11/7g185/cfffffdg47/dg34/9g11/bfffff7fffffdg11/dg11/7fefffffffff3fffff3g",
  "24/7fffffdcfffffffffddg22/ddg11/dffffffdg41/eg17/effffdg17/efffffeg11/eg36/dg45/bfffff",
  "7g11/bbffff7g11/7g11/3fffff3fffffbg46/dfffff75fffff5g22/777g63/bg23/bg11/bg18/bg232/"]

/-- Packed bitset 18 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask18 : Nat := sunMask% [
  "g13/bfbff3ffbffffffff7bf9ffbffffffff7fffffffffbg11/9g31/bfff9fdg17/7g20/7fffff7ff7ff7g",
  "17/dffffffff7g17/7g23/efffdg17/dfdg16/effffdcfffffffffdfffffdg29/ddddg11/eg10/94g10/bf",
  "ffdg13/cg10/bg30/6ffffbf7fffffdg17/dg14/7g25/cg15/5ff5g20/7ff7g40/dg84/bfffffdg14/5f73",
  "ff3g29/7g35/dfddg15/9g22/dg19/eg15/dg44/effff73g20/7fffffbfffff7g26/bg41/effff7fffff9e",
  "g27/dcg11/bg29/7g30/bfffff6g23/7g47/bg11/bg52/cfffffdfffffffffdfffffdg31/dg34/9fdfffff",
  "ffffbfbfff7fffff9g11/9g29/3fbfffbg10/bffbffff7fffbf9afffffbfffd9fffffffffbg13/dg15/1ff",
  "9g17/bff3ff3g17/eg17/efffff7g16/efffffeg48/dg51/7g17/7g23/77ffff7g31/3ffffffff5f57ffff",
  "ffff7ff3ff75fffff5g10/9dg58/bg17/bg18/bffffbbffffbg24/bg232/"]

/-- Packed bitset 19 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask19 : Nat := sunMask% [
  "fffffffffbfff9d9ffffbafffffffff939ffff3ffffff4fffffffff9cffffbbffffdfffffff7ffff7effff",
  "faffff7ffffff3fff99g16/df5g11/eg17/dfffffffff7g11/dfffffff7fffffeg11/7g22/eefffd5g16/5",
  "fdffff7ffff7fef7ffeffff5cg10/7fffff7fff7ff6ef7fffefffd5efff7fff7fddg11/eeg10/04fffffff",
  "ff715ffff7g11/0g10/bg11/7g13/6ffff4ffff3f7fffbg17/dddfffffeg23/dfffffffffdcg10/dffffff",
  "f7g11/eg11/7g19/afb5ff3g13/7dfffffbffbfffffeg11/7fb9ffbfffffff7fff7f7fffeffffffffdg10/",
  "bbg11/ebffffd9g17/bg28/ddg52/effef9dfffffbg17/bffbfffffaffffffffeg20/ag26/bg12/affff73",
  "ffff36g16/bff7fffefeff3g20/efffbfefffffffff7ffff72g34/0g17/3ffbfffff2fd0ff2ffcff6g11/e",
  "fffff6ff7ff7fffffffd5g30/bfbfff6fffffffffbfffffffff3fff6f2fffffafbg15/ef7fff3fffffffff",
  "afffbfbfffbfffag37/7ffffff7ff7f7fff6fb0ff7fffffffbdg14/7fffff7g13/3fff6fbdg14/bg19/1fd",
  "fffffffffbf9fef3fffef9g11/dfffef7fffff7fefefffffff1fffff3fbfffbg13/bffff7fffff18fffffb",
  "fffd9bffffbg16/ddffffdfdfff7g23/dfbfffff3g16/eeffffdfffff6ffffffeffff57g11/cg10/eg23/7",
  "7g34/effffffffbg11/bg13/bfffafbaffafbeffefbbg14/bfffffefffffffbeffffbfffefbbg14/efffff",
  "ffff3fffffbfff157g11/3faf5fffff1g11/dfffefffffff777fffffffff9dg44/bg11/bg11/bfbfffffbg",
  "29/bg232/"]

/-- Packed bitset 20 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask20 : Nat := sunMask% [
  "g13/bfbffffbafffffffff9f9ffff3ffffff6fffffffff9cfffffbg24/effff7ffffffbfff99g18/5g77/7",
  "g23/efffdg17/dfdg21/dcg30/efffddefffffffffddg12/eg10/04g10/37ffff7g11/0g10/bg25/effff4",
  "ffffbf7g22/ddg40/cg30/eg11/7g22/5g17/dg29/dg29/dg24/bffffd9g17/bg28/ddg57/9dg41/eg47/b",
  "g12/affff73ffffbeg16/bg11/3g24/bg16/7eg34/0g28/d0g40/d5g30/bfffff6fffffffffbg13/6fffff",
  "ffffbg35/bfbfffbg48/7g10/b0g10/bg35/bfffffbdg34/9fdfffffffffbfbfffbfffff9g11/dg23/9fff",
  "ffbfbfffbg18/7fffff9afffffbfffd9bg22/dffffdfdg27/dfbfffff3g17/effffdfffff6ffffffefffff",
  "7g11/eg10/eg94/bfffffbbffffbfffffbbg34/bfffffbg25/3g10/57g11/3fffffffffbg35/bg71/bffff",
  "fbg29/bg232/"]

/-- Packed bitset 21 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask21 : Nat := sunMask% [
  "fffffffffbfff9d9ffffbbfffffffffb39ffffbffffffdfffffffff9dfffffbffffdg12/7g11/7ffffffbf",
  "ffbbg16/dfdg29/dfffffffff7g11/dg168/8dg10/1dg16/cg10/bg30/5ffffbg24/ddg29/dg10/cg65/5g",
  "17/dg46/7g12/dg24/bg23/bg87/9dg41/eg60/effff7fffffbg17/bg53/7ag34/0g17/bg10/dcg29/7g10",
  "/d5g46/bg23/bg35/bfffffbg60/cg53/dg34/9fdfffffffffbg11/9g11/dg11/7fefffffffff1fffff3fb",
  "fffbg18/7fffffddfffffffffddg22/ddg10/7g23/dg25/effffdfffffeffffffeffffdg12/eg10/eg94/b",
  "ffffffeffffbeffffbbg28/beffffbfffffbg25/bfffffffffd5g12/bfff5fffff5g23/77g11/dg70/bg35",
  "/bg232/"]

/-- Packed bitset 22 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask22 : Nat := sunMask% [
  "fffffffffbfffffbffffbbfffffffffdfbffffbffffffdfffffffffddfffffbffffdg24/7ffffffbffffbg",
  "16/dfdg29/dfffffffff7g11/dg168/0dfffffffff71dg16/0g10/bg30/dffff3fffffbg18/ddg29/dg10/",
  "cg65/5ff7g14/dg26/7ffdg10/7fff7g14/dg24/bg23/bg87/9dfffffbg35/eg47/bg12/effff7g26/7fff",
  "fffff7g41/7ag34/0g20/bfffffffd0fffffcff6g17/7g13/dg47/bfffffffff3fffff2fffffag23/3g13/",
  "bfbfffbfffag37/7fffffffff7f7fffffb0ff7fffffffbdg34/3fffffbdg14/bg19/1fdfffffffffbfffef",
  "bfffefdg11/dg23/1fffff3fbfffbg18/7fffffdg11/dg23/dg34/dg25/effffdfffffeg24/eg10/eg68/b",
  "g25/bfffaffaffaffeffefbbg28/bfffffbfffffbg15/efffffffffbfffffbffff7g12/bfag384/"]

/-- Packed bitset 23 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask23 : Nat := sunMask% [
  "g13/bfbffffbbfffffffff9fbffffbg16/dfffffbbg24/bg11/3fffbbg119/eefffd5g16/dfdg21/dcg34/",
  "dfefffffffffddg23/0dg10/77g16/0g10/bg25/7fffffffffbf7fffbg18/ddg39/dcg10/dg54/5g17/dg2",
  "9/dg40/bbg11/ebffffd9g17/bg28/ddg52/effff9dg23/bg17/eg47/bg12/affff73ffff77g28/7g36/7f",
  "ffff6g34/0g17/bg10/d0g40/dg37/7fffffffffbg65/bg59/b0g10/bdg34/bfffffbdg34/9fdg15/bffff",
  "fdg11/dg23/dfffffbfbfffbg18/7fffff9bg10/9bffffbg17/dffffffdg35/bg16/eeffffdfffffeg35/e",
  "g59/eg40/bafffffeffffbbg34/bfffffbbg24/3fffffbffff57g398/"]

/-- Packed bitset 24 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask24 : Nat := sunMask% [
  "ffffffff57fffbebffff2efffffffff9f9ffff7g16/deffffbbg12/6g11/cfffffffffba7fff99dg118/de",
  "fffd5dg15/d5dffff5g16/ddcg29/efffffefffffffffdddg10/0ffffbf5ffff04ffffaffffbf7ffff5g11",
  "/0efffffcfffbg25/6fffffffffb37fffffeg15/dddg39/dc6g29/cg11/7g16/dffffb5g11/dfffffdffff",
  "fdg22/bdffffbfffffbg23/bfffffbg12/efffffd9g17/bg23/bffffddg41/dg10/effff9dg23/bg17/cff",
  "ff9g11/bg23/bafffff9g12/2ffff73ffff36g16/bg11/3g24/2g11/7fffff6ffff3g17/1fffff6fffff0f",
  "ffffeg11/dg10/d0g52/d9g18/3fffff6fffffffffbfbg17/afffbg19/3g21/bfffffbfag27/dcg11/3g10",
  "/90ffffbeffff9dffffbfffffbg23/baffff99g16/bfbg15/9fdg15/bfafff9fbfffffffff9fffffbg23/b",
  "fbfffbg18/6fffff8efffd99ffff93ffffdg16/bd9fff9ddfff9fffffff7g23/3g16/66fffbcfffff6g12/",
  "7g16/5cfffbeefffffffffbg35/bfcg10/eg29/bg11/afffffefffffbg35/bfffffbg12/7ffff57fffff7f",
  "fffbbffff57g21/bf3fffb9g54/afffbfbfffffefffffffffbfbg17/afffbfbfffbg13/ag248/"]

/-- Packed bitset 25 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask25 : Nat := sunMask% [
  "g13/beg16/dg29/bbg12/eg22/effff99dg118/defffd5dg39/dfeg35/efffffffffdddg10/9g11/5cffff",
  "eg23/0efffffefffbg59/dddg39/dfeg58/dg23/dg28/bdffffbg35/bg18/ddg17/bg23/bffffddg57/9dg",
  "89/dg12/affff7fffff7g29/3g24/ag17/effff7g23/efffff5fffffeg22/d4g52/d9g24/eg11/bg17/ag2",
  "3/bg58/eg22/b0ffffbfffffbdffffbg35/b9g54/afffffbg64/6fffffdg11/9bg27/bddfffbg49/efffbc",
  "g35/5cfffbfefffffffffbg35/bfdg52/bg11/bg41/bg17/5g17/5g22/bfbfffbg55/eg11/efffffffffbg",
  "19/efffbfffffbg262/"]

/-- Packed bitset 26 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask26 : Nat := sunMask% [
  "g13/bebffffbefffffffff9fdffff7g16/dfffffbbg12/7g11/cg15/99g120/efffd5dg15/dfdffff5g16/",
  "dfeg29/efffffefffffffffddg23/0cg11/7ffff5g11/0ffffffefffbg25/6fffffffffbf7g22/ddg41/6g",
  "29/cg11/7g22/5g17/dg28/bdg40/bg18/d9g17/bg23/bffffddg57/9dg23/bg65/bg12/affff73ffffbeg",
  "16/bg11/3g24/bg11/7fffffeg28/efffff0fffffeg11/dg10/d0g52/dg19/bfffff6g112/eg11/3g10/b0",
  "ffffbfffffbdg34/bfffffb9g34/9fdg15/bfffff9fbfffffffffdg29/bfbfffbg18/6fffff8eg10/93g27",
  "/dfdfffdg31/3g17/effffcfffff6g12/7g23/eg100/bg11/bg41/bg24/7g10/57g21/bf3fffb9g100/bff",
  "fffbg262/"]

/-- Packed bitset 27 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask27 : Nat := sunMask% [
  "ffffffffdffffbffffffbg10/9fbg27/bbg12/7g11/cfffffffffbf7fff99g119/defffd5dg15/dfdg21/d",
  "dg30/efffffefffffffffddg11/cg11/0dg11/7g16/0g10/bg25/6g34/dg40/dcg30/eg28/dg23/dg29/dg",
  "40/bg12/efffffddg17/bg28/ddg52/effff9dg41/eg47/bg12/affff77ffff3g29/3g36/7fffff6g22/dg",
  "11/0fffffeg22/d0g52/d9g24/7fffffffffbg43/7g21/bg36/eg22/b0g10/bdg34/bfffffb9g36/dg15/b",
  "g53/bg18/7fffff8g11/93g22/dffffffdg11/7g23/bg16/eeffffdfffffeg35/eg59/eg41/afffffeffff",
  "fbg41/bg24/7g11/7g398/"]

/-- Packed bitset 28 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask28 : Nat := sunMask% [
  "ffffffffdffffbeg46/bbg12/eg11/cg10/effff99g119/deffff5dg39/dfeg29/efffffefffffffffddg1",
  "1/affffbfdffffcdfffffffffbg18/0efffffefffbg25/eg10/7g64/dfeg29/eg93/bg42/efffffddg46/d",
  "dg52/effff9dg46/9g11/bg30/dg12/effff7fffff7g29/3g24/eg17/effff7g17/9fffffefffff4fffffe",
  "g22/d4g52/d9g54/eg81/dcg22/b0g10/9dg10/bg24/effff99g54/eg70/6fffffcg11/9g30/dg53/efffb",
  "cfffffeg30/cfffffeg45/bg12/eg41/ag11/bg41/bg17/5g46/b9g54/eg41/eg272/"]

/-- Packed bitset 29 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask29 : Nat := sunMask% [
  "9b8faff988efffffffcfccefffffff9d9dafabafafabaeafffffffedffffc988afffffff89caefffccafff",
  "ffffefffefcdceef998caf9f8fafcfcfefffffffcfcg15/afaeaf8f8fafff8fafaff8ffffffffaffcaf8fc",
  "effffeeafffffffeffeefcfceef9faaff9b9faf98d8afffffffffdcefc898ffbfbbafbfbaaf8f9aaffffff",
  "fa8f8ff8898afb8fcafc8daeg13/eefeefccdeff9899ef9bafaf8a8dafffffffcfccef8a8cffbaffafefee",
  "efffffff8a9ebfaffcffaaefafaafdafffffffffefafffffffeeffefceceefbaaeaf9a8fag13/cfefff888",
  "9ffb899afabaaaf88c8af9999bff8faff8888aff8fcafa8cfeg19/cceeefdccceffadfaff89cefffffffff",
  "dceff898fffc99bffbfaaffcdcfff8d8aff8f8fff899aff8fcaff8daffffdcag11/effcdfeff898afbf8fb",
  "faf8fbg13/bfafffbf99ffefefffaf89ffaf99ffaffbffff89bfaffdbfffcfffffddffffffffefffffefdf",
  "ffbf89bf9aafaf8888afffffffcfdcff888cffffffffafaeaf8888af898caff8f8ff8898efa8fcafaaeaef",
  "ffecg14/ccceffdccdef9a8faff888afffffffdfddffffffff9899afbbaeaf8888afb99fbfbff9fffbaeaf",
  "a9fcef88caefffcfefffffffeffeefccceefbaf8afba8ffff88cg10/ccffb88cffb89dffabaeffa88cffa9",
  "8effa8fcffa88effaffcffaceeffffccffffffffeffefffffffff99dff9a8fbf99fdbfffffffdfecef9998",
  "ff9c99fffffffffcccef98c8afbaffffbeeaafbcfcafbcdaefffecag13/ddceef98c8afffffffaa98effff",
  "fffefecefecccfffabbafabaaafbc88afa888ffa8f8ffa88cafa8fcefb8faefffccafffffffeefeeffddff",
  "fb889efdecfef8c8fafffffffcfccefaeaaffbc99afeffeef8e89af8c88afacfaff8cffafacfcbf8ccfeff",
  "ffcafffffffeffeffffffffbeabg20/cfceefcccdffb89dafabfeaf888faf888eafeefcfff99dbff8fcaf9",
  "fdfffffecafffffffeeffefffffff988caf9f8fafcf9aafffffffcfccefefeeffdcddefffffffcfccef999",
  "9bfa8f8ffb999ffa8fdaf99dbffffccefffffffeefeffdddfff9888afbfcfef8f8cbfffffffcfcdef8f9cf",
  "f9f9fafafaeafaf8cafcf8faffffcffff9cafaffcaf9fdfffffccafffffffeffeefcfdfff9f8cafbbbfbg1",
  "9/bbbbffffffffbbfbbg13/bbfbffbbfbbfbbffbg11/bg25/9b8faf8888afffffffcfccef8f8fffbabfffa",
  "baaaf8888af8888aff8f8ffffffffaffcaf98cbffffccafffffffeefeefccceefdccceg109/9fcfaf8ffca",
  "fffffffefccefffffff9fd9afafefaf8fc8af8fcfafbff8fffff8afeffcaf8fcaefffccag10/eefcfceefb",
  "febaf"]

/-- Packed bitset 30 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask30 : Nat := sunMask% [
  "ffffbffbg64/dg23/dffffff9ffffffag35/bg11/ag15/efffffcfefffffeg23/efffffffeffeffeg13/cd",
  "g29/cg16/cfffeg14/effffddfffffdfffffbafaffeffeg11/efcffffffbffbg13/efbfbg13/efffafffff",
  "ffffefag14/effeffaefbg25/cdefffffbfbg20/9g14/efefefeg19/ddefeffdeg37/bg17/bg17/bg11/bg",
  "23/bg11/bg59/bg38/befafffffbg15/eg13/bfffffffefefaffbg10/ebffffffffefffeg17/eg10/bffbf",
  "fbbfbg20/bffbffbbg11/bg16/bffffdg23/dg12/bg29/bfffffbg17/eg47/bffffffeg19/eg27/efeg17/",
  "efffffffffefeg21/eg10/abg13/effffffffbbfbg13/efbffff8g10/ebg14/affffffffefffffdfffffcf",
  "fffffefefffffbg13/efeg21/cfafaffdg10/efffffcfefeg27/eg25/efddfffffbbfbg20/eg11/affafdf",
  "ffffffefbg21/efbg111/efeg17/eg27/efeg27/eg13/efffffffffeffffbbg34/bffbg14/bg11/bffbg11",
  "/bg27/effffaffbg13/cfeffffbbg15/cfeffff8g10/efffbfdfefffffeg10/effffdceffffceg115/afff",
  "ffag23/bfffffbfffffffdfffbg17/afcfffefffffag11/efffffefffffff"]

/-- Packed bitset 31 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask31 : Nat := sunMask% [
  "g96/dg61/eg15/efffffffeg57/dg30/dg20/eg14/eg20/bg19/cg23/eg17/eg65/dg30/dg104/bg275/bg",
  "261/eg105/effffffdg10/eg45/eg19/efeg21/efefbffdg10/efffffffffeg53/effdg212/eg27/eg43/e",
  "g53/bg91/cg25/eg15/efffffffeg22/ceg121/ag35/bg11/bg23/eg17/eg13/"]

/-- Packed bitset 32 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask32 : Nat := sunMask% [
  "g96/dg13/ag35/bg11/ag15/efffffffeg57/ddg29/cg20/eg14/eg18/afbffeg16/cfffffffffbg13/eg1",
  "7/eg30/eg44/bg20/dg380/bg29/bfffbg57/dg169/eg29/efeg33/bg25/bg13/efbffffcg10/eg15/bg27",
  "/efeg43/efafaffdg10/efffffffffeg53/effdffffffffbg20/eg24/efbg155/eg29/eg41/eg15/bg37/b",
  "g41/bg32/eg16/eg30/eg10/eg30/eg122/ag29/bfffffbg11/bg23/efffffag25/"]

/-- Packed bitset 33 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask33 : Nat := sunMask% [
  "g226/eg13/ddg29/cg16/cfffeg14/effffdffffffdg26/efcffffffbffbg13/efbfbg13/efffag26/effe",
  "fffffbg33/bg22/9g16/efefeg23/effdeg55/bg17/bg47/bg107/bg15/eg21/efefbffbg11/bffffffffe",
  "g21/eg16/bffbg20/bffbg37/dg23/dg42/bg71/bg26/eg47/eg45/bg13/efffffffffbfbg15/bffff8g10",
  "/ebg23/eg11/dg14/bg13/eg23/efafbffdg10/efffffcg31/eg25/efddfffffbbfbg20/eg11/affafdg33",
  "/bg159/eg53/eg58/bg76/eg30/eg10/eg24/eg11/eg122/bg23/bg17/bg17/bfdg35/"]

/-- Packed bitset 34 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask34 : Nat := sunMask% [
  "g240/ddg29/dg20/eg14/effffdffffffdg26/efcfffffffffbg13/efffbg13/eg33/eg62/dg41/dg62/bg",
  "189/eg13/bfffffffefefbg23/eg21/eg43/bg61/dg141/eg27/eg53/eg25/eg11/bg13/effffffdg10/eg",
  "24/eg11/cg28/efeg21/efefbffdg10/efffffffffeg53/effdg41/eg36/eg161/eg53/eg43/bg91/cg25/",
  "eg15/eg30/ceffffceg145/bfffffbg11/bg23/eg17/eg13/"]

/-- Packed bitset 35 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask35 : Nat := sunMask% [
  "fbefag28/dbfebefeg31/efeaefffefag13/efeeeff99dafffafafffffefffffffefdg15/efaeaffffffff",
  "f8ffffff8ffffffffeffcefcfceg17/eefffffffffbaffffffeffefeeg10/effddddg27/cfcfffffffffdf",
  "dffcfdeeg14/efeefeefffffdddfffbafbffabfbfffffffefdcffdb8cfffbffbfefeeffffffffef9ebffff",
  "cffffffffeafdbg11/bg22/ebffaafag26/999ffebafafffffffdfbfbff8fag14/efcfeg19/eeeeeffcdce",
  "ffeffeffag17/bd8fffddbfffbfeeffffffff8d8fff8f8fffffffff8fcefffdfffffffeg11/effeffeffaf",
  "befffffbfffffbg22/9ffeg14/bfffffbffffffffeffdg35/9fffaafaffabeag10/cffddccffffffffefae",
  "afffffffc9cfbff8f8fffffffff8fcffeffaeg20/eeefffcddefffffeffffeeg10/dffffffffddfdfffffe",
  "effffffffdfffffffdffffffffedfcefcffeg17/eefeefeeffefdeffeag17/dfffffafffff9dffffeeg10/",
  "ceg17/cffffeeg17/eg10/9dffffffbg16/eeffffbfffffbg17/abg17/ag11/ag16/eefffffbg26/dccfff",
  "fbfbg13/e889fff8f8ffffffffe9fceffffaefffdfbg20/899effeefeffebfafffffffffdceg16/eefffff",
  "fffc88bffcfafffffffffcfcffffcfffffffag10/efffffffffebbg22/deefddddfff99dbffbfeafffffff",
  "d8fffffefcfffffffff8fcafdfffffffefag22/eafffafefffbeffffffffeffeefffeg28/bfeffffffffea",
  "ffag11/eg20/bbfbg19/efffefff9cffffffbfeffeefffffffefdffffffcffffffffeffcafffdfffffdg12",
  "/eefefffffff9cag56/bfbfffffffffbffbg11/bg26/bbffffabaafffffffeffeefffbffffbbfffebbbaff",
  "ffffffababffafaffffffffeffeag20/efeeffffffffefeeg113/bfffffbg19/dfdfbfffffbg11/bg17/bf",
  "dfdfffffffbg25/"]

/-- Packed bitset 36 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask36 : Nat := sunMask% [
  "ffffbg105/ag35/bg11/affffffeffffffffeffdffffeeg17/eg21/efeg14/ddfdg27/cg16/cffeeg14/ef",
  "eg16/affffag13/cffdfeffffbg16/efbefffffcffffffffeafdg39/aafbg26/bfffffbffbg14/ag20/eg2",
  "1/efeg11/eg46/afffff8g11/dg12/eg11/efffffeg58/bfffffbg167/eg11/dfffffffffdfdg23/dg11/c",
  "ffcffeg17/eeffeffeffffffffeag23/effffffdg35/effffeg18/eg65/ag30/eg17/eg41/bg13/eab9fff",
  "af9ffffffffebfdfffffbffffffbg27/efeg16/cg28/a8bffdfafffffffffdfcffffeg55/effdfffff9ffb",
  "g20/eg26/bg155/eg34/eg36/eg68/bg11/bg14/bg32/afag21/bg17/afefffafaffffffffeg26/eg230/"]

/-- Packed bitset 37 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask37 : Nat := sunMask% [
  "g33/dbg40/aeg19/efefeg17/efffffffeg31/affffffbffffffffeffdeffffeg18/eg22/eeg10/eg33/cf",
  "cfffffffffdffffdffeg15/effeg20/ag10/effcffdfecg20/efbefffffcffffffffeag95/eg40/eeefeg3",
  "4/eg23/8fffffbg11/ceg23/eg46/dg17/bfffffbffffffffeg108/8ffffffffeg40/eeg20/dfdg35/cefd",
  "ffeg20/eeffeg33/effffffdg35/eg59/eeg28/ag48/eg41/bg14/aaffffag11/bg47/eg13/cg27/efafff",
  "cfafffffffffcfcg59/effddfdfff9g17/afffffefdfffffffffafcffdg44/effffffffeffeefffeg28/bf",
  "effffffffebffeg55/efffeg25/effffffffeffffffffeffeeg23/efeg81/bg44/afaffffffffefffeffff",
  "ffffbg17/afafffafaffffffffeffeag23/eg229/"]

/-- Packed bitset 38 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask38 : Nat := sunMask% [
  "g33/dg69/bbfbg118/eeg44/cfcg14/cffeg15/effefeefffffdddfffffffffag12/dcffffcdfffbg16/ef",
  "9efffffcfffffffffag71/ddg15/dffffffdg59/ag18/dffffddg17/dg16/bg32/effaffeg11/bg22/bg23",
  "/bg57/eg59/affffffffeg20/eefffffdfeg10/eeg59/efeffeg18/efffffeffeffeg21/dfffffefffff9d",
  "g16/ceg23/eg28/9dg24/eg10/bg17/ag48/eg33/cfffffbfbg14/a8ffffag11/bffffffffeg26/a9g10/e",
  "ffag38/efafffcfafffffffffeg35/efbg22/dffffdddffff9g16/8fffffeg11/affffdg44/eg11/eefffe",
  "g28/bfefffffffffaffag32/bffbg19/efffefffdg21/efdg19/ag23/efefffffffbfbg56/bfbg57/afaff",
  "ffffffeffefffffffffbg17/efafffafbg12/bg20/eg11/eg184/dg35/"]

/-- Packed bitset 39 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask39 : Nat := sunMask% [
  "g103/bffbg116/effeg44/cg16/cg18/efffffefffffddg10/abfbg15/effffbffbg13/efbfbg13/eaffbg",
  "35/bg32/bbg15/dfbffff9g16/efcfeg23/effddg121/bg55/eg49/bfbg14/dcg21/cbcfbff9g11/bfffff",
  "fffeg21/efffffdg131/dfffffefffff9g17/cg23/eg29/9g25/eg117/bfbg14/a9ffff8g10/ebffeg32/d",
  "dg13/bg41/bffdg72/dffffddffff99g15/defffffeg11/affffdg165/efffdg23/dg23/dg19/effffffff",
  "f9fbg56/bg59/ag23/bg17/afffffag10/efffbg20/eg11/eg164/bg17/bfdg35/"]

/-- Packed bitset 40 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask40 : Nat := sunMask% [
  "g61/bbbbfffffffbbg22/dfdfffbbbfbg118/eeg44/cfcg32/eefeefceffffdddfffffffffefafafffffff",
  "ffdcefffcdfffbffbg13/8f9efffffcffbbffbfaaffag19/eeffffdfdfffbfffag32/99g15/9f9ffff9fag",
  "14/abefeg22/effdfcfefffffffffbfeg20/dg17/8fffff9fffffbbfbffbffbffeg23/effeg13/efefbg46",
  "/bffffd9ffeg23/eg23/afafag37/8f8ffff9ffff99ffffffffafbbffeg19/efefffdfcfeg10/aag21/bbb",
  "g13/bfbg15/affeefaefag14/effeeffffeefbeffafffffffffbg11/dfffffeffff99g15/edcfffffffffb",
  "bbfffffffffaeeg28/99g24/deffdfdfffdfbg15/9f8fffag11/efefffffbg24/eff8g29/ccffffbbbbg14",
  "/889fff8f8ffb9ddbfaaffefbafaeg14/efeffffffffb89g13/ag10/eg27/ef8fffffbfffffffffeg35/eg",
  "24/dfffffddffff9g22/efffffbddfffag34/bg13/beg10/dcffffeffffdg17/99dfff8fefffdfdfffaffa",
  "g32/8ffafffffffafefbfffffffefffefffdg21/ef8ffffffeffff9fbfaffeafbg17/effeefffffffbf8fb",
  "g56/bfbffbbfbbg49/effeffffffffeffeg29/efffeg10/effefffeg17/efefffffffffeg133/dg11/bg29",
  "/9bfffffbfbg23/dg11/"]

/-- Packed bitset 41 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask41 : Nat := sunMask% [
  "g226/eg44/cg34/eeffffdefffffddg11/bfafffffffffdfeffffffffbffbg13/efbg15/ebffag19/eefff",
  "fffdfffffffbg32/99g17/bffff9g16/efefeg27/dg34/dg23/9g11/bffbg47/bg55/eg49/bfag37/efeff",
  "ff9g20/eg21/efffffdg131/dg10/d9g15/eg23/eg30/d9g25/eg110/dcfffffbfbg15/affff8g11/bffeg",
  "20/eg11/cdg13/ag117/dfffffdfffff9g22/eg11/ag174/dg23/eg53/9g58/bg118/eg219/bg25/dg11/"]

/-- Packed bitset 42 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask42 : Nat := sunMask% [
  "g61/bbfffffffffbg30/bbg120/eg45/dfcg35/efffffffffddg11/bg11/dcffffcdfffbg16/8f9efffffc",
  "ffbbffffbag23/eg71/9fag14/bg66/dg29/bfffffbg97/bffffddg116/bg25/efffffdg12/eg62/effeg1",
  "7/efffffffffeg24/dfffffeg22/dcg52/d9g36/bg17/ag23/bg57/dcfffffbg16/88ffff8fffff9dfffbb",
  "ffffbg18/eg11/89g52/efafffffbfffffffffeg35/eg24/dfffffddffff9g22/efffffbddfffag49/eg11",
  "/cffffeg28/afefffffffffag35/ag10/bg11/efffffffdg21/ef9g11/9fffbg37/9g58/bfbffbbg55/eff",
  "ffffffeffeg29/eg272/"]

/-- Packed bitset 43 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask43 : Nat := sunMask% [
  "g271/dg47/ddg11/bg11/dg10/bg18/9g10/bg101/dg17/bg30/dg70/bg102/dg100/dg17/bg30/dg53/bg",
  "77/dg28/ddg52/d9g136/ddffffbg17/b9ffffdfffff9dffffbfffffbg29/99g131/dg11/9g28/bdffffbg",
  "71/dg18/dffffdfffffdg41/dg54/bg11/bg41/bg64/bg370/"]

/-- Packed bitset 44 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask44 : Nat := sunMask% [
  "g271/dg34/efffffdffffffddg23/dfeffffffffbffbg13/ef9g10/bffbfefffag19/eeffffffdfffffffb",
  "g51/9ffffdg16/efffeg27/dg58/dg11/bffbg103/eg23/eg72/dffffdg15/eg27/dg35/bg17/bg77/dg10",
  "/99g17/dg52/99g28/dfffffdg23/eg11/eg35/8g29/cdffffbbfbg15/9ffffcfffff9dfbffaffeg32/cdg",
  "131/dg11/9g22/efffffbdg201/eg55/bg64/bffbg367/"]

/-- Packed bitset 45 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask45 : Nat := sunMask% [
  "g241/ddg27/edg16/dg17/eeffffdedffffddg23/dfeffefffffbffbg13/efbfffeg11/efffag19/eeffff",
  "fedfeffaffbg21/eg10/d9g17/bffff9g11/bffffefcfeg20/dffefffcg10/bg47/9g11/bffbg26/dg36/e",
  "g27/eg11/efffffffdg15/eg15/bffffffffbbg17/cg21/efaffffbg18/efeg19/ddcffffddg11/bg11/dg",
  "10/99fbg15/bg21/dfdg21/dfdffffbg35/9g16/eg23/eg30/9g26/effffffffdg23/bg11/effefffffeg2",
  "6/8g12/bg11/efeffccffffbbfbg15/affffdg11/affeg20/eg11/ccg11/bg17/eg21/efffffedg10/efff",
  "bfcfdg29/ag23/cffffccffffd9g17/eg16/affffdg31/ag119/bg17/dfffffdg17/eg23/dg29/8g58/bg7",
  "2/eg29/eg15/eg23/efffffffefffffeg145/bg13/eg21/afcfffeg17/eg11/bf"]

/-- Packed bitset 46 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask46 : Nat := sunMask% [
  "g241/ddg28/dg34/eeffffdfdffffddg23/dg10/bffbg13/eg17/efffag26/effeffaffbg56/9g250/eg15",
  "/bg27/eg21/efeg47/eg29/dg10/bdg63/dfdg40/bg16/eg54/bg74/eg68/bffbg20/dg11/ag23/eg11/cd",
  "g29/eg21/effffffdg10/eg61/dffffddfffffdg71/eg137/dfffffdg17/eg53/cg58/bg102/eg47/effff",
  "feg181/ag23/eg13/"]

/-- Packed bitset 47 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask47 : Nat := sunMask% [
  "g241/dg29/dg16/dg17/eeffffdefffffddg23/dfeffffffffbffbg13/efbg15/efffag19/eefffffeffef",
  "ffffbg33/bg17/bffff9g16/efcfeg20/dffefffcg58/9g11/bffbg26/dg76/eg39/bfffffffffbg17/cg2",
  "1/efaffffbg20/eg19/ddcfffffdg11/bg11/dg10/99fbg15/bg21/dfdg23/dg40/9g16/eg23/eg30/9g26",
  "/eg93/bg13/effffffffbbfbg15/bffffdg11/affeg20/eg11/cdg51/efffffeg11/efffffcfdg29/ag23/",
  "dfffffdfffff9g39/dg169/dg23/eg23/dg29/8g58/bg338/bfdg35/"]

/-- Packed bitset 48 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask48 : Nat := sunMask% [
  "g241/dg28/edg34/efffffdfdffffddg23/dfeffefffffbffbg13/efbg15/efffag19/eefffffedfeffaff",
  "bg51/bffff9g16/efffeg27/dg58/dg14/bg26/dg64/eg11/eg23/eg15/bg51/bffffbg20/eg19/dddffff",
  "fdg23/dg10/99g17/bg47/dffffbg35/9g16/eg23/eg30/9g26/effffffffdg23/bg11/eg35/8g29/cdfff",
  "fbbfbg15/bffffdg11/affeg32/cdg131/dg11/9g287/bg397/bg37/"]

/-- Packed bitset 49 in the quad geo1r07pos y certificate. -/
noncomputable def certificateQuadGeo1R07PosYMask49 : Nat := sunMask% [
  "g270/eg35/eeg36/dg10/bffbg13/efffffeg11/efffag19/eefffffeffeffaffbg56/9g11/bg95/dg14/b",
  "g26/dg64/eg11/eg23/eg15/bg98/ddfffffdg23/dg10/9dg65/dg40/9g16/eg54/9g35/dg23/bg11/eg35",
  "/9g35/bffbg20/dg11/ag35/cdg51/efffffeg11/eg61/dfffffdfffffdg685/ag23/eg13/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R07PosYMask0
private noncomputable def m2 : Nat := (sunMask% ["g2160/"])
private noncomputable def m3 : Nat := (sunMask% ["g2160/"])
private noncomputable def m4 : Nat := certificateQuadGeo1R07PosYMask1
private noncomputable def m5 : Nat := (sunMask% ["g2160/"])
private noncomputable def m6 : Nat := (sunMask% ["g2160/"])
private noncomputable def m7 : Nat := (sunMask% ["g2160/"])
private noncomputable def m8 : Nat := certificateQuadGeo1R07PosYMask2
private noncomputable def m9 : Nat := certificateQuadGeo1R07PosYMask3
private noncomputable def m10 : Nat := certificateQuadGeo1R07PosYMask4
private noncomputable def m11 : Nat := (sunMask% ["g2160/"])
private noncomputable def m12 : Nat := certificateQuadGeo1R07PosYMask5
private noncomputable def m13 : Nat := certificateQuadGeo1R07PosYMask6
private noncomputable def m14 : Nat := (sunMask% ["g2160/"])
private noncomputable def m15 : Nat := certificateQuadGeo1R07PosYMask7
private noncomputable def m15c0 : Nat := certificateQuadGeo1R07PosYMask8
private noncomputable def m16 : Nat := certificateQuadGeo1R07PosYMask9
private noncomputable def m17 : Nat := certificateQuadGeo1R07PosYMask10
private noncomputable def m18 : Nat := certificateQuadGeo1R07PosYMask11
private noncomputable def m19 : Nat := certificateQuadGeo1R07PosYMask12
private noncomputable def m20 : Nat := certificateQuadGeo1R07PosYMask13
private noncomputable def m21 : Nat := certificateQuadGeo1R07PosYMask14
private noncomputable def m22 : Nat := certificateQuadGeo1R07PosYMask15
private noncomputable def m23 : Nat := certificateQuadGeo1R07PosYMask16
private noncomputable def m24 : Nat := certificateQuadGeo1R07PosYMask17
private noncomputable def m25 : Nat := certificateQuadGeo1R07PosYMask18
private noncomputable def m26 : Nat := certificateQuadGeo1R07PosYMask19
private noncomputable def m27 : Nat := certificateQuadGeo1R07PosYMask20
private noncomputable def m28 : Nat := certificateQuadGeo1R07PosYMask21
private noncomputable def m29 : Nat := certificateQuadGeo1R07PosYMask22
private noncomputable def m30 : Nat := certificateQuadGeo1R07PosYMask23
private noncomputable def m31 : Nat := certificateQuadGeo1R07PosYMask24
private noncomputable def m32 : Nat := certificateQuadGeo1R07PosYMask25
private noncomputable def m33 : Nat := certificateQuadGeo1R07PosYMask26
private noncomputable def m34 : Nat := certificateQuadGeo1R07PosYMask27
private noncomputable def m35 : Nat := certificateQuadGeo1R07PosYMask28
private noncomputable def m36 : Nat := certificateQuadGeo1R07PosYMask29
private noncomputable def m37 : Nat := certificateQuadGeo1R07PosYMask30
private noncomputable def m38 : Nat := certificateQuadGeo1R07PosYMask31
private noncomputable def m39 : Nat := certificateQuadGeo1R07PosYMask32
private noncomputable def m40 : Nat := certificateQuadGeo1R07PosYMask33
private noncomputable def m41 : Nat := certificateQuadGeo1R07PosYMask34
private noncomputable def m42 : Nat := certificateQuadGeo1R07PosYMask35
private noncomputable def m43 : Nat := certificateQuadGeo1R07PosYMask36
private noncomputable def m44 : Nat := certificateQuadGeo1R07PosYMask37
private noncomputable def m45 : Nat := certificateQuadGeo1R07PosYMask38
private noncomputable def m46 : Nat := certificateQuadGeo1R07PosYMask39
private noncomputable def m47 : Nat := certificateQuadGeo1R07PosYMask40
private noncomputable def m48 : Nat := certificateQuadGeo1R07PosYMask41
private noncomputable def m49 : Nat := certificateQuadGeo1R07PosYMask42
private noncomputable def m50 : Nat := certificateQuadGeo1R07PosYMask43
private noncomputable def m51 : Nat := certificateQuadGeo1R07PosYMask44
private noncomputable def m52 : Nat := certificateQuadGeo1R07PosYMask45
private noncomputable def m53 : Nat := certificateQuadGeo1R07PosYMask46
private noncomputable def m54 : Nat := certificateQuadGeo1R07PosYMask47
private noncomputable def m55 : Nat := certificateQuadGeo1R07PosYMask48
private noncomputable def m56 : Nat := certificateQuadGeo1R07PosYMask49

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [7, 17096, 17113, 19376, 38711, 50281, 46021, 31237, 5563, 54187, 134175, 25181, 55410, 33746,
    25431, 21551, 33863, 60703, 13822, 55764, 46076, 134144, 110173, 134192, 141057, 25513,
    141668, 55739, 22450, 529, 54530, 31625, 115514, 136421, 6768, 135077, 19834, 134837, 155373,
    105229, 61100, 86693, 134275, 134848, 39756, 25906, 147820, 49362, 90518, 118964, 86579, 6863,
    130793, 72146, 97660, 149293, 852, 25899, 30105, 34663, 46360, 191956, 53245, 80649, 39648,
    154486, 130749, 54039, 196811, 198855, 86511, 797, 19815, 39144, 130826, 101469, 103756,
    49430, 86993, 63094, 1247, 50956, 166496, 134400, 38938, 61212, 54049, 119537, 97638, 1268,
    688, 18019, 1593, 47253, 166544, 147832, 166518, 86752, 53146, 114088, 131370, 30171, 35768,
    82011, 114127, 121805, 102143, 40375, 111913, 96270, 7270, 22497, 147872, 35733, 166620,
    119782, 87022, 98986, 1312, 115541, 162776, 101697, 47754, 22706, 125819, 54399, 125935,
    41633, 53261, 35417, 41744, 114189, 149554, 95803, 52560, 35459, 121358, 96353, 41233, 178488,
    9244, 36544, 15861, 18301, 128173, 134390, 112083, 27287, 134330, 105401, 97886, 15207,
    105507, 109206, 140283, 67958, 9049, 56796, 109273, 92849, 66228, 9537, 35973, 41774, 143786,
    67263, 176843, 154698, 153809, 145930, 57129, 115829, 56893, 36115, 206513, 17895, 101862,
    165447, 141289, 85072, 79504, 50512, 24767, 166598, 79562, 80056, 79589, 166714, 191937,
    15719, 82053, 94792, 153796, 20671, 150575, 119808, 137605, 90152, 147948, 8424, 36429,
    109240, 66346, 24625, 103992, 18194, 101593, 68977, 27200, 35608, 175609, 30056, 30309, 41436,
    87630, 90194, 153317, 166662, 82098, 9625, 158066, 161236, 86260, 77501, 144215, 145151, 9778,
    142142, 57597, 189805, 214263, 3366, 82867, 189828, 99208, 118260, 193324, 136217, 88083,
    53705, 204141, 193095, 136521, 52003, 190632, 197294, 82941, 69900, 178596, 27844, 169276,
    158100, 191004, 99489, 222078, 127495, 166837, 204941, 217384, 202813, 183950, 149196, 199188,
    88334, 205250, 198711, 121047, 138213, 134620, 112559, 213528, 140157, 93565, 109585, 148119,
    202843, 154438, 146629, 129695, 219319, 4071, 125525, 28286, 10794, 167094, 116794, 136868,
    88683, 167104, 116865, 96661, 74486, 167189, 130644, 185336, 90720, 138564, 202183, 16457,
    83755, 89085, 115142, 144302, 215880, 167356, 167363, 21371, 221409, 83875, 219660, 167381,
    141104, 83912, 152177, 44623, 177822, 136308, 102950, 77673, 12001, 173733, 174249, 222185,
    135522, 147165, 165060, 173883, 211470, 23223, 172924, 107843, 129175, 100538, 190363, 12302,
    222850, 75683, 198394, 86460]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, 2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat := [5490]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 20 m2 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [5490]
private theorem eq3 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (3, 4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [49163, 5550, 55384, 78106, 5604, 50863, 76460, 134221, 103669, 97286, 180214, 32516, 67573,
    31321, 120914, 60487, 110183, 92348, 17429, 76643, 49382, 274, 130776, 23589, 6004, 67918,
    35022, 30888, 148477, 96767, 130926, 54674, 14131, 164685, 31803, 62987, 95479, 154528,
    195794, 91576, 167852, 6791, 1076, 56059, 208714, 78919, 14353, 1615, 141785, 47308, 8293,
    6076, 5908, 49322, 51065, 19665, 52927, 193422, 94728, 51263, 19993, 7219, 21717, 111740,
    20550, 24025, 102391, 97552, 1066, 59620, 145283, 92768, 167930, 87344, 134444, 119616, 32020,
    32035, 121630, 164844, 15643, 149891, 69158, 22837, 124265, 72942, 154276, 71852, 54919,
    30250, 36197, 8057, 51819, 207761, 120986, 41992, 166157, 134510, 8859, 103876, 96099, 80588,
    168563, 39111, 76863, 52882, 39897, 104574, 87341, 105606, 129997, 20534, 136030, 121841,
    81736, 15734, 69128, 129591, 67942, 41102, 114854, 7971, 131683, 72906, 8454, 47867, 57079,
    105521, 27439, 9582, 36055, 126050, 164865, 153824, 141900, 150786, 54956, 197922, 78023,
    41982, 166142, 139943, 57240, 86841, 98962, 82798, 132039, 198535, 57730, 184952, 27704,
    102592, 99297, 123133, 174491, 219385, 3528, 94954, 192465, 169295, 221954, 178695, 204847,
    218660, 128670, 164929, 10365, 16156, 3851, 55231, 116603, 16257, 79626, 112644, 169510,
    36866, 163707, 212221, 174703, 161305, 103476, 48582, 104946, 156516, 100117, 24848, 151995,
    168678, 122423, 214219, 11747, 11811, 170009, 213089, 124539, 104282, 175184, 124556, 122506,
    136326, 188459, 44777, 220532, 133574, 168758, 129213, 96120]
private theorem eq4 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, 4, 1) (1, 0, 1) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [5490]
private theorem eq5 : m4 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (3, 8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [5490]
private theorem eq6 : m4 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (3, 8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [5490]
private theorem eq7 : m4 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, 8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 20 m7 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [26, 46002, 32470, 5574, 13679, 81628, 22081, 153568, 29755, 46260, 31062, 119, 81771, 13748,
    19457, 25559, 471, 150019, 46481, 206481, 22156, 29808, 127395, 154619, 150230, 97499, 303,
    113795, 96706, 92516, 134185, 39033, 18015, 34148, 148360, 125075, 102264, 35556, 52498,
    31669, 31910, 31783, 71705, 34598, 46332, 17984, 97602, 25986, 134313, 97867, 1669, 126981,
    1849, 103962, 20583, 95728, 143715, 27449, 30200, 61505, 30221, 173567, 119944, 105718, 30256,
    53409, 131268, 149716, 204906, 124806, 10134, 216796, 91970, 4658, 143994, 176412, 178288,
    191201, 165285, 188821, 165790]
private theorem eq8 : m4 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [45993, 26, 32470, 49163, 5574, 55384, 46002, 13679, 67573, 50863, 29808, 31062, 22081, 31321,
    29755, 180214, 55754, 77931, 46393, 471, 120914, 483, 154619, 206481, 17429, 303, 150019,
    103654, 39562, 149852, 81771, 134185, 97386, 25787, 130926, 167826, 72044, 91576, 134221,
    81169, 49380, 22805, 52498, 76643, 55798, 164685, 46481, 154528, 195794, 67918, 23589, 35022,
    95479, 113795, 31669, 31910, 54674, 5908, 39033, 134313, 34148, 187393, 141785, 51263, 97867,
    104574, 60599, 19993, 92387, 96688, 207831, 78023, 2217, 153306, 130814, 52882, 71705, 34598,
    17985, 136566, 56541, 145283, 92516, 39897, 14565, 96793, 21717, 49800, 145974, 1724, 157499,
    136022, 121630, 1849, 78311, 15643, 20583, 95728, 112238, 22837, 141265, 69290, 73032, 73482,
    120010, 8859, 105785, 103876, 8894, 153606, 86841, 149716, 204906, 136641, 124806, 221954,
    198767, 210616, 10149, 222139, 178695, 146481, 222865, 128288, 128662, 216796, 55349, 4658,
    170009, 75159, 143994, 124539, 176412, 178288, 165611, 216625, 220532]
private theorem eq9 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, 4, 3) (1, 0, 1) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [5550, 124667, 158135, 19367, 19423, 159, 60, 76460, 153575, 47703, 23934, 62540, 136916, 5678,
    90771, 56031, 987, 39070, 56079, 149519, 31543, 5716, 1089, 38902, 96554, 62918, 1284, 15511,
    72207, 31977, 39570, 68797, 7219, 159646, 40812, 69033, 168563, 169295, 181027, 11811, 83958,
    180714, 133489]
private theorem eq10 : m9 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (3, 8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [5490]
private theorem eq11 : m9 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (3, 8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [5550, 19367, 96767, 159, 119, 46260, 119154, 274, 21578, 25559, 148477, 78919, 18015, 127395,
    78106, 90771, 38902, 51065, 56079, 149519, 81484, 120986, 41982, 168563, 53617, 22099, 17972,
    14131, 31783, 34573, 96554, 62918, 6791, 52927, 39570, 7219, 27405, 40751, 166142, 120031,
    149444, 192465, 169295, 218660, 16156, 3851, 95980, 11811]
private theorem eq12 : m9 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, 8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 20 m12 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [19402, 18773, 124667, 19367, 103669, 76460, 159, 46260, 119, 19423, 17250, 21578, 18015,
    119154, 127771, 90771, 56031, 46742, 51065, 149519, 81484, 17972, 34573, 62918, 15511, 39570,
    147916, 81930, 96819, 121841, 27405, 120031, 53617, 66729, 95980]
private theorem eq13 : m9 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, 8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [5490]
private theorem eq14 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, 2, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [13535, 136482, 55384, 17186, 38737, 17226, 22551, 25468, 25489, 52498, 33785, 54191, 153568,
    33730, 25431, 49250, 17302, 46076, 110169, 307, 5764, 17955, 141057, 13869, 76508, 130776,
    71986, 61157, 25559, 19564, 19543, 81174, 39686, 1247, 39111, 91319, 95479, 1046, 33217,
    34412, 47180, 148967, 101283, 96706, 80235, 194033, 6735, 20052, 14274, 97566, 38902, 54039,
    79129, 110183, 6855, 25805, 56000, 119483, 189693, 62964, 161113, 92323, 21970, 46486, 62920,
    5939, 39148, 25922, 39804, 76774, 80649, 18841, 80273, 25906, 39333, 26030, 52531, 39732,
    19916, 85023, 30804, 95236, 61082, 6426, 68645, 198855, 162229, 97571, 76673, 19735, 55981,
    101216, 6481, 130926, 19665, 6308, 22489, 39007, 46328, 14011, 34249, 130836, 17984, 60865,
    61886, 145335, 878, 14131, 51171, 34847, 154327, 104760, 24420, 31870, 159385, 55546, 111726,
    168503, 125648, 59900, 141742, 1470, 87410, 125946, 126981, 165166, 162485, 20150, 140373,
    119616, 7740, 166730, 36343, 86798, 102177, 68759, 72732, 17836, 115302, 30000, 68801, 7851,
    98206, 153941, 171996, 111767, 35343, 56692, 112202, 140283, 36387, 112219, 52685, 53518,
    15825, 55582, 148744, 161161, 161205, 20869, 164793, 14819, 63796, 80056, 90824, 78493, 1618,
    22703, 111913, 60604, 96873, 125377, 57007, 96315, 1454, 46852, 113949, 7395, 150508, 124515,
    80791, 67857, 26440, 15075, 122750, 145619, 143743, 41711, 195832, 78384, 24592, 73345,
    153838, 27196, 2753, 36175, 183832, 8636, 179544, 197137, 124775, 157547, 71019, 143799,
    79475, 150917, 73023, 134479, 114238, 166142, 171191, 64277, 102422, 8148, 121408, 166594,
    90698, 193426, 48079, 104736, 22200, 36301, 166714, 24050, 21693, 144979, 87425, 1312, 110639,
    166544, 7219, 178443, 67754, 161808, 32035, 66134, 179369, 24583, 115754, 129591, 78375,
    91345, 155760, 99040, 2043, 96282, 2679, 53520, 32788, 35529, 41317, 92733, 196817, 41913,
    71037, 119984, 18271, 26527, 103439, 111599, 103348, 73852, 163112, 158066, 42236, 24802,
    86261, 32268, 137153, 143636, 105467, 15668, 69111, 62171, 33605, 17914, 78021, 92917, 119973,
    41992, 73824, 112083, 139943, 69366, 141964, 109375, 159677, 146113, 87873, 131951, 192288,
    174956, 87981, 172048, 99224, 42562, 172076, 174008, 137870, 198174, 157676, 172108, 190752,
    175626, 3595, 94963, 197842, 116309, 10104, 192465, 151171, 172182, 161683, 172195, 158564,
    189938, 189953, 172282, 16177, 123273, 99701, 43236, 202078, 121036, 196018, 71318, 140157,
    148105, 172399, 96003, 74017, 43621, 160129, 58097, 160149, 136479, 86513, 202549, 172454,
    220093, 148548, 124837, 176753, 4470, 213015, 4497, 118325, 110965, 172512, 142699, 208099,
    102804, 4609, 16372, 130646, 171328, 202872, 158121, 48553, 172629, 74576, 172650, 16429,
    74688, 83644, 179978, 117136, 160399, 21262, 4792, 169861, 88931, 95069, 169917, 151891,
    158923, 91280, 171347, 172678, 105023, 162341, 196920, 75007, 215774, 172713, 44251, 58459,
    83791, 162356, 152062, 163928, 115153, 107611, 75266, 172768, 172789, 100240, 28878, 190914,
    136324, 179944, 84065, 172841, 172860, 92058, 190317, 160715, 154137, 75424, 107694, 215086,
    117378, 44784, 172911, 12207, 212511, 29053, 164260, 152345, 222893, 209659, 75591, 107895,
    123882, 22278, 222850, 37904, 89467, 144901, 130209, 212124, 107946, 173161, 78678, 75887,
    100767, 173225, 170322, 189313, 70201, 208976, 79852, 66770, 65146, 76035, 70328, 70347,
    59308, 196673, 84620]
private theorem eq15c0 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [173321, 68424, 19325, 143452, 100861, 162435, 141055, 76167, 29435, 173328, 166297, 120731,
    30661, 162566, 141473, 77811, 173400, 173430, 171837, 215133, 117884, 218632, 84771, 110581,
    13240, 173446, 29548, 221361, 198813, 173459, 173500, 89995, 13432, 180984, 124506, 214868,
    108829, 188110]
private theorem eq15c450 : m15c0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [26, 31237, 5550, 49163, 19376, 19402, 50864, 32516, 13808, 23753, 22300, 33880, 111236, 50863,
    97286, 67573, 274, 114679, 103669, 22099, 5604, 76517, 55737, 78106, 29833, 122208, 529,
    103649, 101418, 144410, 147784, 556, 6833, 34738, 54593, 6782, 49357, 97499, 103723, 35022,
    6004, 104627, 97660, 193422, 72163, 140055, 110767, 34573, 62987, 91576, 6791, 139930, 1066,
    1076, 14242, 49322, 67637, 191956, 51065, 34921, 64041, 24025, 8057, 121369, 62033, 67918,
    46308, 1212, 130826, 6340, 52927, 191308, 210961, 8293, 128455, 144463, 98218, 173567, 54919,
    36544, 8122, 120986, 114283, 79589, 81187, 63094, 60487, 149006, 19628, 59620, 53050, 33307,
    54132, 85860, 8984, 46825, 126950, 168518, 202475, 32071, 109061, 161142, 103982, 56870,
    98712, 63575, 2742, 2088, 73412, 35556, 173842, 104003, 40796, 40829, 18301, 134390, 120146,
    18332, 18340, 68771, 150081, 25899, 97886, 21706, 128403, 126943, 92378, 26216, 14736, 35807,
    114113, 145830, 120047, 72622, 129944, 32923, 115653, 101817, 63607, 27200, 126095, 51800,
    206513, 131268, 153855, 69254, 101846, 101862, 82420, 103551, 120010, 57185, 101944, 113924,
    73555, 24748, 103872, 131631, 40885, 47657, 68126, 162307, 124298, 103919, 3293, 106045,
    42585, 219387, 103570, 3746, 104854, 121289, 173641, 43261, 169479, 166901, 134620, 18433,
    163707, 116794, 212221, 161699, 116865, 219341, 167126, 188846, 91970, 222905, 185336, 112821,
    206086, 44041, 80115, 104280, 165578, 179358, 177163, 124883, 44718, 173027, 182516, 29079,
    94498, 65368, 221519, 216393, 126755, 12869, 206928, 188260, 89892, 173791, 183284, 113576,
    173954, 173817, 134069, 122614, 220231, 215441, 118065]
private theorem eq16 : m15 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [7, 17113, 38711, 22095, 110462, 76460, 25181, 55764, 187374, 76536, 134223, 55410, 206481,
    61100, 25513, 86993, 49343, 149293, 134837, 134249, 136421, 52882, 31803, 32633, 86766,
    150177, 184677, 171056, 145283, 15643, 20338, 33746, 141668, 19815, 130793, 30105, 54674,
    23589, 5908, 61212, 50931, 72146, 54124, 49519, 54399, 54856, 191873, 32020, 121630, 178321,
    40627, 154288, 30256, 20376, 197942, 197922, 134330, 35660, 116254, 191004, 203122, 174703,
    11214, 48582, 74805, 100117, 120477, 5060, 18547]
private theorem eq17 : m16 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 20 m17 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [54001, 38711, 33714, 53198, 97313, 110462, 25442, 5708, 134837, 13688, 17948, 49456, 76537,
    183422, 134223, 33960, 137024, 134249, 55705, 125758, 97434, 171050, 40001, 96935, 31803,
    34192, 183463, 25513, 55451, 820, 34525, 38976, 39281, 120876, 67800, 49519, 124187, 97708,
    56676, 92755, 35660, 33746, 130793, 34381, 30105, 150051, 52882, 134402, 5895, 38971, 35037,
    145283, 135109, 135744, 111730, 25311, 148003, 181697, 57129, 154288, 63537, 68979, 197922,
    104821, 47992, 134330, 8168, 42028, 2926, 50632, 191402, 187641, 27976, 116848, 28603, 167232,
    107242, 100117, 160937, 174596, 166347, 171578, 222476, 218349]
private theorem eq18 : m16 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [144119, 53198, 31062, 110462, 134837, 59576, 25442, 25181, 17948, 49287, 5708, 76537, 13688,
    18760, 39857, 55705, 145739, 25727, 61100, 29853, 165629, 358, 96935, 125744, 171056, 13780,
    49456, 101364, 171050, 101321, 77123, 134402, 38976, 14371, 39281, 6255, 67800, 125778,
    183463, 97708, 98625, 129578, 72830, 154288, 92755, 56910, 34381, 5895, 38971, 61212, 15534,
    39033, 135109, 56587, 92666, 1764, 17790, 166379, 174802, 35817, 17666, 7078, 148013, 181697,
    67040, 15180, 81986, 122171, 61505, 20338, 20376, 197942, 197922, 41446, 171214, 2926, 49983,
    174664, 172218, 37033, 220825, 52181, 202591, 174041, 31423, 172878, 160937, 52740, 127306,
    45854, 218349, 70687, 125282]
private theorem eq19 : m16 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, 8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [7, 17086, 38711, 49287, 22095, 140018, 119, 25442, 134837, 55410, 187374, 76537, 150019, 86993,
    49456, 61100, 31062, 34524, 29808, 86579, 86766, 33746, 358, 52882, 15534, 32633, 34148,
    145283, 191873, 121630, 197942, 60101, 13679, 136421, 19815, 23589, 38971, 39033, 50931,
    54124, 49519, 135109, 1764, 131389, 178321, 35148, 78311, 78325, 30256, 82332, 2861, 98914,
    42028, 2926, 191396, 174664, 33009, 10320, 175849, 174509, 83349, 88645, 207240, 174703,
    37033, 202591, 174041, 77673, 176452, 75603]
private theorem eq20 : m16 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, 8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [5550, 81627, 50864, 31465, 13688, 17948, 76537, 18760, 49456, 134249, 157469, 53198, 60992,
    23753, 55643, 33880, 32516, 55705, 71888, 121745, 126876, 59576, 114679, 55724, 33960, 5708,
    25442, 153198, 33893, 29853, 86114, 274, 348, 183422, 137024, 139930, 67637, 67914, 55451,
    77182, 96935, 14371, 122208, 131005, 39857, 183463, 49266, 111509, 6004, 6768, 39821, 6500,
    6791, 92195, 29887, 54102, 134862, 38971, 62987, 529, 104651, 101321, 39381, 76598, 81187,
    34738, 49322, 1212, 51053, 144197, 400, 101262, 59620, 81494, 111252, 67800, 38976, 556,
    39281, 101353, 166356, 171050, 171056, 72337, 150081, 14125, 13939, 988, 820, 67586, 33983,
    91576, 78095, 40001, 8057, 34381, 1066, 134402, 96545, 147784, 23579, 54593, 139306, 157446,
    101992, 47198, 51562, 78947, 85860, 195448, 40627, 72419, 119793, 148003, 98218, 77956, 63849,
    41102, 56751, 63537, 197922, 67312, 92254, 2248, 68771, 25899, 63094, 17381, 34525, 150051,
    49675, 5895, 35037, 19628, 130826, 191934, 104574, 54132, 135744, 57010, 119606, 86620,
    108925, 22913, 98625, 17790, 40973, 56488, 181697, 144463, 15145, 81986, 103982, 47397, 73186,
    150575, 67942, 7971, 9057, 145396, 109305, 154288, 68979, 73412, 197942, 23102, 104821, 85180,
    82492, 42028, 2926, 162299, 174101, 18332, 162307, 170844, 50632, 8206, 106045, 130793, 14242,
    60487, 65933, 53050, 42087, 135109, 124729, 87341, 39932, 158506, 47278, 97708, 110776, 32858,
    126950, 149885, 145661, 35807, 174802, 178516, 128455, 32923, 105376, 155483, 8346, 20638,
    20657, 67066, 159472, 78204, 72904, 82388, 26737, 164865, 162271, 77414, 20376, 51800, 71750,
    35556, 131268, 153855, 157524, 41928, 173846, 137227, 40796, 41446, 101944, 14903, 73886,
    82591, 174080, 136099, 131636, 2229, 103919, 168567, 87764, 2281, 68164, 190713, 174112,
    64339, 69412, 174143, 57472, 191354, 132115, 27704, 161920, 123139, 158101, 204356, 121289,
    68254, 134620, 86705, 165521, 215684, 191499, 43350, 142490, 142572, 161709, 204392, 169616,
    170877, 52181, 190085, 11253, 109666, 44041, 167232, 107242, 158910, 158953, 74943, 161999,
    75033, 113048, 205854, 174041, 135931, 214013, 207615, 174570, 94395, 123758, 165008, 124352,
    181543, 124883, 139708, 188588, 214073, 173027, 170214, 29079, 48900, 192154, 140937, 38097,
    120581, 147524, 100810, 65368, 216393, 160937, 65613, 65618, 166347, 183284, 167635, 13203,
    134711, 167777, 221892, 71799, 45773, 152960, 101011, 122614, 218349, 118065, 216963]
private theorem eq21 : m15 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [54001, 26, 144121, 49163, 110462, 22300, 13808, 103669, 22099, 76517, 97313, 134223, 50863,
    29833, 136421, 13880, 141648, 120876, 34192, 53103, 200354, 8293, 55737, 97590, 130814,
    210961, 141823, 109061, 93024, 13733, 25513, 1076, 61346, 110767, 124187, 22818, 111730,
    95682, 25311, 202475, 72622, 115653, 78007, 57129, 186735, 63607, 77123, 120010, 113926,
    114283, 20989, 35660, 168349, 118278, 116848, 219341, 91970, 28603, 206086, 4737, 221519,
    111162, 171578, 29572, 76394]
private theorem eq22 : m21 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 20 m22 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [54001, 20, 45992, 144121, 46037, 158140, 22301, 31062, 76517, 49157, 103669, 134223, 78898,
    136421, 78136, 141648, 29819, 79026, 200354, 18957, 125778, 53103, 111730, 49945, 86280,
    76837, 22818, 95682, 85880, 7478, 115653, 120010, 20989, 93024, 168349, 53646, 43724, 11209,
    91970, 60296, 4737, 111162, 78768, 77800, 121565, 197678, 29572, 76394]
private theorem eq23 : m21 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20, 144119, 21963, 134141, 158140, 49157, 22300, 46151, 29833, 92136, 31062, 111236, 110616,
    50863, 29819, 46058, 122784, 96838, 79026, 97371, 13878, 165629, 78136, 145739, 141648, 39273,
    18957, 125778, 111226, 53103, 97590, 61212, 31308, 162598, 165668, 166525, 86280, 851, 34386,
    25874, 181607, 87172, 191956, 61346, 33307, 22818, 35817, 155799, 101819, 126095, 2841,
    148977, 77123, 20931, 57185, 56910, 97807, 171214, 158058, 188943, 20989, 115845, 93024,
    168349, 118278, 116848, 37033, 219341, 104154, 43724, 11209, 4737, 215742, 38124, 77800,
    174380, 197678, 76394]
private theorem eq24 : m21 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, 8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [26, 144119, 19402, 49163, 22300, 22099, 13808, 103669, 25181, 111236, 31062, 49287, 24167,
    50863, 13878, 29833, 55737, 165629, 144414, 15551, 13780, 104627, 125778, 155417, 145739, 358,
    34573, 97499, 97660, 166525, 210961, 8293, 129578, 7078, 36506, 120010, 56910, 18340, 24823,
    851, 62033, 34386, 25874, 61346, 162598, 35817, 161142, 122869, 72830, 122171, 79387, 126095,
    159567, 77123, 104003, 18297, 57185, 171214, 113926, 158058, 124298, 37033, 116865, 219341,
    11209, 202591, 91970, 206086, 172878, 215742, 182516, 217924, 38124, 16823, 89892]
private theorem eq25 : m21 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, 8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [134820, 5550, 54019, 50836, 32516, 33893, 50864, 13808, 46095, 157459, 46097, 121745, 81627,
    22300, 23753, 31062, 59576, 5708, 33960, 33880, 154595, 348, 13878, 49287, 110616, 38824,
    50898, 18781, 118846, 29833, 61033, 153190, 13780, 13688, 126876, 29853, 121235, 25442, 55724,
    114679, 86114, 54805, 78271, 529, 393, 39273, 39857, 34738, 166356, 108910, 67800, 145739,
    111509, 14371, 33983, 25874, 97499, 53126, 97660, 72337, 54100, 125778, 25899, 134402, 15534,
    161541, 24282, 81494, 34381, 988, 97590, 34508, 14242, 38976, 62987, 34465, 147784, 101262,
    6255, 6791, 171050, 50346, 851, 68771, 150081, 34525, 38971, 67637, 1212, 52664, 77956, 36506,
    8057, 77123, 41334, 173846, 67914, 113842, 31783, 820, 96545, 61212, 137015, 19628, 47198,
    51562, 78955, 85860, 195448, 78325, 72419, 32907, 118868, 15145, 26680, 47015, 161142, 122869,
    103982, 72830, 95542, 41051, 78204, 145396, 79387, 154288, 35556, 148977, 104821, 137227,
    40796, 101944, 158058, 49266, 31910, 96935, 150051, 35018, 46308, 34386, 49759, 141785, 92591,
    42087, 101992, 39897, 68796, 104574, 87341, 162598, 1415, 108925, 1745, 1764, 17790, 40973,
    166379, 56488, 14750, 82012, 35817, 72487, 119793, 35193, 23653, 7078, 66284, 98131, 32923,
    15180, 150543, 67942, 150398, 159472, 131825, 22973, 24618, 150586, 122171, 164865, 63537,
    155799, 101819, 71750, 131268, 153855, 197942, 159567, 157524, 101846, 41928, 41446, 57185,
    56910, 171214, 113926, 14903, 24735, 174080, 123027, 174143, 57472, 218296, 27704, 220599,
    118276, 161962, 158101, 197770, 207090, 186612, 222788, 110933, 161699, 37033, 104154, 52181,
    11209, 202591, 123506, 11518, 37314, 161999, 121906, 214223, 109790, 174570, 182417, 123758,
    172878, 140545, 133352, 139708, 188588, 215742, 182516, 29079, 75958, 173263, 147524, 108076,
    207572, 38420, 216393, 200267, 16823, 108374, 173783, 84730, 29535, 103504, 205488, 167777,
    174380, 221892, 71799, 193165, 152960]
private theorem eq26 : m15 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, 4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [26, 49201, 19402, 18760, 274, 24167, 101364, 17948, 161552, 91576, 101321, 129578, 22099,
    97638, 139306, 210961, 144466, 104003, 47965, 23591, 17545, 5895, 49322, 39033, 128403,
    125819, 78837, 114066, 32877, 35807, 174802, 41009, 67040, 40001, 51800, 40829, 90194, 153317,
    106260, 27775, 116865, 43729, 156434, 91970, 75301, 181543, 214073, 173027, 65368, 143391]
private theorem eq27 : m26 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-5, 8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [26, 158140, 134141, 46151, 31465, 49157, 53198, 18760, 55480, 274, 122208, 50863, 39821,
    165150, 55643, 101321, 78095, 171056, 111252, 50325, 6500, 139930, 102030, 92254, 134862,
    76862, 96838, 49322, 34774, 150077, 87172, 7678, 118849, 150371, 40001, 144466, 103999, 51909,
    97807, 106260, 27775, 42685, 221949, 44041, 23854, 188476, 165008, 124352, 181543, 214073,
    173027, 166347, 183284]
private theorem eq28 : m26 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-5, 8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 20 m28 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [158140, 134141, 19402, 18760, 46151, 49157, 109, 68500, 55480, 161, 23521, 274, 101364, 50325,
    165150, 111491, 155395, 101321, 17649, 129578, 159488, 76862, 38882, 34774, 171665, 23608,
    85761, 111252, 54633, 102030, 47397, 63903, 161884, 47965, 153317, 76837, 34573, 67675,
    150077, 87172, 6500, 194308, 7678, 118849, 72689, 174802, 137265, 72622, 148013, 193186,
    40001, 144466, 202141, 9278, 92747, 104003, 27257, 150661, 155849, 60101, 27775, 42685,
    221949, 83433, 116865, 23854, 188476, 165008, 124352, 181543, 159245, 202625, 134711]
private theorem eq29 : m26 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-7, 8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [26, 49201, 19376, 19402, 29808, 5604, 140018, 109, 55480, 21914, 165150, 101364, 162878, 17649,
    129578, 161552, 39983, 102030, 210961, 1828, 104003, 47965, 161, 34358, 97638, 76862, 23591,
    26073, 34774, 39033, 54221, 128403, 125819, 114066, 96819, 7434, 41009, 17866, 40829, 153317,
    221949, 83433, 116865, 132894, 163855, 220066, 200484, 174771, 200285, 32410]
private theorem eq30 : m26 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-7, 8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [134820, 26, 49201, 5550, 140018, 50836, 19384, 32522, 13808, 19402, 121745, 23753, 29808,
    33880, 31062, 59576, 29833, 5604, 145739, 118846, 49287, 61033, 25442, 103297, 22300, 18781,
    103669, 193422, 140051, 150019, 97660, 39033, 556, 101262, 34023, 25874, 6255, 51065, 101364,
    97499, 134402, 34738, 171050, 13679, 46095, 23591, 38976, 62987, 34465, 147784, 15534, 54221,
    6833, 191956, 64041, 49266, 34508, 34524, 38971, 60487, 129578, 173567, 93088, 30298, 150864,
    40829, 31910, 78115, 113852, 97638, 34573, 1076, 35018, 19628, 8984, 46825, 56230, 114066,
    26309, 201377, 168518, 166379, 41009, 103982, 72830, 36506, 61505, 2742, 35556, 35575, 82332,
    101613, 77123, 173846, 104003, 137227, 47965, 131564, 41446, 56910, 60101, 19157, 62033, 1066,
    820, 46308, 61193, 1615, 141785, 97886, 18078, 135109, 128403, 56587, 126929, 92666, 137262,
    143662, 210961, 211916, 1764, 56246, 131389, 124964, 178321, 81930, 35807, 194030, 145830,
    78325, 81261, 72487, 202475, 67040, 161142, 15180, 122171, 68032, 51800, 206513, 153855,
    47498, 69254, 101846, 103551, 18297, 57185, 102391, 101946, 153317, 174080, 177415, 126289,
    174668, 187592, 158101, 116330, 142317, 172218, 168062, 172432, 207244, 163699, 4286, 174703,
    161699, 37033, 116865, 109638, 132894, 126656, 220829, 52181, 43881, 185290, 99846, 151792,
    91970, 174041, 179842, 104282, 124883, 44718, 139708, 44759, 156806, 187225, 52740, 12869,
    200267, 16823, 206928, 32410]
private theorem eq31 : m15 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, 4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [134134, 97286, 17086, 67573, 86993, 49163, 114679, 136962, 119, 22095, 6782, 135085, 14411,
    50864, 50863, 55737, 62953, 165619, 125744, 25728, 79205, 6791, 14242, 72506, 1212, 50931,
    162878, 121630, 27013, 2861, 40796, 851, 149006, 130826, 67439, 91576, 145283, 49800, 90647,
    191873, 101756, 56870, 175609, 98807, 101957, 124315, 222905, 29079, 84730]
private theorem eq32 : m31 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-5, 8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [274, 5708, 67573, 33893, 50898, 114679, 110616, 50864, 50863, 55737, 25727, 29853, 67637, 1212,
    125744, 6791, 14242, 49322, 34386, 14371, 529, 25234, 101321, 39857, 126950, 15643, 144466,
    154288, 197942, 40796, 851, 68771, 96545, 91576, 85860, 41647, 121628, 35817, 72419, 7434,
    118868, 122869, 148977, 41334, 120986, 101862, 186612, 123758, 177163, 29079, 65368, 143391,
    216393, 200285, 173783, 84730]
private theorem eq33 : m31 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-5, 8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 20 m33 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [157459, 17086, 5708, 161, 50864, 50908, 33952, 114679, 109, 55480, 110616, 119, 136962, 13878,
    166356, 76862, 111509, 67637, 62953, 1212, 79205, 6791, 33893, 29853, 17972, 62408, 14242,
    34663, 24282, 6521, 162878, 41334, 78933, 40796, 851, 68771, 34358, 54805, 34386, 14371,
    34774, 529, 121725, 39857, 85860, 108925, 1828, 153866, 67035, 17866, 57385, 148977, 155644,
    186612, 83433, 163855, 123758, 29079, 174771, 200285, 173783, 84730]
private theorem eq34 : m31 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-7, 8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [21952, 134134, 17086, 97286, 67573, 29775, 50908, 109, 55480, 22095, 130871, 110616, 50864,
    54363, 26073, 161, 34606, 125744, 119, 55737, 62953, 6521, 162878, 41334, 78933, 38800, 68514,
    906, 851, 34663, 34386, 25728, 39857, 161802, 8311, 191873, 1828, 101756, 17866, 98697, 18197,
    148977, 93438, 58229, 163855, 115038, 84730]
private theorem eq35 : m31 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-7, 8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [7, 26, 5574, 49163, 38711, 55384, 97286, 5604, 22095, 13679, 103669, 81771, 55410, 19457,
    13808, 67573, 31321, 17429, 29729, 150019, 25559, 22099, 136421, 46260, 180214, 31062, 144085,
    95293, 92348, 148477, 483, 29808, 129880, 92316, 22156, 61100, 120914, 21996, 155376, 54530,
    86579, 195416, 5984, 23589, 54039, 30804, 39033, 39148, 127395, 91269, 195794, 191956, 95479,
    60487, 161113, 32633, 86993, 34573, 150051, 62987, 51065, 14196, 52927, 649, 34148, 17771,
    144410, 35022, 97664, 49362, 18015, 97499, 149293, 19815, 17972, 1076, 61212, 154528, 96706,
    26022, 78115, 31783, 39686, 130814, 54674, 14976, 145283, 14565, 97867, 33307, 21706, 162776,
    54132, 54708, 162485, 191873, 47322, 56648, 145661, 1520, 164844, 78311, 145830, 24420, 46332,
    87290, 92516, 39897, 49800, 7247, 111712, 77210, 125912, 162971, 125834, 86766, 26309, 62118,
    7395, 14736, 96907, 114113, 15630, 7740, 121841, 39111, 54124, 1312, 1669, 101697, 125889,
    8984, 22706, 46825, 126981, 210961, 178321, 15643, 87022, 95565, 173567, 26802, 24025, 79442,
    30256, 35556, 161226, 15336, 18297, 57187, 134487, 8859, 103872, 48079, 27316, 53625, 106045,
    78493, 167930, 103381, 121630, 124249, 91747, 66228, 27449, 154698, 61496, 162281, 153824,
    61505, 64041, 101595, 93088, 55582, 102285, 15295, 53409, 51800, 8061, 206513, 131268, 81696,
    41896, 80344, 120986, 87630, 162582, 171191, 166157, 102391, 41528, 101957, 80588, 63796,
    18340, 161236, 103919, 47137, 150708, 62188, 30877, 41582, 67475, 23124, 68184, 34815, 136022,
    96688, 49859, 20311, 9564, 145912, 149551, 26725, 175585, 2679, 82552, 101819, 87067, 2861,
    141265, 164793, 101862, 150872, 82442, 41982, 134479, 134390, 56931, 24748, 40885, 183528,
    151017, 71636, 127245, 82798, 69621, 169230, 48205, 3435, 27641, 120998, 149716, 21112,
    165842, 207956, 127462, 87973, 9908, 210523, 177415, 3484, 184952, 222337, 124315, 175810,
    42570, 172090, 198160, 191226, 161920, 190749, 219387, 187592, 94973, 197312, 174979, 172195,
    189938, 129661, 191004, 142317, 66729, 207090, 93438, 213677, 215172, 127495, 222139, 192491,
    221467, 127514, 115255, 222865, 153415, 116476, 214472, 10320, 104854, 16166, 182040, 110946,
    203122, 205668, 169479, 216796, 121026, 174509, 43621, 193236, 207240, 163707, 4286, 10836,
    160149, 174703, 116825, 116865, 172454, 4393, 93829, 198942, 88726, 160213, 176753, 205645,
    160325, 11082, 136732, 218571, 93948, 83517, 91970, 109669, 175132, 143937, 91087, 104985,
    169861, 80115, 212451, 180598, 85709, 185461, 191824, 110408, 44162, 129027, 58513, 170009,
    176371, 28775, 37573, 156675, 143994, 196216, 208141, 220519, 216992, 107605, 104282, 5060,
    83992, 174581, 124556, 175206, 208619, 122506, 136326, 179358, 177163, 12025, 173712, 188821,
    173733, 148833, 222222, 44718, 165790, 165611, 5254, 12172, 111033, 18503, 156814, 175264,
    187225, 214233, 222893, 173090, 175311, 75603, 89489, 170905, 107946, 110276, 171421, 173225]
private theorem eq36 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 2, 1) (1, 0, 1) c36 =
  m36 := by decide +kernel
private noncomputable def c37 : List Nat :=
  [45993, 46021, 31237, 19384, 17113, 19367, 18773, 50863, 60703, 19423, 55764, 29755, 119, 81628,
    54187, 52498, 81169, 31526, 55737, 25181, 21578, 55681, 131064, 141668, 6782, 441, 46068,
    154619, 6863, 110173, 49380, 471, 206481, 150238, 119154, 187374, 105162, 46393, 134400,
    46742, 135077, 149852, 72044, 67687, 86511, 113795, 90771, 119537, 167826, 78095, 76536,
    46481, 5874, 5908, 62918, 34606, 101418, 194030, 124232, 20583, 55589, 86528, 14224, 67918,
    134283, 31681, 1268, 147820, 50931, 22805, 141785, 1334, 54828, 1782, 53261, 81930, 32130,
    41480, 39758, 34663, 19665, 61248, 49519, 63318, 105401, 97886, 92597, 66166, 26262, 157499,
    42096, 131370, 96819, 98986, 80026, 82271, 119673, 27405, 92849, 2589, 135682, 143723, 207831,
    52560, 73334, 175609, 73032, 73482, 134330, 181712, 181016, 120031, 79589, 98526, 77501,
    161899, 149444, 82867, 193474, 161270, 21143, 198767, 183950, 175849, 184447, 165178, 74486,
    4658, 169996, 79008, 44623, 178288, 147165, 222648, 176522, 216625, 220532, 167468, 148273,
    86465]
private theorem eq37 : m36 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 4, 3) (1, 0, 1) c37 =
  m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [32470, 17096, 19402, 23515, 46002, 134152, 21551, 33863, 76460, 159, 22734, 25417, 171934,
    17250, 22450, 166496, 130785, 147832, 55754, 31669, 55798, 78147, 56031, 25899, 136566, 39570,
    47754, 21717, 7270, 1849, 128173, 55039, 105785, 184767, 142290, 222078, 173639, 95980,
    107135, 107217]
private theorem eq38 : m37 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 8, 7) (1, 0, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 18 20 m38 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [32470, 17096, 46002, 134144, 21551, 33863, 159, 96767, 153568, 134837, 166496, 91576, 78919,
    17250, 130793, 25906, 147832, 1849, 31669, 25899, 134848, 164685, 50956, 136566, 18019, 39570,
    22703, 128403, 47754, 21717, 7270, 22497, 30171, 174870, 128173, 8894, 86841, 131995, 142142,
    192465, 184767, 222078, 173639, 95980, 172592, 44803]
private theorem eq39 : m37 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 8, 5) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [136482, 19402, 17086, 140018, 153568, 97309, 175, 17126, 96767, 46308, 22454, 171934, 17564,
    17250, 19543, 94658, 131389, 103551, 906, 130836, 1066, 164685, 62935, 150077, 119553, 87104,
    128403, 56566, 147832, 148674, 87122, 82332, 22886, 41992, 8895, 36301, 194183, 184767,
    132275, 209237, 173639, 44803, 75591]
private theorem eq40 : m37 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, 8, 5) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [32470, 136482, 19402, 23515, 134144, 21551, 33863, 159, 25417, 140018, 22454, 171934, 17250,
    33827, 17126, 55754, 46308, 94658, 31669, 95230, 92324, 78147, 50418, 62935, 119557, 87104,
    122885, 56566, 150822, 42009, 42220, 131995, 184767, 142290, 209237, 173639, 163797, 107135]
private theorem eq41 : m37 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, 8, 7) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [19384, 17113, 31237, 81628, 38737, 97309, 50863, 134175, 13748, 78106, 52498, 33746, 54187,
    25431, 153568, 141668, 46076, 95236, 6782, 55737, 130768, 46308, 110173, 135085, 166496, 5908,
    22454, 49382, 184677, 206481, 6863, 80235, 187374, 19543, 1066, 96767, 78919, 1268, 79129,
    72506, 130826, 130926, 22489, 101418, 97660, 76536, 130836, 67918, 25906, 147784, 17984,
    91576, 80649, 96724, 178418, 193422, 144979, 25899, 134848, 52882, 91319, 49322, 50931,
    155035, 19665, 53050, 19993, 168503, 8122, 55589, 59620, 49519, 1615, 141785, 22703, 97886,
    128403, 96270, 34847, 54736, 8293, 35148, 136138, 20550, 57079, 92849, 32130, 121885, 124265,
    56870, 68565, 134449, 175577, 150786, 166655, 87122, 63659, 92917, 47961, 103551, 87721,
    101944, 62033, 14131, 34663, 19628, 1334, 111913, 7219, 15591, 129923, 114066, 96331, 148674,
    32035, 101756, 98986, 80026, 35417, 114189, 2589, 2598, 131738, 199822, 36055, 15798, 18194,
    36115, 15825, 190596, 27200, 126095, 186641, 159567, 78023, 40829, 50512, 57240, 68126,
    124298, 80056, 79589, 82362, 114291, 194183, 82867, 191364, 166410, 191396, 104093, 204141,
    99297, 174491, 118278, 192465, 161270, 21143, 183950, 199188, 218660, 173641, 121047, 86867,
    212221, 161280, 220011, 124837, 126625, 175043, 208765, 156516, 169996, 124539, 83912, 107521,
    177822, 77673, 164080, 220656, 166257, 162057, 165060, 44784, 220532, 75591]
private theorem eq42 : m36 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 4, 1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [17096, 46002, 46021, 18773, 19367, 55764, 21551, 29755, 33863, 5550, 119, 71968, 134837,
    113795, 134223, 76643, 21578, 81169, 134400, 5874, 147820, 115514, 274, 110183, 54221, 471,
    154619, 103689, 101469, 39648, 86511, 128173, 31669, 134283, 31681, 46481, 34606, 150238,
    6791, 92768, 52598, 21717, 81930, 20583, 54919, 178488, 18332, 25181, 130793, 39756, 71705,
    119537, 72146, 105401, 92597, 108983, 7270, 54399, 125935, 35768, 194030, 27405, 143723,
    164865, 41859, 30221, 71852, 141900, 163029, 9236, 165447, 41992, 70910, 130297, 120031,
    77501, 149444, 204906, 64632, 69752, 136217, 136521, 123138, 136645, 10134, 222078, 16156,
    167072, 178288, 175184, 147165, 86465]
private theorem eq43 : m42 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 8, 3) (1, 0, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 18 20 m43 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [17096, 17086, 136482, 46021, 19402, 55764, 61157, 307, 119, 25489, 54593, 5550, 34738, 49343,
    32516, 274, 39770, 134223, 134837, 72191, 110183, 103689, 22001, 55981, 115514, 39648, 6791,
    56620, 103439, 25181, 76643, 29833, 852, 130793, 171056, 110639, 52598, 134330, 19564, 68771,
    81187, 38902, 147820, 6004, 86511, 72146, 105401, 87341, 47253, 54399, 141742, 150769, 41198,
    41859, 141900, 105701, 54919, 68977, 41992, 131631, 18332, 162307, 22200, 36301, 77501,
    210258, 9832, 212427, 149444, 193474, 136217, 174008, 137870, 136521, 222078, 208478, 167072,
    214657, 167094, 167104, 11214, 11827, 29079]
private theorem eq44 : m42 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 8, 1) (1, 0, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 20 m44 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [17086, 136486, 140018, 23753, 19402, 61157, 307, 5764, 32516, 25442, 29755, 119, 25489, 71986,
    34738, 33217, 38775, 72191, 29833, 92323, 76643, 54593, 150238, 274, 358, 22001, 6791, 55981,
    39007, 165619, 110183, 102031, 103439, 64277, 102422, 19564, 67439, 167826, 61884, 86511,
    108983, 141742, 131389, 86798, 8636, 41446, 60101, 46393, 49456, 15534, 54221, 110639, 14457,
    90647, 113949, 150508, 27013, 78438, 135157, 150769, 30221, 54919, 71406, 153847, 82332,
    42028, 22200, 36301, 98526, 155988, 146186, 112300, 210258, 9832, 212427, 149444, 64573,
    174664, 10024, 191015, 88230, 175642, 175849, 156214, 88645, 86513, 37033, 144884, 152214,
    100240, 44896]
private theorem eq45 : m42 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, 8, 1) (1, 0, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [45993, 136482, 17086, 19402, 55764, 140018, 19367, 19423, 29833, 131064, 38775, 29755, 119,
    72191, 103689, 113795, 67687, 358, 86528, 81169, 150238, 25442, 19564, 147820, 119154, 167826,
    91212, 86511, 46393, 471, 154619, 102031, 166518, 56620, 42096, 131389, 68011, 14224, 34606,
    119537, 87104, 105401, 66166, 27405, 143723, 92876, 150769, 164911, 82332, 41446, 36301,
    98526, 9832, 212427, 149444, 193474, 132275, 175849, 194617, 144884, 152214, 113119, 117513]
private theorem eq46 : m42 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, 8, 3) (1, 0, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [19384, 136482, 17086, 19402, 49287, 140018, 81628, 119, 118846, 50908, 97309, 38775, 52498,
    54191, 29755, 175, 130776, 5764, 153568, 145739, 61157, 49456, 358, 110169, 25442, 29833,
    50836, 90771, 134402, 19543, 22001, 34524, 25805, 72191, 6782, 25728, 17564, 906, 54221,
    150238, 19564, 79129, 6855, 67687, 167826, 130871, 39732, 34606, 22454, 97660, 97571, 144979,
    46393, 1066, 145335, 46308, 39007, 147784, 15534, 162878, 79205, 96724, 86511, 18078, 59900,
    130836, 31681, 55981, 67439, 130926, 97886, 102031, 131389, 101756, 153855, 87122, 171214,
    62033, 62418, 21970, 31083, 71705, 72506, 19665, 49519, 1615, 68796, 108983, 135109, 166544,
    32842, 191308, 143662, 34847, 54736, 113949, 148674, 150508, 153866, 78325, 41009, 121885,
    175577, 47498, 159567, 101846, 101613, 55589, 103551, 155057, 87721, 101944, 42220, 124298,
    36301, 79589, 31910, 78147, 46539, 97552, 19735, 38902, 34663, 47180, 17984, 87104, 141785,
    87425, 111625, 92664, 7580, 80738, 167951, 56246, 26216, 150485, 78438, 41131, 114188, 2589,
    150620, 2043, 15798, 36096, 30221, 102244, 71406, 20361, 186641, 30278, 82332, 69254, 92917,
    104003, 40829, 119984, 41446, 56910, 111599, 60101, 15430, 47135, 159663, 180295, 42028,
    98526, 82362, 90824, 155988, 114291, 146186, 203904, 112300, 212427, 159850, 149444, 127479,
    174664, 104093, 10024, 172115, 161270, 191015, 204623, 222627, 166879, 116430, 16136, 169413,
    175849, 173639, 121043, 156214, 209803, 172432, 88645, 10872, 175871, 167160, 208765, 119107,
    169986, 144884, 152214, 100240, 124883, 75424, 44784, 125192, 29053, 38124, 216067]
private theorem eq47 : m36 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, 4, 1) (1, 0, 1) c47 =
  m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [45993, 17113, 31237, 19367, 17250, 19423, 55737, 50863, 17126, 78106, 60703, 81169, 135085,
    206481, 187374, 31279, 131064, 95236, 94658, 52517, 29775, 471, 119154, 80235, 42110, 32130,
    40812, 86528, 62849, 14224, 50931, 49382, 154619, 14267, 105401, 162075, 68011, 131738, 98957,
    48162, 183950, 151278, 4658, 21419, 166257, 75591]
private theorem eq48 : m47 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-5, 8, 3) (1, 0, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [13535, 307, 55737, 78106, 50863, 187374, 5550, 34738, 33217, 38737, 46076, 52882, 206481,
    23753, 76537, 14242, 46486, 38971, 34465, 135085, 18841, 25431, 31279, 95236, 101262, 61176,
    102422, 32516, 71986, 86528, 34508, 110183, 86798, 103439, 64277, 92323, 50931, 49382, 91576,
    61884, 52531, 80235, 110639, 141742, 68032, 27196, 8636, 98807, 68126, 118212, 191972, 88230,
    33009, 75591]
private theorem eq49 : m47 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-5, 8, 1) (1, 0, 1) c49 =
  m49 := by decide +kernel
private theorem sp49 : fastSparse 18 20 m49 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [45993, 134820, 13535, 17186, 46036, 109, 17126, 55737, 134772, 33730, 38971, 34465, 171050,
    86528, 34508, 34738, 46486, 150645, 38737, 38976, 26073, 34386, 50931, 80235, 124964, 1828,
    86798, 137227, 103348, 102422, 52181, 58229]
private theorem eq50 : m47 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-7, 8, 1) (1, 0, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [45993, 31237, 19367, 46036, 33863, 60703, 17126, 19423, 50863, 109, 206481, 33730, 34738,
    34465, 24282, 5550, 187374, 31279, 131064, 94658, 61176, 1828, 19498, 29775, 76537, 39135,
    19721, 34508, 471, 154619, 42110, 32130, 41480, 150645, 62849, 14156, 62935, 26073, 119154,
    14267, 6363, 153785, 141227, 162075, 40812, 92950, 36583, 134527, 48162, 181026, 180456,
    156516, 86382, 152161, 21419]
private theorem eq51 : m47 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-7, 8, 3) (1, 0, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [45993, 31237, 19384, 17113, 136482, 17086, 19367, 17126, 19402, 17250, 140018, 81628, 50863,
    119, 54191, 33863, 60703, 358, 19423, 31526, 153568, 81169, 131064, 22001, 19543, 103323,
    38775, 46393, 86528, 52498, 22454, 171934, 154619, 175, 471, 206481, 6863, 72191, 135077,
    187374, 62849, 906, 1268, 46308, 150238, 119154, 119557, 67687, 97575, 31279, 14224, 94658,
    113795, 14267, 167826, 19665, 55589, 78147, 31681, 62935, 15534, 150077, 86511, 87104, 18078,
    42110, 131389, 149010, 150508, 47498, 143799, 150917, 9337, 41480, 171214, 47135, 90771,
    62033, 46539, 14156, 62418, 71705, 19628, 50931, 49519, 141785, 87425, 111625, 128403, 56566,
    7580, 148674, 97771, 162075, 119673, 41131, 27405, 68011, 32130, 68555, 52560, 159567, 30278,
    82332, 150822, 40812, 40829, 41992, 139425, 8895, 41561, 181712, 42220, 181016, 79589, 98526,
    77501, 131995, 194183, 149444, 146366, 184767, 142290, 175849, 209237, 173639, 124839, 194617,
    167160, 165178, 163797, 222290, 16410, 28655, 4658, 86382, 21419, 159221, 133594, 148273]
private theorem eq52 : m36 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, 4, 3) (1, 0, 1) c52 =
  m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [21531, 23515, 55681, 55737, 55764, 25417, 147820, 6782, 72044, 374, 92324, 34358, 39135, 49380,
    119537, 101247, 1334, 59567, 141668, 95230, 134400, 207112, 101418, 122885, 54828, 166518,
    1782, 163069, 53261, 135682, 120031, 21143, 42948, 181026, 4415, 169996, 152161]
private theorem eq53 : m52 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-5, 8, 7) (1, 0, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [55737, 97309, 19564, 147820, 6782, 145739, 141668, 39135, 49380, 162878, 166518, 87122, 103551,
    29775, 1066, 134400, 122885, 97886, 166544, 1782, 2589, 69254, 92919, 22886, 178507, 73482,
    41446, 98957, 53060, 26965, 136112, 212427, 172115, 161270, 183893, 181026, 4415, 104947,
    169996, 144884, 44784]
private theorem eq54 : m52 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-5, 8, 5) (1, 0, 1) c54 =
  m54 := by decide +kernel
private theorem sp54 : fastSparse 18 20 m54 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [46036, 118846, 97309, 24282, 130776, 33730, 34465, 26073, 97513, 34358, 39135, 61176, 145739,
    59567, 29833, 29775, 1066, 207112, 162878, 122885, 97886, 135217, 47755, 9166, 87122, 141207,
    178507, 41446, 92950, 150661, 26965, 181026, 104947, 169986, 152161]
private theorem eq55 : m52 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-7, 8, 5) (1, 0, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [46036, 21531, 23515, 46172, 33730, 374, 147820, 97513, 61052, 34358, 39135, 34465, 49380,
    162878, 101247, 59567, 29775, 92324, 207112, 95258, 122885, 55530, 1782, 9166, 141207, 41446,
    102326, 150661, 142151, 99454, 181026, 4415, 104947, 169986, 152161]
private theorem eq56 : m52 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-7, 8, 7) (1, 0, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R07.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 19 dirs17 dirs19 (3,3,5) (3,4,3) (1,0,1) R07.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 19 dirs17 dirs19 (3,3,5) (3,4,1) (1,0,1) R07.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 19 dirs17 dirs19 (3,3,5) (3,8,3) (1,0,1) R07.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (3,3,5) (3,8,1) (1,0,1) R07.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,8,1) (1,0,1) R07.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,8,3) (1,0,1) R07.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,4,1) (1,0,1) R07.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 19 dirs17 dirs19 (3,3,5) (3,8,7) (1,0,1) R07.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (3,3,5) (3,8,5) (1,0,1) R07.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,8,5) (1,0,1) R07.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,8,7) (1,0,1) R07.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,4,3) (1,0,1) R07.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,2,-1) (1,0,1) R07.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done17 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,8,-1) (1,0,1) R07.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,8,-3) (1,0,1) R07.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,8,-3) (1,0,1) R07.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,8,-1) (1,0,1) R07.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,4,-1) (1,0,1) R07.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,8,-5) (1,0,1) R07.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,8,-7) (1,0,1) R07.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,8,-7) (1,0,1) R07.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,8,-5) (1,0,1) R07.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,4,-3) (1,0,1) R07.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 17 19 dirs17 dirs19 (3,3,5) (-5,8,-5) (1,0,1) R07.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 19 dirs17 dirs19 (3,3,5) (-5,8,-7) (1,0,1) R07.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 19 dirs17 dirs19 (3,3,5) (-7,8,-7) (1,0,1) R07.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (3,3,5) (-7,8,-5) (1,0,1) R07.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done26 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,4,-3) (1,0,1) R07.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 17 19 dirs17 dirs19 (3,3,5) (-5,8,-1) (1,0,1) R07.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 19 dirs17 dirs19 (3,3,5) (-5,8,-3) (1,0,1) R07.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 19 dirs17 dirs19 (3,3,5) (-7,8,-3) (1,0,1) R07.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (3,3,5) (-7,8,-1) (1,0,1) R07.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done31 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,4,-1) (1,0,1) R07.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,2,-1) (1,0,1) R07.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,8,7) (1,0,1) R07.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,8,5) (1,0,1) R07.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,8,5) (1,0,1) R07.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,8,7) (1,0,1) R07.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done37 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,4,3) (1,0,1) R07.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,8,3) (1,0,1) R07.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,8,1) (1,0,1) R07.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,8,1) (1,0,1) R07.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,8,3) (1,0,1) R07.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done42 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,4,1) (1,0,1) R07.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 17 19 dirs17 dirs19 (3,3,5) (-5,8,3) (1,0,1) R07.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 19 dirs17 dirs19 (3,3,5) (-5,8,1) (1,0,1) R07.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 19 dirs17 dirs19 (3,3,5) (-7,8,1) (1,0,1) R07.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (3,3,5) (-7,8,3) (1,0,1) R07.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done47 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,4,1) (1,0,1) R07.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 17 19 dirs17 dirs19 (3,3,5) (-5,8,7) (1,0,1) R07.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done54 : Certified 17 19 dirs17 dirs19 (3,3,5) (-5,8,5) (1,0,1) R07.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 19 dirs17 dirs19 (3,3,5) (-7,8,5) (1,0,1) R07.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (3,3,5) (-7,8,7) (1,0,1) R07.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done52 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,4,3) (1,0,1) R07.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 17 19 dirs17 dirs19 (3,3,5) (0,1,0) (1,0,1) R07.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 17 19 dirs17 dirs19 (3,3,5) (0,1,0) (1,0,1) R07.union 0 :=
  done0

end Sun273568.Quad.Geo1.R07.PosY
