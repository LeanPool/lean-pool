/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R07Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R07.PosY
/-- Packed bitset 0 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask0 : Nat := sunMask% [
  "faaaabf8b8fffffffff9b9fdf8a88bfffdb9f8a8bbfffffffff899f8a8b9fffffff8fdf9fffffff8aa89f8",
  "a889f8a88bg14/ababg13/8bd89dab98fd9ff99fcedefffffffdfe999fcadf9g13/8ab89f8a989fffffff8",
  "f98bd8e9c9fffffffeeeefeefcfffffffffcfccffdfddffdfddffcefefffffffcfefdffcecefffffffecfc",
  "fffeefeffceccfececcffcecfffdfddffffffffaafbbe8b8fdffffffeabaabe8a889f9fd9bf8a8fbffffff",
  "efa899fab9a9fffffffcf8f9f8abc9g13/8af8be8e8c9fffffffaaabbc8b8fdfffffff8b8d9c8aa99d9ff9",
  "9f8b8bbffffffcfacf9f8a9b9g13/aab99e8aff9c8a89bf8ac9bd9f9d9g116/aaabcfbafdffffffefbaabc",
  "faf8fdffd99ffa8abffffffdfa899ffaaabffffffeffcfdffeffdefa889ffacfdffa88befeaebffffffffa",
  "aabg13/8b88ff8a889fffd99f8acabg13/8a8abfffffff9f8f9fcefcdf8a889f8aa89f8f88bf8eccbfffff",
  "ffaaaafeabafffffffffeg11/bfffbfaaaafffffffefaabbg19/aabafefeaabeefefffaaeafeafaebfffff",
  "ffeafabccbfffffffffefbf8bcdaffbg10/abffffffffaf9bfcafabffffffeffffbfeaffbecaffbecaf8bf",
  "caf8bccefebfffffffafafbg12/e8fa8beafaabd9ff99f8feabffffffeffa99g19/afbabe8fa89f8fa89fa",
  "faabf8fac9g115/affffc8fcfdfffffff9f9f9c8f8f9d9fdfbf8f8fbffffffcff8f9f8f8f9ffffffeafffb",
  "f8fbfdeefaffccfff9f8f8fbcff8f9fffffffaeaebecfcfdfffffff9ff89e8ec99f9fdb9fce9abffffffef",
  "e8b9fff8a9ffffffe8f8f9fbfbbbf9f999e8e889faf88befe8cdfffffffaafafeg11/eabfffeaffbffbffb",
  "ffaafafffffffefafbg13/eefffffbafbfeeefefeaafaffbafefeaeg11/bfbbeffcfdffffffefbca9ffbdb",
  "9fffdf9ffbeabffffffefacb9ffaca9ffffffeffefbffafa9ffffffefaca9ffffffefecedfffffffeeeffd",
  "8bafdfffffff8b8f9d8a8f9dffdf9f9a8ffffffffdfaaf9f8f8f9fffffffff8fffaabfbf8e8f9d9a8f9faa",
  "afbg13/aaaabf8b8ffffffffe8b88bd8a88bd9fd9ff8a8abffffffcfefdffeaaabffffffecfcfff8ab8fef",
  "aaabccac8bffeccff9ffdbfffffffaaafbg12/e8b8f9f9f9f9fbfffbf8aafbffffffffa8ffffa8f9ffffff",
  "e8f9f9f8aff9efa8f9f9a8f9f8affbece9fdfffffffeafafeafffdffffffeaff8bcabf89dbff99fbbfbbff",
  "ffffefaf99faafb9ffffffeefffdfaaf89eaaf89eaafabfeffcfcaefc9fffffffabaabc8bcfdffffffeaba",
  "bbcceccdf9fd99fcf8abffffffffa899ffaaabffffffe8f8fdf8eb89e8aaa9fceccdfca8fbdceccdffffff",
  "feeeefccfcfdffffffecfccdccfccdddfdddfceg27/ecfefdfeefddedeccdcceccdfdfddfccefcdfffffff",
  "aaaabcab8fdfffffffab8a9caa8a9g18/efa8b9fba8a9ffffffeafafbffffffeaa8a9fffffffbb9bbcae8e",
  "9g114/"]

/-- Packed bitset 1 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask1 : Nat := sunMask% [
  "faaaabfcfcfffffffff9bdfdfbfffbfffdfdf9fbfbfffffffff899f8f9bdfffffff8fdg10/ea89fffffffe",
  "feeg15/ebebg13/8fdcbfbf9fffdffdffcedefffffffffe9dbg21/bcbfff9cbfffffffeffeffcefeg10/ef",
  "feffcfffffffffdffcffffdfffdfddffdffefffffffeffffffdfdffffffffeffeffffffeffffcg11/eg20/",
  "ecfcfdffffffeefeeffdecfdfdfddffdecffffffffefeedffefdedg16/cdg13/eefeffcedg14/ebfafffff",
  "ffffbfafbffffffdfffddf9b8bbffffffcfecfdf9f9b9g15/bffffeg11/eeg125/aabcffafdg12/cfffffd",
  "ffddg22/abbffffffeffcfdfffffdfff999g10/efefffefffffffffeeeg14/cfccffdecfffffffffcedeg1",
  "4/efeeffffffffdfdffffffcdg13/efeeffcedcg117/effffeg10/efffcfcdeg13/efffffffffefdffcffe",
  "fffffffeg24/eefefcdefeffffffffefafbg12/eefaefeffafbddffdffcffefffffffeffafbg21/bebfffe",
  "cg17/cg121/dffdg11/dfffffdffdffdg14/dffdg44/dffdfffffffffbfbg15/bffffefeefffffffffeeba",
  "fffffffeffabffffabfffffffeefeg11/bfffffffffeffefefeg10/aafafeg11/eabfffebg11/eafafffff",
  "ffefafbg13/eg13/efefffffffffefefeg128/bfffffffff9bdf9f9bffbfffffdf9b9g10/bffdf9fdfdg15",
  "/bfbfff9f9g25/afbfff8f8ffffffffe8f8fbfbfafbfffffff8f8fbffffffcffffffefafbfffffffdfcg11",
  "/bfbg25/efeg15/9fff9f9f9fdfffffff8fffbfffffffff8fffff8ffffffffe8fdf9g11/9fffffffeffffe",
  "cfdg15/afffdffffffeafffbcffffddfffddfbfffbffffffffeffdffffb9ffffffeefffdffffffffef89ff",
  "fffffeffefcfeg16/afffdfffffffbfabbcdfcfdfdffddfcf8abg10/99fffaabffffffe8fefdfffbc9fffa",
  "a9fffffffefeffdcfdcg116/affebcafdfdfffffffafda9cffdf9g21/dfdfbfdadffffffeafffbffffffff",
  "fda9g12/cfffeg115/"]

/-- Packed bitset 2 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask2 : Nat := sunMask% [
  "g21/dg17/bg11/9fffffbg11/dg23/eeg34/dfffffdfffdg19/9g45/dg32/effffdfffdfdffffffeffffff",
  "feg27/eg16/eg35/eefffecfffdfdg14/efeffffffdg18/eg14/effeffceg48/eg17/dg22/eg12/eg126/e",
  "g19/eg41/effcg24/efffffeg245/effdg14/eg14/dg35/effefddffeffffffffeg19/eeg28/eg24/effff",
  "feg154/dfffffdfffffdg17/dg44/dg35/efeg13/efffffffeffeg14/effeg21/effefffeg10/eag21/eg1",
  "3/afffffffffefag274/efffffffbg29/bffffffffeffffffefbg75/dfdg23/cfffff8ffffffffeg48/eg5",
  "8/eeg14/effffffffeffeg34/efffffdg11/aag11/bffffag11/effffffefffffag10/eg129/eg16/eg41/",
  "eeg14/ag17/eg115/"]

/-- Packed bitset 3 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask3 : Nat := sunMask% [
  "ffffffffbg17/ag11/eg41/afeffffffffeffeg17/bg29/bg17/bg29/bg13/ddg11/efffffeg14/effdg11",
  "/eg10/cg27/efffffeffffffffcfffffdg11/eg20/efefeg23/eg23/eg16/effeffeeg67/bg21/ag15/ddg",
  "444/efeffeg14/effdeg23/effffdg35/cffefddeg10/eg74/efffffeg157/cg41/eg29/dg18/eg14/efed",
  "eg13/bfffffffefefbg13/eg24/effffffeg11/afeg19/eg13/afefffffffffag23/eg19/efffeg118/eeg",
  "35/eg11/effffcg18/eg59/eg10/eefffffffffcfeffffeg24/eg28/eag22/dg11/eg28/eeffffffefffff",
  "ag10/cfffffeeg13/bffeg14/efffbg13/bfffffffffafbffeffbffffffffeg14/affffffffeffefdfeg75",
  "/eg151/bfbffeg16/efag31/bfffffffeeg12/afag15/efeg115/"]

/-- Packed bitset 4 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask4 : Nat := sunMask% [
  "ffffffffbg17/ag11/eg43/effffffffeffeg109/ddg140/efefeg23/eg23/eg16/effeg71/bg38/dg449/",
  "eg17/dg65/dffffddg358/efeg21/eg42/effffffeg11/efeg35/efffffffffeg23/eg19/efffeg262/eg7",
  "2/eg71/efffffag17/eg13/bg17/eg27/bfbfffffbg23/eg11/efffeg75/eg151/bg21/efag39/eeg12/ag",
  "135/"]

/-- Packed bitset 5 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask5 : Nat := sunMask% [
  "g38/eg41/efeg11/eg109/ddg17/eg14/effdg22/eg27/efffffeffffffffefffffdg11/eg20/efefeg23/",
  "eg23/eg16/effeg93/eg466/eg17/dg65/effffddg11/eg74/efffffeg157/dg71/dg35/edeg21/efeg15/",
  "eg24/effffffeg11/ag35/ag11/ag23/eg297/effffffeg54/ag63/eg13/eg17/eg13/bffeg32/bfffffff",
  "ffbfbg14/eg14/effffffffeffeg236/eg16/efeg39/eeg12/eg17/eg117/"]

/-- Packed bitset 6 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask6 : Nat := sunMask% [
  "g94/eg109/ddg119/eg20/efefeg23/eg40/effeg662/eg329/eg17/deg21/efeg40/effffffeg11/eg47/",
  "eg23/eg23/eg251/eg21/efeg59/eg63/eg31/eg13/bg17/eg27/bfbg41/eg79/eg173/efeg71/eg117/"]

/-- Packed bitset 7 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask7 : Nat := sunMask% [
  "ffffff2f20f0ffffff2f28ff2ff8f1ffb9f92ff0f02ff2f0ef24f0ffa0f0afa8f8ff64f42f20f06f66ff3f",
  "b3ffffffff2f23f22f30f0g12/8fcff83111ff0989f95151f9454ff4f9f2f025f8f8f5c4f499a8f8ffffff",
  "8100f07f66f60f00f0f942ff2363fa0110f0ffffff1900f80940f82940fff989f9ddf1f92f00f8f9f2f80b",
  "20fffbf2fa89a8f81900f80940f87fe6fe8b50fff952f82b23fa0f10f8ffffff0104f00940f06108ff898a",
  "f15111f9g12/0300f0f180f089c8f81511f52722f26766f6f300f0f342f22327f2855ff0ffffff0f40ffff",
  "40ff2f40ffffc8ff5f5bffff4fff0ff0ff2f40ffffc8ffafeaff5fc6ff1f51ff6f6fffff6ffffff2ff3f63",
  "ff0f58ffffffff0101f24945f82111ff0989f15351fd1115f901f1f02323f6ffc1f09999f91101f20101f6",
  "6767f7675ff4f143f02323ff0515ffffffffc5c0f0ffffff65cfffffffff77b3fb0588f005f5f005a2f0f5",
  "80f09d88f8158ff80580f067e6f707c0f0f7f3f827a3f20590f1g12/0f4ff0351fff4f8ff1511ff9010ff0",
  "01fff8218ff0f1fff0898ff811fff0010ff8ffffff571ff3f15ff3abaffa011ff0ffffff85f0f00df2f025",
  "f0ff1df8f155f1f905f0f005f0f405f8f0fdf9f89df8fc15f8f00df4f177f7f707f0f0f5f6f027f3f2cdf8",
  "f8ffffff6ff5f40d41f021f1ff09adf15111f90f01f001f1f04745fcf9aff8ffffff5f03f80903f87777ff",
  "030df0f143fff323f20911f0ffffff010ff10d44f16766ff1da8f15111f98118ff41f0f10100f1ffffff8b",
  "88f91302f12322ff6766ff0300f1f3f2f1a323f30110f1ffffffcfccfc89c8f8ffffff8998f9d999f9ffff",
  "ff8ff9f8898ff8ffffffabfafa9988f8ffffffefeefe9b99f9f9cafcabaffefbbbfag114/010ff32ff2f3f",
  "fffff0988f15f91fb1f11f101f0f18b88f9f184f19999f91120f9ffffff7777f71b40f1f142f12323ff11g",
  "11/33ff3fb73f3fbaafffbfaf3f333fbf322f2f3f2fff766f7fbaafafbbbffff3bf2ff22f2f766f6f322f2",
  "f362f2f3f3faf332f2fffffff100f0fb62f2f100fff988f5f9d9f9f500f0f1f0f0f332f2f1f1f1g13/100f",
  "8fffffffb89f8f362fff333f3ff10f0g114/0180f0ffffff2510ff1999f15915fd01f0f00ff0f04744ffff",
  "ffff8988f81100f14544f46f67f60704f0f54ef43b33f30110f0ffffff3180f43fc0f4a9f1ff2988f17f91",
  "f92180f121f0f065c5fff180faa9c8ff3980f82180f267e6f62384f0f3cff067a3f6f590f0fffffff9aaf8",
  "8962f0656eff19bbf151f3f91123f401f2f0fffffff1a3f089aaf81122f08122f2g13/162f02323ff89fff",
  "8g12/ddfdff3f33ff19d9fffffffff151ff19f3ff1151ffff93ff99b9ff3f3bff555fff7777ff1319fff15",
  "bff3333ff1111g116/01f0f2fbfff021f4ff49f8ffd1f1f981f0f0f3f2f201f0f2f1fff0f9f8f833f2faff",
  "ffffeffefe47f6f4f1f2f0abfbfa45fcf4ffffff4310f0ffffff2310ff0b98f5f311fb4754f4fbf8f813f1",
  "f1fffffffb99f9f754f60310f0e776f60f10f0f3f2f02337fb0331f0"]

/-- Packed bitset 8 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask8 : Nat := sunMask% [
  "ffffff2f20f0ffffff2f20ff2ff8f1ffb9f92ff0f02ff2f02f24f0ffa0f0afa8f8ff64f42f20f06f66ff3f",
  "33ffffffff2f23f22f30f0g12/8fcff83111ff0989f15151f9454ff4f1f2f021f0f0f5c4f499a8f8ffffff",
  "0100f07f66f60f00f0f142ff2363f20110f0ffffff1900f80940f82940fff989f959f1f92f00f8f9f2f80b",
  "20fffbf2fa89a8f81900f80940f87f66fe0b50fff952f82b23fa0f10f8ffffff0104f00940f02100ff098a",
  "f15111f9g12/0300f0f180f089c8f81111f52322f26766f6f300f0f342f22327f2055ff0ffffff0f40ffff",
  "40ff2f40ffffc8ff5f53ffff4fff0ff0ff2f40ffffc0ffafeaff5f46ff1f51ff6f6fffff6ffffff2ff3f63",
  "ff0f50ffffffff0101f20945f02111ff0989f15351fd1115f101f1f02323f6ffc1f09999f91101f20101f6",
  "6767f7675ff4f143f02323ff0515ffffffff05c0f0ffffff25cfffffffff77b3fb0580f005f5f005a2f0f5",
  "80f09d88f8158ff00580f067e6f707c0f0f7f3f027a3f20590f1g12/0f4ff0311fff0f8ff1511ff9010ff0",
  "01fff0210ff0f1fff0898ff811fff0010ff0ffffff131ff3f15ff3abaffa011ff0ffffff05f0f00df2f025",
  "f0ff1df8f155f1f905f0f005f0f405f0f0fdf9f89df8fc15f0f005f4f177f7f707f0f0f5f6f027f3f28df8",
  "f8ffffff6ff5f40941f021f1ff09adf15111f90f01f001f1f04745f4f9aff8ffffff1f03f00103f07777ff",
  "0305f0f143fff323f20111f0ffffff010ff10944f16766ff19a8f15111f90110ff01f0f10100f1ffffff8b",
  "88f91302f12322ff6766ff0300f1f3f2f12323f30110f1ffffffcfccfc89c8f8ffffff8998f9d999f9ffff",
  "ff8bf9f8898ff8ffffffabfafa9988f8ffffffefeefe9b99f9f9cafcabaffefbbbfag114/010ff32ff2f3f",
  "fffff0988f15f11fb1f11f101f0f18b88f9f184f19999f91120f1ffffff7777f71340f1f142f12323ff11g",
  "11/33ff3fb73f3fbaafffbfaf3f333fbf322f2f3f2fff766f7fbaafafbbbffff33f2ff22f2f766f6f322f2",
  "f362f2f3f3f2f332f2fffffff100f0fb62f2f100fff988f5f9d9f9f100f0f1f0f0f332f2f1f1f1g13/100f",
  "0fffffffb89f8f362fff333f3ff10f0g114/0100f0ffffff2110ff1999f15115fd01f0f00ff0f04744ffff",
  "ffff8988f81100f14544f46f67f60304f0f546f43333f30110f0ffffff3180f43fc0f421f1ff2988f17f91",
  "f92180f121f0f065c5fff180f2a9c8ff3180f02180f267e6f62384f0f3cff027a3f6f590f0fffffff9aaf8",
  "0962f06566ff19bbf151f3f91123f401f2f0fffffff1a3f089aaf81122f00122f2g13/162f02323ff89fff",
  "8g12/ddfdff3f33ff19d9fffffffff151ff11f3ff1151ffff93ff99b9ff3f33ff555fff7777ff1311fff15",
  "3ff3333ff1111g116/01f0f2fbfff021f4ff09f8ff51f1f901f0f0f3f2f201f0f2f1fff0f9f8f833f2f2ff",
  "ffffeffefe47f6f4f1f2f0abfbfa45f4f4ffffff0310f0ffffff2310ff0b98f5f311fb4754f4fbf8f813f1",
  "f1fffffffb99f9f754f60310f06776f60f10f0f3f2f02337f30331f0"]

/-- Packed bitset 9 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask9 : Nat := sunMask% [
  "ffffffeffeffffffff6ffcffeffaffffb9ff6g11/efaefffff0ffefa8g32/7fffffefbag26/6bfbff5971f",
  "f45cfffffffffedf8fffffffffbaaffffffffcff1g16/67ff6767ffed98fffffffffdfefffd5dfffd5cfff",
  "ffffffdfdff6f7fffffffff4f7cffffffffcdfcffdfffff4ffdg16/7fff6f7fffefdcg116/effaffff41ff",
  "6f7affffeaff5fdbffff4fffffffff6f40fffff8ffeffaff5fffff5ff1g17/7ffffffffeff8ffffffffebf",
  "ffffb6fffe37fffebefffff7ffff77g10/36g10/bfffffbg23/76g21/edfag20/7ffbffcg11/4dfafffffc",
  "fffdf9ff55ffff5ff9g15/7ffff6fffffedfcg16/4ffff55fffffefffff7ffff54g10/5fffff7ffffffcff",
  "ff5g23/77g129/eg11/61ffff6bffff5fffff4g11/4ffffff9g10/dfffffcg18/7fffff7ffffeg18/d65ff",
  "f7f6ffffaafffd11fffd9g10/511g10/88g11/3g21/767g14/effeg14/ebbeffd99g15/c98g41/efffefef",
  "fffbbbg116/ebg17/baeff7fbfff7f3fffffffffebaafff3fefffbbbfffbg23/7efff676ffffbg11/bffff",
  "ff7fffffbffffbfffffb3fffffag22/bbg28/76ffff7g233/bfaffffffffefbafffbbbff7bbfffebg10/67",
  "eeffffffffebbaff73g35/bbag11/effffc9fffffbffefeaffff99ffef9fffffffffefcdfffff9ffefc8g2",
  "8/efffffefffff98fffffffffbfafffbffffeffefffbbbfffbfbfffbag21/ebbag11/bg20/efeg24/dff7f",
  "b3ff7g12/35fffffffffd151fffff3ffd9b9ff7fffff5g18/77fff7777fff999g116/e9fffffbffff61f5f",
  "f6bg22/d1f5fff1fffff9fdff73g23/7f7ffeffffffdfdffffffffebfefffffffff755fffffffffbd1ffc7",
  "5fffffffffd3f1g15/7ffffeff1g15/7g10/ebf9ff"]

/-- Packed bitset 10 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask10 : Nat := sunMask% [
  "fffffffffeg11/dfffffbfffffdg17/efffff9g47/eg27/bfbfffdfffffdcg10/dg25/bg22/eg16/dfeg10",
  "/dg10/dffffeg11/eg185/effeffffffffdfffffffcfffffffffefccfffffcffffffffdg38/eg119/ag26/",
  "cg14/ag14/dfffffdffbg20/effffffffeg21/ddfffffeg10/dcg28/dg166/eg17/eg18/dg10/dfffffdg5",
  "6/effffeafffffdffffdg11/d9g23/bg22/eg250/bg22/ebeafffffefffffffffbg24/efffefeg16/bg17/",
  "bg12/bg292/bg10/eg18/bg10/efeg16/bg67/efffffdffeg14/dfffffdg47/efffffffffbg10/eg18/bg5",
  "8/efeg46/bg10/d9f9fffffbg14/dg30/bfbg117/dg10/effdfffbg22/d9fdfff9g11/bg28/eg18/bfeg11",
  "/dg14/cg11/dbfdg23/bg27/bfbff"]

/-- Packed bitset 11 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask11 : Nat := sunMask% [
  "fffffffffeg11/efffffeffffffff7g11/efeffffff6fffffeg32/7fffffeffeg33/dfffffdcg23/eg12/5",
  "g16/67fffff7fffffeg35/dffff7g207/5fffffffdg11/dg15/5fffff5g54/77fffeg13/7g52/76g142/55",
  "fffffeg10/d4g10/dg12/effff5g23/77g141/67ffff6fffff7fffff6g11/effffffdg10/dfffffcg18/7g",
  "10/eg24/7f6ffffeeg10/dg23/eeg11/7g21/7f7g17/eg17/effddg17/dcg41/eg153/7g17/efeffff7feg",
  "33/7efff67g48/eg52/7eg240/eg26/eg11/efefffffffffeffeff77g37/eg26/effffffffdffeg11/eg11",
  "/effeg62/effeg38/effeg32/eg233/edg10/65f5ff6g24/dfffff5g10/77g23/7ffffeg30/7g13/7ffeg3",
  "0/7fffffff7g26/efffff"]

/-- Packed bitset 12 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask12 : Nat := sunMask% [
  "g36/7g59/7fffffffbg30/bfff9ffffffdg10/dg11/bbbg11/3g16/effff7f7g17/eg21/dffffff7g11/7g",
  "286/b6fffff7g17/7g10/36g10/bg29/76g24/eg26/dg11/7g17/55ffff5g18/7ffff7g25/eg34/5g17/7g",
  "23/7g160/dg18/9g10/dfffffdg50/dfffff6ffffaag10/9g10/73g11/bbg11/3g21/7f7g17/eg16/beffd",
  "9g18/eg52/bbbg136/bfff7g19/bbfff7ffffffbbg27/7ffff77g24/7g16/bffffffbg22/bbg34/7g257/b",
  "g16/77eg11/bffff3g35/bg125/bg12/bffffbffffffbg22/bbg274/bffff7ff5g27/3f7g14/73g23/7g37",
  "/dfffffffffbf1ffdg12/3f5g15/7fffffff3g15/7g11/bfbff"]

/-- Packed bitset 13 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask13 : Nat := sunMask% [
  "fffffffffeg11/cg11/9g17/efffffbfffff9g40/bg34/9g17/dfdfffffffffbfbg11/bg22/effffddg10/",
  "dfeg10/dg10/dg16/cffeffffffffddg42/deg332/edfeg38/cffefffffffffdfffffdffffdg23/effffff",
  "ffcg28/eg40/dg166/eg11/dg17/cffffffdg16/cg56/effffeeg23/9g10/dbg11/bg22/eg251/eeg20/ef",
  "eefffffeg38/efeg16/bg23/bg29/bbg268/bg10/eg12/bg16/efeg16/bg35/bbg36/9g14/efcdfffff9ff",
  "ffd9g34/efffff98fffffffffbg10/eg12/bg29/bbg33/eg71/d9f9g39/9f9g116/edg10/effdg39/dfdg3",
  "2/effffffdfdffffffffeffeg11/dfffffffffbg16/dbfdg20/effbg27/bf9ff"]

/-- Packed bitset 14 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask14 : Nat := sunMask% [
  "g21/bg14/7ffffd7ff3f9fffffdffbffdfffffbff7fffffffff7f7fff3ffbffffffff7fffff3f31g27/bfb",
  "fbf97ffbfffff6f9fffffffffefdcffefbaffafffffffff1f2ff66fefff8fff963fffbf3feff10g13/efff",
  "dfffdfdfffffffffdfdfffffffeg17/efffffefdfffffdfdfffffffefffdfffddffcffffffffddg225/bff",
  "feeb67fae759ffebfff3fb51ffdffffdc1fff2e7eff6fffff4fbfffbf37ff3f7f1feff77ffe7fff5f143f8",
  "ffffffcf55g122/dfeffc7f5fff6fffff7f7fff6fffff65fffc75g12/effe55fff5g12/57fff7f55ffffff",
  "fffcfdfffffffffaffffb2ff3f367f5fffffbf3fdf1f9ffffff05fff5fdfffdfdfffdbfffff15fff12df5f",
  "ff7ffff07f9f1f5f7f9affbfbcffbg14/0ffff125ffff2ffff37ffffb2ffff311fff16ffffdf9fffdfffff",
  "f5ffff90ffff977ffff0bfff1f5fffffffff30g11/afffffdf6ff7e7f6ffbffaf3dbdff9ffffffcbfbfff7",
  "fff5ffffffafaefff34ff1a7f3ffe7f6ff9ff9f1fff7fba7f3f3g15/effffeffefffffffbfaffd999fdg11",
  "/cfdcffdfffffffffefeddcffcffffffffeefedbf9fdfffffffbg124/abfffb2ff3f3fffffffbfefb5f91f",
  "bg12/efeffdfbafffbbbffb99fff9ffffff7ffff7fbf8f1fdc7fd2bf3ff99g11/bfffbfb7g14/3fb7ffbff",
  "fffbfbg11/beffefbfffffffff7fffffef76ff6f3fffaf76ffef3fffag15/afbfbe3fffffefffbfaf7fbfb",
  "fbfffff3fffffff7fff6g19/7f7fefffffffbfbfaf3e3fffff3g123/bfag14/3bfbffdb7fff8fffffdffbf",
  "ff7efffffffffafeeff13ffff57fdffef6fff47fcfff76fff3bfbff037cg19/5efffff6ffff77ffffd7fff",
  "f5edfffd6ffffffdffffeffffffdfffdf5fff7e7fff777fff5f7fffdfffff7f5g11/bfbfbabebf9677eff3",
  "bfbfbfffbf9fffff7f7f7f1fffffff7eff7efeeffffffffe7f3f3g14/63f9ebfbg230/affefefbfff425f5",
  "ff6bfeg21/5fffff9fffcffffff3bfffeg12/67fef4f1fffcabffff75fdg20/b7bbfffffffffbb3fbeffff",
  "6fbfbfaf7fff7g13/7fffeb7f3f3e7fffeaffefffffbfab3fffbffffff"]

/-- Packed bitset 15 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask15 : Nat := sunMask% [
  "g36/7fffff7ff7g50/7g43/7g10/dg11/defffffeg12/5ffff66g10/67fffff7fffffeg17/dfffffdg11/d",
  "g309/75g11/55ffdfffffd5fffff7g25/5ffff77fffffffff767g134/dfffff7f5fff7fffff7f7fff7ffff",
  "ff5ffff75g12/efff55g23/77g34/7f5fffffffffdf5fffffffff5fffffdg17/5fffffffdfff7g13/7g32/",
  "7dffff7fffff7g11/5fffff7ffffffdg10/dfffff5fffff7g48/7f6g10/dg16/7g12/eeg11/7fff7f6g15/",
  "7f7g17/eg20/dddg16/dcg12/eg16/eeg164/7g47/7g13/efff7g90/7g17/7g235/eg26/dg12/7eg11/eef",
  "f57g37/eg483/5fffffdg10/7g24/7g35/7g13/7g15/7g17/7fffffff7fff7g17/7g10/"]

/-- Packed bitset 16 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask16 : Nat := sunMask% [
  "g140/7g10/dg11/dg24/7g23/dg370/5g29/7g154/dfffff7fffff7g11/7ffffff7g22/57g23/7g10/dg48",
  "/5fffffdg17/dfffffdfffff7g148/dg17/dfdfffffffffdffffff7g17/7fffff7fffff7g17/7g40/dddg1",
  "6/ddg15/dddg177/7g47/7g17/7g90/7g17/7g59/7g190/7g11/dg12/7g16/57ffff57ffffff7g21/dg29/",
  "7fffff7g17/7g18/dfffffdg29/dg22/7fffff7g30/7g17/7g299/5fffffdg10/7g24/7g65/7g17/7fffff",
  "7fffff7g28/"]

/-- Packed bitset 17 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask17 : Nat := sunMask% [
  "g36/7g31/7g27/7g42/97g10/bg11/dcfffffeg17/6efffffffffbfffffbffffff9dg17/dfffffdg11/dg3",
  "3/dfffffffdg28/ddg239/dfffffffffbfdfffffffff3fffff7g11/bg29/7g13/dg153/7g23/7g23/7g10/",
  "dg48/7fffffdg17/5g11/7g11/7g138/7ffffffefffffefffbg11/bfffff7g12/eefff74g10/7feg15/7g1",
  "9/eg20/d9fdg15/dcg17/eg11/eeg15/bg124/bg23/5ffdg44/7g17/3g72/bg17/7g17/3g37/efffbg17/7",
  "g175/eg20/db7fffbg12/7efffffffffbfeeff57ffff7ffdffff6g10/7ffff3bfffffbfdg32/7fffff7g16",
  "8/bg253/eg21/5fffffdg10/7g24/3ffffbbg59/7g17/7g11/7g16/b3g10/"]

/-- Packed bitset 18 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask18 : Nat := sunMask% [
  "g36/7g59/7fffffbfbg34/97g10/bg11/dcffffbbg28/bebfffbf3ffff99g17/dfffffdfffffffffdfdg33",
  "/dfffffffdg28/ddg231/bfffffff9fffffffffbf1ffdffffff3fffff7g11/bg13/7g15/7f7ffffffffdff",
  "dg153/7g23/7g23/7g47/dg11/7fffffdfffffdg11/7g23/7g138/7ffffff6fffffafffbg11/bfbfff7g12",
  "/bffff3fffffff3g17/7fff7f3g17/eg20/d99g16/dcg171/bg23/7fb3g26/bfbfffbg26/7ff7g25/7g16/",
  "bg24/effffbg35/3g235/ag17/bfffbffffbffffffffbfff7efffffffffbfffffb3g35/bg121/bfffbfbff",
  "fffefffffbfffffbg41/bg17/bfffbfbg230/bffffffbffff3ff5g27/5fffff9g35/3ffffbbg41/bf3g11/",
  "bfff7g17/7g28/b3g10/"]

/-- Packed bitset 19 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask19 : Nat := sunMask% [
  "ffffffffeffeg20/bg14/affeffeg17/efffffag26/bg17/dg12/bfff17fffff7ffffbfffff5fffffdcfff",
  "f9bdg11/3ffff66fffffafff9eafffbf3g19/eg35/effeg29/effeg257/bfff9fffffffbf3f1fffffffbff",
  "fffff3fff6fffff6fbfffbfffffff7f7f6g13/7f7g22/effeffffffffcg11/bfffffbff3f7fdfaffaff3ff",
  "cffffd9ffff5fffef7ffffffeefffffffff7fffffffff7fd9g46/7fffefdeff6g13/7fffeg19/dg27/efff",
  "ff7g13/5fffffffff7f7fff6fdfffefdfffefdfffff5fffefffffff7g11/5fffffffffeg122/effbff5ff3",
  "ffe6fffffafbfb3fffff3ffff3fff7f33ff3ffffffff9dfff7fffff7f3fff766g11/3fff3f3f3fb9g12/ef",
  "eg15/bfff9fdg11/dfefdg33/efffbg15/bg123/bfffbfbg11/bfff9g11/9fbffbffbffffffff9dfbfdg23",
  "/ddbfffffbg19/bff73f3g11/bf3fffffffff3g14/effefbg15/af76ffefff6fffffffff3f3fbg14/eefef",
  "bf7ffffeefffffafffbfbffffbff3fffffff3bffag19/7f3fafffffffffbfff3e2fffff3f3ffbg120/afag",
  "15/bfffbfffffffffbffffffffeg11/bffbf7fffff7fff6g14/effffbfbf3fbg12/efffffdff7g14/9ffff",
  "fbffbfffff3ffcg11/dg14/3ffeff7g17/7ffbg14/bfbg15/bfbg45/bg19/bfffffbg17/dfdffff33g16/7",
  "g10/b7fffffdffff9bdfffffffff7ffffff77fffffffffb7bfffff3fff99g120/efffbfff7fff4fffffeff",
  "f1f7g15/3fff7g33/6fff1f6fffbg41/393ffff7ffffffbfbf3fff3g13/7g13/efffff6fff3fafff3fffbf",
  "fffff"]

/-- Packed bitset 20 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask20 : Nat := sunMask% [
  "g32/bg17/eg53/bg17/dg16/97g16/dfffffdcffff9bdg11/bg15/9eafffbf3g353/9g27/bg11/bg31/7g7",
  "0/dffffdfffffdg179/dg17/dfffffdfffffdfffffdg23/dg138/5ffffff7fffffaffff7fffff3g11/3g11",
  "/9dg11/bg17/3fffff3g17/eg21/bg17/dg37/bg15/bg127/bg17/9g11/bffffbg11/9dg27/ddffffffbg2",
  "2/73g15/bg29/bg25/efffffffffbf3g233/ag21/bg18/eg46/bfbfffbg125/bg17/bg65/bg235/efffbff",
  "fffff6fffffefffdf7g53/efffbfffffbg41/bf3ffff7ffffffbfffbg37/efffffffffbg10/"]

/-- Packed bitset 21 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask21 : Nat := sunMask% [
  "g104/bg34/97g10/bg11/dcffffbg18/6efffffffff9eafffbfbg353/9fffffffffbf9g15/7g11/bg29/7g",
  "36/cg22/7fdffffeg16/5g12/eg10/7g12/dg46/7g23/7g83/7fffffdfffffdg11/5g11/7g11/7g138/5g1",
  "2/afffbg11/bfffff7g17/7g11/7feg15/3g19/eg21/9fdg11/dfffdg181/bg17/9g28/bg28/ddffffffbg",
  "22/7bg40/effffbg17/76g16/3g19/eg10/effffffafffbfbffffbg10/7g49/bg125/ag17/bfffbg18/eg1",
  "6/7g24/effffbfbg453/bg13/efffdg17/7g41/1fffffbg41/bbbg11/bfff7g17/7g13/efffffffff3faff",
  "f3g10/"]

/-- Packed bitset 22 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask22 : Nat := sunMask% [
  "g32/bg14/effeffeg23/ag26/bg17/dg16/57g22/dcffff9bdg27/9eag25/eg329/bg23/bfffffffbfffef",
  "ffffefbfffbg11/eg50/cg22/7fdffffeff7fffffffdfffff7fffff7g17/7fffffffff7g49/7fffeg19/7g",
  "51/eg19/dfffffffff7f7fffffdfffffdfffefdfffff5g23/7fffffffffeg128/5g12/bffff7g10/bfffff",
  "b7g11/ddfff7fffff7g23/bfffffbdg12/efeg15/bfffffdg11/dg185/bfbg11/bfff9g11/9fbffbg11/bd",
  "fbg33/bg19/bfffbf3g23/3g17/eg17/ag19/3fbfbg15/efefbffffffeffffffafffbfbffffbff3fffffff",
  "bbffbg23/eg13/3eafffffbf7g123/bg21/bg35/7fffff7g23/bfbg22/dff7g14/bfffffbffbfffff3ffeg",
  "11/dg14/bg26/bg358/5g59/bfffffbg41/bbbg11/bfbfbfff3g37/bfafffbfffbffffff"]

/-- Packed bitset 23 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask23 : Nat := sunMask% [
  "ffffffffeg23/bg71/bg17/dg16/d7g22/dcffff9bdg27/dfeg387/bg11/bg78/bfffffbg11/bfffffdfff",
  "fdg42/bg53/eg287/5ffffff7fffffbffff3fffffbg10/b3g11/9g34/bg19/eg77/bg161/9g16/bg11/9dg",
  "27/dfffffffbg23/3g45/bg35/bf3g255/bg65/bg18/eg23/bfffffbg11/eg53/bg124/dfdg34/7g10/dbd",
  "g35/3fff99g132/7fffffffff9f7g53/7fffff7fffbg42/93g53/7g20/"]

/-- Packed bitset 24 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask24 : Nat := sunMask% [
  "ffffffff6g11/3g11/bg29/bg41/bg17/dg10/d89fff951ffff5g10/dfdfffdccfff9bdfffffffffbf2g17",
  "/efffb63g17/afffffbffffdffffdfbfffdffffffbg10/bbafffffffff9bg10/bfag23/bffff9ag226/abf",
  "ffdcfffff9dfffd89g10/9g10/babffffc9fff99dg34/bbfffdddg10/d7g22/b7ffffbg11/b6ffffdffffd",
  "fffffdfffffff7g11/5g10/b7ffffbeg16/efffff7g28/deg174/7g11/5fffffdfffff1g17/5fff9g17/bf",
  "3g11/dfffff7fffffffff9g18/55ffff66ffffa9ffff3fffff9g10/b3g10/b9g12/2g17/6fffb23g16/deg",
  "16/9dfffb9g16/bbg16/bg19/dg15/bbbg118/9g16/d9dffff99ffff9g11/99ffffddffff9dfffdg19/dg1",
  "0/bg17/3fffff73ffffbffffffbfffbffffffbg11/7efffffafffbbg12/ag11/6fffffffffbf3ffffbag22",
  "6/ag22/bbg17/eg10/bbffffbg29/bbffffbbg11/8g23/9fffff9g11/cg11/dg35/efffff9g11/affffbef",
  "ffffefffffbffffbffffffbg16/bfffffbbffffbfffffbg23/bag22/dfdffff37fffffbg10/5g10/d55fff",
  "ff7fff9bdg23/dfffffffffbb3fff99g120/2fffbfffffff4fffdfdfffbf3g17/6g11/dfffbg19/6fffff6",
  "fffbfbfffffeg10/72g11/dfffffffffbf1ffff7g10/bf5g11/dg23/4fffffffffbfffffbf9ff"]

/-- Packed bitset 25 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask25 : Nat := sunMask% [
  "g20/7g11/bg71/bg17/dg11/effffd7g16/dfdg23/bg17/effff7g18/eg10/dg10/dg19/efffffffffdg13",
  "/eg364/dg23/bg18/efffffffffdg42/bg17/efffff7g216/dg33/dg67/dffff7eg10/7g29/dg12/ag22/6",
  "g17/deg22/dg299/bfffff7g16/bg30/bg41/bg227/bg22/bbg17/eg16/bg35/bg12/bg23/bg17/eg47/ef",
  "ffffbg11/bffffbeg46/bbg60/dg47/dg39/dg121/ag11/eg95/eg11/dfffffffffbfbg15/bg13/dg39/bf",
  "bff"]

/-- Packed bitset 26 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask26 : Nat := sunMask% [
  "g20/7g11/bg71/bg17/dg11/abfff97fffff5g10/dfdfffdfefff9bdg11/3g17/efffbf3g17/eg328/eg11",
  "/eg22/beg10/bg78/bfffffbg11/bg10/dfffffdg36/bg17/eg34/dg288/55ffffe6ffffabffff3fffff9g",
  "11/3g11/9g12/3g17/6fffff3g17/eg21/bg55/dg15/bg138/bfffffbbg16/bg11/bg59/7g16/bg29/bg35",
  "/bg257/bbg17/eg11/bg34/bfffffbg36/9fffff9g11/cg11/dg41/bg16/befffffefffffbg11/bg22/bbg",
  "34/bg25/dffff37g16/5g11/77fffff7fff9bdg35/3fff99g120/eg11/6g29/7g35/6fffff6g35/dffffff",
  "fffbf1g15/bf5g35/6fffffffffbfffffbffff"]

/-- Packed bitset 27 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask27 : Nat := sunMask% [
  "ffffffffeg11/7g11/bg71/bg17/dg16/d7g16/dfffffdcfffffbdg11/7g21/bfbg17/eg363/bafffffcff",
  "ffbbg41/dg11/dg23/bg23/dffffdg42/bg52/deg287/55ffff77ffffefffff3g16/bbg11/9g30/6fffbg1",
  "9/eg21/bg17/bg37/dg15/bg145/9g16/bg11/9dg59/7g71/6fffffffffbf3g255/bbg17/eg46/bfffffbg",
  "12/eg23/bg17/eg53/bg16/bffffffeg40/bbg58/dfdfffff7g39/dfdg35/3fff9g133/7g11/7g53/7ffff",
  "f7g35/dg11/1g53/4g20/"]

/-- Packed bitset 28 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask28 : Nat := sunMask% [
  "g32/bg71/bg17/dg10/dcdfffddg16/dfdg21/bfeg41/eg39/bfeg21/bfeg28/bg335/dg23/bg28/dg25/d",
  "g16/bg17/efffff7g317/5dffff6g11/7g29/dg30/effff6g18/eg77/dg136/dg16/dddffff9g17/9dg10/",
  "bdg58/7g42/eg29/eg267/bbg17/eg65/ag23/bg17/eg47/efffffbg11/bffffbefffffeg40/bbg58/dfdg",
  "47/dg23/dg15/dg137/dfdg101/dg41/dg23/cg20/"]

/-- Packed bitset 29 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask29 : Nat := sunMask% [
  "ff8fefffddg11/dffff89ffff99efffeaefff8aeffff8effffaffff89fffffcefffcfeg16/eeffffeefff8",
  "fef9adfeffafaefffffffcfccef88c8ff98f9efabeaefaaeaefa8ccefffffffaaeaefa8fceffaeaefffcce",
  "fffffffeefeefeeeeef98cfefdeffefccdeefffffffcfdfefecdeffdcffefeffeefffdeefcedeefecfeffc",
  "cffefffffffdcfeefffdeeffffffffefeefccdeeffcdeeffaffefaaaaefffffffefeeefaaaaffbabbeffba",
  "aeffaafefabaaefeafaffaaaaefffffffaaeaefffeeffffffffeefeeffeeeefbaaaff9bafaf898daffffff",
  "fcfccefffffff999faffbfeaff9fcef898cafb9fcffabaeag15/ccafffffffeffeefcdceef9f8cag109/9f",
  "9fef8898ag13/a89cff9a99effbbaaf8898af8c98afffffff99f9bfacfcaf98daefffddbfffffffeeffefc",
  "cdeef9f9caffecffffcfcefffffffcfccefcdccffdedfefeffeefccccefffffffeeffffeeccefecfcefccc",
  "eefffccefffffffeefeefdddffffeeeeg109/9b8faff888afffffffcfccefccccff9ff9afafaaafccccef8",
  "888afa8g10/a8fcaf88caefffccaffffffffefeefccceef988fafdecfffdcccefffffffdfccefffffffdcd",
  "defffffffdcceffdcdceffdfcffdfccefffffffdceeefffcceffffffffefeeffcceefdfccefdfcfefcccce",
  "g13/ccccffdcdfefffffffeeeeeffeeeefecfcffdcceefecfeefccceefffcceg13/cfeeefdccdeffe8faf9",
  "d99bfffffffcfccef8fe8ff9c99afafaaaf8c88affe88afffffff8c88affcfcaf8ccaefffccaffffffffef",
  "eefccceef9f88afdecfefccceeg13/ccceffdcdfefefefefcdceefccceefecfeffcceeefecfeefccfeffff",
  "cfffffffffeeffffcccfefffffffba8fff8888ffffffffcfcfff8898fff899ffafabff8888ffcc88ffacf8",
  "ff8888ffa8fcff88caffffccffffffffeffeffccdeff988affffffffcfccefffffffcfccffcfddffdfddef",
  "effeefffccefcfdcefeffcffdfddffeffdefcfceeg19/dfdfffdfcceg109/baafffaaabffffffffefefffa",
  "aabffbabbfffbfbffaaabffeaebffaefbffaafbffaag12/efffffffffeefffffeffffffbbff9b8fff898df",
  "fffffffdfffff89f8ff9b99ffbbbbfff988ff8989ffadf8ffafaaffabfeg10/ccffffffffeffeffcdceff9",
  "988ffffffffaaafafffffffefefefbbbfffbabfafbbbfbfaaffafaabfafbbffffaaafafeaffbg11/efffff",
  "ffeeffefeeffefbaafag11/ag10/efff9f8ff9ff9afbbfaaf99f8af99f8afbff8ff9ff8afbbfeag10/cag1",
  "0/eefddfeef99f8ag109/bbbfbfaabaafffffffffeeffaeaaffbabbafbbbbbfaaaaafaaaaafbbfbffffbbb",
  "faafebfaffaefffeeag13/eeeeefbababf9affafc8f8afffffffcffcef89fcfffaffafebfaaff8fcaf88fc",
  "afa8fcff88f8ffb8fdaf88faeffffcafffffffeefeefcdfeef98f8af"]

/-- Packed bitset 30 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask30 : Nat := sunMask% [
  "g26/eg25/eg21/eg19/efffffffffeg10/bg22/dbg35/bg35/dg11/effeg11/effdffffdg17/cfffeg23/e",
  "fffffeffffffffefffffcfffffcfffffeg20/efefeg21/efefeg38/eg17/bag27/dbfffffbg12/bfbffbg2",
  "4/efbg23/bg111/bfeg19/edffffffbffffbbfbg11/eg13/efffeg23/efffffefffffbffeffffffffeg11/",
  "efcdg29/eg16/efffefffffeffffffffeffefddfffffeg221/eg28/dg17/dfffeg19/dfffeg147/bg15/ef",
  "ffffffbfffffbg11/bg21/eg42/eg17/deg21/efefeg13/eg13/eg10/effffffeg10/baffffbbg15/cdfff",
  "fffbfffffbfffffffffcfaffffdg16/cfefffffeg15/ddffffffeg220/eeffffbbg17/effffbfffffbg10/",
  "efeffffeg24/eg10/eg18/ag21/eg41/eg31/efffffeg11/bfag11/efffffffffbfffffffbfffffffefbfa",
  "g13/eg15/eg11/efffffffffefbg11/eg19/dg51/eg140/eg16/efefffffbfffffbg27/efffffefffffffe",
  "g17/eg117/"]

/-- Packed bitset 31 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask31 : Nat := sunMask% [
  "g94/eg143/eg25/eg27/eg20/dg11/eg20/efefeg64/eg236/eg19/eg15/bg25/eg33/eg332/eg370/efeg",
  "15/eg24/effffffeg59/eg299/eg21/efeg81/eg41/eg31/eg357/efeg71/eg117/"]

/-- Packed bitset 32 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask32 : Nat := sunMask% [
  "g52/eg170/eg14/effdg22/efffeg23/efffffeffffffffefffffdg11/eg20/efffeg21/efefeg38/eg18/",
  "ag77/eg137/bfeg19/eg13/bfbg11/eg13/eg27/efffffeg332/eg50/eg23/eg163/eg90/eg17/deg21/ef",
  "efeg13/eg24/effffffeg11/ag21/eg13/bg11/ag23/efffffeg244/effffffbg39/efeffffeg54/ag21/e",
  "g41/eg31/eg49/bfffffffffbfag29/eg11/eg236/eg16/efeg39/eg13/eg17/eg117/"]

/-- Packed bitset 33 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask33 : Nat := sunMask% [
  "g74/eg29/eg10/bg23/bg71/dg34/dg17/eg42/efffffefffffcg26/eg25/efeg40/eg46/dg217/bg33/ef",
  "ffeg23/efffffefffffbg11/eg11/effdg29/eg20/eg277/dg45/eg272/deg21/efeg15/eg24/effffffeg",
  "16/bbg16/dffffffbg17/ag53/eg250/bg16/efeffffeg76/eg41/eg31/efffffeg141/dg209/efefffffb",
  "g33/efffffeg25/eg117/"]

/-- Packed bitset 34 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask34 : Nat := sunMask% [
  "g26/eg77/eg106/dg26/eg25/eg27/eg20/cfffffcg95/eg257/dg14/bg25/eg33/eg29/effdg50/eg20/d",
  "fffffeg592/efeg15/eg24/effffffeg33/cdg24/effffdg40/ddffffffeg267/efeg81/eg41/eg31/efff",
  "ffeg351/efeg71/eg117/"]

/-- Packed bitset 35 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask35 : Nat := sunMask% [
  "ffafeg16/dg10/99fffffag11/efffffag11/cg30/efffdfeffaffeg13/efdcefd9d8ffd9ffffefeeeffff",
  "fffecccg14/ecffefffebefffcfeffffffffefeefeeeeeff8dfeffefffffefeg10/dfeffddfffddffffeff",
  "eefffffffcedg24/eefffdfeffffffffefefffefeefffdeeffffffffefeefffffffeffeefffeeg10/eefff",
  "fffffefeefffeg16/efeeeg14/efeeg10/efffbefaffbffafffffffefdcefffffffdbdfbffbffaffffffff",
  "fccbffdfcg22/cfag10/eeg10/cag111/bfeffffabg15/9fffffbbffffbbafffffffdf9fbg13/effcefdfd",
  "affffdfbg11/efeffeefff9cfffeeffffffeefffffffffdceffdccg11/eeg14/eg18/ceefffdg22/efeeg1",
  "13/efffffefffffffefdfefdddfffdfffffefffeffffffffcdffffcg10/edffefcfdfefffdg10/effeffff",
  "fefffdfeffeeg18/eefffffffddddg14/dcdcg23/eefffffeg14/eeeeg230/eg17/deeffdg17/ceeeg14/e",
  "efeefffffffffeg10/effffefefeffffffffaaffffbbg11/dffffddffff99fffffag10/eag23/cfffffdg2",
  "3/bg220/aaffffabbffffffffeg12/bfffffbfbffffffffefeffffefbfffffffffag36/bbffffag22/9f8f",
  "ffb99fffbbbfffffffffdcdfffdf8ffffffffebfeg10/cg15/efeffffd9afffffffffabfafffffffefffff",
  "fbbffffbfffffbg11/abffffbg10/eeg14/effffffffeffefeeg20/ag10/efffdfcffdfffbffbfaaffffff",
  "fd9f8bffffafffffffffbfeag11/ag10/efffffeeff9f8ag111/bffffeffeg15/eg23/bfbg13/efffbffff",
  "fffffefag13/efefeffefffffbfffffafag11/cffddfffffbfffffffeffffffffd8fdg15/cfdffdffag15/",
  "efffffffefff8f9ff"]

/-- Packed bitset 36 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask36 : Nat := sunMask% [
  "g21/dg11/dfffffbg17/bg11/dg59/dfffdfdfff9g19/dg15/dfffffffbg33/efffffeg14/effdfffffdg1",
  "6/eeg25/eefffffeffffffffefeg35/eefffeg21/efeg40/eg17/befag16/dffffffffdbfffffbg12/ecbf",
  "fffdg22/eg12/eg126/eg61/eg27/efffffeg289/eg24/eg17/eg19/eefffffffdg17/defeg23/eeg273/e",
  "g21/eeeg15/effeg21/effffffeg10/bag28/bffffffbg11/ag23/eg250/aeffffbg23/bfffffbg10/efeg",
  "59/ag22/dfdfffbg18/edfffff8ffffffffebg12/eg17/eg16/ag23/bfffffbg11/efffffbg10/eeg14/ef",
  "fffffffeffeffeg31/efffffdffffffbffffbbg52/eg129/eg58/eg15/ag17/eg115/"]

/-- Packed bitset 37 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask37 : Nat := sunMask% [
  "g21/dg11/dg17/efffffbg11/dg63/dfdfff9g17/efdg23/beg14/effeffeefeg14/efeg15/dfffffdg16/",
  "eeg25/eg15/eg131/bffefffffffeffeefffffffdbffbg15/ecfffdfcg36/eg130/ag38/dg17/efffefdff",
  "eg18/efefffeg28/eeffdeg28/eg19/eeg149/efffffffefffefddg29/cg10/efffefdfffeg14/effeffff",
  "feg28/effffffffddg16/dffeg23/eg21/eg252/eeg20/eeeeg14/effeg21/effffefeg40/bg299/ag10/e",
  "g12/bg16/efeg16/eg67/cg22/edfffff8ffffffffeg29/efeg16/affefffffffeg36/bg10/eeg23/effef",
  "eeg31/efffdfcffffffbg14/bf8fffffag11/eg30/eg122/eg58/eg29/efffeg14/afbg21/bg17/bg17/ef",
  "ffffffag32/"]

/-- Packed bitset 38 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask38 : Nat := sunMask% [
  "g21/dg10/bdg17/eg48/efffffeg26/dfdffd9g17/dfdg23/beg14/effefeeefeffcdfeffffffffefeg10/",
  "dffffddffffdg16/ceg25/eg15/efffffeffffffdg10/efeefffffffeffeeg25/efeffffeg16/effeeg14/",
  "eg265/bg14/dg21/eg23/efefffeffffdg28/eg28/eg19/eeg26/effeg134/dg23/dg22/dg56/eefffffff",
  "dfddg14/ddfdg23/eeg20/eefeg249/eg21/eeeg16/eg23/effffefefeg38/bbg71/bg226/ag10/eg12/bg",
  "16/efeg16/ag36/bg35/bbg16/effffffag38/efefffffbbfffffffffaffafffffffeg12/bg17/efffffbg",
  "11/eg23/effefeeg35/dfdg75/dfdg117/effeg85/efffeg14/afag11/dfffffffffbg16/dbfdg20/dffag",
  "15/eg11/afbff"]

/-- Packed bitset 39 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask39 : Nat := sunMask% [
  "g32/9g71/dg29/dfffd9g18/dg52/9dg10/eg12/dffffddfffddg16/ceg41/efffffeffffffdg25/eg25/e",
  "feg40/eg26/eg19/dfdg215/bg33/efffeg23/efffffefff9g13/eg11/effdeg28/eg18/efeg164/dg112/",
  "dg17/dg27/eg254/eg17/deg21/eeeg15/eg24/effffffeg17/bg11/dffffdfffff99g17/bg23/dg29/bg2",
  "26/bbg22/bg16/efeffffeg48/bg35/bg33/eg31/efffffbg10/abfag20/bg17/abffffbg10/eeg23/effe",
  "ffeg233/effeg15/eg39/eg31/efeffeg35/bg17/bg53/bffff"]

/-- Packed bitset 40 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask40 : Nat := sunMask% [
  "g27/dffff9g18/eg10/9dfffffeg34/ag28/dddffddg16/bdddg14/bffffffbfbg26/99dg12/eg10/dffff",
  "ddfffddg16/cffeg23/eg17/effcfdeg14/bfaeefffffffeffeefffffffffbg15/efaffffefeffbbbfffff",
  "ffffbbg16/eefeffffffffbaeg225/eg25/bbg26/9df9ffaeg22/eeffffeefeffbfbg13/eg10/ceffdfdg3",
  "5/dg10/eeeg148/bbg14/dfffffffbbg13/99fbg15/bffbfbbfbg20/dfffff99g34/dfdg15/ddfdfffffff",
  "fdfdg10/eeeeg20/eceeg13/effeeg14/effffdddg16/eg16/eefeeg25/cffeeffeffeg115/efefeg14/cc",
  "fffffdg15/cecffffcfeffdfffffeefefffeg16/eeffffeecfeg15/bbg15/eg23/efefffffaffffbbfffff",
  "ffffafag17/efffefeffffbg225/efefffffffffeg12/bbg15/efeffffeg48/bfffffffffafag23/bbg14/",
  "efeffffffaffbfbbffeffeg23/effefefffffag11/afafffffffeg36/bffffbbbfbfebffbg19/efffeg73/",
  "9ff9bfbbffbg31/ddg118/bffaag10/efffeeffffffbbg13/eeeeg11/bbfbfffbfafffeg19/eeeeefbeffb",
  "fffffffeffag11/dfffffffffbg17/bg10/99f9ffffffffaafbg14/eeffffcffeff98ffff"]

/-- Packed bitset 41 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask41 : Nat := sunMask% [
  "g32/bg71/bg33/ddg71/9g24/dfffffdfffddg16/eg49/dg57/efeg39/eeg298/eg23/eefffffeffffffbg",
  "13/eg11/effdg48/efeg277/dfdg43/eg21/cfeg233/eg14/deg21/efeg15/eg23/eeffffffefeg15/bg88",
  "/effffffbg267/efeffffeg48/bg35/bg33/eg31/efffffbg214/dg122/eg15/efffffffbg13/efeg19/bf",
  "efffeg21/efeffeffbg32/bg71/bffff"]

/-- Packed bitset 42 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask42 : Nat := sunMask% [
  "g32/bg29/bg41/bg28/dddfffdg17/dfdg23/bg27/9dg12/eg10/dffffddfffddg16/cffeg23/eg17/eg39",
  "8/bdffffbeg23/effffeeffffffbg78/eg188/ddg90/dg16/dfdg10/dg12/eg21/eeg341/bg40/eg12/bg4",
  "1/bg237/eg12/bbg15/efeg53/bfffffffffbfbg23/bbg14/efeffffffaffbg37/efffffbg11/bffffffff",
  "feg36/bfffffbbg105/9ffdffbg36/dg118/bffbg23/bg14/eeg16/bg29/effffffeg13/ag11/dffffffff",
  "fbg17/bg11/dfdffffffffbffbg15/eg11/8ffff"]

/-- Packed bitset 43 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask43 : Nat := sunMask% [
  "g32/bg29/bg41/bg28/dg23/dg23/bg29/9g24/dfffffdffffdg461/dg42/bg359/dg16/dg12/dg286/dg4",
  "38/bg71/bg11/bg23/bg71/bg214/dg251/bg17/bg11/9g41/9ffff"]

/-- Packed bitset 44 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask44 : Nat := sunMask% [
  "g32/bg29/bg41/bg33/ddg71/9g24/dfffffdfffddg16/cg49/dg99/eeg292/ddffffeg24/eg12/bg28/dg",
  "328/dfdg15/dg11/dfdg13/eg21/dfeg32/eg41/effeg29/effeg137/dg29/cffffdfffffeg23/eeffffff",
  "ffeg379/eg55/bg65/bfffeg37/bg171/dfffbg38/dg137/effffffffbg13/eg15/bfffffbfefffeg20/ef",
  "feffeg35/bg29/bg28/eg12/bffff"]

/-- Packed bitset 45 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask45 : Nat := sunMask% [
  "g26/cfffffbg41/cg29/ag10/bg22/d9g71/9g24/dfefffdfffddg16/eg27/eg20/ddfeffddg23/efeg67/",
  "eeg46/dddg57/efffffffefefffdg142/b9g33/efffeg23/effdffffff9fbg21/efeffdg48/efeg20/dg25",
  "6/dg24/dg20/eg20/dffeg253/dg24/dg10/efffffcg17/eeffffffefeg15/bg11/cffffdfffff99g15/ef",
  "ffffedg16/cg17/efffffddfffffd8g29/dfffdfdg15/efffffeg17/efefeg159/eg27/efefffeg36/eg12",
  "/bg57/eg11/eg31/efffffag141/dg72/dg132/effffeefffffbg15/efag21/eg25/effffeg112/"]

/-- Packed bitset 46 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask46 : Nat := sunMask% [
  "g26/cg77/eg10/bg23/bg71/dg34/dg17/eg48/dffeffdg94/eeg46/dfdg57/eg13/dg181/eg35/bg26/dg",
  "71/dg256/dg24/dg334/eg23/eeffffffeg29/dffffdffffffdg22/dg40/ddg274/eg42/eg82/eg31/efff",
  "ffeg141/dg211/eg71/eg117/"]

/-- Packed bitset 47 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask47 : Nat := sunMask% [
  "g32/bg41/cg29/ag33/d9g71/9g24/dfffffdfffddg16/eg48/ddffffddg93/eeg46/dfdg57/eg156/bg34",
  "/efffeg23/efffffffff9fbg23/effdg48/efeg20/dg256/dg45/eg23/eg289/eg23/eeffffffefeg15/bg",
  "11/dffffdg71/dffffffbg267/efffffeg49/bg57/eg11/eg31/efffffag353/efffffbg39/eg25/effffe",
  "g112/"]

/-- Packed bitset 48 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask48 : Nat := sunMask% [
  "g26/dfffffbg71/bg33/ddg71/9g24/dfffffdffffdg16/eg48/ddg99/eeg46/dfdg57/eg13/dg177/eg37",
  "/bg28/dg71/dg256/dg24/dg20/eg23/eg278/dg10/eg23/eeffffffffeg27/dffffdg71/dffffffdg33/d",
  "fdg15/efffffeg17/efffeg187/eg55/bg57/eg11/eg37/bg352/eg46/eg30/eg112/"]

/-- Packed bitset 49 in the quad geo2r07pos y certificate. -/
noncomputable def certificateQuadGeo2R07PosYMask49 : Nat := sunMask% [
  "g26/dg184/9g35/dg16/eg48/dffeg97/eeg46/dddg57/eg13/dg181/eg23/eg11/bg26/dg71/dg256/dg2",
  "4/dg44/eg289/eg23/eeffffffffeg27/dffffdg70/ddfffffdg34/dfdg15/efffffeg209/efffffeg107/",
  "eg11/eg581/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R07PosYMask0
private noncomputable def m2 : Nat := (sunMask% ["g2592/"])
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := certificateQuadGeo2R07PosYMask1
private noncomputable def m5 : Nat := (sunMask% ["g2592/"])
private noncomputable def m6 : Nat := (sunMask% ["g2592/"])
private noncomputable def m7 : Nat := (sunMask% ["g2592/"])
private noncomputable def m8 : Nat := certificateQuadGeo2R07PosYMask2
private noncomputable def m9 : Nat := certificateQuadGeo2R07PosYMask3
private noncomputable def m10 : Nat := certificateQuadGeo2R07PosYMask4
private noncomputable def m11 : Nat := (sunMask% ["g2592/"])
private noncomputable def m12 : Nat := certificateQuadGeo2R07PosYMask5
private noncomputable def m13 : Nat := certificateQuadGeo2R07PosYMask6
private noncomputable def m14 : Nat := (sunMask% ["g2592/"])
private noncomputable def m15 : Nat := certificateQuadGeo2R07PosYMask7
private noncomputable def m15c0 : Nat := certificateQuadGeo2R07PosYMask8
private noncomputable def m16 : Nat := certificateQuadGeo2R07PosYMask9
private noncomputable def m17 : Nat := certificateQuadGeo2R07PosYMask10
private noncomputable def m18 : Nat := certificateQuadGeo2R07PosYMask11
private noncomputable def m19 : Nat := certificateQuadGeo2R07PosYMask12
private noncomputable def m20 : Nat := certificateQuadGeo2R07PosYMask13
private noncomputable def m21 : Nat := certificateQuadGeo2R07PosYMask14
private noncomputable def m22 : Nat := certificateQuadGeo2R07PosYMask15
private noncomputable def m23 : Nat := certificateQuadGeo2R07PosYMask16
private noncomputable def m24 : Nat := certificateQuadGeo2R07PosYMask17
private noncomputable def m25 : Nat := certificateQuadGeo2R07PosYMask18
private noncomputable def m26 : Nat := certificateQuadGeo2R07PosYMask19
private noncomputable def m27 : Nat := certificateQuadGeo2R07PosYMask20
private noncomputable def m28 : Nat := certificateQuadGeo2R07PosYMask21
private noncomputable def m29 : Nat := certificateQuadGeo2R07PosYMask22
private noncomputable def m30 : Nat := certificateQuadGeo2R07PosYMask23
private noncomputable def m31 : Nat := certificateQuadGeo2R07PosYMask24
private noncomputable def m32 : Nat := certificateQuadGeo2R07PosYMask25
private noncomputable def m33 : Nat := certificateQuadGeo2R07PosYMask26
private noncomputable def m34 : Nat := certificateQuadGeo2R07PosYMask27
private noncomputable def m35 : Nat := certificateQuadGeo2R07PosYMask28
private noncomputable def m36 : Nat := certificateQuadGeo2R07PosYMask29
private noncomputable def m37 : Nat := certificateQuadGeo2R07PosYMask30
private noncomputable def m38 : Nat := certificateQuadGeo2R07PosYMask31
private noncomputable def m39 : Nat := certificateQuadGeo2R07PosYMask32
private noncomputable def m40 : Nat := certificateQuadGeo2R07PosYMask33
private noncomputable def m41 : Nat := certificateQuadGeo2R07PosYMask34
private noncomputable def m42 : Nat := certificateQuadGeo2R07PosYMask35
private noncomputable def m43 : Nat := certificateQuadGeo2R07PosYMask36
private noncomputable def m44 : Nat := certificateQuadGeo2R07PosYMask37
private noncomputable def m45 : Nat := certificateQuadGeo2R07PosYMask38
private noncomputable def m46 : Nat := certificateQuadGeo2R07PosYMask39
private noncomputable def m47 : Nat := certificateQuadGeo2R07PosYMask40
private noncomputable def m48 : Nat := certificateQuadGeo2R07PosYMask41
private noncomputable def m49 : Nat := certificateQuadGeo2R07PosYMask42
private noncomputable def m50 : Nat := certificateQuadGeo2R07PosYMask43
private noncomputable def m51 : Nat := certificateQuadGeo2R07PosYMask44
private noncomputable def m52 : Nat := certificateQuadGeo2R07PosYMask45
private noncomputable def m53 : Nat := certificateQuadGeo2R07PosYMask46
private noncomputable def m54 : Nat := certificateQuadGeo2R07PosYMask47
private noncomputable def m55 : Nat := certificateQuadGeo2R07PosYMask48
private noncomputable def m56 : Nat := certificateQuadGeo2R07PosYMask49

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [7, 22232, 22281, 25008, 50279, 64937, 59125, 40405, 6844, 25029, 118209, 70571, 167135, 168385,
    168354, 127135, 59488, 27951, 44327, 78207, 16974, 59148, 167136, 135885, 167184, 22727,
    193206, 127417, 70716, 64059, 29148, 7122, 25194, 7090, 40878, 70962, 7680, 167797, 112950,
    146660, 59848, 119811, 7423, 25226, 29186, 609, 167733, 78588, 107925, 189757, 129277, 40921,
    141770, 66009, 24315, 68084, 50478, 7113, 7623, 115159, 18154, 59913, 167759, 8163, 95943,
    22829, 18024, 68431, 71048, 81461, 43810, 44786, 180193, 197525, 24509, 44842, 86482, 117562,
    45017, 164201, 120763, 7647, 65963, 201978, 120834, 25390, 86204, 81440, 141205, 66141,
    136734, 61292, 8006, 34443, 2674, 51414, 162939, 176621, 98973, 120747, 189151, 97865, 79620,
    77151, 86284, 209249, 174011, 176830, 174310, 113382, 175592, 19729, 168988, 225671, 149264,
    183768, 60808, 180127, 91936, 70872, 187699, 216059, 35300, 113327, 170232, 106725, 60791,
    121144, 202005, 60393, 108914, 8714, 218685, 19037, 195211, 61418, 134301, 206444, 64210,
    107938, 66098, 43545, 24392, 222668, 46515, 140498, 61728, 102790, 69304, 92713, 174050,
    46233, 81934, 147799, 145670, 74011, 100531, 201787, 213198, 78867, 175979, 127721, 227336,
    60874, 125471, 25772, 26009, 34717, 113828, 31701, 182374, 216894, 66189, 201160, 106746,
    65482, 221361, 101190, 81235, 234087, 96330, 130021, 178368, 136654, 92415, 86744, 125709,
    28980, 9499, 130294, 74300, 176746, 113877, 172984, 42723, 193621, 217400, 201907, 163389,
    11974, 107831, 113240, 194785, 9561, 40794, 115780, 108056, 65270, 182338, 11637, 82073,
    128895, 47201, 127954, 82092, 32342, 127460, 157395, 142347, 8822, 129639, 10940, 46814,
    192571, 207418, 134543, 10011, 73886, 96714, 92465, 39088, 34890, 90997, 85112, 82436, 26306,
    77112, 3567, 68193, 81289, 93105, 47677, 46380, 47686, 134979, 157619, 202108, 64647, 35923,
    265156, 180301, 74688, 202128, 54984, 36044, 238925, 202150, 232065, 213399, 255475, 130660,
    125975, 202198, 109939, 155972, 110006, 157681, 136015, 235332, 169618, 20635, 12922, 12956,
    240391, 259492, 247084, 202216, 69831, 87506, 203876, 202224, 79209, 202246, 185863, 86912,
    185889, 106895, 55633, 83518, 139004, 237709, 127060, 222520, 100563, 157099, 236533, 195115,
    262670, 81082, 245326, 152943, 202383, 235992, 228926, 158676, 103815, 64753, 224552, 197056,
    110697, 13915, 93782, 27406, 158725, 186185, 234169, 197087, 197103, 202437, 93842, 68728,
    14287, 193534, 253100, 56507, 202492, 214555, 48445, 237894, 100349, 217903, 178784, 97721,
    264478, 227036, 227048, 111219, 14632, 202540, 219756, 104320, 250965, 202549, 80434, 193418,
    214580, 204943, 37413, 250247, 194567, 80596, 70030, 199551, 208175, 151446, 111453, 171893,
    132415, 154933, 97734, 15160, 178943, 75760, 101893, 177885, 112792, 23790, 172013, 198448,
    24920, 167626, 263782, 169235, 253525, 257248, 260856, 264236, 172033, 155135, 252833, 205089,
    202662, 173437, 113820, 228692]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat := [6786]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 24 m2 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [6786]
private theorem eq3 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, 4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [63739, 56, 22320, 44134, 6884, 31303, 7024, 40249, 127365, 95836, 217302, 65791, 29390, 120486,
    135856, 63990, 63883, 86133, 42004, 120333, 22357, 7061, 127328, 7079, 64086, 33636, 164014,
    22597, 27952, 7675, 34488, 200852, 18410, 72779, 943, 50994, 96066, 70721, 73028, 84501,
    43489, 125166, 128743, 101682, 1187, 7849, 194039, 72947, 105820, 28555, 189727, 24122,
    141745, 115116, 183005, 182986, 28203, 29702, 61378, 174587, 184990, 122279, 306, 23157,
    38597, 1390, 66650, 95930, 86308, 120376, 142090, 222635, 164426, 167764, 26536, 26025, 64250,
    42519, 23119, 73990, 50533, 42065, 91437, 86409, 18518, 134485, 156728, 98204, 176793, 98183,
    155834, 214382, 185094, 107310, 154709, 61665, 46856, 174552, 70405, 141947, 26237, 119919,
    52909, 92488, 32655, 88189, 91312, 141116, 102666, 38711, 60189, 1010, 31491, 145622, 203473,
    237458, 119374, 18534, 113338, 19101, 155822, 80018, 53635, 117832, 20090, 32481, 164933,
    142175, 35355, 98335, 170522, 213041, 42493, 109007, 164803, 3345, 162987, 109151, 114592,
    11465, 103041, 100855, 23542, 198836, 85759, 10661, 115447, 126982, 141129, 126931, 145770,
    262005, 204236, 147040, 125988, 36141, 88561, 190595, 203030, 13036, 126061, 62394, 162451,
    110209, 152710, 122842, 165621, 201240, 232471, 259530, 106131, 119497, 13885, 93743, 13945,
    175660, 216142, 198087, 107987, 141163, 131691, 166023, 262586, 104290, 235020, 155188,
    139477, 146079, 252118, 242520, 228603, 179892, 104568, 43224, 226874, 174183, 75798, 210527,
    98627, 224980, 203603, 219937, 100096, 256899]
private theorem eq4 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 4, 1) (1, 0, 1) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [6786]
private theorem eq5 : m4 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, 8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [6786]
private theorem eq6 : m4 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, 8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [6786]
private theorem eq7 : m4 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 24 m7 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [26, 41974, 22393, 6854, 33551, 193, 102059, 16916, 101932, 59220, 25121, 40278, 120504, 28417,
    328, 59468, 519, 134048, 188779, 245553, 159571, 124858, 167161, 27972, 159075, 25947, 135,
    50387, 60069, 28476, 210073, 951, 38496, 86053, 165, 17225, 96197, 32067, 65853, 38885, 91715,
    1356, 100413, 28024, 71244, 129840, 10267, 108082, 86041, 60063, 1237, 38909, 98164, 91704,
    22977, 168407, 23253, 163693, 164369, 120942, 119201, 28738, 164341, 84558, 26430, 2996,
    151858, 46489, 1720, 68647, 167388, 130316, 96845, 92883, 30131, 119934, 82523, 147990,
    136368, 108198, 71830, 126010, 4720, 83086, 36372, 248843, 191015, 139342, 94084, 94165,
    264160, 210883, 235067]
private theorem eq8 : m4 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [59097, 26, 41974, 63739, 6854, 22393, 29135, 56, 22320, 44134, 193, 40278, 28417, 40249, 38496,
    86133, 217302, 65791, 120504, 64016, 120333, 127328, 63990, 31303, 102059, 22597, 64084,
    245553, 27952, 519, 188779, 167161, 91564, 120634, 595, 168407, 17225, 184444, 127430, 145443,
    7675, 50682, 96066, 194039, 72947, 64272, 27972, 29486, 60069, 34267, 124997, 65102, 163987,
    29905, 18410, 51167, 78770, 188316, 95930, 192293, 71244, 198559, 134048, 86041, 24122, 28618,
    32067, 91715, 22977, 23253, 221340, 120942, 164426, 30131, 190121, 85742, 136368, 108198,
    108082, 96197, 38711, 40532, 38564, 167259, 45104, 1191, 60063, 141745, 91704, 100413, 2712,
    163693, 164377, 86409, 169410, 164341, 84558, 26430, 155383, 61665, 35355, 46856, 61717,
    200122, 2369, 175878, 68647, 47020, 64515, 103041, 119934, 169024, 42390, 39195, 93337, 88189,
    182461, 136346, 91312, 145700, 147990, 195444, 102981, 214860, 177038, 219343, 160569, 142934,
    203030, 126061, 86890, 248843, 130939, 152710, 74918, 13448, 139342, 5666, 212891, 228603,
    210883, 166166, 235052, 210527]
private theorem eq9 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 4, 3) (1, 0, 1) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [97484, 31910, 155307, 7153, 67, 451, 7079, 107649, 17315, 68981, 6996, 120523, 25308, 124858,
    173947, 24298, 60262, 32629, 29390, 59272, 38590, 80741, 45232, 1390, 164154, 8699, 180242,
    2996, 71185, 26025, 52485, 70405, 82406, 11465, 30146, 118844, 90279, 210924]
private theorem eq10 : m9 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, 8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [6786]
private theorem eq11 : m9 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, 8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [33551, 31910, 7153, 451, 7079, 183005, 25947, 135, 328, 25308, 63883, 124858, 59220, 189727,
    24298, 159075, 165, 50387, 306, 59468, 50533, 60006, 1390, 28024, 237458, 98204, 2996, 92883,
    109143, 32655, 160461, 88292, 145784, 4720, 36580, 208018, 249087, 221845]
private theorem eq12 : m9 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 24 m12 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [25002, 24014, 97484, 33551, 31910, 23989, 67, 120523, 135, 68981, 59220, 451, 70656, 124858,
    7153, 328, 24298, 167312, 33961, 22482, 165, 59468, 50533, 1100, 80741, 45232, 60006, 180242,
    185094, 52485, 217446, 92883, 32655, 88292, 176925, 4721, 221845]
private theorem eq13 : m9 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [6786]
private theorem eq14 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 2, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [16815, 169378, 22242, 58, 33551, 65, 50289, 22298, 29351, 33980, 70575, 64002, 22438, 59148,
    135881, 173672, 127135, 41047, 179031, 17275, 33636, 488, 17099, 25259, 59468, 31269, 59279,
    50954, 31491, 86204, 17785, 91715, 59693, 137831, 120714, 129260, 65963, 128743, 78602, 7415,
    34130, 34205, 78289, 118228, 72704, 125072, 50764, 43457, 7290, 87605, 141079, 1151, 64149,
    68431, 192256, 50864, 141205, 17547, 124963, 38645, 196905, 46397, 34541, 141811, 164205, 981,
    60006, 51202, 25239, 128766, 890, 51062, 51124, 127453, 51055, 40473, 7259, 66058, 91624,
    167226, 162273, 189151, 187760, 29219, 51113, 1319, 44684, 60301, 72758, 44996, 24509, 84501,
    193469, 134301, 207388, 9137, 2068, 194483, 2904, 217121, 155814, 140418, 1720, 170232,
    195474, 2274, 175592, 46598, 107751, 52143, 190065, 8973, 117719, 1825, 162337, 26447, 155382,
    32195, 24376, 35293, 60921, 92076, 151866, 138345, 115245, 92099, 168958, 2306, 101004, 77074,
    81589, 32036, 167333, 42222, 9811, 61551, 99544, 179360, 92390, 19340, 96673, 54436, 90962,
    39053, 149427, 9509, 26798, 154783, 87935, 35087, 3982, 173175, 187880, 151538, 29756, 32751,
    86805, 2659, 138525, 47677, 47253, 185417, 79616, 184842, 86286, 194663, 207360, 31563,
    121128, 90921, 193072, 87745, 86395, 129512, 192293, 86302, 119201, 84641, 149296, 146439,
    119988, 2024, 187709, 176793, 174003, 121897, 151991, 203446, 198357, 137898, 45520, 23086,
    241179, 114369, 179875, 118470, 46782, 102512, 198237, 106744, 175937, 20043, 52620, 20090,
    175612, 174054, 35531, 10224, 39086, 152152, 109151, 19407, 66548, 54015, 175706, 113471,
    82426, 72547, 218386, 102923, 9561, 40794, 114216, 60669, 112424, 115786, 65583, 102945,
    69238, 122160, 80807, 66633, 10797, 102975, 126929, 34622, 114339, 180464, 52437, 203979,
    79981, 29820, 19939, 164708, 19315, 35491, 147807, 113430, 127490, 211213, 225283, 195552,
    11425, 130231, 85046, 142210, 11974, 32655, 179553, 11530, 121038, 54165, 130096, 18734,
    23542, 30229, 11630, 113937, 10576, 11659, 90158, 82523, 81277, 74123, 54296, 129779, 125101,
    233927, 173064, 3427, 113240, 115769, 203208, 32692, 86121, 193732, 109601, 256759, 198138,
    258093, 229120, 77500, 260882, 155938, 4364, 12610, 207500, 207516, 219406, 55103, 169349,
    130720, 198602, 181154, 207578, 159881, 69730, 233083, 171079, 122531, 230434, 160571, 90318,
    177250, 165389, 265182, 192782, 195840, 152726, 202304, 20819, 86912, 246500, 83489, 264398,
    103674, 116369, 180347, 64717, 4995, 143190, 83589, 13673, 262504, 96968, 69890, 253200,
    13713, 195227, 168496, 71987, 173258, 110490, 178677, 114751, 13857, 55783, 36871, 93766,
    194199, 263022, 211415, 207846, 114017, 42929, 118082, 21083, 68286, 21093, 197087, 191025,
    207880, 239520, 93918, 197142, 173798, 97010, 5446, 250564, 122913, 207958, 258695, 93963,
    21328, 223044, 169984, 231969, 236085, 261535, 260427, 116909, 68742, 216514, 239224, 116938,
    208042, 210420, 208060, 97083, 75434, 194412, 212891, 161357, 206153, 227036, 227318, 150653,
    206998, 208128, 191284, 204889, 205859, 139493, 208153, 243245, 179791, 243688, 144292,
    186458, 6089, 6111, 6127, 151432, 208175, 166248, 111453, 179618, 208223, 257205, 167586,
    208234, 132477, 236945, 98548, 250001, 256434, 156070, 235390, 119140, 100056, 68942, 57117,
    43257, 188535, 263256, 186496, 197216, 153760, 15318, 206686, 123846, 6413, 234581, 37657,
    244491, 211943, 208308, 75822, 208320, 253525]
private theorem eq15c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [260856, 250856, 244228, 252833, 33900, 257399, 126482, 208419, 132804, 207156, 72280, 206944,
    139719, 206399, 258632, 111619, 139804, 255426, 139865, 132923, 141615, 212126, 175455, 95054,
    178955, 139963, 233769, 148790, 249263, 189445, 154251, 245096, 184146, 205231, 199773, 64873,
    15686, 67758, 133073, 158856, 250696, 198619, 77787, 249282, 95256, 97352, 95276, 255778,
    105381, 95304, 166741, 237393, 124256, 252226, 67802, 154443, 128499, 198181, 197385, 196695,
    76463, 68560, 23877, 101589, 208560, 226216, 208639, 206800, 265197, 140150, 146354, 234336,
    150263, 76556, 206844, 214228, 133866, 58724, 58739, 154490, 208665, 38367, 206980, 50070,
    67897, 207324, 208703, 218289, 30816, 76806, 162235, 140227, 187264, 16789, 105785, 196863]
private theorem eq15c450 : m15c0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [26, 40405, 63739, 25008, 63830, 44134, 22320, 25002, 28892, 141095, 42004, 44344, 16960,
    120486, 31225, 306, 188251, 65808, 50387, 6884, 65791, 167207, 86133, 137412, 168364, 29390,
    17320, 25192, 68820, 31910, 50478, 193206, 165, 68073, 7024, 65002, 22357, 127365, 65051,
    70913, 609, 151104, 7297, 64141, 30905, 101631, 28568, 137812, 194047, 61282, 44862, 636,
    127425, 34488, 169469, 29702, 29598, 71048, 184590, 141745, 81461, 7694, 198197, 31522,
    146789, 51229, 189727, 100155, 125166, 943, 50533, 17985, 112932, 73165, 42623, 60741, 95879,
    60189, 38597, 167251, 25208, 89882, 1478, 151133, 91925, 159018, 222635, 184990, 155337,
    19729, 129455, 26564, 31582, 158544, 176665, 8950, 208803, 187423, 98281, 208848, 34871,
    71589, 122047, 97690, 187397, 86775, 93415, 176924, 47686, 38711, 17568, 25390, 38885, 45175,
    178336, 8647, 73278, 1448, 119374, 120376, 156728, 106039, 185094, 84852, 51855, 92341, 81895,
    42270, 203465, 66528, 208819, 125787, 35593, 203733, 109496, 119065, 121622, 88232, 53356,
    76976, 209303, 93105, 142347, 208879, 110006, 257687, 208886, 195824, 137033, 208943, 262984,
    103612, 198245, 42824, 218437, 241618, 99898, 119791, 254350, 128147, 159459, 248612, 153341,
    140812, 210824, 111125, 27468, 181719, 213825, 75774, 255159, 174183, 229058, 263883, 119326,
    191470, 215938, 241362, 189413, 146264, 166800, 87270, 196730, 172520, 200612, 206229, 250747,
    124520, 209125, 38264, 80648, 159970, 135827, 39763, 259723]
private theorem eq16 : m15 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [7, 22281, 25029, 50279, 95836, 136254, 118209, 28431, 164000, 28555, 50513, 245553, 225598,
    947, 22727, 78588, 7111, 22640, 167733, 27952, 70716, 64047, 222453, 172776, 17916, 197525,
    198276, 168003, 63990, 169958, 65853, 7475, 7675, 102138, 64356, 164442, 26025, 20175, 217400,
    103041, 157395, 59783, 23157, 45104, 7647, 86490, 1390, 198264, 95930, 108912, 134485, 174587,
    98204, 2102, 151913, 93278, 9499, 230392, 92465, 52909, 42723, 127721, 250772, 53399, 125988,
    85293, 197033, 106895, 55633, 36669, 261154, 240607, 248877, 117419, 72301]
private theorem eq17 : m16 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 24 m17 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [70273, 39778, 29135, 50279, 44178, 50338, 17044, 28553, 44440, 136254, 68974, 6988, 167733,
    70699, 164000, 120602, 43949, 128612, 59234, 79470, 50913, 17916, 169958, 91833, 120816,
    96109, 59956, 64356, 64372, 157329, 92465, 211339, 45040, 98164, 86490, 84637, 25614, 7937,
    42196, 31686, 127770, 179980, 2102, 151913, 86521, 70883, 20200, 109304, 71546, 52911, 18687,
    103041, 90071, 100855, 157364, 224400, 35226, 130149, 46380, 93135, 71372, 85877, 265210,
    85268, 36677, 262807, 14007, 5484, 144033, 240607, 68550, 192065, 223538]
private theorem eq18 : m16 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [179079, 22381, 39778, 167778, 24067, 167733, 40278, 164000, 136254, 68974, 180715, 50513, 6988,
    76872, 7871, 63911, 22727, 17044, 28553, 187, 50913, 172776, 29552, 8296, 64166, 169958,
    34450, 101969, 60204, 129335, 91833, 34063, 78588, 175838, 17916, 92807, 157329, 92479,
    200669, 2037, 188805, 1737, 45999, 9312, 3822, 168003, 217400, 237266, 146934, 406, 108812,
    25898, 42381, 45040, 7475, 23194, 120816, 102138, 202005, 204041, 174587, 151913, 64450,
    86521, 92305, 20200, 18687, 185199, 54066, 157364, 118806, 107087, 211339, 155183, 190643,
    252467, 255669, 5484, 214516, 248877, 218974, 68550, 196809, 223538]
private theorem eq19 : m16 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [7, 22381, 22222, 25029, 135, 50279, 63911, 118209, 124858, 28431, 167733, 50513, 28553, 22727,
    72443, 172776, 225598, 29552, 105835, 38496, 40278, 406, 27952, 7111, 78588, 119811, 2037,
    20175, 65853, 175838, 17916, 198276, 95930, 26498, 47057, 230392, 157329, 92465, 217400,
    53399, 63990, 169958, 23157, 59636, 129335, 7647, 86490, 169411, 117805, 3011, 71546, 52909,
    92883, 82436, 11516, 70460, 93135, 102666, 85293, 116713, 201409, 191015, 5484, 117258,
    248877, 6193, 252793]
private theorem eq20 : m16 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [63830, 29135, 22373, 39778, 141095, 168364, 22640, 101931, 65808, 158460, 68974, 44344, 7024,
    42004, 31225, 44440, 150449, 40770, 91504, 72409, 28553, 6988, 25192, 40761, 76872, 167778,
    33624, 17320, 193206, 70579, 70699, 192221, 306, 444, 17044, 164000, 28568, 86465, 17568,
    101631, 23194, 70913, 124894, 179230, 84333, 151104, 72425, 70338, 187384, 820, 24359, 45084,
    65051, 65981, 71048, 609, 44639, 172746, 28674, 128612, 101682, 8163, 108812, 1027, 17592,
    45153, 61282, 44862, 636, 50913, 201860, 248487, 8322, 97929, 50723, 81461, 91833, 120816,
    688, 125049, 100747, 50845, 86245, 43949, 194047, 189784, 198197, 134117, 51229, 7752, 51096,
    45040, 98164, 179189, 167275, 113049, 8178, 7680, 17916, 943, 129416, 222635, 146816, 162944,
    209324, 195344, 60741, 95879, 30940, 184590, 42381, 34582, 17985, 112336, 25208, 198265,
    169469, 90727, 207020, 78413, 119887, 69438, 151913, 192320, 53491, 118325, 100835, 134308,
    185094, 45982, 206506, 219197, 18637, 206458, 189999, 174265, 129911, 141403, 46814, 29838,
    77284, 92621, 157329, 92479, 70443, 67081, 112580, 93068, 176924, 34121, 18138, 8647, 125429,
    43584, 42196, 214769, 119374, 1478, 151133, 2103, 42601, 206031, 155337, 219156, 23349,
    168988, 134331, 73213, 91441, 149859, 138393, 52548, 134512, 53601, 192514, 102741, 52627,
    84917, 11006, 72530, 10208, 29856, 106075, 23529, 145505, 54033, 97690, 187397, 54127, 54130,
    157364, 224400, 157477, 147811, 167356, 65550, 107107, 138235, 234120, 41555, 2579, 209303,
    40597, 145737, 44066, 170704, 35735, 211339, 142347, 84637, 244158, 169048, 77957, 203473,
    8480, 164392, 204028, 109213, 157228, 179980, 60874, 107243, 114460, 52066, 134253, 134276,
    39904, 31582, 38672, 8950, 208803, 96446, 107225, 19926, 9417, 114402, 9907, 109234, 32481,
    222413, 81895, 20200, 120086, 99627, 99051, 90987, 151191, 169015, 18687, 71589, 237266,
    100866, 26905, 118806, 175956, 60628, 39222, 195054, 190212, 28593, 107087, 53323, 88232,
    35226, 74156, 102651, 130149, 11799, 71372, 30270, 206520, 78446, 204153, 109655, 188916,
    82915, 85268, 169164, 137651, 86939, 136436, 88902, 180618, 209397, 165638, 139179, 178703,
    206590, 259927, 14007, 56247, 209241, 5484, 128147, 206613, 104067, 78449, 171617, 123223,
    259201, 131782, 180665, 197910, 14622, 75461, 253373, 201459, 209750, 246736, 49004, 191387,
    75760, 148761, 254450, 205071, 75841, 241362, 260158, 75964, 65711, 72301, 156114, 57534,
    15548, 180435, 186814, 135615, 206966, 95166, 57697, 85369, 254106, 253105, 37864, 58076,
    223389, 252211, 68550, 209820, 85514, 206214, 206229, 105604, 192065, 58633, 166961, 241400,
    126695, 90840, 84149, 172670, 196793, 159970, 231703, 223538]
private theorem eq21 : m15 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [70273, 26, 179081, 63739, 136254, 28892, 44134, 127365, 167207, 65791, 16960, 28055, 40237,
    65002, 16984, 29390, 18368, 16997, 147549, 70634, 31910, 59234, 68820, 60189, 167251, 45175,
    178336, 156602, 146789, 159018, 146705, 38711, 60204, 38597, 25382, 168807, 45143, 7996,
    239186, 34488, 30951, 145622, 31686, 134238, 142090, 35265, 41278, 84852, 92341, 96697,
    109304, 203465, 208848, 32622, 86588, 71624, 121686, 83069, 229042, 127255, 126553, 205408,
    250747, 218313]
private theorem eq22 : m21 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 24 m22 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [70273, 20, 59096, 179081, 59109, 24014, 63733, 127365, 28893, 97829, 40278, 40237, 25041,
    29390, 38507, 28055, 59234, 42039, 7636, 69192, 175830, 78655, 30951, 34450, 70634, 78220,
    38713, 60189, 120841, 60204, 25898, 168807, 18368, 45175, 239186, 25614, 175288, 190062,
    134238, 175579, 142090, 35265, 39023, 137482, 32154, 89776, 82026, 71624, 90768, 35188,
    121686, 76493, 220983, 41961, 218313]
private theorem eq23 : m21 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20, 179079, 28379, 63733, 167117, 24014, 38507, 40239, 97829, 65791, 28892, 107144, 40278, 406,
    7871, 137402, 68820, 120619, 31910, 251629, 16982, 180715, 28055, 167207, 59783, 51017, 187,
    59162, 85830, 42039, 151792, 159018, 99019, 137412, 70634, 78220, 120841, 80750, 7636, 91675,
    200669, 34146, 156602, 175830, 34450, 164436, 225680, 164571, 146705, 122025, 108124, 53348,
    24075, 60204, 68403, 25898, 100155, 168807, 115170, 18368, 218951, 78655, 198287, 8296, 60816,
    28926, 134238, 2255, 129455, 3302, 19360, 147967, 61870, 180919, 35188, 122122, 86107, 135354,
    144100, 5717, 240282, 255854]
private theorem eq24 : m21 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [26, 179079, 63739, 24014, 25002, 44134, 40239, 28892, 85830, 97829, 167207, 127365, 50478,
    63911, 31767, 65791, 50387, 29390, 40278, 68820, 7871, 16960, 8296, 65002, 24067, 16982, 187,
    180715, 406, 38711, 45175, 31910, 60189, 60204, 68403, 167312, 34450, 129455, 3302, 70634,
    78220, 25898, 7636, 200669, 34146, 34488, 175830, 159018, 2255, 45999, 96697, 208848, 137412,
    59783, 167251, 91864, 112932, 146789, 60816, 28926, 137552, 8895, 42270, 86588, 39158, 203733,
    53356, 135354, 251612, 214516, 255159, 225512, 240282, 106522, 144711, 196809, 95718]
private theorem eq25 : m21 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [167716, 70291, 63830, 24014, 22381, 167778, 85830, 168364, 24075, 97829, 28892, 42004, 150449,
    107144, 65808, 44344, 44440, 76872, 141095, 188723, 50376, 6988, 40278, 101931, 63911, 7024,
    167207, 65826, 97619, 158460, 16982, 16960, 31910, 192211, 23997, 31225, 63820, 50387, 22409,
    444, 149843, 33624, 22727, 114174, 98127, 70579, 22462, 124894, 7871, 64970, 44639, 180715,
    24331, 31930, 187, 68403, 50723, 17592, 681, 51017, 134206, 70634, 60204, 609, 197509, 72425,
    175830, 8163, 193438, 8296, 198197, 29598, 65051, 34146, 43949, 187384, 29552, 97929, 184590,
    129335, 168807, 91864, 137812, 201860, 28674, 943, 8178, 146789, 90727, 34450, 101969, 51096,
    108812, 45040, 17985, 120816, 17916, 248487, 169495, 112526, 1076, 25898, 42381, 34582, 23194,
    60287, 81491, 86227, 193040, 196936, 185381, 29856, 157329, 92479, 64535, 45084, 30940, 86053,
    167312, 84592, 91833, 184645, 44862, 145622, 169411, 45640, 179797, 69438, 188784, 162944,
    2255, 209324, 60977, 42474, 23349, 71445, 195344, 45999, 101071, 155797, 219197, 192389,
    92621, 2442, 29713, 54465, 47163, 106075, 114580, 142178, 122025, 147978, 54130, 147811,
    70460, 78220, 95879, 59783, 96042, 118276, 100155, 38885, 197566, 1813, 77144, 31545, 169048,
    119374, 1478, 60816, 159018, 2037, 192334, 155337, 1737, 134276, 219156, 134308, 129455,
    180957, 19821, 8597, 149859, 221022, 176665, 40560, 8950, 92305, 52548, 40678, 174265, 107225,
    92587, 92600, 46814, 47333, 53601, 9417, 190175, 54358, 185369, 47422, 138456, 20227, 99595,
    184315, 197626, 90987, 86588, 39158, 237266, 151245, 217480, 54127, 32683, 125787, 157477,
    109469, 65550, 118806, 234484, 60628, 35593, 203733, 86775, 182493, 187993, 204107, 209622,
    78446, 130392, 265218, 195746, 165266, 122501, 207667, 209670, 201409, 103916, 163546, 56247,
    209241, 5484, 135354, 128147, 206613, 227132, 214516, 14592, 139471, 117088, 209733, 49004,
    175233, 94587, 211778, 106242, 75760, 209786, 218974, 6369, 169853, 240282, 233972, 106522,
    229611, 76090, 206966, 27743, 28324, 57719, 222389, 234746, 37864, 58076, 49842, 24959, 68550,
    209820, 260350, 196730, 206229, 192065, 58603, 38228, 162078, 254241, 244031]
private theorem eq26 : m15 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [26, 63745, 39778, 44134, 25002, 164000, 28506, 29702, 91649, 50990, 31767, 172746, 197536, 306,
    28568, 68084, 78655, 149292, 60850, 42270, 20200, 70699, 60741, 60189, 17619, 24541, 7475,
    125166, 102138, 194047, 112932, 198265, 78413, 134468, 100835, 155835, 129585, 8895, 208848,
    196985, 75246, 237865, 200435, 255159, 254450, 239747]
private theorem eq27 : m26 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, 8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [26, 167117, 39778, 68974, 40761, 164000, 63733, 151104, 65791, 120841, 44216, 28506, 306,
    198287, 72392, 150477, 200638, 28568, 65855, 7636, 86465, 194047, 23529, 138235, 40770, 70699,
    80750, 115170, 98164, 18368, 25208, 91675, 50845, 78655, 198265, 149292, 18497, 214785,
    107279, 53491, 100835, 129585, 8895, 189952, 206458, 20200, 11506, 35188, 12626, 243556,
    150326, 246736, 255159, 99302, 206214]
private theorem eq28 : m26 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, 8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 24 m28 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [167117, 39778, 25002, 59448, 28506, 72409, 63733, 44216, 59316, 306, 207057, 198287, 39900,
    30913, 76899, 7636, 134071, 28456, 200690, 91649, 150477, 200638, 65855, 115170, 1295, 72392,
    29626, 60850, 2239, 149391, 70699, 80750, 112336, 17619, 7475, 98141, 18368, 7998, 102138,
    78641, 198265, 8480, 102471, 149292, 18497, 214785, 107279, 100186, 155835, 129585, 34976,
    197792, 8895, 9239, 129459, 206458, 163766, 9865, 9907, 10951, 192400, 146678, 197612, 20247,
    196985, 90768, 93405, 157522, 165262, 197878, 158808, 93948, 237865, 21418, 144032, 227048,
    209865, 148517, 150326, 191561, 176125, 259096, 214214, 248945]
private theorem eq29 : m26 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, 8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [26, 63745, 44134, 25002, 6884, 25008, 22320, 39900, 188286, 44216, 38496, 50513, 76899, 91649,
    59830, 200638, 50990, 28410, 28568, 197536, 114303, 1295, 150477, 78655, 149292, 60850, 2239,
    196985, 28456, 59316, 68084, 115170, 125166, 45175, 81440, 70653, 102138, 194047, 134468,
    214785, 155835, 105934, 34976, 8895, 9239, 96342, 42270, 20247, 47588, 208848, 3940, 217400,
    114246, 93405, 116713, 75246, 21418, 144032, 150326, 255159, 235121, 250628, 191561, 259096]
private theorem eq30 : m26 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, 8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [26, 167716, 63745, 63830, 44134, 25016, 22381, 22320, 167778, 42010, 150449, 16960, 24067,
    50513, 25002, 44344, 31225, 38496, 6884, 17320, 22727, 28892, 76872, 180715, 40278, 126865,
    7024, 59316, 33624, 63911, 114174, 50387, 7871, 187, 124894, 127365, 31910, 97619, 172776,
    175838, 23997, 165, 28568, 101969, 137812, 44583, 34146, 29552, 112932, 7297, 194047, 34309,
    8296, 65045, 70653, 50990, 167207, 68403, 91649, 178336, 81440, 17916, 146789, 92807, 41330,
    68084, 38885, 102138, 42428, 60850, 79764, 185381, 3822, 157329, 34871, 217400, 82436, 60204,
    129335, 184645, 44862, 636, 9073, 2037, 188805, 98238, 60457, 137552, 155835, 105934, 42623,
    97650, 11901, 42270, 54465, 208848, 196985, 142178, 39158, 117905, 90087, 151245, 136357,
    170699, 93415, 107087, 60741, 59783, 51484, 108812, 25390, 100155, 7475, 23194, 125166, 45175,
    73278, 89882, 109042, 237458, 169411, 1478, 117805, 204041, 159018, 169567, 115219, 182246,
    185094, 45999, 149859, 187423, 174265, 96697, 42493, 120098, 86588, 3940, 185199, 64535,
    146935, 69661, 234484, 35593, 203733, 86775, 70460, 93405, 190212, 142585, 209642, 195706,
    165266, 155183, 122501, 252467, 207667, 228296, 116713, 201409, 5484, 116834, 254350, 135354,
    214516, 94079, 114056, 111008, 200435, 262573, 117258, 248877, 6193, 260565, 75758, 75774,
    255159, 182726, 231542, 225375, 243815, 211995, 104881, 106522, 229611, 24959, 97379, 68552,
    145101, 260350, 196730]
private theorem eq31 : m15 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [167110, 118209, 120486, 22222, 29390, 168364, 141095, 25192, 17411, 63739, 135, 27952, 124858,
    188286, 63990, 141745, 164264, 167805, 65808, 200659, 34016, 198276, 105835, 28431, 134048,
    65791, 72443, 7647, 7694, 29702, 26498, 34976, 35162, 50327, 86133, 77004, 38597, 17568,
    17985, 61282, 1356, 119374, 212343, 81170, 217374, 155337, 194757, 3011, 121944, 9312, 73955,
    92883, 231784, 187397, 65554, 202178, 169594, 178729, 128147, 159459, 210824, 218974, 252793]
private theorem eq32 : m31 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, 8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [24014, 306, 188251, 29390, 168364, 25192, 6988, 141095, 65826, 29598, 68073, 22462, 169469,
    107144, 22409, 86133, 8178, 61282, 120816, 609, 34063, 29702, 188784, 92479, 65791, 943,
    105835, 65808, 169958, 118276, 184590, 42381, 84592, 17985, 91833, 79456, 33698, 34450, 78413,
    155337, 1737, 194757, 19729, 99595, 147978, 118806, 259700, 75246, 163546, 128147, 210824,
    218974, 169853, 206229]
private theorem eq33 : m31 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, 8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 24 m33 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [24014, 22222, 141095, 44432, 6988, 135, 168364, 65836, 192211, 27952, 65808, 31930, 188286,
    22462, 107144, 39900, 22409, 609, 114303, 29598, 16982, 1295, 150477, 943, 8178, 105835,
    179797, 92479, 50327, 81491, 201860, 149292, 162944, 26498, 122025, 84763, 125, 51096, 96042,
    118276, 184582, 42381, 84592, 17985, 24147, 115170, 98141, 18913, 170082, 34450, 222529,
    164322, 179980, 69438, 188784, 212475, 194757, 34976, 3011, 9239, 155410, 121944, 99595,
    122054, 54127, 147978, 93342, 65554, 60628, 75246, 209241, 128147, 150326, 218974, 169853,
    250628, 100141, 259096]
private theorem eq34 : m31 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, 8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [28368, 167110, 118209, 22222, 120486, 24014, 17411, 27952, 39900, 68981, 17225, 188286, 22409,
    141745, 65836, 164264, 107144, 135, 65808, 22462, 34016, 114303, 50327, 86133, 45038, 72443,
    17985, 7647, 24147, 1356, 105835, 69120, 26498, 122054, 35162, 125, 28431, 42381, 84592,
    72392, 79456, 222529, 164322, 179980, 84558, 81170, 34732, 217374, 66764, 194757, 34976,
    66182, 121944, 40680, 200919, 92883, 53058, 11985, 39374, 169594, 160881, 75246, 197880,
    218974]
private theorem eq35 : m31 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, 8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [7, 26, 6854, 63739, 50279, 56, 33551, 22320, 118209, 120486, 6884, 28431, 127365, 102059,
    127104, 124858, 17411, 17225, 7038, 168354, 134048, 165, 50387, 163987, 25121, 16960, 86133,
    40249, 22597, 59468, 7111, 169958, 27952, 59220, 217302, 40278, 22727, 127417, 64059, 120333,
    328, 162744, 28652, 189696, 70962, 38496, 115132, 159075, 28476, 78588, 119811, 234472, 890,
    113733, 159571, 45104, 118317, 115116, 193057, 210073, 7675, 183005, 50990, 194047, 28024,
    22977, 65145, 595, 72947, 24165, 172776, 8276, 28203, 168407, 50533, 7647, 95930, 59636,
    45017, 65853, 141745, 947, 59783, 24122, 50553, 1356, 60301, 7849, 167251, 60006, 125166,
    24509, 86053, 25382, 32067, 50994, 96066, 73278, 1433, 66163, 31713, 77004, 989, 89693, 34622,
    176654, 31563, 193606, 1448, 108870, 91925, 1610, 2024, 73165, 188805, 225209, 169888, 198872,
    125584, 120834, 155442, 202005, 109213, 120942, 119201, 120376, 108912, 84558, 71244, 1929,
    200163, 178324, 11901, 20175, 47057, 127490, 217400, 54061, 82436, 11516, 93415, 136368,
    66633, 194257, 127002, 102666, 91437, 237458, 26447, 129840, 156728, 187709, 38771, 185094,
    52240, 108987, 31738, 230392, 120098, 92488, 34871, 11381, 69337, 196985, 10381, 173177,
    119934, 61939, 179266, 39195, 11985, 126968, 20386, 126912, 32683, 26892, 35162, 60628, 40794,
    19491, 151249, 99717, 127920, 122207, 74130, 2640, 122230, 32751, 10811, 188880, 2663, 18864,
    129779, 39290, 108198, 91370, 93460, 213016, 2996, 61717, 178461, 92674, 68647, 11181, 26744,
    134782, 96697, 42493, 121469, 208848, 92883, 30131, 120124, 185191, 82426, 82036, 72547,
    52337, 100315, 251645, 109496, 115786, 112564, 53356, 77112, 10661, 176683, 118340, 80809,
    134851, 96949, 103288, 156451, 235859, 138669, 158610, 54849, 4280, 202150, 4364, 147040,
    224031, 256171, 42789, 177110, 125962, 130720, 82960, 109947, 39381, 85293, 155183, 142655,
    197033, 69780, 4601, 165354, 157669, 258218, 4720, 177250, 12887, 242933, 217629, 156378,
    88686, 210220, 240393, 71963, 157769, 145861, 190741, 165527, 110232, 152710, 74890, 42824,
    262132, 255522, 190805, 171308, 128138, 210326, 158761, 210336, 191015, 67384, 21093, 175398,
    197087, 119791, 158779, 153206, 255087, 197880, 97010, 232539, 126216, 236404, 14310, 212841,
    116932, 111041, 210415, 104120, 224734, 99978, 123309, 136475, 212891, 94165, 242683, 106470,
    171860, 187573, 235067, 181719, 144362, 248877, 6193, 150220, 132498, 215813, 119326, 6348,
    210527, 94800, 33106, 104881, 70066, 205091, 184009, 30608, 15431, 100096, 244223, 210573,
    144757, 233744, 172132, 178955, 118666, 169365]
private theorem eq36 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 2, 1) (1, 0, 1) c36 =
  m36 := by decide +kernel
private noncomputable def c37 : List Nat :=
  [59097, 59125, 40405, 25016, 22281, 24014, 6844, 25029, 193, 44134, 78207, 70571, 23989, 65791,
    101932, 7122, 135, 7153, 188286, 31303, 120523, 245553, 59140, 7694, 519, 129354, 164040,
    167797, 188779, 225598, 135885, 127328, 64084, 7423, 117560, 193565, 91757, 105835, 120504,
    31910, 91564, 553, 125003, 40878, 17151, 25460, 184444, 176621, 80752, 784, 189727, 24298,
    1100, 28618, 31985, 64272, 91704, 29905, 60069, 128798, 96197, 38597, 60063, 38885, 72443,
    81440, 100413, 23253, 26536, 35000, 190121, 69661, 100531, 3659, 38711, 18024, 173976, 7623,
    31491, 86185, 1311, 164201, 102180, 86490, 86162, 8647, 184919, 164377, 209249, 164341, 91936,
    25772, 222635, 31701, 182372, 175592, 61665, 35355, 140498, 198896, 134571, 64488, 41452,
    102845, 175878, 35473, 211288, 105954, 189259, 47020, 66528, 158584, 103041, 175899, 82026,
    88146, 169024, 159604, 88189, 211002, 23542, 136346, 53282, 128895, 3567, 147990, 53479,
    176925, 102981, 109694, 248696, 157619, 222365, 203030, 210268, 36580, 106895, 55633, 139342,
    202492, 221740, 210883, 174353, 221845, 215938, 37734]
private theorem eq37 : m36 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 4, 3) (1, 0, 1) c37 =
  m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [30875, 22393, 41974, 30860, 22232, 25002, 127135, 29186, 167161, 167144, 29502, 207342, 22482,
    44327, 18358, 97546, 67, 33961, 167168, 27951, 70716, 71048, 167312, 77151, 217442, 43989,
    32655, 107831, 145700, 29893, 118854, 157748, 39462, 246631]
private theorem eq38 : m37 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 8, 7) (1, 0, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 18 24 m38 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [22393, 41974, 22232, 127135, 167733, 167161, 44327, 167136, 7090, 22482, 27972, 51167, 27951,
    70716, 60189, 72758, 71048, 81461, 7475, 77151, 145622, 86284, 216894, 11125, 101190, 32655,
    29893, 141129, 145784, 142934, 263782]
private theorem eq39 : m37 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 8, 5) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [169378, 30860, 25002, 22222, 59279, 29190, 65, 167168, 50478, 28036, 207342, 22524, 22482,
    91685, 114339, 164297, 179029, 70716, 51484, 60189, 72758, 7475, 38667, 134297, 35264, 43989,
    32655, 203733, 246631, 33125]
private theorem eq40 : m37 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 8, 5) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [30875, 41974, 30860, 25002, 169378, 167136, 29190, 167161, 22482, 44327, 50478, 207342, 33961,
    167168, 18358, 97546, 114339, 164297, 65, 44291, 27951, 72758, 167312, 7475, 68015, 1856,
    38667, 117760, 217442, 43989, 107831, 29893, 157748, 246631]
private theorem eq41 : m37 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 8, 7) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [25016, 22281, 65, 40405, 25029, 44134, 101932, 50289, 70571, 63990, 25192, 31303, 65791, 16916,
    140241, 167135, 59279, 193206, 70716, 29190, 50478, 118228, 7694, 222453, 245553, 59148,
    167805, 225598, 64086, 34488, 943, 105835, 135885, 7423, 25947, 60741, 31985, 34541, 65963,
    43509, 51055, 28568, 189727, 7475, 91816, 2697, 38597, 31491, 71048, 60063, 164201, 38885,
    29905, 189151, 114339, 119374, 192293, 194483, 1720, 3345, 32655, 69661, 23542, 72758, 81461,
    61282, 86490, 42065, 184931, 162965, 178401, 176793, 60921, 31701, 170234, 2274, 175592,
    19729, 197799, 109116, 44026, 92465, 35069, 145678, 73990, 23531, 187397, 11522, 203733,
    157378, 157395, 3659, 38711, 60189, 7623, 145622, 119988, 1512, 134301, 25772, 222635, 164442,
    140428, 182374, 142120, 61665, 140498, 102790, 81235, 41452, 98335, 130021, 170522, 64250,
    211288, 204074, 47020, 81895, 42270, 174054, 99051, 154783, 87935, 66528, 103041, 113471,
    142210, 169024, 159604, 100855, 100531, 211002, 102945, 82523, 79501, 115447, 126982, 47686,
    157619, 142560, 265246, 155938, 213399, 202186, 202198, 4495, 232765, 82987, 169148, 159881,
    255490, 55323, 12922, 203030, 126061, 160150, 207257, 167500, 210268, 193491, 165564, 106895,
    55633, 75193, 114017, 99898, 198087, 21173, 239443, 68742, 141163, 81018, 179892, 166167,
    186489, 104568, 167586, 210858, 6368, 209033, 211943, 208308, 33125, 139694, 33900]
private theorem eq42 : m36 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 4, 1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [22232, 59125, 193, 6844, 22393, 23989, 44327, 135, 59388, 72443, 27951, 33636, 519, 188779,
    25308, 167733, 1100, 128743, 70653, 29390, 306, 50513, 22357, 120504, 86185, 102180, 60069,
    119001, 141770, 23253, 127135, 28555, 28618, 43489, 25460, 100413, 167759, 77151, 28738,
    167764, 11125, 101190, 90962, 35513, 40878, 96197, 18024, 173976, 1311, 64272, 1390, 91704,
    784, 198264, 86284, 155456, 164377, 164341, 98204, 107938, 26536, 216894, 35355, 197816,
    198896, 175878, 46233, 196889, 167388, 96845, 136346, 175979, 160461, 54540, 93405, 128895,
    81289, 93105, 248696, 255475, 130660, 125975, 125988, 71830, 114726, 152688, 13378, 139342,
    210883]
private theorem eq43 : m42 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 8, 3) (1, 0, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 18 24 m43 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [22232, 22222, 59125, 169378, 63826, 25002, 70698, 135, 28555, 128743, 31910, 167733, 70913,
    119001, 28481, 50602, 29390, 42004, 306, 173951, 28036, 33636, 86204, 17787, 17985, 65045,
    141770, 127135, 50513, 141205, 43810, 167759, 200199, 90962, 92863, 40878, 22357, 23157,
    18024, 98973, 1256, 7259, 1390, 64047, 155456, 129512, 98204, 107938, 184990, 113327, 222668,
    216894, 35355, 147652, 64488, 82345, 3982, 224400, 9561, 195054, 127460, 81289, 93105, 255475,
    130660, 125988, 90243, 36372, 36434, 114726, 197114, 225537]
private theorem eq44 : m42 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 8, 1) (1, 0, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 24 m44 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [22381, 22222, 169382, 25002, 40509, 179029, 188286, 42004, 135, 31225, 22357, 72443, 43457,
    127135, 65045, 200659, 128743, 70653, 28036, 17320, 162273, 117805, 29390, 306, 406, 50513,
    33636, 86185, 86204, 17985, 70913, 217374, 31910, 1319, 141205, 28481, 188296, 175838, 127453,
    229264, 1478, 180464, 167764, 180957, 50327, 141811, 7259, 1390, 8647, 86353, 169411, 129512,
    164297, 147652, 200199, 64488, 35513, 196889, 167388, 3982, 122047, 18734, 160461, 93405,
    11630, 26304, 93105, 248696, 165264, 122501, 178729, 5484, 207958, 48596, 215938]
private theorem eq45 : m42 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 8, 1) (1, 0, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [59097, 169378, 25002, 22222, 193, 40509, 70698, 188286, 167176, 120504, 135, 17320, 164040,
    519, 51356, 188779, 179029, 28036, 40878, 1100, 119001, 175838, 50327, 406, 31910, 86185,
    28618, 64272, 72443, 1319, 100413, 102138, 176621, 23253, 26536, 51484, 18024, 31515, 1311,
    59693, 25447, 65045, 120827, 7259, 25460, 784, 164377, 164297, 28738, 164341, 115189, 217374,
    35355, 197816, 147652, 64488, 190121, 231784, 11970, 136346, 160461, 54540, 93405, 26304,
    248696, 222365, 36434, 221696, 207958, 143935, 202492, 48596]
private theorem eq46 : m42 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 8, 3) (1, 0, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [25016, 65, 22381, 22222, 169378, 25002, 44134, 63911, 40509, 193, 101932, 135, 127135, 70575,
    65836, 180715, 114174, 188286, 135881, 406, 50327, 179029, 140241, 41106, 59279, 24147, 70653,
    34205, 17320, 29190, 22524, 50478, 60741, 72443, 7694, 70726, 28036, 34016, 42428, 8392,
    50513, 86185, 34541, 25447, 78348, 175838, 855, 105835, 18466, 31910, 28568, 24298, 46397,
    28618, 51113, 59693, 7415, 102138, 65085, 229264, 167766, 38597, 100155, 164264, 164201, 1319,
    115170, 81440, 200679, 18486, 129512, 193469, 81170, 34732, 217374, 155835, 1720, 194757,
    180957, 51484, 18024, 60189, 72758, 71048, 31985, 45038, 38885, 7475, 65045, 51202, 114339,
    169048, 1478, 164297, 60850, 212343, 91936, 79764, 140428, 26498, 92099, 34976, 52122, 3805,
    35513, 32655, 69661, 160461, 126929, 129335, 7259, 65963, 28481, 79616, 86353, 169411, 119988,
    157423, 73771, 170234, 64488, 41452, 64242, 42270, 121964, 90962, 196889, 35531, 167388,
    35069, 154783, 23542, 65554, 234484, 203733, 121084, 102945, 93405, 62028, 64575, 69238,
    118843, 3575, 126980, 103320, 237549, 248696, 213399, 185614, 165264, 142661, 122501, 252467,
    207257, 211059, 195916, 139016, 169185, 148400, 83591, 116713, 99898, 14006, 5484, 207958,
    196144, 68742, 75350, 62756, 48596, 161369, 177749, 119140, 33125, 186687, 33900, 244417,
    139804, 139830, 263446]
private theorem eq47 : m36 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 4, 1) (1, 0, 1) c47 =
  m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [59097, 22281, 40405, 25029, 24014, 30860, 65791, 22482, 519, 245553, 31303, 78207, 167805,
    70698, 118228, 64086, 91816, 225598, 59411, 1311, 60063, 68011, 51356, 43509, 86490, 100413,
    188779, 164377, 190121, 82026, 2521, 159604, 100531, 136346, 24757, 99513, 55323, 203030,
    129031, 106895, 110942, 246631, 177534, 186489, 172088]
private theorem eq48 : m47 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, 8, 3) (1, 0, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [16815, 63830, 187, 25029, 63990, 25192, 29390, 225598, 65791, 50289, 128743, 124894, 24067,
    245553, 59148, 33636, 68820, 28553, 167805, 43457, 34488, 188296, 42004, 68431, 118228, 64086,
    127453, 167920, 31225, 141811, 29552, 180464, 31701, 174054, 3982, 2521, 187397, 100855,
    18734, 190212, 11630, 54296, 203030, 262984, 103612, 165564, 131030, 201409, 27468, 263256,
    6619]
private theorem eq49 : m47 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, 8, 1) (1, 0, 1) c49 =
  m49 := by decide +kernel
private theorem sp49 : fastSparse 18 24 m49 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [167716, 59097, 16815, 22242, 59108, 24014, 63830, 30860, 68981, 91816, 59411, 50289, 127453,
    184969, 68403, 2521, 18734, 217195, 11630, 114056, 246631, 263256, 172088]
private theorem eq50 : m47 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, 8, 1) (1, 0, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [59097, 40405, 59108, 30860, 24014, 65791, 78207, 519, 31303, 44327, 245553, 70698, 91816,
    68981, 59411, 33606, 108753, 178289, 225598, 1311, 18333, 68015, 51356, 184969, 141811, 18366,
    164040, 188779, 31930, 1819, 164377, 64367, 87837, 175899, 82026, 2521, 159604, 100531, 24757,
    99513, 129031, 36372, 110270, 131030, 106895, 98833, 110942, 246631, 177534, 172088]
private theorem eq51 : m47 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, 8, 3) (1, 0, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [59097, 25016, 40405, 22281, 24014, 169378, 65, 6844, 25029, 30860, 22222, 193, 25002, 22482,
    101932, 70575, 65791, 406, 44327, 78207, 135, 188286, 167176, 29190, 245553, 40878, 50478,
    207342, 31303, 164040, 225598, 167797, 519, 7153, 126811, 188779, 7423, 50327, 175838, 105835,
    31910, 97546, 125003, 128798, 70726, 91757, 179029, 59411, 24298, 86185, 1100, 28618, 24147,
    9116, 7752, 51484, 96197, 167312, 31985, 38885, 18333, 18358, 7475, 59693, 91685, 25460,
    91816, 784, 221340, 114339, 40026, 164297, 28738, 1581, 157263, 43989, 190121, 137647, 100531,
    38711, 18024, 72758, 1311, 25447, 1819, 164377, 134297, 25772, 115189, 79764, 217374, 19681,
    182372, 106624, 197816, 134571, 64488, 41452, 158584, 109151, 175899, 82026, 11970, 169024,
    159604, 136346, 24770, 102945, 93405, 99513, 26304, 3575, 145727, 147990, 113963, 3659,
    248696, 157619, 222704, 222365, 252467, 142851, 203030, 129031, 110270, 106895, 239245,
    147114, 110942, 143906, 143935, 246631, 75350, 177534, 205002, 202625, 172088]
private theorem eq52 : m36 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 4, 3) (1, 0, 1) c52 =
  m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [27931, 30875, 44134, 108753, 367, 7694, 91564, 422, 33961, 189727, 64272, 24136, 120504, 28941,
    60063, 64084, 176621, 8647, 23253, 35264, 117760, 142199, 69661, 88189, 53282, 79133, 209160,
    21175, 215938, 37734]
private theorem eq53 : m52 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, 8, 7) (1, 0, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [44134, 59279, 7694, 115170, 28036, 64272, 189727, 176621, 2521, 32655, 180715, 120504, 60189,
    60063, 164201, 1319, 68015, 64084, 102138, 60791, 91936, 66528, 142199, 69661, 88189, 203733,
    21175, 141163]
private theorem eq54 : m52 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, 8, 5) (1, 0, 1) c54 =
  m54 := by decide +kernel
private theorem sp54 : fastSparse 18 24 m54 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [59108, 59279, 68981, 41106, 28036, 114174, 178289, 64272, 115170, 212343, 2521, 180715, 120504,
    28941, 189727, 60189, 1319, 68015, 855, 51202, 60850, 155484, 34976, 9549, 69661, 88189, 3634,
    93114, 211059, 141163, 62756]
private theorem eq55 : m52 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, 8, 5) (1, 0, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [59108, 27931, 30875, 367, 108753, 422, 115170, 24136, 35264, 180715, 120504, 28941, 60189,
    60063, 64272, 1319, 64084, 8647, 225671, 212343, 155484, 198858, 34976, 9549, 88189, 93114,
    209160, 21175, 208404]
private theorem eq56 : m52 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, 8, 7) (1, 0, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R07.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,4,3) (1,0,1) R07.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,4,1) (1,0,1) R07.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,8,3) (1,0,1) R07.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,8,1) (1,0,1) R07.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,8,1) (1,0,1) R07.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,8,3) (1,0,1) R07.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,4,1) (1,0,1) R07.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,8,7) (1,0,1) R07.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,8,5) (1,0,1) R07.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,8,5) (1,0,1) R07.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,8,7) (1,0,1) R07.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,4,3) (1,0,1) R07.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,2,-1) (1,0,1) R07.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done17 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,8,-1) (1,0,1) R07.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,8,-3) (1,0,1) R07.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,8,-3) (1,0,1) R07.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,8,-1) (1,0,1) R07.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,4,-1) (1,0,1) R07.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,8,-5) (1,0,1) R07.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,8,-7) (1,0,1) R07.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,8,-7) (1,0,1) R07.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,8,-5) (1,0,1) R07.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,4,-3) (1,0,1) R07.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,8,-5) (1,0,1) R07.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,8,-7) (1,0,1) R07.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,8,-7) (1,0,1) R07.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,8,-5) (1,0,1) R07.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done26 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,4,-3) (1,0,1) R07.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,8,-1) (1,0,1) R07.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,8,-3) (1,0,1) R07.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,8,-3) (1,0,1) R07.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,8,-1) (1,0,1) R07.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done31 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,4,-1) (1,0,1) R07.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,2,-1) (1,0,1) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,8,7) (1,0,1) R07.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,8,5) (1,0,1) R07.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,8,5) (1,0,1) R07.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,8,7) (1,0,1) R07.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done37 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,4,3) (1,0,1) R07.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,8,3) (1,0,1) R07.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,8,1) (1,0,1) R07.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,8,1) (1,0,1) R07.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,8,3) (1,0,1) R07.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done42 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,4,1) (1,0,1) R07.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,8,3) (1,0,1) R07.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,8,1) (1,0,1) R07.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,8,1) (1,0,1) R07.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,8,3) (1,0,1) R07.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done47 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,4,1) (1,0,1) R07.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,8,7) (1,0,1) R07.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done54 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,8,5) (1,0,1) R07.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,8,5) (1,0,1) R07.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,8,7) (1,0,1) R07.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done52 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,4,3) (1,0,1) R07.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 17 23 dirs17 dirs23 (3,3,5) (0,1,0) (1,0,1) R07.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 17 23 dirs17 dirs23 (3,3,5) (0,1,0) (1,0,1) R07.union 0 :=
  done0

end Sun273568.Quad.Geo2.R07.PosY
