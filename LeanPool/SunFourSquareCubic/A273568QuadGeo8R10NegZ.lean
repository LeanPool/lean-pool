/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R10Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R10.NegZ
/-- Packed bitset 0 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask0 : Nat := sunMask% [
  "fc8eaa5446f5dfceccf406f03626a2g13/637efff8680fcaea8ffffff37f7bffffeeff407f0ff56c076a6b",
  "2142e8fffffff5c4fcc34068fffffff1447803f26a21c0680g145/baafaf7f6ff1f8ff1f3a2fa11a7f8g12",
  "/b3e2f255c6f4f98af9ffffff11f7f0ffffff998bf8ff92f051f2f055abff9f82f05dc6fd31f2ffffffff1",
  "58ff01ff3f119a3f0ffffff5476d53f2a80f222f0113391g13/777f7f0a382fceab8ffffff51f3f2bafaaa",
  "10a398ff32e05063f0106a8f9f22805c66ccb8aa8fffffff10f28f1022805c66f4f9bffbg13/8bfa8323fa",
  "2g18/90bfa0f8bfa8ffffff39ffa0baffbf363fa2ff3ff25f3fb0113fbf9f3fff5d7ffd343fafffffff547",
  "fe4103fa0983fa0f8aaaadccefd5ff2a4f48aa05022f0g13/662e27892a0fafeaag13/afaaa5083afff53f",
  "15052bf502aafdf0ff25c46ec744fefffffff500fa05002a45f13f1ffffff7447df3f0684fffffff12280g",
  "12/b222e23092c0fcceedffffff31f390ffffff301380ffb2eaf98a98342a8fff8a8f7d4fcc30028ffffff",
  "f300f8ff202803802f4g12/3f26aff226af3226e6g12/b226ae3aafa6faaefeffffff33f7a6bfffbf3237a",
  "6ff77eef337b7b22eafbf26a67e6fef3226affffffff226af3226a63f36a6f8aa8a5466d53f2aa2f026801",
  "1f39g14/33fbf90f280f8aea8ffffff99fb88bafaaa98aba8fff2c05466d4102a8fbf62805c6ffcf0268ff",
  "fffff5466c4322ab21822a0fcfafff4f6df9ff29ff5139f3422dg14/ef6ff14af9ffc8ag14/befabf5403d",
  "fff12df54069f153b9g13/34029fffffff94029f95029ffffffffc8a8a54c6d71f9280fc0280142280g12/",
  "b622f71f8680fcceecfffffffdfb9fbefaaa3623a2ff9ac95446d41f2f8f9f02805c4fcc34029fffffff14",
  "02841482801c02a0f9fafa5546fd1f02f0ff02f01173f1g12/b222f2fffffff88bf8ffffff11f3ffbafafa",
  "3003f0ff56f55012f0566g15/7446g14/1042f31802f0f8fa8e54f6d51ff280f0f28010f284g12/b2f2a2f",
  "ffffff8fba8fffffff1f3a0bafaaf18f380fffac870f290f0fe8f9ff2c05cfecd30f28ffffffff8f290f0f",
  "f8018ff80f88aaaffffff9f8a88f03a8fd02282g12/b222a2919391febaabffffff91f380fafaaa988b9af",
  "f12c0d40290903a8f9f0280dc46ccb2028g13/9002f0d8228ffb9b9fdeceffbf028ff2028f12228g13/b22",
  "2bf12828ffa8aaffffffff3ff8fbffbaf120b8g13/132aaf9faa8f5ec6efbafe8fffffff1602cf160afffa",
  "028fffaaaa7577d53f2280f133df322280g12/b622a2b4a280f8aaa8ffffff31ff82baffaa30f380ffb2c0",
  "703290f02a8fff66c4fce6cc38a28fffffff302280ffffff38329fffffff5456f51f22b1fc8ab81f23b2g1",
  "2/b222b21086b3faaabaffffff11f3b0bbffbb14f3b0ffffff5113b1f02bbf9f2ff05c46fcff82bg13/3f3",
  "bf3fffffffccfdef666f79f4690f046909066b0g12/b266bfd4c6fff8ceb8g12/befefaffffffff56d0f0c",
  "69f906ebffffffffe66ffb1469fffffffff46f0d157f1bf47f0fffa8aff66f53f2280ff2f811f3391g12/b",
  "f22a29fb2f0ffafaaffffff9ff781bffaaa1f2398ffbac05f22901f2a8fbf22a27f66ef3f228fffffff1f2",
  "2801f22809faa88fccece5446df5f46c4f557d55466c4g18/54e6c4feeeecffffffdfffccfefeef54f7c4f",
  "f56c4ffffff746ecfdfcfc45c46cf7f66cfffffff5446f5f446c45c46c6fddfee5566fd5f46e4f546e45f6",
  "6ecg14/76ef77e6e6fdceecffffff55f7f5fffffff547e4ff56e45546f7d56eefffe6eefd46ec7546effff",
  "ffffdceefffffffffefe6ffcfcedf4fd55f5fd5ff4fc4ff6fc4g14/7ff75fcfc4ffcfecffffff5fffc4fff",
  "fee5f4fc5ff5fcf5f4fd45f6fcfff4fc45f4fcc7f4fffffffff5f4fc4ff4fc45fcff4f88a8a5557dd1f02f",
  "0f456c4102280g12/b222a254c6f4f88ab8ffffff15fb80fffeee111380ff13c270029011ba8f9f03805c4",
  "6cc30f28fffffff10828fffffff1a0282f98a8a55c6dd1f0280f54f8111f280g12/b322a2138280f98fa8f",
  "fffff3ff3afbbfaaa33f3f3ff13d951a2f015aa8f9f0a805de6cf31139fffffff310a801102f0g12/76e6f",
  "7ff82f4f88afc5ff7f5g13/2a2f61182f4f99afcg13/efefe1083f4ffd6f45882f414aaff9f8afe5cc6fc7",
  "4e6ffffffff10a2f41082f4g15/efdffc290ffffffff7391g14/62bfffc290ffcffcfffffffff390fffbfa",
  "ff4390ff52d0ff4292ff6edfff429fff57dfffca9fffffffffc690fff290ff4298fa8f8a544fd51f2f81ff",
  "ffff547fc4g18/998f8ffccfecffffff33ffa2baffaa500f90ff1fd1f0fff0983f8f9f8fa05c6fcc311f9f",
  "ffffff180fa21fff801fff82feaaaa5446d59f8aa8f0038f3023a0g13/a22af32b2a2f88ba8ffffff31f3a",
  "0bafaff191381ff12f07a22f211bbbf9f128f5c46ccf222afffffff120280120280f88a8g146/88eaa5446",
  "d51f1791f006807466c4g18/1096c0fcceecg10/a2bafeaa988f88ff56c6502790102e8fffffffdc66cc3f",
  "068fffffff7446cff00682fc46c5"]

/-- Packed bitset 1 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask1 : Nat := sunMask% [
  "fc8e8a5446d5dfceccf406f03626a2g12/b626afff8680fc8ea8ffffff37f7affefeeef407f0ff16c07626",
  "b2142e8fffffff5c4fcc34068fffffff1406803f26a21c0680g145/baafa77e6f71f8ff0f3a2f211a2f0g1",
  "2/b3a2f255c6f4f98af8ffffff11f3f0ffffff998bf8ff92f051f2f011aaff9f82f05dc6fc31f2ffffffff",
  "118ff01ff3f11982f0ffffff5466d51f2280f022f0113391g13/777f7f0a280f8aaa8ffffff11f3f0bafaa",
  "a102380ff32c05022f0102a8f9f22805c66ccb8aa8fffffff10f28f1022805c66f4f9bfbbg13/8bfa8323f",
  "a2g18/10bfa0f8bfa8ffffff11ffa0baffaf323fa2ff3fe05f3fb0113fbf9f3fff5d7ffd303fafffffff54",
  "7fe4103fa0183fa0f88aaadccefd5ff2a0f002a05022f0g13/222a25082a0fafaaag13/afaaa5003afff13",
  "f15002bf502aafdf0ff05c46ec744fefffffff500fa05002a05f13b1ffffff7446df3f0280ffffff302280",
  "g12/b222a2308280fcceecffffff31f380ffffff300380ff32e2f88a98302a8fbf8a8f7c4fcc30028fffff",
  "ff300f8ff002803802f0g12/3f26aff226af3226a6g12/b226a632afa6faaefeffffff33f7a6bbffbf3227",
  "a6ff36e67337b7322eafbf26a67e6fee3226afffffff3226af3226a63f26a6f8aa8a5466d53f22a2f02280",
  "11f39g13/b33fbf10f280f8aaa8ffffff99fb88bafaaa98ab88fff2c05466d4102a8f9f22805c6fcc30228",
  "fffffff5466c43222a2182280fcfaff54f6df1ff29ff5139f14229g14/6f6ff148f9ffc8abg13/befabf14",
  "039fff12df54029f153b9g13/34029fffffff14029f14029ffffffffc8a8a5446d51f0280f40280142280g",
  "12/b622f21f8280fcceecffffff9dfb8fbefaaa3623a2ff9ac85446d41f2f8f9f02805c4fcc34028ffffff",
  "f1402801402801c0280f8fafa5446f51f02f0ff02f01133f1g12/b222f2fffffff88af8ffffff11f3ffbaf",
  "afa1003f0ff56f45002f0546eg14/7446g14/1002f01802f0f8fa8a54f6d51ff280f0f28010f280g12/b2f",
  "2a2fffffff8faa8fffffff1f380bafaaf10f380fffac850f290f0fa8f9ff2805cf6cc30f28ffffffff0f28",
  "0f0ff8018ff80f88a8affffff9f8a88f0028f902280g12/b222a2919391faaaaaffffff91f380bafaaa988",
  "b88ff12c0d00290902a8f9f0280dc46ccb0028g13/9002f098028ffb9b9fdecedf1f028ff2028f12228g13",
  "/b222af12828ffa8aaffffffff3ff8fbffaaf12038g13/122a8f9f8a8f5e46cfbafa8fffffff12028f1202",
  "fffa028fffaa8a7577d53f2280f1339f302280g12/b222a230a280f8aaa8ffffff31ff80bafaaa30f380ff",
  "32c0702290302a8fff66c47c66cc30228fffffff302280ffffff38228fffffff5446f51f02b0f88ab81f22",
  "b0g12/b222b21082b0faaabaffffff11f3b0bbfbbb10f3b0ffffff5113b1f02abf9f0fb05c46fc3f02bg13",
  "/3f33b3fffffffccedef666f79f4690f04690906690g12/b266bfd4c6dff8ceb8g12/bafebaffffffff56d",
  "0d0469f906e9ffffffffe66feb0469fffffffff46f09157f19f46f0fffa8a5f66d51f2280ff2f801f3391g",
  "12/bf22a21fa2f0ffafa8ffffff1ff380bffaaa1f2380ff32c05f22901f2a8fbf22a27f66ee3f228ffffff",
  "f1f22801f22809faa88fccece5446df5f46c4f557d55466c4g18/54c6c4fcceecffffffddffccfefeee54f",
  "7c4ff56c4ffffff546ecfdf4fc45c46cf7f46cfffffff5446f4f446c45c46c4fdceee5546f55f46e4f546e",
  "45f66e4g13/766ef77e6e6fdceecffffff55f7f5ffffff5547e4ff56e45546f4556eefff66e65d46ec7546",
  "efffffffddceefffffff7f6fe6ffcfce5f4fd55f5fd5ff4fc45f6fc4g14/7ff75fcfc4ffcfecffffff5fff",
  "c4ffffee5f4fc4ff5fcf5f4fd45f6fcfdf4fc45f4fcc7f4fffffffff5f4fc4ff4fc45f4ff4f88a8a5557d5",
  "1f02f0f446c4102280g12/b222a254c6f4f88aa8ffffff11f380fefeee100380ff12c0500290102a8f9f02",
  "805c46cc30f28fffffff10028fffffff180280f98a8a5546d51f0280f10f8011f280g12/b322a2118280f9",
  "8fa8ffffff3ff3afbbfaaa33f3b3ff13d15102f0112a8f9f02805d46cf31139fffffff1102801102f0g12/",
  "76e6f7ff82f4f88afc5ff7f5g12/b2a2f61082f4f88afcg13/efefe1083f4ffd6f45082f410aaff9f8afc5",
  "cc6fc74c6ffffffff1082f41082f4g15/eddff4290ffffffff7391g14/62bfffc290ffcefcfffffffff390",
  "fffabaff4390ff52d0ff4290ff6edfff429fff57ddff429fffffffff4290fff290ff4290f88f8a544fd51f",
  "0f80ffffff546fc4g18/988f8ffccfecffffff33ffa2baffaa100f80ff1fd150fff0102f8f9f0f805c4fcc",
  "311f9fffffff100f801fff801fff80faaaaa5446d59f8a88f0028f102280g12/b222af32a2a2f88aa8ffff",
  "ff11f380bafaff100380ff12f07222b2113b9f9f028f5c46cc3222afffffff100280100280f88a8g146/88",
  "e8a5446d51f1791f006805466c4g18/108680fcceecffffff3ff7a2bafeaa988f88ff56c4500690102e8ff",
  "fffff5c46cc3f068fffffff5446cff00680fc46c4"]

/-- Packed bitset 2 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask2 : Nat := sunMask% [
  "ffefeg14/7g26/eg29/efffeg10/7fffff76g11/efeg21/6fefff7g502/bfffffbffffffffefffffffff3f",
  "bfff3fffffbg28/b3fbfff7fefffaffag17/eg25/bfffbfffffeg13/bfffbg13/bfffffb2ffffffffaffef",
  "feg484/bg25/3fffbfffbg23/7fffffffff7f7fff3f7g33/bf6fbg11/eef7g14/eg35/eeg20/7fefffffff",
  "f77fff7f6fffff7fefffefeg36/b7g16/ag20/bffaffffffffbfffffffff77ffffbfffffffeg15/77eg33/",
  "bfeg15/7g12/bffbbg18/bbffbg20/bfffbbbg16/7bffbffbg29/bg18/bffbg13/bg22/bbbfabffffffffb",
  "fbg12/bfbffeg19/bf3fffbf3ffbffffeg19/bbbffbfbffag20/3ffag25/b3g17/3ffffbfffefff7g15/33",
  "2fffbfbfffffffeg26/b6fbfffafaa7f7g33/bfbg26/bffffefffffefffffff7fffbfffbfffff7feeffefe",
  "eg12/7ffffbg35/ag19/bfffbg19/7fffbfbg16/77fffffbfffffffffag43/7g89/7g50/aeff7g13/bg25/",
  "bfffffffbfeeg11/bffffebff7g21/bfffaag18/7fffbb3fffaabfffaeg48/77ffffffffeeg22/eg15/7ff",
  "fffffeeffefeg13/7ffffff77fee7f6feeffffeef7g50/efffffff77g22/77fffff7ffffffffeeffffeeg1",
  "96/eeg19/bffaaf7fffffffffeg22/effffffff7fffffbg32/bffffffffbffaefffffff7g11/7g22/bbbfe",
  "ab3ffffffbg16/bg17/3bfffffffffbf3fefffffeg19/b33ffag25/bg24/bg11/bg33/7fbfffffffffbfbg",
  "27/3g64/bfffffeg11/bfffffbg53/bfffffag12/77g118/7fffff7g304/ag17/eg24/3g43/bfff3f3g14/",
  "eg12/7fffffff7ffeff7fff"]

/-- Packed bitset 3 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask3 : Nat := sunMask% [
  "ffffeg638/bg65/bg634/3g41/7fffff3g39/bg11/eg53/eeg46/efffffeg37/7g40/ag19/7g28/77g52/7",
  "g35/bfffbg43/7fffbg125/eg35/eg29/eg73/bg29/bfffffffffeg36/e7g35/bg47/7g35/7ffffbg55/bf",
  "ffbg103/7g89/7g50/ag43/bg27/eg25/bfffag19/7fffbfffffbfbg53/7g57/eeffffeg13/7g10/e7fffe",
  "effffeef7g50/efffffff77g22/77g15/effffeg218/bfffag11/eg31/7g99/ag64/eg24/ag96/7g11/bg1",
  "91/7g119/7g310/ag42/3g47/3g47/"]

/-- Packed bitset 4 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask4 : Nat := sunMask% [
  "ffeg43/eg596/bg700/3g41/7fffff3g51/eeg85/7g12/7fffffffeg37/7g40/bg19/7g28/77g88/bfffbg",
  "24/bg22/bg95/eg29/eg27/7fffffffeg79/bg27/eg19/77ffffbfffffffffeg35/aa7f7g33/bg28/bffff",
  "eg13/7fffbg18/eg17/bg83/bg35/eg133/7g50/afff7g39/bg27/eg25/bfffag23/bfffffbfbg112/eg29",
  "/eg10/eef7g50/effffffff7g23/7fffff7fffffffffeffffeeg217/bffeaf7fffffffffeg31/7g59/7g34",
  "/bbfffab3g41/3g10/bg34/eg96/7g11/bg112/bg65/ag443/ag42/3g47/3g16/eg30/"]

/-- Packed bitset 5 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask5 : Nat := sunMask% [
  "ffffeg107/eg536/bg694/3g47/3g138/7ffff7g94/ag19/7g29/7g88/bbg23/bfffbbg17/7bfffffbg29/",
  "bg21/bg36/bbfffbg23/bfbg22/bfffffbfffffffffeg19/bbffffffffeg73/bg29/bfffffffffeg35/eag",
  "36/bg28/bg18/7g21/eg13/7ffffbg79/7fffbfbg16/77g15/eg133/7g50/eg72/bg28/eeg18/7ffffbg11",
  "/eg148/eeg61/7g23/7g15/effffeg218/bfffag43/7g99/ag186/7g11/bg29/3g64/bg17/bfffffbg53/b",
  "g144/7g347/3g47/3g47/"]

/-- Packed bitset 6 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask6 : Nat := sunMask% [
  "ffefeg14/7g60/eg10/7ffffffeg13/eg530/bg24/bg53/ag46/bfffbg19/bfffbg13/bffffffeffffffff",
  "efffffeg510/3g41/7fffff3g52/eg74/7g10/7ffff7f6g51/7g37/bffbg19/7ffffbg23/77g34/bg17/7g",
  "35/bbg27/bbg17/7bg35/bg21/bg13/bg23/bfffbg23/bfbffeg19/bfffffbfffffffffeg19/bbfffffbff",
  "eg20/3g29/7g17/3ffffbg23/37ffffbfffffffffeg26/bffffffafea7f7g33/bfbg26/bffffeg13/7ffff",
  "fffbg14/eg12/7ffffbg55/bfffbg23/bfbg33/eg133/7g50/efff7g39/bg27/efff7g21/bfffeg19/7fff",
  "ffbfffffbg53/7g33/eg15/7fffffffeeffffeg13/7g15/eefffffff7g59/7g23/7g218/eg20/bfffaf7g4",
  "1/7g50/eeg19/7g22/bbfffab3g41/3g10/bg60/bg24/bg45/7fbfffffffffbfbg92/bg17/bfffffbg53/b",
  "g18/7g430/bg42/3g43/bfff3f3g14/eg12/7g17/"]

/-- Packed bitset 7 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask7 : Nat := sunMask% [
  "fd8fbbfdg11/55ff3g19/7bfefffcf8bfdbff9g28/c1f7eff7ff6g11/7feg17/99ffffffffdf99g146/bg3",
  "9/bfffffdfcfffffbg33/dfffffffafffdf8g21/dfffffbg30/36ff2g19/77ff7fbaf8ffffffdffffff7ff",
  "ff3g16/efdbeff9776fffffefc45fffecg12/5bffbfbbaf98fffffdf9fffbg43/dfff5fdg11/9fff1g17/3",
  "ffbff1g37/dbfb9ffffb9f9bffbfddg10/5fff7g19/77ffb799ff1fbfffbg13/bfffbg12/d1dffffdbfffd",
  "f9ffb5f7ffdg12/5ffff9f99ffdg12/77dfdg31/b33ff7339fd5ffdfffffffff73fffdg19/b9fdf773ffff",
  "f9f9g26/b9f9dbbdffdg289/dfffff7ffdffffffffddfbg25/15af9g23/bg11/df75cfdf37g34/bd9f9fff",
  "fffffdcfce55dfdg41/c4g22/eg13/75cfd47f6fffdfdfcc5f5fcdg12/5dffddfffffffddffdfdfffb55dg",
  "11/dff3g18/bfbffbg11/bfffffff5ffffbg16/dd5dff577g34/bfdffbfffffffdffce77fff7fffffff7ff",
  "a2g18/b3ffa2g19/3fff3fbffag11/c871ffd0f7ffffdfffca5fffcg14/9fff9fdffcdfffffff9fffag13/",
  "9g23/3ffe2g10/bbfffffff3fff3fbffeg11/c4dfffd1bfffffffffb3dfffceg18/b9fffafbfffffbffbg1",
  "4/37g22/7ffff77ffffffffbffffffff3ffffbg23/b77fffffffaf7fffeg26/bffbfffafaa757g33/b73ff",
  "fb5afa9f9bfb9fffffff9fff3ffffeg12/c71fff0f53fffff6fe4fffffeg12/7bffbbg18/57fff7g11/ag1",
  "8/b3fff3fffffffbg15/bbbg16/dffffbf7ffffdffff05g36/ddfdfff7g10/ddffbg31/dfffbg12/bg15/d",
  "8f7cfdfb56g11/7g20/dfddff9bfdff9ffffafff7g13/bg25/bfbg25/ag11/efffeg13/ag19/7fffbfbfaf",
  "afbfffbg21/5ff7g24/55efd5fffffdg11/dg17/6fffffff57fffdfcfdc7f5fdg13/5dfffffddfdcffffdf",
  "fddfeed5g14/e7g22/efffefe6ffdffdfffffff5g20/ecd5cff7f7ffffffefeeg19/dg161/ddfcef75fdff",
  "ffffffddfeeg19/33fa2f5dffcfbfff9g16/eg11/cff1dfd0fdbg31/9ffffffffbffbbffffffd5g11/7g27",
  "/e93ffdaf9fff9g30/d1fff0ffffffdfffd2g19/dffdffffffcg13/7g11/9dg22/bffff11dffff99g33/5b",
  "9fff35ffffdf9fff5fdg16/dg60/7fbg12/dg11/1fffffbg11/dffcfdaffefffffcf9fff5fdg17/b9ffff9",
  "8ffff99ffcfff75g47/ddg40/dg10/5f7g16/dg306/effbf77ff7g36/3bfff2g18/bg18/bfffb376g11/7f",
  "feg12/7g17/"]

/-- Packed bitset 8 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask8 : Nat := sunMask% [
  "ffeg43/eg491/eeffffeg17/bfffbfbeg11/bg65/bg65/bg630/3g47/3g51/eeg106/eg36/b7g37/bffbg4",
  "8/7g40/bg10/eg66/bffffeg35/eg18/bffffeg12/eg40/eg29/eg35/eg24/eg112/efffffeg33/bfaag36",
  "/bfbg26/bg32/efeeg23/bg83/bg35/ag461/eg112/eeg226/eag296/bg47/bg85/bg57/efbg23/bfffffb",
  "bg443/bg42/3g47/3g47/"]

/-- Packed bitset 9 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask9 : Nat := sunMask% [
  "ffbg20/bg20/bfefffffcfffbff9g28/d9g40/ddg10/d9g146/bg53/bg47/ag59/eg23/7g14/dg28/eg15/",
  "efcdffffedg16/bfffaf9dg77/bg17/bg44/bff9fffff9g44/7g65/7ffdg17/dg18/7g35/bf3fff3fffdg5",
  "1/bf9g27/bf9dfffffdg336/1g47/3g49/efcfffffdg41/cg23/eg25/dfffdddf7fcdg12/dfffddg11/dff",
  "ffff5g16/bg23/bg11/bg29/dg47/bg10/dg17/bbg23/bg23/bffffbg11/d9g12/dfffdbdfffdg23/ddg52",
  "/eg29/eg11/cdg74/7g87/7g37/bg39/bfbfffbfbg20/bg17/dg14/eg26/bg18/5g95/dffffdg40/dg54/b",
  "g28/d9g20/7g26/9bffff9g164/7g27/dg10/dg11/dg38/7g15/dg10/dg12/dg15/eg23/eg41/eg15/efeg",
  "189/7fdg11/eg21/7feg12/dg16/eg11/cg61/dg41/dg10/dg42/dg89/9fffffffbg39/7fffffdfbfff5g1",
  "39/efdfff7g25/dfffffdg435/eg45/3ffffbg42/3g13/7g33/"]

/-- Packed bitset 10 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask10 : Nat := sunMask% [
  "ffeg16/7g26/eg44/7ffffffeg13/eg177/bg95/afffffag184/bfffbg61/bfffbg20/bg52/bbffbg41/bf",
  "bfffbg19/bfffbg13/bffffffbffffffffbg23/bg451/7g40/3g41/77ffff37g34/bg16/eg70/eg14/7fff",
  "f7f6g13/eg36/b7g35/bffffbg19/7ffffbg23/77g34/bg17/7g35/bbfffbg23/bfbg16/7bg35/bfffbg17",
  "/eg40/eg29/eg35/eg32/bg17/3g28/77g17/3ffffbg23/bg15/eg26/bffffffafea777g33/bfbfffbg22/",
  "bffffeg13/77ffffffbfffff6feefffffeg12/7ffffbg35/eg19/bg27/bg35/ag44/7g88/76g237/7g49/7",
  "g27/7g22/ef7g59/7g23/7g15/eg187/7g14/eeg22/eef7g41/7g59/7g11/7g27/eb3fffbg37/3g15/ag55",
  "/bg23/bg12/bg33/7fbfffbfffffffbg110/bfffffbg20/efffffeg26/bg18/77g429/bg42/3g23/bg23/3",
  "f7g14/eg12/7g17/"]

/-- Packed bitset 11 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask11 : Nat := sunMask% [
  "ffbfbg15/7g23/bfefffffafffbg35/efffff6g13/eg17/bg11/bg147/bg39/bg55/afffffag59/effeg26",
  "/bfag13/7ffffbg20/effb7f6fffffefff7fffeeg12/7fffbfbfafbeg77/bg23/bg46/bfffbg95/bfffffb",
  "ffbff7g20/bffbg489/3g47/3g35/bfbg15/7g69/eg19/7f6ffffffffe7f7feg37/7g35/bffffbg11/bg12",
  "/bg23/7g35/bg33/beg22/bag23/bg23/ag11/ag23/bg58/ebg10/bbg11/bffffeg19/bfffffffffbbg24/",
  "bg31/7g51/bg33/af7fffeg29/bfffbg39/bfbfffbfbg20/bg18/7ffffaff3fffff6ffefffffeg12/7ffff",
  "bg18/7g35/bg28/bbg34/bg422/7g11/7g26/eg98/eg11/effeg184/eg17/eeg22/eeg144/bg10/bg35/ag",
  "11/ag29/eg54/bfffffffbg33/7fbfff7g11/7g127/efffffefffffefffff7g467/efffff7g39/3g23/bg2",
  "2/b3g13/7ffeg12/7g17/"]

/-- Packed bitset 12 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask12 : Nat := sunMask% [
  "ffffef7g12/7g56/eg35/eg13/77ffff7g197/bg35/bg59/bg12/7g11/7g46/77fffffffffe7ffffeg11/e",
  "7fffffbg29/3g10/eg19/bg53/bffff3g17/3bffffbg23/77ffff37g14/eg17/eg26/bfffbg19/bg17/bg1",
  "5/ag25/bg173/3ffeg26/bg17/7g10/bffffeg12/bfffffbfffeeffffeff3g17/7ffefbg197/3g47/3g52/",
  "ef7g69/e7ffffeg12/7g30/7fffff7g17/7g35/bfffag19/3fffffffffafffffbg11/ef7g65/bg22/bbfff",
  "bg23/bbg18/bfffbf3fffffffffbfffffff3g11/bfffbffffffbbffffffffebg13/3g22/bbfffbb3fffbg1",
  "7/bfbffebbffffbg12/bfffffbffffbffffeff7g16/bbfffffbffeg20/bffeg19/bbfffff7g17/3ffffbff",
  "fff3g17/33ffffbfffffffffeg19/37fffffbfffffffffb77g11/7g28/bg18/7fffbg25/7g28/77fffbfff",
  "fffbg12/7g35/bfffb77g17/3fffbbbffff7g12/bfffbffffffbffffbg24/3g16/eg13/7g57/eg37/7g32/",
  "eg17/eg30/bg22/ea7ffffbg42/7ffffbffffefffffeeg148/eff7g59/7g14/eg29/eg197/eg20/bfffaf7",
  "g17/7fffbg11/bg12/bfffffbffffbfffffff3g22/bfffeg43/bbfffaf7g41/bfffaf7ffffbffffbffffeg",
  "14/3fffff7g29/bg23/bfffff7g27/ebg12/bg10/bffffefffffef7g10/7fffff77g63/bg17/bfffffbfff",
  "ffag11/ag35/bg17/e77g58/73fffbfbfffa7ffffag23/afffffef7g11/bfffb7g303/ebg16/eg25/3ffff",
  "bg18/bffffabfffeag11/b3g16/eg12/7g17/"]

/-- Packed bitset 13 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask13 : Nat := sunMask% [
  "ffffeg107/eg536/bg59/7g365/7g38/eeffffeg20/7g202/3g47/3g143/7g94/eg19/7g118/bbfffbg23/",
  "bbg24/bg29/bg10/bbfffffffffbg13/bg22/bbffffb3fffbg19/bg22/bfffffbg30/bffffffffeg20/bff",
  "eg19/bbg23/3ffffbg29/bfffffffffeg26/bfffffffffbg42/bg22/bg54/7ffffbg55/bfffbg19/bfffbb",
  "bg28/bg46/eg142/eg121/7g16/eg148/eg62/7g44/eg197/eg20/bfffag143/ag198/bg23/7fffff7g64/",
  "bg17/bfffffbg53/bg85/bg53/bffff7g321/eg25/3g47/3g16/eg12/7g17/"]

/-- Packed bitset 14 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask14 : Nat := sunMask% [
  "ffffeg14/7g92/eg217/bg318/bg59/7g59/bfffbg19/bg17/bg15/ag229/bg17/7g28/bfffffffffeefff",
  "feg20/7ffefbg197/3g47/3g52/ef7g70/7g17/7g94/bg19/7g29/7g65/bg22/bbfffbg23/bbg18/bg35/b",
  "fffbffffffbbfffffffffbg13/bg22/bbfffbg23/bfbffeg19/bfffffbffffbffffeg19/bbfffffbffeg20",
  "/bffeg19/bbfffff7g17/3ffffbfffff7g17/37ffffbfffffffffeg26/bfffffffffb7g41/bg22/bg54/7f",
  "fffbg19/7g35/bfffbg23/bbbg28/bffffbg41/eg142/eg71/eb7g47/7ffffbffffefffffeeg151/7g59/7",
  "g242/eg20/bfffaf7g92/eg43/bbfffaf7g41/bg10/bg24/bfffff7g29/bg71/bg10/bg29/7g64/bg17/bf",
  "ffffbg53/bg18/77g124/7g303/ebg16/eg25/3g33/eg13/3g16/eg12/7g17/"]

/-- Packed bitset 15 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask15 : Nat := sunMask% [
  "ffffeg107/eg536/bg22/7fffffbg29/77g14/eg17/eg30/bg19/bg33/ag202/eg44/7g38/eeffffeg20/7",
  "g202/3g47/3g52/eg90/7g90/bfffeg138/bbfffbg23/bbg24/3g40/bbg46/bbffffb3fffbg19/bfffbg18",
  "/bfffffbffffbg25/bfffffbffeg23/eg19/bbg23/3ffffbg29/bfffffffffeg20/7fffffbfffffffffbg4",
  "2/bg82/bffffffbg48/bfffb7g18/bfffbbbg28/bffffbg41/eg280/eeg148/eg62/7g44/eg197/eg20/bf",
  "ffbg48/bfffffbffffbg30/bg52/bg139/bg58/bffffefffffeg18/77g63/bg17/bfffffbg53/bg78/7g40",
  "/efffffeg18/7g321/eg25/3ffffbg42/3g16/eg30/"]

/-- Packed bitset 16 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask16 : Nat := sunMask% [
  "ffffeg71/eg35/eg217/bg95/bg88/eg59/eg73/bffffbg17/bbg35/7g14/eg48/bg19/bg33/ag202/eg44",
  "/7g15/eg22/eeffffeg20/7ffeg199/3g47/3g52/eg71/efffffeg103/bg23/3g15/bg102/bbg28/bg24/b",
  "g40/bbfffffffffbg36/bbffffb3fffbg19/bffeg19/bg10/bg25/bfffffbffeg23/eg19/bbfffff7g17/3",
  "ffffbfffff7g18/bg14/eg20/7fffffbfffffffffb77g40/bg18/7g63/bffffffbg48/bg27/bbbffff7g28",
  "/bg41/eg71/eg70/eg17/eg54/eg58/efffffeeg151/7g59/7g242/eg24/ag19/7fffbg24/bg10/bg30/bf",
  "ffeg44/bfffag79/bg59/bg34/bg53/77g63/bg17/bfffffbfffffag47/bg17/e77g58/77g10/7ffffeg23",
  "/efffffeg18/7g321/eg25/3ffffbg18/bffffabfffeag12/3g16/eg30/"]

/-- Packed bitset 17 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask17 : Nat := sunMask% [
  "feeeeff6e7ffffeefff6f6ffffbg16/6b7effffeeg27/ag10/6a6ffffeefffffffffeffeg14/6e7eg10/ee",
  "g146/baafaffffffffaffbf3effebbfffbg12/bbf3fbf7eeg15/3fffbffffffbfaffafffffff3f2fff7abf",
  "fffa2fbfff7g14/bffffaffffffbbfbg16/3ffff263febbg17/7fffffbabeg13/73f3ffffffffbfaffefff",
  "fff77e7fe766effff26fffe76eeg12/32ffef3a2ffefeeefefbbffbg18/bfbffbg37/bfffbffffffbf3fea",
  "g11/ab77fffff3fffff7g27/baffeefbbbfbg13/7fffffbbg16/7f3fbfbbbfbg19/bfbfbffbg10/3f3fff7",
  "3bffffbffbff77g15/33ffbfbbffffffbg160/2efff667eg19/bfb6fe3bafeg13/73f7ffffffffbffffeff",
  "fffff7b7ffb6feffffaeee7e7feg14/227ff3fefeebg156/6fffffff7fff7f7ffbg18/ef7ff3g24/efeff7",
  "g11/77f6ff37g34/bg12/efffe76eefffff6fefff6eeg19/6f6g27/efeee7f6feefffffff7e6ff7f6fffff",
  "eefe7e7feg14/767ee7g14/bfb77ffffffbbfbfffbffbffbfbg12/b7bbfbg18/77fbfffffbff3fbg11/bbf",
  "b77g34/3fffffbffbfffefefefffefffff6fef2f6febbg16/b2f7fag19/7f7fbfafeffbffffaffffff72fe",
  "fbf7fffffffefa7eg17/afffafefffebafffefafefag13/bfbfffffbfbg12/bafaebg19/bfffbfafaefbff",
  "ffafffffffef2feb6fafffff3fag24/bbfffffafaeffbbffffefeffff3ffff276eg19/b3ffff77feg15/3g",
  "10/7f7g15/bfbeffffbeef7ef6eg13/bfb7ef3e3ffffaffffffafea7777ffff36faffffffbbbg15/b6b7ee",
  "bfaeeg13/7bfffbfeffea3g11/72b6faff2effff66eefef6feg12/3227eaffffffbffeffffffff76f6ffff",
  "fafbfefaffbffbfbg13/2f2fbg18/7ff3fbfffffb3ffffbffffff73f3fbfffbfffffffbfefeg37/effffff",
  "fff7g59/efeg13/7f6fff7feg11/7g17/7feg16/efffeg13/efbfbbfbg18/bfbag17/7fffffaeabfaffaff",
  "ffffffa7fag12/7f76g14/3f33eaffffefbfeaeeffffff766fffffeffeg30/7fefeg23/ef7fffeeg12/7e6",
  "fffffefee7f7feg13/766ffffe6feeffffeefffffff7ffffff77ffff77g23/7fff7g17/7f7g21/7f7ffff7",
  "ffffff7g46/6fffff7fffff6feeg24/7fefeg23/ee7f7g11/effeff6fffffefee7f7feeg12/7fffeeff6fe",
  "efffffffeeeee7777ffff66fefefeeeg19/efeee77eeg14/77g10/7f7g10/eeefffffeffffeffeg18/76e7",
  "effffffffeefeefbfaff77f6fffffffef7fffffbfbfbg13/7fefe33fffbg12/7ff3ffffffff3g12/3f6faf",
  "ffffffffafa7ff6g14/33fbff7ffffeg12/76e6fffff7fffaeag21/3b3ff33eag21/efeffbfafffffffff7",
  "bbbffbefaffffaaff7eg16/3fag29/e2fafffffffffbfbg15/2fffffffbg15/3fbfffffaff6ffaffffffff",
  "e2faffeeffffe2ffff77g17/7fafffffeffeafffeffff776fffff6g51/77g10/7f6g16/eg29/e6fff7g301",
  "/eeebf667ffff77g32/3bfeebg17/bfafefag13/bfffb37fefffffffffe76eeg12/7677g14/"]

/-- Packed bitset 18 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask18 : Nat := sunMask% [
  "ffeg16/7g60/eg11/efffffeg13/eg177/ag39/bg37/ag17/eg64/3fffeg25/bbg15/73g12/bg15/7f7fff",
  "ffbg27/bfbffffffffefbg65/bg36/bg40/bbg47/bffbg19/bfffbffbg10/bffffff3ffffffffbg19/bfff",
  "bfbbg195/bfbffefbbg16/7g10/bg13/bfffb7ffffffbfeeffffeg19/bfefefbg197/3g47/3g35/bg16/ef",
  "7g70/7f7g11/efffff6g50/b77g34/bffffbg18/77g10/3g17/77g34/bg53/bbfffbg23/bfbg17/bfffbg3",
  "1/bfffbffffffbbfffffbfffag13/bg22/bbfffbg23/bfbffefbffffbg11/ebg10/bg24/bbfffffbffeffb",
  "g17/3ffeg25/77g17/3g10/7g17/bg15/eg26/bffffffafea777g33/bfbfffbfbg20/bffffef3g16/affbf",
  "ffff7feefffffeg12/7ffffbffffffbg11/77g35/bfffbg23/bg23/bg11/bg184/eg17/eg25/bfbg25/eg4",
  "9/7fffffffffefbfefeg49/7g27/ef7fffeg15/7fffffffeeffffeg13/7fffffffffefffffeefffffff7g5",
  "9/7g227/7g14/eeg23/ef7g17/7g74/effffffff7g11/7g27/ef7g28/bg12/bfffag31/bg35/bg23/bbfff",
  "77g28/bfbg10/bbfffbfffffffbg92/bg17/bfffffbfffffbffffffffeffaffeg32/bg18/77g428/ebff7g",
  "39/3ffffbg23/bg17/b3g16/eg12/7g17/"]

/-- Packed bitset 19 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask19 : Nat := sunMask% [
  "g19/7g23/7ffefffffeg27/eg10/7efffffeg13/eg29/eg147/ag17/eg21/bfffffffeg29/ag17/afffffe",
  "g21/bg36/36ffeg19/7fffffbefeg13/7g11/bfeg11/efff7f6fffff6fffffffeeg12/7fffffbbeffeffef",
  "fefbfffbg61/bfffbg23/bg46/effbbffbg13/7g23/7fffffbbg22/bffffffbg10/3ffffffbfffffbffbff",
  "7g16/bfffbfbbg489/3g41/77ffff3g35/bg16/e77g68/eg14/7efff7f6ffffffffe7f7feg15/7g20/bf7g",
  "34/bffffbg19/7g27/b7g35/bg30/7fffeg18/b3fffag19/7fffbfbfffffffffbffffff73fffbg11/a7g18",
  "/bfffbg13/bfffag13/bg23/bffebg19/bfffbfbffeffffffbg23/bg31/bfffffbg17/37g22/7g23/3g12/",
  "7g25/ef7fffeg13/bg12/bg154/77g35/3g22/7ffffbg18/73g15/bg127/7g202/77g40/7fefeg29/eg15/",
  "7fffffffff7f7feg13/7f7fffffffeeffffeefffffff7g12/7g28/7g17/7g23/7ffffff7g191/efeef77g1",
  "3/eeg22/ee77eg15/77g12/7g23/effeg34/eefffffff7g11/7g27/eb3g28/bg12/3fffag11/ag29/eg13/",
  "7g11/bg23/bffff33g28/bfbfffffffff7bbfffbfffffffbfff7g19/bg165/777g119/7g305/effff77g39",
  "/3g28/bg13/bfffb3g13/7ffeg14/7g15/"]

/-- Packed bitset 20 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask20 : Nat := sunMask% [
  "g43/7g36/eg17/eg13/eg17/eg159/bg11/ag27/bg35/bfag45/bg11/bg19/3g28/7fffffbbg15/73g12/b",
  "ffeg12/7f7fffff7g27/7bfffffffffefffffbg72/bf3ffag12/bf7g47/bg47/bg22/bffffffbg10/bg35/",
  "bfffffbg168/eg32/eg19/7g15/eg22/eeffffeg23/eg199/3g47/3g64/eg59/eg20/effffffffeg43/7g3",
  "4/bfbg21/77g10/3fbg11/bffb7g35/7fffffbg47/b3g29/bffffbg12/bg35/bg10/bbfffffffffag37/bf",
  "ffbg23/bfbffeg30/eg31/bffeg23/eg19/b3fffff7g17/3g10/7g27/efffffeg17/effffffffbffffffbf",
  "fb777fffff3ffbg25/7ffffbfbg27/3g19/bg27/bffffbffffffbg11/77g35/3g22/7ffffbffffff7g12/b",
  "g57/eg71/eg70/eg17/eg25/bfbg26/affaffag42/bfffebffffefbfefeeg151/7g59/7g98/eg25/7g27/e",
  "g21/efffffffeefffffeg22/eg14/77fffff6fffffffeg24/ef7g17/7g12/7g49/eg11/eg18/eg29/ef7g4",
  "1/bg35/bg65/bg28/bfag10/bbg68/ag35/bg17/bfffffbfffffag11/bg35/bg18/777fffffeg51/77g10/",
  "7feg51/7g303/ebff7fffff7g33/3ffffbg23/ag17/b3g15/eeg30/"]

/-- Packed bitset 21 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask21 : Nat := sunMask% [
  "fffffff7ffffffeg28/6g36/eg10/6efffffeg13/eg29/eg146/bbffaffffffffaffbg24/bbfffbg19/bff",
  "fbffffffbfaffag42/bffffbffffffbbg24/effeg25/bg17/bg10/bfeffeg11/effeg14/eg19/afffffeef",
  "fefbbffbg61/bfffbg32/7g41/bg47/bg22/bffffffbg10/bffffffbg28/bfffffbg168/efffff6feg24/e",
  "7g17/77g15/efffffff7g14/eeg19/eefffffffeg199/3g29/7g11/77ffff3g48/eg15/effffeeg19/eg48",
  "/efffffeffffffffeg20/efeg20/7fffffffffbg24/b7fffbg18/77g27/b7g48/eg41/6fffeg25/effffbf",
  "fffeffffff73g35/afffffeffffbafffefbfffag37/bg27/bfbg33/eg31/bfffffbg12/7fffff7g22/3fff",
  "ff7g17/3g10/7f7g45/bg12/bg154/77g35/2g22/7ffffbfffffbfffffbffffff73g143/7g74/eg25/bfbg",
  "26/bbffffaffffffffaffag30/bfbfebffffefbfefeeffffff777fffffeffeg30/7g33/eeg12/7e6g13/eg",
  "14/eeg13/eefffffff7ffffff7fffff7g46/7g23/7ffffff7g53/7g11/6feeg24/7g27/ef7f7g11/effeff",
  "6fffffffeeffffeeg16/eg14/efffef77g13/eeg19/efffef7g17/7g12/7g46/eefeffffffffeefeffbg15",
  "/eg29/ebbg28/bg12/bg34/bbg22/77g12/eg27/33g28/bfafffffffff7bbffffeg28/bfag160/effff777",
  "fffffeg51/77g12/7g16/eg29/eeg308/bf77fffff7g33/3g22/bfeg17/bfffb3g16/eg13/eg16/"]

/-- Packed bitset 22 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask22 : Nat := sunMask% [
  "5331115331f1faaaaa1373916a20109bb9f962f26202306f062608133951c66444f3f113fffffff62222fa",
  "a8c84664446f6445dfbb9f46f644ffffff22a222133f11cfecccaeaa88f664ff5f7fff766ffff676ffceee",
  "ffdefcff5ff5ff4674fffffffff775ff466cff77f5fffffffff666ffffffff4664fff664ff5ff7g14/777f",
  "ff466fffceecffffffffcbacf8ffffffbbaafa8bebf8cbfcf89bb8ffcffcfc9bfff9cfeefe9bb9f9efeefe",
  "dbf9f9afa9f8fbaafafbaafecfecfcaba8f9dfbbf9dffffdffffffffaafe8faff88ba8fcbfb9fb52290fff",
  "ffff322a22126a805bf8109afff852f980577d75f6ae08fbb999f6fc4413fbf133bf39faabaaf228405f6c",
  "44322801ffffff567e44ffffff362a22122f04baa888fffffff3351fff313g14/a301ffbbbfff2ff2fffff",
  "fffebf8fff311ff6766ff3f33g14/3315ff2700ff2f01ffffffff6f66ffffffff273aff7ff6ffbb98ffab8",
  "8ff3331bfbbfb9f3373bf373d9fb3f99fbbbfff3f33bf7777df737f9fffffff7777ffbf319f3bb3ff7b33b",
  "f3735ff33b1ff7331bffb319f7775dfffffffbbbbbf33f19fbbb99ffffffcaa88857ffbf76766646ffc46b",
  "a2b2ffffffc2f0204231000626481371114f64f413f51122a9a8f2222af220f0133111222001ffbb994676",
  "64ffffff222222122f148aa888eaac884764f4fffffff6ee6f4666c44f6454dfeffdfff44446744446664c",
  "5f755546e46477f5556ffdfcfefeeefeecccf66444eeecfd5f77556676f4ffffff666666466f44cfeceeff",
  "fcccfeecfe577dff76eef646fef64e6cffdeecfef6fcf6467cf6766efe577fff466cffdffdff67edfefefe",
  "fef66cf6ffffff666cf7dfffff56fef6ffffffeeeefe66fff6dffdffeeedff422a00ffffff766766026280",
  "4aa0109bb9f942f8810a3120062608ffffff4664f433f11122ab2af2f226f2606082300022a2235ff31346",
  "764fffffff222222022f008aa888fffffff2600853b1f13323221373934a60f49aa8f8f3f4024a30ff8626",
  "08fffffff66444ffffff22a928fffffff220f00320002f2005dfbb99467645ffffff222a22022f009bf999",
  "aaa98846680f57f93d366a22f76a804e68f29ee9f8ffffff8ef8f8466e4c177911cfeccc17f99126e938f6",
  "ea2ff66cc5866f002668015f7b11f67e44fffffff66a22ffffff8fe8f8ffffff42a21057b9f132b23226f2",
  "b24aa0d0dbbff962f63402b01006a618fffffff6e454f3f3332fab3af2aa3af2a05853b91122a011dfbb99",
  "47f654ffffff22a33202af108ea8d8aaa89f63f000ffffff3732323b73d14f32109bb9fcf3f00f03f043g1",
  "2/5f7555b3ff3323b92ffbbaaaf774440f30802332117f3333g12/3732220f3f4f8bb88aabbafa73733373",
  "73333b7b3b3373f37b7337ffffff73f337777f77ffffff377333f7777733f33b33fb3ff3733ff373f33373",
  "33fffffffffbbb7ff777ffffff337f33377f33bbfbbbbbfbbb422ff25375f13226f21266f14b24f09aacfa",
  "62f6f20635f10626ffffffff4664f453fdf3a2fdf8fa2ef6f2f4f41264f0ff24f17f77f1f6fff4ffffff66",
  "6ef6632ff29bfdf9aabef853f53953f131bbf33313f3b17bf131fbfbfb57f13313f331ffffff33f33557f5",
  "f51ff1b133ff39f3f333f3f1f113f135f3f3335fff71f7f775ffffffbbfbff5fffff9ff9b9fffdfd4bf401",
  "5bf1313bf33bcffefc4bf014fbf9f947f444ffffff07f6289bf9d9fffffff3f33f23f9f8f3f222f3f24013",
  "f00f23f0015ff33157f755ffffff2ff222ffffff8bf988abf88842620f5bbf333b22a202e2827b31539aa8",
  "fa46f0421371539ebf8effffff46654e93f11322af6afaffaafa22628a2a026e644f5f33936f7646ffffff",
  "a22222222f4a8ea88baaa8aaffffff5775f5feeefe4f7fff4e64fcfffdfd4ff4f44674f4466ffc5f75f5cf",
  "64f4dffdfde6edfff666f6f6f4f4ffffff6664f5ffffff4676f5g12/466ff4cffcfceffcfcca20f0d3b131",
  "b22a328a6290db35119aa8fecbfad8823010862618973111c6645cf3f111afabf8f22a3af2a070a22f32f3",
  "3113dfbb9bf77755ffffffff2232f2af10bbbbbbaaa898f2f980d33131ffffff0262806a20109aacff62f0",
  "0013711f062608133111466544fbf9b922ab2ff33333f2a042aaa8982220015f3351467644fffffff3b3f3",
  "022f0f8ab88aafa888466f44f77f7dffffff466fc44e6f54deeffc46ff44667f66466f4c577f554e6f4457",
  "ff55fffffff77f77f76f66466f44eeefcd5f7f55467f44ffffff66efe6ceefcfffefcceeeffeebaafcd331",
  "f1f326f6e766ffcb29f09bb9f9c3f1f0c774f487f6f89331f1c7fff4ffffffe7edfcf322faff65f4a3a0f2",
  "aba8f9dfbbfbc776f4ffffffa722f2c76ff68ba8fcfba8f84a21007333f33222af0a62884a60109bbff9f3",
  "f1118af8f80666081331f9c6646433fff323ad28f22222f2204002280066f4455f3311467746fffffff222",
  "2f022f20ffffffafb88cg145/ef446f77577fe666ff66fc6fe6456feecfef7f557fffffffeefcff7755ffe",
  "eccef7f557f6fd6ef6766ff6e446g15/777f67f46fffffff6766ff66f46feecdefefdceg144/422125ffff",
  "ff32ff261b73f55b7115baabfc52f18402bf2406270cffffff4665449bf99d22a92ef22326f2214cf3311d",
  "2261857f3315467744ffffff337337026f04faa98caeb99c7666f67373f3b373ffffffff7af2f2faeffeff",
  "ffff3273f2366ffa37f3f3f666f63ff3f332ebfaf666f6ffffffbafbfa3373f3ff73f37676f6ffffff3266",
  "f2326ff2baebfaffffff"]

/-- Packed bitset 23 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask23 : Nat := sunMask% [
  "5331115331f1baaaaa1373914a20109bb9f962f22202300f062608133111466444f3f111fffffff22222fa",
  "a8c8466444666445dfbb9f467644ffffff222222133f11ceecccaaa888f664ff5775ff7666fff666ffceec",
  "ffdeecff57f5ff4674ffffffff5775ff4664ff57f5fffffffff666ffffffff4664ff6664ff5f77g14/7777",
  "ff466fffceecffffffffcba8f8ffffffbbaafa8beaf8cba8f89ba8ffcffcfc9bbff9cfeefc9bb9f9efeefe",
  "9bf9f9aba9f8fbaafafbaafacfecfcaba8f9dfbbf9dffffdffffffabaafa8baff88ba8f8bbb9f952280fff",
  "ffff322a22126a805af8109aaff852f800577d55f62e089bb999566c4413f9f133bf39faaaaaf22840566c",
  "44322801ffffff567e44ffffff322a22122f009aa888fffffff3311ff3313g14/a301ffbb9fff2ff0fffff",
  "fffebe8ff3311ff6744ff3f33g14/3315ff2300ff2300ffffffff6764ffffffff2322ff67f4ffab88ffab8",
  "8ff33319fbbbb9f3333bf37399fb3319fbbbfff3f33bf7775df737f9fffffff7777ff3f319f3bb39f3333b",
  "f3335ff3331ff33319ff3319f7775dfffffffbbbbbf33f19fbbb99ffffffcaa888533f3f7666664666c46a",
  "2232ffffff42f0000230000626081331114664f413f11122a928f22222f220f0133111222001dfbb994676",
  "44ffffff222222022f008aa888aaa8884664f4ffffff76666f4666c44e6454deecfcf6f44446744446664c",
  "57755546644457f55566edfcfeeeeefeecccf66444eeecfd5f77554676f4ffffff666666466f44ceecccee",
  "ecccceecfe577df7766ef6466ef64e6cffdeecfef6fcf6467cf6466efe577df7466cffdffdff66edfefeee",
  "fef66cf6ffffff666cf7dfffff467ef6ffffffeeeefe466ff6dffdffeeecfe422000ffffff766666026280",
  "4a20109bb9f942f000023000062608ffffff4664f413f11122ab2af2f222f220400220002222235f331146",
  "764fffffff222222022f008aa888fffffff220005331f13222221373914a20f09aa8f8f2f0000230ff0626",
  "08fffffff66444ffffff22a928fffffff220f00220002f2001dfbb99467644ffffff222222022f009bb999",
  "aaa88846680f577931366a22f66a804e68f09ee8f8ffffff8ef8f8466e4c177911ceeccc17f91126e928f6",
  "6a2ff66c44066f002668015f7b11f67e44fffffff66a22ffffff8ee8f8ffffff42a01053b1f132a23222e2",
  "b24aa0109bb9f942f01002b01006a618fffffff6e45433f3332fab3af2a232f2a05013b11122a011dfbb99",
  "46f654ffffff22a23202af108aa898aaa89f433000ffffff3332221373914b30109bb8f8f3f00f033000g1",
  "2/57755533ff3323b92ffbbaaaf774440330002330017f3333g12/233222033f0f8bb888abbafa73733373",
  "73333373333373b37b7333ffffff73f333777777ffffff33733377777733f33333fb3bf3733ff373733373",
  "33fffffffffbbb777777ffffff337f33337f33bbfbbbbbfbbb422ff05335f13226f20266f04a24f09aacf8",
  "62f6f20234f00626ffffffff4664f413f5f122adf8f226f2f2f4f00224f0ff24f15f37f1f67ff4ffffff66",
  "66f6222ff29bbdf9aaacf853f13153f13133f33313f3b15bf131bbfbfb53f13113f131ffffff13f13157f5",
  "7513f13133ff39f3f333f3f17113f13133f3335fff3157f775ffffffbbfbbb13ffff9bf9b9fffdfd43f000",
  "53f13133f333cffefc4bf0109bf9f947f444ffffff07f6089bf999ffffff33f33f23f9f8f3f222f3f04003",
  "f00f23f0015ff31157f755ffffff23f222ffffff8bf888abf88842200f533f333222220262825b31139aa8",
  "fa42f0021331138eae8affffff46644613f11322af2afaafaaf222620220026664475f3313467646ffffff",
  "222222022f028aa88aaaa88affffff5775f5feeefe4666ff4e64f4dffdfd46f4f44674f4466ffc5775f546",
  "64f4dffdfd66edfff666f6f664f4ffffff6664f5ffffff4676f4g12/466ff4ceecfceeecfcc220f0d33131",
  "b22232826290db31119aa8f8caf898823010862618933111c6645493f111afa9f8f22232f22050a22f32b3",
  "3111dfbb99d77755ffffffaf2232f22f10bbbbbbaaa898f2f000533131ffffff0262804a20109aa8ff42f0",
  "0013311f0626081331114664449bf99922a92ff33333f220408aa8882220015f3311467644ffffff3333f3",
  "022f0f8aa888aaa888466f44577f75ffffff466fc44e6f54deeffc46ff44667f66466f4c577f55466f4457",
  "ff55fffffff77f77f66f44466f44eeefcd5f7f55467f44ffffff666f66ceefcfceefcceeefeecba8f8d331",
  "f1b322f2c766ffcb20f09bb9f9c3f0f0c774f487f6f89331f1c76ff4ffffffe7edfcf322f2f764f48320f0",
  "aba8f9dfbbf9c776f4ffffffa322f2c76ff48ba8f8aba8f842200073333332222f0262804a20109bbff953",
  "f1118ab8f80626081331f146644433fff322a928f22222f220400220006664455f3311467644fffffff222",
  "2f022f00ffffffaaa888g145/66446f77577f6666ff666c6fe6456feecfef7f557fffffffeeecef77557fe",
  "eccef7f557f6ed6ef6666ff66446g14/7757f67f46fffffff6666ff66f46feeccefeecceg144/422104fff",
  "fff32f3261373f55b31159aa9fc42f104023f0406270cffffff4665449bf99d22a92cf22326f22144f3311",
  "52221055f3315467744ffffff333337022f04faa98caaa98c7666f67373f33373ffffffff7a62f2baeafaf",
  "fffff3272f2366ffa3373f37666f633f3f332ebfaf666f6ffffffbaeafa3373f37f73f37676f6ffffff326",
  "2f2326ff2baeafaffffff"]

/-- Packed bitset 24 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask24 : Nat := sunMask% [
  "5331115331f1faaaaa1373916a20109bb9f962f26202306f062608133151466444f3f113fffffff62222fa",
  "a8c84664446f6445dfbb9f46f644ffffff222222133f11cfecccaeaa88f664ff5f7fff766ffff676ffceee",
  "ffdefcff57f5ff4674fffffffff775ff4664ff77f5fffffffff666ffffffff4664fff664ff5f77g14/777f",
  "ff466fffceecffffffffcbacf8ffffffbbaafa8bebf8cbfcf89bb8ffcffcfc9bfff9cfeefe9bb9f9efeefe",
  "dbf9f9afa9f8fbaafafbaafecfecfcaba8f9dfbbf9dffffdffffffffaafe8faff88ba8fcbfb9fb52290fff",
  "ffff322a22126a805bf8109afff852f900577d75f62e08fbb999f6fc4413fbf133bf39faabaaf228405f6c",
  "44322801ffffff567e44ffffff362a22122f04baa888fffffff3351fff313g14/a301ffbbbfff2ff2fffff",
  "fffebf8fff311ff6766ff3f33g14/3315ff2700ff2f01ffffffff6766ffffffff2732ff7ff6ffbb98ffab8",
  "8ff3331bfbbfb9f3373bf373d9fb3f19fbbbfff3f33bf7777df737f9fffffff7777ff3f319f3bb3ff7333b",
  "f3735ff3331ff7331bff3319f7775dfffffffbbbbbf33f19fbbb99ffffffcaa888577f3f76766646ffc46b",
  "2232ffffff42f0204231000626481371114f64f413f51122a928f2222af220f0133111222001ffbb994676",
  "64ffffff222222122f148aa888eaac884764f4fffffff6666f4666c44f6454dfeffdfff44446744446664c",
  "5f755546646477f5556ffdfcfefeeefeecccf66444eeecfd5f77556676f4ffffff666666466f44cfeceeff",
  "fcccfeecfe577df7766ef646fef64e6cffdeecfef6fcf6467cf6766efe577fff466cffdffdff67edfefefe",
  "fef66cf6ffffff666cf7dfffff567ef6ffffffeeeefe66fff6dffdffeeedff422200ffffff766766026280",
  "4a20109bb9f942f001023120062608ffffff4664f433f11122ab2af2f226f260600230002222235ff31346",
  "764fffffff222222022f008aa888fffffff260005331f13323221373934a60f49aa8f8f3f4024230ff0626",
  "08fffffff66444ffffff22a928fffffff220f00320002f2005dfbb99467645ffffff222222022f009bf999",
  "aaa98846680f57f935366a22f76a804e68f29ee9f8ffffff8ef8f8466e4c177911cfeccc17f91126e938f6",
  "6a2ff66c45066f002668015f7b11f67e44fffffff66a22ffffff8fe8f8ffffff42a21057b1f132b23226f2",
  "b24aa050dbbff962f63402b01006a618fffffff6e454f3f3332fab3af2a23af2a05853b11122a011dfbb99",
  "47f654ffffff22a33202af108ea8d8aaa89f63f000ffffff3732323373d14f32109bb9fcf3f00f03f043g1",
  "2/5f755533ff3323b92ffbbaaaf774440f30002332117f3333g12/3732220f3f4f8bb88aabbafa73733373",
  "733333733b3373f37b7337ffffff73f337777777ffffff37733377777733f33b33fb3ff3733ff373f33373",
  "33fffffffffbbb7ff777ffffff337f33377f33bbfbbbbbfbbb422ff25375f13226f21266f14b24f09aacfa",
  "62f6f20635f10626ffffffff4664f453f5f322fdf8f226f6f2f4f41264f0ff24f17f77f1f67ff4ffffff66",
  "66f6632ff29bfdf9aabef853f53153f13133f33313f3b17bf131fbfbfb57f13313f331ffffff33f33557f5",
  "751ff13133ff39f3f333f3f1f113f135f3f3335fff71f7f775ffffffbbfbff5fffff9ff9b9fffdfd43f401",
  "53f13133f33bcffefc4bf014fbf9f947f444ffffff07f6289bf9d9fffffff3f33f23f9f8f3f222f3f24013",
  "f00f23f0015ff33157f755ffffff2ff222ffffff8bf988abf88842620f533f333322220262827b31539aa8",
  "fa46f0421371539ebf8effffff46654e13f11322af6afaffaaf2226202220266644f5f33136f7646ffffff",
  "222222222f4a8ea88baaa8aaffffff5775f5feeefe4f7fff4e64fcfffdfd4ff4f44674f4466ffc5775f54f",
  "64f4dffdfd66edfff666f6f6f4f4ffffff6664f5ffffff4676f5g12/466ff4cffcfceffcfcc220f0d33131",
  "b22232826290db35119aa8fecbfad8823010862618973111c6645cf3f111afabf8f2223af22070a22f32f3",
  "3113dfbb9bf77755ffffffff2232f22f10bbbbbbaaa898f2f100533131ffffff0262806a20109aacff62f0",
  "0013711f062608133111466544fbf9b922ab2ff33333f22042aaa8982220015f3351467644fffffff333f3",
  "022f0f8ab88aafa888466f44f77f7dffffff466fc44e6f54deeffc46ff44667f66466f4c577f55466f4457",
  "ff55fffffff77f77f76f66466f44eeefcd5f7f55467f44ffffff666f66ceefcfffefcceeeffeebaafcd331",
  "f1f326f6e766ffcb21f09bb9f9c3f1f0c774f487f6f89331f1c7fff4ffffffe7edfcf322faff65f4a320f2",
  "aba8f9dfbbfbc776f4ffffffa722f2c76ff68ba8fcfba8f842210073337332222f0262884a60109bbff9f3",
  "f1118af8f80666081331f946646433fff323ad28f22222f2204002200066f4455f3311467746fffffff222",
  "2f022f20ffffffafb88cg145/6f446f77577f6666ff66fc6fe6456feecfef7f557fffffffeefcff7755ffe",
  "eccef7f557f6fd6ef6766ff66446g14/7777f67f46fffffff6766ff66f46feecdefefdceg144/422125fff",
  "fff32ff261373f55b7115baabfc52f104023f2406270cffffff4665449bf99d22a92ef22326f2214cf3311",
  "d2261057f3315467744ffffff337337026f04faa98caeb99c7666f67373f33373ffffffff7af2f2faeffef",
  "fffff3273f2366ffa3773f3f666f63ff3f332ebfaf666f6ffffffbafbfa3373f3ff73f37676f6ffffff326",
  "6f2326ff2baebfaffffff"]

/-- Packed bitset 25 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask25 : Nat := sunMask% [
  "ffff9ffffdg13/9ffea99g15/8effffe8dfffff9ffeccffffbg17/9d9fffef7ff6cc7fffffffffee7g10/e",
  "fff7f9dfffffffffb99g146/adg14/dfeffbfffcfbffffffdffdffbffffbdffeffffbffbffefffdffffbg1",
  "5/bffdffcffffa8fbdfbbfbg14/efff9ffffbbff9fffff9fbg18/9feffbfff999ffffffdffdcdff7df7ffb",
  "e8dffbfb9ffffff1ffff1g14/29efdffeff3f2883ffffff5ffee5ffffff7f7fff1f6fadbfad89ffffffffb",
  "g23/bg23/bfffffbg29/7g35/7g11/bg11/bg17/7ffdffbff9g14/7ffffffffdg17/bg14/7g11/bfdbffbf",
  "dbff7fddg14/7fd9ffbfd9g12/5g19/bbbfffffffdffdffff33f71fb7ddg11/dfff5fdg14/33f7dff9ffff",
  "bd9fffbf9g13/7f77f73f7f9fffbb9dfffdddg147/dff5f7fffffffffdffff7g27/eg10/eeg11/dg11/df7",
  "ffffffffefffdfffff5g13/eeff7g20/bg14/df7fffffecffffffffdffdffffb9ff1g13/edffbff1ffbg13",
  "/65fffff4ff3faag22/7g168/9ff5g13/7ff3fff9fbg12/bffbfb5ffffdfffff9fffffffff9f9bffffdfff",
  "fffff7df5dffff3ff7ff7dffbfbff7ff7g18/bff9f9g10/dffffdg12/bbfffad9g11/dfff99bg15/cddfff",
  "bfbffffbg10/dd9fff9fbfff8dbdffb99dffeddg21/dddfffffffffdg14/bffff1fffff9fffffffffddfff",
  "fdd3g15/dfdbffff3fffdg11/dd5dffff7bfff9bffffb3g17/7dfffffbffd9bbffffbfffbg14/bg47/3fff",
  "ffbg35/7g11/7fffff3f7g17/ag23/aff9g12/bf3ff39fbg11/effd5ffff3fffffdg11/ddffffbffffffff",
  "7ff7fffff7ffffff7f6ff77feffbbffff9bffff9ffffff5ffdf7ffffff9fffb9g12/dffdffbfffb7g10/bd",
  "fffdfffffbf3bfffb9fffffffffdf15ff9f7fffbb35ffff1fffff5g12/dg21/cffff7g17/a9dffffffdffd",
  "cdg17/9g12/bffdg11/bd9dfffffffffb3fff3b3fff7f7fffffffff6e7ffffffbff9f9bfff99g150/5ffff",
  "7ffffffdf7fffffeffdg18/5ffffdfffffdffeffddffffdg24/7f6ff7ffffff7f7g15/5f6ffffffffdg12/",
  "dff5g10/6fbfffbdb9ffffffdffefdbf3fbfbfbebbffffffffecfffff1f1bffff9ffffffffe5f5fffff3ff",
  "39b3ffbbbbg14/e6f7ffeff9g164/7g11/7fc5ffeg17/7fe7g11/dffffcd7ffffdg14/6fe7fffff7ffffdf",
  "7f7fdf7f7fddffffffffeg24/bffdff7g17/9f9ffffffdffdfdffffff9ff6fbfffff9fffffdfffffffffdg",
  "17/4f3ffffffdffbfbg15/ef7fffffffffdfdfff9f9ffb99f7f7g11/7fcffffd9g16/8ff9ffe8fffbg18/d",
  "g10/7fdf5ff8ff7ffccfffffff5fffcfffffffff7eefff7g593/effffffff7g15/efbg18/3ffffbfffffff",
  "ffeffffffffbg22/b3f7ffffffff3ff7ef7ffffffffeeff7f6g15/"]

/-- Packed bitset 26 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask26 : Nat := sunMask% [
  "ffffdg18/bg22/efffff8ffffff9g28/d9fffff7g28/efffff9dg10/99g146/bg53/bg47/bg57/dg25/7ff",
  "7ffffdffffffdffffff1ffff5g24/3g11/5ffffdffffff7f7fffdfffbfffbf9dg128/7g11/bg11/bg17/7g",
  "23/7g59/bffbff7ffdg17/9ffbff9g12/7g37/3ff73g51/9fffbg15/7f7ff7ffff9fffbf9dfffffdg150/5",
  "f7fffffffffdffff7g65/7g18/5g53/dg29/1g47/3g197/5g13/7ff3g23/b5g10/bg12/bg16/7dffff7fff",
  "fffdffffbg29/bg28/bbg23/bg28/bg11/d9fffffbffffdfdffffbdfffddg22/ddg53/7g23/7g16/d5dfff",
  "f7ffffdffffff7g17/7g10/dg79/bg35/7g11/7g25/bg39/bfffffdg22/3g17/ddg13/7ff7g12/7f7ff7ff",
  "fffbg18/5g11/dg28/7g11/dg29/7dg11/dffffdg40/dg54/9g12/bg15/d9dfffffffffbffffff7g17/7g1",
  "1/9bffff9g162/df7g27/dg10/dffffffdffffdg38/7g15/dg10/dg12/dg88/7g29/7g170/7g11/7fe7g20",
  "/7fe7g11/dg28/effffff7ffffdfff7fffff7fddg36/dg41/dg10/dg35/7ffffffdg22/7g11/dg54/9ffff",
  "fffbg33/dg17/5g613/eg45/3g23/bg23/3g13/7g33/"]

/-- Packed bitset 27 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask27 : Nat := sunMask% [
  "fffffffffdg13/dfffebg17/effffefffffffbfffdeg22/df9fffeg30/efffffbg11/b9g164/effffffcg1",
  "9/bfffeffffbg14/bg21/effffecg31/bfff9g26/bg25/7g14/dffffff3ffff1g15/dffffffff3fbg21/7f",
  "7fffbfffbfffbfb9g128/7g41/7fffffbg17/7g26/bg26/bffffffffbg23/bffbffbg77/dg65/dfffffdg1",
  "47/dffff7g14/7g27/eg11/eg23/df7ffffffffeg24/eg40/7g24/bff3g14/dffbffbg23/6ff3faeg22/7g",
  "168/dff7g13/7ff7fffbg17/bfb7g10/bfffffffff9fbbg14/df7g45/dfbg15/dg12/bffffeg17/bg17/df",
  "dg21/dfdfffbfffffcfffffbg31/dfffffffffdg59/dfdfffff7g15/df5g17/7g17/7fffffffffdg74/7ff",
  "fffbg47/7fffffbg43/ag93/7g29/7ffdg13/dg39/dg13/dfffffffffdf7g12/7ffff5g63/abg30/9g27/b",
  "f9g15/7f7g15/6e7fffffffff9f9ffffb9g155/7ffffffff7fffffeg32/dfffffdfffffdg56/effffffffd",
  "g15/5g10/6fbfffbdbg15/7fbfbfbfbg10/cfffff1ffbffff9fffffffff5g10/bdbfffbbfbg15/7f7ffeff",
  "bg164/7g11/7fe5g20/7feg18/dg22/e7g12/7g50/7g17/dg23/7fffffffdg33/7g41/dfdfffdfffffdg18",
  "/efffffbg16/afffffebfffbg665/eg45/3g14/effffffffbg23/3g47/"]

/-- Packed bitset 28 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask28 : Nat := sunMask% [
  "ffff9g18/dg22/effffe8ffffff9g28/d9fffef7ff6edg11/eg15/7fbdg10/99g146/bg17/eg27/dffefff",
  "fbfffffffffdg23/dffeffffabffdg23/dfffffbffbfffffbg20/dfeg26/7ffbf8ffffffdffffff1ffff1g",
  "18/dffeff3f6affffffff5ffeedg12/5fffbfbfaf89g56/bfffffbg77/bg11/bg20/dg74/bfffffbffbff7",
  "ffdg17/9ffbff9g300/5g11/dffff7g27/eg37/7g18/5g38/bg14/dg29/1g38/7fffff6ff3fbbg191/bff5",
  "g13/7ff7g21/bfb5g10/bfffffffffbffbg16/5dffff3ff7g11/7g21/bffbfbg10/dg17/bg22/bbbg21/bf",
  "bffffbg11/d9fffbfbfffedfdffb9bdfffddg22/ddg53/3g18/bffffbg16/d5dffff7bfffdfffffb3g24/b",
  "fff9bg72/bfffffbg35/7g17/7f7g17/bg45/9fbg20/3g17/ddg16/7g18/7ffffbg18/5ffff7ffffffdfff",
  "fdg23/7g11/dfffffffffbf3bffffbg11/15ffbf7fffbffdffff1g40/dffff7g49/9g12/bg15/d9g21/7g2",
  "5/9bffff9g150/5g41/5g10/dffffffdffffdg24/7f6fffffffff7f7g15/5f7ffffffffdg12/dff7g10/6g",
  "30/eg17/7g17/7fdfffff7ff7g197/7g14/dg23/7g11/dg11/dg32/7fffff7ffdg36/dff7g38/9ff7fffff",
  "ff9g33/7f3ffffffdffbfbg29/dg51/afffffeffffbg33/5ffffffffeffffffff5g613/effffffff7g36/3",
  "g23/bg22/b3f7g11/7eg14/7f7g15/"]

/-- Packed bitset 29 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask29 : Nat := sunMask% [
  "ffffdffffdg13/dffffbg16/ceffffeaffffffbfffddg22/dd9fffef7g28/efffffbdg10/99g146/adg16/",
  "effffffdg11/dfffffffbfffeffffbfffffefffdffffbg15/bfffffcffffedffdg19/efff9ffffbbff9fff",
  "ff9fbg18/dffffffffd9g15/7df7ffffffffbff9ffffff1ffff1g14/3dffffffff3f3fbg19/7f7fff9fffb",
  "dbfbd99ffffffffbg53/bg29/7g35/7g23/bg17/7ffdffbffdg14/7g53/bfdffffffbg22/ddffbff9g297/",
  "dffff7g14/7g27/eg10/eeg25/7g32/eeg38/dg17/dffdfffff9ff1g13/edfffff7g17/5fffffcff3fag19",
  "2/9ff5g16/7fffbg17/bfb7g10/bfffffffff9ffbg13/7df7fffff3g36/bffdfbg15/dg12/bffffffdg15/",
  "99g16/dddg21/dddfff9fffffddfdffbfdg28/ddfffffffffdg25/dg10/dffffdd3g15/dfdbffffbg15/dd",
  "5ffffffbfff9ffffff3g17/7dfffffbffd9fbffffbg72/bg47/7fffffbg19/eg45/dg13/efff5g55/effff",
  "feg21/7ffdf7ffffffdfffbg13/dffdffffffbg12/dfffdfffffff7bfffbg10/df5fffdffffffbfdffff5g",
  "45/7g17/bfdffffffdffdedg17/9g12/bg14/bd9g15/3f3g15/6e7ffffffbff9f9ffff99g150/5g22/dg18",
  "/5g10/dffeffddffffdg24/7f6g27/dfeffffffffdg12/dff5g10/6fffffbdbdffffffdffefdffffffbfbf",
  "bfffffffffecfffff1fdg15/5f5fffff3ff3dbfffbbfbg15/7f7ffeff9g164/7g11/7ff5g20/7ff7g11/df",
  "ffffd7ffffdg14/7ff7g14/7g17/eg27/dff7g17/dfdffffffdffdfdfffffffff7fffffffdg33/5fffffff",
  "fdg32/dfdfffdfdffffdf7g15/cfffff9g59/df7fffffffffcg621/eg45/3g14/eg32/3f7g23/eeffffeg1",
  "5/"]

/-- Packed bitset 30 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask30 : Nat := sunMask% [
  "ffffffff7dfbg11/9ffebg11/efffff8effffeffff7ff3fffdfdfff9g10/6be7fff9f9fffeg28/efe7g15/",
  "bf9g162/efeff9effffdffffffeffffdfffffbffffffbfbffdeg10/9fffff9ffafffffffffefffffbfefff",
  "fffffdg14/efffeffff9affffdfffffbg18/bfffbffffdbfffffff7ffff7ff7df7ffbfffffbfbbffffff3f",
  "fff3bffffbffbfbbff3dff7fffffbfbfbg19/7f7ff7bfffbfbfbdbbg62/3g29/7g35/7g11/bg153/efffff",
  "ffffbg13/efffbfffffffeffffdffffffafffffbfffbbfffffdfffff9g10/bffffffbbfffffffffaffffff",
  "dg18/bfffbdffffb9ffffb9g152/7g30/cg11/effff7ffffffeg22/7ef7ffffffffeg23/eeg38/efffed7f",
  "fbbdffffffeffcfffff9eb2fffbfffffff6ff5f7bff3f3fffffffff7e7ffffe5bffdff3fefag21/7ff7aff",
  "fabg159/dff7g15/bb7f7bg17/bfb7fffffbf7ff3fffdfffffff33fffbbffffbffffdf7bfffffffffbffff",
  "ff7g24/bffdfbg28/bf6g11/6ffffdfff9bf2ff6bg10/5fdffffff2fffbffffbbffff5fd7ff9ff7fffffff",
  "fbfdg24/effffdfffffffffdg41/df3g12/7ffdf5bffff33g10/bfffdf53ffdffffffbffffff3g17/7bfff",
  "ffbffdbg30/bff7bg19/7ffffff3ffff3fff7f77ffbffbfffffff7bffff77f7g15/bfbg12/7ffff7bffffb",
  "fffffbffffffffeg21/6fefffffffff6g11/eg11/6fffff7g35/7g19/efffefeg21/7ff5b7ffffffbfffbg",
  "13/7ff5f7fff7b7ffffff3fffb57ff5f5fff7f73fffbdffffbffffdf5fff5ffffffff7ffff5g33/dffefff",
  "fffff5bbg12/eff9bdffffffeff4f5ffffffbfffbfbffff9fffffffff3g11/bebfffbf9bg14/7f7g15/6e7",
  "ffffffbff9bdfffdb9g153/df7g12/6f6g18/eff7fffff7f7ffdeffff5fffdfdefffffff6ff7fff4ffffff",
  "ff7f6g27/efeffffffdfdfffffdfffffffff5f3g14/bdbdffffffeffefdff7fb3bfbfbfbf3fb1effcfffff",
  "1f5g14/e4f5ffffffff3fbfffbbfbg15/7f7ffeff9bfbbbbg10/efff77f7ffffffafefabeffbffffffff6f",
  "f6ffff77ffaffebf3fffb3fff7e7ffffff3fffafff37b3ffa2efaffeff3f6fag25/afefafbfbbfffffbbfe",
  "fffffff7g14/d6f7ffdg14/7ff7eg16/77ffffdg17/7g12/7f7g15/7g23/effffffff7ffffffffefffffef",
  "fdfdfffffffff5f5ffffffeff7fffffff5fffff7g15/7fffff7f7eff5g32/effffffffdfdfffdfdg11/7g1",
  "0/bfefffbg23/bf7g17/2fffbg12/76g35/eg453/eg41/eg13/6fffefffffff7fffefffefeg13/7f6fef7f",
  "7g15/7f7g23/eg45/3g14/eg26/bfffff3f7g27/bg17/"]

/-- Packed bitset 31 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask31 : Nat := sunMask% [
  "fffffffffdfbg11/dg21/8effffeg17/bg17/9f9fffeg30/e7g15/bf9g164/eg35/bg14/bfffffbg20/eg2",
  "3/effffffffbg30/bfffbg21/7dg20/3ffff3g14/3dffffffffbfbfbg19/7ffff7ffffbfffbdbbg92/7g21",
  "1/bg17/bg19/ag22/dg28/affffffdg18/bffffdffffbdfffffdg152/7g42/eg11/eg22/7ff7ffffffffeg",
  "23/eeg47/bg11/dfffff9ff3g11/effdffbffbg26/3feg195/7g19/7bg17/bff7g10/bg11/3bg14/df7g17",
  "/7g27/dfbg28/bg22/9g17/dfdffffffeg14/dfdfff9g11/bfdg24/effffdg51/dg17/dfdfffff7g15/df5",
  "g17/7g17/7fffffffffdg80/bg32/bg14/7fffffbg43/eg21/eg17/7g55/efffeg23/7ffdf7ffffffbfffb",
  "g16/dffffffbg16/dffffffffbfffbdfffffffffdf5fffdffffffff7ffff5g45/5bbg15/bbg10/dg19/9g2",
  "7/bf9g15/7f7g15/6e7fffffffff9bdffffb9g155/7g14/6g32/dfffffdfffffdg15/7g40/effffffffdg1",
  "5/5f7g14/bdbg12/dff7fbfbfbfbfffffffeffcfffff1f5g15/5g10/bfbfffbbfbg15/7f7ffeff9g164/7g",
  "14/dff7g17/7fffeg17/7ffffdg17/7g12/7g17/7g32/7ffffffffeffffffffdg11/dfdffffffeff7fffff",
  "ffdg30/eff5g32/effffffffdfdfffdfdg22/bfffffbg23/bg19/bfffbg545/eg13/efffeg31/7fefefff7",
  "g15/7g71/3g14/eg32/3g47/"]

/-- Packed bitset 32 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask32 : Nat := sunMask% [
  "ffffffff7dfbg11/9g15/efffff8fffffeg17/dg17/9f9g51/bf9g164/eg20/dg14/bffdg11/dffffffffa",
  "g17/effffffffdg14/effffffffdg30/bfffbg13/7ffff7fffdg10/bffbffffff3ffff3bffffbffbfbbff3",
  "dffffffffbfbfbg19/7ffff7ffffbfffbfbbg92/7g211/bg37/ag10/bg11/9g17/bbfffffffffag25/bfff",
  "fdffffbbfffffdg152/7g42/eg11/eg22/7ef7ffffffffeg23/eeg38/eg20/dfffff9ff3g11/effdffbfff",
  "f3fffffffff7fffffff7bffdff3feg26/7g184/bbff7g18/bff7g10/bg11/b3ffffbffffbffffdffbfffff",
  "ffffbg36/bg28/bg22/9bg16/dfdg15/bbffffdfdfff9g13/dg81/dg17/dfdfffff7g15/df5fffdg13/7g1",
  "7/7g41/bff7g32/bg12/bfffffff7bg23/bfbg18/bffffbfffffbg72/7g35/7g19/efffffeg25/b7g10/bg",
  "16/5f7fff7g17/dg18/bffffdf5fff5g13/dg45/5bbg27/4g19/dg21/bebfffbf9bg14/7f7g15/6e7g10/b",
  "ffffdf9g155/7g14/7g18/eff7g10/dfffffdfffffdffffffff6ff7fff6ffffffff7g31/eg14/dg39/efdf",
  "fffbfbfffbfffffffeffcfffff5f5g28/bffffbg17/7f7ffeff9g164/7g14/dff7g21/eg22/dg17/7g63/7",
  "ffffffffeg20/5f5ffffffeff7fffffffdg27/7f7eff5g32/eg14/dfdg11/7g10/bfffffbg43/2g16/7g36",
  "/eg495/eg13/eg11/7fffffffefeg13/7fffefff7g87/3g47/3g47/"]

/-- Packed bitset 33 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask33 : Nat := sunMask% [
  "ffffffff7dfbg11/dg21/8effffefffffffbfffffffff9g10/6bfffff9f9fffeg30/e7g15/bf9g162/efeg",
  "15/eg19/bfffeg19/afffffffffefffffffeg23/efffefffffag29/bg26/dffffbfffffbfbbffffffbffff",
  "bffffffffbfbbffbdffffffffbfbfbg25/bfffbfbfbfbbg62/bg29/7g201/efffffffffbg17/bfffffffeg",
  "11/afffffffffbffffffdfffff9g10/bffffffbg10/affffffdg18/bffffdffffbbffffbdg152/7g42/eg1",
  "1/eg22/7ff7g32/eeg47/bffffffffeffdfffff9ff2g11/effdffbff3g11/7g11/dff3feg192/dff7g15/b",
  "fff7bg17/bfb7g10/bg11/3ffffbg10/df7g10/bffffff7g24/bffffbg28/bg13/effffdfff9bg16/dfdg1",
  "5/bbffffdfdfff9g11/bfdg24/eg14/dg41/df3g15/dfdfffff3g11/bfffdf5g10/bffffff3g17/7g10/bg",
  "33/7g39/7g13/7bg23/bg14/7fffffbg167/7ff5b7ffffffbfffbg16/dffffffbg11/bdfffdfffffff7fff",
  "fbfffffbffffff5fff5g13/dg36/effffffff5bbg17/dffffffeffdfdg17/9g27/bf9g15/7f7g15/6e7fff",
  "fffbfffbfffffb9g155/7g14/7g21/7g10/dfffffdfffffdffffffff6ff7fff7ffffffff7f6g29/eg14/df",
  "ffffffff5f3g14/bdbfffffffeffefdfffff3bfbfbfffffffeffcfffff1f5g15/5f5ffffffff3fbfffbbfb",
  "g15/7f7ffeff9g164/7g14/dff7g20/7eg22/dg17/7g14/7g39/effffffff7ffffffffeffffffffdfdffff",
  "fffffdfdffffffeff7fffffffdg30/eff5g32/eg14/dfdg28/bg47/bg13/6g631/eg45/3g14/eg32/3f7g4",
  "5/"]

/-- Packed bitset 34 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask34 : Nat := sunMask% [
  "ffffffff7dg29/efffffcfffffeffff7g12/dg10/6ffffffdg34/eg183/efefffeg31/bg23/afffffffffe",
  "fffffbfeg23/eg39/bg26/dffffbfffffbfbfffffffbg13/bfbfffbdffffffffbfffbg29/bfffbfbg63/3g",
  "29/7g201/efffffffffbg13/eg23/afffffffffbg31/bfffffffffag25/bg15/bg153/7g30/cg11/effff7",
  "ffffffeg22/7eg34/eeg44/7g14/cfffff9ff3g17/bg14/7ffffffffbffdff3feg27/bg167/7g15/bf7f7g",
  "21/7fffffff7g33/bfffffffffbg65/bg22/9g17/5g23/5fffff9g53/dg41/dg14/7ffdg23/dfffffdg76/",
  "7g36/7g16/7bffff77g17/bg20/bg171/bg11/bg16/5g18/bffff5g18/bg10/5g47/dffeffffffff5bg13/",
  "eg14/6ffffffffbfffbg34/bffbg14/7g17/6eg11/bg160/dg16/6g21/7fffffff7g23/6ffffff4fffffff",
  "f7f6g29/eg24/5g18/bg10/effffffffbfffbfffffbfeffcfffff5g17/4g12/bffffbg17/7g11/bbg25/ef",
  "efafeg14/effffffffafffbfffffbg21/bfbfffbeefaffeffffefeg25/afefffffbfffffffbfefffffff7g",
  "15/ef7g21/eg95/effffffff7ffffffffefffffeg14/dffffffffeff7g35/7ffeff5g32/eg14/dg26/efff",
  "bg97/eg495/eg13/eg35/7fffff7f7g41/eg45/3g47/3f7g27/bg17/"]

/-- Packed bitset 35 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask35 : Nat := sunMask% [
  "fff19ff375ffffeeffff739fff77g15/274effffe8ff379fff775dff3f19ffffffff763fffff9dff6e4fff",
  "f6ddfffff9ffff6cg14/37fbfffffffffea8fffffffdfffffff6fffff76g14/dffdfff7f4fffffffff777f",
  "ff76efff7g12/eg11/e4ffff7fffdff7g20/dfefffffeg11/acffffffffbffffbbbefffdffdffffffffdff",
  "cfffbfffbdfeefffbb9fbffefffdbfffbfffffffbabfbfbbbffffecffffa9ffdfffffdg17/9feffb9bbfff",
  "bfb9fbffedffffffffbfeffb9aebfddffddfffffffdff98bfffdffffee8ffbf999fefcedbbfbfbffffffff",
  "ebabfffbfffffeffbae98fffffffdffeedg12/deefcdbaef89ffffffff3fffff7g28/6ffag15/bfbff67fe",
  "ff3ffbg14/33g10/affbg35/effeffefff339ffbffbbff77fff77ffdff7g10/3f3bbf777fff7b7ffffffff",
  "f777fffffffffbffbff7b3bffbfbdffffbbfff3b9fffbf99ff77ddg13/3ff99fbbfb9g152/6ff5ffffffff",
  "eeff5666cf5f75d7fffffffff6eff676ef57e6cfff75d576e5e577f5d5fffffffeffeffffdddf6e4f5g10/",
  "df7f76f5g13/66fcfdfefeffffccdffecff5f7fff7feef75ffef75ffdfffffffffefefffe7dffffeeffff7",
  "fff5e6cg15/effffff7df7g18/5g38/a8g10/7ffffffff7ff7dffffffff6f88ffef1ef17ff8fffffff76f5",
  "ffb7f19ffeffeff6f3fff7f7fff7f4bf3ffbbfdfffdffff6cg19/9fff9g153/799fd7ffbf3f7ff3f7fb9f5",
  "f7df7g15/9fb77ffffff7b91dffddd37f99fbfffbffffffff77df5f7fff17f7fdg11/d5g18/bffffbfffff",
  "ffff6dfdffdff3fffff37f2bfdff5fdffffff72f6fff6f5dg14/efdddf3f3bbbfffbffafbbbfbfdd973fbb",
  "bbaf99fdffb995fffddg12/5effddbeffd9fffffffff5c5ffffffbff3f3bbf3f5dff7d5fffffff3f58ff3f",
  "1c3g12/dffdf5bbffbbfbfffffbfbbbf7f5d5fff9bfbbff9ffff3f3g18/9fffff9ffffbfbfbfbff77bffbf",
  "fff3f7fff3377ff7f77fffffffff3f7fff7g11/777bff777ff3fffbfbffffff77ffff377g18/bf7ff7g14/",
  "3f7fbfbbfffffbffbg151/73f5b3bffbf39ffbbffffdfdffffff57f5fff7fbbffffffff3f3b5dffdff1ff1",
  "b1bfffbbf7f3b3fffff173f1fdfbfbbfdffff1g40/cddbf5bbbffffbffffffdffff5ffffffd7f5cdffffff",
  "97f7bffbf9d9fffffff3f3bfbbg11/bf3d1f3f4bfbbf9bg10/7f7g18/dbff89bfff8fffff8ffbffbfffeef",
  "bf2ff8fff75d7fffffff6f4cbf375d3ffbg10/767dff7f5d7fafffbfaffabfbb7f3faafb3ffffffffb793f",
  "f76d7g13/32febffff8bfaacabffffff577dffffeeffffffff5f75fdffffff5ff4fdffffff57efffff75f5",
  "dfeff5dffdfdfefffff6fff7f7f7f5ffffff7f6dffffffff5f7ff5g12/566ff5dffffdfffcfdff7ff5d3ff",
  "b3bf6af3ba62b5dff5fdffffffdbfaf9faf4fbbfa6bff733b1d664fff3f1b1fffffff2fbfbf7fdf5f2afb3",
  "fb3dbfdfbbbbg19/2afb1bbbfbbfaafbbffffbff37fb3ffffff126fa57f7ff5ffffff72ffbbf37fff37afa",
  "ff3fff156ffedffffffbaffaff33fb3f3bfffffefbdfe6fefdfbff95fffe5g12/3f2faf9affabbfafadff6",
  "fe7f77g10/effcdff7ff7g13/67fe7dfefcff7fffdde7fc5f7fff5fffffff77ff7f77ff7ffffffffefcfdf",
  "7fd5df7fc5g12/deefcffffffffeeffffffbffdbf5f7fff7f7ffffffdffdf5ffffffdbf1f9fff5f7bff7ff",
  "fbf1f1dffff5g13/bg11/bf1ffffffffdffbfbdff7g14/dffff7dffffdg12/7777ff3f62fffaeacfdf75df",
  "fffffff3f3bffffffff7e69ff331ffd664effffffffbffaffaabfff73fdf72a8bf7efdcfffffff5fffdg13",
  "/1f2fag164/77fffff6g22/7g17/77ffffeeffff7g11/67ffff7g41/66g305/6ef7f37ff7bf7g33/37ffff",
  "f7fff7ffeef7fffff3feg17/afffb3b7g11/7ef7g13/66fffbbfffbffffff"]

/-- Packed bitset 36 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask36 : Nat := sunMask% [
  "fff19ff375ffffeeffff739fff77g15/274effff68ff379fff775dff3f19ffffffff763fffbf9dff6e4fff",
  "f6ddfffff9ffff6cg14/37fbfffffffffea8fffffffdfffffff6ffff776g14/dff5fff7f4fffffffff777f",
  "ff76efff7g12/eg10/7e4ffff7fffdff7g20/dfefffffeg11/acffffffffbffffbbbefffdffdffffffffdf",
  "fcfffbfffbdfeefffbb9fbffefffdbfffbfffffffbabfbfbbbffffecfffba9ffdfffffdg17/9faffb9bbff",
  "fbfb9fbffedffffffffbfeffb9aebfddffddfffffffdff98bfffdffffee8ffbf999fefcedbbfbfbfffffff",
  "febabfffbfffffeffbae98fffffffdffeedg12/deefcdbaef89ffffffff3fffff7g28/2ffag15/bfbff67f",
  "eff3ffbg14/33g10/affbg35/effeffefff339ffbffbbff77fff777fdff7g10/3f3bbf777fff7b7fffffff",
  "ff777fffffffffbffbff7b3bffbfbdfffbbbfff3b9fffbf99ff77ddg13/3ff99fbbfb9g152/6ff5fffffff",
  "feeff5666cf5f75d7fffffffff6eff676e757e6cfff75d576e5e577f5d5fffffffeffeffffdddf6e4f5g10",
  "/df7f76f5g13/66fcfdfefeffffccdffecff5f7fff7feef75ffef75ffdfffffffffefefffe7dff7feeffff",
  "7fff5e6cg15/effffff7df7g18/5ffff7g33/a8fffffff7ff7ffffffff7ff7dffffffff6f88ffef1ef17ff",
  "8fffffff76f5ff37f19ffeffeff6f3fff7f7fff7f4bf3ffbbfdfffdffff6cg19/9fff9g153/799f57ffbf3",
  "f7ff3f77b9f5f7df7g15/9fb77fffff77b91dffddd37f99fbfffbffffffff77df5f7fff17f7fdg11/d5g18",
  "/bffffbfffffffff6dfdffdff3fffff37f2bf5ff5fdffffff72f6fff6f5dg14/efdddf3f3bbbfffbffafbb",
  "bfbfdd973fbbb3af99fdffb995fffddg12/56ffddbeffd9fffffffff5c5ffffffbff3f3bbf3f5dff7d5fff",
  "ffff3f18ff3f1c3g12/dff5f5bbffbbfbfffffbfbbbf7f5d5fff9bfbbff9ffff3f3g18/9fffff9bfffbbbf",
  "bfbff77bffbffff3f7fff3377ff7f77fffffffff3f7fff7g11/777bff777ff3fffbfbffffff777fff377g1",
  "8/bf7ff7g14/3f7fbfbbffffbbffbg151/73f5b3bff3f39bfbbffffdfdffffff57f5fff3f3bffffffff3f3",
  "b5dffdff1ff1b1bbffbbf3f3b3fffff173f1f5fbfbbfdffff1g40/cddbf5b3bffffbffffffdffff5ffffff",
  "d7f5cdffffff97f7bffbf9d9fffffff3f3bfbbg11/3f3d1f3f4bfbbf9bg10/7f7g18/9bff89bfff8fffff8",
  "ffbffbfffeefbf2ff8fff75d7fffffff6f4cbf375d3ffbg10/767dff7f5d7fafffbfaffabfb37f3faafb3f",
  "fffffff3793ff76d7g13/32febffff8bfaacabffffff5775f7ffeeffffffff5f75fdffffff5ff4fdffffff",
  "57efffff75f5df6ff5dffdfdfefffff6fff7f7f7f5ffffff7f6dffffffff5f7ff5g12/566ff5dffffdfffc",
  "fdff7ff5d3ffb3bf6af3ba62b5df75f5ffffffdbfaf9f2f4f3b7a6bff733b1d664fff3f1b1fffffff2fbfb",
  "f7f5f5f2afb3fb3dbfdfbbbbg19/2afb1bbbfbbfaafbbffffbff37fb3ffffff126fa57f7ff5ffffff72ffb",
  "bf37fff37afaff3fff156ffe5ffffffbaffaff33fb3f3bfffffafbdfe6fefdf3ff15f7fe5g12/3f2faf9ab",
  "fabbfafadff6fe7f77g10/effcdff7ff7g13/67fe7dfefcff7fff5de7fc5f7fff5fffffff77ff7f77ff7ff",
  "ffffffefcfdf7fd5df7fc5g12/deefcffffffffeeffffffbffdbf5f7fff7f7ffffffdffdf5ffffffdbf1f9",
  "fff5f7bff7fffbf1f1dffff5g13/bg11/bf1ffffffffdffbfbdff7g14/dffff7dffffdg12/7377ff3f62ff",
  "faeacf5f75dffffffff3f3bffffffff7e69ff331ffd664effffffffbffaffaabfff33fdf72a8bf7efdcfff",
  "ffff5f7fdg13/1f2fag164/77fffff6g11/7g10/7g17/77ffffeeffff7g11/67ffff7g41/66g305/6ef773",
  "7ff7bf7fffffffff7g23/37fffff7fff7ff6ef7fffff3feg17/afffb3b7g11/7ef7g12/766fffbbfffbfff",
  "fff"]

/-- Packed bitset 37 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask37 : Nat := sunMask% [
  "ffffffff77g10/7g24/7effffeag17/bfffffffff6g11/e6ffff6g13/eg15/7fbg10/eag147/ag17/eg26/",
  "bfffeg19/bffffffffaffbfffffffffeffffabg26/bffffbbffffffffbg22/eg31/ag16/bfbffffffffefb",
  "bg14/efeg10/eeg17/efbfefafffffffffbg67/bg65/efffffefffbg17/7g29/bg47/3fffffbffbff7g20/",
  "bffbg303/7g44/eg56/7g38/bg44/3fffbg40/6ff3ffbg32/bfffbg154/bg17/bg23/bfbg21/bffbg22/bg",
  "36/bg32/ebg22/7g23/7bbbfffbfffffbbffffff7ffffbg10/bb7g80/7ebg22/bbg33/7fbg40/bg15/7g45",
  "/bfffbfbfffffff7g25/bf7g17/3fffffbg161/7g59/3ffffbbffffbg12/7g16/bg147/7g182/7f7g39/7g",
  "47/7f6fffffffff7f7g15/7f6g35/6eg29/eg17/7g22/efffff7g29/eg161/efffff7g71/7g23/7fffff7g",
  "29/eg12/7g35/7ffbg44/7g11/bfbfff7g38/7g14/ag29/eg28/bfffffffff7fbaff7g11/7g19/bg167/7g",
  "71/7g47/6g305/efffff7g39/3g22/bg23/b3f7g11/7eg16/7g15/"]

/-- Packed bitset 38 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask38 : Nat := sunMask% [
  "fff99fff7dg35/ceffffeafffffffff7ffffff99fffffffff6bfffff9dfffffffff6fdg27/7fbg10/b9g14",
  "7/ag15/bg37/bfffffefffdg13/ag11/efffffafffdg23/9g35/9feffffffddfffffffdffdcffffdffffff",
  "afffff9fffffffbffbg10/ebaffffbfffffeffbfefcg25/dfefeg15/bfffff7g47/bfffff7g23/7g59/bbf",
  "fffffbfffffffff7g24/7fffff7g10/77g12/bffff3bffffbfffffbffff3fdg29/9g309/7g30/eg11/eg10",
  "/6eg22/7g85/dg10/dfffff9ff1fffbfffffff7ff5fffff7g11/7fffff7fffffdff3g194/99fdfffbg11/b",
  "ffffdg17/bff7g11/dffddffff99fffffbfffffffff7dg12/dg47/dffffdg12/bffffdg11/efffffddg16/",
  "ddg11/bffffbbffffddf7ffbffffffdfdffbg78/dfffffdg13/dfffffbfffbg11/bfffffdfffffffbfffdg",
  "25/9g35/bg43/77ff3g13/7g45/3f7g165/7ff5g26/dffdffffffbg11/bfdffdg12/bfffffbfffffff7ff5",
  "ffffffffdg50/7bg25/dffdcg46/bdg53/8fffffcg35/cfffffdg15/7fdg63/7feg11/efffffff5f7g39/5",
  "g13/efffdg29/7f6g27/5f6g21/dg13/6efffffdffffffffdffeffffffffbfbebfffbfbfdfecfffff1g11/",
  "bfffffdffffeg11/bbg22/eg11/eg149/efffff7g53/7g23/7g15/df7g35/effffffbffdff7g17/dffffff",
  "ffdffdffffffffbff7g41/5ffffffffdffbg44/7f7g13/dg53/bfffffffff7fdf7fffff7fffcg27/7g593/",
  "eg45/3g14/eg32/3f7g29/6g15/"]

/-- Packed bitset 39 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask39 : Nat := sunMask% [
  "fffffff7g35/7ffefffffag26/7eg17/eg13/eg29/ag15/6fffff7g22/7g23/7g24/eg53/ag40/bffffffe",
  "g16/bg11/bag11/eg33/bg11/bg19/efffffeg19/afffffffffeg16/bg12/eg16/eeg47/bg34/6ffag26/3",
  "ffbg26/eg41/effefffbfbg15/7g22/7g29/bffbff7bfbg11/bfff3g11/7g16/bg174/efffff6feg17/eff",
  "fffff77efeg13/77g11/eg11/7g16/7f7g16/eefeg11/eg193/3fffbg26/7g14/bf3g195/bff7ffffff7ff",
  "fffffbg43/37ffffffffbg14/7ffff7f7g67/bg14/eg32/bfffffbffaffbfffffff73ffffbg11/7g18/eg5",
  "3/3ffeffbffeg20/bffbffbg20/bg44/bffffffffbfffffffff7fffff7g22/7g22/3fffbffffffff77g27/",
  "7g17/bg12/bffbg151/77g14/bg13/77fffff7g22/3fffffffffbfffffbfffffff73g92/eg50/7g56/bg17",
  "/ag14/7ffefffffffffbg16/7fffffbfffffbffbfffffffffefbg15/7g16/bbfeffffffffbefafffffff77",
  "7fffffeg33/7feg28/6g16/7f6fffffffff7f7g16/eeg29/7fffff7g77/7g49/bfff7g11/6feg13/7g11/b",
  "fafag23/afff3fbfffffffffefbfff6fffffffff7fffeg13/bfffefffffffbfffbfffeffff77g13/eg20/6",
  "ffefffefeg14/7g11/77g29/7feg14/eg11/eeg40/bg10/bg30/bg11/bg58/77g29/3g41/bafffffffff73",
  "bg15/7g17/bfag166/77fffffeg52/7g11/e7g46/eeg305/effff77fffff7g33/37g23/eg17/bffff3g13/",
  "7g16/eeg15/"]

/-- Packed bitset 40 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask40 : Nat := sunMask% [
  "ffffffff7g11/7fffff7g16/7feefffffeff77ffff77g16/76g17/6g28/77g161/ag15/bg61/eg11/effff",
  "fag41/bfffffeg15/bfeg18/bag16/bfffefeeg15/efeg10/effbaefag27/efeg15/3g53/bffffeg35/eg4",
  "1/effefff33bfffffbfffffffff7g22/7f7fffff7fffffffff777fffffffffbffbff7f7g11/bffff3g28/3",
  "g306/efffff7g12/eg17/efffefffffffeffff7ffffeeeg15/eg91/7g11/bfffff3ff37ffbg26/7g16/3ff",
  "fbg189/7fbfffffbg11/bfff7g21/7fffffff7g19/bg21/7g48/7g14/bfffbffff7fffffffffafffffff7g",
  "15/eg14/bffeg10/73fffffeg49/7g23/7fffffffff3f7fff3f3g27/bg22/bbffbffff7g33/bfbffff77bg",
  "13/bf77ffff77g15/7g11/77ffff777g15/77g213/77f7g26/77f7fff7g11/7f7g32/77g62/bg29/eg14/b",
  "fbg33/3ffffbbffbg41/afffffbffbffbg15/7g10/6ffeff7ffffffbg10/76g10/afffffeffefffffffffe",
  "g34/3efeffffffffaafafffffff777g17/77g11/7ffffffff77ffffff77ffffeg16/6g16/7f6g28/66g12/",
  "effff7ffffbffbfffffffff77fffff7fffffffffbfbfffbffffffbfbffffbbfff77g27/bbfffffffbg26/b",
  "g11/bbfbg147/6ffff77g17/7g16/6g11/7fffffe7g16/77g17/efffff7g34/eeffffffbfffbf7g27/bfbf",
  "ffff7ffbff7fffbf7g33/bf3g56/77g29/7ffbg14/7fffff7efeg11/bg13/77ffff7fffeg27/efeg164/77",
  "g47/7ffffeeg16/e7g46/77g305/eg45/37fffff7fffffffefffffffffeg17/affff3b7g28/66g15/"]

/-- Packed bitset 41 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask41 : Nat := sunMask% [
  "7ffd7f7f7dg23/dfffffe6ffffcef6ffe7fff7f7g21/6fffffecefffffff7f6f7g19/6fef6f7f7f7fffefe",
  "g151/eg17/bg17/eg19/bfffefeg11/afffffafffffafffefefffbfag23/efffafffffafafffbfbfffffef",
  "eg13/bfeeg17/beg11/bg10/eg16/ebaffffaeffffeffbfefag21/ebffbfefbfbfeeafffffffff77g28/bb",
  "g22/3fffff7g23/bg36/3g17/dffff77ffffffbg21/bbfffff7fffff7fffff7g10/77g10/bfbffff3bffff",
  "bffff3bffff3ffffff3g16/bfbfffffffffbbbfffffffefedefffffbfffffffeg17/eff9efffffffafbfff",
  "ffffbg27/efffbfb9ffbfafafffbbg20/bfffbffffbbfffadag153/7g12/effff7g12/cfffffcffff7efff",
  "f7fffff6cg10/eg11/6eg34/eeg44/7ff77ffff9fffff9fffff9ff3ff7bg28/77ffff57fbffdff3fff3fff",
  "f7g14/7fffffbffffffffbbg151/7f6fffffff3g11/bf7f7fffffeg15/7f7f7fff7f3fffeg13/bffffffff",
  "fefffbfffffffef3g21/efffffffffbfeg27/afffbffffdg12/7ffffcff6ff67fffffffffedg10/afbfffa",
  "bbfffa8ff7fb9ff7fef7fffbbg16/efffffffffeffeffefecff7ff57g19/7f77g11/3fffff1g14/7f75g10",
  "/bfbfffbbbfff757fbfbdff3fbf3fff33g14/7fb73f3f7f7fffffffbfbbff7f77g14/bfffffff77g34/77g",
  "16/73ffff73ffff77g11/bg14/7fffff3f7ffffffbg158/7ff53g25/7ff5ffffffbg11/bf7ff5g12/bffff",
  "73g10/5ffffff3g31/bfffbffffdffeff7fffff53g22/9ffeff66fffffffbfff3g34/26fbg14/3g17/22ff",
  "fffffafffbfffffafff6f6fffff3fffffffffefafff7f7g11/6fffffffffbfbfffffffff6g11/afffffffa",
  "fff3f6fffefffffefefff3g17/afafff6f7fffafag15/7dg16/75fffffdfffff5ffffffff7f7fffff7fffe",
  "feg17/6ffffff4ffffffff7f6g27/6f6fffffffffeffeffff77fffff5g17/57fffedffeffaffffffffbfbf",
  "bfffffbfef64g17/bffffa8ffaf2fffffff3fffbbg16/a73fffefbfbfbbbfafe8bg11/bfffffffafefafff",
  "ffffffefffeffeffffffffafbebfffffffffeg11/afafffbfbfffaeefafeeffffefeg25/afefbfafbeffff",
  "aeafef6fffff7g11/efffff7g21/ef7g11/7g17/7fffff6g11/efffff7g17/eg15/efefffefefffff77fff",
  "fffffefefffff7dffffffffeff9fffff5ffaff7ffff7g23/6fffff67ffafe1ffffeffffffbg17/3ffef6ff",
  "fffeffffffdffefff6f7g11/bfffffffff7g11/7g35/bg11/7f6fffffffff6g25/3fff3fffffffefffeg43",
  "3/effdeg19/7f75ffffeffffff5efffffeg13/efedg10/effffff7fffff5ffffffff7f6fff7f77g20/6f7f",
  "ffffffeffffdffffeg29/eg12/bff3f7g12/eg16/7fffffffffbffbff3f7g21/7ffeff3f6fffbg11/"]

/-- Packed bitset 42 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask42 : Nat := sunMask% [
  "fffdffff7dg35/ceffffeffff7g23/6ffffffdg10/6g29/7g215/bg23/ag17/eg39/bg23/bfeg19/eg11/b",
  "g27/ebaffffbfffffeffbfefag25/bfefbg69/bg132/7fffff7g11/7g12/bffff3bffffbfffffbffff3fff",
  "fff3g334/7g17/7g12/cg11/effff7ffffffeg22/7g81/7g14/dfffff9ff3fffbg28/7fffff7fffffdff3f",
  "ffbg197/bg11/bf7f7g21/7fffffff7g19/bg23/bg61/bfffbg22/dg17/dg12/bffffbbffffdff7ff9g11/",
  "bg41/dg41/dg17/dg23/dfffffdffffffbg25/bg11/bg23/bfffffff7g36/7g16/7bffff73g17/bg20/3f7",
  "g165/7ff5bg28/dffffffbg11/bf7ff5g12/bfffffbg10/5g59/5bg29/eg46/bg17/7g36/afffffeg21/7g",
  "13/eg45/7g17/7g23/7g23/7dg16/7dg20/7fffffff7g23/6ffffff5ffffffff7f6g27/7f6g12/eg29/dg1",
  "1/effffffffbfbfbfffffbffffdg17/bfffffdg12/bfffbbg22/eg11/eg149/efffff7g11/efffff7g59/7",
  "g17/7g35/eg12/7g17/dg11/dffffffffbff7g41/1g11/bg35/dffffffff7g69/bg13/7fffffffffeg25/3",
  "fffbg591/eg45/3g14/eg32/3f7g27/3f6g15/"]

/-- Packed bitset 43 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask43 : Nat := sunMask% [
  "fffffffffdg29/efffffcef6ffe7g27/effffffcefffffff7feg21/6fef6f7fff7fffefeg187/eg19/bfff",
  "eg19/afffffffffefffffbfag23/efffffffffbfffffffbg21/bg77/bfffbg25/bfffbg69/bg29/bg36/7g",
  "17/dg47/7fffff7g11/7g12/bffff3fffffbfffffbffffbffffff3g28/bbg18/bg25/eg11/afffffffffbg",
  "31/bfffffffffag25/bfffbg196/cg11/eg11/eg23/eg34/eeg44/7g14/dfffff9ff3ff7g29/7ffffffffb",
  "ffdff3ffffffff7g20/bg171/3g11/bf7g23/7fff7g23/bg23/3g31/bg29/afffbg22/dff6ff67g10/dg12",
  "/bg10/9ff7ff9ff7fff7g31/effeg32/7g20/dg14/7ffdg23/dffbffdg26/7fffff3g104/7fffff7g32/3g",
  "170/57g28/5g23/5g29/5g47/dg11/53g37/bfff3g34/bffbg14/7g17/66fffffffafffbg17/7g17/7g59/",
  "6g11/eg23/eg11/eg16/dg38/7g38/4ffffffff7g29/7g14/eg11/5g18/7fffffffeffeffffffffbfffbff",
  "fffbffffdg23/cffafffffffff3ffffbg16/e77fffefffbffbbfefecg20/afefag13/effeffffffffaffeb",
  "g23/afffbfffffbeefaffeffffefeg25/afefffaffeffffaeg50/eg104/7ffffffffeg17/effdffffffffa",
  "ff7g35/7ffaff1g32/eg14/dffffffff7g69/bg23/6g25/3fff3fffffffeg476/5ffffffeg16/dg17/7fff",
  "ff5ffffffff7fffff7ff7g35/dg50/3g47/3g29/3fefffbg11/"]

/-- Packed bitset 44 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask44 : Nat := sunMask% [
  "g45/cff7ffeg28/eg15/7feg207/bg37/bfffffeg17/ag11/efffbfag41/bg21/bg20/beg22/eg16/ebeg1",
  "0/effbfefag27/eg47/bg143/bbg11/7fffff7g11/7g17/3g10/bbffffbffffff7g347/eg17/eg11/eg10/",
  "eeg10/eg93/7ff77ffffbfffff9fffff9ff3ff7g29/7g14/3fff3g197/3g11/bf7g23/7fff7fffff3g17/b",
  "g23/7g61/bfffbffffdg17/dg16/edg10/afbfffafffffffff7fffff7feg69/7ff7g11/3fffff1g14/7ffd",
  "g12/bg23/bffff7g35/bg20/bffffffff7g35/7g17/7g11/7g200/7ff57g25/7ff5g20/7ff5g36/7g53/bg",
  "22/bffffffefffffffbfff3g89/ag11/3g17/7g11/6fffffffffbfbfffffffffeg11/afffffffeffffffff",
  "feg35/ef7g22/dg17/5g11/7ffffffff7g13/eg17/eg15/7feg29/eg12/eg29/57fffeffffffag10/bffff",
  "fffbffff5g17/bg10/afffffff3g27/efbg11/bg11/bfffffffbfefag16/effffffffbfbebg21/afafffbg",
  "11/eeffffefeg39/aeag21/eg77/eg41/eg12/7g17/dg11/dfffff5ffbg44/3g47/dffffffff7g83/7ffff",
  "fffff6g29/7g11/eg609/eg15/3g14/eg32/3g31/eg15/"]

/-- Packed bitset 45 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask45 : Nat := sunMask% [
  "g39/efffffeff7ffeg28/effffffcffffffff7feg207/bg37/bfffffeg11/afffffag15/bfag41/bg21/bf",
  "feg17/bg40/ebeffffafffffeffbfefag27/efbg99/bg102/7fffff7g11/7g28/bbffffbffffff3g48/bg3",
  "7/bfffffffffbg31/bfffffffffbg29/bg208/eg10/ecg10/eg12/eg80/7fff7g10/9fffffbff3ff7g29/7",
  "7fffffffbfffff3fff3ffff7g192/3g11/bf7g23/7fff7fffff3fffeg13/bg21/ef3g65/bg25/7ff67ffff",
  "fffffeg11/afbfffffffffb8ff7fbbff7fef7fffbbg34/ecg26/7g14/3fffff3g14/7ffdg10/bfffffbbff",
  "ffffffbfbfffffbfffffb7g35/bg83/7g11/7g233/5g23/5g18/7g58/dg12/bg37/bfff3g34/bffbg14/7g",
  "66/7g45/eg13/efffefffffefeg27/eg24/dg38/7g38/cg95/affffffffbfffffffffbffffdg17/bfffff8",
  "ffbfefffffff3ffffbg22/eg12/9g20/bfffag16/effffffffbffebfffffffffeg11/afafffbffffffeefb",
  "feeffffefeg39/aeg155/7g10/eg18/dfffff7ffbg31/efffffffffbfe3ffffeg29/eg12/dg770/3g47/3g",
  "47/"]

/-- Packed bitset 46 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask46 : Nat := sunMask% [
  "ffffff566ffc022f088faf0c262f19123f1806ff0f8aafc8ff7f5dfffffff33ffbffffff0fff2c032f193f",
  "3f5913bf196e6ffc0f3f088eaf89fffffff66ffe8aafc957ff5f8bbf88033f1affffff133f1baf2f3e0b2f",
  "df032f1af7ff1a8fbf9a9f3f1bfffffff33f1b432f1a03fffa032f1f3f3ffb13bf1fffffff037f1a8faf9a",
  "fffffff32ffaabbfdb47ff5ffbbf9aa23ff8ffffff822ff8af2ffc8a2ff9f23ff886fff88aaff8d33ffdff",
  "fffff33fffc22ff8fffffe832ff9bf3ff9d3bfff8afff8c2fff89eaff8fffffff67ffc9bbff9cfffff9bbf",
  "f9fffffff66f6ef32f2aaf2f2eb33fbba22f3aa6ff2abbbfbbb33ffbfffffff33f3be22f2aa2ff2af32ffb",
  "bfff7bf7ff7fef6ffeb33ffbfeaffafffffff22ffaffffffe6ff6faaafab123ff8566f6c022f088f2f0c02",
  "2f19af2f3affffffceffccg13/3bf3bffffff02ff28032f8f3f3f59ffffff3b3ff9023f1e8eaf98fffffff",
  "22ff88effcf57ff5f9bff9902bf2f5eff6f03ff2ccfbf6dffffff02bfbc06ff2cceffec1fbf3dg13/abffe",
  "13ff3df3bf2f3fff7d1bff3dfbbffc02bffcg18/8abffd47ff6f8abfac3fff197fff7d3fff3bffffff3fff",
  "193fff193ffffdbfff993fff59g10/5f7fff193fff3f3fff3b3ffffb3fff193ffff93fff19bfff9bg11/9b",
  "fffd97fff5fbfff99667f6fffffff766f6eef6f6e667f7f666ffe76ffeeeeefee777f7fffffffff7f7f666",
  "f6ee6ffee676f7f7f7fff77ff7f6ffffe667feeeeefeffffffffe6fffeeefff66ff6feeffee8afff8566ff",
  "caaaffa8fbfffffffff422ff8f6fff8faaff8133ff9fffffff3bff9622ffa06fff98faff9ffffff13bff91",
  "b3ffd023fffceeg10/22ff88aaff9f6ffff8aaff8ffffff5efffc0aff188fff1c0aff1d4bff180efff88af",
  "fbf1fff1dfffffffbffd9ffffff6fff7c4fff5d7fff5d1bff1b0afff8g19/affffeafff9ffffff8fff988e",
  "fff8dfefffaeaf9c8faf9c9ebf998ebf989fff9b8eaf989fff99ffffffffbf99feff988efff8afaf99ffbf",
  "d9ffffff9eaff8aebf98g14/aff98eafd9ceffdf9fbf99ffffffd77f7d137f1d9f3f1f133f1ff3ff1917ff",
  "199bbff913ff1dfffffff33f1953bf59f7ff7d33bf3bff3fdf1bbff91f3fff13fff99fbf99ffffffff3ff9",
  "bfbffb5fff5f9bbfd922ffff76ff6eg12/22ff3f22ff3e66fffffbffbf33ff3ffffffff3ff3f6fff2e22ff",
  "2fabffbfffff7f33ff3f3bffff26fffeaeffaefffffff3ffffaaffefffffffaaffae02ff08g12/9ffffcfa",
  "ff1902ff184fff4c8affc813fff9fffffff7ffff46ff0c02ff280bff0fffffff13ff190afff806ff88ceff",
  "ccfffffffefff9feffcd57ff5f8aff88023f08fe6fec022f48bf2f0cabaf9b022f18ffffff8aaf88933f19",
  "fffffff33ff9f77f5d2afff8432ffdbf3f5913ff194eeffc0a3fa89eaf8afffffff22ffa8aafe9f6ff4f8a",
  "af88233f2a766ffe223f2affffff222f3f222f3af6ff2aeeefee3f3f3ffffffff77f7f622f2f22ff3a333f",
  "2bffffffb3ff3b2a2fff667f6eaeafaafffffff22ffaaaafebffffffaaafaf923f19feffff0a2f1f8f2f1f",
  "fa2f1bf22f1906ff198aafb933bf19fffffff33f19423f1912ff3d573f19ffffff13bf1d4a2ff902bf19fe",
  "af99fffffff22ff9ffffff57ff5f9aafd9e67f5cf66f7ee66f5cff6f5ce66f5fe77f7cfeffdcfffffff77f",
  "ddffffffff7f5de66f5feffffcg10/5df7ff5dfffffdffffffeeefddffffffff6ffcefefdde6g10/4f7f6f",
  "5fef6c6f6f6ccf6f6cffffff4f6ffcffff6cffffff5f7f7dffffffff7f7d4f6f6d4ffffc4f6f6d7f7f7f5f",
  "ff7d4f6ffcffffffefefeeffffffff6ffccfffedffff6fdfefec023ff8566f6fceefcc9f3f1df66f5d06ff",
  "3806ff08fbbf991b3ff9fffffff33f1942ef0f43ff28032f09ff3f5913bf1d0a3ff8f23f088fef88ffffff",
  "fa2ffaaaaff9ffffff8aefa8f7ff7fd77f7fdf7f5fdf7f5fd77f5fffffffd7ff5fdfffdff77f5ffffffff7",
  "7f5ff77f5g11/dfff7f5fd7ff5fff7fffd77f5g14/7ffffdfffdfd7ff5fdfffdf063f08d66f6c062f08df6",
  "f4c062f1d262f3a06ff8acebf88173f99fffffff73f5d666f4cf6ff28073f093fbf7917bf19fe6ffc0fbf0",
  "88faf98fffffff66ffeafafc946ff4ffeafacaa3f2ad66f6e822f0a8faf8e823f5b862f1a96ff0aaabfaa9",
  "33f1bfffffff33f1bc62f0a8fff2a933f1bbf3f7bf7ff5f8f2ffacebf9a8faf8ffffffff3bffb9aafcbc6f",
  "f6f9bbfdf6a3f085e6f6c6a2faacf2ffc4a2f194a2f184eff4ecaafc87b3f3bfffffffbff396a2f0a4aff2",
  "f7b2f1f7fff595bbf194a2ff8fabf8fdfbf99g12/caafcb4eg11/23f3b566ffd43ff199f2f1d022f193f3f",
  "3b06ff1d8faf999bbf99fffffff77ffd422f1902ff3d8baf997f7f5f13bf19cfeffd223f3b9eaf99ffffff",
  "f66ffdffffff46ff5fffffff2aff2affffff83af088faffc522f19022f1a4fff088aaff8f33f59fffffff3",
  "3f1942ff0802ff28036f09ff3f7b13ff190aaff882bf088ebf8ffffffff22ffcffffff46ff4f9aaf8866ff",
  "6e576f6c46ef4dffffff466f5d467f7c4fff5cfeefcf577f5dg10/5d666f7eceffec576f6f7f7f5dffffff",
  "ceeffe467f4ccfefccfffffff67ffcceefcf46ff4fceefcc02ff08d6ff6cfaff898fff0c22ff3b03ff1806",
  "ff0f8affcg14/3ff5942ff0c46ff6fffffff3fff7913fff91afff8ffff088eff88fffffff2fffa8fffc946",
  "ff4fffffff223f8f766f6fbbbf9faf2f0f332f1ff22f1f2fff4faaaf8f3bbf1ffffffff33f5f622f2f22ff",
  "ff333f9f3f7f5f33bf1f2a2fff223f2fafff8ffffffff22fffafafcf66ff6fbaaf8f02ff0876ff6c02ff0f",
  "8fff8c46ff5d02ff18f6ff089aff8817fff9fffffff3ff1942ff0802fff883ff093fff5993ff990afff8ff",
  "ffff8eff88fffffff2fffafeffff5fff5ffbff89"]

/-- Packed bitset 47 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask47 : Nat := sunMask% [
  "ffffff566ffc022f088f2f0c022f19022f1806ff0f8aaf88f77f5dfffffff33ffbffffff0fff28032f093f",
  "3f5913bf194e6ffc0f3f088eaf88fffffff66ffc8aafc957ff5f8aaf88033f1affffff133f1baf2f3e032f",
  "1b032f1af7ff1a8baf9a1f3f1bfffffff33f1b432f1a03fffa032f1b3f3ffb13bf1bffffff033f1a8faf9a",
  "fffffff32ffa8bafdb47ff5ffbaf9a823ff8ffffff822ff88f2ffc822ff9f22ff886fff88aaff8933ff9ff",
  "fffff33fffc22ff8fffffc832ff9bf3ff993bfff8afff882fff88eaff8fffffff66ffc9bbff9cfffff9bbf",
  "f9fffffff66f6ef22f2aaf2f2eb33f3ba22f3aa6ff2abbbfbbb33ffbfffffff33f3be22f2aa2ff2af32ffb",
  "bfff7bf7ff7fee6ffeb33ffbfeaffafffffff22ffaffffffe6ff6faaafaa023ff8566f6c022f088f2f0c02",
  "2f192f2f3affffffceefccg13/33f3bffffff02ff28032f0f3f3f59ffffff1b3ff9023f088eaf88fffffff",
  "22ff88affcf57ff5f9bbf9902bf2f56ff6f02bf2c8fbf2cffffff02bf3c06ff2cceffec1fbf3dg13/2bffe",
  "13ff3df3bf2d3fbf7d13bf3dfabffc02bffcg18/8abfed46ff6f8abfac3fff197fff7d3fff3bffffff3fff",
  "193fff193ffff9bfff993fff19g10/197fff193fff3f3fff3b3fff7b3fff193ffff93fff19bfff99g11/9b",
  "fffd97fff5fbfff99667f6effffff666f6eef6f6e666f7f666f7e66ff6eeeefee777f7ffffffff77f7f666",
  "f6e66ff6e676f6f7f7f7f77ff7f6efffe667f6eeeefeefffffff66ffeeeefef66ff6feeefee8abff8566ff",
  "caaaffa8f2fffffffff022ff8f6fff8faaff8133ff9fffffff33ff9622ffa02fff88baff9ffffff13bff91",
  "b3ff9023fffceeg10/22ff88aaff9f6ffff8aaff8ffffff5eff7c0aff188fff1c0aff190aff180efff88af",
  "f9f1bff19fffffffbff19ffffff4eff7c4fff5d7fff5d1bff190afff8g19/affff8affd9ffffff8fff988e",
  "bff8deefff8eaf988faf9c8eaf998eaf989fff998eaf989fbf99ffffffffbf99feff988effb88faf99bfbf",
  "d9ffffff8eaff88ebf98g13/eaff88eafd9ceffdf9fbf99ffffff577f7d133f199f3f1d133f1ff3ff1917f",
  "f199bbff913ff19fffffff33f19533f19f7ff7d333f3b3f3f5f13bff91b3fff13fff99fbf99ffffffff3ff",
  "9bbbffb57ff5f9bbf9922fffe76ff6eg12/22ff3f22ff3e66fffebbffbf33ff3ffffffff3ff3f6fff2e22f",
  "f2eabffafffff7f33ff3f3bffff22fffeaeffaefffffff3ffffaaffefffffffaaffae02ff08g12/8ffffcf",
  "2ff1902ff184fff4c8aff8813fff9fffffff7ff7f42ff0802ff2803ff0fffffff13ff190afff802ff08cef",
  "fccfffffffafff8feffcd57ff5f8aff88023f08f66f6c022f088f2f0c8aaf99022f18ffffff8aaf88133f1",
  "9fffffff33ff9f77f5d02fff8032ff93f3f5913bf194e6ffc023f088eaf88fffffff22ffa8aafc9f6ff4f8",
  "aaf88223f2a766ffe222f2affffff222f3b222f3af6ff2aeeefee3f3f3bfffffff77f7f622f2f22ff2a232",
  "f2bffffff33bf3b2a2fff667f6eaeafaafffffff22ffaaaafebffffffaaafaf023f19feefff022f1f8f2f1",
  "df22f19f22f1906ff198aaf99133f19fffffff33f19422f1902ff39133f19ffffff13bf190a2ff9023f19f",
  "eaf99fffffff22ff9ffffff57ff5f8aaf99e67f5cf66f7ee66f5cef6f5ce66f5de66f5ceeffdcfffffff77",
  "f5dfffffff77f5de66f5feefffcffffffff7f5df7ff5dff7ffdffffffeeefdcffffffff6ffceeefdde6g10",
  "/4f7f6f5f6f6c4f6f6ccf6f6cffffff4f6f7cffff6cffffff5f7f7dffffffff7f7d4f6f6c4ffffc4f6f6d7",
  "f7f7d5fff7d4f6ffcffffffefefeeffffffff6ffccfefedffff6fcfefec023ff8566f6fceefcc9f3f1df66",
  "f5d02ff1806ff08fbbf99133ff9fffffff33f19422f0f02ff28032f09ff3f5913bf190a2ff8f23f088eaf8",
  "8fffffff22ff88aaff9ffffff8aaf88f77f7fd77f7fd77f5fdf7f5fd77f5fffffffd7ff5fdfffdfd77f5ff",
  "ffffff77f5fd77f5fffffffdfffdfff7f5fd7ff5fff7fffd77f5fdfffdffffffff77fffdfffdfd7ff5fdff",
  "fdf063f08566f6c062f08cf6f4c062f19262f3a06ff088eaf88173f19fffffff73f19466f4cf6ff28072f0",
  "93f3f5917bf19fe2ff80f3f088eaf88fffffff66ffc8eafc946ff4ffeaf88a23f2ad66f6e822f0a8faf8e8",
  "22f1b822f1a86ff0aaaafaa933f1bfffffff33f1bc22f0a8fff2a933f1bbf3f5bd7ff5f8f2ffa8abf8a8ea",
  "f8ffffffff33ffb8aafcbc6ff4f9bbf9b4a3f085e6f6c6a2f2acf2ffc4a2f194a2f184eff4ccaaf887b3f3",
  "bfffffffbff194a2f084aff2f4b2f0f7fff595bbf194a2ff8fa3f0fdfbf99g12/caafc94eg11/23f3b566f",
  "7d02ff198f2f1d022f193f3f3b06ff198faf999bbf99fffffff77ffd422f1902ff398baf997f7f5d13bf19",
  "ceeffd223f3b8eaf99fffffff66ffdffffff46ff5fffffff22ff2affffff022f088f2ffc022f19022f180f",
  "ff088aaff8f33f19fffffff33f1942ff0802ff28032f09ff3f7b13bf190a2ff8023f088eaf8ffffffff22f",
  "f8ffffff46ff4f8aaf88667f6e566f6c466f4cffffff466f5d466f5c4fff4cfeefcf577f5dfffffff77f5d",
  "666f6eceffec476f4d7f7f5dffffffceeffc467f4cceefccfffffff66ffcceefcd46ff4fceefcc02ff0856",
  "ff6cfaff888fff0c02ff1902ff1806ff0f8aff8g14/3ff1942ff0846ff6fffffff3fff5913fff90afff8ff",
  "ff088eff88fffffff2fff88fffc946ff4fffffff223f0f766f6fbbbf9faf2f0f222f1ff22f1f2fff0faaaf",
  "8f333f1ffffffff33f1f622f2f22ffff333f1f3f3f5f33bf1f2a2fff223f2faeff8ffffffff22fffafafcf",
  "66ff4faaaf8f02ff0856ff6c02ff0f8fff0c46ff5d02ff18f6ff088aff8813fff9fffffff3ff1942ff0802",
  "fff803ff093fff5913ff190afff8ffffff8eff88fffffff2fff8eeffef57ff5ffaff88"]

/-- Packed bitset 48 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask48 : Nat := sunMask% [
  "ffffff76g16/76g17/eg32/eg20/effff7fffeffeffeg14/eg16/bffffaffffffbg12/bffff7g16/ebffff",
  "bg13/bfffbf3fffag24/3g10/eg13/bfffff7g10/bffffaffffffbffffaffffffbbfffbf6g10/bafffag19",
  "/bfffbg24/befffffffffag19/bg10/bbg21/effffffbg17/bg29/bffffeg24/bg41/bfffff76ffffbg12/",
  "6g46/73ffffbg23/3ffffffeg22/77ffffbbffffffffeffefffffffffeg13/eg11/eg29/bg53/ag15/eg16",
  "6/effefffff7g74/eefeffeg20/6ffeg158/eg22/7g11/beffff3g23/7g23/3g41/bg10/eg11/eg13/eg11",
  "/efffeg29/eg29/eg19/efffffeg34/77fffff7g11/bg39/bg48/7g11/bg30/6g11/bg28/bg23/bbg11/eg",
  "28/bafffffffffbg19/afffbf6g11/afffff3fffbg19/2ffebg19/affffffffebffffeg20/7fffffaffeff",
  "ffffffeg14/efbbg16/bafffff7g22/3bg23/effff3ffffffeffeg20/6fffffaffefbffffb7fffffbg11/b",
  "fffff7g17/bg82/bffffffbg12/eg21/bfeg11/affff3bfffbg13/bfffb3afffffffffbg18/3ffffbfeg28",
  "/bbfffffffffefeg69/eg31/eg51/effffefffffff7g46/eg52/efffffefffffeeg151/7g41/7g242/eaf6",
  "ffffbffffaffffeff2fffbg13/bfffbg35/bg12/bg10/bg19/affeffeffefbfffffffffeffefffffffffef",
  "fffff7bfffb7eg11/afffag23/b7fffeg20/ag29/affeffeg16/76g16/3ffffb7g11/bffffbfbfffbg24/b",
  "ffffbg18/bffffbfeg22/76g27/ag11/bg41/bfffffbfffffbg65/e7g17/7fffff7g17/7g28/eg24/7ffff",
  "efffffeg18/7g305/7g15/ef7g23/3ffffbg18/3ffffabfffebg12/3g16/eg30/"]

/-- Packed bitset 49 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask49 : Nat := sunMask% [
  "g335/eg59/eg78/bg59/bg41/bg11/bg60/bg28/bg58/eg55/bg236/eg83/eeffffeg223/3g47/3g64/eg1",
  "69/bg100/bg42/bg28/bg23/bg90/bfffffbfffbg19/bfffbg28/ebg58/eg19/bbg28/bg29/bfffffffffe",
  "g36/bffffffbg35/bg82/bg55/bffff7g18/bfffbbbg28/bffffbg197/effffeg107/eg164/7g41/7g250/",
  "bffffeffffeg20/bfffbg48/bg10/bg22/eg30/eg25/bfffbg82/eg62/bg52/bg58/ag53/bfffffbg173/e",
  "g346/eg25/3ffffbg18/bffffbg18/3g16/eg30/"]

/-- Packed bitset 50 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask50 : Nat := sunMask% [
  "g76/eg35/eg180/eg11/eg29/eg59/eg192/bg60/bffffbg53/7g15/eg68/bg53/bg15/eg166/eg83/eeff",
  "ffeg23/eg199/3g47/3g52/eg71/eg29/eg79/bg39/bg103/bg52/bg41/bbfffffffffbg37/bfffff3fffb",
  "g19/bffebg19/bg41/bffeg23/eg19/bbfffff7g62/eg26/bfffffffffbffffffbg35/bg82/bffffffbg48",
  "/bffff3bfffbg17/bg11/bg65/eg71/eg83/effffeg54/eg52/efffffefffffeeg151/7g41/7g245/7ffff",
  "bffffaffffeg24/bg35/bg12/bg33/efffffefbg22/eg25/bfffag79/bg65/bg28/bg53/7g28/ag53/bfff",
  "ffbfffffbg65/e7g100/eg24/7g321/eg25/3ffffbg23/ag18/3g16/eg30/"]

/-- Packed bitset 51 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask51 : Nat := sunMask% [
  "fffffff7g136/bffffbffffffbg34/ebffffbg23/ag35/eg47/eg29/eg138/bg34/eg66/bg24/7g46/73g1",
  "43/bg245/7g74/eeffffeg217/bfffff3g23/7g23/3g124/eg97/7g112/bg30/7g11/bg52/bg96/3g23/3f",
  "feg20/bg70/bbg16/bbfffff7g23/bg28/7fffffffffeg43/bg11/bfffff7g17/bg82/bg317/eg12/7g99/",
  "eg462/ag11/bg100/eg30/efffffffbfffb7g12/bfffbg23/bg25/bg70/3ffffbg19/bfffbg258/7fffff7",
  "g46/eg378/7g23/3g23/3ffffeg18/3g47/"]

/-- Packed bitset 52 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask52 : Nat := sunMask% [
  "fffffff6g17/eg17/eg53/effff7ffffffeg46/bg34/ebffffbg23/ag35/eg35/bffffffbffffaffffffbg",
  "22/ag23/bg24/bg64/effffffbg17/bg252/eg35/eg29/bg236/effeg80/eefeffeg217/bfffff3g47/3g9",
  "4/eg29/eg29/eg61/7g214/bg12/eg77/afffff3g23/2ffeg20/ag53/eg16/bbg16/bbfffff7g23/bg23/e",
  "ffff7fffffffffeg36/bffffffbg11/bg23/bg82/bg317/effffeg107/eg450/bf6ffffbffffaffffeff6f",
  "ffbg97/effeg30/efffffffbfffbg13/afffbg23/bg25/bg29/eg23/6g16/7g24/bfffbg55/eg51/eg132/",
  "7g17/7g23/7g53/7g335/7g15/eg25/3g28/eg18/3g47/"]

/-- Packed bitset 53 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask53 : Nat := sunMask% [
  "ffffff76efffffefefffbf6f37bg13/6ffaafefffff7g26/3afffffffff33bf7f7fefffffff6fbebfeg19/",
  "7fff7fffbfeg13/bf3f7bff2f7efb7g13/7fbfbffag19/3ff7bf3fffab32g13/7g11/7fbffffag13/bbffb",
  "ffff7ffbfffff3bffaffffffbf2ffaff2ffebbfffbffffffbfffffbbaffaf77g16/3fffbg19/3bfffbg11/",
  "bfbffbg12/bbfffbffffffbbbg10/effefffefeeffefeebbg10/bfffefbbfffffbg17/bfffffbg24/eg14/",
  "eg19/efffffeefffffbffbffffffbf2ffaff3fff3f3ffbg47/b3f2g17/3fffff7ffebfbffag18/7fffffbf",
  "fffff7bf7fffff7fffff7fffbg19/7fffffffffbg22/3ff7ff3bg10/bff7ffbbg28/bbfffffff7ffbbg148",
  "/6ff7fffffffffefefff6f6f777fffffffff7ffffffeefee777f7g13/77ff7g20/7ff7g11/eefeg18/efff",
  "7fff6g158/effffffff7bg10/7g13/bfffff3fff7g23/7f7g11/3fff7b3g30/eg15/efeffffffeg11/affe",
  "bfbffbffffffbffffffeaffag25/efffabfbffbg14/affffffffeg18/bfbffffeffffbfbg15/3f7f7fff3f",
  "7f333fffffffff3fff7fbfbffbg18/73fffff7ff7f33bffbffffff3bbffb7f7g14/bg18/7fff7fbbbffffa",
  "g22/bbff7fffffff7g29/7fff7ff2ff7fbbg10/33ff7f3g11/befffeg13/ag10/bafffef2ff7g23/7bg10/",
  "effaffeff3fffbg19/2ff6eg13/bfffffafffffffffeg19/effeffffffffaffeffbbf7bfe6fff3f2f6fff6",
  "f6ebbbffbg12/bbfffbf77g16/7ff7ffaffff776g15/7eefffff7feeffbfeag12/bfafeffefffffafffef3",
  "bf7b777fffbf3f7bffffff3f3f7g11/7fffffff3f3f7g13/73fffff7fffb333ffbg14/3fffff7f7g19/bbb",
  "ffbffffffbbbfffffbf7bfeffff3faf7fffafffffbf7bffffff7ffffffaafff33ff7bg12/7ffffbf6ff7f7",
  "7fffbffffff33bf7fffafffffff7ffefffbg24/baaffffffffeg10/7ffffffff7g23/7g17/7ff7ffffffeg",
  "13/7ff7g53/7f7fef6f7f6f6effff6eg16/6g29/7ffffffeg12/7fff7g18/eg16/efffff6fffefeeg145/7",
  "ff7ff7ff7fff7f7fff7ffff77f7g11/7ffffffff77g19/7g20/7ff7fff7g37/7fffffffffbffaff6f6f3f3",
  "f7bff6f6e7f7fffffffff7fffeffffffbg18/7fff7fffff6b3f3ffbffffffbfbfffff6fffffff6ebfbffag",
  "12/bfffeb7fff6fffaffefebf7af77f7fbf2feaffbfeeb73f7bffffffbfff6ffeffeaf77f7g14/7ff7ffff",
  "fffb73ffbfffffff7ff7fbfag27/bebfeffeff6fbfbffffaffff7fffff7ffffafffffefbfffbffffff7fff",
  "fffefffe7g17/7g11/7bg11/bfffffbg29/ag17/abffb76efff7ffffbffafff7g11/3g36/2ffffbbaffbff",
  "ffff33bffbg12/bebffbg18/7g156/6ff7e776fff7fef7fffffff77ff7fffffff7fff7fffffff77ff7g13/",
  "77ff7ffefffeff6g16/eefffff7ffefffffeg13/eefff7fff7g296/afffb76ff6g11/eeg19/efffe37fffb",
  "g12/73ff7bf2fffag12/b3fffb3ag14/eag13/eg11/bffff"]

/-- Packed bitset 54 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask54 : Nat := sunMask% [
  "fffffff6eg34/eg36/eg17/efffffffeffeffeg51/6g125/bffaffffffff2ffaffeg21/bbeffag19/bfffb",
  "g24/bg29/bffffbffffffbbbg25/eg123/bffbffffffff2ffeffbg57/bf2g17/7fffff7g33/bfffffffbg1",
  "7/bg29/bg22/bffffffbg46/bbg11/bg161/efffff6feg21/effeg58/eefeg26/eg158/eg40/3g47/3g55/",
  "eg34/eag32/ebfbg17/affffffffeg25/effffbfbg23/bg57/bfbffbg48/7fffffbg78/ag22/3g12/eg28/",
  "bag47/afffff3fffbg19/affeg20/ag41/affefffbffffeefffffafffffefeg19/bbfffff7g30/eg25/eff",
  "fffeg13/bfaffffefffffaffffffbffbff7fffff3g33/bfbg27/bg19/bg27/bfbffbffffffbfbg10/effff",
  "ffefffffag22/aafff3bfffbg17/bg11/bg14/ag50/eg71/eg74/efffff6ffeffffeg54/eg52/efffffeff",
  "fefeeg151/7g41/7g114/efeg53/eg29/eeg28/efffeffefffffff77fffffeffeffffeg20/efffef7g30/7",
  "g46/effeffeffeg24/eg25/efffeg79/ag22/76eg11/ag52/effffbfag28/eg22/7g160/e7fffffffeg33/",
  "7g31/6g26/efffffeg14/efff7g321/eg25/3ffffbg23/ag18/3g16/eg30/"]

/-- Packed bitset 55 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask55 : Nat := sunMask% [
  "fffffff7g17/7g17/ebg34/7eg11/bfffffefffffffeffeffeg27/bfeg15/7fffff6g46/7g77/bbffaffff",
  "ffff2ffaff7g21/bbfffaf7g17/3fffbg19/bg34/bffffbfffffffbbg17/efffffeffeg25/bg17/bg30/eg",
  "14/eg25/eefffffbffbffffffff2ffaff7fffff7g71/7fffff7ffffffffeg32/bg47/bg22/bfffff7g17/b",
  "bg28/bbg173/efffff6fff777g21/7g17/77g38/eefeg18/eg207/3g47/3g48/eg18/eg22/ebg53/afffff",
  "fffeg20/bg11/bg23/7fff777g39/7g25/bffb7f7g41/bffffeg71/eg17/bffff3g12/efffeg13/ag11/af",
  "ffffbg41/bg29/bg17/bfffffbg41/bfffffbbg11/bg28/bfffff7g28/77g46/bfbg10/bg191/effff77g1",
  "6/7g12/7g89/7g23/7g27/eg80/6ffefffffeg53/eg35/eg16/efffffffffefeeg151/7ffffff7fffff7ff",
  "ff77g22/7g48/7g47/bffag14/6ffe7f7g20/bg28/ef7f7g11/bfffff6fffffffeefffffeg12/bfffebfff",
  "fffffbffffefffef77fffff6ffefffffef77g16/efffef7g17/7g11/77g46/eg17/ag15/ag25/efffeg43/",
  "bg35/ag22/77g12/eg59/eg10/bbg196/efffef77fffffeg52/7g12/7g16/efffffffffefffffeg13/eeg3",
  "04/afffbf7g40/37g21/bfefffeg13/bfffb3bg15/eg13/eg16/"]

/-- Packed bitset 56 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask56 : Nat := sunMask% [
  "fffffff6g35/eg35/7g26/6ffeffeg43/bfffffffff7g24/eg29/ag35/eg35/affffffbffffaffffffbg17",
  "/bffffag23/bg24/bg34/bffffffbg22/effffffbg17/bg106/bg11/eg59/bg29/eg30/bg78/bg23/bg194",
  "/7g17/7f77g26/7g13/77ff7g35/eefeg220/bfffff3fff7g23/7g19/3g71/bffffbg17/ag25/efffeg29/",
  "eg30/bg29/77g40/7g101/bbg44/7g25/bg12/eg28/bag33/bg13/afffffbfffbg19/bff7g20/ag41/bfff",
  "fffff7ffeg14/7fbbg23/7g17/7ff7ffag23/eg14/eg26/ag16/bg11/bg113/bg34/bg18/3bff7bg12/7ff",
  "ffbffff7g61/bbg154/7g10/eg52/7ffffffeg52/eg11/eeg148/7fffff7g59/7g85/bfffffffff7g47/7f",
  "ffff6g29/6g23/eg12/effff7af7ffffbffffafffffff7fffbg19/7ff7g14/7ff7ffffffff7g47/effefff",
  "ffffbg22/efffffffbfffbg13/eg22/7g30/bg29/ag23/6fffffffffbffffff7g267/7e7g17/7g23/7fff7",
  "g13/7fff7g367/76ff7g32/efffe3g24/2fffeg18/3g30/eg11/bffff"]

/-- Packed bitset 57 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask57 : Nat := sunMask% [
  "ffffffffeg15/77g14/effaefeg32/7eg15/7fefffffffefbeffeg29/eg21/7f7eg16/7ffffffeg19/bfff",
  "bfbfffbg30/bffffag17/bfffffffbfffff3fffaffffffbf6ffaff7g15/bfffffbfeffaf77g16/3fffbg24",
  "/bg11/bffffbg13/bfffbfffffffbg18/effffffffeg12/bfffefbbfffffbg17/bg30/eg41/effffffffbf",
  "fffffbf6ffbff7fff7f7g53/eg17/7fffff7fffbffffbg31/7g71/bg23/bg29/bg161/6ff7fffffffffeff",
  "fff7f7f777g22/77f7g14/7g38/eefeg18/eg201/bfffff3fff7g43/3g48/effffffeg14/eg12/bffffffe",
  "effag50/effffffffeg48/7f7fffff7f7f777fffffffff3fff7g176/ag35/efffeg25/affffffff7g38/ag",
  "29/bg23/ag41/bfffffbff7bffffff3g36/7g23/bg39/bg25/bg184/7g11/7fff7g140/7g27/eg72/7fef6",
  "f7f6ffefffffeg16/6g36/eg52/efffffffffefeg149/7fffff7fff7fffff7fffff7g13/7g57/7g55/6fff",
  "ffffff7f7eff7fffffffff7fffeffffffbg28/eg21/6fffffff6g23/ebffffffffeffefeff7ef77f7fff6f",
  "fefffffef77g13/6ffffffff77f7g26/7g18/eg28/effeg14/ag15/eg25/eg53/bg29/ag17/bffff77efff",
  "7g23/bg36/bffffffeg27/bg183/7effffff7fefffffffff7g11/7fff7fffffff7fff7g27/eg17/efffff7",
  "g23/eg309/76g15/eg24/37fffbg13/3fffbfefffeg18/3g30/eg16/"]

/-- Packed bitset 58 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask58 : Nat := sunMask% [
  "g144/9fff5bffffff9ffffbg10/dg18/e9fff5bg12/dfffdfffffff9fffdg19/dfffffdfffdeg16/dg13/b",
  "ffffbffffff9ffff8ffffffbg22/adg17/dg29/bffffaffffffdffffeg37/effeffffffeffffffbffffffe",
  "g10/bffffffbg23/efffffbffffffff7g12/eg42/9ffff9ffffffdffffcg29/eg24/3g16/dg11/bfffffed",
  "g35/9fffffdeffffbg18/eg11/efffebg22/ebg16/dg12/dg202/efffffffeffff76g16/77ff7g14/effee",
  "fffffff7ff7g23/eefeg39/9fffffdg35/bfffffbg77/dg25/efffcg12/5g11/bbffff3fff7g19/7fff7ff",
  "fff7ffffffdffffff3bg33/bg12/dfffffdg23/deg15/edfffddg19/effffffffdffffffdfffffffefffff",
  "fffdcg22/dg26/7fffdg13/7g17/3g20/dbg16/dg55/bffffff7g16/bafffff6g16/bg21/eeffffffbbfff",
  "fffff7fffffffbg12/effeg35/dg44/3g23/6ff6ffbg17/ag29/effcg13/7fff7ffeffeff6g10/bbffff76",
  "g10/bafffff7g38/5ffffffffeffff7fffffffffcg14/bg16/7fff7bffffffbg11/bfffff7g17/bg57/7g2",
  "4/bg160/5dg11/cg31/7ffddg76/ddg12/7fffff7g10/eg12/7g39/eg17/7fffffff7ffffeg10/eg17/eg1",
  "61/7fffffffdg11/dfffdg23/7g17/dg11/dfffffdg41/dg161/7bf6fffffffffafffffff6fffbg40/eeff",
  "ff6ff7ff7fffff7g12/eg25/effeg13/7ffffdg19/bfffb5g12/bfffbg19/bfffbfffffffbg17/bfffbfff",
  "fffdg42/7g16/3ffff97g18/bffd9g16/df7fff7fbbg81/cffffffdfffdddg12/eg22/dfffcefeffffdfff",
  "eg14/efffeffffccdeg34/7fff7f7g17/5ffffd7g17/5fff7g18/eg10/7ffffffdg11/effffffdg42/7fff",
  "ffffffdffffff72g17/ag45/dffffff7afffafffffcg23/9g162/7effeg13/76g17/efffe3g23/36g14/5f",
  "ffffff3g30/eg16/"]

/-- Packed bitset 59 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask59 : Nat := sunMask% [
  "g144/bffffbffffffbg34/ebffffbg59/eg30/bffffbffffffbffffaffffffbg22/ag48/bg64/eg126/bg7",
  "1/bg78/eg23/eg11/eg261/eg34/7g53/eeg210/7g17/3fff7g23/7g19/3g78/eg41/eg23/eg77/7g112/b",
  "ffffff7g23/6g16/bg29/bbg16/bg96/3g23/6ff6ffbg17/ag29/effeg20/eg16/bbg16/bafffff7g52/7f",
  "ffffffffeg31/7g11/bg11/bfffff7g17/bg82/bg300/7g16/eg12/7g261/7g47/7g239/7g12/afffffffe",
  "fffbg97/effeg13/7g24/bfffb7g12/bfffbg23/bfffffffbg17/bfffbg49/7g16/3ffffbg19/bfffbg24/",
  "bbg208/7fff7g19/7fffff7g17/7fff7g403/7g23/3g23/bg23/3g47/"]

/-- Packed bitset 60 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask60 : Nat := sunMask% [
  "g191/effff7bg59/eg30/bffffbffffffbffffaffffffbg22/ag48/bffffeg11/eg47/effffffbg76/eg42",
  "/bffffbg11/eg83/bfffffeg36/bffffffeffffbg18/eg11/efffebg264/effff77g20/7g26/7g26/eefeg",
  "195/eg12/7g11/bfffff3fff7g23/7g19/3g34/bg43/eg15/eg25/eg23/efffffffffeg67/7g17/bg21/bg",
  "72/bg30/6g16/bg47/bg12/eg83/bg23/eff6g20/ag29/effeg13/7fff7ffeg16/bbg23/7g47/effff7fff",
  "ffffffeg31/7fff7g19/bfffff7g100/bg160/7g12/eg31/7g94/7g16/eg12/7g261/7g47/7g239/7bf6ff",
  "fffffffafffffff6g53/7g21/eg25/effeg13/7g24/bfffb7g12/bfffbg23/bg25/bfffbg49/7g16/3ffff",
  "b7g257/7fff7g19/7fffff7g17/7fff7g48/eg49/7g16/72g17/eg52/7bfffffffffeg23/bg203/e3g47/3",
  "g47/"]

/-- Packed bitset 61 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask61 : Nat := sunMask% [
  "g149/bg22/dg18/efffffbg16/dg11/dg29/deg42/bffffaffffffbg22/eg65/eg47/eg126/dg107/dg35/",
  "9g30/eg11/efffebg40/dg12/dg237/7g53/eeg197/cg12/5g17/3fff7g36/dffffff3bg33/bg43/eg50/d",
  "ffffffdfffffffeffffffffddg67/7g112/bffffff7g23/6g16/bg39/7g59/dg122/eg16/7fff7ffefffff",
  "6g10/bfffff76g11/efffff7g38/5g13/7fffffffffcg14/bg16/7fff7g19/bfffff7g100/bg160/dg12/c",
  "g31/7ffddg77/dg12/7g29/7g65/7g195/7g23/dg23/7g17/dg11/dfffffdg216/ag109/eg16/7g29/5g36",
  "/bfffbg25/bfffbg49/7g16/3ffff9g19/bfff9g234/7fff7g24/d7g17/dg40/dg71/dffffff7g18/eg45/",
  "dffffff7bfffffffffcg23/bg204/3g23/bg15/7fffffff3g47/"]

/-- Packed bitset 62 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask62 : Nat := sunMask% [
  "g148/5bg22/dg18/effff5bg28/dg29/deg30/bffffbffffffbffff8ffffffbg22/eg53/bg11/eg40/efff",
  "fffeffffffbg119/dffffdg11/dg71/dg18/dg35/9g30/eg11/efffebg53/dg215/76g17/7ff7g26/7ff7g",
  "23/eefeg39/9fffffdg119/dg29/cg12/5g17/3fff7g29/7ffffffdffffff3g78/eg20/ddg35/dfffffffe",
  "g59/7g17/7g56/dg55/bg23/bffffff6g16/bg39/7g59/dg44/bg77/eg16/7fff7fffffeff6g10/bffffff",
  "eg11/efffff7g47/effff7fffffffffcg31/7fff7g19/bfffff7g75/7g24/bg160/5g12/cg31/7ffdg78/d",
  "g12/7g29/7g65/7g195/7g23/dg23/7g29/dg210/bg11/ag109/eg16/7ffffdg23/b5g36/bfffbg29/bg49",
  "/7g16/3ffff97g257/7fff7g19/5ffffd7g17/dg33/7ffffffdg61/7fffffffffdffffff7g18/eg52/7bff",
  "fbfffffcg23/bg163/effeg32/efffe3g24/7g14/5fffffff3g30/eg16/"]

/-- Packed bitset 63 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask63 : Nat := sunMask% [
  "g166/beffffffff7f7fffff3ffffffeff7f7bffffffff7f3bffefbffffffag32/effag17/bg10/bee3fffa",
  "ffffffaf6ffabf7fffaf6ffff77fffbfffffbfeffaf37g16/36ffag24/abfffeffffffbfeffag13/bfffbf",
  "fffffbbg11/eefeeffefffaffffebfffbbeeffffbfffbfbbffbbbbg14/bbfaefaffefffeg18/efeffeg36/",
  "afefaffffffbffffffaffffbff7f3f6f6fbfef7f7fffffffeg33/abefefeg15/7ffbffffffafefbg17/eff",
  "fffffbfffbfeffffffeffffbg17/eeg10/effffebg48/bfffeeg35/abfffeg10/7g53/7g41/7g37/777f7f",
  "fffffffeefffff7f7effffff766g10/eefeff77f7g11/7fffffefffffffffeg23/7feefeeg17/eg14/efff",
  "ffafffffeg20/6g11/effeff7ffbg11/bff6ffefffffbffeg23/7fffffeg17/effbffffffffeffeg13/eff",
  "fefffffeffffbf6fff7fafffffbfffbf3fff7g43/2efffeg40/beefffffffefffffffffaffffebfffbbeef",
  "fffbfffbfffeffabffffbg11/bfffffffefffag19/eefffeffffeg30/bfffbg13/777fffbf7f3fbfffbff7",
  "ff7fbfffbffffffff3ff7ffffffff77f7ff3fffbg59/bffffffbbffff6bg22/afffff66ff7f6g11/33ff7g",
  "11/bfffffaeffffffeg17/3g11/eeffaeg24/aaffefffff7g23/bfffff7fffff7ffafffffbg17/effaffff",
  "fbg50/effeffffffffbffbf737f3bfeefee26effabf7f3fafefbbeeeg10/effeef3fffbfffffff77fffff7",
  "ffffefffaeg17/6eeffeef7ffeffefaag24/aaffae7f7f3fff7fff7g11/bf7fbf7f7fffffff3fffffffff7",
  "g11/7f7g39/7f7fbfffbg25/bfffffff7fffffffff7f7fffffff7g11/7f7fff7g11/7fffffffff7f7g31/7",
  "f7g46/7ff7fff6f7ee77ffeff7ffeg25/77g16/76ffffffffeg66/7fffff7fef6e7f6ffefffffeffffff7f",
  "6fffffff6g21/7f7fff6feffffffeg32/efeg17/efffffffffefeeg148/7fff7f7fff7fffff7f7fff7g13/",
  "7g11/7fffffffff7f7g81/7fbffeff6faeffffff7f7fef7fffeeffff6fffefffffbg15/7ffffeffeffeg23",
  "/e7fffefff6g23/effffffffeffbfff7fbaf66feefeeffabfffbeff7ffff66fffffffaffffffff77g14/bf",
  "f7feeffffeff7g16/bfeffaffffffffefag14/effebffffffbfffff7b7ffbffffff7f7fffff7fffff7ffb7",
  "f7fff7ffffffbfffbg17/bfbfffbg24/7bfffbg11/bg13/bfffbg13/3ff3bf77fff77fffbff7fffbf7fbb7",
  "fff7f3fff3g20/77g13/bg27/7f7fbfffbbg174/7fff7f7fff7f7g11/7fffffff7f7f7fff7fffffff7f7f7",
  "g15/7g35/7f7g44/7g16/7g11/6fffffeeg17/7fffff7g28/7bfffbfffffeeefffag17/bg156/63ffff7ef",
  "ffeffffffaffffeg19/afffa37fffbg11/bfffffffefffag18/2ffffag25/eg11/bffff"]

/-- Packed bitset 64 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask64 : Nat := sunMask% [
  "g167/eg23/effff7bg59/eg35/bffffffbffffag29/ag23/bg41/eg17/bg19/effeg12/ebg24/bg17/bg81",
  "/bg150/bg35/bg48/bg212/7eg28/7g53/eefeg39/bg47/bg103/eg28/bfffff3fff7g43/3g70/ebffffbg",
  "17/ag59/eg49/7ffffffff7g26/3ff7g14/3fffbg96/bg23/bg47/bg12/efffeg73/afffffbg77/effeg17",
  "/7ffffffff7ffffffff7fbg24/7g118/bg141/7g29/7g43/7g51/7ffffffff7fffefffffeg25/7g17/7g82",
  "/7fff6ffffffefffffeg268/7fffff7g41/7g101/efbfffffffff7g83/6g23/eg18/bfefffffffffafffff",
  "eg103/effeg42/bg13/bfffbg19/bfffbg25/bg29/bg23/7g16/bffffbg262/7f7g17/7g126/7g16/7g18/",
  "eg52/7bfffffffffeg23/bg162/7eg15/eg19/efffe3g24/eg22/3g30/eg16/"]

/-- Packed bitset 65 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask65 : Nat := sunMask% [
  "g184/7g104/3g10/af7fffbg17/bg12/b7g16/3g28/eg13/eg16/bg11/bg11/eefefffffffbg17/bg11/bb",
  "g17/bg30/eg41/eg15/afffffffff7f6f6g53/efeg15/7fffffffffafeg45/bg35/bg48/bg41/bg149/7ff",
  "7ffffffffeffffffff7g26/77f7g53/effeeg17/eg83/7g11/eg47/eg11/eg51/3fff7g43/3g55/effffff",
  "fffag17/bg61/efffeg53/777fffbfff7g13/bg12/3ff7g86/bg113/effeg26/bffefffff7g35/7fffffff",
  "fbg77/effeffffffffbfffffbff7fffffff37ffffbg30/7g89/bg160/7g23/7g15/7g43/7g59/e7g35/7g1",
  "7/7g84/ef6f7f7g25/6g27/7g41/eg19/efffffffffefeg149/7fffff7fff7g25/7g113/6g11/7fef7ffff",
  "fffff6fffeg57/7fffefff6g23/eg31/bg126/bg125/bg17/bff7ff7ffff77g22/bg71/bg183/7fffffff7",
  "g11/7g11/7fff7g65/7g61/7g11/6g30/7g28/7bg10/eeg179/bffff7eg10/ag29/37g23/eg22/3g30/eg1",
  "1/bffff"]

/-- Packed bitset 66 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask66 : Nat := sunMask% [
  "g196/7bg10/7bg47/eg35/bffffffbffffaffffffbg11/bg10/eg23/ag29/eg11/eg17/bg19/effeefffff",
  "fbfffffbffffbfeffffbg12/bg17/ag33/eg47/bg16/7g78/bg54/bg18/eg15/ebg159/7g41/7g59/7ffff",
  "fff76g17/7ff7g11/7g41/effeg45/eg53/bfffffeg59/bg25/efffeg12/7fffffbg11/3fff7g43/3g65/b",
  "fffffbffffbfeffffbg16/bg11/bg31/eg58/77ffffffff7ffffffff7g17/7ff7ffffffff7ff7g110/6g39",
  "/eg121/bg17/eg59/eg16/7fff7fffffee76fffebfff7fbffffffeg11/effeef7g11/7g35/efffefffffef",
  "fffeeg34/7g19/bg81/7g185/7ffffffef7fffeg31/7g17/7g76/7fffffffff6e7g17/7fffffffffeg71/e",
  "g179/7fffff7g143/eg11/7g17/eg108/bg12/bg46/bg65/bg12/7g11/7g16/b7g34/bfbfffbg29/bg49/7",
  "ffff7g11/bffffb7fffffbg24/7g226/7fff7f7fffff7g11/7g126/7g16/7g18/eg17/7g34/7bfffbfffff",
  "efffffeg17/bg156/7fffff7efffeffffffbg24/efffe3g47/3ffffeg25/eg16/"]

/-- Packed bitset 67 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask67 : Nat := sunMask% [
  "g166/bg17/3g11/7g11/3g91/afffffbg17/bg59/eg54/effefffffffbg17/bfffbfffffffbbg17/ag88/a",
  "fffffffff3f7g51/bfffffeg25/ag47/bg35/bg48/bg212/7g26/7ff7g11/7g41/eg194/eg34/3fff7g43/",
  "2eg64/bg17/bfffbg115/77ffffffff7g26/7ff7g140/3ff7g11/bg44/effeg35/7g35/7ffffffffbg26/b",
  "g50/eg17/7ff7fffffff77ffffbfff3g26/7g11/7g50/bg35/bg35/bg71/bg43/7g23/7g15/7g11/7g31/7",
  "g51/7ffffffff7g35/7g17/7g86/ef7g27/eg71/eg179/7fffff7g11/7g17/7g110/eff6g11/7g13/6fffe",
  "g26/eg29/effffeg59/bg126/bg65/bg83/7ffff77g22/bfff3g20/7g14/bg29/7fffffbg179/7fffffff7",
  "g11/7g11/7fff7g65/7g73/6g24/7g34/7bg10/eg180/3fffffeg10/bg29/37g46/3g30/eg16/"]

/-- Packed bitset 68 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask68 : Nat := sunMask% [
  "f6667f6f666fffffffff667f6f66effe66ef66666f66666fffffffff676ff66e6f6f666fffffff6666ef66",
  "6e6fffffff6e6f7fef666f66666g14/6666fffffff6666effbaabfe6f66fa2267faf223fffeeefa222afa2",
  "2b2fa6f22fa2262ff3226fa22a2fe22e2ffaafafeffbefffffffee6f6ffaaf2fafaaefaaafag15/222ffff",
  "fffe2f2eff32f3ff76f6f232f7fbf3f3f6fff6f232fff232f2f332f2f676f6ff32f2fabafaf23ff2ffbafa",
  "f732fefebafff232f2fabafafefff6f232f6g14/3af2fffffff633faffaeafffeeeeffaefffbfeafffffee",
  "ffeeeefbaeaafbbeaafbaeffffbeaafbaeeafbaeeaffeefffffeaefbbeaeffafeafbaefafffffffbaeg17/",
  "eaaffffffffaeaaff222bffffffff322ffff223fff666ff222aff2622ff2222ffffffffbeaaffb3b3ff236",
  "2ffeafaff222eff22f6ffffffffe2f2fff226ff2266g26/266aff3f3ff777fff3333ffff33ffffffff3333",
  "ffffffff3733ff3337fff333ff333bff333ffffbffff7333g10/33ff3bbfffff33ff3737g15/3b3fffffff",
  "f7333fff2273f66e76f23237faf2f7f6f676ff223afe6676fffffff22af2fff676f22fb2f22272fffafaf6",
  "22fff22236f2223af6a2f2fff23eff2673g15/333fffffff7333bff2223f7666ffbaaaffbf227f7f66ff32",
  "22ag13/32662ffff22f32aa2f32262ffbbfbffaaaef32636f32223fffffffffaaef32272g15/222fffffff",
  "ff22effe22bf6e667faeaaffaf323f6fe6ff2e23bf2f623f2ef23f2e2e3fff223f3e2ebfae263ffeafffee",
  "aaff2e227f2e2fffffff3fafabff3f373g14/e263fffffff6e22bffff33fffffff3ff37fffffff7ff77f7f",
  "fbbffffbff3ff37f3ff73ffff73f3ffb3f3ff77fffffbf7ff7ff7ff77f3ff33f3fff3ffff37g22/7g15/aa",
  "abfeeeeffbbfbffafabbfeffeefaaaaafaaafafeaaaafaaeeafffaaafeefeeffffffffaafafeaaaeffaaef",
  "faaaaaffaafafafaaefffaeag14/bbfbfffffffffbbbff2223f77f66f76677fbf223f7f766f3632af33333",
  "f36222f72a62fff333fbaaaaf3fa62ffaafafffffff3222fff222af3e2f2fbf226ff6ff6g14/23f2ffffff",
  "f7222aff6e67feeeeff62af7fafaf3fefe6ff33f7fffaa62f6fe66f66e66ffbbeafaaaeaf2fa62ffaafaf6",
  "aa6efaaaeef22b62f2aaf2fafa76f26e62g14/2a6ffffffff62a6eff2377ff66f6ff2237fef233f6f676f6",
  "323af62233f62232f62a7ffff23ff623b2feaafaffbbfbfffffff622f6ffbbbbf6aff2fef236f66ff6g14/",
  "a2b2fffffff6323aff3333fffffff333f7fbf333f7f777fbbbbbfffffff33333f37773ff7777fb33b3f3f3",
  "73ffbbfbf7333ff33337fb3333fffffffbf337f3bf73g14/3b33ffffffff3f3bffaaabfeeeeefaaaaffafa",
  "fbfefeeffaaaaafaaaaafeaaafffaaeaffffffffeeeffaaafeffaafaffbbbffeaaaefaaaaafbfafafafaae",
  "feaaeag14/aefafffffffefafefffff7f66f66f66f77feff67feffeef66feef66f6ef66ffff66f7fff7f6e",
  "f76fe6f66fe6ffeffef66f6ef6fff6f66feff6fff6feffeef66f66g25/76f6effe2f3feeefef223f7fef6f",
  "ffffffffb33fbf222f2f222f2f223f2ff32f2fffffff223f2fffafaf62ffff222f6f222f2f3b3f3fafaf6f",
  "222f2g14/abfafffffff622faff2a73f66676f22237faff33f6f676f6667ef22232f32632faabfaff32fff",
  "373b3fe6676ffaafff7223ef22236f2f632f2a2f2fff2fef222f2g14/2a36ffffffffa23aff2223f66666f",
  "22a2ffafa23fff666f222aaf62222fffffff22272ff3222f222a2f262e2fffffff6222ef22f26f2f2fff2b",
  "6f2faf266f22262g14/622ffffffff6322aff2227f666f6f2a2a7faf22ff6f666f6666ef22222f62222ff2",
  "26aff3f23f337f3f22a62fffffffeafaef232aff222f2f2aff2fafaaeg20/aaaafffffff7222affefabf66",
  "fe6fffffffaf2e3f6f6e7f667eff262a2f363a2faeaeafff2f2ff62b2f262e6ffeafaf773bff262a6f262a",
  "2f3e6f2faf2a6f2fbe2g15/3a2ffffffff62aaff2223ff6667fa3227fbf223fef667fa2f2bff2623fb223b",
  "faf263ff3223fa2fa3faf263ffeefffe236ffe32fffffffffaa2f3fef22ffea263g14/2223fffffffe222b",
  "ffaf3fffff77faaf37fafff3feff77fabf3bfeeffffeef77faaffbffbf33faafbbfbaf73ffaffbfeaf3ffe",
  "ff37faaf3ffebffbfaff37fabf73g14/ef33ffffffffbf3bff3223f67666f23f27fbfbbffff777f2f23efa",
  "3222f73f33ffffffff322ffa32a2f232f2ffbafafebaaef23226f63222f6f6f6faf226f2ba62g14/3333ff",
  "fffffe76fefffffff76f6ff66667fefe67fffffff66f6ef6e667f66666f66666ff7677f66ee6f6ffefffee",
  "fff6666ef6ee66ff6666f6e6f6fff777f7f777g25/6666eff6fe3f6666ef2e667fef6fff6f666fa6f6af3f",
  "672ff6772f26662ff766fff66e2f26662ffeefaf7e66ef2f666f66666f2e6f2faf666f2e6eag14/6662fff",
  "ffff66f6aff2a2ff66e6ff2aa2ffbfb3ff6fe6ff6fe7ff22e2ff66e6ffaaaefffba3ff22aaff22affffbbf",
  "ff73ffff22a6ff22afff2aafffafe2ff22a6g15/aaaffffffff62a3fffbfbfffffffff2a6ffff32ffff66f",
  "ff222fffa26fff66ffff226fff322fff22afff6a6fffaaffff333fff222fff333fffa2fffff23fff33eg15",
  "/222fffffffff622fffa62ff6666ff2262ffaf62ffffffff6666ffffffff2262ff226ffff766ff6febff22",
  "6ffffeffff737bff2a72ffaaeaff2a6fffffffff2267g15/262g14/"]

/-- Packed bitset 69 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask69 : Nat := sunMask% [
  "f6667f6f666fffffffef667f6f666ff666ef66666f66666ffffffff7666ff66e6f6f666fffffff6666ef66",
  "666fffffff6e6f7fef666f66666g14/6666fffffff6666effaaabfe6f66fa2227faf223fffeeefa222afa2",
  "222fa2f22fa2262ff3222fa22a2fa2262ffaafafeff2efffffffe66f6ffa2f2fafaaefaaaeag15/222ffff",
  "fffe2f2aff32f3ff76f6f232f7fbf3f3f6fff6f232fff232f2f232f2f676f6ff32f2fabafaf23ff2ffbafa",
  "f632fefabafff232f2fabafafefff6f232f2g14/32f2fffffff632faffaeafffeeeeffaefffbfeafffffee",
  "ffeeeefbaeaafbaeaafbaeefffbeaafbaeaafbaeeaffeefffffeaefbaeaefbaeaafbaefafffffffbaeeg16",
  "/eaaffffffffaeaaff2223ffffffff2227fff223fff666ff222aff2222ff2222ffffffffbaaaff33b3ff22",
  "62ffaafaff222eff22f6ffffffffa2f2fff226ff2262g26/222aff3f3ff777fff3333ffbf33ffffffff333",
  "3ffffffff3333ff3337fff333ff333bff3337fffbbfff7333g10/33ff3b3fffff33ff3337g15/333ffffff",
  "ff7333fff2233f66676f22237faf2f3f6f676ff223af66676fffffff222f2fff676f22fb2f22272fffafaf",
  "622fff22236f22232f2a2f2fff236ff2273g15/333fffffff7333bff2223f7666ffbaaaffbf223f7f66ff3",
  "222ag13/32262ffff22f322a2f32262ffbbfbffaaaef32226f32223fffffffffaaef32262g15/222ffffff",
  "f7f22affe223f6e667faeaaffaf223f6f66ff2e22bf2e223f2ef23f2e263fff223f2e2a3f2e263ffeafbfe",
  "eaaff2e227f2e2fffffff3fafaaff3f373g14/e223fffffff6e22bffff33fffffff3ff37fffffff7ff77f3",
  "ff3bffffbbf3ff33f3ff73ffff33f3ffb3f3ff73fffffbf7ff7ff7ff77f3ff33f3fff3fbff37g22/7g15/a",
  "aabfeeeeffbbfbffafaabfefeeefaaaaafaaafafaaaaafaaaeafffaaafeeeeeffffffffaafafeaaaeffaaa",
  "ffaaaaaffaafafafaaefffaeag14/bbbbfffffffffbbbff2223f76f66f76667fbf223f7f666f3222af3333",
  "3f32222f32262fff333fbaaaaf3f262ffaafafffffff3222fff2222f3a2f2fbf226ff6ff6g14/22f2fffff",
  "ff7222aff6e67feeeeff22af7fafaf3f6fe6ff33f7bff2a62f6fe66f66e66ffbaeafaaaeaf2fa62ffaafaf",
  "62a6efaaaeef22a62f2aaf2fafa66f22a62g14/2a6ffffffff62a6aff2233ff6676ff2237fef233f6f676f",
  "6223af62232f62232f6227ffff23ff622b2feaafaffbbfbfffffff622f6ffbbbbf6aff2fef236f66ff6g14",
  "/2232fffffff6223aff3333fffffff333f7fbf333f7f777fbbbbbfffffff33333f33373ff7777f333b3f3f",
  "373ffbbfbf7333ff33337f33333fffffffbf337f33f73g14/3333fffffff73f3bffaaabfeeeeefaaaaffaf",
  "afbfefeeefaaaaafaaaaafaaaafffaaeaffffffffeeeefaaafaffaafaffbbbffaaaaefaaaaafafafafafaa",
  "efaaaeag14/aafafffffffeaafafffff7f66f66f66f67feff67feffeef66f6ef66f66f66ffff66f6fff7f6",
  "6f66fe6f66f66ffeffef66f6ef6fff6f66f6ff6fff6feffeef66f66g25/66f6eff22f3feeefef222f7fef6",
  "fffffffff333fbf222f2f222f2f222f2ff32f2fffffff222f2fffafaf62ffff222f6f222f2f3b3f3faf2f6",
  "f222f2g14/aafafffffff622faff2233f66676f22237faff33f6f676f6667ef22232f22232faaafaff32ff",
  "f333b3f66676ffaafff6223ef22236f2f232f2a2f2fff2f6f22272g14/2232ffffffff223aff2223f66666",
  "f22227faf223fff666f2222af22222fffffff22262ff3222f222a2f22262fffffff6222ef22f26f2f2fff2",
  "a2f2faf226f22262g14/222ffffffff6222aff2223f666f6f22227faf22ff6f666f6666ef22222f22222ff",
  "2262ff3f22f333b3f22262fffffffeafaef2222ff222f2f2aff2fafaaeg20/aaaafffffff6222affefabf6",
  "6fe6fffffffaf2a3f6f6e6f666eff262a2f262a2faeaeafff2f2ff62a2f262e2ffeafaf773bff262a6f262",
  "a2f2e2f2faf2a6f2f2e2g15/2a2ffffffff62aaff2223ff6667fa2227faf223fef667fa2f2bff2223fa222",
  "3faf263ff3223fa2fa3faf263ffeefffe222ffa22fffffffffaa2f3faf227fa2263g14/2223fffffffe222",
  "bffaf3fffff77faaf37fafff3feff77faaf3bfeeffffeef77faaffbffbf33faafb3faaf73ffaffbfeaf3ff",
  "aff37faaf3ffaaffbfaff37faaf73g14/af33ffffffffbf3bff3223f67666f23f27fbfbbff7f777f2f22af",
  "23222f33f33ffffffff322ff232a2f232f2ffbafafebaaef23226f23222f6f6f6faf226f23262g14/3333f",
  "ffffff676fefffffff66f6ff66667fef667fffffff66f6ef66666f66666f66666ff7666f666e6f6ff66ffe",
  "efff6666ef66666ff6666f6e6f6fff777f7f777g25/6666eff6f63f66666f26667fef6f7f6f666f26f6af2",
  "f662ff6662f26662ff766fff66e2f26662ffeefaf6666ef2f666f66666f2e6f2faf666f26662g14/6662ff",
  "fffff66f6aff2a2ff66e6ff22a2ffbfb3ff6fe6ff6fe6ff22a2ff66e6ffaaaefff3a2ff22aaff22affffaa",
  "fff73ffff22a2ff22afff2aafffafa2ff22a6g15/aaaffffffff62a2fffbfbfffffffff222ffff22ffff66",
  "fff222fff222fff66ffff226fff322fff22afff226fffaaffff333fff222fff333fffa2fffff22fff226g1",
  "5/222fffffffff222fff262ff6666ff2262ffaf62ffffffff6666ffffffff2262ff226ffff766ff2f6aff2",
  "266fffeefff7373ff2262ffaaeaff2a6fffffffff2266g15/262g14/"]

/-- Packed bitset 70 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask70 : Nat := sunMask% [
  "ffffffff7g11/7fff7f7ffffe7fef76ff6g20/77f7g14/66g15/7f6f7fff6f6f767f6g27/efeffffffff7f",
  "f7fb32fffff2fbfffffffb32faff7ff3g20/76f6g17/efffffffffef6ffbafffffefeg21/efeffffffffbf",
  "feff32f7fffffffb33fffbf3fffffff7f333ffffbffefffffff7f6g28/76fefffffff33af6fbfafefffff6",
  "f3f3f7g14/befefffffffffbfeffaeg11/efffbfeg10/effeffbffafffffffbbeg10/effeg26/effffbeef",
  "effffffffeg29/aefafff3fbfffffffff2fffff3fbfffffffff2fafffff2g57/2f7fff6f6fffbf7g27/efe",
  "ff7fffff7fffff33fffff7g10/33g16/b3g10/77g10/bfffff77g11/bffffbbfffff7ffff73g16/bg161/6",
  "6f7ffffffffeefffff6fff7f7fff776feg13/776f6fffffff7feg16/eg11/7ff7fffffffffefef767g17/e",
  "fefffffffffefeffe2fff7f7fffbeafffbfffff7fffff3f2g15/3f2g10/eg11/eaffffeeg27/7f7g28/eaf",
  "ffffff3fffffffbg11/7fff7f7fffbg13/3fff3fffffff7fff7g25/3fff3f3fff7fffff7g38/aaffffffff",
  "fbbffffbfafbfffffffbabfaffbffbg23/effffffffbffbg13/bbafafffafefffefeg33/bfbffffffff7ff",
  "7f777fffbf3fbf7f7ffff73fbf73ff3fffffff73ff3g20/bbfbg14/3ffff7f7f7g11/7g27/bfbfffef7g25",
  "/73fffffeg10/77ef7ffffffffeeg11/afbffeefffffffff73ff3f3bbfffffffff36ff7g14/aeg10/abfff",
  "ffff7g23/7ffbffefffff7g23/6ffffffffbffbg14/bffbffbff6g26/bffeffffffffbfffffb3f3fffffff",
  "333fffbf7fff7f7f7g19/b77g10/77g10/bbfbff77fffffffffb3bf7fffffffff7fff3fff3g26/bffbg149",
  "/7f77ff7g19/77ffff77g10/77g10/77ff7g14/7g10/77ffffffff7g47/3fffffffb3g16/b3ffbffbffeff",
  "fffffb3ff2g23/ag14/3ff2fbbff7g44/3bf3f77ff7fbbafffbfffbfffffff777feff7ff6fffffffbbbfaf",
  "ffffff777f7ffffffffbag15/bfefafffffffff6fef373f2g14/befeffffffffbafaff26fff7f7g17/7fff",
  "32fffff3g10/376g10/76g16/66fffffffffbfefff3f7fffff6fff3f7g16/eeg10/beffffbff7fffff7f3b",
  "3fffbf3fff7fff7f7f7ffffbffbfffffffff3fbfffffff7f7f7g25/3bbf3ffbg29/bg11/bbfbffeffbff7f",
  "f7fffffffff6fff7f7fff767fff76ffefffffffbfbfbffffffffeefeffffffffeafaff77fffffffff3faf2",
  "ffe6f6fffef6f3fbf3g17/efffffffffafbffe6f7ff77f7ff76g11/7f7ff6fffff6ff7fffffffff6f7ffff",
  "ffff6ff7g14/77g17/efffffeffffe7f7g14/eg11/eeffffag11/ag23/eg11/bg11/eg29/afffffbg29/eg",
  "17/baf3f77ffff73ffffbfbfffffff7f3fafeff7ff3g20/7ef6ffffffffbafafffefffffffff73bf2f7fef",
  "efffef6f3fbf3g176/6ff7f777fff7eefffffffff7fff7ff7ffff7fff7fffffff77ff6ffffffff66f6ffff",
  "ffffeffeffe7g15/7eff6fff6f6fffffeg14/eefeffffffffeffeffaag10/aafffbfbg16/ag10/bbg11/ee",
  "g27/baag11/efffbfbg16/aeg16/bg18/3fffff7ffffb3ffffbg11/bbg22/bbfffff7g10/bbffffb3fffff",
  "7fffff3g16/bg12/bffffa6fff777ffff37fffbfefffffffff766g15/37g10/7feg10/eg16/baefff3b7g1",
  "0/67g16/eeg15/"]

/-- Packed bitset 71 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask71 : Nat := sunMask% [
  "g24/7g54/7eg15/7fefffffffff77ff6g43/bf2fffff7g71/eg52/bbfffffffffbfbfffbg21/efffffffff",
  "eg29/eg10/bag35/efefffffffffbg17/efffbfeg19/affffffffbeg45/beeg10/eg29/eefffffbg11/3ff",
  "fff7fbg17/6g63/7fffffff7g32/7g18/7g29/3g22/bfffff7g18/bfffff7ffff77g16/bg161/7ff7fffff",
  "ffffefffff6fff7f7g21/7f6f6g26/eg11/7ff7g13/767g17/efeg11/eg157/bg15/7g19/3fff3g37/3fff",
  "3f3g203/7f7fffffffbf7f7g69/7f7g13/7g35/7g71/bffeg10/73ffffbbg10/76ff7g14/ag44/7g11/7g3",
  "2/bffbg14/bffbffbg41/bfffffbff3fffffff3f7fffbf7g58/77g27/7fff7g26/bffbg181/7g11/7g30/7",
  "g10/77g92/eg50/7ff7g50/7ff7f7fff7fffeg25/6g67/777f7g17/efffffffffefefffffff7f7g17/7g21",
  "/7f6g28/6g16/7f7fffff7fff7f7g16/eeg25/7fbf3fffff7fffffff7g21/3fbg37/bbbf3ffbg29/bg11/b",
  "bfbfffffbfffff7fffffffff6fff7f7fffffffff7g11/bfbfbg23/afff7fffffffffbfefbfff6fffffffff",
  "7fff7g17/efffffffffafbffeff7ff77f7g15/7f7g11/7fffffffff6f7g26/77g17/eg11/7f7g14/eg17/a",
  "g47/bg41/afffffbg29/eg17/bbf3f77ffff7g15/7g11/3g32/bffafffefffffffff73bf3g13/7fff7g176",
  "/6ff7ff77fffffeg25/7g38/e7g46/eeg304/effff77g40/3g24/eg16/bbffff3g12/6g17/eg16/"]

/-- Packed bitset 72 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask72 : Nat := sunMask% [
  "g20/7fff7f7g34/77g16/76g15/7f6g65/7g40/76g65/eg17/eg15/bg21/efffffffffeg29/efeg13/bfaf",
  "eg27/efefffffffffbfffffeg15/bfeg19/afffffffffeg10/effeg31/beefeg38/effffff3g101/7g37/e",
  "ffffffff7g12/7g29/7g10/77g16/7g12/bfffffbfffff7g22/bg162/6f7g15/6g29/6f6fffffff7feg16/",
  "eg11/7ff7g33/efefffffffffefefffefffff7g41/6g10/eg11/eeg93/7fff7g19/3g41/bfffff3fff7g19",
  "7/7g11/bf7f7g21/7fff7g23/bg19/7f7f7g45/ef7g32/eg23/eeg11/afbffeefffffffff73ffff7g30/be",
  "g10/effffffff7g68/bffbg14/bfffffbff7g29/effffffffbffffffff3g15/7fff7f7f7g32/77g16/77g1",
  "0/7ff7g44/bffbg151/77ff7g25/77g10/7g11/77g17/7g10/77ffffffff7g83/eg11/7g38/7ff7fffff7g",
  "47/3fffff7g11/bg14/7ff6fffffffffbfaffffffff77f7ffffffffbag17/eg11/7g22/befeg21/7g17/7g",
  "21/7f6g11/6g16/66g15/7f7fffff7g23/eg25/7fffffffff7fffffff7ffffffffbg12/3g11/7f7g25/bbb",
  "f7g32/bg20/bg15/eg16/eg23/eg11/eafag13/bfaffffeefeg29/efffffffffafbfff6g23/7g23/6g10/e",
  "g17/77g17/eg28/eg11/eeg40/eg23/eg35/bg29/eg18/ef7f77g53/7eg11/eg21/7fffeg191/7g35/7g20",
  "/eefeg14/e7g61/eg291/6g45/3g13/eg10/eg16/baffff3b7g28/eeg15/"]

/-- Packed bitset 73 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask73 : Nat := sunMask% [
  "g24/7f7fffffffff7g42/76g15/7f6fffff7fff767g43/7fffffffff2fbg17/3g41/eg11/7g35/efffffff",
  "fbffeff3ff7fffffffbf3fffbf3fffffff7g21/6g29/6g10/3bf7fbfffffffff6fff3f7g14/bg12/bg21/b",
  "feg19/afffffffbfeg47/eg10/eg29/eefefffbg11/3fffff3fbg17/7g57/3fffff7f6fffbf7g32/7g11/3",
  "g36/bg22/bg23/bbg10/7g17/bg161/6ff7ffffffffeffffff6g29/6f6g38/7ff7g11/effeg18/efeg27/b",
  "g35/ag29/eg59/ag15/bg15/7g19/3fff3g37/3fff3f3g48/eg16/bfag19/bg57/ag41/bfbg13/777fffbf",
  "3fbf7f7g13/bg55/7f7g41/bfffffff7g71/bg14/3ff3ffbg11/6ff7g26/affffffff7g35/7g32/bffbg14",
  "/bffbg32/bffeffffffffbfffffbbf3fffffff33bfffff7g52/bffffff7fffffffffb3ff7fffffffff7fff",
  "7fff3g26/bffbg181/7g11/7g30/7g11/7g65/7g26/eg11/eg23/eg14/7ff7g55/7fff7g29/6g11/eg55/7",
  "f7f7g17/efffffffffefeg149/7fffff7ffb3fffff3fffffff7g11/bfffffffff3fbg37/bbbf3ffbg29/bg",
  "20/bfffff7fffffffff6fffff7fffffffff7fffeg35/ag13/3fbf3fff6fffffff6g23/efffffffffafbg14",
  "6/ag11/ag77/bfffffbg29/eg17/bff3f77ffff73g26/bg32/bffbg29/7f3fff3g179/7g35/7g11/7g27/7",
  "g23/7f7g21/eg142/ag36/3fffff7g23/bg22/bffffff7g10/bbffffb3g41/bffffaffff77g40/3g24/eg1",
  "6/bbffff3g12/7g17/eg16/"]

/-- Packed bitset 74 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask74 : Nat := sunMask% [
  "g24/7f7fffff7fff76g23/77g16/66g15/7f6fffff7fff76g44/7ffbffffffffbfffffffff3fffffff7g21",
  "/6g19/eg47/eg27/3fffbg12/33g15/7f6g29/6fffffffff33bfffbfag11/bg16/befefffffffffbg21/bg",
  "21/afffffffbfeg10/eg36/eg43/ag23/bg89/7g38/7fffff33g16/33g17/3g29/7g17/bfffff7fffffbg1",
  "6/bg173/eg17/76g17/6f6fffffff7feg28/7ff7g13/76g18/efefffffffffeg11/7ffffebg17/2g17/2g1",
  "0/eg11/eag65/ag15/bg35/3g41/bfffff3g203/7f7fffbfffbf7f7g21/7fff3g43/7f7g82/eg14/7fffff",
  "fffeg14/bffeg11/3g17/6ff7g14/bg89/bffbg14/bg38/eg25/3b3fffffffff7f7g34/77g10/bbfbfff7g",
  "10/3ff7fffffffff7fff3fff3g29/bg176/7ffff7g11/7g11/77g17/7g11/7g64/b3g38/bg23/bg14/3ff7",
  "fbbg52/7fff7g20/7ffffffff6g11/efffffff777g11/eg29/7fff77ff6g15/efeg39/7ffff2g16/3f6g10",
  "/76g16/66fffffffffbfffff3f7fffff7g23/eg25/7ffb3fffffffff7fffffff7fffffffbfffffffff3fff",
  "ffffff7f7g27/3bbf7ffbg29/bg53/effeg21/eg10/eafag13/bfafeffeeg41/afbg158/ag23/eg23/eg29",
  "/eg35/eg22/77ffff73ffffbg21/bg20/7g11/bffbg14/bffff7g11/3fff3g215/7g11/6ffffffff66g16/",
  "e7g23/7fffffffeg14/eefeg11/eg15/bg22/eg23/eeg28/eeg17/bg59/7ffffb3g40/bbfffff7g10/bbff",
  "ffb3fffff7fffffbg16/bg12/bg16/3g34/3g11/7g12/eg16/baffff3g12/6g17/eg16/"]

/-- Packed bitset 75 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask75 : Nat := sunMask% [
  "g24/7f77ffff7fff6776g16/7ffff77g16/76ffffffeffffffff6f6fffffffffe7f6g16/7g22/7f77fffff",
  "ffff7fbfffffffff22fff33b7fffffffafff2ff7366fe66eg18/eg14/eefffbfbg23/7f3g31/bf3fbf7fff",
  "7ff33fffebbfafffffff6f6f6fffbfafefeg11/afaff72feffbbfff777fffabafeg27/ef3fffffff7f3fbg",
  "19/bg18/aeaafffffffbfeffffbfafffefeg16/ebeffbfafffffeefbaefefffffffbag18/efbffffffffaf",
  "aag23/bffffffff332g23/aag38/effefff33fff2be6g26/e76effffffff77g11/77fffffffffb33g17/7g",
  "10/7g16/73g11/3bffffbfffff33ffffb7g15/bg180/77fffffffff76g17/777ffff66f77eeg15/effefff",
  "ffff766e7g14/6f7g16/6f7fffffffff66eg22/7g10/afffffeg11/aeffffbffffeeefffffffffeag12/eg",
  "22/b7g56/7fff7ffffbfffffbffffffff3ff7g24/bffff7ffffffffbfffff3fff7g197/7g11/bf7f7fffff",
  "7g15/7fef3fff7f3fffeg11/efbg19/3f6f7g63/bfbg14/aafffffffff6fee6ffbbefffeeg11/afbffaafe",
  "ffabeef77bfff6eef6fffbfffe6fe6g14/bg10/6eeeg10/7f7g21/77ff7b73g16/77ff7f7g10/bbfbfffff",
  "fffbffffffbg35/7f3fffffff7b33g22/37ff7f777ffbbg15/7f777ff77f7ff77g10/bbfbff377fffbbfff",
  "f7377fffffffbf37ffbfff3g17/3ffffffffbf7bg181/77f7ffffffff7ff7fff7f7ff77g17/7g11/7fffff",
  "fff7g37/7ff7g50/3fff3ff3ff3g20/3fffffbffff37ff7f3bff7fbg36/bffbfffffff77ff7g11/bf7f7f7",
  "ff67fff623f6fffffffefbfaff33fff777g10/aaffff22feffabfefefefefffffffff3fffe2ff6g14/bef7",
  "g22/7g16/77fff2faffff73ffffffff3f7ffff777ffe77g16/27ffffafaffffffffafffffff7fffbbg18/7",
  "fffffffff7b7bffffffff7f7f7g20/e66ffeaaabfffffffff2efffbfbbf7f7g16/afbffffbaff2e2f7ffff",
  "f7fbfbbg21/aefbg31/bfffbg13/eebebfffffffefeeeffffffffeeg10/eafafffbffffefeefaeaefffeef",
  "eg39/aeag19/bf7g10/3ffffff6fffffffffaf6g28/37ffffbg10/af6fffff7fffebg28/eb6g21/bfffbff",
  "ff7ffffffffeeg10/afffbffbf33ffeg17/ag10/aff3fffbffffbffbffeff77g17/7ffffffffbf3bffffff",
  "f777g23/77g21/777fff77g27/7ff77f7f7f7g10/77g15/7f7g177/7ffffff7g10/6f2g15/77g15/effeff",
  "e77ffffffeg15/7fffffffag15/7f3g10/7ag22/7g11/7fff2faffffffffefaeffffffff66eg22/ag11/ee",
  "ffffff3fff7g28/7bb3g22/37ffff77fff62afffe66g10/6eg21/eaffff733fffefeffffbffffe2fffff33",
  "ffffbeg15/e6g10/e32g33/66eg14/2f6fffffffff6feg10/efffff3fffffffaffbeeaff3b7fffffffffb3",
  "g17/a6g15/"]

/-- Packed bitset 76 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask76 : Nat := sunMask% [
  "g36/77g23/7g17/7eg15/7feg52/7g47/7fffff7g100/bg21/efffffffffefeg27/efeg13/bfafeg27/eg1",
  "1/bg21/bg18/bffafffffffffeffffbfffffeg32/efbfefeg38/ag155/7g23/bbg46/7g12/bfffffbg28/b",
  "g336/eg17/eg10/eeg10/eeg93/7fff7g19/3g41/bfffff3fff7g197/7g11/bf7g23/7fef7fffff3fffeg1",
  "3/bg21/ef7g65/bg14/eg10/7fef7ffbbffffeeg11/afbffeefffffffff77ffff7g30/bg11/eeg39/7bg22",
  "/7g12/bffbg62/bg32/7g26/7ff7ff7g11/bfffff7g11/7ff7g35/7ffffffffbg184/77g10/7ffffff7fff",
  "f77g17/7g11/7ffffffff7g91/bfff3ff3ff3g31/b7ff7fbfff7g65/bfffff7ffefffff6ff6fffffffffbf",
  "affffffff7g11/aaffffeffefffffffffefeg32/bef7g44/ag16/3g30/6g16/bg57/7g20/eeffffbg12/af",
  "fffbffbg20/eg10/beaf7fffff7g26/aeg33/bfffbg14/eg12/efeffffffffeeg10/eafag13/bfafffffef",
  "eg39/ag53/eg28/7g18/eg41/eg40/eg10/bg12/eg28/bg59/77g47/7fffff7g34/7fff7g29/7g197/7g32",
  "/effeffeg50/7g188/eaffffeg12/eg23/ag17/bfffffag28/eeg10/ebg34/eeg15/3g13/eg10/eg16/bef",
  "fff3g30/aeg15/"]

/-- Packed bitset 77 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask77 : Nat := sunMask% [
  "g39/eg40/effffffeffffffff7feg207/bg37/bfffffeg11/afffffafffffbfffffffffbfag29/eg11/bg2",
  "1/bg20/ag17/bg23/bfffffafffffeefbfefeg27/efbg10/ag143/eg34/bbg17/7g28/bg11/bbffffbffff",
  "ff3g358/eg29/eeg10/eg12/eg80/7g23/3ff7g38/bfffff3fff7g379/7ffe7fffbfffffeg11/afbffffff",
  "fffbeff7fbfff7fef7fffbg35/eeg38/7ff3g20/7g13/bg17/bg47/bbg329/7g17/7g42/7g91/bfff3ffff",
  "f3g31/bfff7g71/bg27/bfbfffbg17/afffffffefffbfefffefefffffffffbg23/eg48/ag14/bg38/affff",
  "ffffbg44/bg34/eefffffbg11/efffffbbg22/bfffffaffbfefffffff7ffffbg22/efbg35/bg16/eg11/eg",
  "10/eg11/afag10/eefffaeffffefeg39/aeg100/eg41/eg21/bg29/bffffffff7g32/bff3g11/bg35/bg61",
  "7/6g34/efffffb3fffffeffffbg11/b3g34/bag34/eg15/3g47/3g47/"]

/-- Packed bitset 78 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask78 : Nat := sunMask% [
  "g32/7fff67g23/77g16/76g15/7f6g10/7g41/7ff7g11/bfffffffff3g25/6g23/eg79/bg12/33ffffbg10",
  "/7f6fefffffeg21/6fffffffff777fffafafeg27/eg11/bg21/bg18/bg10/bfeffffbg42/efefffffffbbg",
  "56/bg35/ag41/eg11/6g38/7g23/b3g47/7g11/3fffffbfffff7fffffbg16/bg192/eg25/efffeg16/eg11",
  "/eg17/eg18/eg11/eg35/eg28/eg11/eag117/3g27/bg13/bfffff3fff7g368/eg14/6ffbfffffeeg11/af",
  "bffeefeffffffff7g20/eg14/bg12/eg76/bbfbg15/bg47/bg76/bbfbg31/bfffbg211/7g11/7ffffff7ff",
  "ff77g17/7g11/7ffffffff7g95/3ff3ff3g31/b7ff7fbbff7g65/bffffffffefffffeg12/bfag20/aag34/",
  "affeg14/beg41/7ffff2g16/bf7fffffffffe77g16/67g15/bfffffff7fffbbg40/7f7f7g21/7ffffbg12/",
  "3ffffbffbf7f7g27/3f7g34/bg52/eeg12/efeffffffffeg11/eafag13/efaffffeefeg39/ag183/eg18/b",
  "fffffeg28/eg414/efffffe7g23/7fffffffag68/ag22/eeeg107/7ffff66ffffeg12/6g22/eaffff77g11",
  "/bg11/7fffffbg16/eg12/bg34/66g15/3g11/6feg10/eg16/beefff3b7g10/3g17/eg16/"]

/-- Packed bitset 79 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask79 : Nat := sunMask% [
  "g36/eg24/7g17/7eg15/7feg67/bg15/bg13/3fffff7g45/bg25/7g31/bg18/bbfffffffff6feg28/7afef",
  "fbbfff77ffffafafeg27/ef3fffffff7fbg21/bg18/aefffffffffbfeffffbg29/bffffffffefffefeg27/",
  "efbffffffffag180/bg47/bg11/bfffffbfffffbg22/bg336/efffffeg22/eeg10/eag117/3g27/bg13/bf",
  "ffff3fff7g368/eeg13/7ffbfffffeeg11/bfbffeafeffffffff7bg11/bg22/bg11/eeg77/bfbffffffffb",
  "ffffffbg37/bffffffffbbg34/bbg40/bbg64/bg203/7fffff7g17/7g11/7ffffffff7g95/bff3ff3g26/b",
  "fffff7ff7g71/bffffffffefffffag12/bfbffbg17/aaffffeefefffffffffefeg32/beg46/6g16/bg11/e",
  "7g17/6fffffag10/ag41/7bg41/aeg11/effffbffbg20/eg11/eefffffff7g26/aefbg35/bg14/eg10/efe",
  "g10/eeg10/eafaffffffffeffefeeafffffefeg39/ag21/bg12/bffffffeg11/eg34/bg10/bfeg40/beg25",
  "/bg13/eg11/efffbffbffbffeg17/eg10/eg48/bg330/eg34/efffffeg101/6g10/eg11/67eg22/eg12/eg",
  "83/eg11/eg23/effff7bg11/bg11/bg35/bg34/eeg15/3g11/7g12/eg16/beefff3g47/"]

/-- Packed bitset 80 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask80 : Nat := sunMask% [
  "ffffffffefeg13/7f7ffffeffef6fffeg20/77g15/676g15/6e6fffefefff666feg14/eefefffffffeeefe",
  "fffffbfffff6g11/3fffffffff3fbfffff2g21/7f3fffeg13/efffffffff6feg15/efeg15/bfeg11/eff3f",
  "f3fffffff2f3f7fbg12/32fffbfffbfffffff7f6g16/bg10/7f6g10/77f7fabafffffff6f6f2f6g14/befe",
  "ffffffffbbfaffbfffffeefefffffffbg17/bfffbfffffffbfefffffffffbbfffffaeffffeeg16/effffff",
  "eg40/aefafffbg19/3fffffffff2fafffff3g33/afafff6g17/3fffffff6fffaf7g29/bff7ffff777fff33",
  "g17/33g15/3f3fffffffffbbbg17/7g11/7fff3bbfffffffff37g17/bbg10/bffffffbf3fffff6fffbf7g1",
  "5/bfag15/bfag11/afffbfffffbfag21/bfffffffefffff3g15/bg13/bff77f7ff6fffffeffffffff7ffff",
  "ffff66feg15/6f6fffffff7fef7g26/7ff7fffffffffefef766g17/efefffffffffeg10/e6ffffebg17/2g",
  "17/2g10/efffffeaffffeag16/e6g11/efffff7g16/eag10/eeg15/bfff7g17/bg13/3fff3fffffff3fff7",
  "g11/bf7g11/7fff7f3fffffffff7g38/bbfbfffefffffffffag12/aafafafffag19/efffeffffffffbafeg",
  "20/aafffefeg35/bfbg13/777f7fbfff3f7f7ffff7ffbfbfffbfffffff7fbf3fffffffbfffffffbg23/7ff",
  "f7f7g29/bg10/bbfbfffff7ffeg23/bg20/7ffffffffbffaffffffffbffag14/7ff7g14/6ff6g26/affeff",
  "fff7ffeg23/bafafffff7fffffffffag10/eg11/bffbg50/aafeffffffffbafaff33f3fffffff33bffffff",
  "f3f7f7ffffbbfbg15/7g10/77g11/bfbf7f7g10/7ff7g13/3fff3g15/bg10/bffbffffffffeeffffeffffe",
  "g12/eefefefffefffffffffefeffffffffeeffffeffffffeg31/efefefeg14/eefefffffffefefefffff7g",
  "11/7g19/7g11/7g11/77ff7g13/77g11/7ffff7g49/bf3fffffffb3bf7g17/bfbg15/bg14/bbfffffbfbg1",
  "4/7ff7g33/bg25/6f7fff7fffff7g11/efffff6g11/efffffff7fff7g25/7fff7g13/7fff6g17/eg11/eff",
  "33f3fffff7fffffffefff7fff7ffff6ffbf6fff3fffffff7f3fffffffff627f3ffeg10/777fffffffff7f7",
  "fff3b7fffffff7g21/bg10/bbfbff7ff7ff77f7ffb3f7fffffff7f7ffff77fff3fff3fffffffff3fffffff",
  "ff337fbfffbg21/777f7f3bg29/bbg19/bffeff6fffffffefff7fff7fffffffffefffeg21/2faffeaffffe",
  "ag16/e6f6ffe6fffefef6g23/efffffffffafbfffbg15/bg31/bfffffffffbg35/bfbg11/bg29/bffffbg1",
  "1/affffeg17/eg23/eafffffeg22/eeffffeg30/eg11/bfffff37f3f777fff73ff7fbg17/bfffbg20/77g1",
  "0/bffbg19/7f7fffffff7f3fff3g179/3fffffef3fff7fffffff7fffffffffbf3fff3fffffffbfffafffff",
  "ffffefafffeg11/6fefffffff7f6f6fffefffffef6fffffbg15/efeg11/bffbbg33/6g23/66effffeaffff",
  "fffff7g11/e6efff7bbfffffffff66ag16/aag28/7g12/7ffff77g17/bg10/bffffffbffffbbffff77g10/",
  "77g16/73g16/bbg11/bffffbfffffefffff6ffffag29/3g11/6ffffffafffffeg22/3g12/7g17/eg16/"]

/-- Packed bitset 81 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask81 : Nat := sunMask% [
  "g24/7f7fffffffff6fffeg20/77g15/e7eg15/6eefffefffffeeefeg25/efffeg11/7g11/3g17/3g21/7f7",
  "g80/3ff3fffffffef7f7fbg17/bfffbfffffffff7g16/bg23/7ff7fefffffffff6fffeg16/bg11/bffbg19",
  "/bg17/bfffbfffffffbg18/bg30/eg40/aefag23/3g57/eg17/7fffffff6fffeg45/bbg34/bg48/bg191/7",
  "ff7ffffffffeffffffff7g27/7f7g38/7ff7g11/effeeg17/efefffffffffeg11/7ffffeg36/7g22/eeg64",
  "/eeg15/bfff7g31/3fff7g11/7g13/7g11/7fff7f3g65/ag17/bfffbg57/efffeg39/bg13/777f7fbfff3g",
  "13/bfffbg11/7g43/7f7g97/7g41/7g14/effeg26/affefffff7g35/7g35/bg50/affeffffffffbffbff3f",
  "f3fffffff33g36/7g10/77g13/bf7g12/7ff7g17/bg26/bffbg161/7g19/7g11/7g15/7g13/7g17/7g60/7",
  "g77/7ff7g89/eg71/eg17/eg11/eg149/7fff7f7ffb7f7fffffff7g11/3fff3g21/7g27/7fff7fbg30/bg2",
  "0/bfffff7fffffffefff7fff7fffffffffefffeg32/eeg19/7ffe6fffefff6g23/efffffffffefbg146/bg",
  "11/affffeg17/eg90/eg17/3ff3f777fff73ff7fbg17/bfffbg20/77g13/bg21/7fffffff7fbfffbg179/7",
  "fffffff7fff7fffffff7g15/7g57/efffffff6g21/efeg49/6g24/7g29/7ffff7g192/bg16/ag29/3g18/b",
  "fffffeg22/3g30/eg16/"]

/-- Packed bitset 82 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask82 : Nat := sunMask% [
  "g24/7f7ffffeffff6g24/77g15/e7eg15/7eefffeffffff6g56/bfffffffff3fbfffff7g21/7g19/eg47/e",
  "g11/eff3ff3fffffff7f3f7fbg12/32fffbfffbfffffff7f6g27/7feg10/77f7fafafffffff6f6f3f6g14/",
  "befefffffffffbfaffbg16/bg17/bfffbfffffffbfeg47/eg43/ag23/bg11/ag71/6fffff7g32/7g10/33g",
  "17/33g15/3f3g41/7fff3fbfffffffff3g18/bg161/77f7ffffffffeg17/66feg15/6f6fffffff7feg28/7",
  "ff7g14/eg18/efefffffffffeg35/2g28/eg11/eag35/7g29/eg19/7g17/bg13/3g27/bf7g17/3ffffffff",
  "f7g329/7g47/7g20/bg20/7g14/6ff6g35/7g35/7g32/bffbg50/beg11/affff3ff3fffffff33g10/7ffff",
  "ffbffbg26/7g14/bf7g12/7ff7g13/3fff3g29/bg161/7g19/7g11/7g11/77g16/77g11/7ffff7g51/3fff",
  "ffffb3ff7g19/bg15/bg23/bg14/7ff7g83/eg17/eg59/eg17/eg14/bg29/eg28/eeg34/bg51/7ffffffff",
  "b3f7g19/3fff3fffffffff3fffffffff7f7g27/7f7fff3bg29/bg20/bg21/7fffffffffefffeg32/eag17/",
  "6f6ffe6fffefff6g33/afbg146/bg11/bg22/eg23/eeg28/eeg35/eg17/37f3fffffff73ff7fbg21/bg20/",
  "77g10/bffbg19/7f7fffffff7f3fff3g179/7fffffff7fff7fffffff7g15/7g11/efffffffffeg43/6g21/",
  "efeg14/bbg88/eeg17/bg16/aeg41/7fffff7g40/bbg35/3g16/bg12/bffffbg11/7ffffbg29/3g11/6g12",
  "/eg22/3g12/7g17/eg16/"]

/-- Packed bitset 83 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask83 : Nat := sunMask% [
  "g148/bg17/bfffffffff7fffffff3g21/7f3g80/3ff3fffffff7f7f7fbg12/37fffbfffbfffffff7f7g16/",
  "bg23/77f7febg12/7g28/bffbffffffffeffefffffffbg17/bfffbfffffffbg18/bg23/eg50/bg23/3ffff",
  "fffff7feg41/bg29/eg35/bg13/bbg34/bg47/bbg10/bg30/bffffffff3g11/7g59/bg35/3g29/bg14/eff",
  "ffffff7ffffffff67feg15/7f7g11/7g26/7ff7g11/eg44/eg84/7g34/eg11/eg20/7g31/3fff7g11/7g11",
  "/bg13/7fff7f3g48/bg16/bg12/affffbfffbg56/ag44/bg152/eg23/bg20/7g11/bg29/7g14/6ff6g26/b",
  "ffefffff7g35/7g35/bg50/ag11/bffbff37f3fffffff33ffffffff3ffffffffbg29/77g13/bg14/7g16/b",
  "fff3g26/bffbg35/efffffeg65/efffffeg25/efffeg17/7g19/7g27/7g31/7g51/3fffffffb3g22/bg30/",
  "bffffffffbg14/7ff7g59/eg29/eg71/eg29/eg146/7ff7ffffffffb7f7fffffff7f7fffffffff3fff3g20",
  "/77fbg25/777fffbg30/bg23/effeg11/7fff7fffffffffefffeg26/eg23/e7f6ffe7fffefff6g35/bg19/",
  "bg77/bg48/bg11/bg131/3ff3fffffff73ff7fbg17/bfffbg20/77g13/bg29/7fffff7g179/7fffffff7ff",
  "f7fffffff7g15/7g65/7g73/6g54/6ffff7bg11/6g179/bfffffeg10/bg29/3g18/ag28/3g30/eg16/"]

/-- Packed bitset 84 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask84 : Nat := sunMask% [
  "ff7g21/7f7ffffe7fff6e6eg21/77g15/e66ffffeeeffffffff7eefffef7efff6feg33/bffbffffffffbfe",
  "ffffffbfffffffff3fbff73bg11/e2fffff7g23/eg21/bg24/aeg14/3ff3fffffff7fbf7fbg12/3afffbfb",
  "fffffffff7fefefffffeg19/7feffffbafff77ff7fabafffffff7febbfeg14/befefffffff7fbffffbg11/",
  "effffbg17/beebffffffffbfeffffbfbffbg24/bfbefffffefffeg29/ebg11/bg17/affffffbg11/bg22/a",
  "ag46/a7fffffeg32/3g10/7g18/33g15/3f3ffffffbffbfbg15/7f7g11/7fff3fbfffff3bff3fbg16/bg10",
  "/7ffbffff3f3fffffffff3bg10/7fffff2fffff7g11/afffffffeg15/bfffff6fffffebg10/affffffbfff",
  "fff3g16/bg10/7bfff33f3fffffffbafeg15/22fbg13/bf6e2fffff2f3faefffffffffbbfbfffeffffffff",
  "f76fe7g13/76g18/efefffffffff2effffbg19/bfffffffffafffffeg19/3ffefefffffffffeag11/aeg24",
  "/7g27/eeffffffbg29/bg13/3g27/bf7g17/3ffffffffb7g326/7ff7g32/eeeg11/e6ffbfeffffaeffffff",
  "fffbafaffeefeffaaefff7fe6fffffffffbf7ffefeeg14/bg13/effffff7g17/bg16/bg21/ebbfffffffff",
  "bbfbfffffffffag22/eg17/aebg10/2bfffbffbffffffffbffffffffbffffffffbffbg17/bg23/bg35/bg1",
  "79/7ffffffff7ff7g14/7ffff7g11/7ffffff7ffff77g17/7g11/7ffff7g41/7fffffffff3fffffffbbg20",
  "/bfbg15/bff3ff3g26/bffffffff7fbbffffffff7g38/bffbfffffffaeffffbfffbffffffffefffffefbff",
  "ffffffbfffaffbffffbffbfffffffffafffffeffeffeffefefffeg13/aaffeg14/bfbg15/33g10/2bag10/",
  "7ffff6g16/bf3fffffffff267bg21/afaffffffffbfffffff3eg23/effffffff7f3bg14/2a3b7g19/2e3bg",
  "10/3feffbfb3f3f7g15/eeffefffbbff6e7fff2affffaffbg21/afbeg17/bg31/eefeg10/eeefffffffffb",
  "g10/eafaffffffffeeeefeeeeeffeefffeffeg23/eg10/aefffbbfffffffffbbfbffbg12/bg18/bffffffb",
  "fffffbg21/bg10/bfbfffffbbfffbbg16/bfbg10/bbfffbg11/bfb7fffffbg13/eg15/bffbfb3feeg25/bf",
  "feeg10/effffffbg31/bg294/3fffffff3f7f7fffffff7ffffffeffbfff6fffffffff3f7f2g20/efffffe7",
  "fefffefff7e6f6fffffffff7f7fffffag14/eefeg15/bg11/bg36/effffffff76eag21/eaefffffffffeef",
  "fffffaff66beg15/eeag27/7g12/7ffff76fffff6eg10/6efffffffff73g10/baffff77ffffbaag16/3bff",
  "ffbeg15/bfbg10/3afffb7g10/27fffbg29/3f6ffffffeff6febfffffffffeg13/affeeeeff3b7ffffffff",
  "fb3g34/"]

/-- Packed bitset 85 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask85 : Nat := sunMask% [
  "g24/7f7ffffeffff6eg23/77g16/66g15/7fefffef7ffff6g56/bfffffffff3g25/7g23/eg73/7fbf7fbg1",
  "2/3afffbg11/7feg29/efffffffff77ff7fabafffffffffebbfeg14/befffffffff7fbg21/bg17/bg11/bf",
  "eg47/eg67/bg35/ag97/7g18/33g15/7f3g29/7g11/7fff7fbfffff7fff7fbg16/bg191/66g25/6f7feg28",
  "/6ff7g13/76g18/eg11/6g35/ag28/eg11/eag65/eg51/3g27/bg19/3g372/eg14/7g23/bffeg11/7g17/e",
  "ffeg14/bg77/eg11/bffbg50/bg12/bg16/bg17/bg44/bg35/bg188/7ff7g19/7g11/7ffffff7ffff77g17",
  "/7g11/7ffff7g41/7g18/bg38/bff7ff3g35/7ffbg77/efffffeg14/eg20/eg34/eeffeg57/7ffff6g16/b",
  "f7fffffffffe67g33/bfffffff7g33/7f7g16/b3f7g19/bg13/3fffffff3g31/7f7fff3g30/bg52/eeg35/",
  "eag17/efeffeefffeg37/ag160/bff7fffffbg13/eg15/bfffff3feeg28/eg357/7g35/2g27/7g23/7ffff",
  "fffbg45/bg46/eeg47/bg59/7ffff76g17/6g22/baffff77g23/7fffffbg16/bg12/3g16/3g34/3g11/6g1",
  "2/eg17/effff3g12/3g34/"]

/-- Packed bitset 86 in the quad geo8r10neg z certificate. -/
noncomputable def certificateQuadGeo8R10NegZMask86 : Nat := sunMask% [
  "g36/eg24/7g17/7eg15/7feg10/7g47/bffffffffbg14/7bg13/3fffff7g45/bg53/bfffbg12/3afffbfbf",
  "ffffffff7feg29/effffbbfff7fff7fafafffffffffefffeg15/efffffffff7fbg21/bg17/beefffffffff",
  "bfeg34/bffffffffefffeg29/eg37/bg35/bg116/bbg65/bfffffbg22/bg173/bg17/aag25/efffeg10/bb",
  "fbg14/eg17/eg30/ag35/afffffeg22/eg11/eag65/eg51/3g27/bg19/3g372/eeg13/7fffffffffeg11/b",
  "fbffeefeg21/bffffeffeg14/bg90/bfbg50/bg29/bg17/bg44/bg35/bg230/7g23/7g77/bg38/bff7ff3g",
  "26/bffffffff7g71/bffffffffefffffeg14/bg20/afffffeffeffeffefefffeg13/eeffeg14/bg64/bg11",
  "/eg35/bg41/7g17/bbg22/aeg20/bg20/effefffffff6effff2fffffag24/ag53/eg12/eg22/eafaffffff",
  "ffeffefeeefefffefffeg37/ag15/bbffffbg12/bg53/bg10/bg12/bg47/bffffffffbg13/eg15/bfffff3",
  "feeg28/eg11/eg402/efffffeffeg29/eg91/76eg22/eg12/eg10/7g72/eg11/eg10/7g11/baffff7fffff",
  "bg18/bg22/bg12/bg16/bg34/3g11/7g12/eg17/eefff3g11/bg35/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R10NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R10NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R10NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R10NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R10NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R10NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R10NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R10NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R10NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R10NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R10NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R10NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R10NegZMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R10NegZMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R10NegZMask14
private noncomputable def m15 : Nat := certificateQuadGeo8R10NegZMask15
private noncomputable def m16 : Nat := certificateQuadGeo8R10NegZMask16
private noncomputable def m17 : Nat := certificateQuadGeo8R10NegZMask17
private noncomputable def m18 : Nat := certificateQuadGeo8R10NegZMask18
private noncomputable def m19 : Nat := certificateQuadGeo8R10NegZMask19
private noncomputable def m20 : Nat := certificateQuadGeo8R10NegZMask20
private noncomputable def m21 : Nat := certificateQuadGeo8R10NegZMask21
private noncomputable def m22 : Nat := certificateQuadGeo8R10NegZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo8R10NegZMask23
private noncomputable def m22c450 : Nat := certificateQuadGeo8R10NegZMask24
private noncomputable def m23 : Nat := certificateQuadGeo8R10NegZMask25
private noncomputable def m24 : Nat := certificateQuadGeo8R10NegZMask26
private noncomputable def m25 : Nat := certificateQuadGeo8R10NegZMask27
private noncomputable def m26 : Nat := certificateQuadGeo8R10NegZMask28
private noncomputable def m27 : Nat := certificateQuadGeo8R10NegZMask29
private noncomputable def m28 : Nat := certificateQuadGeo8R10NegZMask30
private noncomputable def m29 : Nat := certificateQuadGeo8R10NegZMask31
private noncomputable def m30 : Nat := certificateQuadGeo8R10NegZMask32
private noncomputable def m31 : Nat := certificateQuadGeo8R10NegZMask33
private noncomputable def m32 : Nat := certificateQuadGeo8R10NegZMask34
private noncomputable def m33 : Nat := certificateQuadGeo8R10NegZMask35
private noncomputable def m33c0 : Nat := certificateQuadGeo8R10NegZMask36
private noncomputable def m34 : Nat := certificateQuadGeo8R10NegZMask37
private noncomputable def m35 : Nat := certificateQuadGeo8R10NegZMask38
private noncomputable def m36 : Nat := certificateQuadGeo8R10NegZMask39
private noncomputable def m37 : Nat := certificateQuadGeo8R10NegZMask40
private noncomputable def m38 : Nat := certificateQuadGeo8R10NegZMask41
private noncomputable def m39 : Nat := certificateQuadGeo8R10NegZMask42
private noncomputable def m40 : Nat := certificateQuadGeo8R10NegZMask43
private noncomputable def m41 : Nat := certificateQuadGeo8R10NegZMask44
private noncomputable def m42 : Nat := certificateQuadGeo8R10NegZMask45
private noncomputable def m43 : Nat := certificateQuadGeo8R10NegZMask46
private noncomputable def m43c0 : Nat := certificateQuadGeo8R10NegZMask47
private noncomputable def m44 : Nat := certificateQuadGeo8R10NegZMask48
private noncomputable def m45 : Nat := certificateQuadGeo8R10NegZMask49
private noncomputable def m46 : Nat := certificateQuadGeo8R10NegZMask50
private noncomputable def m47 : Nat := certificateQuadGeo8R10NegZMask51
private noncomputable def m48 : Nat := certificateQuadGeo8R10NegZMask52
private noncomputable def m49 : Nat := certificateQuadGeo8R10NegZMask53
private noncomputable def m50 : Nat := certificateQuadGeo8R10NegZMask54
private noncomputable def m51 : Nat := certificateQuadGeo8R10NegZMask55
private noncomputable def m52 : Nat := certificateQuadGeo8R10NegZMask56
private noncomputable def m53 : Nat := certificateQuadGeo8R10NegZMask57
private noncomputable def m54 : Nat := certificateQuadGeo8R10NegZMask58
private noncomputable def m55 : Nat := certificateQuadGeo8R10NegZMask59
private noncomputable def m56 : Nat := certificateQuadGeo8R10NegZMask60
private noncomputable def m57 : Nat := certificateQuadGeo8R10NegZMask61
private noncomputable def m58 : Nat := certificateQuadGeo8R10NegZMask62
private noncomputable def m59 : Nat := certificateQuadGeo8R10NegZMask63
private noncomputable def m60 : Nat := certificateQuadGeo8R10NegZMask64
private noncomputable def m61 : Nat := certificateQuadGeo8R10NegZMask65
private noncomputable def m62 : Nat := certificateQuadGeo8R10NegZMask66
private noncomputable def m63 : Nat := certificateQuadGeo8R10NegZMask67
private noncomputable def m64 : Nat := certificateQuadGeo8R10NegZMask68
private noncomputable def m64c0 : Nat := certificateQuadGeo8R10NegZMask69
private noncomputable def m65 : Nat := certificateQuadGeo8R10NegZMask70
private noncomputable def m66 : Nat := certificateQuadGeo8R10NegZMask71
private noncomputable def m67 : Nat := certificateQuadGeo8R10NegZMask72
private noncomputable def m68 : Nat := certificateQuadGeo8R10NegZMask73
private noncomputable def m69 : Nat := certificateQuadGeo8R10NegZMask74
private noncomputable def m70 : Nat := certificateQuadGeo8R10NegZMask75
private noncomputable def m71 : Nat := certificateQuadGeo8R10NegZMask76
private noncomputable def m72 : Nat := certificateQuadGeo8R10NegZMask77
private noncomputable def m73 : Nat := certificateQuadGeo8R10NegZMask78
private noncomputable def m74 : Nat := certificateQuadGeo8R10NegZMask79
private noncomputable def m75 : Nat := certificateQuadGeo8R10NegZMask80
private noncomputable def m76 : Nat := certificateQuadGeo8R10NegZMask81
private noncomputable def m77 : Nat := certificateQuadGeo8R10NegZMask82
private noncomputable def m78 : Nat := certificateQuadGeo8R10NegZMask83
private noncomputable def m79 : Nat := (sunMask% ["g4320/"])
private noncomputable def m80 : Nat := certificateQuadGeo8R10NegZMask84
private noncomputable def m81 : Nat := certificateQuadGeo8R10NegZMask85
private noncomputable def m82 : Nat := certificateQuadGeo8R10NegZMask86
private noncomputable def m83 : Nat := (sunMask% ["g4320/"])
private noncomputable def m84 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [63066, 63075, 45157, 195208, 285603, 52531, 53379, 9985, 34497, 34638, 208152, 199396, 78843,
    49509, 27270, 314898, 107002, 303682, 34444, 26884, 63955, 94072, 10210, 129145, 10234,
    104059, 94183, 34531, 266450, 79112, 49277, 10304, 79019, 42842, 45353, 38876, 315971, 293783,
    45181, 10414, 10280, 49314, 108277, 27179, 169456, 94537, 63605, 408047, 268037, 178046,
    346702, 303804, 45836, 95311, 109255, 311042, 259172, 115489, 150380, 39233, 217497, 109200,
    176829, 68270, 103221, 28489, 267649, 35416, 35827, 139025, 260835, 46254, 35852, 39649,
    222004, 315681, 235415, 11596, 27730, 147245, 61740, 151002, 235127, 196429, 299044, 289991,
    80043, 185734, 199350, 226495, 79918, 94764, 166945, 100978, 39391, 233644, 101557, 79972,
    353841, 80139, 80272, 199689, 27669, 53725, 187496, 199662, 163712, 103150, 319343, 158236,
    158118, 299084, 258409, 95062, 360395, 233598, 54060, 44658, 80590, 125765, 260894, 187052,
    40560, 70600, 158940, 158952, 104405, 49551, 44033, 101208, 12003, 70731, 163786, 49997,
    205582, 94897, 12236, 158043, 28186, 150894, 158287, 161360, 320577, 286161, 205886, 127409,
    1336, 293038, 248892, 61872, 81382, 169741, 303967, 62156, 101701, 228160, 229378, 196497,
    130410, 322495, 151244, 81180, 223155, 114978, 300329, 288108, 54310, 125254, 208891, 39981,
    63351, 281490, 101353, 52834, 65308, 201669, 338229, 196074, 222388, 351051, 244216, 294082,
    236453, 168565, 35461, 269946, 211609, 290803, 288059, 147311, 45451, 205713, 180546, 253873,
    212159, 310451, 177016, 280981, 127527, 117398, 194046, 252836, 304213, 196174, 71773, 81326,
    285505, 255697, 101778, 206487, 187757, 14034, 71354, 13117, 71365, 288177, 243753, 128836,
    54480, 217952, 35363, 14176, 38358, 137017, 206557, 164179, 95913, 161565, 200347, 242428,
    103744, 97664, 143755, 84404, 278048, 130592, 143776, 15035, 74362, 73252, 261910, 185949,
    236781, 31190, 126101, 389545, 104982, 212583, 304837, 209287, 189880, 46994, 147535, 187515,
    85154, 111675, 326697, 325807, 96057, 381652, 404903, 29314, 272700, 2341, 80964, 96183,
    268507, 116105, 239613, 293204, 170666, 29411, 198503, 206267, 197579, 308928, 97429, 12389,
    81114, 151403, 304194, 299352, 29541, 167273, 2629, 176871, 71252, 81282, 243713, 250299,
    159070, 38243, 2853, 189342, 52999, 228178, 4096, 136573, 160952, 81569, 137035, 140352,
    130552, 127836, 176074, 147685, 250430, 36465, 170283, 116875, 159243, 322610, 163185, 212283,
    151706, 138795, 127615, 320167, 406968, 116514, 143969, 241269, 337605, 105533, 130800, 55098,
    15268, 195888, 107488, 161580, 285755, 272936, 291607, 190199, 167515, 243172, 110210, 193785,
    162289, 160993, 50223, 309141, 315036, 162029, 138847, 270608, 153387, 110282, 98203, 190479,
    249776, 31696, 144445, 226533, 325253, 241076, 270826, 266833, 282604, 229093, 116589, 103862,
    367110, 31908, 131550, 282466, 315059, 5313, 261085, 2433, 317638, 2113, 220174, 54408, 43086,
    40690, 272842, 13265, 103720, 244233, 105383, 236752, 16471, 178141, 212215, 316133, 116881,
    261968, 164537, 31217, 17926, 16629, 386707, 394223, 170816, 149196, 107466, 42816, 74392,
    288303, 188349, 109845, 65433, 40245, 419459, 190120, 392834, 279662, 163215, 116964, 262082,
    259394, 117766, 107161, 337886, 159354, 153314, 65514, 351947, 381012, 181464, 181003, 144074,
    72605, 338268, 229568, 236910, 267116, 4872, 344261, 132305, 209677, 221438, 15760, 198760,
    259721, 343878, 55313, 15852, 31714, 293687, 132489, 226960, 267153, 228425, 3537, 147567,
    132708, 294991, 36823]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [170562, 69433, 117291, 105817, 51213, 200665, 164425, 123461, 35802, 350925, 303081, 97239,
    198362, 49682, 159183, 362099, 96699, 159225, 31251, 170019, 258513, 65050, 137258, 96875,
    140746, 111927, 4183, 326645, 73677, 127660, 164266, 288211, 212574, 3289, 198248, 242459,
    140958, 29178, 36796, 294948, 137555, 139166, 313049, 171124, 248071, 16300, 357499, 149414,
    273734, 396022, 348797, 212870, 357455, 181850, 391284, 86015, 144663, 352002, 421563, 137773,
    392201, 348858, 331746, 284974, 250897, 351132, 331088, 86170, 368856, 47212, 337427, 282859,
    113773, 374660, 213056, 357914, 322888, 144952, 322921, 300802, 182092, 414072, 341359,
    133154, 18641, 274099, 418157, 415930, 110458, 317302, 300860, 370743, 218773, 67642, 424089,
    268928, 395684, 426768, 413767, 201803, 249033, 417050, 230476, 106057, 425129, 6113, 244716,
    256305, 267282, 302006, 409486, 313349, 6298, 201973, 394494, 19357, 413113, 316274, 230515,
    251261, 263029, 133534, 288693, 255109, 334257, 171836, 287833, 357972, 305504, 149606,
    213584, 426789, 6533, 191235, 209908, 263063, 370761, 351168, 267391, 356926, 344663, 351192,
    344690, 303357, 242533, 415259, 230651, 227079, 305768, 148251, 224049, 218997, 332117,
    274627, 318055, 396116, 274792, 167663, 47361, 305981, 43386, 51286, 374773, 162440, 290453,
    219142, 401202, 403262, 321192, 410995, 162470, 20789, 248396, 357613, 403279, 224619, 412089,
    119098, 417148, 421118, 358278, 57941, 394650, 423698, 110658, 154088, 191728, 191744, 231115,
    275080, 418609, 387764, 352749, 323703, 58083, 106321, 386068, 387782, 58409, 395977, 21521,
    315990, 44437, 374914, 334704, 385584, 408967, 192114, 313818, 221306, 364694, 381567, 338784,
    367778, 7858, 172873, 119697, 330497, 334014, 381407, 401410, 183596, 319788, 306625, 386787,
    346141, 328246, 89304, 75722, 264209, 260142, 306704, 259919, 43449, 394760, 324045, 173236,
    311993, 120168, 33332, 215070, 231814, 356210, 89608, 173370, 186844, 339050, 358571, 426848,
    361249, 183987, 365327, 433301, 332915, 421174, 114497, 192600, 23004, 280924, 355189, 76516,
    420396, 90441, 292715, 99557, 184196, 337944, 215524, 276088, 165323, 23438, 410358, 37192,
    194942, 387189, 307172, 339819, 379255, 286476, 247519, 353271, 269285, 424779, 37235, 186276,
    366324, 380887, 371006, 376825, 249939, 395610, 232150, 361809, 311923, 203793, 9376, 160074,
    203849, 246237, 381498, 297453, 365195, 225339, 184664, 292865, 276571, 330622, 225422,
    227515, 410509, 197183, 47742, 409254, 349724, 378369, 276649, 376908, 414988, 307616, 121483,
    287942, 91388, 350977, 340323, 232482, 427241, 235211, 77278, 60667, 121707, 358899, 398544,
    77605, 285223, 134230, 24772, 77676, 356484, 91967, 381608, 398588, 301339, 222362, 92084,
    225867, 169339, 316002, 308187, 134786, 25283, 411733, 142588, 326486, 160340, 409740, 138326,
    308304, 324764, 204681, 249432, 298287, 138365, 141705, 278982, 216980, 407773, 333425, 25662,
    420221, 107740, 277381, 239071, 265744, 233084, 135334, 175210, 407423, 384380, 409772,
    281442, 138474, 345979, 420841, 138493, 265809, 271259, 395933, 138541, 432662, 135514,
    239238, 418547, 233198, 395673, 204727, 176775, 402629, 141810, 100355, 319241, 226170,
    208433, 239304, 100459, 314764, 138666, 298772, 93673, 337100, 277730, 122862, 302925, 205209,
    429947, 266225, 226412, 419302, 386693, 334238, 421906, 337158, 128458]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [48100, 93888, 34316, 26610, 34351, 160677, 48119, 98, 78782, 69659, 37543, 93954, 93969,
    205398, 100652, 34401, 37561, 94274, 310127, 161242, 280292, 45206, 103014, 64505, 112224,
    129689, 300210, 150256, 26732, 282296, 470, 107835, 142056, 26994, 79285, 125130, 107092,
    26868, 39362, 138, 44579, 286008, 768, 44634, 142100, 136264, 199226, 66957, 78989, 322436,
    376023, 103111, 94146, 94850, 169477, 61554, 27192, 68244, 94465, 142818, 365063, 66372,
    34612, 49856, 221081, 150603, 48257, 123099, 186577, 271366, 10764, 12287, 2298, 67004,
    211526, 221974, 334896, 39480, 11461, 553, 186641, 70886, 42645, 63709, 12083, 369109, 243580,
    49472, 27597, 100760, 127347, 68477, 64777, 128709, 1181, 129903, 1821, 163773, 11286, 287448,
    827, 177406, 11697, 198150, 68525, 53903, 1804, 129918, 169234, 268073, 260967, 13432, 294442,
    70589, 12179, 12194, 129520, 282176, 287236, 53878, 54070, 49613, 70562, 28273, 260899,
    351616, 244192, 293225, 199809, 199841, 167039, 163389, 52986, 229444, 270905, 81350, 104906,
    267023, 46373, 164169, 147616, 136745, 130471, 128687, 14979, 229503, 294766, 83148, 262053,
    340998, 152434, 66573, 83660, 200555, 85767, 218388, 222673, 177448, 247148, 104745, 95326,
    12209, 268251, 95330, 95245, 150817, 196130, 11495, 115768, 123256, 64898, 267680, 104634,
    255689, 95711, 378818, 200059, 302511, 189674, 116677, 38006, 269633, 211641, 29693, 198530,
    30928, 16417, 96506, 71427, 139040, 116762, 167369, 96650, 262326, 308999, 131640, 218278,
    84518, 101981, 14436, 268630, 143886, 16559, 290922, 291654, 304772, 140408, 300132, 181415,
    362150, 341020, 294598, 73718, 30145, 96947, 179564, 429393, 4904, 62378, 333771, 149299,
    179400, 85198, 98246, 199951, 206813, 248057, 143654, 378425, 294995, 220562, 228069, 51253,
    127686, 290258, 396700, 194403, 56518, 191095, 310370, 213491, 427970, 110499, 419449, 302063,
    120453, 225223, 366154, 381096, 379227, 416948, 399150, 241678, 314199, 370184, 91025, 102853,
    384113, 177219, 278672, 418035, 121374, 372380, 234586, 232498, 292784, 425623, 363645,
    366836, 185442, 48030, 239223, 384448, 149824, 334819, 333545, 343075, 329514, 357667, 160553,
    160588, 106897, 61510, 331313]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 3, -4) (1, 1, 0) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat :=
  [69615, 100632, 78906, 26689, 94327, 247940, 100741, 303752, 115651, 179221, 34361, 38845,
    189262, 125634, 128573, 114849, 287210, 402481, 112315, 39067, 248572, 11828, 70483, 45275,
    130276, 29819, 365498, 169994, 136331, 35022, 97326, 70541, 205707, 162035, 11899, 70254,
    116045, 272635, 151482, 181290, 327209, 304746, 112481, 229976, 252920, 179423, 144431,
    109956, 16077, 315574, 182017, 249627, 76634, 396256, 91183, 276780, 184915, 138587, 226121,
    408356]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, 7, -8) (1, 1, 0) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [48128, 100632, 26689, 78906, 178919, 34361, 38845, 94135, 48478, 94327, 235259, 78866, 179221,
    115651, 292405, 965, 45275, 68351, 148671, 97326, 11845, 39067, 26654, 26768, 123060, 287210,
    248572, 43943, 70483, 299959, 266967, 300418, 29819, 37586, 260733, 103268, 35022, 269629,
    70541, 11828, 205707, 11075, 11899, 53809, 70254, 116045, 62133, 211842, 181290, 181307,
    29959, 327209, 169994, 229976, 179423, 144431, 16077, 315574, 171572, 249627, 357882, 419625,
    315311, 368034, 226121, 408356]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, 5, -8) (1, 1, 0) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [69615, 114804, 100632, 48461, 26689, 108714, 78970, 247940, 37526, 100819, 34361, 128573,
    26740, 189262, 125634, 160872, 114849, 103268, 112315, 94666, 287210, 97326, 95020, 1219,
    11845, 45273, 299959, 130276, 94258, 300282, 162035, 299200, 317676, 327209, 304746, 169994,
    229976, 105768, 252920, 212655, 40441, 181718, 16147, 97146, 249627, 368034, 399205, 252645,
    226121, 408356, 284487, 106918]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, 7, -8) (1, 1, 0) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [114804, 37526, 38845, 78970, 69751, 94327, 10417, 235259, 124487, 260733, 292405, 248572,
    94666, 37586, 189262, 287210, 103268, 148671, 97326, 94258, 11845, 266530, 293987, 377302,
    299959, 266967, 82186, 29819, 196178, 170473, 217729, 95106, 1447, 115886, 70541, 229285,
    254465, 190325, 81022, 167044, 299200, 13962, 40704, 71446, 181290, 272988, 169994, 112489,
    98020, 68740, 229976, 252920, 179423, 40441, 109956, 317732, 16077, 97146, 315574, 178409,
    418692, 171572, 351264, 413323, 368034, 91183, 193095, 385814, 319993, 204984]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, 5, -8) (1, 1, 0) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [93888, 34361, 34351, 160677, 48119, 34316, 98, 78782, 34401, 37543, 38845, 300210, 63112,
    45206, 42943, 94135, 235251, 94327, 42569, 79163, 129689, 161242, 282296, 260733, 10419,
    10128, 470, 123099, 38951, 37561, 10156, 768, 27236, 107092, 44634, 49241, 34612, 198422,
    292405, 260807, 322436, 10848, 248600, 27915, 248572, 148671, 138, 286008, 168392, 27506,
    128709, 61564, 142100, 199226, 186577, 271366, 94561, 321384, 63709, 70044, 222485, 10764,
    2298, 10977, 268096, 289956, 37893, 150602, 49472, 37586, 107835, 303824, 64777, 189538, 1465,
    12053, 129918, 211526, 11845, 965, 293987, 48257, 78892, 70670, 282176, 1804, 1752, 364363,
    142828, 35022, 217729, 69443, 158394, 42645, 142186, 49613, 115768, 123258, 67004, 95405,
    12083, 169234, 11286, 266530, 112222, 334896, 127347, 68477, 12209, 35199, 49957, 412986, 959,
    101034, 365063, 111826, 27597, 299959, 104906, 62245, 267023, 71924, 243826, 104745, 268251,
    1181, 128735, 115886, 43943, 49928, 177301, 268073, 13432, 81194, 28784, 321984, 311540,
    266967, 294442, 272472, 151370, 177406, 71446, 136745, 29819, 248929, 181290, 167369, 96650,
    229503, 143188, 84495, 165868, 83148, 200555, 12187, 35036, 95106, 95330, 34884, 30723,
    150817, 54070, 205707, 267841, 217755, 38006, 220475, 340043, 123556, 45313, 282730, 193660,
    2619, 13761, 38228, 71810, 29695, 95786, 151349, 208930, 40718, 130505, 73093, 271408, 308999,
    96742, 16559, 73367, 304772, 97887, 112489, 362150, 152434, 98020, 164629, 66573, 170473,
    337418, 331713, 348697, 4904, 369544, 85198, 212401, 177448, 247148, 179423, 98246, 17443,
    392921, 206813, 97146, 55496, 273638, 12287, 70541, 61781, 196130, 254465, 267680, 68566,
    12631, 116677, 248905, 29502, 364368, 254698, 314983, 243731, 71298, 12442, 2145, 52986,
    270905, 38273, 16417, 101862, 201213, 139040, 130471, 116005, 261258, 54557, 29854, 31024,
    272900, 170768, 261923, 96719, 151626, 176100, 84518, 83120, 97721, 16542, 16612, 284853,
    110147, 300132, 181415, 113169, 98006, 206668, 68740, 186943, 131056, 273499, 179564, 67298,
    162321, 218114, 309231, 178171, 46595, 186605, 179400, 181144, 132554, 110326, 317732, 149329,
    281073, 248057, 31900, 143654, 228069, 315574, 178409, 84308, 317879, 396690, 430146, 348829,
    329680, 18344, 426589, 418692, 133024, 303313, 171572, 419627, 191095, 202020, 213491, 427970,
    191288, 362714, 259585, 186622, 305990, 214122, 98916, 270279, 269082, 423216, 224408, 74821,
    162482, 433786, 409562, 254146, 245251, 394658, 354055, 398001, 423628, 360648, 428001,
    202914, 409912, 428221, 359812, 224880, 33112, 322326, 58993, 429596, 125377, 33258, 411493,
    415855, 59308, 76202, 219420, 302063, 120453, 228735, 413665, 90394, 343591, 370184, 380896,
    9187, 391939, 99731, 430452, 361840, 368034, 215920, 177229, 184725, 312662, 342457, 385816,
    370309, 234586, 276780, 232498, 373259, 411650, 330651, 185064, 219683, 160183, 276897,
    265237, 368083, 134462, 426253, 425607, 25694, 106799, 138432, 265760, 289829, 319993, 139235,
    100296, 265911, 52352, 61249, 343048, 308666, 93420, 277604, 406807, 343075, 239401, 106897,
    235006, 205350, 329609]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 1, -4) (1, 1, 0) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat :=
  [48100, 41, 26610, 69637, 100632, 178919, 43562, 310127, 103014, 100652, 93954, 280292, 293762,
    78906, 48478, 93969, 78866, 64505, 150256, 27257, 114863, 68525, 11899, 142077, 186641, 94850,
    260920, 287236, 39067, 26654, 26732, 66957, 1283, 129903, 1821, 49650, 163773, 221081, 11559,
    222588, 70483, 70254, 50875, 26768, 123060, 68244, 553, 179221, 95245, 268474, 68531, 28273,
    11075, 827, 53809, 116045, 200059, 268289, 211842, 147616, 181307, 14979, 152225, 95942,
    294766, 131640, 268630, 50730, 341020, 55063, 333771, 51253, 389764, 18402, 352115, 357882,
    400604, 295867, 315311, 365152, 128216, 366154, 413323, 372380, 370344, 289811]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, 3, -8) (1, 1, 0) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [41, 69637, 93950, 102994, 26610, 178919, 43562, 293762, 100740, 78906, 303753, 123060, 376023,
    42541, 142077, 27864, 79473, 26925, 43709, 553, 26654, 157817, 94085, 39274, 377, 78866,
    27257, 94062, 268474, 39318, 163754, 35951, 1283, 129903, 222588, 70254, 26768, 94261, 179221,
    115778, 49650, 53809, 164799, 64754, 260920, 49870, 70698, 44593, 124917, 70562, 303703,
    11075, 235467, 116045, 375434, 139382, 142886, 35527, 36259, 217777, 272671, 261112, 181307,
    81542, 211906, 250322, 152225, 73282, 378858, 50875, 55063, 30198, 132303, 304906, 49020,
    250581, 17606, 74022, 206174, 51253, 5284, 357882, 315311, 420016, 291755, 388456, 289068,
    419516, 306937, 403610, 370344, 289811, 395515]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, 1, -8) (1, 1, 0) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [48100, 26610, 114804, 69659, 93954, 100652, 103014, 78906, 310127, 78989, 43562, 64505, 42541,
    280292, 78970, 376023, 112224, 150256, 103111, 39480, 26868, 94850, 1821, 221081, 94799,
    94274, 338053, 66957, 205679, 553, 377, 186641, 49856, 1283, 163773, 221974, 827, 260967,
    147616, 40730, 14979, 26732, 68244, 287236, 95245, 129903, 28273, 235467, 229285, 291560,
    116762, 128687, 137064, 131640, 268630, 378859, 262053, 212537, 85767, 62378, 333771, 252920,
    212655, 51114, 304619, 310295, 16077, 378425, 5284, 18402, 357882, 128216, 314199, 413323,
    102853, 396256, 193095, 363645, 384448, 334819, 333545, 204984, 357667, 160588]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [48100, 41, 26610, 43562, 93954, 100652, 94085, 157817, 100677, 42541, 303753, 150256, 27864,
    376023, 94465, 338053, 53620, 94799, 26654, 123060, 298960, 26768, 161256, 553, 10936, 53809,
    48884, 100740, 35951, 1283, 129902, 49650, 38052, 26732, 186641, 169477, 35393, 40533, 199232,
    168458, 95245, 1639, 64898, 68535, 95547, 235467, 30749, 142886, 217777, 200249, 291560,
    235715, 198534, 40730, 261112, 181307, 211906, 411229, 118040, 212537, 30198, 132303, 333771,
    17606, 18402, 357882, 262994, 315311, 275924, 399067, 76225, 128216, 166197, 215567, 413323,
    51747, 370344, 160588, 106925]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [48100, 93888, 69615, 114804, 34316, 26620, 34351, 160677, 98, 78782, 37526, 93954, 100652,
    34712, 94164, 48461, 78970, 125130, 37561, 310127, 69751, 61564, 34401, 64505, 103014, 94045,
    161242, 45204, 79163, 38951, 150256, 26868, 26740, 103254, 280292, 235259, 271366, 10764,
    94146, 44579, 189262, 208527, 376023, 94666, 205679, 160872, 186641, 369117, 11461, 48257,
    221081, 79809, 222588, 365063, 11617, 285986, 161256, 553, 115886, 260967, 303057, 94258,
    94638, 103338, 48592, 95334, 63270, 28126, 95411, 163773, 299959, 62267, 266997, 30695,
    150728, 11123, 49893, 282176, 12240, 300353, 95245, 62107, 196130, 67000, 53903, 284686,
    61829, 196565, 201558, 190333, 256039, 138777, 167044, 266967, 163389, 2843, 29693, 104906,
    103346, 82186, 95811, 147616, 128687, 72187, 317676, 196178, 186605, 187132, 85198, 290100,
    212655, 177448, 381391, 113537, 66478, 70589, 103489, 70886, 95326, 35393, 42645, 1447,
    150817, 189538, 123256, 64898, 1852, 244192, 38142, 270057, 221454, 282381, 217755, 415795,
    208221, 96212, 269633, 211645, 299200, 261181, 248213, 279614, 13962, 12442, 52986, 200205,
    367343, 129179, 72972, 198534, 46373, 206527, 127004, 116762, 13339, 167369, 209599, 272988,
    71479, 103467, 127813, 104954, 158708, 131640, 153120, 152276, 195840, 378859, 72405, 262053,
    340998, 72419, 273407, 112489, 288203, 294598, 229976, 201382, 369544, 218134, 85205, 105165,
    96046, 83864, 132423, 252920, 177467, 40441, 346301, 304619, 299588, 233812, 4948, 97146,
    248057, 113534, 129375, 193827, 131437, 220562, 228069, 143726, 137690, 223523, 396700,
    290934, 356861, 98464, 18393, 194403, 418692, 56518, 213046, 98601, 249627, 125319, 262664,
    411057, 399067, 89809, 235068, 302063, 76225, 376750, 351264, 384725, 368034, 347690, 204058,
    418035, 193095, 77150, 276726, 372380, 160141, 160147, 196385, 297735, 100011, 373276, 351493,
    279091, 252645, 430253, 308666, 253525, 329514, 26183, 160553, 160588, 356692, 61510, 205350,
    136194, 331313]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [34361, 69646, 100819, 48119, 108714, 26689, 69659, 282296, 247940, 44634, 35174, 103268, 53578,
    322436, 125634, 772, 179218, 54070, 79743, 93969, 123099, 142056, 128573, 34612, 287210,
    12287, 49613, 2298, 1219, 49472, 81350, 68477, 12179, 35950, 269900, 1821, 162035, 1804,
    11845, 11952, 39480, 130276, 4043, 262326, 84518, 102007, 304746, 169994, 98038, 66573,
    105768, 222673, 179400, 247148, 181156, 320797, 120453, 306897, 155321, 99375, 121374, 385814]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 7, -8) (1, 1, 0) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [205398, 69659, 48119, 282296, 78989, 44634, 142100, 142056, 79285, 322436, 63709, 124487,
    107018, 768, 34612, 248572, 12287, 123099, 107835, 12187, 54070, 49613, 2298, 49472, 81350,
    132554, 206126, 37586, 68477, 49856, 128709, 287236, 1181, 53878, 70541, 1821, 303703, 1804,
    11845, 39480, 50526, 46409, 294764, 84518, 98038, 66573, 222673, 179400, 281073, 55496,
    131371, 320797, 155321, 225223, 177219, 121374, 343075, 357667]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 5, -8) (1, 1, 0) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [34361, 69646, 38934, 100819, 78873, 48117, 108714, 69659, 107018, 247942, 35174, 179218,
    125634, 79743, 93969, 142056, 128573, 287210, 49613, 1219, 12265, 11956, 81350, 85287, 94109,
    12179, 49856, 35950, 115923, 287236, 269900, 1821, 162035, 236363, 130276, 351038, 308900,
    379815, 50526, 262326, 14389, 102007, 4310, 179400, 187137, 247148, 181156, 84004, 248020,
    198801, 320797, 306897, 99375, 340764]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 7, -8) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [69646, 38934, 78873, 48117, 94561, 107018, 179218, 10798, 35174, 63165, 79743, 247974, 11653,
    124487, 123099, 11952, 28201, 37586, 34777, 34614, 291514, 1219, 205510, 17601, 163754, 12187,
    49856, 35951, 63289, 142186, 162035, 2298, 37782, 11942, 147328, 186703, 50526, 357222,
    261107, 280380, 294764, 84518, 14389, 102007, 351913, 167477, 66573, 187137, 132554, 84004,
    248020, 421983, 306897, 128217, 99375]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 5, -8) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [48100, 114804, 26610, 48119, 78782, 98, 37526, 93954, 100652, 10091, 78806, 10128, 42541,
    125130, 161242, 235259, 161299, 124487, 107018, 69795, 26792, 37586, 10417, 61564, 260733,
    470, 161256, 94465, 10466, 150256, 115596, 45206, 136376, 49387, 285644, 292405, 107171,
    34614, 148671, 53620, 42579, 27915, 249491, 79372, 298960, 94561, 266530, 180243, 123099,
    338053, 248572, 939, 269967, 282296, 186591, 10764, 48592, 67000, 1467, 376023, 107092,
    163754, 39879, 139361, 222588, 49472, 553, 199226, 186641, 282176, 42645, 161814, 959, 229285,
    28201, 303057, 70670, 142186, 2298, 28126, 1752, 160717, 27597, 35036, 35951, 158082, 115886,
    63709, 94638, 66431, 12209, 64898, 303703, 49957, 1800, 169234, 299959, 1852, 38142, 13430,
    151370, 217729, 95245, 95405, 101624, 53916, 284686, 267680, 217755, 415795, 269633, 62176,
    82186, 210988, 40730, 136745, 200313, 167369, 72187, 198382, 63399, 83660, 250694, 187132,
    331705, 12187, 69443, 95334, 30723, 70541, 196130, 123258, 95547, 112369, 136451, 64960,
    30749, 200044, 190325, 405457, 81022, 54196, 189692, 272571, 112348, 66413, 266967, 12442,
    272485, 186703, 268335, 67197, 14201, 350475, 40704, 272207, 147616, 139040, 357222, 101434,
    116762, 229654, 71479, 14319, 158708, 320689, 84518, 124735, 72401, 317676, 250476, 65220,
    43185, 14475, 5478, 5503, 341147, 380026, 83639, 5550, 113343, 167212, 55225, 31521, 38052,
    179564, 69070, 309195, 163251, 319535, 190264, 85205, 212655, 51114, 179423, 132554, 149329,
    4948, 139173, 103489, 35393, 150963, 54042, 123543, 211585, 147328, 193549, 167039, 2159,
    129179, 16417, 14912, 201139, 208930, 136681, 201203, 71427, 96540, 54560, 66520, 48366,
    13339, 223320, 411229, 153120, 195840, 151677, 17900, 83272, 340999, 118040, 72419, 273407,
    112489, 362150, 166853, 66573, 212537, 205970, 113247, 105610, 365519, 73800, 181044, 333758,
    67054, 113360, 15559, 68740, 365466, 131070, 136870, 229761, 102239, 218114, 313125, 266816,
    62378, 333771, 309231, 178170, 330369, 17288, 178185, 15890, 252920, 304611, 310295, 143640,
    97146, 152987, 65765, 387149, 378425, 290258, 41312, 396700, 139561, 290934, 288392, 18402,
    418692, 56518, 303313, 362483, 431341, 98601, 171572, 147990, 357882, 125319, 201770, 5982,
    18994, 355528, 201917, 357945, 344450, 249077, 341582, 133437, 237549, 110482, 86815, 32137,
    145381, 419967, 114136, 145745, 293144, 422074, 223927, 415791, 188756, 219018, 254113,
    209998, 399067, 235060, 426988, 120453, 225223, 420935, 178565, 395414, 353241, 399168,
    232054, 421793, 374429, 413323, 409174, 51747, 99731, 197378, 312556, 368034, 204058, 396258,
    24007, 193095, 156355, 219567, 394427, 373276, 347804, 185195, 204475, 410629, 61000, 204624,
    345891, 378631, 92811, 216926, 135161, 135226, 350737, 322175, 364281, 106799, 381158, 138432,
    289829, 356634, 135488, 384448, 52426, 333545, 61249, 343048, 204984, 351515, 404809, 93515,
    343075, 422515, 160588, 217390, 106897, 356692, 205350]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [93888, 34316, 160677, 34401, 34351, 37561, 34712, 103014, 300210, 310127, 64505, 38845, 38951,
    79285, 322436, 136264, 94274, 79163, 138, 94327, 271366, 78970, 44579, 26732, 26868, 768,
    142100, 221081, 11557, 48257, 189262, 94666, 293987, 280292, 44634, 53878, 129918, 235467,
    205671, 39480, 11461, 62267, 94258, 11123, 300353, 63270, 54070, 163773, 260967, 103338,
    103346, 177406, 128687, 294764, 140491, 55982, 17208, 68244, 66478, 142818, 12287, 150728,
    128709, 287236, 1447, 150817, 12083, 221974, 11286, 377302, 244192, 267841, 208221, 52986,
    29693, 104906, 72972, 198534, 127004, 46409, 229503, 127813, 131640, 83148, 291654, 196178,
    262053, 85767, 162306, 170473, 218388, 4904, 149299, 369544, 218134, 177448, 247148, 177467,
    84004, 206126, 281073, 55496, 143654, 315121, 220562, 228069, 430146, 133024, 213046, 223852,
    419627, 191095, 213491, 427970, 110499, 89809, 302063, 375041, 177219, 418035, 385814, 24377,
    160147, 196385, 100011, 425623, 265760, 363645, 308666, 220032, 331313]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 3, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [93888, 34316, 26627, 37543, 43562, 34401, 160677, 34351, 34383, 37561, 38951, 38845, 79163,
    10798, 45757, 322436, 138, 79285, 29273, 293987, 48257, 358, 11286, 195808, 100677, 286008,
    142100, 64777, 1283, 299112, 235467, 108319, 44634, 95106, 53878, 54070, 12053, 1235, 412986,
    71810, 236496, 177406, 248929, 181307, 178341, 17443, 55496, 142828, 12287, 125641, 168458,
    195350, 310438, 150817, 266485, 12083, 267841, 239787, 198534, 270754, 130005, 71446, 31024,
    130503, 73093, 271408, 229503, 31182, 302367, 73367, 98020, 209259, 170473, 162321, 312211,
    369544, 281073, 143654, 388273, 315121, 315574, 112868, 317879, 430146, 133024, 379782,
    191095, 202020, 213491, 275924, 89809, 302063, 76225, 361840, 247523, 184725, 353347, 385816,
    60610, 425607, 25694, 406807, 363735, 329609, 169144]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 1, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [93888, 34316, 48461, 34351, 78873, 34712, 94045, 103014, 35174, 38934, 112224, 233536, 310127,
    300210, 10798, 94274, 79163, 52610, 221081, 63165, 136264, 138, 38951, 78970, 94146, 27192,
    43741, 179218, 94666, 247974, 11569, 48257, 69751, 26870, 260777, 139949, 11617, 280292, 358,
    189262, 11123, 49909, 158267, 11557, 293987, 11942, 103338, 94258, 68244, 300353, 291514,
    62107, 205671, 377302, 294125, 139383, 52986, 62267, 95811, 261107, 128687, 401975, 12195,
    268223, 97326, 279574, 1447, 150817, 37909, 27960, 1235, 79746, 11461, 260967, 3749, 244192,
    196565, 217777, 211845, 13962, 104906, 287801, 130503, 270915, 272988, 127813, 294764, 168930,
    302367, 351913, 31622, 149299, 273236, 84004, 233812, 248020, 248057, 152994, 228069, 98464,
    273864, 397563, 334654, 282874, 223852, 145367, 275924, 89809, 302063, 215247, 99375, 341987,
    386599, 247523, 418035, 24377, 160147, 196385, 329085, 425623, 363645, 287188, 414674, 308666,
    383343, 26183, 61510, 169144]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 3, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [93888, 26627, 34351, 78873, 38934, 34383, 103014, 138, 35174, 310127, 298915, 233536, 52610,
    10798, 63165, 49241, 136264, 308, 78970, 43741, 29273, 228052, 38845, 142100, 179218, 247974,
    11569, 260761, 260777, 11123, 293987, 235467, 205510, 48257, 11617, 78892, 358, 189262,
    299112, 158267, 39866, 195808, 108319, 3749, 322471, 100677, 44634, 161491, 1283, 168458,
    279574, 291514, 195350, 260967, 200060, 206298, 81345, 112357, 168930, 401975, 55982, 388273,
    286008, 142818, 64798, 287242, 125641, 136928, 310438, 12040, 208843, 311097, 266485, 27960,
    1235, 79746, 375259, 114942, 199850, 217777, 113062, 270915, 127813, 294764, 31182, 302367,
    110135, 73367, 50767, 143950, 351913, 170473, 177467, 273236, 84004, 5074, 141037, 113618,
    133024, 379782, 334654, 144821, 274043, 244843, 313393, 223951, 145919, 275924, 309923,
    417310, 247523, 376877, 418035, 353347, 289695, 423592, 414674, 308660, 61510, 169144]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 1, -8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [48117, 93950, 126914, 78782, 34383, 43606, 61554, 63112, 138, 34638, 27078, 235251, 38845,
    94215, 107018, 42541, 10232, 205426, 35174, 242108, 78892, 48884, 308, 10128, 155, 45719,
    34522, 34667, 94183, 44580, 286008, 163754, 303753, 10156, 44634, 34459, 26994, 69762, 10379,
    42569, 39274, 161322, 38876, 79003, 94465, 157885, 553, 103034, 26884, 34444, 470, 208132,
    28310, 27660, 637, 640, 43649, 226479, 127386, 94594, 104123, 292405, 199226, 217517, 27708,
    195227, 222485, 248600, 128523, 161400, 100878, 272265, 287372, 94962, 109269, 27915, 94561,
    100885, 193399, 70146, 338040, 70306, 150526, 158031, 95405, 353841, 228052, 79904, 939,
    49472, 193409, 103221, 139361, 959, 293987, 235467, 49525, 160717, 53865, 80078, 48257,
    299959, 63709, 208843, 94799, 376023, 136297, 80139, 139985, 70670, 35852, 70531, 44074,
    43943, 49928, 281645, 196429, 100978, 64754, 299112, 79646, 205707, 115768, 243580, 35438,
    189131, 44593, 61781, 260894, 266485, 125661, 142828, 35951, 158236, 64884, 70725, 1467,
    176009, 1752, 169234, 95330, 129902, 284661, 80631, 1377, 125641, 140313, 34884, 29273, 1639,
    70592, 163786, 1146, 226557, 1800, 95245, 30723, 2298, 205828, 39866, 286161, 70766, 30716,
    104745, 95106, 163826, 64949, 1283, 95362, 13430, 127696, 13532, 325017, 248905, 142886,
    82011, 217777, 169681, 2159, 272485, 95786, 169741, 50554, 240992, 73040, 96540, 31024,
    242428, 35385, 80346, 407609, 218186, 243334, 322471, 103551, 12608, 177385, 375259, 405465,
    198503, 169860, 189700, 249513, 205713, 303668, 185782, 113062, 375665, 151370, 177406,
    198534, 107937, 168503, 130005, 83037, 167314, 40690, 40704, 272842, 312858, 139040, 136745,
    163559, 50574, 357222, 38366, 101434, 54938, 50581, 270809, 36358, 14249, 243297, 169806,
    181307, 73093, 223312, 269911, 64960, 272517, 222036, 123543, 68566, 190333, 29436, 64128,
    228160, 193531, 200895, 2523, 140068, 80726, 253943, 195678, 269633, 253873, 222781, 368886,
    67093, 294180, 13761, 38230, 44131, 84382, 71810, 243984, 13985, 38273, 35603, 338102, 82354,
    209560, 288275, 201203, 181248, 48366, 206553, 103720, 97640, 54957, 96650, 168565, 54598,
    209231, 117483, 29888, 261906, 16534, 163185, 102020, 327214, 212306, 163215, 4571, 248247,
    211585, 29346, 35473, 272571, 414025, 247855, 66413, 81118, 229410, 28784, 254698, 67117,
    169174, 95740, 163929, 243731, 71773, 63351, 128792, 82186, 284714, 201669, 337860, 270754,
    389022, 235728, 236455, 95913, 217701, 268584, 109003, 83059, 97704, 84501, 299524, 84518,
    378858, 226889, 50697, 137152, 16559, 151689, 107419, 16629, 317672, 268662, 50767, 97887,
    74423, 140746, 143969, 229077, 223002, 262071, 82625, 223437, 16736, 18010, 3172, 55063,
    218325, 137380, 15363, 181017, 190180, 14534, 5550, 4692, 113360, 132147, 312982, 30246,
    313125, 261425, 53170, 56114, 51114, 31696, 253990, 40434, 267176, 85401, 96074, 109064,
    313049, 109977, 51213, 96085, 84166, 312941, 17714, 3646, 131550, 31941, 49844, 201530,
    350902, 152113, 149405, 330000, 163965, 211060, 268124, 340043, 123556, 179390, 206377,
    200121, 223179, 50435, 35527, 126059, 343932, 2853, 84404, 82502, 273366, 185949, 84495,
    113124, 302328, 159207, 327364, 190033, 130709, 212283, 83272, 143257, 31217, 73367, 304446,
    53084, 125885, 131910, 72442, 299540, 73560, 98006, 130838, 147747, 110166, 310468, 117782,
    273446, 285749, 190167, 15388, 288219, 118089, 252796, 365519, 132060, 267067, 294839, 41102]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [243944, 51003, 181044, 194222, 255949, 55191, 243956, 194264, 240733, 105702, 236274, 179564,
    170473, 151926, 55982, 259767, 36638, 375456, 152734, 56454, 152002, 266816, 164672, 85797,
    62376, 241423, 85145, 319415, 96028, 309057, 40400, 31686, 179423, 98242, 164396, 29178,
    293689, 132554, 320678, 424250, 226519, 223451, 136902, 206813, 148717, 229626, 17539, 4961,
    84111, 161629, 164799, 229093, 126390, 363980, 137674, 305014, 31908, 376096, 126405, 346822,
    16308, 36856, 112868, 178419, 379414, 261142, 364368, 71285, 71703, 243646, 137052, 164492,
    220529, 188457, 44256, 40266, 98020, 248945, 209232, 115124, 206643, 151780, 280417, 68740,
    186943, 30174, 96947, 30198, 136870, 162321, 261751, 309231, 259723, 374456, 36738, 55313,
    186605, 190264, 330369, 278046, 15940, 30365, 65253, 250710, 65733, 72662, 105821, 270981,
    171126, 212131, 117927, 74167, 41312, 312254, 396690, 391284, 123938, 392146, 18402, 390397,
    330294, 190817, 188619, 133024, 171517, 268805, 144802, 141172, 341303, 392283, 230200,
    258536, 427084, 312281, 230345, 251076, 267232, 320803, 334979, 244594, 337671, 331816, 67642,
    240452, 240821, 201859, 221654, 417773, 355528, 357945, 374701, 68840, 6141, 56959, 295614,
    256293, 237507, 213409, 331867, 402030, 423149, 309453, 148115, 288630, 148132, 57013, 313349,
    6298, 86821, 191095, 19311, 335949, 262994, 313393, 86974, 274369, 182321, 305504, 6629,
    237690, 194567, 312341, 213609, 424273, 195578, 374470, 188710, 337193, 429976, 353949,
    422074, 319726, 223951, 357551, 332072, 114238, 416891, 336008, 344809, 410114, 219005,
    422286, 395166, 62588, 244999, 148302, 133873, 325347, 237838, 394315, 234238, 305942, 354996,
    350550, 57777, 371283, 188121, 259585, 357599, 305990, 306033, 270277, 351767, 162425, 389051,
    361671, 408577, 219142, 74726, 296226, 286726, 403262, 416039, 420296, 224464, 352575, 129232,
    128033, 292659, 87967, 280952, 343309, 360564, 288936, 196915, 341677, 88113, 358278, 253173,
    167762, 166509, 154035, 403295, 349227, 415286, 338456, 114299, 424344, 306258, 296488,
    365363, 119305, 344943, 316368, 291419, 110697, 381981, 21099, 45656, 400460, 410163, 258798,
    256819, 381048, 245434, 67853, 397509, 388532, 108587, 377608, 172627, 7533, 306402, 21459,
    346508, 367756, 89338, 51513, 347185, 300030, 186968, 363120, 374988, 363167, 376647, 394783,
    328299, 417544, 89549, 278470, 249874, 22522, 51592, 328347, 89579, 194856, 275900, 385707,
    418919, 231872, 192496, 243260, 377708, 245768, 402846, 249926, 275924, 219420, 360827,
    235068, 128184, 76225, 228735, 225223, 347343, 332875, 347353, 155333, 306964, 416612, 397148,
    248099, 120591, 394963, 414395, 281225, 161691, 417958, 391893, 426942, 22994, 128281, 90394,
    238284, 90441, 405114, 343591, 184196, 326173, 336436, 90481, 337757, 412868, 241674, 264482,
    287631, 240875, 161696, 289395, 412586, 417616, 291942, 9019, 168090, 369095, 269285, 59903,
    264583, 334530, 269309, 195039, 276301, 301176, 259660, 370148, 169068, 90781, 307314, 9187,
    51747, 215773, 232148, 393622, 99731, 234495, 207615, 9376, 393590, 409210, 375627, 358830,
    203885, 321809, 351586, 264826, 349691, 387221, 318713, 312556, 381498, 343912, 382292,
    156268, 394007, 257595, 377760, 396249, 246349, 121313, 312658, 378369, 24080, 427205, 156355,
    385816, 225538, 324457, 246380, 403610, 339498, 232418, 330106, 314357, 297757, 402999,
    371014, 42075, 180152, 91574, 265105, 216334, 406565, 349917, 297884, 246558, 302415, 124854,
    424958, 406902, 353435, 398431, 219712, 106706, 301296, 121911, 377805, 349947, 24944, 269382,
    92084]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -1, -2) (1, 1,
  0) c22c450 = m22c450 := by decide +kernel
private noncomputable def c22c900 : List Nat :=
  [169339, 160248, 342669, 326232, 278798, 78026, 292941, 228858, 225942, 42278, 78118, 403842,
    299911, 42298, 371533, 252352, 124296, 350063, 265504, 403877, 298159, 241046, 146523, 403917,
    146531, 260531, 387551, 204475, 377034, 410629, 424538, 319939, 134946, 319004, 259027,
    238911, 135080, 345891, 342937, 314635, 378683, 384344, 216926, 366721, 92847, 345924, 61112,
    432359, 92882, 157127, 107730, 290719, 425607, 239057, 138432, 308375, 319993, 384380, 62866,
    265799, 345965, 407790, 138493, 333471, 407468, 157254, 138500, 146821, 350878, 265911,
    235977, 146849, 356634, 135488, 135514, 52352, 357417, 204756, 208623, 93305, 217188, 350781,
    233307, 406807, 239304, 217232, 217274, 175495, 93515, 343075, 321868, 329502, 266069, 210655,
    333628, 378098, 426280, 93585, 298696, 61340, 226307, 281362, 308756, 106897, 106925, 226387,
    141978, 429945, 240357, 185610, 329938, 43510, 277785, 147061, 168305, 378733, 136176, 337158]
private theorem eq22c900 : m22c450 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -1, -2) (1,
  1, 0) c22c900 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -1, -2) (1, 1, 0)
  ((c22c0 ++ c22c450) ++ c22c900) = m22 := (fastChain (fastChain eq22c0 eq22c450) eq22c900)
private noncomputable def c23 : List Nat :=
  [41, 102994, 53383, 285603, 34401, 66778, 43562, 9985, 37543, 160677, 34361, 195208, 26654,
    69667, 34497, 10091, 124440, 314898, 27270, 123099, 123060, 208152, 49277, 69727, 27236, 239,
    37586, 293783, 235277, 34467, 43595, 34612, 26768, 107171, 115417, 94261, 260733, 266450,
    94085, 310417, 45181, 129678, 79112, 45353, 10280, 49255, 129689, 100734, 346685, 94135,
    403191, 10414, 10419, 27506, 279884, 68270, 94537, 299044, 364363, 49509, 27864, 179929,
    168392, 408047, 53595, 70184, 115453, 79195, 222457, 266383, 321384, 39233, 123258, 43709,
    250110, 199232, 272403, 233568, 108319, 70589, 61730, 49957, 158952, 11286, 193485, 235415,
    242278, 53636, 147245, 12187, 115778, 158394, 11372, 70405, 205582, 176829, 64777, 54060,
    260920, 217729, 12209, 12236, 1181, 125696, 80371, 208198, 187052, 70394, 108829, 94897,
    186577, 28489, 69443, 101208, 128735, 28178, 142186, 150817, 124917, 299084, 68535, 158415,
    39649, 49650, 166355, 367382, 35022, 70698, 233644, 101557, 320577, 293038, 80234, 80427,
    103389, 369135, 81180, 314983, 294442, 206487, 268170, 304258, 301793, 129328, 272671, 244216,
    103744, 243826, 170317, 149196, 337605, 179522, 55496, 315574, 206174, 260835, 103290, 12003,
    125765, 300570, 79951, 158287, 70980, 151034, 303703, 49997, 104769, 46151, 375434, 139382,
    45313, 81194, 43035, 167273, 304213, 12903, 201004, 126077, 125254, 266967, 39981, 54410,
    189342, 104906, 235715, 236590, 226821, 208934, 158577, 95901, 267048, 248929, 261250, 96614,
    211906, 250322, 229503, 16471, 31123, 217843, 176100, 36465, 116881, 147716, 279662, 40948,
    105525, 66573, 365422, 179543, 181003, 73800, 291607, 108051, 36596, 236910, 267116, 3406,
    153387, 220562, 5652, 108104, 53976, 12304, 101624, 205886, 97353, 36102, 288144, 45451,
    196497, 197579, 130165, 282730, 114978, 211801, 252836, 189187, 228342, 177332, 36259, 161871,
    151317, 281490, 270905, 14042, 65308, 261225, 16417, 4096, 71446, 54557, 261112, 209175,
    158663, 107391, 272900, 278048, 317831, 236756, 151626, 218278, 212215, 153145, 190102, 73385,
    179490, 164629, 167477, 50940, 344126, 69244, 4393, 151713, 190402, 105619, 229559, 49004,
    140856, 55876, 198248, 31525, 255830, 229730, 181083, 241407, 132289, 218114, 49020, 312211,
    281060, 281073, 248021, 294991, 30483, 299306, 250581, 116589, 74022, 144501, 137646, 178409,
    241446, 282711, 212997, 344290, 256158, 244530, 218740, 56844, 425419, 400674, 352315, 206934,
    323059, 19444, 209908, 356926, 274792, 214122, 110635, 420016, 362782, 362793, 51286, 379924,
    331130, 74821, 214265, 191604, 312436, 399789, 254146, 245251, 394650, 404336, 110658, 369031,
    335263, 75432, 336082, 180057, 21220, 32874, 306398, 422221, 326554, 88630, 264211, 22282,
    33258, 183776, 173236, 415855, 89646, 419516, 361969, 399066, 120453, 387862, 306937, 128216,
    8401, 215380, 47572, 413665, 292719, 326825, 322281, 162681, 418985, 353241, 203463, 334077,
    8921, 360982, 184342, 215786, 370309, 419348, 276780, 60667, 370344, 24556, 383233, 91778,
    278743, 141426, 387927, 342550, 383461, 219683, 303515, 225867, 426253, 48780, 210496, 371838,
    233005, 111803, 420993, 25694, 100296, 161201, 163017, 373456, 226412, 419302, 205350]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [93888, 34351, 63085, 129145, 45157, 178919, 78866, 78906, 26925, 42943, 42842, 303686, 34794,
    377, 199190, 79163, 45836, 27257, 199486, 79473, 42523, 10848, 43807, 37561, 107835, 179221,
    222588, 53809, 199396, 768, 271366, 68477, 40560, 233598, 78843, 293808, 136277, 267649,
    27937, 129918, 235127, 111826, 108292, 151349, 54421, 73282, 96742, 83148, 394223, 143553,
    228069, 70044, 277848, 63605, 139025, 35416, 35827, 44033, 12152, 49613, 52895, 158118, 36040,
    161360, 268128, 116045, 29502, 221133, 187427, 201040, 29695, 200205, 127540, 62245, 267023,
    288177, 29819, 181290, 130592, 308999, 143188, 31190, 138795, 170853, 50875, 304906, 348697,
    144527, 51253, 191288, 315311, 87770, 269082, 176234, 291755, 259919, 371227, 420128, 361840,
    9735, 271212, 391978, 24772, 420805, 400780, 329609]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [66879, 9971, 69618, 27138, 69811, 26925, 45157, 64535, 78906, 298999, 78866, 34794, 303686,
    10073, 78986, 42943, 100677, 27257, 189455, 180209, 78843, 199486, 147204, 220100, 338053,
    115430, 179221, 43807, 27730, 79101, 293838, 12152, 27937, 247974, 346, 199190, 42523, 43715,
    1346, 35861, 38989, 220358, 235142, 53809, 239787, 151349, 96742, 94921, 136277, 49613, 36040,
    233598, 180570, 187427, 186679, 54421, 73282, 147474, 151737, 139305, 377, 68477, 12112,
    35053, 1592, 70800, 12334, 95631, 52895, 39548, 96128, 198150, 28126, 5304, 39553, 69388,
    127502, 112618, 112633, 29502, 354405, 221133, 223562, 176873, 317638, 44835, 181290, 71472,
    130582, 116467, 50875, 65158, 85760, 143496, 143553, 209677, 137603, 228069, 143721, 5908,
    213356, 213360, 6113, 221675, 365734, 331963, 315311, 87770, 87785, 269082, 176234, 119062,
    388433, 424851, 21011, 326455, 365938, 7517, 22853, 371227, 76644, 189421, 257429, 375050,
    420128, 162759, 9735, 271212, 417519, 420805, 292125, 157188, 329609]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [52531, 34351, 93954, 63066, 63075, 129145, 45157, 303682, 42943, 42842, 100677, 79163, 94358,
    45836, 37561, 338053, 127347, 107835, 53620, 44658, 199396, 79101, 293808, 27730, 768, 279273,
    271366, 139025, 68477, 267649, 80590, 150894, 233598, 151349, 78843, 586, 163352, 39391,
    95547, 36040, 161360, 220358, 185734, 268507, 239787, 167369, 96742, 31190, 83148, 394223,
    147474, 228069, 143721, 180166, 63605, 35416, 35827, 268236, 40533, 46121, 168458, 70800,
    158118, 12083, 235127, 180243, 235142, 108292, 29502, 221133, 321984, 250299, 220496, 201040,
    2879, 200205, 288177, 116762, 143755, 244233, 130592, 143188, 17926, 113247, 65514, 17020,
    178341, 193785, 131191, 127900, 109614, 218773, 6113, 315311, 47361, 269082, 368698, 259919,
    371006, 361840, 287942, 91388, 185064, 271259, 400780, 329609]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [93954, 69618, 298999, 303686, 34794, 104335, 78866, 78806, 27257, 100859, 49221, 94358, 259220,
    199396, 100677, 338053, 199190, 147107, 115430, 27937, 247974, 27730, 79101, 42523, 139305,
    293808, 43807, 299100, 13836, 180166, 396005, 303876, 80590, 220358, 235142, 108292, 254674,
    239787, 300189, 277848, 163352, 63605, 70501, 95547, 36040, 49120, 69388, 221133, 196174,
    127540, 54421, 83490, 40295, 65158, 143721, 1592, 46121, 168458, 95631, 52895, 158118, 28126,
    39553, 268128, 112368, 180243, 30767, 112633, 223562, 308954, 188328, 250299, 71796, 81345,
    44835, 235486, 140348, 163374, 116762, 116467, 168930, 31182, 31190, 302367, 73342, 189862,
    367365, 105082, 85760, 3470, 4893, 137603, 46672, 127900, 256029, 206189, 5908, 213356,
    119062, 388433, 356976, 168691, 364514, 368698, 327943, 424851, 164981, 245451, 365938, 7517,
    397712, 8288, 330547, 329778, 283811, 22853, 276075, 189421, 257429, 375050, 9735, 314416,
    216469, 121957, 234813, 400780]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [41, 102994, 53383, 66879, 9971, 66776, 43562, 160677, 37539, 69618, 195208, 26689, 69667,
    205379, 26654, 34497, 10097, 10073, 314898, 303686, 64535, 195245, 104335, 37586, 78866,
    78986, 79101, 94135, 310417, 298999, 34794, 27257, 147107, 43715, 115417, 43595, 129678,
    61579, 100677, 34467, 293783, 266450, 48239, 106984, 34612, 69916, 400, 235277, 42523, 239,
    260733, 220100, 10272, 94261, 139305, 107247, 49221, 10419, 94085, 100859, 48203, 129689,
    94358, 189455, 27864, 10661, 70184, 157908, 94537, 260920, 199190, 115705, 42790, 187496,
    247974, 108319, 311042, 168392, 266439, 299100, 242278, 205578, 43709, 303760, 248829, 177301,
    43807, 94921, 250110, 1497, 70980, 49120, 233568, 11372, 108829, 235142, 64491, 70589, 68497,
    95631, 28186, 53902, 39319, 235415, 52715, 53636, 266383, 101208, 1741, 69388, 12187, 217729,
    115778, 35053, 101557, 70503, 12334, 96128, 68535, 158415, 80427, 208198, 385134, 104769,
    166365, 151737, 367382, 186577, 64777, 70684, 1592, 27937, 95218, 12003, 80234, 163889,
    293889, 103389, 36040, 39649, 112368, 220358, 375434, 268170, 261225, 164132, 130186, 96614,
    270402, 229796, 143721, 103290, 35022, 158202, 1366, 199232, 12152, 168458, 158082, 261048,
    150817, 150971, 52895, 80371, 193878, 71010, 39553, 28278, 205886, 95438, 105321, 35461,
    82815, 199800, 36102, 254674, 112633, 181238, 180562, 2531, 130165, 197587, 314983, 223562,
    72914, 71725, 196174, 294442, 187427, 186679, 239787, 220496, 82097, 222862, 101820, 158594,
    95901, 176056, 261250, 103705, 46409, 31019, 130067, 31123, 176074, 217843, 243826, 36465,
    97826, 147716, 31381, 291607, 140856, 236910, 105082, 140904, 147808, 3406, 300544, 252974,
    74022, 262265, 256029, 201462, 44341, 220562, 315574, 17693, 17709, 200721, 282711, 163352,
    147245, 53976, 28489, 12304, 70698, 35861, 233644, 125696, 49918, 300570, 28126, 299084,
    11505, 95547, 49650, 49997, 268128, 158952, 107306, 127502, 44118, 266895, 81022, 378819,
    12363, 288144, 64835, 322495, 176859, 354405, 43035, 114978, 189187, 228342, 115970, 13836,
    177260, 253630, 161871, 177039, 46832, 193607, 235486, 129342, 140348, 222647, 169658, 209175,
    158663, 116436, 258505, 72187, 72219, 147462, 272900, 116467, 304709, 140687, 218278, 15058,
    153145, 115064, 236811, 83172, 16563, 212490, 190102, 143356, 288197, 97940, 311164, 40948,
    82662, 259274, 65158, 344126, 69244, 346772, 30091, 36591, 36596, 170976, 31525, 255830,
    181083, 261683, 151896, 132231, 218114, 229839, 312211, 55264, 61976, 248021, 294983, 41294,
    40479, 47136, 127679, 206174, 206189, 54743, 5652, 206861, 310311, 278271, 378885, 256158,
    322905, 244530, 315158, 5908, 213356, 400674, 348971, 383110, 356926, 118764, 20207, 171904,
    365815, 352483, 422591, 323330, 419739, 379029, 38623, 296192, 416008, 419748, 274865, 119062,
    426737, 355830, 388433, 168691, 301071, 424851, 180057, 164981, 395897, 245451, 365938, 7517,
    326554, 178494, 425356, 76115, 334783, 330547, 419516, 286392, 120417, 283811, 22853, 215380,
    23140, 23165, 413665, 173844, 238291, 210261, 189421, 422340, 194942, 334077, 194949, 257429,
    417327, 375050, 215786, 333073, 99890, 42021, 370305, 361583, 9735, 68123, 417519, 24556,
    342550, 426731, 47863, 280644, 426253, 77893, 48780, 210496, 258081, 409740, 25534, 175122,
    285377, 216949, 234813, 424989, 408021, 100296, 351477, 163017, 372414, 415619, 141985,
    373456, 329577, 226408, 129126, 104032, 254308, 427019, 279226]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [34401, 34361, 124440, 27270, 100734, 94224, 69727, 78906, 38771, 49277, 123060, 403191, 79112,
    45181, 49509, 61730, 179221, 68270, 293838, 112266, 364363, 180166, 27138, 300189, 34730,
    147204, 54060, 70256, 70405, 26768, 45353, 228019, 338053, 124917, 35291, 139954, 123099,
    12209, 128735, 320577, 142186, 125765, 11042, 123256, 101624, 38989, 95534, 53809, 44835,
    151349, 73282, 260835, 1346, 53806, 79951, 39548, 198150, 158287, 94897, 197579, 310177,
    176873, 12924, 39981, 54421, 101835, 181290, 229503, 48548, 338150, 50875, 83537, 365422,
    181003, 108051, 62351, 229730, 143496, 186725, 84157, 299306, 144501, 144527, 367117, 365734,
    87624, 274792, 379924, 191595, 191604, 336082, 7436, 32874, 120453, 429629, 8401, 292125,
    157188, 329528]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [34401, 124440, 27270, 100734, 217461, 78906, 43667, 123060, 38771, 115404, 94010, 27138, 27642,
    310731, 293838, 1299, 361411, 314938, 10395, 272391, 179221, 112266, 300189, 34730, 147204,
    111865, 26854, 48513, 221954, 228019, 54060, 12209, 320577, 61730, 139954, 70256, 52728,
    11617, 199396, 39125, 279585, 11042, 124917, 123256, 128547, 180303, 94897, 181290, 108051,
    15538, 364410, 26768, 279566, 43628, 1543, 142162, 1134, 129992, 125765, 28252, 53806, 79951,
    39548, 198150, 53757, 38989, 176873, 12924, 71796, 39981, 35585, 54421, 300418, 175810,
    109553, 248943, 270117, 74353, 72316, 244315, 394222, 48548, 83490, 16789, 205991, 316714,
    151752, 151771, 181681, 229730, 143470, 143496, 273621, 186725, 84157, 144501, 367117, 16279,
    206934, 87624, 379924, 191595, 191604, 426848, 429629, 8401, 264463, 155659, 276963, 157188]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [34401, 9985, 27270, 124440, 94057, 100734, 217461, 26627, 298915, 49277, 123060, 69727, 79112,
    403191, 45181, 68270, 61740, 361411, 54060, 180166, 124917, 26768, 46240, 70256, 11794, 11617,
    78806, 26854, 123099, 338053, 34730, 12209, 128735, 320577, 125765, 11042, 123258, 38989,
    139954, 175810, 109553, 108051, 199396, 46121, 142186, 79951, 158287, 151034, 95534, 94897,
    197579, 139382, 126077, 71796, 39981, 44835, 50534, 167151, 83120, 302367, 151649, 48548,
    83490, 341015, 337601, 365422, 205991, 316714, 73748, 151752, 357828, 181003, 229730, 55496,
    144501, 86392, 352315, 206934, 379924, 191604, 336082, 32874, 426848, 120453, 388623, 326825,
    431658]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [21, 94057, 26627, 69834, 45181, 115404, 123062, 43667, 298915, 10395, 179221, 217461, 27642,
    314938, 280293, 94010, 66880, 272391, 1154, 11617, 48513, 34730, 61740, 139954, 271407,
    291477, 11794, 279566, 26854, 94458, 169467, 279585, 46240, 63277, 95015, 198654, 340062,
    65385, 15538, 143470, 128638, 1543, 39125, 142162, 1134, 28252, 11042, 158283, 38989, 95520,
    29321, 335544, 112680, 178116, 71796, 13084, 175810, 331056, 211552, 123346, 299494, 394222,
    48548, 211999, 83490, 341015, 50875, 16789, 97988, 337601, 365422, 316714, 73748, 151752,
    15439, 357828, 181681, 143485, 140479, 186725, 163274, 367117, 30574, 223867, 376180, 388623,
    155659, 371006, 204363, 25517, 157188, 389112]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33c0 : List Nat :=
  [102998, 93954, 53383, 66778, 9985, 63070, 26627, 285603, 195208, 266321, 180166, 27179, 298915,
    161299, 94153, 79101, 78806, 123099, 49277, 161256, 94070, 37586, 45181, 303682, 44556, 49241,
    293783, 260733, 49509, 10466, 10414, 79112, 315971, 107092, 266450, 34614, 100677, 220100,
    42579, 10417, 300270, 10280, 79372, 10798, 396005, 311050, 53476, 39233, 403191, 299044,
    150631, 180243, 52715, 259220, 68270, 148671, 94537, 108319, 11372, 282296, 95311, 168392,
    338053, 63605, 11759, 360395, 205510, 70184, 266439, 95452, 161360, 195808, 340879, 312150,
    147245, 64777, 12209, 80590, 46240, 61740, 220358, 369021, 80043, 11617, 205582, 199396,
    199232, 44658, 158118, 299084, 158287, 151034, 94897, 139875, 157987, 42645, 80427, 63625,
    235415, 112140, 139025, 12187, 46121, 168458, 101557, 158082, 158267, 64394, 28489, 69443,
    279574, 128735, 142186, 12003, 150963, 79972, 49997, 254674, 112436, 340062, 268170, 112357,
    280085, 161565, 103744, 3289, 53976, 217729, 268236, 40533, 39377, 136928, 195350, 28126,
    95547, 303703, 81180, 364390, 331658, 126077, 199850, 71796, 39981, 236496, 239787, 206487,
    81345, 129171, 208911, 272207, 163374, 72075, 46423, 101930, 160952, 167369, 201240, 31182,
    31190, 406968, 241269, 337601, 212075, 259394, 365422, 190402, 73748, 270402, 45539, 198240,
    250510, 331669, 187132, 30321, 143721, 35032, 70501, 293038, 300570, 38142, 254465, 268507,
    181238, 39945, 109508, 253904, 272621, 188328, 233620, 201004, 151444, 196174, 36259, 266967,
    186703, 200205, 16417, 351646, 208930, 71422, 13265, 116762, 49814, 72187, 105383, 236756,
    168930, 176074, 302367, 261994, 164537, 319466, 73385, 233775, 128698, 116514, 140825, 113247,
    239726, 272936, 14475, 151752, 73800, 65555, 291607, 188515, 167515, 171190, 333758, 243172,
    67054, 167212, 83660, 178341, 309141, 82712, 300544, 3470, 198760, 147831, 185886, 164404,
    212675, 164730, 15995, 211178, 113481, 46672, 170562, 152968, 123461, 350484, 5652, 12304,
    39553, 260088, 130120, 304153, 147328, 310451, 254906, 71181, 308954, 304213, 321355, 187078,
    250299, 151133, 14042, 128836, 28963, 322569, 226821, 4096, 196439, 67197, 331056, 66520,
    303186, 277881, 126081, 72219, 127836, 195840, 236781, 212215, 153145, 261968, 73342, 242435,
    290922, 362121, 113151, 130762, 320169, 340999, 40892, 317684, 44276, 351911, 112489, 300132,
    340665, 85666, 84735, 40295, 189862, 164629, 167477, 127660, 164266, 205991, 43185, 326678,
    252884, 30018, 346772, 181003, 49004, 190199, 198382, 163240, 55876, 304837, 45564, 337412,
    143546, 229761, 69070, 218114, 137489, 221438, 309195, 30293, 178152, 98203, 178170, 85154,
    85205, 15890, 290096, 17360, 116548, 31714, 132603, 226533, 55476, 139166, 30483, 131371,
    139173, 65765, 144501, 17678, 248071, 63515, 189950, 340540, 392932, 98601, 86346, 256139,
    274043, 317895, 288529, 378913, 223867, 213356, 400684, 410911, 201917, 300899, 352315,
    249077, 213460, 218873, 244843, 19444, 209908, 251297, 356926, 138028, 19757, 414096, 223927,
    87272, 300011, 354857, 263524, 47361, 425810, 379924, 87949, 352596, 356976, 306132, 364514,
    368698, 245251, 394650, 224715, 253201, 420042, 364558, 75432, 75469, 119549, 251761, 67837,
    172579, 414251, 254386, 7517, 88630, 264193, 357027, 154971, 259919, 385385, 275795, 313904,
    285570, 340234, 89608, 22567, 339039, 8288, 425356, 379196, 433691, 320980, 219432, 120453,
    421174, 228750, 41897, 283946, 433472, 413665, 176483, 276075, 238291, 326825, 67994, 360934,
    194942, 334077, 8921, 155866, 121084]
private theorem eq33c0 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -1, -4) (1, 1, 0)
  c33c0 = m33c0 := by decide +kernel
private noncomputable def c33c450 : List Nat :=
  [232047, 176507, 174145, 203676, 376825, 247523, 276571, 404978, 37297, 225422, 396258, 179827,
    197208, 414988, 289676, 378534, 287942, 91388, 278743, 156705, 314416, 354363, 185097, 185122,
    91967, 381608, 121957, 426253, 419362, 409740, 157059, 345872, 431658, 259053, 324764, 92811,
    216949, 420993, 395998, 381158, 403972, 138474, 185482, 102943, 407515, 351477, 333502,
    418547, 204793, 382589, 406613, 308660, 148928, 396342, 363735, 411810, 373456, 419302,
    271290, 129126, 123006, 421906, 205350, 169144]
private theorem eq33c450 : m33c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -1, -4) (1, 1,
  0) c33c450 = m33 := by decide +kernel
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -1, -4) (1, 1, 0)
  (c33c0 ++ c33c450) = m33 := (fastChain eq33c0 eq33c450)
private noncomputable def c34 : List Nat :=
  [48100, 43, 26610, 160677, 34401, 43562, 37543, 37526, 45157, 63075, 129145, 100652, 10091,
    150256, 34497, 69795, 314898, 193485, 42842, 94358, 127347, 27864, 49255, 298960, 293808,
    45353, 250110, 279273, 160780, 315681, 49120, 233568, 269959, 358, 53620, 150894, 11286,
    27730, 235277, 53595, 235127, 70405, 208152, 186641, 12236, 291514, 70394, 233598, 12442,
    65514, 166355, 367382, 55496, 315574, 107171, 186591, 70589, 35022, 70698, 233644, 125765,
    123258, 151002, 205886, 12083, 158952, 1235, 27597, 46151, 2053, 220496, 288177, 208282,
    158663, 96614, 71479, 105525, 66573, 262082, 4393, 5503, 236892, 236910, 193785, 31525, 50209,
    206680, 131191, 281073, 266833, 282596, 74022, 322921, 424089, 425129, 6113, 234100, 86815,
    32137, 206983, 89823, 192600, 353241, 235211, 364281, 400780]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [43, 21, 37543, 34401, 160677, 69618, 166768, 34497, 10091, 310417, 104335, 205379, 201, 94358,
    126940, 314898, 61579, 43595, 69727, 100734, 199190, 279273, 27270, 10121, 107171, 235277,
    27864, 10735, 242278, 139305, 80260, 26654, 26854, 94057, 43709, 94261, 11286, 233568, 220128,
    303876, 160780, 123258, 287450, 49120, 129678, 250110, 115778, 1130, 125765, 52895, 80234,
    80371, 205848, 112368, 108829, 244203, 127540, 166355, 367382, 55496, 220562, 186591, 53595,
    70698, 320577, 68535, 39637, 95438, 158952, 101753, 125254, 222049, 222647, 147716, 97940,
    105525, 65158, 50930, 357828, 143485, 315574, 266383, 101208, 1592, 261048, 150849, 158415,
    70980, 208198, 103389, 36040, 28278, 46151, 2531, 206298, 304683, 189187, 344051, 211682,
    220496, 222862, 175885, 235715, 140348, 261250, 46409, 158663, 96614, 107391, 250322, 83490,
    108428, 40948, 82662, 83537, 66573, 17022, 31525, 85760, 3406, 206680, 241407, 137603, 281073,
    74022, 17693, 206189, 112891, 244530, 407054, 234100, 254146, 404336, 119184, 191796, 124153,
    312485, 164981, 427127, 395897, 326554, 264211, 183776, 33357, 128127, 410268, 397712, 215380,
    411892, 353241, 420736, 215786, 184993, 285377, 234813]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [48100, 93888, 21, 63075, 166768, 37526, 100652, 129145, 78873, 38934, 10091, 150256, 26792,
    208152, 34531, 49314, 124487, 45206, 98, 10121, 233536, 314898, 42842, 248572, 53620, 94057,
    115853, 260761, 94703, 229285, 359962, 358, 186591, 11123, 1130, 150894, 196130, 95416, 1676,
    199634, 291514, 1814, 151002, 67000, 293889, 103150, 233598, 136451, 288059, 65135, 138812,
    55225, 401975, 273236, 337902, 103489, 11977, 151069, 310438, 125765, 123258, 39879, 37908,
    205886, 112369, 1336, 158952, 1235, 243534, 200044, 217755, 2531, 206298, 112348, 12442,
    189342, 101423, 228202, 65316, 350475, 140348, 46409, 31019, 229654, 12552, 130067, 316156,
    143950, 15210, 50861, 108428, 105525, 408416, 31525, 38052, 187515, 271568, 310295, 62467,
    279426, 63255, 322888, 125319, 86815, 145381, 369478, 19357, 191149, 278540, 382211, 326803,
    184423, 321085, 235211, 414674, 325570, 204984, 226170, 350794, 314801]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [48100, 21, 34401, 37539, 38754, 160677, 100652, 166768, 69618, 205393, 34511, 124487, 26922,
    38934, 280293, 104335, 10121, 233536, 235277, 340027, 242278, 94358, 126940, 61579, 27864,
    359962, 205379, 26854, 100734, 10735, 1676, 233598, 94057, 94703, 1130, 123258, 272420,
    199634, 290856, 129678, 66880, 34597, 139305, 250110, 266383, 94996, 1154, 293889, 28278,
    220496, 260761, 248829, 53594, 70698, 1814, 39637, 36040, 112368, 70483, 220128, 303975, 2531,
    2053, 291560, 222049, 140348, 46409, 123346, 12552, 138812, 166355, 140857, 55170, 143485,
    271568, 337902, 95218, 310438, 112545, 49950, 1741, 205882, 243534, 269959, 68423, 206298,
    200241, 84393, 243670, 158663, 299494, 130067, 71479, 269690, 66557, 97940, 118048, 382692,
    367382, 31525, 241407, 15646, 313038, 85223, 175990, 273589, 62467, 317733, 132662, 74022,
    270836, 279426, 63255, 244530, 425131, 323037, 191149, 271743, 207093, 406512, 76676, 428042,
    23540, 184421, 60137, 225349, 378008, 409254, 349767, 248529, 333347, 185310, 239039, 364281,
    325570, 135812, 330889, 226170, 350794]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [21, 43, 66879, 9971, 66776, 160677, 37539, 69618, 26627, 38754, 205379, 26654, 34511, 10121,
    195245, 69834, 104335, 280293, 94057, 64535, 235277, 10097, 78806, 266321, 10073, 79101,
    126940, 147107, 310417, 66880, 61583, 44556, 129678, 298915, 94261, 94358, 43709, 45181,
    199190, 220100, 279566, 26854, 217461, 27864, 10661, 139305, 291477, 106984, 266383, 272309,
    34730, 49120, 335515, 242278, 49509, 64035, 94921, 311050, 302480, 236289, 205578, 220358,
    136346, 195808, 11372, 11617, 205595, 10735, 266439, 385134, 115691, 157987, 115778, 1366,
    1134, 268128, 1016, 136431, 138723, 279574, 46240, 1814, 53902, 177860, 250110, 53965, 94996,
    1592, 28186, 1154, 193878, 163889, 208198, 95534, 49997, 270789, 179442, 166365, 367382,
    314925, 168458, 95218, 195350, 39548, 158283, 293889, 80444, 39553, 1741, 205882, 112368,
    82815, 254674, 294442, 48968, 340062, 220496, 13084, 325273, 158594, 331056, 211552, 158663,
    72197, 226638, 365422, 201270, 270402, 331669, 103290, 53978, 70698, 1539, 39377, 70501,
    101602, 10944, 95509, 303703, 205848, 28278, 95438, 114864, 107306, 44118, 198654, 112633,
    181238, 68423, 2531, 206298, 220487, 199850, 266967, 71796, 355298, 82966, 222862, 112357,
    167091, 163602, 261225, 140143, 110059, 140348, 13265, 163374, 123346, 326516, 269690, 97826,
    258473, 175933, 54994, 337601, 82662, 65158, 73748, 250382, 151752, 140857, 143485, 140479,
    266810, 140908, 241407, 313038, 149970, 137603, 74022, 256029, 63255, 194349, 158202, 199232,
    115886, 95631, 142186, 80234, 28126, 208823, 11505, 49950, 95547, 36040, 220451, 369339,
    266688, 96227, 197587, 101753, 112680, 177039, 66443, 201661, 239787, 193607, 101820, 107346,
    321372, 400356, 351051, 109553, 130471, 66520, 49814, 169658, 96614, 299494, 130067, 72187,
    96798, 211999, 189819, 338150, 351911, 118048, 341015, 382692, 40948, 97988, 162249, 316714,
    167490, 343433, 346772, 368312, 17022, 335620, 309109, 55170, 36591, 132096, 55891, 63411,
    170976, 178341, 31525, 40352, 284911, 261683, 85760, 147808, 206680, 144185, 337412, 132231,
    132289, 273532, 209315, 85080, 4893, 55264, 61976, 178152, 261462, 56213, 248021, 294991,
    311671, 46672, 41294, 47136, 127679, 85445, 139173, 17683, 17709, 206189, 54741, 340099,
    279426, 84303, 278271, 320744, 256139, 378885, 256150, 322905, 86392, 244530, 378913, 223867,
    5908, 322952, 305307, 213356, 405504, 64264, 374711, 244843, 67689, 317980, 255106, 213541,
    19444, 349022, 356926, 118764, 133857, 171904, 419739, 309654, 38623, 301071, 275148, 164981,
    245451, 7517, 345100, 326554, 88630, 183340, 196929, 108652, 343568, 406512, 238291, 353121,
    322281, 336510, 367976, 358717, 428042, 194942, 232095, 114603, 203668, 184421, 370195, 60129,
    162797, 361583, 174914, 42254, 382432, 298065, 317220, 382457, 269433, 210496, 419362, 175122,
    285377, 216949, 387016, 234813, 424989, 322182, 408021, 102943, 34037, 298772, 372414, 314806,
    423909, 129126, 389112, 254308, 169144, 271327]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [285603, 53383, 166768, 63070, 34401, 93954, 9985, 180166, 314898, 195208, 260733, 10419,
    266450, 201, 34467, 68270, 48203, 69727, 189455, 43595, 10272, 157908, 94537, 34614, 287450,
    233568, 108829, 94897, 61740, 211682, 37586, 239, 64777, 123258, 68535, 158415, 151034,
    158952, 235415, 268170, 259394, 67054, 293783, 186591, 147245, 12209, 42645, 101557, 128735,
    158082, 261048, 150849, 80371, 70980, 39637, 46151, 266711, 288144, 130165, 189187, 71725,
    187427, 14113, 96518, 261250, 46409, 222647, 303186, 143356, 97940, 205991, 291607, 3406,
    252974, 116589, 144501, 5652, 352315, 251761, 215380, 23165, 413665, 334077, 375050, 215786,
    42021, 24556, 409740]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [37517, 38771, 195208, 34794, 69667, 10272, 115404, 64491, 34467, 169467, 201, 189455, 26922,
    226448, 94458, 123062, 43715, 266450, 48239, 108829, 43595, 260733, 287450, 10419, 79452,
    177301, 180253, 233568, 314938, 37586, 61611, 94010, 248829, 64777, 1663, 139954, 70684,
    35053, 279585, 68535, 158415, 70980, 235415, 69388, 29321, 36110, 266711, 404020, 261250,
    46409, 97940, 151737, 163274, 252974, 239, 260920, 39125, 68497, 150849, 63277, 28252, 1676,
    71010, 39637, 39649, 105321, 266895, 294150, 288144, 189187, 211682, 178116, 200184, 187427,
    268170, 164132, 14113, 222647, 143144, 229492, 65385, 325289, 143356, 5390, 338131, 138812,
    50976, 236910, 143470, 3406, 126373, 131379, 223069, 5652, 328605, 215380, 155659, 176507,
    333075, 370305, 417519, 24556, 232781, 48780, 409740, 163017]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [37517, 100652, 285603, 63070, 166768, 38771, 93954, 9985, 340027, 233536, 68270, 48513, 79452,
    111515, 26922, 260733, 10419, 27411, 61740, 37586, 10198, 248829, 64777, 39637, 107824, 10504,
    42645, 293038, 158415, 235415, 269959, 39180, 170633, 266711, 12552, 71479, 67054, 291514,
    1676, 151034, 28562, 43965, 180253, 45940, 310451, 189187, 187078, 236496, 206487, 290151,
    82417, 43113, 72104, 80848, 229492, 65385, 4205, 138812, 84735, 239726, 108045, 153328,
    294867, 82712, 83794, 229814, 270836, 201917, 352315, 249077, 19253, 415176, 269151, 317176,
    21442, 343229, 433757, 368026, 121585, 371250, 248529, 157059]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [37517, 285603, 63070, 166768, 38771, 9985, 195208, 340027, 48805, 69705, 169467, 64491, 115400,
    201, 226448, 48239, 111515, 78842, 26922, 48513, 94458, 43715, 61611, 79452, 280362, 314938,
    248829, 63277, 177301, 180253, 107824, 94010, 70980, 1663, 39637, 170633, 36110, 266711,
    71479, 5468, 108052, 67054, 252974, 35229, 136413, 150849, 28252, 80371, 299084, 1676, 104619,
    43965, 39333, 136624, 235162, 3796, 270776, 288144, 96267, 376041, 200184, 187427, 159115,
    290151, 164132, 43101, 222647, 72104, 229492, 65385, 325289, 143356, 181378, 4205, 138812,
    73670, 108045, 50976, 64206, 229579, 84974, 3406, 294867, 320114, 229814, 131379, 223069,
    234100, 19253, 21442, 215380, 343229, 163299, 420419, 345475, 368026, 333075, 370309, 417519,
    248529, 157059]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [93888, 93950, 126914, 26620, 48117, 37526, 112224, 180166, 94425, 310127, 10035, 208152,
    235259, 78873, 103014, 64505, 100812, 45204, 26977, 107018, 129145, 206, 150256, 35174,
    124487, 37586, 27236, 108734, 10280, 34463, 38934, 161316, 38876, 63165, 66927, 112085,
    104059, 205595, 69915, 52610, 63955, 78970, 312797, 444, 10417, 266450, 10466, 79144, 48232,
    79019, 53594, 199568, 10798, 43741, 79294, 293465, 147135, 27361, 66364, 193409, 10764, 94962,
    109269, 338055, 178760, 79932, 94703, 103221, 148671, 136264, 260777, 285986, 52651, 279285,
    259167, 124528, 40560, 247974, 11569, 252764, 289991, 11942, 62107, 196130, 1235, 369021,
    94544, 163712, 205510, 11461, 11617, 299959, 205582, 11653, 303057, 39377, 260860, 43775,
    94638, 39162, 235127, 199350, 94666, 315681, 310693, 79746, 293889, 272426, 287994, 139025,
    101208, 163797, 28126, 103389, 27960, 112369, 158952, 272082, 147245, 269628, 64798, 279574,
    150894, 49950, 12195, 35414, 11977, 61721, 311097, 54042, 12226, 12240, 79972, 49957, 161491,
    11123, 70909, 48592, 44658, 158043, 260894, 286163, 10931, 46240, 198627, 64949, 68395,
    103489, 267649, 30695, 260915, 12141, 95334, 35229, 11999, 95376, 67000, 95405, 12040, 158138,
    39649, 130276, 3749, 351038, 29454, 142900, 228160, 281491, 2843, 272485, 241319, 95811,
    112453, 261210, 151458, 66431, 64960, 201558, 130120, 116655, 5313, 256039, 288151, 130410,
    127715, 217777, 211845, 12442, 2145, 222858, 303149, 50526, 200205, 294470, 127799, 343387,
    198534, 338229, 72075, 261107, 301622, 130525, 223312, 14980, 72419, 152487, 294598, 164629,
    55085, 164266, 267195, 194324, 65765, 117906, 158878, 131409, 5146, 201528, 123492, 152083,
    259618, 85574, 316729, 97274, 70503, 38142, 30749, 267680, 282381, 148981, 200771, 200044,
    198640, 190333, 1924, 200895, 196497, 13567, 266917, 29530, 151253, 81878, 117398, 308954,
    151083, 74296, 200167, 166806, 339661, 16396, 39981, 151325, 316674, 201661, 255898, 61893,
    241222, 54408, 266982, 279302, 95799, 14030, 116373, 65316, 350475, 54557, 54560, 66520,
    236453, 208258, 220831, 209231, 162098, 159169, 294764, 237106, 218280, 235021, 116875,
    123383, 142343, 131776, 83272, 127615, 40233, 16682, 288303, 65050, 317684, 65135, 273407,
    338148, 112489, 222944, 124746, 126188, 212014, 241259, 170350, 169279, 84735, 108424, 292954,
    73718, 401975, 190239, 43276, 17260, 180003, 83915, 140958, 36786, 273236, 330358, 228425,
    149980, 65749, 4948, 248020, 62503, 164797, 72681, 141045, 63490, 55565, 337387, 50399,
    287002, 212706, 337919, 3655, 269938, 331695, 96197, 304194, 353861, 167273, 200154, 116232,
    222810, 189138, 169174, 54326, 159070, 55619, 159082, 325206, 36259, 161869, 163587, 193603,
    290151, 71427, 147616, 206538, 12552, 167369, 200341, 97664, 162087, 116842, 159190, 140666,
    44230, 320689, 110101, 195840, 101957, 16523, 178141, 402372, 327364, 14389, 137109, 127282,
    45342, 282640, 110135, 17926, 284853, 279352, 317676, 196178, 149192, 107464, 143950, 118038,
    116936, 351913, 304474, 188359, 138812, 16736, 140797, 110162, 212537, 30174, 131054, 261684,
    162306, 250694, 3388, 195725, 166062, 36638, 218421, 47036, 181134, 230049, 190479, 143586,
    405266, 40404, 325748, 368899, 290100, 30365, 304611, 84004, 212422, 84022, 142432, 62467,
    103811, 309232, 288266, 73940, 152987, 14696, 41302, 51228, 159565, 244190, 44337, 367110,
    35802, 282466, 5646, 30601, 153636, 98412, 259378, 292303, 126976, 320073, 211801, 101753,
    125254, 228202, 40110]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [127004, 111430, 331074, 201726, 127813, 113117, 340980, 278070, 130648, 212215, 73342, 187158,
    151677, 362121, 341134, 55717, 258473, 160989, 185975, 179498, 193758, 243905, 239737, 198742,
    152592, 218388, 17155, 331713, 338273, 187515, 62376, 312912, 333771, 281071, 46576, 186605,
    111669, 31669, 17288, 97002, 17301, 178185, 278208, 381391, 177467, 54695, 175990, 144375,
    205788, 310293, 16148, 105817, 137644, 74040, 164425, 137674, 206861, 149414, 412998, 31991,
    190619, 348797, 354641, 85966, 288403, 137773, 357721, 18478, 86170, 379782, 431337, 282872,
    86346, 147990, 282884, 409467, 288522, 125317, 86392, 400604, 198882, 148006, 6298, 433363,
    86815, 369478, 19303, 197874, 397842, 213491, 65894, 256401, 368429, 19499, 19512, 344587,
    141257, 274423, 87099, 6631, 333800, 270666, 182444, 191250, 19677, 114136, 351168, 390414,
    237722, 422259, 230606, 431775, 223884, 188756, 145919, 331105, 20048, 288862, 208589, 344828,
    251373, 271795, 395027, 202557, 254127, 254753, 396085, 354823, 67711, 389895, 245037, 429854,
    57604, 333906, 263403, 6701, 146125, 148353, 182699, 315325, 41550, 182776, 323349, 323370,
    195624, 390445, 274744, 32533, 191517, 432203, 354796, 241552, 242571, 311786, 283273, 389904,
    305981, 305991, 74658, 412899, 20589, 420339, 87817, 214135, 429863, 381942, 263572, 309734,
    372753, 426806, 214242, 349113, 389951, 20837, 228513, 129236, 361693, 296351, 248386, 214279,
    312432, 428819, 368476, 432256, 432232, 75039, 57890, 352645, 154026, 167762, 369816, 191709,
    403301, 321709, 306258, 432589, 407183, 224736, 231115, 154971, 53222, 372041, 22294, 22345,
    376631, 427859, 197014, 203327, 415460, 340204, 328280, 215022, 363171, 203335, 356210,
    303015, 194856, 352952, 245745, 173370, 330530, 356233, 385711, 357052, 425356, 368508,
    328461, 339117, 385748, 184008, 275924, 155241, 347301, 76212, 302063, 120465, 368526, 306897,
    363269, 367143, 420935, 225239, 371445, 409098, 129055, 215276, 414375, 339212, 99413, 341987,
    110936, 173684, 8397, 351282, 382211, 8614, 165908, 340498, 283969, 316510, 419817, 90441,
    398356, 173861, 343591, 184196, 292735, 281795, 343244, 264490, 264510, 364909, 187576,
    432451, 417325, 376825, 414893, 232148, 297359, 90835, 395907, 336704, 91091, 382292, 91112,
    401568, 203983, 232285, 225422, 340290, 197183, 418035, 353347, 307549, 318822, 204144,
    417023, 424466, 399264, 276726, 378769, 348325, 165942, 160147, 310060, 121611, 419076,
    392420, 370339, 353400, 392453, 340393, 355256, 363399, 91649, 391057, 297988, 302872, 330124,
    92271, 42280, 286591, 279518, 238714, 403831, 370379, 371052, 286140, 257893, 425764, 253473,
    277140, 219839, 292052, 238847, 122162, 326604, 228915, 432359, 111795, 106799, 277400,
    381158, 308355, 289829, 25700, 265801, 161189, 407790, 382862, 315547, 102923, 356600, 359188,
    138968, 160466, 363689, 175316, 414674, 395923, 135488, 122507, 389526, 334868, 333545,
    401867, 239252, 319211, 217188, 135787, 370621, 204984, 388915, 403989, 298636, 326637,
    327092, 334882, 210655, 122767, 308715, 205087, 233368, 205197, 233450, 271269, 53375, 26365,
    359745, 284512, 61510, 412730, 281379, 396382, 357437, 337154, 169144, 298881]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [48100, 69615, 53379, 285603, 114804, 45157, 69646, 63066, 34401, 48461, 78782, 9985, 98, 27053,
    94072, 94146, 63085, 26880, 93954, 61564, 100652, 125130, 279242, 94045, 303682, 34638,
    161242, 10304, 280292, 27097, 79112, 26870, 34777, 358, 108277, 69751, 553, 49334, 94109,
    42578, 44579, 45750, 34531, 314898, 142056, 268037, 189262, 109255, 186641, 101113, 79809,
    222588, 340027, 66372, 210721, 369117, 103338, 49277, 161256, 94258, 95245, 162035, 42872,
    95671, 1219, 376023, 11952, 101082, 136609, 61740, 151002, 299084, 269907, 103318, 221081,
    360395, 260967, 284686, 147311, 102299, 40441, 226960, 80346, 95326, 35827, 80590, 63289,
    12003, 169225, 95411, 127409, 260899, 211585, 308900, 82186, 71397, 187115, 63242, 15033,
    233882, 159243, 72401, 343878, 85201, 187137, 212655, 281696, 212437, 381652, 51213, 3589,
    17678, 201485, 354972, 66478, 12187, 160785, 35852, 150728, 282176, 300353, 115923, 97326,
    269900, 151069, 293030, 150817, 268097, 123256, 70731, 44778, 11097, 161360, 1336, 1852,
    244192, 270057, 196565, 268507, 333728, 130132, 130370, 239625, 29479, 267711, 3897, 248892,
    13962, 13065, 151180, 292437, 287801, 180829, 163167, 16438, 43086, 140143, 242337, 123675,
    272988, 71479, 72187, 103467, 158708, 84404, 72263, 362099, 84458, 31190, 102007, 107420,
    228280, 31217, 189787, 170019, 170816, 320167, 262053, 288203, 167477, 337605, 105533, 4310,
    262190, 110303, 31696, 247148, 346293, 29178, 132487, 85287, 196642, 331548, 267153, 241076,
    124910, 113534, 139173, 229095, 17601, 129375, 113537, 143726, 131550, 137690, 5184, 325322,
    97239, 113554, 98464, 194403, 356864, 149522, 86284, 213046, 98601, 322888, 144952, 262664,
    309554, 429976, 293134, 330440, 32326, 209998, 385724, 235068, 128217, 99375, 120590, 289607,
    264835, 276571, 219553, 160141, 297735, 373276, 24500, 401639, 319241, 217255, 210629, 93610,
    415647, 266225, 226412, 373495, 236035, 128458]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [34316, 34351, 34497, 9962, 166768, 157790, 195208, 34361, 100819, 63974, 49509, 43623, 63605,
    187496, 266997, 48518, 35950, 189538, 3719, 205886, 163773, 12265, 62176, 327242, 71811,
    163389, 279614, 367343, 288177, 128687, 16454, 131640, 147685, 85198, 177448, 290244, 31714,
    181156, 228134, 198809, 250897, 379587, 60671, 353645, 26183]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [34316, 34351, 157790, 195208, 242098, 233536, 49509, 49387, 63605, 249491, 10377, 10414,
    163754, 158086, 163773, 187496, 260835, 136331, 205886, 37782, 128687, 26740, 100978, 35951,
    233644, 189538, 158267, 52902, 236361, 147328, 29436, 189721, 62176, 288177, 169741, 16454,
    147685, 340999, 290244, 31714, 132554, 124563, 250897, 56518, 184664, 396258, 26183, 205350]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [34316, 9962, 63128, 157790, 166768, 34361, 63974, 233536, 43623, 100632, 34382, 293641, 34764,
    48518, 37782, 94376, 163754, 243499, 158267, 199776, 11712, 47169, 38953, 64866, 35951,
    293907, 112538, 189538, 115819, 293876, 112568, 123217, 71036, 52902, 3719, 163773, 149046,
    267850, 45424, 248878, 189721, 62176, 71811, 163389, 45491, 163403, 103694, 291588, 128687,
    50611, 16454, 233732, 164559, 290244, 14662, 72692, 281095, 294996, 44353, 208317, 309260,
    228134, 305115, 198809, 250897, 234592, 359495, 122709, 122740]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [63128, 9962, 166768, 195208, 63974, 233536, 94057, 205393, 10330, 38953, 10414, 293641, 157817,
    34764, 48518, 37782, 163754, 158267, 139361, 11712, 359956, 243753, 212400, 85366, 26740,
    108757, 64866, 35951, 158086, 129947, 115819, 112568, 11505, 52902, 266485, 205886, 64394,
    139874, 149046, 267850, 45424, 248878, 29436, 189692, 114942, 54215, 189721, 42884, 45491,
    112357, 163403, 16454, 233865, 233732, 228260, 278046, 290244, 123858, 72692, 44353, 208317,
    124563, 198809, 145745, 391239, 328929, 386613, 122740, 329614, 413858]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [48100, 285603, 114804, 195208, 63070, 34383, 48461, 9985, 98, 63075, 78782, 100652, 93954,
    61564, 233536, 94072, 94045, 107879, 260733, 94057, 26884, 78806, 10414, 298915, 27123,
    303682, 34444, 10128, 10330, 163754, 49314, 161256, 358, 94258, 292405, 10504, 34531, 553,
    268037, 64625, 49381, 63605, 186641, 79809, 42842, 94465, 222588, 195808, 260761, 63289,
    37782, 229285, 108757, 101557, 64394, 139875, 49909, 158086, 1826, 61740, 151002, 205828,
    376023, 360395, 95285, 150858, 95245, 288037, 12003, 1814, 158267, 44778, 52902, 139361,
    79904, 233598, 189692, 82186, 243753, 35852, 282176, 35951, 42645, 11505, 11097, 205886,
    284686, 29436, 308928, 97429, 299453, 291528, 81382, 343398, 101434, 169806, 270915, 72187,
    186059, 12187, 291514, 80354, 115886, 70531, 64898, 70600, 226557, 303703, 150631, 198503,
    46281, 212145, 248892, 206487, 186703, 62267, 201669, 151370, 261369, 128836, 136681, 288275,
    96540, 331056, 116762, 242428, 71479, 269690, 126081, 188459, 170800, 72401, 233755, 320167,
    280516, 55225, 266816, 309195, 85205, 212655, 132554, 117886, 51213, 3589, 103862, 350484,
    194349, 240525, 325322, 35032, 287242, 293038, 61781, 158118, 70731, 1852, 64812, 211585,
    268507, 405465, 294125, 130128, 114942, 269633, 66413, 42884, 81114, 313165, 151180, 112357,
    101423, 208911, 272207, 139040, 291345, 161565, 277881, 103467, 143755, 158708, 84404, 73193,
    236752, 233882, 168930, 31182, 147685, 31190, 302367, 164537, 31217, 170816, 406968, 153211,
    50767, 388302, 340999, 362150, 82625, 311164, 40295, 18002, 4301, 367364, 167477, 212579,
    233776, 45564, 17151, 132127, 179564, 46994, 136870, 98137, 56033, 170522, 218114, 110282,
    178170, 85154, 190264, 364965, 117137, 278046, 51114, 290244, 31696, 179423, 132489, 140967,
    85366, 241076, 132698, 282604, 30483, 139173, 229095, 149370, 84166, 5074, 137684, 16300,
    44353, 189950, 113618, 139561, 273868, 295191, 18402, 309307, 418692, 334654, 416321, 56518,
    98601, 335788, 362586, 352250, 195529, 428544, 209910, 419967, 267391, 87183, 237742, 145745,
    318017, 391239, 209998, 22643, 433691, 225184, 309923, 238102, 174145, 312680, 307406, 350628,
    276571, 396258, 24007, 99799, 165442, 289695, 392771, 63917, 423945, 99942, 365224, 373276,
    402999, 258978, 403842, 259947, 299911, 234714, 382457, 219855, 388096, 122147, 265854,
    407515, 356634, 204793, 325570, 292275, 93494, 298700, 205121, 141891, 176912, 302925, 217390,
    429947, 123006, 404866, 429710, 373533]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [53379, 34351, 69646, 94146, 34638, 45157, 279242, 242098, 42541, 125130, 26792, 10210, 26870,
    69751, 49509, 45750, 34777, 42579, 94537, 280292, 79112, 94109, 260835, 139949, 377302,
    142056, 189262, 109255, 11557, 123099, 10377, 68244, 125641, 112568, 27597, 236361, 49277,
    35827, 151069, 369117, 221081, 103338, 12971, 13962, 187115, 16542, 315036, 163251, 4904,
    187137, 31714, 268223, 12209, 150728, 40533, 300353, 269900, 101082, 30723, 150817, 136609,
    123256, 169225, 299084, 37909, 1219, 161360, 53916, 11952, 244192, 147328, 29411, 62176,
    139383, 13065, 189342, 311513, 288177, 169741, 4058, 14912, 287801, 13249, 81569, 125825,
    272988, 371614, 362099, 36443, 73252, 228280, 105533, 131070, 273499, 167255, 110268, 201382,
    343878, 330369, 15890, 85287, 331705, 147567, 143640, 124563, 149522, 213046, 19357, 317967,
    6533, 330440, 235068, 370901, 173636, 272071, 409174, 9376, 363645, 402345, 319241, 226412,
    205350, 128458]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [53379, 26627, 266321, 205393, 34638, 45157, 308, 26922, 34712, 138, 242098, 166768, 26792,
    42541, 49509, 193431, 27915, 68270, 314898, 228052, 377302, 42579, 470, 248829, 10377, 189262,
    199226, 94537, 161360, 101241, 48257, 49277, 29273, 151069, 63709, 112568, 208843, 49472,
    236361, 123099, 79112, 104745, 195350, 129947, 299084, 95416, 199634, 103150, 136451, 80643,
    200060, 206298, 81345, 169741, 16542, 293687, 10121, 100677, 286008, 44634, 70766, 260835,
    35827, 40533, 125641, 30723, 142186, 150963, 125765, 1467, 37908, 1336, 105311, 267850, 29411,
    321435, 189342, 311513, 288177, 208930, 103720, 217701, 268584, 73252, 299530, 16559, 316156,
    131070, 273499, 50223, 31622, 110258, 330369, 15890, 185886, 31714, 164730, 85289, 239918,
    144501, 338193, 123461, 31908, 305166, 369607, 19357, 313393, 293144, 409174, 9376, 376877,
    399960, 423592, 319241, 220062, 129126, 205350, 128458]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [69615, 69646, 45157, 166768, 205393, 94146, 42578, 34638, 66942, 69751, 293641, 193431, 49334,
    94109, 34777, 38953, 375980, 45750, 340027, 79112, 48884, 94401, 150817, 168431, 298999,
    189262, 109255, 112538, 101113, 142056, 115819, 11712, 359956, 11952, 80643, 102299, 280292,
    49277, 45353, 35827, 64866, 221081, 129771, 210721, 105311, 177397, 71397, 163403, 36326,
    187137, 47065, 85287, 354972, 300361, 269900, 129947, 136609, 123256, 168477, 95015, 112568,
    127405, 266485, 161360, 369117, 244192, 149046, 248878, 321435, 45491, 311513, 292437, 287801,
    180829, 109553, 116776, 151601, 16454, 371614, 362099, 36443, 233732, 97788, 228260, 189787,
    117665, 153190, 43158, 262052, 65410, 105533, 363928, 73677, 4308, 16863, 343878, 110303,
    212400, 361658, 153457, 346293, 261830, 123858, 331705, 17601, 129375, 16279, 208317, 149442,
    198809, 123956, 385724, 120590, 264835, 24500, 403892, 433820, 353602, 319241, 217255, 122740,
    26369, 210696, 104032, 329614, 413858]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [48128, 69646, 166768, 266321, 205393, 66942, 308, 42579, 49509, 147179, 48884, 26922, 94109,
    42541, 52589, 193431, 42950, 375980, 45750, 248829, 330954, 340027, 377302, 298999, 142056,
    43667, 95416, 208837, 199634, 222548, 359956, 48257, 10121, 123099, 286008, 107824, 1267,
    63709, 115819, 29306, 1219, 412989, 80643, 177397, 35827, 64866, 269900, 299084, 112568, 1752,
    11952, 105311, 200060, 81345, 71397, 200354, 117665, 110268, 187137, 47065, 85289, 132662,
    70766, 104745, 44033, 300361, 80608, 136433, 125641, 195350, 129947, 30723, 142186, 199769,
    37909, 217603, 129771, 149060, 206298, 321435, 3897, 311513, 194096, 351646, 208930, 109553,
    36326, 116776, 217707, 372235, 268584, 16454, 362099, 299530, 16559, 65470, 98020, 4308,
    16863, 200560, 4904, 201380, 123782, 281631, 18100, 153483, 143602, 132510, 164730, 273595,
    16279, 199999, 3691, 85972, 149442, 198809, 369607, 223816, 380418, 120590, 403892, 165741,
    217255, 210696, 122978, 129126, 104032, 413858]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [69615, 285603, 114804, 45157, 69646, 9962, 34401, 48461, 260652, 63128, 166768, 100632, 63085,
    63070, 9985, 93954, 27097, 279242, 94146, 42578, 10246, 26880, 78843, 127363, 27053, 69769,
    63974, 157817, 340027, 79110, 142056, 358, 34638, 163754, 139304, 94183, 161242, 157793,
    38953, 34764, 69945, 66330, 325, 94401, 10330, 45764, 94258, 233536, 26763, 94109, 198422,
    268037, 375980, 49334, 11022, 94045, 128523, 45750, 293641, 298936, 400347, 189461, 103199,
    150817, 210721, 189262, 158086, 95671, 1219, 45263, 80207, 49414, 125221, 49430, 79809,
    220348, 101113, 293740, 64866, 112538, 123237, 115819, 49588, 139361, 139874, 199776, 44778,
    266485, 300250, 150663, 222588, 37782, 243499, 35951, 95498, 293907, 266631, 39401, 101082,
    288037, 61777, 136609, 71036, 52902, 127405, 11182, 222531, 361602, 11712, 247834, 70295,
    43973, 65093, 354972, 107824, 129520, 1263, 300361, 125696, 136928, 35101, 150858, 63289,
    268097, 27534, 158267, 293876, 112568, 80444, 11097, 161360, 1336, 11776, 268507, 36113,
    170684, 139081, 142853, 193660, 188329, 223207, 158502, 294212, 108002, 270894, 96337, 28914,
    45491, 151167, 82186, 71397, 163403, 103694, 43086, 209180, 350458, 67484, 109764, 72263,
    84458, 130703, 233732, 97788, 107420, 340999, 65410, 288203, 362150, 187137, 110303, 212400,
    153457, 196642, 337403, 212437, 14664, 226960, 325305, 72692, 3589, 340074, 47169, 44353,
    189951, 325322, 35852, 282176, 44033, 287242, 269900, 128735, 300573, 101638, 149046, 196565,
    116078, 333728, 114942, 209451, 29479, 189721, 38195, 326659, 211767, 101156, 294181, 304213,
    68620, 116264, 71766, 317646, 61872, 13960, 186703, 189342, 52838, 367342, 151180, 343398,
    304253, 180829, 71949, 301793, 272207, 299232, 299478, 30996, 46422, 242337, 123675, 326516,
    125825, 71479, 50611, 151601, 130542, 84404, 73193, 16454, 362099, 170768, 36443, 340966,
    126101, 159243, 228260, 228280, 212507, 304737, 43158, 304773, 402659, 262052, 97880, 96863,
    97977, 363928, 73677, 4308, 364965, 278046, 47065, 290244, 153483, 102299, 346293, 166452,
    190288, 85287, 261830, 31768, 337902, 123858, 85339, 341047, 299300, 139173, 17601, 113537,
    294996, 201485, 143726, 362203, 220875, 131550, 5184, 153592, 309260, 127686, 124563, 113554,
    126444, 404926, 194474, 380332, 409645, 320284, 145745, 358061, 202468, 142514, 126553,
    312408, 338292, 362782, 405432, 354006, 420296, 312429, 388456, 224677, 311352, 364538,
    255360, 119416, 191846, 429547, 186163, 211309, 192482, 385724, 397827, 120532, 247464,
    120590, 184094, 414389, 193193, 160141, 386613, 24500, 9928, 420955, 266078, 377237, 226412,
    373495, 329614]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [48100, 78782, 61564, 34382, 26870, 100652, 160729, 44579, 79032, 34777, 217519, 94072, 10590,
    49551, 98, 517, 43623, 269907, 42872, 37651, 94376, 49277, 129739, 11682, 95245, 3719, 260899,
    11272, 360395, 299024, 103338, 42842, 125634, 151069, 123256, 299084, 28405, 211585, 140143,
    291588, 189787, 180917, 164559, 132487, 194403, 356864, 339132, 381492, 351359, 359495, 52111,
    227674, 122709]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [48100, 61564, 34383, 205393, 94057, 26870, 100652, 94072, 34777, 10504, 98, 43623, 26715,
    109255, 269907, 42872, 95245, 1814, 64394, 360395, 129771, 211607, 177397, 42842, 97326,
    70731, 28405, 11505, 29306, 376023, 189692, 130370, 140143, 72187, 220529, 290911, 31231,
    164545, 85201, 132487, 16279, 18526, 98601, 249108, 339132, 232329, 100033, 227674, 319241,
    210696]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [34382, 38925, 26715, 61564, 10050, 268004, 44579, 205393, 100819, 160729, 217519, 98, 10189,
    43623, 26870, 79032, 10590, 517, 42842, 34777, 64898, 79665, 37651, 38795, 94376, 129739,
    45353, 70081, 11682, 37875, 3719, 70655, 11272, 104476, 103338, 317605, 103727, 181586, 42568,
    298915, 61708, 97326, 125634, 38962, 107957, 299084, 11505, 42872, 271381, 29306, 63201,
    80322, 45402, 211607, 222629, 193579, 73066, 291588, 143130, 312903, 355314, 290911, 31231,
    72401, 180917, 35717, 164545, 304965, 331338, 17577, 16279, 139572, 318064, 405960, 403420,
    249108, 339132, 340328, 100033, 52111, 227674]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [34383, 38925, 26715, 61564, 10050, 268004, 205393, 94057, 100819, 39078, 217519, 43623, 129688,
    1814, 282347, 38795, 34777, 28334, 412989, 104476, 37651, 129739, 70081, 11682, 37875, 320576,
    129771, 103727, 44854, 298915, 61708, 38962, 299113, 11505, 271381, 29306, 3719, 11272, 80322,
    217603, 360395, 211607, 193579, 242334, 17786, 317605, 73066, 72187, 290911, 31231, 35717,
    164545, 189819, 85201, 304965, 278234, 17577, 16279, 139572, 332131, 318064, 263598, 74736,
    197294, 184659, 340328, 100033, 227674, 210696]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [48100, 48128, 34383, 48461, 260652, 9985, 69646, 63070, 166768, 27053, 100652, 205393, 53392,
    94045, 26763, 233536, 94057, 42578, 38925, 26922, 52589, 49509, 107879, 26884, 340027, 286008,
    69945, 48884, 298915, 27123, 66330, 358, 26715, 293740, 93989, 139304, 70010, 107824, 10330,
    34764, 147179, 95179, 375980, 163754, 142056, 293641, 331041, 10504, 330954, 94401, 42950,
    186641, 11018, 338040, 45750, 157892, 45960, 63605, 95202, 140034, 95152, 364363, 103199,
    412989, 28007, 94109, 193431, 115819, 48240, 163067, 260761, 49588, 79904, 247834, 79665,
    11952, 298999, 64866, 150817, 12003, 44778, 52902, 205882, 64394, 359956, 129771, 300361,
    42645, 61781, 136609, 44760, 139361, 217603, 37782, 177397, 44854, 1267, 44033, 136433,
    125696, 269900, 63289, 288037, 158118, 1814, 1826, 158267, 112568, 28549, 80444, 101638,
    11097, 266485, 360395, 294278, 198499, 142853, 169806, 294111, 123675, 270915, 72187, 240525,
    325322, 107067, 35951, 95498, 287242, 293907, 37875, 136928, 158086, 150858, 64884, 112545,
    199769, 11505, 29306, 127405, 105311, 380106, 211607, 405465, 294125, 80643, 299329, 36113,
    114942, 222743, 36137, 206298, 189721, 38195, 321435, 212145, 52838, 367342, 151180, 112357,
    71397, 101423, 261369, 351646, 49814, 223663, 101942, 109764, 82491, 125825, 239639, 130542,
    340966, 143848, 233732, 304737, 97899, 66553, 97988, 84740, 320093, 282247, 261728, 131189,
    123782, 187137, 212400, 47065, 132510, 206758, 132698, 3589, 16279, 220875, 30614, 322687,
    97203, 149405, 80608, 46121, 291514, 80354, 293038, 196565, 12720, 211062, 81780, 54215,
    46281, 12971, 340655, 2251, 304253, 194096, 14076, 109553, 139040, 235549, 116776, 270808,
    12528, 130067, 101930, 326516, 103748, 268584, 362099, 36443, 84458, 186711, 143221, 72341,
    15126, 290911, 97788, 228260, 31231, 228393, 304773, 50767, 262052, 143369, 73501, 288203,
    268364, 83465, 97977, 362150, 65470, 163215, 236833, 98006, 337601, 4308, 16863, 223053,
    280516, 55251, 218071, 144166, 200560, 166389, 309152, 304536, 313002, 270604, 131181, 56450,
    309195, 344093, 4904, 110268, 85131, 61976, 259721, 85201, 110303, 364965, 278046, 290244,
    18100, 153457, 211157, 164730, 15995, 123858, 273595, 14664, 147537, 209391, 72692, 149370,
    338193, 362203, 285461, 50350, 340099, 44353, 271426, 124563, 295191, 416308, 123956, 369607,
    418692, 416321, 223816, 195529, 394470, 182353, 432763, 335962, 427031, 218953, 206994,
    410984, 305965, 335110, 20425, 22643, 339132, 306915, 120532, 387869, 339938, 120590, 228774,
    377410, 245871, 382197, 380799, 257381, 369981, 412876, 99609, 340855, 232329, 289695, 179848,
    423945, 339578, 373259, 24500, 77380, 184961, 417336, 347823, 100033, 240230, 257915, 232792,
    403892, 146531, 405606, 146762, 333467, 165741, 160511, 407515, 163337, 298467, 279541,
    383482, 350777, 377243, 426280, 141891, 210696, 415649, 129126, 104032, 373495, 429710,
    329614]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [69615, 114804, 285603, 9962, 195208, 45157, 63075, 308, 61564, 10246, 94146, 303682, 34638,
    10414, 49334, 34531, 38953, 268037, 94258, 49314, 311068, 63974, 39078, 28405, 350458, 93954,
    10128, 66942, 42842, 1263, 64898, 11712, 139081, 163403, 103727, 35852, 282176, 95245, 199776,
    150631, 161360, 1336, 376023, 222588, 210721, 268507, 200060, 29436, 61872, 45491, 82186,
    343398, 5330, 180829, 103694, 71479, 151601, 158708, 84404, 107420, 367364, 166452, 261830,
    31768, 341047, 325305, 139173, 17601, 131550, 354974, 190750, 309307, 18526, 98601, 293320,
    19859, 126557, 385724, 414389, 340328, 386613, 122147, 433820, 319241]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [21, 114804, 195208, 63075, 34396, 308, 61564, 43667, 295, 10414, 94281, 66942, 248829, 39078,
    266321, 94465, 49314, 235407, 64625, 10121, 311430, 10128, 125661, 48257, 103727, 93954,
    260733, 470, 205828, 208837, 233598, 350458, 80848, 200354, 126081, 266816, 85289, 35032,
    125641, 30723, 64898, 63210, 377302, 260088, 200060, 29436, 299453, 45491, 82186, 208930,
    43086, 161565, 71479, 170816, 367365, 98020, 17151, 136870, 55999, 85080, 31768, 350484,
    74238, 98601, 422125, 19859, 418748, 263445, 388377, 184659, 276571, 174391, 388697, 340328,
    234714, 382457, 404757, 397410, 356634, 407525, 141884, 298700, 205121]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [69615, 114804, 285603, 9962, 295, 69727, 100819, 10050, 94146, 34638, 69769, 43848, 37651,
    38953, 43667, 10246, 129688, 63128, 49314, 39078, 268004, 311068, 11682, 11712, 79880, 63974,
    129520, 161360, 1336, 11272, 268499, 139081, 45491, 163403, 103727, 350458, 147739, 69929,
    293876, 39857, 208837, 71050, 1044, 303910, 13960, 82186, 242334, 4058, 180829, 103694, 43086,
    181248, 123640, 261269, 71479, 151601, 107420, 367364, 131225, 166452, 261830, 31768, 341047,
    325305, 278234, 17601, 131550, 354974, 74238, 404926, 190750, 139572, 332131, 385724, 237968,
    414389, 366185, 184659, 340328, 102891, 370387, 234714, 122147, 433820, 135752]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [69615, 21, 195208, 9962, 34396, 266321, 10414, 308, 129688, 94366, 43667, 38953, 37651, 100819,
    66942, 268004, 161360, 78806, 43848, 295, 39078, 94729, 208837, 127269, 48257, 10128, 1336,
    71949, 36356, 103727, 147739, 350484, 124473, 28334, 158255, 49617, 64898, 63210, 71050,
    125661, 62215, 45491, 180829, 208930, 200354, 71479, 217885, 73614, 16842, 131225, 131240,
    85289, 325305, 17601, 43342, 19859, 418748, 263445, 243028, 328928, 184659, 342457, 115346,
    417450, 388697, 340328, 422770, 370387, 285303, 234714, 382457, 226307, 122982]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [48100, 21, 166768, 63070, 48117, 266321, 208152, 49509, 308, 10121, 10128, 66942, 63165,
    298915, 157817, 26922, 280293, 205379, 26884, 38934, 340027, 45181, 10414, 286008, 193351,
    69945, 260733, 430, 61579, 38925, 94057, 220100, 199413, 44634, 470, 107824, 10466, 45875,
    10798, 27885, 272391, 161400, 248829, 94498, 104366, 63605, 53594, 193431, 95095, 260761,
    39219, 103223, 79452, 43882, 373904, 10504, 129448, 255580, 139985, 220358, 301777, 63625,
    136346, 945, 268073, 195808, 11845, 39029, 11537, 104162, 199634, 79904, 177860, 95202,
    125661, 334896, 94544, 360395, 79572, 205510, 11461, 340879, 158283, 48257, 11617, 139875,
    69443, 95416, 163889, 199769, 907, 269959, 168458, 163826, 1814, 11797, 35032, 279574, 64884,
    291514, 195350, 28126, 226557, 208843, 70766, 136928, 1130, 168477, 293889, 61781, 37908,
    269628, 136413, 1676, 104594, 205882, 39377, 125641, 129902, 127409, 35414, 70501, 310438,
    11505, 80444, 176009, 12226, 80631, 150631, 66431, 80964, 405457, 81022, 266711, 140074,
    291528, 343387, 180377, 229475, 167091, 400356, 331056, 116762, 169806, 270915, 103748,
    100978, 1857, 380106, 260088, 2413, 130120, 12631, 266688, 64822, 270776, 12680, 54196, 82836,
    211062, 45451, 62164, 220487, 196453, 217777, 129171, 200241, 65308, 325273, 201669, 178842,
    151370, 112357, 290151, 117430, 321372, 195859, 194096, 351051, 110047, 136745, 13265, 243796,
    72075, 54560, 101432, 36356, 206562, 303186, 31019, 44856, 220831, 71479, 72187, 272502,
    70541, 49950, 266485, 189593, 369339, 116655, 177385, 198640, 80643, 147307, 286902, 36137,
    2531, 335544, 61893, 52838, 103670, 44189, 107937, 208930, 243661, 288275, 235728, 272207,
    233704, 181265, 236453, 49814, 226847, 13321, 130067, 101930, 217707, 160952, 72197, 277881,
    107466, 304773, 65066, 198617, 262069, 82612, 40921, 170350, 255763, 339711, 137380, 139487,
    317702, 117806, 201270, 233776, 162306, 143485, 280149, 151924, 30212, 200560, 55999, 313002,
    36664, 108459, 3447, 229777, 137489, 273524, 309195, 17250, 259721, 364965, 281631, 36781,
    271568, 143602, 132510, 273236, 85289, 15995, 132603, 17593, 201500, 17699, 270836, 5642,
    63255, 5227, 220451, 206298, 42884, 313165, 206505, 193607, 367342, 14042, 54455, 269606,
    109553, 72104, 299494, 143946, 65433, 40892, 56346, 189819, 44276, 351911, 97954, 138812,
    50861, 152434, 222401, 189862, 4301, 367365, 326645, 73682, 389553, 268382, 262107, 383535,
    273131, 31286, 273162, 73748, 3230, 180711, 112828, 301936, 252796, 300536, 72605, 132060,
    190182, 335620, 415009, 194222, 190199, 151811, 55170, 55191, 341147, 45539, 333758, 67054,
    84935, 212579, 280516, 96947, 105724, 45564, 140479, 331669, 190239, 162321, 15677, 351098,
    266830, 15760, 110258, 261759, 30293, 62376, 53170, 17272, 30321, 65694, 85223, 17301, 48664,
    51114, 185886, 209357, 15940, 164404, 212675, 175990, 166437, 190288, 164730, 205770, 51141,
    47108, 250710, 337902, 62467, 331418, 288258, 132662, 186059, 149970, 123902, 102324, 98362,
    171124, 149370, 62538, 126390, 14674, 223069, 218480, 74040, 170601, 16279, 340099, 178224,
    3655, 153617, 124812, 357491, 239787, 222858, 81345, 181248, 258473, 139444, 250669, 96875,
    50917, 250453, 97988, 98006, 337601, 130846, 147747, 212075, 107513, 181468, 200469, 280417,
    143526, 209315, 313125, 271645, 55264, 305048, 132408, 212655, 117192, 132580, 176969, 109977,
    131371, 262232, 295087, 350484, 189950, 153636, 112868, 177577, 256139, 393720, 213130,
    327498, 322905, 133146]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [197851, 315807, 362538, 337455, 133262, 223816, 118522, 213218, 209731, 86516, 429741, 375865,
    288580, 244627, 133325, 431469, 395684, 401045, 254543, 427375, 201859, 249035, 417050,
    365718, 270464, 267268, 425129, 255065, 133370, 213400, 427379, 6149, 6160, 19126, 341558,
    402015, 404182, 397731, 19253, 394470, 416338, 182295, 177594, 213525, 244843, 268999, 133534,
    213541, 355598, 6460, 87027, 274407, 416356, 133573, 305504, 425244, 241489, 19512, 427404,
    421066, 271708, 182444, 202231, 19677, 427031, 287848, 425690, 398290, 309573, 431775, 244938,
    391239, 145843, 319712, 359927, 400205, 206995, 207059, 207093, 330921, 327683, 126557, 20159,
    367525, 332119, 367544, 87474, 245037, 133934, 407102, 148367, 208344, 146172, 408835, 332218,
    191375, 191430, 210057, 191450, 335110, 214061, 38623, 227143, 32545, 377410, 245871, 426956,
    8418, 161691, 243028, 369945, 186556, 303416, 380799, 347440, 120818, 238291, 76676, 303030,
    90503, 411579, 168076, 276118, 307105, 429771, 380829, 257416, 241742, 23460, 192752, 342223,
    410383, 379739, 321045, 249191, 232012, 289483, 399195, 59872, 278593, 77058, 421793, 264593,
    264608, 426674, 60056, 347643, 349531, 417327, 365293, 184423, 395610, 289587, 107696, 368026,
    379836, 90873, 264674, 207615, 350608, 349623, 106614, 189061, 264826, 355097, 328928, 411263,
    60224, 232247, 232285, 378008, 91182, 330628, 400280, 324422, 342457, 99799, 276649, 307549,
    321826, 324494, 179848, 417450, 399264, 193290, 284131, 370309, 361583, 414586, 204262,
    156546, 24345, 184891, 121631, 339611, 370329, 60667, 395456, 60679, 402999, 347786, 392453,
    363399, 405453, 265390, 404673, 292941, 422770, 285281, 342754, 289756, 78142, 238757, 298065,
    234714, 278850, 382457, 219855, 235910, 78255, 78256, 122147, 433161, 146560, 293413, 141602,
    366606, 25361, 248529, 419362, 25453, 157039, 204520, 335358, 277229, 319010, 279749, 430663,
    78373, 333394, 259053, 424173, 428964, 210555, 378677, 138350, 324787, 239039, 364281, 52278,
    135273, 421007, 395998, 185435, 320005, 308391, 351438, 380958, 146754, 315545, 185482, 61126,
    333467, 269521, 308464, 162957, 108686, 351613, 366943, 233183, 333510, 52352, 383482, 298486,
    298556, 175401, 402355, 217139, 319181, 204793, 280285, 384478, 325570, 141810, 135812,
    406424, 26103, 141847, 290789, 350794, 210612, 61313, 321868, 334882, 141884, 226307, 404845,
    266084, 350267, 423909, 429945, 26390, 185610, 43510, 122978, 168319, 415649, 78641, 129126,
    123006]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [93888, 285603, 38754, 100652, 34396, 37526, 93954, 26627, 27078, 34383, 138, 235259, 34463,
    78873, 42541, 37586, 35174, 233536, 124487, 39274, 205393, 94465, 10417, 78806, 10330, 48884,
    64455, 125476, 279275, 42579, 292405, 79372, 266383, 272265, 107018, 148671, 26994, 161322,
    553, 94703, 178760, 100885, 163754, 376023, 115853, 205828, 369021, 42645, 139361, 53740,
    129771, 358, 228052, 233598, 125181, 359962, 107067, 95334, 11533, 311097, 27960, 45999,
    11942, 140305, 95362, 64898, 1235, 205582, 272082, 30716, 150858, 30723, 293038, 269911,
    12040, 64394, 103489, 40533, 64798, 29273, 198627, 64949, 322471, 294125, 200060, 254674,
    176041, 65316, 158650, 335591, 201244, 97659, 147245, 104745, 44593, 268236, 11123, 35951,
    44658, 80608, 287242, 80590, 158086, 80354, 39399, 115886, 95245, 142186, 101103, 112545,
    95547, 95554, 211607, 200044, 288059, 193980, 1924, 142922, 253873, 241222, 206487, 272485,
    228202, 67197, 139040, 130471, 243670, 54957, 12552, 268178, 73367, 50767, 165877, 362150,
    171153, 273499, 143546, 132279, 229761, 43276, 237174, 164672, 312912, 178185, 31696, 147831,
    40434, 205788, 30483, 65765, 212131, 212706, 158880, 139025, 12195, 46240, 63709, 28549,
    10944, 260860, 268487, 211585, 375259, 293204, 190333, 193531, 189700, 414025, 46281, 81114,
    199850, 39981, 200205, 101423, 16417, 14076, 351646, 350475, 125731, 229347, 211552, 331074,
    167369, 304292, 317684, 40245, 233775, 116514, 124746, 84735, 311164, 18002, 98020, 164629,
    243905, 110166, 212537, 408420, 271614, 153328, 266810, 136870, 301972, 109031, 375456, 56450,
    85080, 201380, 178170, 85205, 17288, 29147, 290096, 17360, 179423, 31739, 309232, 152987,
    229093, 109614, 84166, 279426, 337387, 201530, 152113, 316729, 199999, 340540, 127686, 416321,
    392932, 282872, 86346, 392283, 239961, 357914, 125319, 220223, 268980, 213491, 191149, 313393,
    349022, 87099, 6629, 333800, 209910, 419967, 251297, 241522, 394514, 293144, 422074, 182592,
    202456, 398784, 394593, 336010, 202557, 380418, 406872, 429828, 336432, 245961, 326803,
    120852, 102845, 429154, 350628, 349685, 336712, 184624, 174328, 276571, 353347, 60352, 388675,
    197195, 24080, 60479, 289695, 330106, 91574, 91649, 297988, 146426, 414633, 371250, 257893,
    425607, 381158, 138968, 407515, 414674, 356634, 135488, 359235, 175436, 226170, 407531,
    210655, 308689, 298696, 233368, 205121, 141891, 329938, 61510, 399610, 421906, 395553, 169144,
    413858]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -1, -4) (1, 1, 0)
  c65 = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [195208, 63075, 66776, 98, 78782, 206, 107879, 94070, 9985, 43606, 78892, 45204, 34638, 150256,
    10280, 79003, 312797, 53562, 260777, 229285, 199190, 27915, 101241, 10232, 266450, 49314,
    95311, 64625, 101557, 79809, 151002, 11977, 281645, 151034, 196429, 299959, 301622, 14980,
    64777, 142828, 94996, 35827, 61740, 39866, 11097, 169234, 112369, 158944, 243534, 293987,
    49472, 130276, 248892, 96540, 15210, 170473, 401975, 309141, 187515, 80346, 48592, 1377,
    158236, 129947, 1467, 68395, 49997, 3749, 64960, 217755, 208221, 181238, 50526, 82186, 270754,
    226821, 40690, 103720, 181307, 126081, 189828, 140746, 112489, 241269, 105493, 55063, 164266,
    68740, 198742, 131070, 179564, 4893, 110282, 330369, 97002, 164396, 84004, 38508, 144501,
    240525, 5652, 248247, 56550, 98601, 378913, 6298, 369478, 213609, 148302, 326173, 51699,
    203676, 376825, 339394, 257595, 24029, 348325, 365224, 184988, 286140, 240261, 138493, 333545,
    308715, 314801, 411810]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -1, -8) (1, 1, 0)
  c66 = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [195208, 160677, 69618, 94153, 66776, 43606, 78782, 9985, 61588, 69834, 78892, 10198, 79003,
    150256, 205426, 94366, 48513, 34597, 260806, 10232, 103034, 44556, 95311, 27915, 53965,
    199190, 242108, 139305, 70582, 1377, 61740, 281645, 272420, 151034, 28278, 293987, 299959,
    303975, 220496, 113062, 242412, 83045, 270809, 170473, 142828, 53976, 101577, 1154, 189538,
    71083, 1467, 3724, 169234, 112368, 70483, 147328, 270789, 248892, 82966, 140348, 80848,
    200354, 188359, 179498, 4205, 196660, 94996, 158236, 28341, 95218, 28562, 71036, 49997,
    196429, 243534, 235467, 64960, 3796, 181238, 82186, 284714, 337860, 222049, 40690, 312858,
    315008, 181307, 229492, 126081, 209227, 15210, 130770, 140746, 112489, 83465, 72454, 382692,
    105493, 55063, 68740, 84948, 131070, 179564, 206680, 82712, 4893, 348530, 309057, 330369,
    164396, 320678, 223451, 211178, 65733, 117927, 248247, 84303, 56550, 341303, 378913, 218873,
    335949, 213609, 138029, 396068, 271743, 383682, 343229, 326173, 321085, 321809, 276482,
    225349, 257595, 63888, 24029, 340317, 365224, 417519, 93129, 350781, 217232, 378098, 210696]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -3, -8) (1, 1, 0)
  c67 = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [195208, 63075, 48461, 206, 107879, 112224, 39078, 45204, 61588, 10280, 136264, 150256, 260777,
    94109, 311430, 295, 48513, 312797, 139305, 440, 43667, 279590, 79809, 79746, 101241, 266450,
    49314, 64625, 1267, 29306, 64114, 293732, 10931, 247834, 79019, 147135, 70582, 11977, 1826,
    151002, 220130, 163712, 299959, 303057, 29799, 301622, 14980, 48592, 71083, 44778, 11097,
    49588, 112369, 158952, 3749, 148981, 248892, 50526, 223663, 131054, 401975, 187137, 271584,
    147537, 209391, 44033, 260958, 136433, 37875, 1617, 61740, 28562, 1467, 52902, 409798, 64960,
    382683, 5313, 12720, 97581, 40046, 82186, 226821, 181307, 80848, 116447, 200354, 229492,
    126081, 228393, 189828, 112489, 105493, 4308, 16863, 164266, 198742, 17155, 17245, 187515,
    131191, 333771, 281071, 61976, 143586, 47065, 177467, 18100, 153483, 152904, 206144, 262249,
    256029, 240525, 5652, 153607, 98601, 357882, 197856, 6298, 86815, 369478, 351282, 188935,
    51699, 99609, 376825, 423945, 388697, 348325, 184988, 417519, 299896, 286140, 290719, 397410,
    298467, 308715, 314801, 210696, 104032]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, -1, -8) (1, 1, 0)
  c68 = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [38771, 66776, 94281, 43606, 206, 39078, 69834, 64035, 61588, 279566, 45204, 69762, 139832, 481,
    295, 312797, 266450, 34597, 52686, 293740, 139305, 311430, 260806, 79924, 375980, 199190,
    103034, 43667, 48513, 409798, 124473, 220130, 247834, 44019, 1267, 11977, 28341, 281645,
    272420, 235467, 242412, 83045, 14980, 70582, 53965, 80557, 101577, 129947, 44760, 71083,
    208221, 3796, 40046, 38338, 140348, 50597, 80848, 158692, 200354, 4205, 167257, 56167, 65726,
    147537, 209391, 153607, 26715, 142828, 80346, 94996, 44033, 1377, 37875, 38962, 1154, 108383,
    104753, 48951, 36028, 1467, 11097, 136624, 64960, 189638, 29364, 12720, 81780, 253943, 50526,
    107200, 181307, 229492, 228393, 65385, 15210, 223366, 189828, 382692, 84948, 17155, 287468,
    47036, 309057, 126315, 47065, 177467, 164396, 18100, 211157, 153481, 152904, 380273, 223451,
    288344, 331548, 325243, 38508, 262249, 256029, 259287, 84303, 367425, 369478, 396068, 271729,
    343229, 348315, 376825, 365405, 184659, 257595, 63888, 388697, 99994, 373259, 184988, 417519,
    156653, 286140, 217085, 37433, 333628, 210696, 233534]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, -3, -8) (1, 1, 0)
  c69 = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [38754, 34396, 160677, 38771, 93954, 66776, 26627, 34383, 27078, 69705, 138, 43606, 78806,
    61588, 34671, 64035, 43848, 10198, 69834, 293732, 35174, 48884, 124473, 39274, 129678, 94183,
    157885, 66880, 279566, 34597, 26994, 94465, 69762, 103034, 139305, 94358, 217497, 161322,
    48513, 169467, 266383, 126940, 39362, 279275, 34992, 292405, 10735, 52686, 322447, 199190,
    260806, 63987, 272265, 70582, 272420, 235467, 42645, 29273, 53740, 272030, 138723, 100885,
    842, 286077, 95025, 243534, 290002, 79559, 70442, 553, 311050, 53965, 80346, 80561, 30716,
    45284, 95334, 166788, 94996, 1267, 28341, 95362, 79646, 189538, 1016, 291477, 180253, 359962,
    53978, 104745, 107067, 1377, 30723, 94799, 247834, 39333, 11372, 129769, 142828, 80608,
    158236, 70877, 210953, 281645, 104619, 71036, 53902, 36040, 280362, 286161, 160879, 375263,
    414025, 80848, 54957, 335591, 44019, 70698, 35852, 40533, 37875, 140313, 101577, 115886,
    286834, 101602, 49928, 63709, 108383, 10944, 36028, 28562, 71083, 39553, 28278, 63210, 64949,
    196429, 149924, 268487, 260216, 29354, 3796, 294148, 348720, 68423, 64858, 242412, 163602,
    110059, 130471, 140348, 255325, 228098, 12552, 200354, 229492, 84735, 218107, 331548, 212131,
    44593, 268236, 199232, 233644, 96114, 163797, 39399, 142186, 267664, 1467, 95547, 28587, 3724,
    136624, 64960, 303975, 46267, 382683, 299179, 254674, 64987, 253943, 270789, 199850, 261347,
    294257, 176041, 220496, 400881, 113062, 162058, 243600, 82186, 35603, 43101, 315008, 211552,
    270809, 123346, 50767, 125896, 50811, 118048, 4205, 382692, 151752, 346772, 5468, 209232,
    65586, 108052, 51003, 266810, 313038, 348530, 252927, 85258, 40434, 369271, 196660, 223451,
    56167, 65726, 294385, 30628, 44035, 95245, 1154, 101103, 103391, 205848, 42985, 322471,
    111580, 104641, 71810, 62215, 55644, 186679, 340062, 13985, 159115, 82113, 16417, 209535,
    389022, 73367, 65385, 302173, 15210, 223366, 181388, 105493, 181444, 18010, 98020, 243909,
    140825, 255328, 351941, 65525, 67253, 30068, 108045, 55131, 151769, 164292, 270402, 267067,
    140857, 407827, 371591, 268389, 73858, 194240, 139530, 151859, 268439, 84948, 261683, 271614,
    170473, 140908, 46560, 136870, 301972, 375456, 337412, 344261, 17220, 43276, 320114, 4893,
    164672, 85201, 309057, 330369, 401986, 17288, 278046, 126315, 290096, 17360, 226953, 164396,
    132433, 30365, 397857, 226519, 62455, 55442, 139173, 229093, 256029, 259287, 17683, 17714,
    279426, 152113, 84303, 244456, 230200, 357914, 405685, 378913, 213356, 288630, 369478, 313393,
    19581, 202176, 6589, 6600, 425288, 349022, 6629, 138029, 394514, 396068, 414096, 383682,
    337214, 182592, 337497, 336010, 138102, 271096, 419739, 309654, 326153, 339966, 369498,
    343229, 336436, 348315, 358717, 397177, 428042, 194942, 76852, 286466, 121052, 427324, 339273,
    180103, 365405, 259489, 320374, 260420, 222160, 349685, 257595, 377760, 393338, 340317,
    393353, 417519, 24532, 25256, 66097, 371809, 375963, 373739, 317346, 269473, 424538, 185310,
    135080, 241885, 378611, 412457, 92698, 92729, 428108, 432646, 422822, 407515, 165758, 217085,
    135488, 217152, 350781, 331578, 330889, 279129, 93456, 308689, 329938, 210696, 169144]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -3, -4) (1, 1, 0)
  c70 = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [93888, 37517, 69618, 285603, 100652, 37539, 205393, 78782, 233536, 34459, 226448, 142043,
    79003, 78892, 94215, 94703, 42541, 163754, 235251, 27222, 205426, 242108, 44556, 27915,
    293038, 10419, 205707, 376023, 45999, 293987, 299959, 205582, 63112, 10330, 80354, 208823,
    70483, 39180, 83045, 181307, 74022, 107018, 481, 11123, 158086, 46240, 95631, 112545, 269911,
    95534, 11899, 125181, 200040, 293204, 96227, 193531, 66443, 40062, 291560, 284714, 101423,
    228202, 337860, 338102, 357222, 73670, 153328, 55982, 143546, 309231, 98203, 147831, 320678,
    126344, 117927, 131550, 392283, 335949, 202304, 114238, 398784, 326173, 24080, 371250, 233307,
    378098, 254308]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -5, -8) (1, 1, 0)
  c71 = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [43, 37517, 285603, 69618, 34511, 37539, 78782, 48166, 38876, 136217, 34459, 235251, 226448,
    48805, 64491, 27864, 108705, 293987, 115400, 163754, 63112, 94215, 205426, 94561, 150764,
    376023, 314938, 10097, 42541, 208466, 78892, 94458, 94261, 44556, 94010, 27915, 95104, 1592,
    43709, 94921, 375980, 290988, 34884, 63277, 28252, 70980, 45940, 303892, 299959, 205578,
    376049, 80891, 55982, 107018, 481, 1617, 95631, 80371, 11839, 44074, 2298, 61803, 208823,
    95534, 268124, 40062, 2973, 341079, 325289, 262362, 96845, 242376, 261422, 84974, 131026,
    85760, 131379, 131550, 67642, 86715, 56959, 335949, 358641, 420419, 207563, 425184, 329597]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -7, -8) (1, 1, 0)
  c72 = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [93888, 100652, 180177, 48166, 136217, 34459, 48805, 104069, 205393, 233536, 235251, 78873,
    226448, 139832, 124487, 64483, 26940, 94281, 728, 94703, 295, 39078, 10330, 43667, 42541,
    163754, 163881, 125476, 481, 290988, 38962, 293038, 205828, 150858, 48240, 11942, 95078,
    205582, 358, 375980, 11977, 80354, 112545, 61803, 269911, 95534, 303892, 211607, 208221,
    143546, 132279, 177467, 272082, 11123, 158086, 46240, 11839, 205707, 12040, 351038, 189638,
    229323, 293204, 12692, 12720, 81780, 39981, 241222, 291562, 228202, 72988, 65316, 50597,
    262362, 40245, 189828, 242376, 300519, 84974, 131026, 17155, 153328, 286236, 109031, 82749,
    147831, 153481, 152906, 47125, 288344, 309232, 30483, 30506, 262249, 125317, 171792, 353949,
    390836, 398784, 416370, 420743, 23809, 184659, 276571, 24080, 60479, 99994, 345701, 414633,
    226002, 238863, 359235, 326976, 217232, 329597, 233534, 399610]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, -5, -8) (1, 1, 0)
  c73 = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [93888, 37517, 69618, 37539, 48166, 180177, 142043, 136217, 226448, 64491, 48805, 27222, 10994,
    68311, 61678, 43667, 79996, 108705, 239547, 26940, 314938, 94281, 94010, 94921, 270046,
    147229, 293038, 11942, 10330, 44556, 358, 38962, 150764, 208823, 39078, 481, 26715, 375980,
    290988, 80354, 112545, 61803, 158139, 1045, 35438, 11899, 70483, 303892, 127502, 82106,
    228202, 80891, 126344, 362203, 107018, 208466, 68364, 272082, 103488, 129527, 158086, 1617,
    46254, 80371, 163885, 11839, 95534, 12040, 42598, 39180, 299329, 322521, 12720, 39981, 359982,
    291562, 101423, 55699, 262362, 96845, 242376, 300519, 131026, 132279, 82749, 85030, 153481,
    236954, 47124, 288344, 309232, 262249, 50377, 352221, 287831, 330458, 390836, 139709, 416370,
    47539, 433088, 250040, 257495, 425184, 23809, 321104, 204144, 319864, 216644, 176632, 286140,
    226002, 329597, 233534, 399610]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, -7, -8) (1, 1, 0)
  c74 = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [93888, 100652, 34396, 37526, 34383, 279233, 208489, 94281, 45204, 61588, 34459, 107879, 235259,
    64035, 78806, 78873, 63974, 52589, 129688, 233536, 205393, 124487, 124473, 293740, 34561,
    48884, 37584, 49221, 35174, 295, 39078, 79019, 79144, 293641, 139305, 43667, 70010, 266450,
    10330, 64455, 312797, 94109, 26715, 94703, 206, 358, 375980, 161322, 286073, 163754, 235407,
    311430, 178760, 80557, 112254, 728, 199568, 94366, 965, 270394, 147135, 1267, 107067, 112545,
    11533, 794, 220130, 37782, 247834, 222548, 205828, 260860, 27960, 48240, 52918, 28144, 205582,
    272082, 293038, 1826, 64949, 11942, 95078, 28007, 129769, 64798, 279590, 49909, 10931, 49617,
    101103, 64898, 311097, 63210, 2251, 70582, 103489, 35951, 300353, 80608, 290988, 1587, 299113,
    129947, 36028, 29306, 11097, 303892, 211607, 3796, 12692, 254674, 50526, 127799, 14030, 14200,
    50597, 103727, 14980, 84735, 109031, 30483, 158880, 11123, 44033, 287242, 136433, 37875,
    38962, 11977, 158086, 150858, 80354, 115886, 158118, 44760, 104753, 71083, 12040, 52902,
    112369, 1235, 3751, 189619, 217755, 375259, 288059, 392629, 12720, 81780, 12971, 14866,
    206487, 303149, 340647, 72988, 340888, 112718, 304253, 5358, 226821, 351646, 67197, 71427,
    270808, 223663, 335591, 158692, 200354, 229492, 50767, 97899, 304474, 179490, 241259, 362150,
    171153, 292954, 164629, 300519, 309135, 344161, 170505, 132279, 43272, 47036, 187515, 261728,
    14613, 281071, 61976, 187137, 47065, 177467, 205788, 56167, 209391, 316729, 153607, 12195,
    48592, 44658, 42645, 125696, 44053, 1617, 46254, 101577, 62105, 28549, 267664, 28562, 198627,
    205848, 39649, 138743, 136624, 382683, 351038, 61829, 229323, 5313, 29364, 208221, 293204,
    109664, 1890, 222743, 142922, 12374, 39981, 62215, 241222, 12427, 107200, 272776, 151180,
    294470, 199899, 101423, 164081, 65316, 81401, 14076, 12528, 80848, 12552, 284750, 268178,
    36390, 130542, 228393, 262052, 16682, 194171, 40245, 140726, 189828, 116514, 188357, 124746,
    217885, 243905, 140797, 4308, 164266, 209278, 408420, 55224, 55251, 17155, 286236, 136870,
    198171, 304536, 320093, 35746, 4904, 144252, 312912, 111669, 85201, 346286, 178201, 271584,
    18100, 153481, 152904, 31717, 140967, 206758, 380273, 147537, 206144, 84132, 267195, 299306,
    233831, 262249, 256029, 5084, 158874, 362203, 337387, 240525, 199999, 3691, 127686, 84303,
    74238, 97260, 416321, 86346, 357882, 288516, 125317, 400604, 18624, 248984, 148006, 197856,
    145080, 369478, 201973, 142487, 145649, 333800, 394514, 396068, 383728, 402811, 330435,
    213773, 407985, 394593, 202557, 254753, 393885, 98876, 418748, 409882, 325666, 188935, 257381,
    283969, 343229, 245961, 326803, 99609, 102801, 361806, 174145, 430043, 386322, 433248, 328777,
    328813, 276509, 184659, 340855, 289633, 394983, 204144, 289695, 388697, 265079, 232530, 99994,
    373259, 184988, 417519, 91649, 134668, 368149, 370387, 285303, 286140, 257893, 265533, 238863,
    425607, 138968, 160511, 93054, 407515, 414674, 298467, 217085, 175436, 402629, 204899, 279127,
    210655, 308689, 141891, 354919, 205213, 205219, 61510, 210696, 399610, 421906]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, -1, -4) (1, 1, 0)
  c75 = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [48128, 195208, 48461, 103014, 26627, 138, 27078, 94425, 112224, 61564, 93954, 94401, 180177,
    310119, 107018, 148671, 150256, 108734, 136264, 330954, 103199, 310693, 359962, 64625, 108757,
    30723, 125181, 11952, 303057, 268487, 42541, 10417, 157892, 268236, 95334, 272426, 44778,
    94666, 163712, 148981, 29436, 301622, 101942, 73501, 98020, 405266, 444, 139025, 104745,
    30716, 101208, 163797, 63289, 49588, 158952, 64394, 53773, 105311, 64960, 200060, 1924,
    199850, 97581, 176041, 200205, 235549, 158650, 97659, 126081, 165877, 126223, 16863, 73718,
    212537, 401975, 85080, 201380, 178170, 143586, 212400, 252920, 131253, 139173, 117906, 220875,
    62052, 144862, 357914, 86815, 313393, 19859, 263403, 351282, 276571, 423945, 340328, 156653,
    370470, 165741, 314801, 100522]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-5, -1, -8) (1, 1, 0)
  c76 = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [66776, 38754, 48166, 26627, 93954, 260674, 27078, 138, 27071, 139832, 481, 180177, 100846,
    107018, 266383, 125476, 42541, 279566, 48513, 292405, 136265, 272265, 330954, 95334, 48951,
    125181, 43848, 39274, 359962, 94465, 140313, 28341, 11067, 61803, 53740, 29799, 94996, 268236,
    30723, 142186, 63709, 272420, 104619, 101639, 998, 228052, 322471, 268487, 176041, 140348,
    73501, 4205, 30506, 53965, 30716, 80515, 1377, 104439, 1154, 158139, 64394, 414025, 253873,
    116152, 327243, 199850, 158650, 73367, 65385, 262362, 98020, 16863, 84948, 30198, 126315,
    17360, 147831, 131253, 164396, 65726, 139173, 260638, 62052, 16308, 279426, 325323, 244456,
    357914, 404101, 313393, 171792, 416370, 379060, 348315, 128324, 365405, 257595, 276571,
    156653, 370466, 100522]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-5, -3, -8) (1, 1, 0)
  c77 = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [48128, 93910, 48461, 260652, 48166, 108734, 27071, 94401, 94425, 107018, 180177, 100819, 26763,
    268004, 308858, 45960, 310693, 310127, 142056, 103199, 330958, 34999, 45750, 125181, 43848,
    53392, 53773, 27236, 79248, 157892, 95334, 11952, 31094, 293907, 272426, 158139, 44778, 998,
    94666, 104893, 29799, 147616, 301622, 241330, 123782, 405266, 139025, 64866, 79725, 28334,
    101208, 28341, 158255, 11067, 61803, 101639, 260894, 49588, 158952, 64960, 136955, 1924,
    327243, 28959, 117454, 235549, 315008, 82491, 16660, 262362, 73501, 193758, 126223, 16842,
    16863, 73718, 212537, 82719, 270604, 143586, 212400, 131240, 252920, 131253, 200604, 14664,
    260638, 285461, 62052, 50399, 325323, 56545, 422125, 218967, 20166, 340498, 316510, 340328,
    156653, 240230, 403817, 165741, 387987, 279541]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-7, -1, -8) (1, 1, 0)
  c78 = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat := [9937]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-7, -3, -8) (1, 1, 0)
  c79 = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [266309, 38754, 34396, 48166, 48805, 26627, 66776, 34383, 138, 208489, 69705, 78806, 27071,
    139832, 63974, 94281, 61588, 45204, 26940, 279566, 205393, 64483, 295, 64035, 78873, 48884,
    34561, 124473, 481, 136217, 226448, 94183, 69834, 39078, 107034, 43848, 79144, 180177, 10330,
    43667, 139305, 39274, 70010, 37623, 26715, 266383, 10735, 358, 311430, 94703, 45961, 136265,
    48513, 79924, 571, 292405, 52686, 842, 199662, 272265, 66359, 70980, 142765, 728, 375980,
    80557, 188390, 247812, 286077, 79996, 369020, 205545, 52918, 319342, 205582, 100846, 260860,
    112177, 11592, 247834, 272030, 94366, 311050, 1267, 1377, 163881, 48951, 291477, 166788,
    11942, 42598, 359962, 272082, 94996, 107067, 45284, 1519, 293038, 95362, 61803, 311097, 794,
    180253, 303892, 109432, 70582, 30716, 80608, 290988, 38962, 28341, 96114, 112545, 79646,
    11839, 44760, 199736, 129769, 294253, 268236, 40533, 300353, 11977, 158238, 44053, 158086,
    115886, 266477, 1154, 101639, 998, 127502, 46265, 322471, 29354, 3796, 254674, 38338, 50597,
    14300, 170849, 218107, 3472, 158880, 334615, 129527, 80515, 37875, 104439, 140313, 163793,
    101577, 80354, 30723, 142186, 101602, 63709, 272420, 158139, 36028, 104619, 71083, 136624,
    382683, 117360, 293204, 294148, 12692, 199833, 12720, 116152, 39981, 241222, 169681, 116325,
    291562, 242412, 72988, 164081, 112718, 226821, 351646, 43101, 140348, 228098, 335591, 287379,
    127623, 50767, 262362, 242376, 223400, 118048, 4205, 65525, 229584, 209278, 3351, 286236,
    109031, 132279, 43276, 187515, 401986, 177467, 85258, 29166, 205788, 397857, 47124, 56167,
    65726, 331548, 141002, 209391, 84132, 30506, 194325, 294385, 62052, 337387, 316728, 53965,
    70877, 46254, 39399, 101103, 210953, 44074, 28549, 104753, 267664, 71036, 12040, 3751, 64813,
    351038, 269971, 229323, 103552, 195280, 414025, 81780, 327243, 270789, 325741, 62215, 294257,
    176041, 159115, 82106, 178060, 107200, 101423, 228202, 65316, 14076, 136709, 389022, 272872,
    266760, 236638, 12552, 36390, 304096, 65385, 325289, 325227, 302173, 96845, 74419, 140726,
    189830, 329659, 15235, 300519, 55062, 164266, 107495, 340093, 36530, 83615, 181017, 197665,
    3253, 288320, 108052, 15528, 84948, 131026, 271614, 301972, 82749, 113410, 14605, 167257,
    312912, 241419, 61976, 111669, 85201, 278038, 126315, 290096, 17360, 405713, 164396, 132433,
    211157, 153481, 152906, 31717, 380273, 369271, 288344, 309232, 55442, 147537, 325243, 206144,
    50313, 335669, 267195, 302557, 250564, 233831, 262249, 256029, 5084, 17683, 362203, 354844,
    199999, 142453, 125317, 368601, 213286, 148069, 313312, 106085, 262888, 295653, 288630,
    220223, 369478, 317980, 313393, 333777, 171792, 145649, 19571, 333801, 396068, 414096, 110574,
    182572, 337214, 402811, 213773, 390836, 393885, 416370, 421922, 326153, 23186, 372067, 343229,
    360902, 284025, 369444, 207563, 77006, 264583, 102801, 361806, 421335, 203688, 370195, 193004,
    386322, 365405, 259489, 276509, 184659, 257595, 204144, 197252, 388697, 99994, 184988, 385296,
    216316, 156653, 345701, 225978, 286140, 226002, 25232, 371072, 370466, 407515, 326976, 337087,
    337100, 220063, 100522, 329597, 210696, 233534, 399610]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, -3, -4) (1, 1, 0)
  c80 = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [93888, 38771, 100652, 93954, 124487, 35174, 34459, 42541, 206, 27078, 27024, 233536, 199190,
    69762, 312797, 103034, 94109, 94782, 125476, 26994, 161322, 266450, 138723, 95334, 123523,
    61678, 205828, 11533, 49551, 293641, 44019, 150858, 243576, 53740, 268487, 211607, 208221,
    193980, 15210, 97899, 153607, 104745, 11123, 35951, 11255, 36040, 95554, 95078, 303971,
    189619, 61829, 82186, 54959, 40245, 171153, 98020, 136870, 170505, 108332, 229761, 83817,
    63771, 252927, 179423, 147831, 40434, 30483, 252976, 161642, 86346, 357914, 288516, 405685,
    352221, 248984, 288722, 383682, 398784, 271096, 409882, 430043, 339394, 93054, 204899, 205209,
    329938]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-5, -5, -8) (1, 1, 0)
  c81 = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [93888, 37517, 38771, 93954, 52571, 27078, 104069, 169467, 27024, 142043, 94921, 69762, 79123,
    208466, 94782, 129678, 199190, 260689, 26994, 94010, 138723, 243534, 161322, 61611, 290002,
    314938, 160879, 106960, 61678, 281559, 147229, 123523, 49551, 103034, 34992, 44019, 150764,
    1045, 35438, 268487, 147267, 299329, 15210, 117142, 27222, 104745, 70698, 68371, 233644,
    189538, 108383, 95534, 36040, 260966, 303975, 130090, 322521, 299413, 236522, 189238, 82113,
    82186, 304253, 123346, 54959, 80891, 181388, 98020, 140908, 46560, 136870, 330369, 236954,
    40434, 117906, 252976, 200763, 50377, 161640, 352221, 287831, 6600, 383682, 398085, 345473,
    339273, 321084, 321104, 307850, 135798, 279129, 329938]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-5, -7, -8) (1, 1, 0)
  c82 = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat := [9937]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-7, -5, -8) (1, 1, 0)
  c83 = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [9937]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-7, -7, -8) (1, 1, 0)
  c84 = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,7,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,5,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,7,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,5,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,3,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,3,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,1,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,3,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,1,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,1,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,7,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,5,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,7,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,5,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,3,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,3,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,1,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,3,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,1,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,1,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,-1,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,-3,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,-1,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,-3,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-1,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,-5,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,-7,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,-5,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,-7,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-3,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-1,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-3,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-1,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-3,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-1,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-5,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-7,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-5,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-7,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-3,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,7,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,5,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,7,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,5,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,3,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,3,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,1,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,3,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,1,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,1,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (5,2,5) (-5,7,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (5,2,5) (-5,5,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (5,2,5) (-7,7,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (5,2,5) (-7,5,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,3,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (5,2,5) (-5,3,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (5,2,5) (-5,1,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (5,2,5) (-7,3,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (5,2,5) (-7,1,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,1,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-1,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-3,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,-1,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,-3,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-1,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-5,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-7,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,-5,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,-7,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-3,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (5,2,5) (-5,-1,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (5,2,5) (-5,-3,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (5,2,5) (-7,-1,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (5,2,5) (-7,-3,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,-1,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (5,2,5) (-5,-5,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (5,2,5) (-5,-7,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (5,2,5) (-7,-5,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (5,2,5) (-7,-7,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,-3,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (5,2,5) (0,0,-1) (1,1,0) R10.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (5,2,5) (0,0,-1) (1,1,0) R10.union 0 :=
  done0

end Sun273568.Quad.Geo8.R10.NegZ
