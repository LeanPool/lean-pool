/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R10Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R10.NegZ
/-- Packed bitset 0 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask0 : Nat := sunMask% [
  "ffffff1406a014f6821646805446c4f40fc09c8ef8f5c68a1ef6a13e26a25c4edf3e2fff15379114178814",
  "6e901f379f1486f01557f1ffffff148690g120/d5c7fc1182f91182ff17d2f055c6f41182f21982f0fdc6f",
  "f1f86f137a2f255ceff5ddfff15c2f033b2f25fc2f05fd7ff319ff111daf2ffffff1ff7f8ff67e65022a01",
  "1a282166290dceeccffffff98aafaf0f2881c278f762fbffc6edf182f8f18f682ffffff9062f03f73ff90a",
  "680107f80ffffff12fe80d4ffe4103fa0103faa727fa2d4ffe41f3fe15f3ff0f2bfa9ffffff363fe2547ff",
  "f3e3faf90ffb05f7fe4187fa25f3fbf1fbfa0107fe8ffffff10bfe8f667e75002a2f88abadfdbb95466e47",
  "f0fe0d89af8f082aa5c06f37622a2544eff588fafffffffd013a051f3b15f17bf539fb1g12/528fa0f447c",
  "43022a0351393f242807446cf7022d03002f0ffffff3c06817666e6744edf380f8f3202a071f3993052a03",
  "f13bf3a86a0385280ffffff308680feefeebaaeafffffff3266a6f76fe6ffffff3266f6faaeaf3e26a7362",
  "fa6766fff3a3faf7226f632b6a6bfffae3f3fbfffffffbafeaeffffff32a6a6f667e69022a2b8baca56f6c",
  "4dceecc102ff0102ff0f0a2ff3e2ea33e2fa254fedfffffff10f2805f3280106284dff7df10a6803f72aaf",
  "fffff56e6c4dccfdfffffff144f9f1e429f5546df1402dfb6a2fff593ff1c47ff3626bfffffff1f0f9f9c8",
  "a9f141abf1f429f1f539f148f9f15529fffffff36a6bff44fc45553b11442821642b0ffffff160fc01c02f",
  "0f4f2a81c86813622a2544edf5c0f8f1f0a80141280144ac8ff33bg19/36b6b6f66ff61046ff102ff29f42",
  "ff5f46f41002f01002f0f082ff3c86f17622f3544eff988fff1113f11012f01052f0ff13ff9096f0505ff0",
  "ffffff1886f0ffffff1ff3b112f28292f28854f6c490f2e0fffffff2f2ba1cf68f36f2a256fefff8ff8fff",
  "ffff10f28490f2c21ff3dfb2f6e210f280ffffff10f682d4c7c69022a4fffffff24280d446c4ff26ea900f",
  "f0f092889c86f1be2fa2dc4fdfba2faf9f4f809012809842809f139ff09680d57fc4ffffff90868fdf67cf",
  "fa8aaf12028f12f6cf56f6cf120fcf1f82ffffffff9ffe8fbeaaaf564edf1a4f8f5602af13128f12428f1f",
  "9f9f128fcf12538fffffff128e8ff467c43022a4302283baea8f7466cc3022d4b8aff8f0a2f93d2681f666",
  "e6ffffff3a2f8f3032913032803062f0ffffff74e6cf30728fffffff30afc0f667f6ffffff1046b21242b0",
  "7446f5ffffff1002f8f19fb93e26b37766fff44eff381fff1222b01f12b05446f4ffffff5cdffeg13/086b",
  "0f6e7f69067b0b046929a4692d646d49046d49f46fff0ce989c4691b66eb2f67eff9c4f9f9fe691f076909",
  "04e90ff579f98cef8905798ffffff90c690ffffff1fa6a81f23831f6280ff66d47f66f6fff2f0ffa2881ff",
  "6813ff2a2ffffff1f2f8f1f22e05f328fff72841f339f5ff6c45f72a0ffffff1fa680d4c7c45446f45446c",
  "65647c45446c45446c4dccffcf4c6cc5d46cdffffff766eff7e6fef5447c75f56c4dccecc5f57dfffffff5",
  "5dec4ffffff54c6ccdfcfec5546e45566ee574fe45546e45546e65566f4ffeeef5d57ff7f67e6776eff5d4",
  "fef55f6e4d556e45556e6ffffff5fc6e45557e4ffffff55c6efdf4fff5fffe4ff4fc65f4fccdf4fc45f4fe",
  "45f4ffcffdfdd5f5fc5ffffef5fffdf5f4fcf5f4fc45f5fc47f6fe75f5fdf5fcfc4dfdfcdffffff5fcfc4d",
  "44fc41002a01802821242f05cc6f45842e05002f1f0a6f81d17bf36f3a2544eff5a0fcf120290fffffff8c",
  "e881f139f1086c01052f0ffffffbaafaff767e69baba81102f2534282dddfcc1102d0f142f0f182883f26b",
  "33726a2ffffffb98fcf114290f11280154280fffffff98eac115280ffffff33a6a2d4c7f41082f41082f65",
  "2c2f454c6f610f2f432a2f6f082fc1c86f536affe54ceffffffff1082f41092f51fc2f41f93ff32a6f610d",
  "2f5ffffff98fefcff47f4ff57f5ff6293ff4290ffceddff42f0ff42f0ffc398ff4691ff62b2ff4edfff4f9",
  "fff4291ff52b0ff6a94ff57dfffe690fffa99ffffffffe6b2feefeeb00fa0900ff21a4fcf555fd5ffffff1",
  "00ff0f19f991c0f8f362fb2546fdf1c0f8f120f80101f8411cf82bf3fff108f8f105fa0ffffff11afcfd64",
  "7c41202a21003f21242805446c43002c0f0f2f0f882885d17937622f2546fdf180f8f100680111f91f1739",
  "11f13df308680d052a0fffffff0f682g121/ccfcc1106a01ff68a1357915456c51046c19ffff8f1979f1cf",
  "7813f26ba544edf580f8f12f6f098ffc81056801f1fff108e8054dec4ffffff528688"]

/-- Packed bitset 1 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask1 : Nat := sunMask% [
  "ffffff1406a014f6821646805446c4f406c09c8ef8f486881cf6813626a2544edf3e2fff15179114168014",
  "46801f179f1486f01557f1ffffff148680g120/d5c7f41182f01182ff13c2f055c6f41182f01182f0f5c6f",
  "f1f86f137a2f255ceff5ddfff1182f033b2f21fc2f05fd7ff1197f111d2f0ffffff1ff6f0ff67e61022a01",
  "02282126280dceeccffffff98aaf8f0f2881c268f362faff46edf182f8f10f280ffffff1062f03f33bf10a",
  "680107f80ffffff10f680d4ffe4103fa0103fa2327fa2547fe41f3fe01f3ff0f0bfa8ffffff363fa2547ff",
  "f3a3faf10ffa05f7fe4107fa01f3fbf1fbfa0107fa0ffffff10bfa0f667e65002a0d88aaadfdbb95446e45",
  "f0fe0d88af8f082a85c06f17622a2544eff580fafffffff5012a05153b15f13bf519fb1g12/508fa0f447c",
  "43002a0311393f242807446cf3002c03002f0ffffff3c06817666e6744edf380f8f30028031f3913042803",
  "f139f308680305280ffffff308680feefeebaaeafffffff3266a6f666e6ffffff3226f6faaeae3e26a7362",
  "fa6766fff3a2faf3226a63236a6bfffae3f3fbfffffffbafeaeffffff32a6a6f667e61022a098aa8a56f6c",
  "4dceecc102ff0102ff0f0a2ff3e26a3362fa254fedfffffff10f2801f32801062805f77df10a6803f72a2f",
  "fffff54e6c4dccfdfffffff140f9f16429f5446df1402df3622fff593ff1c06ff3622bfffffff1f0f9f9c8",
  "a9f14129f1f429f1f139f148f9f14529fffffff36a6bff44fc41513b1140282164280ffffff140fc01402f",
  "0f4f2881c06813622a2544edf1c0f8f1f0280141280144280ff33bg19/36a6a2f66ff61002ff100ff21f42",
  "ff5f46f41002f01002f0f082ff1c06f13622f2544eff988fff1113f11012f01042f0ff13ff1086f0105ff0",
  "ffffff1086f0ffffff1ff3b110f28212f28054f6c410f2c0fffffff2f2aa1cf68f36f2a254fefff8ff8fff",
  "ffff10f28010f2801ff39f32f6a210f280ffffff10f680d447c49002a0fffffff24280d446c4bf22e2900f",
  "f0f082889c06f1b62fa2d44fdfba2faf9f0f809012809042809f139ff08680d45fc4ffffff90868fdf47cf",
  "fa8aaf12028f12f28f56f6cf120fcf1f02ffffffff9efe8fbeaaaf564edf1a0f8f12028f12128f12428f1f",
  "1f9f128f8f12528fffffff12868ff467c43022a0302282baea8f7466c43022c0b8aff8f0a2f83c2681f666",
  "e6ffffff382f8f3022803032803062f0ffffff74e6cf30728fffffff30af80f667f6ffffff1002b21242b0",
  "5446f4ffffff1002f0f19fb93e26b37666fff44eff180fff1002b01f12b05446f4ffffff54cff4g13/086b",
  "0f667f69046b0904692924690d446d49046d09f46fff0c6989c4691b666b2f66eff984f9f9f46909056909",
  "04690ff579f98cef8905690ffffff90c690ffffff1f22a01f22821f6280ff66c47f66e6fff2f0ffa2881ff",
  "6813ff2a2ffffff1f2f8f1f22801f328fff62801f339f5ff6c41f7280ffffff1fa680d447c45446e45446c",
  "65646c45446c45446c4dccffcf4c6cc5c46c5ffffff766eff7e6fef5446c45f56c4dccecc5f57dfffffff5",
  "456c4ffffff54c6c4ddcfec5546e45546e6574fe45546e45546e45546f4ffceef5d57ff7f66e6776eff5d4",
  "fef55f6e45556e45546e4ffffff5fc6e45556e4ffffff55c6efdf4fff5fffe4ff4fc65f4fc45f4fc45f4fc",
  "45f4ff4ffdfdd5f4fc5ffffef5fffdf5f4fcf5f4fc45f5fc47f6fe65f5fdf5fcfc4dfdfccffffff5fcfc4d",
  "44fc41002a01002821242f05446f41002c01002f0f082f81d179f36f2a2544eff180f8f100280fffffff8c",
  "a881f139f1086801052f0ffffffbaafaff767e6998aa81102f2134280ddcecc1102c0f102f0f182883f26a",
  "33722a2ffffff998f8f110280f11280114280fffffff98e88115280ffffff33a6a2d4c7f41082f41082f61",
  "2c2f454c6f410f2f432a2f6f082fc1c86f536aff654ceffffffff1082f41092f41fc2f41f93ff32a6f610d",
  "2f5ffffff98fefcff47d4ff57f5ff4292ff4290ffcedcff42d0ff42f0ffc298ff4691ff62b2ff4edfff4f9",
  "fff4290ff5290ff4290ff57dfffc690ffda99ffffffffe6b2feefee100fa0100ff2124f8f555fd5ffffff1",
  "00ff0f19f991c0f8f362fa2544fdf180f8f100f80101f80104f803f3fff108f8f105f80ffffff108f8fd44",
  "7c41002a01002f21242805446c41002c0f0f2f0f082881d17913622f2544fdf180f8f100280111f91f1539",
  "11f139f108680105280fffffff0f680g121/ccfcc1006a01ff6821357915446c41006c09ffef8f1979f1cf",
  "6813f26a2544edf180f8f10f6f098fe881046801f1fff1086805456c4ffffff108680"]

/-- Packed bitset 2 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask2 : Nat := sunMask% [
  "fffffff76ffff7ffffff6fefffffffffefefffeg17/6fefff7fffff6ffff77ffff7ffeff7g11/7effff77g",
  "376/7g11/7ffafff7fag15/bffffbffbg11/efffffffffbg13/efffffafffffffffbffff37g17/6ffffb2g",
  "14/bffffffffeffeffbffffbg15/aff7ffffbag10/bbg417/3f7fbfffffffffefffffeg15/3fafffffffff",
  "3f6fffffeg11/efffffffff3fafffffffbg14/7effe777fff77efeffffffeg23/effffffffefeeffffff7f",
  "ffff7fffffffffeg43/77eg23/efff3fag33/77fffff7ffff77fffeg13/7fffeg24/3fffbg26/bffbg32/b",
  "ffbffffffbffffffbbfffbffffbbg13/7fffff33g11/7fabg10/efff3ffffbffbg15/7fffbb7fffff7feg2",
  "0/3fffff7g23/bafafbfafeg15/efef3g21/efff7fffbf6fff77ffeff3bfaf7fffafffffff33afffffffbg",
  "19/3f2faf3fbfbfbfefag12/ebfag17/6feg13/7fffffffbfaf7feffag31/7fffeffffff77fffffffffag1",
  "2/7g17/7g11/7bffff77g22/7ffffeg19/7g77/7g23/7g22/bfbfaf3fbfafffffabg23/effffffbfffeeff",
  "ffffffbfff7f7fffffffbg13/7ffffefffffeg13/7effeffffff7fefefff7g51/777g28/7g28/7g23/7g17",
  "/7fffefffffff7fffffffffeef7ffef77fffeffffff7ffffef7g137/7fffef3ffefffffaffffffbg10/eef",
  "ffffffbfffeg10/eafffffffbfffffffffeg10/aafffffffbfffbf7fffbg13/77fffbbbfebf7fffffffffa",
  "g11/eff7fffffffeeffffffbf7ffbffffffbbbffffffffef3ffeff7ffeefffffffbbffef37ffbg18/77fff",
  "f77ffff7g17/7fbg33/77fffff3bg15/33bg56/eg11/eg11/ag47/bg14/effff76fffffffff7g17/7f6g15",
  "/7f6fffffffff7f6fffffefffffffff77g280/3f3ffbffffff3f7ffbg30/3f3ffaff7fffffffff7ffffeff",
  "ffff7ffffeffffff3g10/eg12/"]

/-- Packed bitset 3 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask3 : Nat := sunMask% [
  "g22/eg35/eg14/7fffff7fffff7g17/7g377/7g101/bg514/3g35/3g11/3g29/3fffffffffbg14/7g21/eg",
  "102/77g71/7fffff7fffeg42/3g83/bffffbffffbbg13/7fffff7g26/eg41/eg26/7g26/efbg21/eg31/bf",
  "ffff77ffeg11/efffffff3g29/bfffff7g22/eg36/7g16/eg31/7g10/7g10/ag30/7g17/77g22/7ffffeg1",
  "9/7g77/7g46/bfffaf3fffffffffag31/bfffeg13/7g23/7g24/7g10/7g59/77g58/7g66/7fffff7fffeg1",
  "1/ef7g137/7fffff7ffeg12/bg10/eg23/effffffffbfffffffffeg10/eeg13/7fffbg23/bg11/ag53/eg1",
  "0/eeg11/efffffbg24/7fffff7g54/7fffff7g16/3g150/7g10/7g35/7g11/7g18/7g280/3ffffbffffff3",
  "ffffbg30/3g17/7ffffeg11/effffff3g23/"]

/-- Packed bitset 4 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask4 : Nat := sunMask% [
  "fffffff77ffff7ffffff6feg15/eg17/7fefff7fffff6ffff77ffff7ffeff7g12/effff77g376/7g20/eg3",
  "5/eg23/efffffeg14/b7g513/3f7g11/efffffeg15/3fefffffffff3f6fffffeg21/3feg22/7g11/7effff",
  "ffffeg32/efeg23/eg43/77g28/7g36/7g11/7g17/7g28/bg69/bg13/bffffbffffbbg13/7g18/7feg11/e",
  "fff7g23/7g11/7feg26/7g26/efbg21/ef7g21/efff7fffbf7ffff7ffeg11/efffffff3g29/7f7fef3ffff",
  "fbfefag12/eg20/6feg23/afffeffeg31/7g10/77fffffffffag12/7g17/7g18/7g22/7ffffeg19/7g77/7",
  "g46/bfffef3fffffffffag35/eg15/7g46/7g71/77g121/eff7fffff7fffeg11/ef7g137/7fffff7ffeg23",
  "/eeg22/effffffffbg20/eeg13/7fffbg18/bffffbf7fffffffffag30/bg11/bg10/efffffff7fffeg11/e",
  "f3g22/77ffff77g22/7g36/7fffff7g16/3g58/eg71/bg378/3f7fffffffff3f7ffbg30/3f7fffff7g14/e",
  "g11/effffff3g10/eg12/"]

/-- Packed bitset 5 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask5 : Nat := sunMask% [
  "g58/eg14/7fffff7fffff7g395/7g41/bg59/3g514/3g35/3g11/3g29/3g24/7g10/7g34/eg18/7fffff7g",
  "120/7fffff7fffff7fffeg42/3g30/bg35/bg16/bffffbg19/7fffff3g15/bg19/bg22/bbffffffffeg26/",
  "7g26/efbg53/bfffff77ffeff7ffff7fffefffffff3g33/ef3g45/eg13/7g16/eg31/7g10/7g10/bg30/7g",
  "11/7bffff77g22/7ffffeg19/7g77/7g23/7g26/ef7fffffffffebg23/eg10/eg13/7g23/7ffffefffffeg",
  "211/7fffff7fffeg11/eg139/7fffff3ffeg32/bfffeg10/effffffffbfffffffffeg10/eeg13/7fffbg23",
  "/bg11/bg23/eg29/eg11/eg11/efffffbg24/7fffff7g60/3g16/3g70/eg59/bg30/7g35/7g11/7g17/77g",
  "280/3g11/3ffffbg30/3g17/7ffffeffffff7ffffeffffff3g10/eg12/"]

/-- Packed bitset 6 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask6 : Nat := sunMask% [
  "g20/efefffffffffefefffeg29/effff7fffff7fffff7g395/7g18/7g17/bg29/bg34/37g17/7ffffb3g14",
  "/bg35/bff7ffffbag10/bg418/3f7g11/efffffeg15/3fbfffffffff3f6fffffeg11/efffffffff3g24/7g",
  "10/7g10/eg42/7fffff7g53/77g30/bg33/77fffff7fffff7g17/7g28/3g83/bffffbfffffbg13/7fffff3",
  "g14/eg11/eg31/bbffffffffeg26/7g23/bffefbfffeg17/eg31/bfffff77ffeff3ffffffffefffffff3g2",
  "9/7f3fef3fffffbfefeg12/eg20/7g15/7g13/effeg31/7g10/7g10/ag30/7g12/bffff77g22/7ffffeg19",
  "/7g77/7g23/7g22/bfffef3fffefffffeg31/bg17/7f7g21/7g24/7g18/7g51/777g124/7fffff7g155/7f",
  "ffff3ffeg23/eeg23/bfffffffbfffffffffeg11/eg13/7fffbg13/7ffffbbfffbg11/ag11/eg18/bffffb",
  "ffffffbbfffffffffef3fffff7fffeg11/ef3fffbg18/77ffff7g66/3g16/3g58/eg23/bg47/bg20/7ffff",
  "fffff7g19/eg15/7f7fffffffff7f6fffffeg10/7g280/3f3fffffffff3f7ffbg30/3f7ffbff7fffffffff",
  "7ffffeg11/effffff3g10/eg12/"]

/-- Packed bitset 7 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask7 : Nat := sunMask% [
  "fffffff51ff9ffff9fff4ff9g14/eg13/b3ff3ff3ff4fffffaffff53fdffdff89f76fb3fffffff58ff1f55",
  "ff9fffffff7affbg126/9f9fffbfcfff9fdfffffffffdfcfffdfeg15/bfbfffffcfffdfdfff9fdg11/eg15",
  "/9fdfffffffff9g11/53ffff5fffdf5f6ff8g12/dfefffffffff1fbf9f7f3fffff6fdf7bafaf9fffcg20/3",
  "fff0337fbaffffff13ff91f5fff7g10/afff7ffbg35/7ff7fffffbfaff1ffffffffedff7fb3ffffffffbff",
  "ff17ff9fffffff1bfe9ffffff733fffffffffdfdff9g12/dfdfffffffffdfffff7ffff3757fffdb9g10/9f",
  "ff1g12/d3fff3g22/ddffffffbf5fbfffdffdg10/ddg12/7ffff77f7ff7ffdfffbf9f9fb73ffffbff9df7f",
  "fb7ffffff7f9ff5bfdf9fffffff7fdfdg255/4f9f1f4fffffffffddcfdfffeg15/3fbfffffffff1f0fffdd",
  "cfdffdffbfffefffffffff1f8fff777fbfffffff37bfbff5ffdd555ffd5f4fcf7f4ffcffffffdfcfcc7fdf",
  "ffffffffdfdfcdffffff77ffff5fffffdfffffffffc5g30/7g11/55dg21/dddfff7g11/3ffff57fbff375d",
  "fff9f9fff959g10/7fff3fffffff59ffff5dff9ffffff3f9ff1g12/9fff9f9ffff8g11/eg12/bfffeg26/9",
  "ff95f7ffe2ffffffbbfffabfff99ffffff31ff8ff5ffdg18/cg11/edg11/9ffff1g12/bbffaf9fffcffbff",
  "9g14/1fff0f5ffdcffffff91ff8ffffffffbffffbf7fag17/ef7g11/bfffafbfffff777fffbf7faff7ffef",
  "fbffafffffafffffff33ffffbfffbfffffffbbffeff7fff7733fff3f7fbfbfeg10/deffcg20/7fffffffff",
  "bb2fffb3fffff9ffa9ff6ff2g12/33ffbfffffff31efe9f7fff7ffffff1g10/8g12/5g11/3ffff3fffffff",
  "7fffffbffff93fffffffff5g12/5ffffeg13/3fff1f7ffff9d7ff9bfef9f9g11/dfcfdfdf5fffffffffbfd",
  "fffff7ffff77fffff5f9f9fffdffdff99f76fb3ffffffbfeffag12/d5cf91ffffffbfffff3fffafbfeg11/",
  "eg15/bfffaf3g11/bfafafbf6fefffffffff7g15/7f7fbfffffff3fefafd5fff5557ffd5fffffff6ffcfff",
  "ffffdffdddg13/dfdg19/d54fdfffffddg18/dfdfdfffffff57cffdfffffdffffffdfffefffeg10/dcffeg",
  "12/dfdffffffff7ffffffdfdfefddffeffdffe5f7ffe6ffffffdfcffcd5fffdffffffd5g125/5ffd5f3bff",
  "fff7fbg14/ddfecff7g11/9fbffffffbfddffffbffcfff1g13/bafffffffbfff0f55ff8fffffffbbfaff7f",
  "fffbbfffbdfffffdffffag10/dcg12/bffff3g12/bbffff9fffdff9ffd3f7fff6fffffffbfffeb1ffd9fff",
  "fffb3fff3dfffff55dfff7fffffdfdg15/7g11/1fffffffbfff75dfffffffffd5dffff9g16/33bfff33g10",
  "/99g12/5ffdff6fdfff6ffcffffffffcffeff4g11/dfd5ff7fffff4fdfff4fdfffeffffffff1ff7fb7g11/",
  "bffff99g10/bbfffffffd5fffdf5fff5g17/7f4fffffffff7fffff7f7ffffdefffdfcfffdf4ffffdfffff7",
  "g11/5dfff557fffffffff75eg249/337fff3fffff3f7ffbffffffffeg21/3f7ffbf77fff7befffb7fffffb",
  "fffbf77ff6ffffff33fff3fffffefffffffbeffb"]

/-- Packed bitset 8 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask8 : Nat := sunMask% [
  "fffffff51ff9ffff9fff4ff9g14/eg13/b3ff3ff3ff4fffffaffff53fdffdff89f76fb3fffffff58ff1f55",
  "ff9fffffff7affbg126/9f9fffbfcfff9fdfffffffffdfcfffdfeg15/bfbfffffcfffdfdfff9fdg11/eg15",
  "/9fdfffffffff9g11/53ffff5fffdf5f6ff8g12/dfefffffffff1fbf9f7f3fffff6fdf7bafaf9fffcg20/3",
  "fff0337fbaffffff13ff91f5fff7g10/afff7ffbg35/7ff7fffffbfaff1ffffffffedff7fb3ffffffffbff",
  "ff17ff9fffffff1bfe9ffffff733fffffffffdfdff9g12/dfdfffffffffdfffff7ffff3757fffdb9g10/9f",
  "ff1g12/d3fff3g22/ddffffff3f5fbfffdffdg10/ddg12/7ffff77f7ff7ffdfffbf9f9fb73ffffbff9df7f",
  "fb7ffffff7f9ff5bfdf9fffffff7fdfdg255/4f9f1f4fffffffffddcfdfffeg15/3fbfffffffff1f0fffdd",
  "cfdffdffbfffefffffffff1f8fff777fbfffffff37bfbff5ffdd555ffd5f4fcf7f4ffcffffffdfcfcc7fdf",
  "ffffffffdfdfcdffffff77ffff5fffffdfffffffffc5g30/7g11/55dg21/dddfff7g11/3ffff57fbff375d",
  "fff9f9fff959g10/7fff3fffffff59ffff5dff9ffffff3f9ff1g12/1fff9f9ffff8g11/eg12/bfffeg26/9",
  "ff95f7ffe2ffffffbbfffabfff99ffffff31ff8ff5ffdg18/cg11/edg11/9ffff1g12/bbffaf9fffcffbff",
  "9g14/1fff0f5ffdcffffff91ff8ffffffffbffff3f7fag17/ef7g11/bfffafbfffff777fffbf7faff7ffef",
  "fbffafffffafffffff33ffffbfffbfffffffbbffeff7fff7733fff3f7fbfbfeg10/deffcg20/7fffffffff",
  "bb2fffb3fffff9ffa9ff6ff2g12/33ffbfffffff31efe9f7fff7ffffff1g10/8g12/5g11/3ffff3fffffff",
  "7fffffbffff93fffffffff5g12/5ffffeg13/3fff1f7ffff9d7ff9bfef9f9g11/dfcfdfdf5fffffffffbfd",
  "fffff7ffff77fffff5f9f9fffdffdff99f76fb3ffffffbfeffag12/d5cf91ffffffbfffff3fffafbfeg11/",
  "eg15/bfffaf3g11/bfafafbf6fefffffffff7g15/7f7fbfffffff3fefafd5fff5557ffd5fffffff6ffcfff",
  "ffffdffdddg13/dfdg19/d54fdfffffddg18/dfdfdfffffff57cffdfffffdffffffdfffefffeg10/dcffeg",
  "12/dfdffffffff7ffffffdfdfefddffeffdffe5f7ffe6ffffffdfcffcd5fffdffffffd5g125/5ffd5f3bff",
  "fff7fbg14/ddfecff7g11/9fbffffffbfddffffbffcfff1g13/bafffffffbfff0f55ff8fffffffbbfaff7f",
  "fffbbfffbdfffffdffffag10/dcg12/bffff3g12/bbffff9fffdff9ffd3f7fff6fffffffbfffeb1ffd9fff",
  "fffb3fff3dfffff55dfff7fffffdfdg15/7g11/1fffffffbfff75dfffffffffd5dffff9g16/33bfff33g10",
  "/99g12/5ffdff6fdfff6ffcffffffffcffeff4g11/dfd5ff7fffff4fdfff4fdfffeffffffff1ff7fb7g11/",
  "bffff99g10/bbfffffffd5fffdf5fff5g17/7f4fffffffff7fffff7f7ffffdefffdfcfffdf4ffffdfffff7",
  "g11/5dfff557fffffffff75eg249/337fff3fffff3f7ffbffffffffeg21/3f7ffbf77fff7befffb7fffffb",
  "fffbf77ff6ffffff33fff3fffffefffffffbeffb"]

/-- Packed bitset 9 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask9 : Nat := sunMask% [
  "ffffffff7g11/6g17/eg17/7fffff6fffffefffff7fffffffeg15/eg284/eg32/3fffff7fffffffeg30/eg",
  "34/effffffbg46/eg11/effffffbffffffffbfffff7ffbg20/7g53/7g435/3f7g11/efffffeg15/3fbffff",
  "fffff3f6fffffeg11/efffffffff3fag29/7fffff6fefff6ffeg58/eg43/7g29/7g99/bg65/bfffffebfff",
  "fffbffffbbfffbbg35/eg11/eg34/efffffeg24/eg32/7feg17/ef7g25/7fffbf7fffffffeg11/efffffff",
  "3fffffbg33/bfffeg14/eg20/7fffffffffbg15/afffeffag12/bfffbg36/ag12/7g59/7ffffeg32/eg23/",
  "7g17/7g11/7g29/eg161/7g53/7g121/efffffefffffeeg11/eg172/eeg23/bg10/eg18/ag17/bg35/eg11",
  "/eg53/eg11/eg24/7g29/7g19/bg39/3fbfffbg25/7fffff6fffff6g11/effeffeg23/6fffff6g38/bg378",
  "/3f7fffffffff3f7ffbg30/3f7ffbg29/effffff3ffffbg18/"]

/-- Packed bitset 10 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask10 : Nat := sunMask% [
  "ffffffffbff9ffffffff6ff9g32/3fffffefffffafffff7fdffffff9ff6ffbffffffffaff9fffffbg140/b",
  "fffffeg71/eg49/dfffeffdg38/7fdfffefeg47/ddg62/7g20/dff7ffbg17/bg11/dg23/dg38/7g20/dg40",
  "/ddffffffff7fbffffffdg10/ddg18/7f7fffffffffbfbfffff7ffffffffdg12/7fbffdbfffbg11/dg259/",
  "1f6fffffffffdfeg21/3fbfffffffff1f2fffffeg21/1fafffff7g20/ddffffdffffcfff6ffdffffffdfef",
  "cdg30/dg83/dg29/7fffff9g40/bg11/dg16/9f9ffff9g59/dfffffbffffffbfffffbfffbbg10/dg24/dg4",
  "6/efffffcg24/dg16/cg15/7g39/bfffff7f7fffbg29/3fffffbg31/7fffffeg11/effdg30/bf2g14/dffe",
  "ffbg12/bg40/dg59/dg12/5g22/dg11/9ffefbf9g11/dfeg23/7g11/7fffffffdffffff9fffffbg24/dfef",
  "fdg120/dffffdg14/6g14/dg38/7ffffffffdg30/dfeffdfffffdg10/eg15/eg37/efffffeffffffdffffe",
  "fffffffdfeffdg12/dg129/dfffffffff7g20/dg34/efff7g26/dff7g13/eg19/dg101/dfffff5g11/dg37",
  "/bg39/3fbfffbg11/dg19/6fdfff6g11/eg29/6fdg21/7g399/3g11/3f7ffbffffffffeg21/3f7ffbfffff",
  "fffeg14/bg12/3ffffbg14/efff"]

/-- Packed bitset 11 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask11 : Nat := sunMask% [
  "fffffff7g12/eg17/eg29/effff7ffffffffeff7g11/7effff7g144/bg23/eg23/bg29/eg154/7g14/efff",
  "fffbg44/bfeff3ffffffffeg20/37ffbg19/b3g14/bg35/bff7ffffbbg10/bg418/3f7g11/efffffeg15/3",
  "fbfffffffff3f6fffffeg11/efffffffff3faffff7g17/7ffff777fff7fefefff6ffeg42/7g15/eg43/7g2",
  "9/7g11/3g17/bffffff7g11/7g17/7g28/bg83/bbfffbbffffbg13/7g21/eg11/eg34/efffffeg20/7fffe",
  "f7fffeg19/bffffbfffeg17/eg13/bg13/7fffbf7ffff7ffeffbffefffffefffffff3g29/773fff3fffffb",
  "feg14/eg20/7fffffffffbg15/effffffeg12/b7g28/7g10/ag12/7g11/7g18/bfffff3g22/7ffffeg19/7",
  "ffffff7fffffeg23/7g23/7fffff7g29/effeg139/7g10/7fffffff7g52/77g130/7fffeg11/eg139/7fff",
  "ff7g62/eg18/eg13/7g17/7ffffbbfffbg11/eg11/eg12/bffffbg12/bbg11/bfffff7g11/bfffefffffbg",
  "18/77ffff7g35/7g30/bg16/33bffff3g24/7fffffefffff6g11/effeffeg17/7fffff7fffff6fffffeg32",
  "/bg20/7fffffffff7g17/7fefffffffff7fffff7f7g11/efffff6g10/7g11/7g268/3f7fffffffff3f7ffb",
  "g30/3f7ffbff7g26/effffff3g10/eg12/"]

/-- Packed bitset 12 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask12 : Nat := sunMask% [
  "ffffffffbfffffffbfff6g31/bfff3fffff6fffffafffff3fffffffafffefbfffffffffag17/ag129/bfbf",
  "ffffffffbg35/bfffffffeg23/eg53/effag24/3fbfbfffffffff7fff7fafag30/bg12/bfffbg17/ag45/7",
  "fffffffag11/efffffbbg28/efffffffffbg14/bg35/bff7fffffbg14/bg17/bg396/3feg11/eg21/3fbff",
  "fffffff3fefffffeg11/efffffffff3fag15/bfbfffffffff7fffffffffef7f6ffeg28/eg13/7g101/3fff",
  "ff7ffffbffffffbg22/bg24/bffffbg16/bfbffffag11/eg12/bg33/bffffffbffffffbffffag12/bfffbg",
  "24/eg24/bffffbg16/afffffefffffbg18/ag12/bfffag15/7fag17/eg13/bfffefffffffff7fffbf7faff",
  "fffeg11/afffffff3g17/bfffeg21/eg14/eg30/bg22/ag24/bffffbg48/3g47/7g22/bg260/6g53/7g41/",
  "eg23/eg11/effeg53/effffffffeffeg208/eg30/eg16/efffffffbffffbg11/eg11/eg12/bffffbg12/bg",
  "16/bfffffeg11/eg12/bffffbffffff7g41/7fffffffbg39/3fbg15/bg19/6fffff6g11/eg29/6fffff6ff",
  "fffeg411/3g11/3f7ffbffffffffeg21/3f7ffbg23/bg12/3ffffbg14/efff"]

/-- Packed bitset 13 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask13 : Nat := sunMask% [
  "ffffff7fffff7fffeg11/eg14/7ffff7fffffffffeg13/77ffff77ffff77g10/77g154/bfffffbg29/bfff",
  "ffbg23/bg17/bg29/77fffe3fffff7ffffeffffeeg13/7ffee3fffff77g10/3fffff3fffeeg19/7g23/7ff",
  "ff33ffff7g12/7g17/3g10/bffffff7ffff3ffffff3g22/3ffffff3g23/bfffbg11/bg19/bffeg11/eafff",
  "ffffbg11/bg165/efbffefffffffbfffeeg12/bffffffbffefbg18/bfffff3fffff3g23/bfffeg144/3fff",
  "ff3g17/bg11/3fffff3g11/3g11/3fffff7g11/3g24/7fffe77ffff7g30/7fffe7ffffff7fffef7ffff7ff",
  "fff7fffff7g10/eg31/7fffefbg35/bfffffffffbf7fffbfffffffbfffff3fffbf3fffff7fffefffffff3f",
  "ffeg30/3g11/77g17/3ffff3fffff37g22/33fffff7g10/b3fffbg19/7fffff3ffeg11/efffffeffffffff",
  "7fffff3ffffbffffbg12/bbffffbfffebf7g17/3fffbf7g23/bffefbfffeg31/bg12/7ffff3fffff77ffef",
  "33ffff7fffefffffff33g34/3g11/7g11/bffffff7ffff3ffffbf7g10/3fffff3ffffbbfffff77g10/7fff",
  "fff7g17/7g10/7fffff3ffffb77g10/37g10/3ffffb77g10/3bffff33fffbg18/7g24/7fffffffffeg13/7",
  "g17/7fffefffffff7fffeg19/7g21/ef7fffeg22/ef7fffefffffeag23/efffffbffffeag12/7fffef7fff",
  "ffffffefffffff7ffffefffffeg142/eg11/eg14/7g20/eg20/7fffff7g155/7fffeb3fffabfffeffffffa",
  "fffffeg13/3fffebffffff7fffafffffffbffffbffffag10/eefffffff3fffbf3fffbg18/bbffeag16/eg1",
  "4/7ffeebffffbbffffbffffffbbfffffffffaf3fffff7g11/bfffef3fffag13/7fffe33ffff7fffff7ffff",
  "e77fffeg18/7g12/7g10/bbfffe73ffff7ffffeffffff33fffeg41/eg23/efffffbfffffag17/bg11/eg11",
  "/efffffbg17/efbg10/7fffff77g10/77g10/7fffff77fffbf7ffff7g10/affffff77fffefffffff3g267/",
  "e3fffeeffffef3ffffb7g23/3ffffb3ffffag12/3ffffabfffff7g11/3g10/eg12/"]

/-- Packed bitset 14 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask14 : Nat := sunMask% [
  "g43/7g14/eg20/7fffff7g11/7g425/3g59/3g261/effffeg62/7g178/7fffff3g35/3g11/bg11/3fffff7",
  "g11/7g24/7fffeffffff7g30/7fffeg11/eg12/7fffff7g114/7g11/7fffefffffff7g34/3g30/bg34/3bg",
  "16/bffffbg25/3g14/eg20/bg22/bbffffffffeg20/3fffbf7g23/bffefbfffeg49/bfffff77ffefb3ffff",
  "7fffefffffff33g34/3g59/7fffffbg53/7fffff3ffffbg30/7g11/bbffff7g23/7g24/7fffffffffeg31/",
  "7fffeg31/7g21/ef7g26/efffffefffffeg24/eg10/eeg12/7g23/7ffffeg217/7fffff7g155/7fffef3ff",
  "faffffeg26/3fffefffffff7fffafffffffbfffffffffeg10/eefffffffbfffbf7fffbg23/ag35/eg11/bg",
  "17/eg23/efffffbg18/77ffff7fffff7g60/3g16/33g69/eg11/ag29/eg11/efffffbg19/bg10/7g35/7g2",
  "9/77g280/bffffeffffff3ffffbg30/3ffffag12/7ffffebg17/3g10/eg12/"]

/-- Packed bitset 15 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask15 : Nat := sunMask% [
  "g73/7fffff7fffff7g11/7g154/bfffffbg35/bg186/7g41/bg29/bg29/3g23/bg15/bg19/bg15/bffffff",
  "fbg11/bg167/bffefffffffbg24/bffffbg24/3fffff3g178/3g17/bg11/3fffff3g11/3g17/7g11/3g24/",
  "7ffff77ffff7g34/e7g17/7fffff7g120/7fffbf7fffff7g11/7g34/3g30/bg52/bbfffbg19/7fffff3ffe",
  "g11/eg20/bfffffffffbg12/bbffffbfffebg19/3fffbf7g23/bffefbfffeg31/bg17/bfffff77ffeff3ff",
  "ff7fffefffffff33g34/3g35/3ffffbg18/7ffffbffffff7g36/7g10/7fffff3ffffbg12/3g11/7fffff77",
  "g10/3bffff33g22/7g24/7fffffffffeg35/efffffff7g23/7g21/ef7g26/ef7fffefffffebg23/efffffb",
  "fffffbg12/7fffeg11/efffffff7ffffefffffeg211/7fffff7g155/7fffff3fffaffffeg26/bfffefffff",
  "ff7fffbfffffffbfffffffffag10/eefffffffbfffbf7fffbg18/bbfffag35/ebffffbbffffbffffffbbff",
  "fffffffaf3fffff7g11/bfffefffffbg18/77ffff7g35/7g30/3g16/33g69/eg11/bg17/bg23/efffffbg3",
  "0/7g17/7g11/7fffff7g11/7g17/77g280/3fffeeffffef3ffffbg24/3fffff3ffffbg12/3ffffaffffff7",
  "g11/3g10/eg12/"]

/-- Packed bitset 16 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask16 : Nat := sunMask% [
  "g16/eg11/eg14/7g14/eg26/7g400/bbffff7g30/3g22/bg36/3g23/bg50/eafffffffbg177/effffeg35/",
  "eg26/7g178/7fffff3g35/3g11/bg11/3fffff7g11/7g28/ef7ffff7g30/7fffeg11/eg12/7fffff7g84/b",
  "fffffffffbf7fffbfffffffbfffff7fffbfffffff7fffefffffff3g34/3g11/7g18/3g10/37g22/7ffffff",
  "7g10/b3fffbg25/7g14/efffffeffffffff7fffff3fffffffffbg12/bbffffbfffebg19/3fffbf7g23/bff",
  "efbfffeg49/bfffff77ffefbfffff7fffefffffff33g34/3g40/bg12/bfffff7ffffbbg17/7g35/7fffff3",
  "fffff7g11/3g17/7g11/bbffffbbg22/7g34/eg31/7fffeg53/ef7g26/eg11/eg24/eg24/7fffeg11/efff",
  "ffff7ffffeg148/eg26/7g47/7g159/eb3fffabfffeg12/eg13/3fffefffffff7fffafffffffbfffffffff",
  "ag19/3fffbf3g26/eag16/eg17/eefffffbfffffbg17/ag23/efffffeg17/e33ffff7g11/7ffffeg42/bbf",
  "ffeg11/effffff33g69/eg11/ag17/bg11/eg11/eg36/7fffff7g11/7g17/7g29/7g281/bfffeeffffff3f",
  "ffff7g28/b3ffffag12/3ffffabg17/3g10/eg12/"]

/-- Packed bitset 17 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask17 : Nat := sunMask% [
  "g16/eg11/eg14/7g35/7fffff7g166/bfffffbg35/bg76/ebg15/eeg17/eg18/bfffffbfffeg49/b3g35/3",
  "g17/7ffffbffffff3g29/3g23/bg35/bffeg12/bfffffffbg11/bg170/eg11/eg23/eg26/7g178/3fffff3",
  "g17/bg17/3g11/bg11/bfffff7g11/7g70/eg41/eg37/bg35/bg11/7fffbfffffffbfffff7fffbf3fffff7",
  "g11/3g34/3g11/7g18/3g10/37g22/b7fffff7g10/b3g29/7ffeg11/efffffeffffffff7fffff3ffffffff",
  "fbg12/bbffffbfffebg19/3fffbf7g23/bffefbfffeg44/7ffffbfffff77ffefb3ffff7fffefffffff33g3",
  "4/3g30/7fffffffffbg12/bfffff3ffffbbg24/7g28/7fffff3fffff7g11/3g17/7g11/bbffff3bfffbg18",
  "/7g66/7fffeg31/7g21/ef7fffeg22/eg11/eg49/7fffeg11/eg188/7g41/7fffff7g160/b7fffbbfffeg1",
  "2/eg13/7fffefffffff7fffbg12/bffffag19/7fffbf7fffbg19/bfffag35/efffffbfffffbfffffffbfff",
  "ffffffafbg17/bfffefffffag18/33ffff7g11/7g54/3ffff7g11/33g69/efffffbfffffbg17/bg11/eg11",
  "/efffffbg30/7fffff7g11/77g16/77fffff7g22/7g12/7g268/bfffeeffffff3fffff7g29/3ffffbg12/3",
  "ffffabg17/3g10/eg12/"]

/-- Packed bitset 18 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask18 : Nat := sunMask% [
  "fffffff6e7fffff6eff6e6effee6effeafeffeaeffffeeeffffeefffb7ffffeefffebffff7bffffeffeff7",
  "ffffffb7fff7a6fff7f7fffffffff7b7g125/7ffb3b6fbbffbffbff2faffffffbbaefaffafffffeeffffef",
  "ffb7bffbffeg10/7e2fabbfffaffe6fefff7ffffffffb3g10/bffffbfff7ff72f6ef3fe2effffffffeeeee",
  "ffffffbeaefffafeee3f2feffffffffe6fff3abfef3ff7eg15/73ffb3f7g14/33g10/b23ffaffffeff3ffe",
  "affffeebfbffbffbffffabfebfffffff7fffbf67fffbe3feff2fffaffffeeff7fffff7fffbfffefb27ffaf",
  "fffffb3bg10/337fbfffbfffffffbf7f7g15/bbffbfffffff773fbf77ffffbbg10/bf7fbfffffffff7g164",
  "/326eeeffffeeffffff3f66fffabeff3ffeeffffffff66fff3a3fef7337fffff6eeg18/bafefeffffff73b",
  "7g134/3fffff3ef6ff77f6ffbefeffbefeg14/37f7ffffffff3fffffbefeffbefffffffeffffffff3fffff",
  "f7f6ffffffff37f7ffffffff7777ff7ff7ef7666feg12/7f77fffffeeeffeeeffffffff66fff7effff7f7f",
  "fffef6ee777fffff77g20/7ff7ffffffff3fffff3g11/7fffffbfffff37bfffffbfff3fbfff77bbfbf7fff",
  "fffbfff37bbfbbffffb77g10/b7bfff7ffffbffffff3ffffbffffff3ff7ff3ff6ffb2f6faf6fffefafefaf",
  "ffffffafefabffeff37f7fbf6feg14/bffffff6f6ffffffffb3f6fa3ffffaffffff33f7fbfff7ffb2f6eff",
  "ffffff2f6eaf6ffeeffffffb6fffffbfeeafffefbfffffffeffffbaffefbfffeafaf6eafefeeefffbfff3f",
  "6eaf7g10/b3fffffff7fffabeefbff6eff6f6ef76f6efbaffefbfbeffffffffbffeefffbffff67eff3fffe",
  "f7676efbbf7ef7e7fefffffff33bfefff7fffffffff73g11/aaeee7fffffbaeeef76e6febafefeffffffff",
  "aefbffffebff77ffffffff3affef3f77fbbbfeee76fefeffffff77e6ef3276ffffffff3bbffbg12/3ff6ff",
  "32faff76f6ffffffff37f6fffbfffb3ffefb77f7fff6fefffaffff33f3fbbff6fbg12/7g18/3f7fbfff7ff",
  "f7fffffffefffff7fff7f7fffffefffff7fffffefefffefff7fffff7g13/efffff6fef7fffffff7fffffef",
  "ef7f7fefffffff7f7ffffffff3ff6ea3ffbffbffbeaffe6feffeffefff6ffffffff3ffeebg12/bfffef3f3",
  "2eafff6efff76efff73g20/3ff7ffffffff776fff7fffeff77g10/eeffeg14/6feffffffff66fffffffef7",
  "76fefffffeefeffeeff7g14/effffff77g11/7fffffff7ffff7g16/777g10/7fffff77ffff7fffff7ffff7",
  "fffffff7fff777g27/7f7ffffffff7fffefffefef7f6feeffefffffefee7f7g11/7feg13/7f7fef7f6feef",
  "fffeeg12/7fefeeg24/76f6fe7fe6effffffffeeeffffeeee7677g10/7fff77f7fff77ffffeffef766efef",
  "ffffffeeeeeff77fff7e6ee7777g17/7ffbbfffa3ff2g13/efbfefaf7f6fffbfefa3ffefb3ffffbffffffb",
  "bffff33f2fafbf6faf7f6fffffffffbfefefff2faffffff33f7fbfff7ff32a7ff7feffffaeaff76f6ffbaf",
  "efffffffffbaeff7feeffbfbffff6eeg14/baf6ff7fe7ffffb3ff33afff72f2ffffffffbbg12/77ffffeff",
  "fff62faffeeffffeefaff66fffffffaff7ffbff73fbff6effff7fffffeafbfff6fafffefefffffffff6faf",
  "ffafbg11/bfffffffe6fffffefff7effff77g10/7fefffffffff7f7fff777ffff66fffffffff766ffffeff",
  "ff77efffff7fff77g16/77g250/3366ee3ff6ef3b77fb7ff6efbaefeffffffffbffff3fffef3f7ffbf66ef",
  "ffaffef36f6fafaffea7777ffffffff33ffea76fefefffffff3f7fb"]

/-- Packed bitset 19 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask19 : Nat := sunMask% [
  "fffffff7eg11/efeg15/eg34/7ffffffffeff7g11/7eg149/bfffbfffffbg13/efffffefffffefffffffff",
  "bfbg29/eg15/bg23/73ffff7g30/bffee3g13/7fff7bbfefffffeg20/7g60/bffffbbg16/7ffffffbffff3",
  "g29/37g22/b3g14/bg19/bg12/7ffbff7ffffbbg10/bg178/bg17/bf7ffffbbfffbg13/7fffff3ffff33ff",
  "fffffeg175/3g17/bg17/3g11/3g29/3g29/777fff7g34/eg13/77fff7fffffff7g51/7g29/3g11/bfffff",
  "7ffffbg13/7fffbfffffff7g11/7g34/3g30/bffffbg47/bbfffbbffffbg19/3g14/eag29/bg12/bbffeff",
  "fffebfbg17/3fffaf7g23/bffffbfffeg17/efbg11/bg12/7ffffbffffff7ffeffbffefffffefffffff33g",
  "30/afff7fffffbfefeg12/effffffffbffffffffbff7fffffffffbfffeffffffbffffeffffffeg12/b77g2",
  "7/7g23/3ffffffbffff3ffffb7g12/bfffff3g22/7g70/eg53/ef7fffeg18/bfffff3fffffffffefffffff",
  "ffeg15/bg17/bfffefff3feg11/eg39/eg11/7g52/76feg11/eeg115/7g170/eg17/eeg34/effffffeg11/",
  "eg13/7g22/bbfffag23/eg12/bffffbg12/bbfffffffffafbfffff7g11/bfffefffffag18/77ffff7g35/7",
  "g12/7g17/bg16/33bffff7g24/7fffffefffff6ffeffffffffeffeff7ffffffffefffffbff7ffbff7fffff",
  "7fffffeffbg23/efffffbg20/6fffffffff7g17/7fefffffffff7fffff7f7g17/eg10/7g11/7g268/3f7ff",
  "effffef3f7ffbg30/3f7ffbff7fffffffeffffffaffffeg13/3g10/eg12/"]

/-- Packed bitset 20 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask20 : Nat := sunMask% [
  "fffffff7eg11/eg23/efeg26/7ffffffffeg14/7effff7g11/7g130/bfbfffbfffffbg11/bg23/bfbfffff",
  "eg11/eg27/bg29/7g33/ee3g13/6fff7bffefffffeg15/7fffb3g16/33g20/eg15/bg29/7fffffbfeff3ff",
  "ffffffefffffffff7g10/3fffbfffffff7bg10/33g50/bf77ffffbbg10/bfffbg408/3fffff3g11/bg23/3",
  "g11/3g29/3ffffff7g10/37g10/777fff7fffef7f6ffeg23/effffeffffffff76fff7g15/eg49/3g17/bg1",
  "7/3fffff7ffffbf7g11/7g23/7fffffffffbffffff3ffffbffffff3fffffbfffffbffffefffffffbg15/eb",
  "g47/bbfffa3ffffbffffff33g11/3g15/eg29/bg13/bffefffffeffbfffbg13/3fffaf7g11/3g16/bfffeg",
  "17/eg13/bfffeffffffff77fffbfffeff7ffeffbg16/33g17/3g136/bg35/3ffffbg13/bfffff3g22/7g18",
  "/3fffbg47/eg53/ef7fffefffffff7g130/776fff7fffefff7g31/eg20/76feg15/7g21/77g24/7g35/7ff",
  "fff7g10/7g41/7g136/7fefeg37/7g15/efff6g17/7ffffffffe77g22/bbfffbbg35/bffffbg12/bbg11/b",
  "fffbg13/bfffefffffaffffffb3fffbffffff77ffff7g17/bbg16/7fffffffbg22/bg12/bfff33bffffbg1",
  "0/bbg132/6fffffffff7g29/7fffff7f7fffffeg11/6g22/7g16/77g250/336fff3fffff3f7fffffffffbb",
  "eg21/3ffffbf77ffffbfffff7fffffbfffbg12/33fffa77fffeg12/"]

/-- Packed bitset 21 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask21 : Nat := sunMask% [
  "g16/efffffffffefefffffffffeg34/7g24/eg153/bfffffbg19/efffffefffffefffbfbg17/efffbg35/b",
  "g11/77ffff3g15/eeffffffffbffffbfffe3fbg11/7fffbbbfef3fffeg20/7g16/3g12/7fffeg11/efffff",
  "effffffffbffffbg17/7ffffbf3ffff3fffag25/37ffbffffffbg48/bg23/bbg10/bg180/6feeg14/7g22/",
  "77fffff7feff77g32/eg144/3fffff3g17/bg17/3g11/bg11/bg17/7g17/3g52/effeg75/7g17/7g19/bff",
  "fbfbfff77bffbffffffffbffff7bffbbg18/7bg15/3ffffbg12/3fffffbg24/bffffbfffff37fffff7g16/",
  "bg17/b3g16/3g12/7ffeg11/eeffffeefffffff7fffffbffeefffffbg13/bffeffffffafbg17/3fffaf7g2",
  "8/bfffefffffef7fffeg19/bg12/7ffffbfffef77ffefbbg16/33g34/7fffffbfffff7g28/bff7ffffffff",
  "fbfffff3ffffbbg24/77fffffffff3fbffbg12/7fffff3fffff7g11/37fffffbffff3ffffb77g11/bffff3",
  "3fffbg18/7g22/bg47/eg53/ef7fffeg18/7fffef3fffffffffeeffeg21/3ffffbg12/bfffef3f3febg36/",
  "3g132/7g29/7g35/7g52/7fffefffefffffefeeg12/7g33/ef7fefeeg49/7ffffffefefffffffffeg28/7f",
  "ffff7ffffffffefffeffeg19/7effff77g26/eg25/7fffffffffefffffbfffffbfffffffbfffffffffafbg",
  "17/bfffefffffag11/bffffff77ffff7fefffffffff7g23/7feg10/7g16/bbg16/33affff7g10/bg28/eg2",
  "3/efffffbfffffbg17/bg23/efffffbg20/6fffffffff7fffff7g11/7fefffffffff7fffff77fffff77fff",
  "ffffff7f7g291/7f7feeffffff3f7fff7g23/3fffff3ffffbff7fffffffef3ffffbg18/bffffefffffeg11",
  "/b"]

/-- Packed bitset 22 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask22 : Nat := sunMask% [
  "fffffff6g12/effffeeg40/efffff7ffffffffeg14/7eg159/bffffeffffffbbg12/efffffffffbfbfffff",
  "eg11/efffbbfffag18/bbg15/bg43/afffebg13/effffaffefffffeg20/bg16/bg12/77ffeg11/efffffef",
  "ffffbfffffffbfffbg13/77fffff3ffff3fffffffffeffffffff7g10/3fffbffffffffbg46/bbg22/bbg10",
  "/bg180/effeg19/effff7fffeffffffff77fff7f7ffff7ffffffffeg20/efffeffffff7g143/3fffff77g2",
  "8/37g10/7g11/bg17/3ffffff7g10/3g25/effeg22/eeffffeffffffffeeffffeg14/eeg42/7g17/7g23/3",
  "ffffff7fffbg13/7g23/7g16/3ffffbffffff7g11/bffffef6fffefag11/afffebfffff37g22/bg17/b3ff",
  "fe3g11/3g12/7g15/ef7fffeg16/eafffffbg13/bffeffffffffbffeag13/3ffeaf7g46/bbg16/bg12/77f",
  "ff3ffffff7ffffbg17/33g16/7g143/3fffff76g17/bfffb3ffffbf7fffffefffffag10/bffffbg12/7g22",
  "/bfffffff7g17/7g21/eg13/7g21/eg17/ef7fffeg18/7ffffeffffffbffffeffefffffeg15/3ffffbg12/",
  "bfffefffbfefffffefffffffff7g21/3g11/776g11/7g10/eeg17/7feffffffff66fffffffeff7efffffff",
  "eeffffffff7g14/effffff7g12/7g12/7g29/7g11/7g10/7g52/7g13/effeg28/eg13/7f7fefffefefffff",
  "eeg62/eg28/7fffff77ffffeffefffeg22/7ffeef7g27/eg17/efffffbfffffffbfffbbffffbg12/bbg11/",
  "bfffag13/bfffefffffaffffffbffffbffffff76eg15/76ffffbag16/7g12/eeg33/33bffffag10/bg133/",
  "7fffffffff7fffff77g22/7fffff77fffff66g10/7eg291/777ffeffffff3f7fff7fffffbag16/3fffff3f",
  "fffbf77ffffbfffff7fffffbfffag12/bbfffe77fffeg12/"]

/-- Packed bitset 23 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask23 : Nat := sunMask% [
  "46f6459221f0822f0fff61f002211g15/66664f3f001f319f466f4502af00f3391f0b2f00f22f10f220f04",
  "2a0f032f2230a20ff22223346f5ff5664ff566cff4f65ff4664ffdfecfffffffff664ff46ffff7777ff566",
  "fff466ffff674ff4f66ffdeecfffe64ffd6e4ff4666ff6e66ff6664fffffeff8bb8f98ba8ff8fe9f88ba8f",
  "f9bfcf8ffffffffedfcebbff89bb9ffcfeffcfffffffffcffabaffa9ba8f8ffecfcfba8f88ba8f99fb9f9c",
  "ba9f9f6fdf5ffffff776c4f5f6ff912281g14/6ec44133f1fffffff566f4472af22ff3a2f1f280ffffffff",
  "2680012a8481228041f68f0122801f6f44ff630fff2380ffff1ffff301fffbefffffffff67c4ff23f0ff77",
  "5dff67f4ff23f0ff6300ffb320ff2300ff23f0ff2f01ffab88ffef4fff2300ff7ff5df333fbf33b1fff73f",
  "9f33f1fffff99fffffff77f5dfffffff3339bf77ffffbffd9fb331ffb3359f33b19f3331ffbb31bfffffff",
  "b3bf9ffffff46f44d4665ff02280f0fe1f142203f9bae88ffffffff7f55223f62533191ffefc4023f08f63",
  "00f0b2000123001faa8880fa000afa888ff20f00220014ef445ffffff466d6fcfedfc577ddfdffdddfffff",
  "ff6747c467fc45775d5577f55577f75f6744fffffff566444f66f4446ff44e666664e64f446644566fef7c",
  "66df6ce6cff4f6df6467cg15/66cf6467ff6d77dff466ff7666ff6f6feff4f6cf6576cf6feecfe57fdf74f",
  "6cfe4f6ff6466cf7g12/022f8f0f6ff043201f9bac8cfffffffe6ff4033ff013359fceefcc022ff9f2380f",
  "0f2820322010f2f0000aa000f331112b20f42223afdffddd4664f402f80f0f61f0ffffff9baf88fffffff7",
  "6444aabf88ffffff466f4612ff80f3f11f4f64449bbd99fa200402af000222208a22f0g12/06e8f2066f6f",
  "cffdff466c5f9fee88fffffff66c4406ff04f7799f466fc4066f80f7791f2f6a2216f800f66a0006e80806",
  "6a803f79f18ee8a956f45502a1f482af1f0fe1f002e01ffbac9afffffff6e676a3bf3213b991g13/2f01f1",
  "fb11192a050f2a0188aa89812a211faa0f002e11f4ff4452332f2f33a0f0f79f0273f3f9bbc98fffffff77",
  "4440f7f80ffffff477f44433f04f3300f1b30009bb888f3ff80f3b080f330840b34f023300177f7773373f",
  "3bbffbfff73f3bbffbg14/77777337f73bbffbb777f77337f33f3ff3f3b7333bbffbbffffff33f3333773b",
  "33f73f73bf37346f4f50224f0022cffafedf82f24ff9facf8fffffff664f4023ff8fffffff66ff5822ff0f",
  "f35ff0b24f41224f1f234f002e4f01224f00a24f02266f3ffffff13f1f193f93f1ff1f513f1bf9ffdb9fff",
  "ffff7f57533ff31b3f3b357ff7f53ff31f3f33f1bf131fffffff3f13113f1f913f1311bf3f913f1b147f64",
  "703f0f003f81f2ff1f22bf01f9ffc8ffffffff7f44423ff02ffffff57ff444fff00f3f80f0bf00013f801f",
  "ff00003ff0213f000fbf0f047f6c546f4f71264f213391f0ff1fafe645ffbacaag12/223f02133193f6ef4",
  "6022f02f230ff2b3222122002f22222ffffff0220220aa0f202600357f5f54764f44f6cffff65ff4664fff",
  "fecfcfffffff775ff477ff45777f5466ff44f6ff4f676ffcfecfcdefefcf664f4ffffffcfecfc6e64fe466",
  "4fdc6f45582f8ff82281faf63f292211f9fecfeg12/823f5f933391cf7f5482ff31f2f21fcff454f22030f",
  "2f0f0c2af198220108f20ff8af01146fc451b35ffffffff4f6ff4g19/66c44063f00ffffff466f4c422f00",
  "ffffff0b2080122000fa600f02a0004321002a22f202200146ff4f466ffc6e6f6fffffffceefdfffffddg1",
  "3/6ff4c777ff5d77f5556ffc4ff7f4f4f6f44576f54f66ffc46ff44c66ff46eeff6666f65c7f4f5a322f28",
  "328ff8f61f0873fffdfacf8fffffff764f5833ff0ffffffcf6ff5832ff2ffffff8b20f0ff28f0fb20f8abf",
  "2f2f328f28ba0f08330f156f44f0220ff0a380fff61f047f45f9bac88fffffff76f44533f11fbb999ceefd",
  "c022f00ffffff0b24001230f0f2202013b131ffffff2a20f08aa88dg121/6f447f664f6f66cfffff5fff6e",
  "4dfffeecefffffff7755ff6ff46f77ff7feefcefeefcef6744fff6446f764f6f66476f7f557f66c46fffff",
  "ff7777g121/57f5f5aeabfe02290f4f67f4aaabbf9bad8effffffffedcc027f04133395466f44022f04f23",
  "1ff0b2124fffffffaa98c12a30402a1850b21f4022105f6f6f73266f6336aff3f67f23f72ffbbeefbfffff",
  "ffeeefebafffe3373f3766ff6326ff2f6f2ff7bf2f33373f3ffffff32e2f23262f23b7bf3baeafb"]

/-- Packed bitset 24 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask24 : Nat := sunMask% [
  "46f4450220f0022f0fff61f002201g15/66660f3f001f319f466f45022f00f3311f0b2f00f22f00f220f00",
  "2a0f022f2230a20ff22222346f4ff4664ff466cff4f65ff4664ffdfecfffffffff664ff467fff7777ff466",
  "fff466ffff674ff4f64ffdeecfff664ff46e4ff4664ff6e66ff4664ffeffeff8ba8f88ba8ff8fe9f88ba8f",
  "f9bfcf8ffffffffecfc8bbff89bb9ffcfeffcfffffffffcffabaffa9ba8f8ffecfcfba8f88ba8f99fb9f98",
  "ba8f9f6fcf5ffffff566c4f1f6ff012281g14/66c44133f1fffffff566f44322f22ff3a2f1f280ffffffff",
  "2280012a8001228001f28f0122801f6f44ff230fff2380fff71ffff301fffbcfffffffff6744ff23f0ff77",
  "5dff67f4ff23f0ff2300ffb300ff2300ff23f0ff2f00ffab88ffe74fff2300ff7f75df333fbf33b1fff73f",
  "9f33f1fffbf99fffffff7775dfffffff33399f77f7ffbff99f3331ffb3319f33319f3331ff3b319fffffff",
  "b33f9ffffff46f4454664ff02280f0f61f002201f9bac88ffffffff7f55223f22133191ff6f44022f00f23",
  "00f0b2000122001faa8880fa0008fa888ff20f002200146f445ffffff466c4fcfedfc57755fdffdddfffff",
  "ff66444467f445775d5577f55577f55f6744fffffff566444f66f4446ff446666664e64f446644566fef74",
  "66cf6466cff4f6df6466cg15/66cf6467ff6577dff466ff7466ff6f6fcff4f6cf6566cf6feecfe57fdf74f",
  "6cf64f6ff6466cf7g12/022f0f0f6ff002201f9bac88fffffff66ff4023ff013319fceefcc022ff1f2300f",
  "0f2000122000f2f00002a000f331110a20f022222fdffddd4664f402f80f0f61f0ffffff9baf88fffffff6",
  "64448abf88ffffff466f4402ff00f3f11f4f64449bb999f2200002af000220000a20f0g12/0668f0066f0f",
  "4ffdff466c5f9fec88fffffff66c4406ff00f7799f466f44066f00f7791f2f6a22166800f6680006e80006",
  "68001f79f18ee88946f45502a0f002af1f0fe1f002a01ffbac98fffffff6e67622bf3213b191g13/2b01f1",
  "fb11112a010f2a0108aa89802a011faa0f002a01f4ff4452332f2f3380f0f71f0233f3f9bbc88fffffff77",
  "4440f3f00ffffff477f44033f00f3300f0b30009bb888f3ff00f3b000f330000b30f003300177f7773373f",
  "3bbffbfff73f3bbfbbg14/77777337f33bbffbb777f77337f33f3ff3f3b7333bbffbbffffff33f33333733",
  "33f73f333f33346f4f50224f0022cff8fedf80f24ff9facf8fffffff664f4023ff0fffffff66ff5022ff0f",
  "f35ff0b24f01224f1f224f002a4f00224f00a24f02226f3ffffff13f1f113f93f1ff1f113f13f9ffdb9fff",
  "ffff7f57513ff3133f3b357ff7f13ff31f3f33f1bf131fffffff3f13113f1f113f1311bf1f113f13147f44",
  "503f0f003f80f0ff1f003f01f9bfc8ffffffff7f44403ff00ffffff47ff440fff00f3f00f0bf00013f001f",
  "ff00003ff0003f000fbf0f047f44546f4f70220f213391f0ff1f2f6645ffbac8ag12/023f02133193f66f4",
  "6022f02f230ff2b2222122002f22222ffffff0220020a20f202200357f5f54664f44f6cffff65ff4664fff",
  "fecfcfffffff775ff467ff45775f5466ff44f6ff4f676ffcfecfcdeecfcf664f4ffffffcfecfc4e64f4466",
  "4f5c6f45582f0ff82281faf63f282201f9facf8g12/823f1f933191cf6f5482ff11f2f01fcff454f22010f",
  "2f0f082af118220108f20ff82f01146f4451331ffffffff4f6ff4g19/66444023f00ffffff466f44022f00",
  "ffffff0b2000122000f2200f02a0000220002a22f202200146ff4f466ff4666f6fffffffceefdfffffddg1",
  "3/67f44577fd5577f5546ff44ff7f4f4f6f44566f44f66ff446ff44466ff46e6ff6466f45c7f4f5a322f28",
  "328ff8f61f0832fff9facf8fffffff764f5833ff0ffffffc76ff5832ff0ffffff8b20f0ff20f0f320f0a3f",
  "2f2f320f08b20f08320f146f44f0220ff02280fff61f046f45f9bac88fffffff66f44133f11fbb999ceefc",
  "c022f00ffffff0b20001220f0f2200013b111ffffff0a20f08aa889g121/6f447f664f6f66cfffff5fff66",
  "45fffeccefffffff7755ff67f46f77ff7feefcefeefcef6744fff6446f664f6f66446f7f557f66446fffff",
  "ff7777g121/57f5f5aaabfe02290f4f65f4aaabbf9bad8cffffffffedcc023f04133195466f44022f04f23",
  "1ff0b2104fffffffaa98c02a1040221050a21f4022105f6f6f73262f2326aff3f63f23f62ffbbeefafffff",
  "ffeeefebafffa3373f3766ff6326ff2f2f2ff3bf2f33373f3ffffff32e2f23262f23b73f3baeafb"]

/-- Packed bitset 25 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask25 : Nat := sunMask% [
  "g11/9ff6f9fff6df9ff6g29/7f9fffefffffefafff79dffffff9ff6fb1ffffffffe8f1ffffffff7fffffeg",
  "129/9fbffbffe8ff9febg32/9ff9g17/cfffffffbbfeffbg18/bfbffbdffffbg14/7ddf5f6ff9g24/1f3f9",
  "fffffff5f7fdf7fafafff3eeg19/1ff8f9ffffff5feff99fff95g26/bg35/7fffffbfffff3g11/7g37/dff",
  "fbfffff7fdffffff9ff3g31/dbff7g20/9g17/bffffffff3ffdfffffffff5ddffffffff79bffff1f55f39f",
  "fdfffddg12/7f7ff75f75d5ffffff9fbf9fff3ffffff1fddff5f5ffffff1fbff5g12/9fbf9g126/7dfffff",
  "ff7efffffdf7dffcg20/5f7fffdf7fff7g14/efffffcf7df6cf7g11/7ffffff5fffffdfeff7g14/efff1f6",
  "fff5ff0ffdfecg20/1f35ffffefff1f2fffffb8g20/1fa9ffffffff3fafffbfbg137/7fffffffff5f7dffd",
  "ffffdg12/1ffff5fff9ff5f7fff1f7fffff79ffffffff9ff9f1fffffffff9g10/7ff1bffff9ffffff9ffff",
  "dffff9f9ff9f99ff8fffffcg14/bfffbb9ff999g23/9fff8f9ffffff9ff8g13/9bfff9g17/bffffdfdbg23",
  "/9ffff3g16/bfffffdffffdf59ffdb9fffffffffdf1ffffffbffff3bfffb9ffffffbg17/bg23/3fffffbff",
  "fff7f7fffff7g12/3ffbg11/3g17/bg10/7fffff9ff7fffffeffd3f2fffdfeffdg30/9f3g14/59f6ff1fff",
  "fffffeff1ffffffbffffbbfeff3g16/bffffbf5g24/3fffbfffffff7fffffffffbffffbfffffdf5g12/1ff",
  "9fbffffff5g10/1fff7fffffff9fffabfbff1ffbff0ffdffeg14/bffff3ffffffdfffdfffff8ffffdcffff",
  "9f99ff8a1g23/1dfffe5g126/5ffffdffffffff6fffff6fffffeffdg14/7ff5ffffff7f6g11/7ffffffffd",
  "dffffdg24/dfeffddffdfdfffffffffabfbf63f7bf33ffffecg14/9f3fff9f33fdff7fffbfffbffff3ffff",
  "f5f5ff70b9ffffffdfeff9ffffff9f2fff9fffbg125/df7fffffff6fefffffffffefffffffddg16/cd7fff",
  "ffff7fff7fffcfff7ffffffff7fffffdg11/dg14/efeffff7ffbffffbfff8ff9ff1f39fffffdffcfdg12/9",
  "ffff1g27/af3fff8f1fffffffffaf3ffffff9ffff1bffff3dfffdf5fffffff7aaffff9ff5ffeffdffddg13",
  "/5fff9fffbfffdfffdf5fffcg10/cffdf79ffffffff1fb9g14/9fff8g486/73ffffffffeff3f6ff33f7fff",
  "ffeg15/bfffff3f7ffb7fffff3f6g14/bg12/3feef3g12/bfefff"]

/-- Packed bitset 26 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask26 : Nat := sunMask% [
  "g11/9ff6f9fff6ff9g32/7fdfffefffffefffff7ffffffff9ff6fb3ffffffffeg11/7fffffeg131/bfffff",
  "efffffeg65/eg49/dfdffffdg24/3fbg11/7fdf7fbg44/ddfffd7g62/7g11/7g53/bg14/9g35/bg23/9g17",
  "/bffffffff3ffdg10/ddffffffff7fbffffffdg10/ddg12/7fffff7f7fd5ffffffbfbfdfff3ffffffffdff",
  "fff7ffffff7fbff7g16/dg126/7dg47/df7fff7g25/eff7g11/7g14/eff7g14/efff1fefffffffffdfeg21",
  "/1fbfffffffff1fag27/1fag11/afffbfbg137/7g15/dg17/3ffff7ffffff7fffff1f7fffff7g35/7ff3bf",
  "fffbffffff9ffffdffff9f9ffff9g24/bg34/dfffffbffffffbg16/bbfff9g24/dg77/5g66/bfffffbffff",
  "f7f7g33/3g28/7ffffffff7fffffefffffffffdfeg33/9f3g14/5ffeffbg23/bffeffbg23/dg24/7g34/7g",
  "12/5g22/5g11/9ffffbfbg11/dg39/dg12/9ffffb3g23/1dffff5g140/6g14/dg17/7g20/7ffffffffdg30",
  "/dfeffddffffdg14/eg11/eg21/dffffdg23/5g12/dfeffdg12/dg129/dfffffffff7g19/ddg16/eg17/cf",
  "ff7g26/dg16/eg36/dg17/7g29/7fffff7g11/7g11/5fffff7dfffff5g41/7fffffffbfffffffff5g29/3f",
  "bg15/9g491/3g11/3f7g11/eg21/3f7fffffffffbfeg27/3g17/bfefff"]

/-- Packed bitset 27 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask27 : Nat := sunMask% [
  "g11/9ff7fffff6dfdff7g29/7g11/efffff7ffffffff9ff6fbbffffffffeg11/7g137/bffbfff9ffffebg3",
  "5/9g25/bffeffbg45/dff7f7g27/3g11/7f7fff7fbg27/7g11/7ffff9fffff7g26/bg35/7fffffbfffff3g",
  "53/bg14/bg35/bg50/3g14/dg29/dg23/dg23/dg170/7ffffffdf7g32/7g18/eg10/7g14/7g17/7g18/3f6",
  "fff7ff2ffffecg20/3f35ffffefff3f2fffffb8g20/7fefffffffff3fafffffbg137/7fffffffff7f7g21/",
  "bffffffff9ff7fffff7f7fffff79g34/7ff3fffffbffffffbfffffffffbfbffbg11/cg49/dfffag30/bg22",
  "/dfdg77/dg17/dffffffbg17/bg29/bfffff7f7fffff7g15/bg11/7g47/bfffffffeg33/bfbg15/bfeg11/",
  "efffffffffbg34/5g24/7g11/7g22/7g12/7g11/7g10/7g11/9fffbbfbff1fffff3fffffeg36/eg12/9fff",
  "aabg23/1ffffe5g131/dffffffff6g11/effdg17/7g29/dg35/dfffffdfffffffffbbfbf63g10/ecg20/bf",
  "f3fdff7g12/bfffffff5ff72bbffffffffeffdg16/bg135/7g20/dg16/ef7g11/7fffefff7g26/dg16/eg1",
  "6/dg17/dfdg17/7g29/7g29/5fffff7ffffff7ffffffffbbffffbff7g23/7fffbfffbfffffffff7fffeg16",
  "/bffffffff7g21/ag487/3g11/3f6g11/eg21/3f7fff7fffffbfeg27/7feg21/"]

/-- Packed bitset 28 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask28 : Nat := sunMask% [
  "g11/9ff6f9fff6g35/7fbfffffffffefffff7fdffffff9ff6fb3ffffffffeef1g144/9fbffffffbff9febg",
  "32/bg20/eg10/eg21/bfbfffdg21/df5f6g27/3fbfbfffffffff7fdf7fafaffffeeg19/9ffef9ffffffdfe",
  "ff99fff95g62/7fffffbfffff3g11/7g41/bg14/9g35/bff7g20/9g26/3ffdg251/7dg17/dffeg20/7ffff",
  "fff7fff7g14/efffffef7fffff7g11/7ffffff5g10/7g14/efff1fefff5ffbffdfeeg20/3fb7ffffffff1f",
  "affffffeg20/1fafffffffffbfbfffbfbg137/7fffffffff5fffffdffffdg12/bffffffffbffff7fff5f7f",
  "ffff7bg11/bf3g20/7ff1bffff9ffffff9ffffdffff9f9ffbf9fffbfffffeg14/bg34/dfffafbffffffbff",
  "eg13/9bfff9g24/dg24/bffff3g16/bfffffdg11/bbg11/1ffffffbffff3bfffbg25/bg23/bfffffbfffff",
  "7f7fffff7g12/7g14/3g17/bg29/bfffffdfeffdg30/9fbg14/5ffeff3g18/bffffbfffff3g21/bfdg24/3",
  "g26/bfffffff5g12/5g11/5g10/1g11/9fffebffff7fffff7ffdffeg14/bg21/9fffffdffffff9fffeb3g2",
  "4/dffff5g126/5ffffdffffffff6g14/dg38/7ffffffffdg30/dffffddffffdfffffffffeffff6g11/eeg2",
  "2/77ffff7g18/7f5ff76ffffffffdfeffdffffffff6fffdg139/6g20/dg26/7g11/7g26/dg24/bffffbfff",
  "ffffff7ff9g10/dg12/bffff3g29/3fffbf3g18/9ffff9bffff3dfffff5ffffffffafffffbff5ffeg20/7f",
  "ffffffbfffdg20/efffffbffffffff3fbg15/9g490/73ffffffffeff3f7ffb3fffffffeg21/3f7ffbfffff",
  "f3f6g14/bg12/3feef3g12/bfffff"]

/-- Packed bitset 29 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask29 : Nat := sunMask% [
  "g11/9ffffffff6dfdffeg29/7f9fffffffffefafff7dfffffff9ff6fbbffffffffecg146/9fbffbffffff9",
  "feg33/bffbg25/bffeffbg18/bfbffbg24/5f7g27/1f3fdfffffff5f7fdg31/5ffdfdffffffdffff9ffff9",
  "7g62/7fffffbfffff3g49/dfffbg14/9g34/dbg23/dg26/3g276/dg22/7fffff7g18/eg10/7dg13/7g17/7",
  "g18/1fffff5ff0ffdfecg20/1fb5ffffffff1fafffffb8g20/5fedffffffff3fbfffffbg147/5ffdffdg17",
  "/9ffffffff9ffffffff5f7fffff79g23/dg10/7ff3fffffbffffff9g11/bffbg11/cg14/bfffbf9ff99dg2",
  "3/dfff8ffffffffdffcg18/9g24/dbg23/dffff3g29/7fffdbbfffffffffdfdg11/7ffffbg49/3fffffbff",
  "fff7f7fffff7g77/efffdfeg33/dg19/eg11/eg44/5g24/3fffbg17/bg12/7g12/5ffdffffffff5g10/7g1",
  "1/9fffffffff1fffff0ffdffeg19/3ffffffdfffdfffff8g12/9fffaabg23/1ffffe5g126/5ffffdffffff",
  "ff6g11/effdg14/7ff7ffffffffeg20/dg35/ddffffdg12/bf6bf7bfffffffecg14/9f3fff9f33fdff7g12",
  "/3fffffff5ff70bbffffffdfeffdg16/bg147/effffffffdg18/7fffffff7fff7fffffff7ffffffff7g17/",
  "dg39/7f7dfffffdffdfdg12/dffff5g29/7g29/5fffff7dfffdf5g17/5fffffdfffdg13/5fffbfffffffdf",
  "ffdg31/7g21/8g487/3g11/3f7g11/eg15/bfffff3fffff7fffff3f6g27/7feeg20/"]

/-- Packed bitset 30 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask30 : Nat := sunMask% [
  "fffffffff9f9ff7fffff6df5ff6g17/eeefffffffff7bg10/efe1ff79fffffff9ff6ffbffffffffeg11/69",
  "g134/effffdffffffafefffefeg21/efffffbg23/bfaffbffeffbg23/dffbg17/7dff7f7g24/dff3f7ffff",
  "fffff7f7g11/3g21/7g11/7f7ff3ffbfb7g26/bg35/7fffff3fffff3fffff3fffffbg158/defffffffffbf",
  "affffbeg10/dg11/defffeffffff9ffffefbfffb9ffffefbffff9ffffeg160/dffff7fffff6df7ff7dg17/",
  "cffff7fffff7fffff6ffffffff7fffeg10/7dg13/7g11/7fffff7g16/bf2f7ffffff0ffffecfdg18/3f75f",
  "fffefef3f6ffffff8afff6ff1g12/6feff5ffffff2fe9f5ffffag135/7ffffffdffff7dg20/bffffffff9b",
  "f7fffff7f7ff7ff79bg33/79f3ffffbbfffffd2fffffffffbf2ff3g11/cg14/afffbf3ff9fdg18/bffffdf",
  "ff0ffffffffeg21/bfffffff3fffffffffbfbffffdbg20/dfdffffb7g12/7ffff7fffdbffffff7fffdbbg1",
  "1/dffffff7ffdffffffb3ffffff3ff3fbfffffffffbfbg26/7fffbffffb7f7fffff7g75/efefffffeg29/e",
  "g15/7fefffffeg11/efffffffff6g20/5ffffffbffff7f5g21/dfd3fffbfffffff7fffffffffb7fff7bf3f",
  "fff7g12/7g11/7fffffffffb7fffffffff2f9fffbbfaff1ffeff0fffffcg11/cedefffa7g16/a1ffffffbf",
  "fff1fff8ag22/9f1ffffe5g126/6ffffdfffdffff65fffff4ffffeeg11/dfffffff57f77f5ff6g45/6g10/",
  "dfffff5fffffffff9bfaf63ffbf3fffffecg14/afffffbff3fdff7g12/2bffffff5ff30bbffffffefeffdg",
  "16/b3ffffff7fb7ffffffffefeg39/6f6fefffafa3ffffff7f6fffff3febffffff6ffff7g16/e3g14/7fff",
  "ffffffeg10/dg18/7f7fffff7ffffffffdff7g33/6ffff7g12/eff7g23/dfdg12/effff5g17/7g11/7g24/",
  "effdf5fffff5ffffff7fffffffffbg29/ef7fffb7ffffbfefffff7fffa7ffffffbg17/7g21/ag375/7fff6",
  "f6fffefefffffefeg11/efefffeg21/7fff7g29/6f6g15/3fffffff7fff3f6fffff7fffffeeg10/eeffbff",
  "fff3fffff7fffff3f6g27/7feg21/"]

/-- Packed bitset 31 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask31 : Nat := sunMask% [
  "g11/9ff7fffff6df5ff7g29/7g11/efffff79fffffff9ff6ffbffffffffeg11/7g147/bfeg33/bg25/affb",
  "ffeffbg44/7dff7f7g27/3f7fffffffff7f7g33/7g11/7ffffbfffff7g26/bg35/7fffffbfffff3fffff7g",
  "164/dg10/bfffffffeg23/efffeg11/efbfffffffffeffffffdffffeg165/7fffff6df7fffdg22/7fffff7",
  "g18/eg25/7g17/7g18/2f7ffffff0ffffecg20/3f75ffffefff3f6ffffff8ffff6g15/6fefffffffff2feg",
  "143/7g11/7dg20/bffffffff9ff7fffff7f7fffff79g34/7ff7fffffbffffffbfffffffffbfaffbg11/cg4",
  "9/dfff8ffffffffeg46/dg51/dg11/dg13/dg24/3g47/bfffff7f7g81/efefffffeg53/eg11/efffffffff",
  "eg27/bffffff5g24/3fffbfffffff7g35/7g11/7g10/7g11/9fffbbfaff1ffeff0fffffcg14/effff7g16/",
  "eg12/9fff8eg24/1ffffedg140/67fffff6ffffeeg19/5ff77f5ffeg56/dfffffdfffffffffbbfaf63g10/",
  "ecg14/afffffbff3fdff7g12/7fffffffdff70fbffffffffeffdg16/bg135/7fffffffffeg10/dg18/7fff",
  "ffff7g11/7g51/eg26/dg14/effff5g54/effff5fffff7ffffff7fffffffffbg31/7fffbg13/7fffeg25/7",
  "g21/ag375/7fff6f6g11/eg15/eg25/7g35/6g15/3g11/3f6g11/eg15/bfffff3fffff7g35/7feg21/"]

/-- Packed bitset 32 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask32 : Nat := sunMask% [
  "g11/9ffffffff6dfdg32/7bg10/eff9ff7ffffffff9ff6g11/eg12/9g139/dffffffbfffffffeg27/bg25/",
  "efffffeg26/dg24/7f7g53/3g21/7g11/7ffffbfffff7g62/7fffffbfffff3fffff7fffffbg158/dg17/be",
  "g23/efffeg11/efbfffb9ffffeffffffdg176/eff7ff7dg22/7g20/7fffeg25/7g11/7fffff7g18/2f7fff",
  "fff0g26/3f75ffffefff3f6ffffff8ffff6ffbg12/6feff7ffffff2ff9f7g152/7dg20/bg11/7fffff7f7f",
  "ffff7bg35/9ffffffbbg33/cg18/bffff9fdg23/dfff8g55/dg29/7g21/dg11/dg13/dg17/7ffffff3ffff",
  "bfffffffffbfbg30/bffffb7f7g81/efeg59/eg11/efffffffffeg32/7f5g28/bg17/b7fff7g43/7g11/9f",
  "fffffaff1ffeff4fffffcg14/efffa7g16/a1g11/9fff8g23/9f1ffffeg127/7g13/67fffff6ffffeeg19/",
  "57f77f5ff6g62/5g12/bf63ffbf7fffffecg14/afffffbff3fdff7g20/dff74ffffffffefeffdg16/bg145",
  "/eg10/dg26/7g11/7g33/effff7g12/eg41/effff5g57/df5fffff7ffffff7g41/7fffb7ffffffefffffff",
  "ffe7g24/7g21/ag379/6f6g11/eg15/efffeg21/7g33/6g17/3g11/3f6g11/eeg14/bfffff3fffff7g35/7",
  "feg21/"]

/-- Packed bitset 33 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask33 : Nat := sunMask% [
  "g11/9ffffffff6df5g32/7bg10/efe3ff7dfffffff9ff6g11/eg147/eg11/bfeg27/efffffbg31/eg78/dg",
  "67/bg32/bg35/7fffffbfffff3g170/dg18/eg10/dg12/efffeffffff9ffffffbfffb9ffffeffffff9ffff",
  "eg174/7ff7dg17/cffff7g11/7ffffffff7fffeg25/7g11/7fffff7g18/3f7ffffff0g26/3f75ffffefff3",
  "f6ffffff8g20/6fefffffffff2fedg154/7dg20/bg11/7fffff7f7ff7ff7bg34/7df3ffffbbffffffbg11/",
  "bg14/cg18/bfbff9fdg23/dfff8ffffffffeg46/dg21/dfdffffb7g21/dfffffff7fffdbg12/dg16/bbg50",
  "/7fffbfffff7f7fffff7g192/7f5g21/dfd3fffbg17/b7fff7fffffff7g12/7g11/7g10/7g11/9ffffffbf",
  "f1ffeff0fffffcg11/cedefffa7g16/a9g11/9fffaag22/df1ffffe7g126/7ffffdffffffff67fffff6fff",
  "feeg19/77f77f5ff6g45/7g16/dg12/bf63ffbf3fffffecg14/afffffbff3fdff7g20/5ff70bfffffffefe",
  "ffdg16/bg145/eg10/dg20/7fffff7ffffffffdff7g51/eg28/dg12/effff5g29/7g24/effdf5fffff7fff",
  "fff7g39/ef7fffbfffffbfefffff7fffeg25/7g21/ag487/3g11/3f6fffff7fffffeg11/eeffbfffff3fff",
  "ff7fffff3f6g27/7feg21/"]

/-- Packed bitset 34 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask34 : Nat := sunMask% [
  "fffffffffdg10/6dg22/eeg10/7g11/eg17/6g159/eg11/bg29/efffffbg23/bfefffffeg149/bfbg63/7f",
  "ffff7fffffbfffff7g165/eg11/afffffeg23/efffeg11/efbfffbfffffefbfffffffffeg171/efffff7dg",
  "17/cffff7g11/eg12/eg62/3f7ffffff0g26/3f75ffffefff3f6ffffff8ffff6g15/7fefffffffff3ffdg1",
  "54/7g21/bg11/7g15/bg41/bg22/7g11/cg18/bffff9g29/0g38/7g38/dg20/7g20/dg20/7g65/bfffff7f",
  "7g186/5g11/7g23/dffffffbg17/bffff7bg52/6ffffffffaff1ffeff4fffffcg11/cefffffag17/ag16/8",
  "eg22/9ffffffeg127/7g13/65fffff4ffffeeg11/dffffffff7f77ffff6g77/63ffbf7fffffecg14/affff",
  "fbff3ffff7g23/74ffffffffefeg19/bg19/efeg39/efefefffeg11/efffffffefffffffeg21/eg25/eg31",
  "/7fffff7g45/eg59/eg62/dg14/7g39/ef7fffbfffffffefffff7fffefffffffbg17/7g21/ag379/6f6g11",
  "/efeg13/efffeg25/7g29/6g17/7g11/3f6fffff7fffffeeg10/eeffbfffff3fffff7g35/7feg21/"]

/-- Packed bitset 35 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask35 : Nat := sunMask% [
  "fffffff6e5g10/61fff2e19g15/eeefff7f8ffff3bfff7fdffaffaff3799fffffbfff6f9fff70fff3e0fff",
  "2f2fffffffff2f7ffd7f5ffdfe4ffffffffdf67fff7e5ffdfeeg10/ecffdfffffff77ffd77fffdf7ffff77",
  "4ffdg13/66ffd7e6ffd7f6ffff6efff7f4ffffffffdffcffffffff9fefffffffff9bfcg10/edffffffffbf",
  "bfffdg14/cffbbfffbffeffbffecffffffff9bfafbffffffdbfdfbfffdfdg12/dfeg22/eeccf9fff9fffff",
  "ffdeffddfaffaffffeeg15/eaef9ff8c99afccddfecfd9bfd99f7fffff6g20/bfffbg10/effeg14/67ffff",
  "a3faff73fbfffffffff7fbfff3fbffbffbffaffeffefffffebfaff7ffdff7f7g10/73fdf3ffbg18/dfffff",
  "ffff3bbf77ffffbg11/bffd9fffffffff39g15/7g129/dffdddg12/dfedfffffddg14/efcfd5fffc777f7f",
  "7577fd75f7ff5f775dg15/6fdffffffff6f6ef5efcf5g12/deedf7g12/5efcg15/eecff7f7ff7ff7fff5e6",
  "ff7fefff7fffeffdffff7ff7df7fffcfffffff77ffeff5f6ff75efff7g18/1fffff57f09g25/37f7ffffff",
  "ff1efffffff88f9ffffffff09ffff0ff1ff9cff7f1df7ffcff36f7ag127/5ffdf7g12/57fddf9fffd9ffff",
  "fffffddd1fffb5f77bbff77fd55f7ff7f7799ffffff7fff993ff7fdf97f99d1ffbd9ff7df5bffdb9f7f5df",
  "57f5fdffffff9ff1fdf2f19ffbfefbg12/bfffbf37fbbbg13/3f19f9fff99fff0dbffffff9bf8ff3fffdbf",
  "efcfd32f59fdff5d5f7f7ffffffff9ff9fdb7ffbg16/ded9fff81ffffffd7fff5ffffafffff8ffbff91fff",
  "9abfffffff3f181f3f1cddffff5b3f5affff7g16/77ffbbffbg19/3f7fffbfffbf777fff3f7fbff3ffbfbb",
  "ffbfffffbfffffff33f7ff77g10/7bg130/57fdffffffff1ff3f513f1bffffffdg11/d3fffbbg13/bffbff",
  "3f3bf9bffb1fffffffff1bf13fff9fff1fb5ffffd53f5f1fff7ffd7feg11/1ffbbf09f9ffccg10/ccdbfff",
  "a3ffffffd7ffd7dfff8dffffffdfffd5fffaa3fff0cfffffffd7f4cdffffffd7fee5fffffffef4f7ffffff",
  "fffdfffee6dffbefebg14/3f93f737fff6effffbbfaff334fffbffb3fffc83ffe6affffffff2f4ebfeecf7",
  "f2f68fd7f5f557e4f5ffffffff65fff6f4ffffecfdfffffffffdffff7fff7777f7f66ff7fffffff776ffdf",
  "fffdfffeg14/dffcff7f6cff56f6fddffffdd6fcffffffffbf6bff92f1bfbfecg14/9f3fffbff3b7df7ff5",
  "fffffff3ffbffffff5ff60b3fff8ffdbafb9ffffffff6fff9af4b1d7ffff5g11/dfeffdg23/dbf3fa3ffff",
  "ff566fff5fbfadffffff9fffb3ffffffffefbf17afa357fff97e6ff752bfafd7ffdg19/dfeffffffffdg16",
  "/eff77ff7d77ff5deffcdff7fdffffff5ffffdfff7fffd7ffc5dffffdfffffffeffefdff5g14/9ff1f59ff",
  "fffdffdf9g12/9ffff1g12/9bfff7g11/1g13/bfbfbfff9fbdffdfdbbf5f3d7f5df5ee4g10/e9ff57f4df9",
  "bfccfffffffffefcf5f3f9fffbfffdeefdg13/dfffdfff71ffff60af33b3fffffffffeecff9bfc8g128/ee",
  "g16/6eg28/77ffffeeg10/77g11/6g16/6g11/7g245/7fff776eef7ffffff3f7ff73ffeffbbeefbfffffff",
  "feeffbfffff3ffffb766fff3a7ff7f7fefffbfffbff7ff7ffffff33eef372fefb7ffff7ffffff"]

/-- Packed bitset 36 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask36 : Nat := sunMask% [
  "ffffffffeg11/67ffffeg17/eeefffffbffff7bfff7g11/7g11/efbfff77ffffe6g158/bfefffffffffbff",
  "eg20/bg20/efffffffbffeffbg50/eg24/eefbfffbg17/affffeeg16/bffbffafbg12/bfffbg33/bg13/eg",
  "15/7fffff3fag17/bfff3fbg84/bff7g20/bg284/eg18/eg16/eeff7fffffff7fffff7g12/eg62/3fffff7",
  "ff2g26/3ff7ffffffff3ffffffffeg11/afffffbff3g17/bfffbg145/7fffffbg17/3ffffffffbffffffff",
  "7ffffffffbg11/bfbfffffffffbg14/bffffbffffff7g11/bff7g11/eg14/bfffbf3fffbbg22/bffff6fbf",
  "fffffbffeg14/bfffbffff7g49/bg16/afffffefffffbfffffabg11/bg16/bffff7g17/7ffbg23/bfffffb",
  "fffbfff7fffbf7fbg11/bfffffbg175/3g23/3g47/7g22/bfff7g17/7fffff7fffffeg11/eg41/efffff7g",
  "152/7feg11/6g11/eg29/6g11/7g65/6ffffff7ffffeeg23/7ffff7g24/6g10/eg167/eg35/7g11/7g17/7",
  "g30/7g17/7ffbg23/bffffbg29/bg15/bg14/bffffbffffff7g14/bff7ffeffbffeg14/7fffffffbg30/bf",
  "ffffbff3fbbg14/bg133/eg47/7fffffeg11/7g291/7fefffffffff3f7fff3fffffbfeg15/bfffff3ffffb",
  "ffffff3f7ffffffefffffffbg12/3feefbg18/"]

/-- Packed bitset 37 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask37 : Nat := sunMask% [
  "g20/6dffffeg17/eeefff7f9ffffbbg11/affff99fffffffff6fbfff79ffffecg146/dg11/9feg23/effff",
  "fffffbg31/efffffeg45/dfeg24/ceg13/dfffdg10/eeg19/dffcffffffffdfecffffff9g63/7fffff3fff",
  "ffbg49/dg52/3ffff7g30/b9g273/eg18/dg16/ecffff7g11/7g12/eg10/7dfffffdg16/eg27/1fffff5ff",
  "1g26/3ff7ffffffff1ffffffff99g16/9ff5ffdg11/dffffffbg145/5ffdffdfffdg13/9fffbffffbbfff7",
  "fffdffffffff99g10/9ffff7fdffffdg11/dffffffbfffffff5g11/bff7g11/eg14/bfffbf3ffbbg28/0ff",
  "ffffffdffcg18/dg19/9fffffbg23/9fff9g35/bg29/bg22/7g26/3f7fffbfffff7f7fffff7g177/5g14/7",
  "fffffdg20/3fffbg17/bffff7bg19/5g11/dg32/1fffff0fffffcg11/cefbfffafffffffdfffdfdfff8g16",
  "/aag29/eg35/eg17/dfff7g31/efffffeg23/cfffffff5g13/6g11/eg17/7fff7f7fffff6g57/dg17/bf6b",
  "ffbfffffffecg14/9f3fffbff3bfff7g13/bfffffffff70bffffbffdfeg19/bg121/dg25/eg29/7fffff7f",
  "ffdg25/7fffdg23/dffdg20/9fffffdg17/9g59/dffdffffffffdfffdf5g17/5fffffdfffdg11/ef5fff9f",
  "ffffffdfffdg21/7fffff7faf7g21/8g487/7fefffffffff3f7g11/eg15/bfffff3fffff7fffff3f7g29/e",
  "eg20/"]

/-- Packed bitset 38 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask38 : Nat := sunMask% [
  "g20/effff7eg17/efefffffbfffffbg14/7ffbfffffbg14/7effff7g24/eg11/6ffff7efffffeg11/eg16/",
  "77fffff7ffff7g18/6g10/7g34/bg11/bbg12/efffffffffbfbg21/bbg12/efffffffffbbg11/bg47/eg23",
  "/affafffffeg15/efffbg17/bbffbffffffff6g20/bfffbg10/effeg14/67ffffb3faff7ffbg15/3ffffff",
  "fbffag23/7g17/3g35/77ffffbg11/bg180/eg22/effff7fffef77fffff77fff7f7ffff7g18/6g10/eg154",
  "/3fffff77ffbg25/37g10/7g11/bg17/3ffffff7g10/3fffbg127/7g17/77g22/3fffbff77fbg14/7g18/7",
  "fffb7ffbf7g11/bg11/7g11/bffffff3ffbffbg16/bfffbf37ffbg19/bfffbg13/bbffff3g11/3bffbffff",
  "ffff7g17/7ffbg17/eg23/effffffffbffbg14/3ffaff7g11/bffbg49/bfffffbfffbff77fff3fffbff7ff",
  "bfbfffbg13/33fffff7g10/7bg142/3fffffbbg22/3fffbg14/bffbfffffffbfffbg13/7g18/bg11/7g26/",
  "eg11/efffffeffffffff7g41/7g42/efffffeg17/bfbffffffff7eg16/bffbfffffffffeg22/bffbffffff",
  "f7feg11/6ffff6ffffffeg17/7g10/66g10/7g40/7g25/7g29/7g11/7g63/7g13/eg27/bf3fag13/7fbfag",
  "21/efffffffff7g43/eg28/77ffff77ffffeffeg26/7g46/bg23/bg48/bg16/bbg10/7feg15/77ffffbbg1",
  "2/efff7g13/eg29/efff33bg15/bbg197/7g292/77efffffffff3f7fff3fffffbbeg15/bfffff3ffffff76",
  "g10/7fffffbg16/bbeffff6g16/"]

/-- Packed bitset 39 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask39 : Nat := sunMask% [
  "g20/effff7eg17/eeefff7fefffffffff7fffffffeff7g12/efffff7efff7feg15/7g142/bfefffffffffb",
  "bg12/efffffffffbg23/bbffffffefffffeg22/bg47/eeeg15/eg14/eg22/eefffffffffeeffffffbfffff",
  "fff6g24/bg10/effeg14/67ffffb3fefffbg17/bg16/eg17/7f7g10/77fff3ffbg28/3fff77ffffbg25/bg",
  "273/eeg35/eeffff7g10/e6g12/eg17/eg16/eg27/3fffff77f3bg25/37f7ffffffff7fffffffffbg16/3f",
  "f7g18/7f7bg145/7g23/bfffbg23/bg15/7g25/bffffffff7f7ffffffffbff7g26/bfffbf37ffbg14/bfff",
  "fbfffbffff6g11/eg15/7f7fffffffff7f7g14/b7ffbg19/bfffbffffffff7g17/bffbffffbbg26/3ffbg2",
  "2/7g26/3f7fffbg15/bff3ffbfbfffbfffffbg26/bg142/7ff7g26/7g44/7ff77g17/7f7fffffffff7g13/",
  "3fffbf2bffffeg11/eefbfffaffffffff7ffffffffeg22/2g21/7g11/eg23/befeg15/3fbfff7ffff6eg16",
  "/bffbfffffbfffefbg14/eeffffbffbff7ffff7fe7g10/67fff6f6ffffeeg16/7ffff77ffff66g47/eefff",
  "ff7g22/7bffbbffbfbg17/bf3fffbff3bfff7g10/bffbg10/3bffffbg21/bf7bg147/eg28/77ffff77g34/",
  "7g46/bg23/bg66/bf7fff7ffff7feg15/77ffffbfffefffffffffefef7fffbfffffffffeg29/efaf7g13/e",
  "fffffffbg146/eeg46/7g12/eg28/7g245/7ffff76efffffffff3f7g10/bfeg10/eeffbfffff3ffffff76f",
  "ff3e7ffff7fefffbg18/eeg20/"]

/-- Packed bitset 40 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask40 : Nat := sunMask% [
  "7fff7ffffdg10/6dff6fed7g15/eeefff7f6f7ffdff7fff7f7fef6ffffd7f6fef7fff6f7fff7dffeg19/7g",
  "129/eg11/bfeg23/efffefffffbg23/afefffffeg11/efffffffffbfbfffffbg23/efffffebbg15/eeg29/",
  "eefffefbg17/efffffffffeaffffffag10/7g11/1fffff5ffffbg29/7fffff7fffffb5ffff3ffffffdg23/",
  "dg17/7g10/77g12/bfffffffff7g12/3ffff7g11/bg11/7fffffffbg15/bbg14/efedffffffffbffbffefb",
  "9bfbfffag13/efffeffff9ffffefffbfffafffffefafffbfffffeg11/eg147/eg18/dg16/7cffff7g11/6g",
  "12/effff6fffff7dffffedg16/efffff7g21/3f7ffffff1bg15/7fff3f7fff3f75bfffffff3f7ffffffd3f",
  "7f7f3fff757ffff5ff7g11/bffdffffffbg145/7fff7g15/efffbg13/6fffffefffffffbf7f6f7ffffffff",
  "f6f7f7fef7g17/bfffff7f7g11/3fe7g10/ecg14/afbf3f3ff9bg17/3f3fbf3ffff07fffffffeg21/7ffff",
  "fff7ff7ffffffff3f7fff3fbf3fffbfbfffffffff757fffffbfffffffff7f7f7f7f7fffb5ff3fbf3ffff9b",
  "g19/bfbfffff3fbg21/77g23/7ff3f7fffbg13/7fffffffff7f7g165/7ff5ffffffff3ff7fffffdbg16/5f",
  "f3fff3g13/7fff3fffffff3fffbg10/53f7g27/7feffeg11/1ffeff03ffffcg11/46fafff2g17/2fffffff",
  "efff7ffff8ag22/8ffffffefffffffffeg19/7fffefag15/3f3fff7fbfffeg17/3f3fffff2fffaf2g15/af",
  "ffff7f2f7fffff6ff6g10/65fffff4ffffeeg10/75ff6f7fff7f77ffff6g15/eg32/cg28/63ffbfbfbfbfe",
  "cg14/af3fffbff3bfef7f7g11/3fefff7fff703fffffffefeg19/3g21/eg24/effafbfafffffffefefffff",
  "efafffffffafefffffffafffefefefeg45/efeg29/7fffff7g29/7g15/efeg29/efffafffffffeg11/77ff",
  "af7g29/6g11/65g14/efedffff7fff7fffff7g17/7fff7fbfffbg11/6f7fffbfffffbfeg17/afffbg11/2f",
  "7fff7g17/ag369/efffffffff7f67g10/edefffffffffedefefffef7f7g18/5ff7g17/7fffefffffffffef",
  "ffff7fffffffff7fefffffffff3f6ffffffbffffeeg10/eeffbfffff3ffbff7f6fff3f6fffffffff7fffff",
  "ff7bg10/eg21/"]

/-- Packed bitset 41 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask41 : Nat := sunMask% [
  "g20/6dffffeg17/eeefff7ffffffdg10/efeffffdg10/6fffff7dg164/bfeg23/efffffffffbg23/bfffff",
  "ffeg53/eg23/eeg29/eeg33/efffffffbg63/7fffff7fffffbg102/3ffff7g31/bg273/eg18/dg17/cffff",
  "7g11/6g12/eg10/7dfffffdg44/3ffffffff1g26/3ff5ffffffff3ffffffffdbg16/dff7g14/dffffffbg1",
  "45/7g23/bg13/7g13/bg15/7fff7g21/bfffffff7g11/bff7g11/cg14/bfffbf3ff9bg19/bffffffff0g50",
  "/bfffffbg20/dffffffbg22/dg11/dbg29/bg22/7g26/3f7fffbg13/7g177/7g14/7fffffdg17/dff3fffb",
  "g17/bfffffffbg15/bf7g44/1fffff0fffffcg11/cefffffag17/ag16/aag22/cffffffeg35/eg21/7g31/",
  "efffffeg23/efffffff7g13/65fffff4ffffeeg11/dffffffff7f77ffff6g48/dg28/63ffbfffffffecg14",
  "/bf3fffbff3ffff7g13/bfffffffff70bfffffffffeg19/bg147/eg29/7fffff7g29/7g51/bg23/bg62/dg",
  "14/7g17/7g21/ef7fffbfffffbg35/af7g21/ag487/7fefffffffff3f6g11/eeg10/eeffbfffff3fffff7f",
  "ffff3f6g29/eg21/"]

/-- Packed bitset 42 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask42 : Nat := sunMask% [
  "g44/eeefffff7f7fffffffff7f7fef6ffffd7f7fefffffef7ffffdffeg149/eg37/efffefffffbg23/bfef",
  "ffffeg21/bg129/bg10/7g11/1g52/b5ffffbffffffdg23/dg29/7g72/bg31/eg11/bfffffefffbg19/eff",
  "feg13/bfffbfffffefbg169/eg18/dg17/cg16/eg12/effffeg12/dg44/3ffffffff1g26/3ff7ffffffff7",
  "ffffffffdg20/7g11/bffdg156/7g19/bg27/bg17/7f7g21/bfffff7g13/3ff7g26/afff3f3ff9g20/bfff",
  "fffff0ffffffffeg21/7fffffff7g11/3fffffbg20/dg20/7ffffffffdg11/dg53/7g23/7ffffffffbg23/",
  "7g170/5g11/7g23/7ffffff7g17/7g22/5g30/7ffffeg11/1ffeff43ffffcg11/46fffff2g17/2g16/8ag2",
  "2/affffffeg29/7g59/efffffeg23/efffffff7g14/5fffff4fffffeg11/5ffffffff7ff7g83/3ffbfffff",
  "ffecg14/afffffbff3g18/3g10/4bfffffffefeg19/3g61/efefffffefafffffffbfefffffffefffefffeg",
  "47/eg83/eg56/7ffag62/dffffffff7fffff7g21/7g17/6f7fffbfffffbfeg33/2f7g21/ag369/efffffff",
  "ff7ff7g10/edefffffffffedffefffeg22/7ff7g47/7fefffffffff3g13/eeg10/eeffffffff3fffff7g59",
  "/"]

/-- Packed bitset 43 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask43 : Nat := sunMask% [
  "fffffffffdg14/7feg17/eeffffffff7ffdffffffff7feffffffdg10/effffffdg164/bg25/efffffffffb",
  "g23/bfffffffeg77/eeg29/eeg23/eg10/effffffbg10/7g11/7g10/bg41/b5g35/dg29/7g35/3g310/eg3",
  "6/cg29/eg16/edg44/3ffffffff3bg25/3ff7ffffffff7ffffffffd3fffff3fffff7ffff5ff7g14/dfffff",
  "fbg145/7fff7g19/bg27/bg17/7f7fff7g17/bfffff7g13/bff7g26/bfbf3f3ffdbg17/3fbfff3ffff67g2",
  "9/7fffffff7ff7ffffffff7fffff3fffbg16/dffffffbg13/7ffffffffdffbfffbffffbbg29/bg22/7g32/",
  "bg191/7ff5ffffffff7ff7g26/7fff7g13/7fff7g22/57f7g27/7g16/3fffff23ffffeg11/eefffff2g17/",
  "2g11/7g35/efffffffffeg19/7fffefag15/bf3g29/3fffff2fffefag23/afffffff7g14/5fffff6fffffe",
  "g11/dg65/cg29/3ffbfffbfbfecg14/bfbfffbff3bg17/3fffff7ffff2bfffffffffeg19/3g46/effbfbfa",
  "g15/efafffffffbg13/efffffeg47/eg117/bg23/bg62/dg14/7g17/7fff7g17/ef7g45/6f7fff7g17/eg4",
  "87/7fefffffffff3g14/eg10/eeffffffff3fffff7fffff3feg51/"]

/-- Packed bitset 44 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask44 : Nat := sunMask% [
  "7g25/eg27/7ffdffffffff7feffffffdff7fffffffeffffffdg200/bg23/bg29/bg37/ebbg46/eefffffbg",
  "28/affffffag10/7g11/5g52/b5g35/dg29/7g116/bfffffffffbfffffeg31/bfffbfffffefbfffbg165/e",
  "g36/dg29/eg17/dg44/3ffffffff3bg25/3ff7bfffffff7ffffffffd3f7fff3g10/dff7g11/bffdffffffb",
  "g149/7g19/bg19/efffffffbg17/7f7feg19/bfffff7g16/7g30/3f7ff9bg17/3f7fff3ffff2g30/7fffff",
  "ff7ff7ffffffff3fffffbfbg18/5g20/7fffffffb5ff3ffffffffbg20/bfffffffbg48/7ffffffffbg23/7",
  "g170/5g11/7g23/7ffffff7g17/7g22/5g30/7g16/3fffff33ffffeg11/77fffff2g17/2g11/7g35/eg29/",
  "7g23/7g29/7fffffefffffeg23/ef7fffff7g14/5fffff6fffffeg11/5ff7g92/3ffffffbfffeeg14/bfff",
  "fffff3bg17/3fffff7ffff6bfffffffffeg19/3g49/bfffag15/efafffffffbfffffffffbfffffeg169/bg",
  "20/7ffbg44/5g17/dg614/7fefffffffff3ffffffffbfffffeg20/3ffbffffffff3fefffffffff7fffffff",
  "fbg32/"]

/-- Packed bitset 45 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask45 : Nat := sunMask% [
  "ffffffcfff4d9bff99ffffff56ef4c032f08122f28faafaf663f28022faf832f8fa27f6f233f2b232ffa13",
  "3f1b832f480faf18173f19ffffff1f3ff94f6ffe576f5e9bbf9b0fff1f13effe232f1a036f3affffff67ef",
  "7f833f9af32f1fc77f5f677f7ea32ffa072f1a476f5e1bbf1b232fbaffffff1f3f9fdffffdc66ffd93bff9",
  "8ffffc8aeffc822ff8ff6ff8faaff8ef2ff8933fff8a2fffc63fffef7ffec32ff8ffffff822fff82aff882",
  "2ff8ffffff9f3ff9ef6f6fe66f6eb33f3bffff6eafffaeafff2aa22f2afaafaae62f2aa6ffbaf32f3fa23f",
  "6faa3f2be76ffeb22f6aa2ff6af3af7ag12/bf7f3bffff6e467f4c57ff5dffff0c02ff8cf2ff08022fe8fa",
  "ffa8ffffff422f8af23f0fa23f0ff2bf2af33ff88aaf8c466f4cf2af18022f29ffffff1fff794fff6cceff",
  "ed17ff3d1fff3d32ff2f02bf2e22bf2efabfafeeffec02bfae82bf2fa2bf6ff3bfff83fffc82ff2c02bf6c",
  "02ff3c02bf2cffffff1fbfbffffffd7fff5d7fff5d3fff1d3fff1dffffffbfff39ffffb93fff3bffffffbf",
  "ff9fffff1f7fff7f3ffff9ffff1f7fff593fff193fff9bffffff3fff197f7f7f666f6f777f7f6fff6e77ff",
  "7f667f6e666f6efeefee666feeeeefeee66f6fe67f6f777f7f676ffe6f6f6e666f7effffffeeefeeffffff",
  "7f7f7f4f6ffcc66ffe333ff90ffffc02effc062ff88aaff8feafff362ffe133fff822fffce7fffb33ffb0f",
  "6ff8822ff802aff802aff8222ff8ffffff5f3ff94fff7c4eff5d1bff1d2fff3e0aff1c2eff3a0affb8fbff",
  "b9ffff180afffa8fff1f8eff1fffffff0bfff80aff188aff784fff19faff18ffffff3fff3bcfeffcdfffdd",
  "9fbf99afffbe8effff9eaff88fafb8fefffcaeaf98fffffffeafbf8ebfffaebfbaafbffa8eaf989eafd9ff",
  "ffff8eaf98ffffff9fbf995f7f7d5f7f5f133f199fff9d13ff1d577f5dfffffffbbfb9373f19133f9bffff",
  "ffdbbf9f333f7b133ff9133f19333f5913bffd1f3f19ffffff3f3ff96ffffe6fff6f33ff3f2fff6e22ff2e",
  "22ff2ef2ff2efaffae26ff2e22ffaeb2ff2fe2ff2f22ff2e23fffefaffee22ff6e22ff3e2fff2effffff3f",
  "ff3f5fff6c56ff4f13ff1d4fff4c06ff0c8aff8802ff28fbffaaf6ff08ffffff82ffff82ff0f22fffa03ff",
  "f803ff280fff4802ff1802ff08ffffff1fff194f6ffc566f4c13ff19ffff4c8eff8c023f0f022f29ffffff",
  "263f488abf8affffff8fff0f223f2a032ffa022f08ffffff13ff59feaf88g10/19ffffffeeefef333f3baf",
  "ffae3fff2e222f2e2a2f6afaafaa26ff2a626faae22f2fa2ff3f3b3f3b23affaaaafaa333f7b22af3ff26f",
  "2affffff3fbffb6f6f7fceefdd577f5d0fff1f02effdffffff033f39fbafb9262f19022fdf8aaf9f823f1f",
  "223f3b0f2ff9022ff90e2f7f02af19g12/1fbf19ef6f7ff66f5cf77f5dffffdce6ef5cee6f5cfffffffeef",
  "fce66f5ce66ffee66f5fe67f5ff6fffee76ffce66f5ce66f5de6ef7ce66ffcffffffff7f7fffffff4f6f6c",
  "dffffd4fff6ccfef6c4f6f7cffefedffefec6fff6cffffffcf6f6fcfff6f6f7f6f4feffc4f6f6fcf6f6cff",
  "ffff5f7f7dffffff5f7f7d4f6f7c466f4g11/1d46ff4c022f08fffffffaafa8262f4c8aaf8f822f0fa23f2",
  "f223f2a032ff8432f88422f480faf1f132f28ffffff1fff19df7f7fd77f5fd7ff5fdfff5fdfffdfd77f5fd",
  "77g11/7f5fffffffd77fdfd77f5ff77f7fd77fffd77f5fd77f5fd7ff5ff77f5fffffffff7f7fffffff466f",
  "4cff3f198fff8c17ff1d262f28062f28ffbfb9aeaf888eaf8fffffff863f0f263f2a076ff8173f198e2f48",
  "ffffff062ff9g12/cf6f6ec66ffe9b3f1bcfff4e8aeffef22f0ac66f6effffaea63faa8a2ffaf22f2f823f",
  "0fa23f7aa32fff822f0a822f4af2af5a933ffbffffffbfff7bffffff4e7f4c5b3f19ffffff5aef4c4f2f08",
  "4e2fb8faffa86e2f2a5f2ffaca6f0fcabfaf6f3f2a4b2ff86a2f2b6a2f6afaaf184a6f08ffffff5f3f59ff",
  "6f7d577f5d1b3ff94fff1d12ff1d022f19fffffffaafb9262ff9ffffff822f1fa2ff3f223f3b432fff0e2f",
  "19f2af5902af19422f19ffffff1f3f99cfffecc66fcc133f19ffff8e82ef8d476f6c133f3dffffff377f19",
  "062f9f8a2f0f867f0faabfaa033ff8022ff8ffffff4eef5c422f08ffffffff7f5d4f7f6ceeefcf577f5d6f",
  "ff4cceefccf66f4f46efecfffffd666f4c46ffcee66f6fc67f4f667ffe477ffc476f4c4e6f4c46ef5c666f",
  "6effffffdf7f5d4fff6d57ff5fd3ff190fff0c46ff6c46ff4c02ff68faffa826ff0802ff8a92ff0fc2ff0f",
  "62ff2a33fffaf2ff0802ff4f0afff81bff19ffffff3fff3b6f6f6f666f4f333f1fffffff22ef2fffffff22",
  "af2fffafafa66f0f222f8fe22f0fa23f8f223f2f232fff23ff0feeefcf2faf1f666f4fffffffbfbf9f4fff",
  "6c47ff4cffffff0fff1c02fffc46ff5f02ff28fbffa826ff0812ff8a87ffff83ff0f32ff2a0bfff8f2ff09",
  "02ff488aff9807ff08g10/19"]

/-- Packed bitset 46 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask46 : Nat := sunMask% [
  "ffffff4fff4c9bff99ffffff46ef4c022f08022f28faafaf262f08022f8f822f0fa23f2f223f2b232ffa13",
  "3f19022f480faf18133f19ffffff1f3ff94f6f7e476f5e9bbf9b0fff1f03effe032f1a032f3affffff676f",
  "7f032f9af32f1fc77f5f677f7e232ffa032f1a476f5e13bf1b232f3affffff1f3f1fdffffdc66ffc933ff9",
  "8ffffc8aeffc822ff8ff2ff8faaff8af2ff8933fff822fff823fffef7ffe832ff8ffffff822fff82aff882",
  "2ff8ffffff9f3ff9ef6f6ee66f6eb33f3bffff2eafffaeafff2aa22f2afaafaaa62f2aa2ffaaf22f2fa23f",
  "2fa23f2be76ffea22f2aa2ff6af2af3ag12/bf3f3bffff6c466f4c57ff5dffff0c02ff0cf2ff08022f28fa",
  "ffa8ffffff022f8af22f0f823f0ff23f2af32ff88aaf88466f4cf2af18022f09ffffff1fff194fff6cceff",
  "ed13ff3d1fff3d22ff2f02bf2c02bf2cfabfafeeffec02bfae82bf2fa2bf2ff3bfff03fffc02ff2c02bf6c",
  "02ff3c02bf2cffffff1fbf3ffffffd7fff5d7fff5d3fff1d3fff1dffffff3fff39ffffb93fff3bffffffbf",
  "ff1fbfff1f7fff7f3ffff9ffff1f3fff593fff193fff19ffffff3fff197f7f7f666f6f777f7f6fff6e77ff",
  "7f666f6e666f6efeefee666f6eeeefeee66f6fe67f6f777f7f676ffe6f6f6e666f6effffffeeefeeffffff",
  "7f7f7f4f6ffc466ffc133ff90ffffc02effc022ff88aaff8faafff262ff8133fff822fffc67fff333ffb0f",
  "2ff8022ff8022ff802aff8022ff8ffffff1f3ff94fff7c4eff5d1bff192fff3e0aff1c2aff3a0aff38fbff",
  "b9feff180afffa8fff1f8aff1fffffff0bfff80aff180aff580fff19faff18ffffff3fff3bcfeffcdfffdd",
  "9fbf99afffbe8effff8eaff88fafb8fefffcaeaf98fffffffeaf9f8ebfffaebfbaafaffa8eaf988eafd9ff",
  "ffff8eaf98ffffff9fbf995f7f7d577f5f133f199fff9d13ff1d577f5dfffffffbbfb9373f19133f9bffff",
  "ff9bbf9f333f3b133ff9133f19133f5913bff91f3f19ffffff1f3ff96ffffe6fff6f33ff3f2fff2e22ff2e",
  "22ff2ef2ff2efaffae26ff2e22ffaea2ff2fa2ff2f22ff2e23fffefaffae22ff6e22ff3e2fff2effffff3f",
  "ff3f4fff6c46ff4f13ff194fff4c02ff0c8aff8802ff28faffaaf6ff08ffffff82ffff82ff0f22fffa03ff",
  "f802ff080fff4802ff1802ff08ffffff1fff194f6ffc466f4c13ff19ffff0c8aff8c022f0f022f29ffffff",
  "262f088aaf8affffff8fff0f223f2a032ff8022f08ffffff13ff19faaf88g10/19ffffffeeefef333f3baf",
  "ffae2fff2e222f2a222f2afaafaa26ff2a222faaa22f2fa2ff2f333f3b232ffaaaafaa333f7b22af3ff22f",
  "2affffff3f3ffb6f6f7fceefdd577f5d0fff1f02effdffffff022f39faafb9262f19022f9b8aaf9f823f1f",
  "223f3b0f2ff9022ff9022f5f02af19g12/1f3f19ef6f7fe66f5cf77f5dffff5ce6ef5ce66f5cfffffffeef",
  "fce66f5ce66ffee66f5fe67f5fe67ffee76ffce66f5ce66f5de6ef5ce66ffcffffffff7f7fffffff4f6f6c",
  "dffffd4fff6c4fef6c4f6f6cffefedffefec6fff6cffffffcf6f6fcfff6f6f7f6f4f6ffc4f6f6f4f6f6cff",
  "ffff5f7f7dffffff5f7f7d4f6f6c466f4g11/1d46ff4c022f08fffffffaafa8262f088aaf8f822f0fa23f2",
  "f223f2a032ff8022f08022f480faf1f022f08ffffff1fff19df7f7fd77f5fd7ff5fdfff5fdfffdfd77f5fd",
  "77g10/77f5fffffffd77f5fd77f5ff77f7fd77fffd77f5fd77f5fd7ff5ff77f5fffffffff7f7fffffff466",
  "f4cff3f198fff8c17ff1d062f08062f28ffbfb9aeaf888eaf8fffffff863f0f263f2a072ff8173f19062f4",
  "8ffffff062ff9g12/cf6f6ec66ffe933f1b8fff0e8aeffef22f0ac66f6effffaaa62f0a822ffaf22f0f823",
  "f0fa23f2a832fff822f0a822f4af2af1a933ffbffffff9fff1bffffff4e6f4c5b3f19ffffff4aef0c4f2f0",
  "84a2f28faffa86e2f2a4f2ffaca2f0fcabf8f6f3f2a4b2ff86a2f2b6a2f6afaaf184a2f08ffffff5f3f19f",
  "f6f7d577f5d133ff90fff1d02ff1d022f19fffffffaafb9262ff9ffffff822f1fa2ff3f223f3b032fff022",
  "f19f22f5902af19022f19ffffff1f3f194fff6c466f4c133f19ffff0c02ef0d466f4c133f39ffffff373f1",
  "9022f8f822f0f823f0faabfaa032ff8022ff8ffffff46ef5c022f08ffffffff7f5d4f6f6cceefcf577f5d4",
  "fff4cceefccf66f4f466f6cfffffd666f4c46ffcee66f6fc67f4f667ffe476ffc466f4c466f4c46ef5c666",
  "f6effffff5f7f5d4fff6c57ff5f13ff190fff0c46ff4c46ff4c02ff28faffa826ff0802ff8a82ff0f82ff0",
  "f22ff2a23fffaf2ff0802ff4f02fff813ff19ffffff3fff3b6f6f6f666f4f333f1fffffff22ef2fffffff2",
  "22f2fffafaf262f0f222f8fa22f0fa23f0f223f2f232fff22ff0feeefcf2faf1f666f4fffffffbfbf9f4ff",
  "f6c46ff4cffffff0fff0c02fffc46ff4f02ff28faffa826ff0802ff8a82ffff82ff0f22ff2a03fff8f2ff0",
  "902ff488aff9802ff08g10/19"]

/-- Packed bitset 47 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask47 : Nat := sunMask% [
  "g10/eg17/eff7ffff76g17/6ffeff7ffeg13/77ffff77g10/7g23/7g10/ebbfffb3fffff7ffffefbffff37",
  "fffbg30/77fffeb3fffe77g10/bbfffbf7g10/3g12/6ffffbbfffbg13/3fffffffffbfefffffffffbb7g21",
  "/ef3fffag13/efffebffffeffffffbffffbg11/eg16/eeg17/eg18/bfffffbfffeffffffefffffeg24/bg1",
  "1/76ffff7g11/7ffffff3ffffbffffffbg10/76fffff2ffffbafffff6fffff7g17/3ffffb2g10/3fffffff",
  "ffeefeg50/eefffffffafffffbfffffbffffffffeeg13/affeeg139/effeg11/eg14/6fffffeg17/6ffeff",
  "ffffff7fffff7fffeg168/3fffff3g17/beg16/3eg10/bg11/3fffff7g11/7ffffffeg10/3g10/eg37/eff",
  "feg13/efffffeg15/efefffeg54/7ffffff7g11/bfffffffffb77fffbfffffffbfffff3fffb73fffb77g10",
  "/73g16/7ffffbg12/bbffffbg12/3fffffefffffag10/b6ffffb2g10/bbffffb3g16/b2g29/7ffeg11/eff",
  "fffeffffffff6fffbfbfffbfffffbfffffff2fffffafffffbfffbf7ffffffffeffffffff2fffbf7ffeg12/",
  "b7ffffff6ffefbbffffffffeffffffff3ffffbg29/bfffff72ffefbbffff7effefffffff33fffffeffeg25",
  "/3ffffbbg34/bg12/bfffff3fffffbg17/7g17/3ffffbg12/7fffff3fffff7g11/3ffffbfbfffbfffffb7e",
  "g10/baffff3bfffbg18/7eg16/3ffffbfffffff7fffeg17/eg13/efffeg11/eg19/7fffeg13/efffef6fff",
  "eg22/eg11/eg24/eg28/efffffff7fffeg25/7g162/7g23/7g11/7fffff7fffff7g159/ef6fffebbfffbg1",
  "1/efbg15/effffffbefffaf2fffffaffffbffffag19/2fffbbbg10/bg12/effee7bfffbg10/effffffffef",
  "ffbfffffefffffb7ffffbfffffffafffffffffafbfffa7eg11/afffafeffeeg11/bffffff77ffff3bg46/b",
  "7g10/bafffb73ffff7g11/32fffbf2g10/bg82/bfffffafffffeg11/eg23/eg12/7g17/7g17/7g28/e7g16",
  "/eg262/eeffffeeffffff3fffff7g28/b3ffffabg11/3ffffabffffag12/bffffeffffeeg11/b"]

/-- Packed bitset 48 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask48 : Nat := sunMask% [
  "g37/7g47/7g209/7g45/efffffeg23/eg54/bg22/eg36/77ffff7g11/7g18/bg22/bg36/3g20/eeg52/eef",
  "ffffffbg20/eeg172/eg14/7g214/3fffff3g35/3g11/bg11/3fffff7g11/7g28/eg41/eg115/bffffffff",
  "fbf7fffbfffffffbg17/7g11/3g34/bg41/b7g40/b3g29/7g14/eg14/7fffbfbfffbfffffbg13/bg29/3ff",
  "fbf7ffeg20/7ffefbg53/bg11/bfffff7fffefffffff33ffffffffeg25/3ffffbg35/bg12/bg11/bg17/7g",
  "35/7fffff3fffff7g11/7g16/b7g41/7g30/7fffeg35/eg53/ef7g26/eg11/eg65/eg188/7g209/7fffebf",
  "fffbg11/eg17/eg11/afffffffbg29/3fffbg28/ee7ffffbg23/bfffffefffffb7ffffbfffffffbg16/7g1",
  "2/bfffeffffeeg18/77ffff3g71/7g11/33g111/eg11/eg36/7g17/7g17/7g29/7g279/eefffffeffffff3",
  "fffff7g29/3ffffag18/bg17/bffffeffffeeg12/"]

/-- Packed bitset 49 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask49 : Nat := sunMask% [
  "g28/effffffff7g20/eg20/7g237/eg23/efffffeg23/eg16/eeg17/eg18/bfffffbfffeg49/77ffff7g11",
  "/7g11/bffffffbg17/7ffffbffffff7g29/3g20/eeg52/eefffffffbfffffbfffffbg170/eg11/eg14/7g2",
  "3/7g190/3fffff3g17/bg17/3g11/bg11/3g17/7g28/eg41/eg115/bfffffffffbf7fffbfffffffbfffff3",
  "fffbf3g17/3g34/bg30/bg10/b7g22/b7g16/b3g29/7ffeg11/efffffeffffffff7fffbfbfffbfffffbg13",
  "/bfffffffffbf7g17/3fffbf7ffeg23/efbfffffffffeg43/bfffff77ffefbbg16/33ffffffffeg25/3fff",
  "ffbg34/bg12/bfffff3fffffbg17/7g35/7fffff3fffff7g11/3ffffbg11/b7g11/bbg28/7g30/7g21/eg1",
  "7/eg11/eg19/7g21/ef7fffeg22/eg65/eg200/7g41/7g167/7ffffbg16/eg17/effffffbffffaf7g10/bf",
  "fffag19/7fffbg29/e7g28/bfffffefffffb7ffffbfffffffbfffffffffafbg17/bfffafffffeg18/77fff",
  "f3g65/73g16/33g99/bg23/eg36/7g17/7g17/7g309/eeffffeeffffff3fffff7g29/3ffffag12/3ffffab",
  "g17/bffffeffffeeg12/"]

/-- Packed bitset 50 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask50 : Nat := sunMask% [
  "g37/7g23/7g70/bffffbbg59/bg142/efffffeg78/bg65/7g30/bg10/7ffffff7ffffbg30/7fffff3g119/",
  "bffeeg154/eg14/7g23/7ffeg187/3fffff3g35/3g11/bg11/3g17/7g28/eg41/eg115/bfffffffffbf7ff",
  "fbfffffffbg29/3g34/bg41/b7g86/eg14/7fffffbg17/7fffffbg29/3fffff7ffeg13/7g11/bfffffffff",
  "eg43/bg11/bg17/33ffffffffeg25/3g40/bg12/bg11/bg17/7g190/eg53/ef7fffeg34/eg24/eg444/bff",
  "ffbg29/eg49/7fffbg59/bfffffefffffb7ffffbfffffffbg29/bfffefffffeg24/3g83/33fffbg143/eg1",
  "2/7g17/7g341/3g35/3g23/bg17/bffffeffffeeg12/"]

/-- Packed bitset 51 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask51 : Nat := sunMask% [
  "g37/6g17/7g141/ebffffeg30/bg58/bg23/efffffeg17/ebffffeffffffbffffbg47/eg18/bfffffbfffe",
  "ffffffeg72/bg17/7g11/bg35/bg11/3g72/ag35/afffeg154/eg14/6fffffeg17/7ffeg18/eg174/3g17/",
  "bg17/3eg10/bg11/bg17/7ffffffeg21/eg37/efffeg19/eg15/eg67/7g11/bfffffffffbf7fffbg13/bff",
  "fbg19/7g21/bg18/bg12/3fffffefffffag10/b6ffffb2g10/bbg68/eg14/6fffffbg17/2fffffafffffbg",
  "23/2fffff7ffeg13/7g21/effffffff3ffffbg29/bfffff7affeg19/33fffffeffeg31/bg34/bg12/bffff",
  "fbfffffbg17/7g17/3ffffbg167/eg53/ef7fffeg88/eg37/7g412/effffffbffffaf7g35/6fffbbg54/ef",
  "ffbfffffefffffb7ffffbfffffffafffffffffafffffag13/afffafefffeg11/bg60/b7g34/32fffbf2g10",
  "/bg88/eg17/eg36/7g17/7g17/7g28/eg17/eg262/eeg12/3g35/3g17/3ffffebffffeg12/bffffeffffee",
  "g12/"]

/-- Packed bitset 52 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask52 : Nat := sunMask% [
  "g10/eg13/76ef6fb3ff6ff6effffbbfff7fbf6f37bfffbfbfefbaffff33bfffb7g11/3afff3faf7g13/bfb",
  "fffff6fffff6f7eg10/7fb7effebbaffaff6f7fffffffffef7ffffffff33f7fff7ffff77ffeb3fffefffff",
  "fff6fffbbbf7bf7g10/bf3g10/76fffffffffbffffeffffffb3fffaff6ffbffefffff2ffab73fffff3ffff",
  "fbfffff7ffef3fffafffffff32fffb7affab36ffeffffffbf3ffbfffffffeefeeg12/bfffeebffffffeffe",
  "ffafffeffefeefffffffbffffbaffefbaffeffffffefffffffeffeffbg27/e7f7ffeg11/e3ffffefffffa3",
  "f2ffbfffffbffffff7f3ffbff7fffbf3fffffbffafffffeffffffff6fffffbfff3f6fffffffff3ffffffff",
  "f7g20/3ff7fffffffffbffffbg12/bffff3bffffbbf7ffffffff3g11/bg11/3ff7fffffffffbg130/eefef",
  "ffffff7fff6effff7fff7f7e766f6ffeefef7fffeefffffff77f6ffe7f6f777ffff7fffefffffff66g10/e",
  "efeeffffff7fff7g139/3fff7e3eff7effffffbefffbg12/3ffffbffffffbfff7fffffffbffffafffffffe",
  "ffff7fff7bfeff7effffff3fff7bffeffeg12/bffffefeffffbeaffabfaffbfefffebfaffafffffffebfff",
  "febfffbfbffbfffffafffffffeag10/eeffeffffffbfbfffffffff7f7f7g13/73ff7ff77f7ffffffffbbff",
  "b3f3ffb773ffbg12/333ffbf7g11/b3fffb7bg15/3f3ffbffffff7fff7fffffff3ffffef2ff7eb2ff7efef",
  "ffffafffebfff7f37ffffb2ffffffff7fbafffebg12/6ffffb2ff7e3ffffeg16/6ef6ff6g11/eef6ff6eff",
  "fffff6ff6bfbffeaffff6afffffff2fffffaff6ffbfffaf7fffag10/eff2ff7af7ffeg11/7f7feffeg16/6",
  "ebeffeeb23f6fbfafebffffff3f3f6affbffbffffffbfff6f723feab3fffeg12/33ff7bfeefeeg10/7bg18",
  "/bfffff3fff7fb3ff7fff3f7fffbffbfffffbg12/bbff7f3f3ffbbbg11/33fff77ff7ff37f7fffffff3fbf",
  "fb7fef7ffeefffffffff3fffff32efffffffffb7bf7bfbaffb3fef7b37bffffaffffbabf7fffffffbffffb",
  "ffffffffefff3aaf7bg12/7ffffbfffffff7ff7g14/7ff7effff7eg11/effff7ef7fffff7ffffffff7ffff",
  "ffff7fffefffffff7fffff7fffef7fffeg10/7fffffff7fff6eg11/effef6fff6ffeffffeg21/7f6fffff6",
  "f7f7feg15/6g21/7f7f7g128/77f7g11/7fffffffff7f7ff77g11/7g10/77g10/7fffff7g17/7ff7g15/7f",
  "7fffffff7f7f7fffffffbfffeeffffffff3f6a3f2f6bffbffbbfafeag12/bf7f6f3fffeabffffaffffffff",
  "afefffffff3f7g17/6ffff6g14/6ebfefffff2f6affef6fffffffbf3feabf3ffbf73f7ffebfefb63ffag13",
  "/6ffeff6bf7ab77fffffffffbg12/efffeg13/afffefffffafefffbfafffa7ffffafffffbfbfffffaffff7",
  "ffffafbfffafffffffefffffafffafffffeffffff7ffffbffefff77g16/32ffffbag16/3feffbffffffb6b",
  "fffbag11/7g11/6afff32affb72efffffffffbffffbg127/eefffffffff7ffffefeefffffffff76effffff",
  "fff7fff7e77fffff67f7fffffff777ffffffffefffffffe6fffffff7eg14/7f7g245/ee77ff6effffff3ff",
  "f7f3ffffef6g11/bffea3fff6e3ffffbf7fffffbffef36ffebbbfffafffffffeffefbafffa77ffeeg10/7f"]

/-- Packed bitset 53 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask53 : Nat := sunMask% [
  "g26/efefffffeg38/7fffff7g18/eg29/6g17/efffffeg17/eg11/7fffff7ffff77ffff7g47/76ffffffff",
  "fbg12/bfffbffffffffefffff6fffb7bfffff7g11/7ffef3fffag23/effffffbffffbg11/eg16/eeg17/eg",
  "18/bfffefbfffeg48/e7ffffeg12/7ffffefffffbg11/bffffff7f3ffbffffffbf3ffffffffafffffeg30/",
  "3g48/bg12/bg10/bbg10/bg36/bg130/eefeg11/eg20/eeg16/77ffffe7feff77g183/3g35/3g11/bg11/b",
  "g17/7ffffffeg10/3g48/efffeffaffbfffffffefffffeffffbfbffbfffffag30/bfbfffffffff7g17/7g1",
  "8/bbfffffbffb77bffbg13/3bffbf7g16/b7bg15/3fbffbffffff7g11/bg12/ag11/ag10/37fffff6g16/b",
  "g17/b2g26/eff6ffeg11/efffffeg14/bfffbfffffbfffffff6fffffaffeffffffbf7g17/2fffbf7ffeg35",
  "/efffffeffaffeg31/bfffef76bfefb3g16/33fffffeffeg31/bg34/bg12/bfffff3fbfffbg17/7g17/7g2",
  "3/3fffff7feg16/bbffbffeffb7ffffffeffffbabg27/7eg21/bg29/eg17/eg31/7fffeg13/7fffef7fffe",
  "g18/7fffeg15/efffffeg37/efffffeg37/7g186/7g11/7fffff7g46/7g15/eg11/eg35/ef7fffeefffffe",
  "g43/6g18/efffffefeg15/7g10/77ffffeffeffefffeg19/6g29/efffeg23/bg11/efffffbfffffbffffff",
  "fafffffffffafbfffag13/afffafffffeffffff7ffffbffffff77g16/7g25/eg10/6g17/7g16/32affff2g",
  "10/bg133/efffffffff7g35/7fffffff7fffffffff7f7ffffffffeg280/eeffffeeffffff3fffff7g29/3f",
  "fffbg10/ef3ffffbfffffag12/bffffeffffeeg12/"]

/-- Packed bitset 54 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask54 : Nat := sunMask% [
  "g34/eg15/bfefbfbg10/effffbfbfffbg13/afffbfag15/bg13/6g16/7ffffffeg17/eg41/6g10/7g23/77",
  "fffffffffbg12/bfffbffffffffefffff6fffb73g22/bg12/6fffffffffb3g12/bffbg43/afffeg19/affe",
  "fbbffeg48/eff7ffeg23/bg11/bg20/3fffffbffffffffeffffffff6g52/3g17/bg12/bffff7fffffbbg10",
  "/bg36/bg141/7g24/effff7fffeffffffff7fffffe7fef7g19/6g10/effefffffff7g143/3fffff7g29/3g",
  "23/bg17/7g17/3g23/bg12/eaffbg11/ebfag16/effffffbffffffffag42/7f7g15/7g19/bfff3f3fff773",
  "ffbg12/3fbg17/7fffb7bg15/3ffffbffffff7g11/bffffff3fffffag11/afffebfffff37g22/bg17/b3ff",
  "fe3g21/eef7g14/eff7g17/bffeaffffeffffffff7fffffbffeg12/ag13/3fffaf7ffeg37/bffffffbg16/",
  "3fffffffbfffffffffbfffff7bbg21/33g160/7fffff77g22/7ffffff7fffffefffffeg28/7g30/7g17/7g",
  "21/eg13/7g21/eg13/7fffef7g22/7ffffeg20/eg39/7fffeg15/6g21/7g132/77g41/7g75/7g11/bfffef",
  "ffffffffbfebffffffffbffbbfbfeg13/bf7fef3fffefbffffaffffffffefffffffff7g24/7g14/effffff",
  "fffefeg26/7fffffeffeg26/7fffef7g23/efffeg13/bfffffffffbfffffffafffbg19/ag11/bfffag13/b",
  "fffag24/77g16/33fffffbg16/7g12/7g30/efff33bffffbg10/bg180/7fffff6g21/eg281/e77fffeffff",
  "ff3fffff3ffffffeg16/3fffff3ffffbf7fffffbffff3ffffffbg16/bbfffa77g16/"]

/-- Packed bitset 55 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask55 : Nat := sunMask% [
  "g10/eg20/7fffff6g14/7ff7ffffffffeg14/7g50/7eg10/7g17/7g23/7g12/efffffeg90/bg22/efffffe",
  "g17/ebg11/bg52/eg24/bfffeffffffeg41/e7g29/3ffffbfffffbffffff7ffffbffffffbg10/efffffeg1",
  "8/3g11/3g66/bg41/bg143/effefffffff7fff7g13/76fffffeg17/7ff6fffffeffffffff7fffeg30/7fff",
  "7g139/3g17/bg17/3g15/7g25/7fffffffff7g18/eg37/efffeg24/bg10/ag67/7g11/bg10/77fffbg13/b",
  "fffbf7g17/7g16/7g23/bg12/2fffffefffffaffffffff7fb7ffffb2ffffffff7fbag56/6g11/eg14/eff6",
  "bfbfffbffff7ffffffffaffffffff6ffbfffbg19/afffbffffeg11/7f7g21/6ffffffff2ffefbfffeg11/7",
  "g13/bfff6f7affeg19/33fffffeffeg11/7g19/bg53/bg41/bfffff7fff7g13/3g17/bfff7bfbfffbffff7",
  "f7ffffffbffffffff7g43/7g15/7g36/eg22/7ffffffff7fffeg13/7fffef7g14/7g12/eg52/eg11/eg37/",
  "7fff7g131/7g11/7g95/7fffffff7fff7fffffffbfffeg11/ef3fff7g25/bfff6f3fffeefffffeg18/3g24",
  "/6g26/efffff7g13/bffffbf7ff7fffffefbefffag19/6fffbbg24/efffeg25/efffbfbfffag11/bfbg15/",
  "afbfffag13/afffag24/77g52/b6g17/7g16/32fffb72g10/bg143/7g17/7g15/7g19/7g10/eg17/eg16/7",
  "g245/eefffffeffffff3fff7g20/bffffffff7f3ffffff7ffffffffef3eg22/bafffe77g14/7f"]

/-- Packed bitset 56 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask56 : Nat := sunMask% [
  "g31/3ffeff6fffffbg10/37ffffbg11/3bg17/3efffbfeg15/bfffffff6fffff6f7eg20/eg17/ef7ffffff",
  "ff7ff7g12/efffffeffffffff6g10/7g12/7g10/76fffffffffbg12/3g12/efffff6fffb77g20/efbg11/7",
  "6fffffeffebbg10/bf7g40/effeffafffeffeg21/baffeffffffeg44/7g27/7g10/bg11/bffffffff7ffff",
  "ffffbg14/efffffffffbg11/3g66/7g29/bg11/3g143/eg10/7g13/7f7f76ff6ffeffeg14/7ff7fff7f6g1",
  "2/efffffff76g165/3g35/3g15/7g25/7fffffffff7fffffff3fffffffeg15/bg12/eeg10/efffeffeg32/",
  "ag42/7f7f7g20/77f7ffffffffbfffbff7fff777ffbg12/3bfffbg13/b7fffb7g16/7g15/7g20/2ff7ffff",
  "ffffafffeffff7ff7fffff6ffffffff7ffafffeg46/6effff6g11/eg14/effeffbffeaffff7ffffffffeff",
  "ffffff6ffbfffbfffffeg13/afffaffffeg11/7f7g30/3ff7g17/7g17/7f7bfffbg18/33fffbg16/7g19/b",
  "g53/bg47/7fff7g13/7g21/7g13/7g15/7g43/7g12/7ff7g23/7g12/eg22/7g12/efffffff7fffff7fffef",
  "7g14/7g12/eg20/6g31/7g11/eg15/6g21/7f7f7g129/7f7g21/7f7g15/7g65/7f7fffffff7f7f7fffffff",
  "bfffefffffffff7f6f7fff7ffffffbffeg17/7f6f3fffeafffffaffffffffefffffffff7g24/7g14/effff",
  "fffff6f6fffff7g15/7ffff7ffffffffeffefffeg13/7fffff6fffef7g27/eg25/efffffafffbg29/afbff",
  "fag13/afffag20/efff77g23/bg28/b7g29/7efff33ffff73g10/bg143/7g17/7g15/7g19/7g10/effffff",
  "ff7g23/7f7g246/e77fffeffffff3g12/6g15/affffff3ffffbf7g11/efffbfbg16/bafffa77g16/"]

/-- Packed bitset 57 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask57 : Nat := sunMask% [
  "g138/9fff5g11/dfffff7bg10/7g11/5fdg10/efffffeg18/bg11/9g10/dg35/dg12/bg22/efffffcg18/9",
  "g11/bffff9g40/7ffaffffffff7ffefffffbff7fffffffbaffeffffffeg34/7ffffffeg41/8ffffff7ffff",
  "affffffbg10/efffffcg17/99g11/1ffff9g18/9g17/bbg22/bbffffbeg34/bag154/7fff6g13/76fffffe",
  "fffff6g11/6ff6g18/eg30/7fff7g42/bg41/9g17/dg17/9g18/3g17/9bfff9g10/7f3efffa9fffff9g16/",
  "8g12/5ffff9faff7g13/dffffeg37/efffcfeg16/defffffffffefffffeg30/dfffddfffffdg16/dffffff",
  "ff7ffdffffffffbfff9f7ffdf77fffbfffffffbfffffbfffbfffffbg13/7fffdg12/7ffff9g18/bfff6fff",
  "fffff3fffff6ff6ffefffef7ff7fb7ffeeb2ff6fffffffbbg32/eg35/cg11/dff6ff6ffbfffff6ff5fffff",
  "fff2fffffafffffag23/3fffff2ff4g11/5f7g21/4ffffffff3ffdfbg12/7ff5g13/bfffff3bg22/33ffff",
  "feffcg11/5g19/bg17/3ffffbg17/bffffffbfffffbg10/bg12/7fffffffff7fffffff3ffffbg124/7g17/",
  "dg11/dg12/cg16/7g36/df7g14/7g23/7g24/eg16/6g11/eg37/7fff7g121/dg17/dfff5g37/dfffdg31/d",
  "fffffffffdg11/7g152/7ffffffff7ffffffef7g16/beg29/7fffbbg15/7bg41/9fbfff9ffffff7ffffbdb",
  "fffffbg15/9g13/bfff9dg16/bg18/7fff5g26/7g10/b3ffffbbg28/33fffbf3ff7fffffffbfffffffffed",
  "g16/cg13/dffffdg10/dfffffffdeffcffefffffeffeefffffcg12/dffffddeffcg11/dd5g17/7g17/7g10",
  "/dffff7g13/dfffff7g10/cg12/dffffdg12/dfff7d7ffffdg25/7fffffafff9fafff8f6fffffffffef6ff",
  "fffaffff7ffffbfffffbg13/bfffdfbg15/bg124/eeg12/3fff5g26/7ff7f37ffffb7g10/3efffeg18/bff",
  "ffff7ff6g11/7f"]

/-- Packed bitset 58 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask58 : Nat := sunMask% [
  "g138/bg95/bg88/eg18/bg11/bffffbg52/7g11/7g18/eg34/7g55/7g11/bg35/bg11/3g72/eg35/ag158/",
  "6g41/6g18/eg34/7g139/3g35/3eg10/bg29/7ffffffeff7g56/eg131/7g41/7g40/bfff7g20/effffffff",
  "7fb7fffffag80/eg14/7ff7ffbffffffff7ffffffff2fffffag29/3fffff6ffeg11/7f7g21/6g29/7g13/b",
  "g29/33fffffeffeg11/7g37/7ffffbg24/bg29/7g17/3ffffbg167/eg55/7g14/7g115/7g147/7g95/7g16",
  "1/7ffffffeg53/bbg71/7ffffbfffffffbg29/bg21/bg18/7g41/bg35/33fffbf3g10/bg143/7g17/7g15/",
  "7g30/eg34/7g259/3fff7g29/7f3fffffbg35/bfffffffffeg11/7f"]

/-- Packed bitset 59 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask59 : Nat := sunMask% [
  "g142/7g17/7g11/7g11/7g12/efffffeg113/efffffeg18/bg11/bffffbg76/effffffeg41/eg41/bfffff",
  "f7ffffaffffffbg10/efffffeg18/bg11/3g23/bg17/bg23/bbffffbeg35/ag154/7fff7g13/76fffffeg1",
  "7/7ff6g18/eg30/7fff7g139/3g17/bffffbg10/7f3efffag23/ag12/7ffffbfeff7g18/eg37/efffeg19/",
  "eg15/eg67/7g11/bg10/77fffbg13/bfffbg19/7g16/7ffffbg18/bfff7ffffffff3fffffefffffefffeff",
  "ff7fb7fffeb2ff7fffffffbbg68/eg14/eff6ffbffffffff7ffffffffafffffafffffbg23/bfffffeffeg1",
  "1/7f7g21/6ffffffff3ffffbg15/7g13/bfffff3bg22/33fffffeffeg11/7g19/bg40/bg12/bg23/7fffff",
  "ffff7fffffffbffffbg167/eg55/7g14/7g23/7g41/6g11/eg37/7fff7g143/7g95/7g152/7ffffffff7ff",
  "ffffeg19/eg29/7fffbbg58/bfbfffbffffff7ffffbfffffffbg15/bg13/bfffbg17/bg60/b7g34/33fffb",
  "f3g10/bg143/7g17/7g15/7g30/eg34/7f7g30/7fffffefffbfag15/ef6fffffaffff7ffffbfffffbg13/b",
  "g160/3fff7g29/7f3g22/eg18/bg21/7f"]

/-- Packed bitset 60 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask60 : Nat := sunMask% [
  "g142/dg11/dffffffbg22/dg138/eg18/bg100/eg138/dg11/dg66/bg41/ag158/7g41/6g18/eg174/3g18",
  "/bfffbg12/3efffa9g42/bff7g60/dfeg68/ddfffffdg25/7g17/7fffff7g41/7fffdg17/dg18/bfff6fff",
  "fffff3fffff7ffeffffffef7ffffb7ffeeb2ff6g41/eg35/cg11/dfffff6ffbfffff6ffdffffffff2g35/7",
  "fffff2ff4g11/5g23/4ffffffff3ffdg14/7ffdg43/33fffffeffcg11/5g60/bg23/bg12/7fffffffff7g1",
  "67/dg12/dg53/df7g14/7g263/5g83/dg11/7g152/7g15/eg53/bbg60/bfff9g11/bdg36/bffffdg35/7g3",
  "0/7g10/bbg34/33fffbf3g183/dg35/cg17/dg12/dfff7dfffffdg25/7fffffbfffbfffffff6fffffffffe",
  "f6g21/bg17/dg156/3fff7g31/3g41/bg23/"]

/-- Packed bitset 61 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask61 : Nat := sunMask% [
  "g142/5g11/dg17/7g11/5g12/eg119/eg24/bg93/eg90/dg54/dg11/dffffdg18/dg17/bg23/bbg200/7g1",
  "3/76g11/eg11/7ff6g96/bg41/dg17/dg17/dg18/3g17/bg15/7f3efffedg35/7ffffdffff7g62/eg68/dd",
  "g31/7ffdg12/dffffff77g41/7fffdg12/7ffffdg18/bfff6ffffffff3fffff6ff6ffffffeffff7fb7ffee",
  "b2ff6fffffffbbg32/eg35/cg17/6ffbfffffeff5ffffffffag11/bg29/bff5g11/5f7g21/4ffffffff3ff",
  "dfbg15/5g19/bbg22/33fffffeffcg11/5g60/bg12/bg10/bg12/7fffffffff7g155/dg11/dg12/cg53/df",
  "7g14/7g263/5g83/dg11/7g168/eg53/bbg60/bfff9ffffff7ffffbdbg35/bffffdg35/7fff5g37/b3g34/",
  "33fffbf3ff7g169/7g10/dffff7g30/dg17/dg12/dfff7d7g30/7fffffefffbfbfff8fefffffffffef6g15",
  "/bfffffbg13/bfffdg156/3fff5g29/7f37fffff7g11/efffeg18/bffffff7g16/"]

/-- Packed bitset 62 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask62 : Nat := sunMask% [
  "g122/6fffff6f7eg10/bfffffffffefbfffffbfffffffffef7g11/3g11/7eff7g11/6ffeffffffffefbfff",
  "ffffff7fbfffffffffeg22/3fffffffffefbefffff6ffff7ffffag11/effffef37fffffffffef6ffffffff",
  "fbfefffffffffbf7g37/affeffbafaefbeffefaffffffffbffbfffffffaaffebg12/eefffefffffbg16/bf",
  "ffffffef7g13/ag11/6f2fffebffffabffffffefefabffff6fff7fafffff6g13/6feffffffffb2fef2ffff",
  "fff3g11/eeg10/bg17/affffefefffffeg10/abg28/eefffebbffffeag10/bg57/7g17/7fffff7g41/7fff",
  "ffff777fefffffff7g17/76fffefeefeffeffeffeefeef7ff6fff7f6ffffffff77fffffffff7eeffefffff",
  "ffeefeg15/7fffff7g23/6ffffffffaffffffff6g17/7g11/7g11/effag20/7fffffffff6fff7fffffff3g",
  "17/3fffbfffffbfffffff2efffeefffffffff3g19/eefffe7fffffffff3g13/efeffeg12/bfffbffffffff",
  "eefffafffbafefffefeeg21/afffbeg17/bg18/bfffbfffffffff7f7fffffffbfffbffffffff77f7ffffff",
  "ffbfffbff7f3f37ffbbg12/7bff7bf77ffbfffffffbffffb7ffff3fff3fffffff7fffff7fffffefff6ffff",
  "fffbg12/2ff2ff6ff2efaffaefeff2fa6ffaeb2ff2fffff2f2affaeg24/6fffeg17/6fffff6g11/eg14/ef",
  "f2ffbffaffeff2ffffffffaffffffff2ffbg23/bfffffbff3g11/7f6feffe766ffeg10/effffffff27f2f3",
  "ffffbffffffff7f7fbfffbg11/2f3aff2af77g15/33fffffeefag11/3g19/bfffbg11/3g19/7fffffffff3",
  "fffff7fbfffbg13/7f7fff7fffffffff3g13/7f7f7g13/7g21/7fffffffff7f7f7g13/7f7g21/7g21/7fff",
  "7fef6fffffef7g21/6f7g12/effffffeffffeefff7fff7f7ffffffef77g11/6ffff7ffffe7eg11/7f7g12/",
  "effffff7g13/6g11/efeg17/6g11/eg15/6ffeg18/7f7f7g125/7fff7f7g21/7f7g45/7g11/7g23/7f7fff",
  "ffff7f7f7fffffffbfffaffffffffe7f6f2eff3fffffbffeffag15/7f2f2eff2g13/ee7fffffffff2eg23/",
  "6g23/76feg15/7fefbffffaf7ffffffffaffefffef7g11/efffbf7fffbb7g22/7f7g23/7ffffffffbfbfff",
  "bff7ffffffffbfbg10/7ffffffb7ffbg11/bfbfffb7g11/7f7fffffffff777f7g20/b7f3g15/7fffffffff",
  "b3ff3fffff3ffffffff77g10/bfffb33fffb73ff3fffffff3fffbg153/7f7f7g15/7g15/7fff7fffffff7f",
  "ffffffff7f7fffffffff7fff7fffffffff7f7f7fffff77g23/7ffffeefffffafffafeffff67fffaf2g10/6",
  "ffffbf7fffbfffffffbffff7bffff7g137/6ffffeeffffeffffff3g17/befffffbfffafeffff37fffbf7g1",
  "1/afffafbg10/7fffffbbfffb27g16/"]

/-- Packed bitset 63 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask63 : Nat := sunMask% [
  "g172/7g11/7g12/eg119/eg24/bg11/bg39/effffffffafffeg13/bg10/baffeg79/3ffffbfffffbg11/bg",
  "42/3g11/3g23/bg17/bg23/bbg41/bg10/bg143/7g17/76fffffeg17/7ff6fffffeffffffff7g81/bg96/3",
  "g17/bg17/3g41/7fffffffff7g18/eg25/eg11/efffeg24/bg78/7g11/bfffbffffff77fffbg13/bfffbf7",
  "g17/7g16/7g23/bg12/2ff7ffefffffafffeffff7fb7ffffb2ff7fffffffbafffeg64/eg14/eff6ffbffff",
  "ffff7ffffffffaffffffffeffbg23/bg20/7f7g30/3ff7fbg15/7g19/3bfffff7g16/33g20/7g19/bg53/b",
  "g47/7fff7g13/7g21/7g11/7f7g59/7g39/7g12/eg49/7fffff7g14/7g65/6g11/eg37/7fff7g239/7g23/",
  "eg13/3fff7g29/ef3fffeg25/3g51/eg19/bffffbg10/eg30/bbg58/bfbfffbg11/bfbg17/bfffbg13/bff",
  "fbg78/b7g17/7g16/33fffb73g10/3g161/7g15/7g19/7g45/7f7g30/7fffffefffffafffaffffff7ffffb",
  "f2g10/7ffffbf7fffbg13/bffff7g142/eg12/3g24/bg10/3ffffff7g11/ag22/bbffff77g16/"]

/-- Packed bitset 64 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask64 : Nat := sunMask% [
  "g122/6fffff6f7g21/eg17/ef7g11/7g27/6g23/7g11/eg22/3g11/befffff6ffff7g16/effffffbg12/6f",
  "ffffffffbg11/bf7g37/effefffffaffffffeg10/bg10/baffeg14/eg34/ef7g13/eg13/2fffeg23/6fff7",
  "fefffffeg15/efffffffff2fff6g49/bg23/bbg41/bg10/bg131/7f7g27/77fffffeg17/7ff6fff7f6g20/",
  "eeg29/7fffff7g23/6g17/6g17/7g47/7g21/3g17/bg17/3g15/7g25/7fffffffff7g13/efeg15/bg12/ee",
  "fffag91/7f7g20/77f7g15/7fff77g16/7bg17/bffffb7g16/7g15/6g20/2ff6ffffffffaffffffff7ff7f",
  "ffff2ff6fffff6ffaffeg29/eg17/6fffff6g11/eg14/effeffbffffffff7ffffffffaffffffff6ffbg23/",
  "bfffffbff7g11/7f7fffff77g23/3ff7fbg15/7fbg15/7f7g23/33g20/7g19/bg53/bg47/7fff7g13/7g21",
  "/7g13/7g15/7g43/7g15/7g23/7g25/efffffffff7g26/7fffff7g14/7g33/6g31/6g11/eg15/6g151/7ff",
  "f7f7g21/7f7g81/7f7fffffff7f7f7fffffffbfffefffffffff7f6f2fff7g27/7f6f2fffeg25/3g71/bg47",
  "/bg60/bg17/bg17/bg17/bg28/77ff7g20/bff7g25/b7ff7g31/33ffff73ff7fffffff3g161/7g15/7g15/",
  "7fff7g19/7g23/7f7f7fffff77g23/7g22/77fffff2g29/bfffffbffff7g137/efffffeg11/3g24/bg10/3",
  "ffffff7g17/bg16/bbffff67g16/"]

/-- Packed bitset 65 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask65 : Nat := sunMask% [
  "g172/7g11/7g12/eg17/eg101/eg24/bg60/ag17/bg11/affebg17/efffffbg52/7f3ffffbfffffbg11/bf",
  "fff7g36/b3fff7fffffff7g41/bg23/bbg33/eg76/7g65/7g37/76fffffefffffeg11/7ff6g14/7g81/bg9",
  "6/3g17/3g17/3efffeg36/7fffffffff7g49/bffffbfefffffeg45/bg55/7g22/77g23/7g17/7g16/7g36/",
  "3fffff6ff6ffafffefeff7ff7ffeff2ff6ffffffffaffeeg28/eg35/eg17/6ffbffffffff7ffffffffag11",
  "/bg29/bff7g11/7f7g21/effffffff3ff7fbg15/7g19/beffeef7g16/33fffffeffeg11/7g19/bg53/bg33",
  "/7g167/7g12/eg55/7g14/7g65/6g11/eg18/eg262/7g23/eg13/3fff7g31/bfffeg25/3g118/bbg58/bfb",
  "fffbg11/bfbg17/bfffbg11/bfbfffb7g77/b3g17/7g15/b33fffb77ff7fffffff7g161/7g15/7g65/7f7g",
  "30/7g11/afffafefffffffffaf2g15/bf7fffbg12/7bffff7g155/3g35/37fffff7g15/eg18/bbffff37g1",
  "6/"]

/-- Packed bitset 66 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask66 : Nat := sunMask% [
  "g172/7g11/7g41/bg73/ag11/eg17/eg11/bg51/affeffbffaffffffffaffffffffbffbffffffffaffeg77",
  "/6f2fffeg23/6g11/6g25/3fff2g49/bg23/bbg34/bbg140/7g37/77fffffeffffffffeffeffeff7ff6g14",
  "/7g26/eg151/3g17/3g17/2effffeg29/efffff7fffffffff3g13/eg17/bg12/effffafffbg110/7ff7g17",
  "/7g23/7ff7g17/7ffffffff7fffffff7g42/effbffaffffffff2ff6ffaff2ff2ffffffffag32/eg53/affb",
  "ffffffffaffffffffag11/bg23/bfffffbff3g11/7f7g30/3ff3f3g15/7fbfffbg17/3ff7g16/33g20/7g1",
  "9/bg45/bfffffffbfffbg29/bg13/7g17/7g35/7g59/7fff7g35/7g62/7fffff7g14/7g65/eg11/eg281/7",
  "g32/effff6eff3g11/ag19/efff2g13/eg11/7g119/bg60/bg17/bg17/bg17/bg53/bff3g25/b3g17/7g16",
  "/33ffff77ff3fffffff7g161/7g15/7g49/7fff7g11/7f7g30/7g11/ag10/effffff2g10/effffff7g16/7",
  "bffff7g137/6g17/3g17/befffffbg10/37fffff7g17/bg16/bbffff37g16/"]

/-- Packed bitset 67 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask67 : Nat := sunMask% [
  "66f6ffeef7ffeeefef7666ff66677f66f66f66f66f66e66f6e666f66f7ef77f77f76e66f66fe7fefff7f67",
  "ef6fe6666f67e66feeffefeeeefff7f77fa266ffe6676fbaaaaff666ffe667ffaf223fe7fe6fe6e6efaa22",
  "2faf27bfa2f22fffffffa2b6ffebff3fe2e22fee666fb3b33faaffafabaafff3333f236f2f232fff232f2f",
  "3f2fffffffff23ff2ff7ff6f2baf2f2f2f2f272faf23ff2f332f2f2fff2fabff3f2bef2f676f6f23af2fab",
  "ffbfabaffff33f3fbafebfbbfbbfbaeaaffffffffaeabfbaebaffefeefbaeabffeeeefbeefafbafaaffaea",
  "afbafeeffbffbfbaeaaffeeeefbfeaafbaffafbaeafffbfbbff2f62ff633fffaaafff222ffffaabff2222f",
  "fff66ff2f22ffa326ffffffff6f66ff3222fffb66ffbff3ff2e22ff2a33ff2a23ffaffaffeaaffffffffbb",
  "ffff3333ff3f3bff3f37ff3333ffbbffff7ff7ff33b3ff3bf3ff3733ff33f3ff33f3ff33bfffbbffff33f3",
  "ff7bf3ff33b3fffbg11/333ff22672f66676f222f2f3633ff2f333faaabafeeffef2fa36f6e676fffffff2",
  "2f32f36232f22b72fabff3f32e32f22232f22a36faaffafaaabfff3333ff2f6af3a73ff322b2f3362fffa2",
  "23f3f333f76ff6f32bf2f3aff2f7623aff7f77f32222f33b73fbbff3f32e22fba222f33fb3fbaffafbafaf",
  "ff33f3f2e763f2e2f3fae2fffffffff6e223f6e667f6ff67f2ea23f3e223f3ff3bf2ef2ff7e263f2eb63fa",
  "fff3f2ee23f2e223f2ea23fafffbfaeaaffff333f3ff73fbfffbf3ffb3f3ff3ff3ff33fffffff7ff77f7ff",
  "f7fffffff3ff3bf3fff3f7ff33f3fff3fbfff3ffff33f3ff33f3ff33fbfffbfbffffffff33faaeefffeefe",
  "faaaaafbfafffffffffaaaabfeefeefbaaaafaaaaafffabaffffffffaaaaffabfafbfffbfaaeaafbbfbbfa",
  "afaafeeffefaaeaffffffff32ee6f32232f32aaff3222ff72a33f76666f76f66f32ae2f3a222f362faffff",
  "ffffaaaaf32b66fffffff72e32ff2222f36af2fbfffbfbbbbfffbf33ff6e66f33b73f26ae2fb2a6fffffff",
  "ff2a62fffffff22a62f2aa62f26a7afffffff32b62f2af62fafff3f22f66fffffffaaaeafabffaffffffff",
  "7f77f62672f72232fe23bff7227ff622f3feaafafe6f7ef62f32feb632f6623af62f32f7f6f6f62b7ffebf",
  "f3f7bf33ffffffff2a32feaffafeaaffff3333f77773f3333ffbbfbbfb333ffffffff33733f7ff77f33b33",
  "f3b333f3f3bbf33f33f33333f73bf3fffff7g13/33f33fbbffbfbbbffff33b3fffffffaaebafeeeeefbaba",
  "ffafaabffffffffefeefaaaaaffaaaffeeefffaafaafbaffbfbbbfbfabffffaafaafaaaaafaaaeaffaffaf",
  "aaaaffffffff66f66feeffef67fe6f76f6ff6ef67fffffff66f76fe6ff6f6ff66f66f7eff6f66f7ff66g13",
  "/eefeef66f66f66f66feeffeffffffff7f77f266f2f322f2f226f2ffa3fff2a2f3fff2f2f6fff6f22af2f2",
  "a2f2fa62faf22ffaf3fff6fffffffabff3fffffff232fff26af2fbbg11/73fbfffffff22232f223b2fbaab",
  "ff3f633f22633fffffff2aa32ffa2b3f2623fff2f72fffffff22b72febff3f22f32f22233fa2a32faeffff",
  "aaabfff3333f32662f2f632f222b2f3222ffe6f67f22322f6ff66f2fa22fab222fa62bfff2f22f32232f22",
  "b63fafff3fabfaafaaaaafffffffafffafaaaefff3f37f3a6f2f223b2f26fa2ff222ff22263f2f222f66f6",
  "ffffffff2a22ff2ef3af22f22fffffff22b62fabff3f22e22faaaaffffffffeaffaffffffffb333f266e2f",
  "3f3b3f373b7fbeaaffb73fbf262a2f66fe6f27aa2f2e2a2fffffff66fe6f362a2f2ffe2fafff3f37fbbfaf",
  "efaf2faaffffffffaeabffffffffa2663fb33b3faa2f3fff76ffafa23fa22f3ffef67ffffffffababfaf23",
  "ffb3fbffbafebfa2b63fabff3fa2f23fa2a23fa2f27faaffbfafaafff3337faeff3faaf33faaff3fbaffff",
  "aaf37faaf33fffffffaaf33faaf37fffffffaaf33fbaf33faaf73fabff3fffffffbaf33faaf3bfafffbfaa",
  "fbfffbf33f23662f232f2f2f3a2f332aff67f23f23222fffffff67ee6f2f32ef2f23af23f23fffffff2fbf",
  "ffefff7f23e2af236f2f33b37febffaffbaafff3f33f66666f6667ff666e6f7766ff6e6f7f6666ffeefeef",
  "ffffff6f666f6667ef76fe6f76666f66f66fefff7f66f6ff66666fe6ef6feeffeffeeefff7777f377f3fbf",
  "ffbf266e6f3676ffaeeeffffffff66f66f37f73f2ee62g13/3666ff26fe2fafff3f26e6ff37773f3ff73fa",
  "effafaeeffff7773f22e6ff66e7ffaafaff36a2ff23a2ff22a2ff76f6ff3fe2ff2ba2ff27afff22f3ff72a",
  "2ff2fb6ffabffffafeaffb2a2ffffffffbafffffaaafff3b3fff266fff223fff62afff322fff22afffffff",
  "ffefffff2a2fffa22fff667fff2f2fffeaefff2befffbfffffafafff222fff2a2fffafffffaaafff333ff6",
  "666ff2263ffffffff3a66ff26f2ff2262ff6ef6ff26e2ff2ae2ff3fe3ff63ffff3262ff22f6ffebffff22e",
  "2ffe66fffaaeaffaaffffaaefffffffff"]

/-- Packed bitset 68 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask68 : Nat := sunMask% [
  "66f6ff66f7ffeeefef7666ff66667f66f66f66f66f66e66f6e666f6667ef77f77f76666f66f67fefff7f66",
  "ef6f66666f66e66feeffefeeeefff7f77fa266ffe6676faaaaaff666ffe667ffaf223fe6f66fe6e66faa22",
  "2faf23bfa2f22fffffffa2b6ffabff3fa2e22fe6666fb3b33faaffafaaaafff3333f236f2f232fff232f2f",
  "3f2fffffffff23ff2ff7ff6f23af2f2b2f2f272faf23ff2f332f2f2fbf2fabff3f23ef2f676f6f23af2fab",
  "ffbfabaffff33f3fbaeebfbbfbbfbaeaafffffffbaeabfbaebaffefeefbaeabffeeeefbeefafbafaafbaea",
  "afbafeafbbffbfbaeaaffeeeefbfeaafbaffafbaeafffbfbbff2f62ff223fffaaafff222ffffaabff2222f",
  "fff66ff2f22ffa222ffffffff6f66ff2222fffb62ffbff3ff2e22ff2233ff2a23ffaffaffaaaffffffffbb",
  "ffff3333ff3f3bff3f33ff3333ffbbbfff77f7ff33b3ff3bf3ff3733ff33f3ff33f3ff33bfffbbffff33f3",
  "ff33f3ff33b3ffbbg11/333ff22672f66676f222b2f3223ff2f233faaabafeeffef2fa32f6e676fffffff2",
  "2f32f32232f22b72fabff3f22e32f22232f22a32faaffafaaabfff3333ff2f62f3223ff322a2f3222fff22",
  "23f3f333f76f76f32af2f3aff2f3623aff7f77f32222f33b73fbbff3f32e22f32222f33f33fbaffafbafaf",
  "ff33f3f2e663f2e2f3f2e2fffffffff2e223f6e667f6ef67f2ea23f2e223f3ff3bf2ef2ff3e223f2eb63fa",
  "fff3f2ee23f2e223f2ea23fafffbfaeaaffff333f3ff73fbfffbf3ffb3f3ff3ff3ff33fffffff7ff77f7ff",
  "f7fffffff3ff3bf3fff3f3ff33f3ff73fbfff3ffff33f3ff33f3ff33fbfffbfbffbfffff33faaeeffeeefe",
  "faaaaafbfafffffffffaaaabfeefeefaaaaafaaaaafffabafffffffbaaaafaabfafabffbfaaeaafbbfbbfa",
  "afaafeeffefaaaaffffffff32662f32232f322aff3222ff32233f76666f76f66f32a22f3a222f362faffff",
  "fffbaaaaf32b62fffff7f32e32ff2222f32af2fbfffbfbbbbfff3f33ff6e66f33b73f22ae2f32a6fffffff",
  "ff2a62fffffff22a62f2aa62f26a7afffffff32a62f22b62fafff3f22f62fffffffaaaeafaaffaffffffff",
  "7f77f62672f62232f622bff7223ff622f3feaafaf66f76f62f32f6a232f6623af62f32f7f676f62b7ffebf",
  "f3f73f33ffffffff2a32feaffafeaaffff3333f33773f3333ffbbfbbf3333ffffffff33333f7ff77f33b33",
  "f3b333f3733bf33f33f33333f33bf3fffff7g13/33b33fbbffbfbbbffff3333fffffffaaabafeeeeefbaaa",
  "ffafaabffffffffefeefaaaaaffaaaffeeefffaafaafbaffbfbbbfbfabffbfaafaafaaaaafaaaaaffaffaf",
  "aaaaffffffff66f66feeffef66fe6f76f6ff66f67fffffff66f76f66ff6f6ef66f66f7eff6f66f7ff66fff",
  "ffffefff7feefeef66f66f66f66feeffeffffffff7f77f226f2f222f2f222f2ff22fff222f3fff2f2f6fff",
  "6f22af2f2a2f2f262faf22ff2f3fff2fffffffabff3fffffff222fff22af2fbbg11/33f3fffffff22232f2",
  "22b2fbaabff2f233f22233fffffff22a32ffa233f2623fff2f32fffffff22b72fabff3f22f32f22233f22a",
  "32faaffffaaabfff3333f22662f2f232f222a2f3222ff66f67f22222f6ff66f2fa22f2a222f2623fff2f22",
  "f32232f22b63fafff3faafaafaaaaafffffffafffafaaaafff3f33f226f2f22232f22fa2ff222ff22223f2",
  "f222f66f6ffffffff2a22ff26f3af22f22fffffff22b62fabff3f22e22faaaaffffffffaaffaffffffff33",
  "33f266e2f373b3f373b3fbeaaff373f3f262a2f66fe6f26aa2f2e2a2fffffff66fe6f362a2f2ffe2fafff3",
  "f37fb3faeafaf2faaffbfffffaeabffffffffa2663fb3333fa22f3fff66ffaf223fa22f3ff6f67ffffffff",
  "aaabfaf23ffb3f3ffbafabfa2b63fabff3fa2f23fa2223fa2f23faaffbfafaafff3333faaf73faaf33faaf",
  "b3fbafbffaaf33faaf33fffffffaaf33faaf33fffffffaaf33fbaf33faaf73fabff3fffffffaaf33faaf33",
  "fafffbfaafbfffbf33f23662f232f2f232a2f3322ff23f23f23222fffffff67e66f2f222f2f23af23f23ff",
  "fffff2fbfffefff7f23e22f232f2f33b33fabffaffbaafff3f33f66666f6667ff666e6f7666ff666f7f666",
  "6ffeefeefffffff6e666f6667ef66f66f76666f66f66fefff7f66e6ff66666f66ef6feeffefeeeefff7777",
  "f37773fbfffbf266e2f3666ffaeeebfffffff66f66f37f73f2e662g13/3666ff26f62fafff3f26e6ff3777",
  "3f3ff73faeffafaeeffff7773f22e6ff66e7ffaafaff32a2ff22a2ff22a2ff66f6ff2fa2ff2aa2ff26afff",
  "22f3ff32a2ff2fb6ffabffffafeaff22a2ffffffffaafffffaaafff3b3fff266fff223fff22afff222fff2",
  "22fffffffffefffff2a2fffa22fff667fff2f2fffaaafff2b6fffbfffffafafff222fff2a2fffafffffaaa",
  "fff333ff6666ff2263ffffffff3262ff22f2ff2262ff66f6ff22e2ff2a62ff2f63ff22ffff3262ff22f6ff",
  "abffff22e2ff666fffaaeaffaaffffaaefffffffff"]

/-- Packed bitset 69 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask69 : Nat := sunMask% [
  "g18/7fefff76ef7g14/eefef7f6f6f77g10/7eff6ff7ff7fffff7ffffffff66fff7fef7ffeffeffffffff7",
  "ffffb36fffff6f7fffffffff6ffff7efffbfafbfffffffffefefff2f2fff3fffb7ff3ffffffff7ffffffff",
  "7fffffffff6fffb3bf3g14/37fff336f6f777fffffffff3g11/b3ffefffffffbbafef7f7f6f373fffffff7",
  "f7bff7fffff6fbbff7ffffffff76fffbfaf7fbbg11/37ffffbg23/bffbg14/aefbg13/bfffaffafffffaff",
  "efffffbffffffffeefffbfffffbeffaffffffffbffbfffff6fff7g11/afffffffbfff2g13/ag17/7fff3f2",
  "fffbf6g15/ag13/ag14/bg18/3ffff3g17/bbg11/3ffff7fffffbg11/bg11/bg23/bg142/7f6fffffff7ff",
  "f7f7ffffffffeffef7fffef77fffff7ff7f7e7f6ff7ff7fffff7ffffffffe6g10/effeg13/3f7ffffe6g15",
  "/7eeg17/afff3f2fffffffffbffffffe3g27/bfafffbg13/7fff3fff3g13/3fffff7fff3g25/3g11/7fff3",
  "fffff3fbg17/3fffffffffbg13/bbeffffeefffffffffbfafffffffffbaafbg13/bfafag14/affffffbfaf",
  "ffffbffffffffbg11/effeg13/bbffff7f7f7g13/73ff3ff77f7fffffffbbbfbf3f3fbf373fbg14/3bf7g1",
  "4/77fffb7bf3fbfffbffffffffbff3fffef7fffff7fffffffbfeg21/baafbfbfaf3f37bfbfffffff3abf3f",
  "faff3fbfff3g13/bbafbfbfffbffffffff7ff7ffbff2fffff7g14/bff3g14/bffafffff2g17/6ffbfffffb",
  "ff3g14/bff3ffbffaffffffffbff3ff7g18/7fffffffffb37f3g13/3f3f7f3g11/3bff3ff3bf3fffff7g13",
  "/33fffffbffbffffffff3ff7g121/77g16/7g29/7fff7f77g10/7fff7g25/77ff7g14/7ffffbfffeff7ff7",
  "g13/bbff3fffff2ffffffffbffafbfff2ffffffff7ffafffff6g11/7ffffffff3ffffb7ff3fbbg11/7g10/",
  "77g10/bfffff3fef3fb36g17/2f3fb73ffff7ff2g14/bff3ffffffff36g22/bffbf337fff7f6fffffffff3",
  "f6ffff6ffffbag10/bfefffbf6fffbffffff6ffffbffffff3ffffbg12/aefffffffffbg17/bbffbf7f7f7f",
  "ffffffff7fffbbff3fbf3f3g13/3f3fff3fffbfbfffbffffffffbff3fffff7ffffffffbbg22/bff3ffffff",
  "f7f7f7fffffffbfag10/62f2fffffffbfafafbf2f2g13/3ebf2fffff6fbfff3fffffffffeg28/76g17/7ff",
  "fffeffffe6f7g21/7ffff7fffffefffff6ff7g14/6fffff7ff7g44/ag17/ag17/efffffafffffafffffbg1",
  "1/afffffbg17/bffff33efaf7feg15/77ff3fbbaf2fffffffffefef3fbfffffffffb7ff3g17/7ffffffff7",
  "efff33bf7g14/bffbg146/eeg21/7fff7g20/6g26/7ffeffeffffffff77f7fbbefffffefffffffffbfafff",
  "ffffffbbafffffffffbfefffbfffffbfffffbefffffabfffffbfffbbg11/aag28/bg23/bg17/bbfffff3ff",
  "fff7g11/bfffffbffffbg18/bffffbg11/b7ffff76fff766fffffffff3f7fff3fffffb2g10/bfefff3ffff",
  "f3ffffff7ffff3e7ffff2fffffbg16/bbeffffag16/"]

/-- Packed bitset 70 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask70 : Nat := sunMask% [
  "g20/efff77ef7g15/efef7fff6f7g18/7g18/efff7fef7g27/6g11/6ffff7efffbfag17/ag10/7g11/7g18",
  "/6fffbbbg16/bg22/bg11/bbg12/efefffffefbfbg10/bffffffffeffbg12/efffffffffbbg11/bg32/bg1",
  "4/eg16/bfffbffffffffbffeg15/efffbg18/bffbfffff6fff7g19/bg17/eg17/7fff3f2fffbfeg63/7fff",
  "f3g35/7fffffbg11/bg178/7f6g22/effff7fffeffffffff7ff7f7e7f6ff7g18/6g10/effeg137/7g13/3f",
  "ffff7fff3g25/3g11/7g11/bg17/7g149/7g17/77ff7g19/3f7fbf777fbg14/7g18/7fffb7ffffbg35/bg2",
  "9/bfff3f37ffbg14/bffbfbg17/bbffbfbg15/7fffff6g23/3g17/efffff2g17/6g26/bffbfffffeffffff",
  "ffbff3g21/7fffffffffbbg16/3f7f7f3g11/3fff3ff3ffbg19/33g17/bff7g139/7g29/7ffffff7g10/7f",
  "ff7g25/77ff7g23/eff7g20/7fffffeg11/efffff6ffffffff7ffffffff7g26/7ff7g25/7g19/ef7fffeg1",
  "7/6f7ff77ffff7ff7g27/6g33/7f6g11/6ffff6g18/efffff6g10/6g11/7g18/eg35/7g11/7fffbbff3fbg",
  "19/7fffffffbfbfffbffffffffbffbg38/bff3fffffff7f7g11/eg11/afeg13/bfbfag13/3fff2fffffffb",
  "g13/eg53/eg29/7ffff7fffffefffff7g23/7ff7g44/ag17/eg29/bfffffbg17/bg17/bffffffffef7feg1",
  "5/77ff7fbbefefffffffffefef7fbfffffffffbfffbg27/efff33bf7g14/bffbg173/7g20/7g26/7g17/7g",
  "247/77g10/3fffff3fffffbbg16/3fffff3ffffff7g11/7fffffbg16/bbfffffag16/"]

/-- Packed bitset 71 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask71 : Nat := sunMask% [
  "g24/77eg17/efff7f7fff7g18/7g18/7g28/7ffffff6g11/7ffff7efffffeg11/eg11/7ffff7g11/7g18/6",
  "ffff7g17/77g21/bg12/bffefffffffffefffffffefbg21/effbg12/efffffefffbbg11/bg29/bffbg14/e",
  "eg15/bfffbg11/efffffbg20/effeg11/bfffff6fff7g23/bg13/eg17/7fff7fefffbf6g15/bg13/eg33/7",
  "ffff3g35/7fffffbg215/effff7fffef77fffff7ff7g17/7fffffffff6g10/effeg20/e6g16/eg18/effff",
  "f7g65/7fffffff7g13/3fffff7fffbg25/3g21/3g19/7g149/7g17/7fff7g19/3fffbg39/7fffffffffbg1",
  "5/bfffff7g13/bg29/bfbf3f37ffbg14/bff3fffff3g15/efffbg12/7ff7fffff6g20/bff3g17/efffffag",
  "17/6ffffffffbff3g20/bffeffffffffbff7ff7g18/7fffffffffbfffbg13/3f7f7fbg12/bff3ff3ff3fff",
  "ff7g13/77g17/bff7g139/7g29/7ffffff7g14/7g25/77g17/7ffffffffeff7g20/7g17/eg14/7ffffffff",
  "6g11/7g32/7g32/7ffbeg17/3f3ff77ffff7g17/bff3fffffffff6g25/bff7ffff7f6g11/7ffff6g18/eff",
  "fff7g10/6g11/7g66/7ffffbffbfbg17/bf3fffffffbfbfffbffffffffbff3fffff7g32/bff3g49/bfbfag",
  "17/ag21/eg28/7g24/eg29/7ffff7fffffefffff7g23/7g47/ag89/bfffff7ffef7feg15/77ff7fffffeff",
  "fffffffefef7g43/efff77g167/eeg25/7g20/7g29/effeffffffff7ff7g242/7ffff766fffffffff3f7ff",
  "fffffffbbg12/efffbfffff3ffffff7fffffe7g10/bg18/effffag16/"]

/-- Packed bitset 72 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask72 : Nat := sunMask% [
  "g24/77g17/eefff7f7fff77g35/76fffffeffffeg18/6fffff6f7g19/bfefbg15/af2g11/3g27/6ffffbbg",
  "17/7fffffff7ff77g21/b3ffeffffffffbafefff7f6fb73fffffff7fffff7fffff6ffbg11/76fffbfafffb",
  "bg12/7g46/aefbg13/bfffbffffffffaffeg15/eg25/bfffff6fff7g37/ag17/7fff3fafffbf6g15/eg13/",
  "ag38/7g17/bbg16/7g29/bg176/7fff7f7ffffffffeffef7fffeffffffff7ff7fff7f6g21/6g10/effeg15",
  "/7fffff7g35/afffff3g17/7g29/eg17/7fff7fff7g13/3fffff7g29/3g15/3g25/7fffffffffbg15/eg15",
  "/bg11/beag41/bfag26/effeg19/7f7f7g13/77ff7ff77f7fffffffffbfbf3f3fbg20/bbf7g14/77fffb7b",
  "fffbfffbg23/7g32/affbfffff3ff7ffbg11/3ffaff3g20/bffffffffbg17/6fffff7g17/7g14/bffaffff",
  "f2g17/6ffbg23/bg20/3g31/b37f3g13/3f3f7fbg15/3ffbbf3g19/33g20/7g139/7g29/7fffff7g15/7g2",
  "6/7g26/eff7ff7g17/7fffff6g11/eg14/7ffffffff6g20/7fffff7g28/7g21/7fff6g31/7g27/6g155/7f",
  "7g17/7fbf3fbg15/7fffffffffbfffbffffffffbff3g14/bbg25/3fffffff7f7f7fffffffbg13/2f2fffff",
  "ffffbfbfbfafag17/2fffff6g15/eg190/ag35/bg11/bfffffbg28/7g17/77ff7fbbff3g13/3g11/b7ff3g",
  "26/7ffff33g20/bg173/7g63/7f7g62/eg17/bg11/bg78/7fffff7g11/bfffffbffffbg18/bg17/7ffffff",
  "fff77g10/3fffff7ffffff6g16/3fffff3ffffff7g17/bg16/bbfffffag16/"]

/-- Packed bitset 73 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask73 : Nat := sunMask% [
  "g24/76eg17/efff7f7fff77g17/7g17/76g10/eg18/6fffff6f7g15/efffffafbfffffffffefefff2f2fff",
  "7fffffff7g27/6ffffbbg16/b7fffffefff777g22/bffefffffffffefff7f7f6f377fffffff7fffff7ffff",
  "f6ffbg11/76fffffafffbbg11/77g31/bg15/eg19/effffffffbffeg19/bfffffffffeg11/bg29/bg17/eg",
  "17/7fffffafffff6g29/eg38/3g30/7ffff7g29/bg23/bg156/7f7g11/ef7fffef77fffff7ff7g26/e6g10",
  "/effeg20/e7g16/eeg17/efffff3g17/7g47/7fff7g17/3fffff7g29/3g21/3g19/7g149/7f7f7g21/7f7g",
  "13/3f7fbg39/7fffbfffffbg27/7g41/3ff7ffbg14/bff7g20/bg17/7ff7fffffefffff7g14/bff3g17/ef",
  "ffff2g17/6g26/bfffffbg11/bff7g33/7f3g13/3f3f7fbg15/3ff7ff3g19/33g17/bff7g121/7g17/7g29",
  "/7ffffff7g14/7g26/7g17/7g11/7ff7g13/bbff3fffff3g26/7ffffffff7g25/bffffffbg11/7g10/77g1",
  "6/7fff7fff7g17/effff77ffff7g29/76g27/7f7fff7f6fffffffff3ffffff6fffffbg12/efffff7fffbff",
  "ffff6g11/7g17/aefffffffffbg23/7f7f7g19/bf3g15/7f7g22/bff3g14/bbg22/bff3g33/afag13/bfaf",
  "ag17/ag21/eg172/ag53/bg11/afffffbg17/bg10/7g17/77ff7fbfff3g13/7g12/7ff7g26/7ffff33g167",
  "/eeg25/7g20/7g29/effeffffffff77f7fffffffffeg23/eg11/eg16/eg17/bg11/aag77/7fffff7g17/bf",
  "fffbg18/bg17/7fffffffff76g10/3g11/bbg22/3ffffff7g17/bg16/bbfffffag16/"]

/-- Packed bitset 74 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask74 : Nat := sunMask% [
  "67g22/67e7g14/efeeff6f6fff7ff7fff7fffff7e7ff77g12/effff776ffeg23/e76ffff667fffffffff77",
  "7ffe7e7ffbf2f3fffffffeee6efaaaf2fbf77fff6ff7fffffffb3f6ffffff7fffeaafff767fffffffeefff",
  "fabfafff33bbfffefff677g22/bff2fffffff6fefff7fff6f377fbf7fff7fffff3f6fff6ffbff3fffeffff",
  "77f7fffefffefffffabg35/bebbg15/eeffffffffbfffbfffffefffffffbbfeefffffbfffefag13/baffef",
  "fffaffffffbff7ffeff677g10/33g10/3g10/ef66ffaffeffffffff6ff7ff77aafffb66ffbfffffff2aff2",
  "bf3ffffffffeffeffefeg28/37fffbbg34/7fffffffbfff3bg16/bg23/33g124/7g24/777f7f7f7fffffff",
  "feff6f7fffeffffffff7ff7ffeeeg12/7fffeeeffeg11/effeffffeg15/eeg17/aeg17/6ffffbffffff7ff",
  "fefffffee6fffff6g11/7g23/effffffff7g17/3ffffffff3bg13/7g11/3ff3bg10/3ff3fff3fffff3ffff",
  "fbffff7bf7fffffbfffffbg137/7f6g15/7fef7g15/efff3f6fbg15/efff3g19/7f7f7fefffbfffffbffff",
  "fffffbfffefeff7g11/3bg27/eaaf2f77ffbg13/6bfe2fffff3ffffeffffffffefefffebffeffffffff7ff",
  "7f7fffff7f77ffffffff7b3fff7b3f3fffbfbfffffff7ff77fffff3fffffff7fff7fff7f7f7fb7fffbff3f",
  "fffbbg14/bg11/b3b7ff7g16/b73fffffffffbfffbg13/3b3f7fbg12/7773f73ff3fffff7g13/7g18/bff7",
  "g122/7g16/77f7g26/7ffffff7g14/7g22/77f7g18/7ffff7fffff77g11/bffff3bff3fffff3g11/7g13/7",
  "7ffffffff7g11/7g13/7g18/7ffbfffffff766g15/7f7f7f7b7f3g14/a2f3ff77ffff6g20/3fffffaff23f",
  "3feg12/bffffffffbf777fff6f7fffffffffb373ffe7f6fffbg10/6ff6ffab7fffb77bfff6fffffffbff67",
  "g13/bg14/affffffafefff3fbffffefff6e7g10/b33fffb3fbf3f2g15/2a2ffffffbbf6g12/bbf3ffbff7f",
  "fff2bffabg22/b3b3fefefeg21/bfbg13/effeffbeafafffffffeeffeffeeeag17/bfffffffefeffffffff",
  "faeg10/e7eg21/efeffffb6g16/bg11/7g10/a3fffffbg11/3ffffefffffefffffaffffff3ffffeg17/bbf",
  "fffabffffffff3g10/7ffafff7fffffffeg30/af77fffffffag12/bfb3fffffff7f7g11/7fff77f77f7fff",
  "7fffffff7fff7f7f7ffffff7ff77ff7fffffff7g18/77f7f7g144/77g16/7f7ffffeg18/77fffff3g15/ef",
  "fff7ff3fffff3fffeffffff73ffffffffeffeffffffff7ff3fffffff66e7ffffffff77b3ff73f3ff6bafff",
  "ffffff7fe6ff7bbfff77ffff66g17/bffffffeafff2bg10/afffffafffff3bbfff7effff66g10/777g21/e",
  "eefffeaffff77g10/eeeffffbeg22/eg12/afffffffff76fff766fffffffff3b7ffffffbff2bg10/efeeff",
  "ffffff3ffbfff7fffff66efff3fefffbffffffeag15/affffeeg10/"]

/-- Packed bitset 75 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask75 : Nat := sunMask% [
  "g24/77eg17/efffffffff7g12/7fffff7g12/effff7g29/7g23/7g47/7g41/7g35/bffefffffffffefffff",
  "ffefbg21/effbffffffeg11/efffffffffbg36/bffbg15/eg31/efffffbfffefag29/bfffffeg41/efffff",
  "eg11/7fffffeg140/bg23/bg251/eeg58/eg52/7g17/3fffffffffbg25/3g21/3fffff3g13/7g11/bg137/",
  "7feg15/7fef7g15/efffbfffbg45/eg19/bffffffff7g42/bf3f77ffbg14/bff3fffff3g15/eg16/7ff7f7",
  "fffff7g11/7fffff7fffbg23/bfffffff7g18/bffbfffffbg26/bfffff7g28/bg23/bg12/7ff7ff3ff7fff",
  "ff7g32/bff7g139/7g29/7ffffff7g14/7g25/7g18/7g11/7g17/bff3fffffbg35/7g11/7g32/7g11/6eg1",
  "9/7ffbffbg15/bf3ff7fffffeg20/3ffffffff2g17/bffffffffbf77ffff7g18/7fffffbg16/bfffffb7g1",
  "7/7g35/bg17/eg17/bffbfbfeg15/bfbfffffffbg14/bff3fffff7fffffbffag23/bff3fffffeg43/bfbfa",
  "ffffffffefffffeffag37/bg37/eg64/7g23/7g28/bbg22/bg42/ag23/bg10/7g17/77ff7g19/7g47/7g16",
  "9/eg25/7g20/7g12/eg28/7ff7g128/eeg35/efffffbg23/bg23/eg22/7ffff76efffffffff3g11/bbg12/",
  "efffffffff3g12/6g11/bg40/"]

/-- Packed bitset 76 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask76 : Nat := sunMask% [
  "g24/7feg23/efff7g13/eg24/eg254/bg37/ebbg25/bg20/eefffffffffefag22/ag17/7g11/7g53/7g11/",
  "6g23/eg82/bg41/bg251/eg66/eg35/eg26/3ffffffff3bg25/3ff7bg17/3fffff3g10/7ff7g11/bg301/a",
  "f3f7fffbg17/3fffff3ffffeg30/7fffffff7ff7g14/7fbfffffbg12/7g28/b7g40/bbg56/bg206/7g48/7",
  "g22/7g54/3g17/7g23/7g11/7g45/eg19/7fffffbg15/af3g29/3fffffafffff3g23/bfffffff7g11/bff3",
  "fffff6g17/7g11/bg29/bg23/efffffbg23/3ffffffbfbfeg15/bffffffffbbg17/3fffff7ffff6bg28/b3",
  "g51/afag11/efffefag17/bfffffffffeg47/eg117/bg20/7ffbg44/7g23/bg268/eg59/eg161/eg12/7g2",
  "8/ag23/beg35/ag14/7g11/3ffffffffbffbg23/3ffbg10/eg18/bg32/"]

/-- Packed bitset 77 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask77 : Nat := sunMask% [
  "eg23/77g16/efefff7f6g21/77g17/77g28/76ffff76g16/7efffffafbfffffffffefefffaf2fff7ffffff",
  "f7ffffffff7g18/7g16/bfffffb7fbfffefff677g22/bffafffffffffefff7fff6ff77fbf7fffffffff3f6",
  "fff6ffbg11/77fffffeg10/bg35/bffbg15/eg19/efffffffbbffeg41/bg47/eg17/7fffffag74/bbg64/b",
  "g23/bg176/eg38/eg35/eg18/eg23/bg87/3fffffffffbg25/3fffbg13/3fff3g19/7g265/efeg45/af2ff",
  "7ffbg14/bff6g38/7ff7g26/bbf3g23/3g17/7fffbffffbg35/bff7g35/bg13/bfbfffbg15/bg44/bg125/",
  "7g16/7g29/7ffffff7g14/7g44/7g11/7g16/bbff3fffff3g35/7g44/7g11/eeg22/bg18/afbffffffffeg",
  "29/ag17/bffffffffbf777fff6f7fffffffffbfffffe7fffffbg10/efffffff7ffff77g15/67g35/bg16/7",
  "f7g17/7fffbf3g15/3f3fffffffff7g12/bff3g14/bbg22/b7f3fefefeg37/efffffffafafffffffeeffef",
  "ffffag194/bg34/eg30/ag23/bg270/eg25/3g20/7g41/7ff3fffffffefeg21/ebag11/eg15/eeg17/bg11",
  "/abg16/bg11/7fffffeeg41/ag23/bg46/76fff777fffffffff3g11/abg10/eg11/3g13/7g10/bg40/"]

/-- Packed bitset 78 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask78 : Nat := sunMask% [
  "g24/77g22/7feg17/efff77g17/7g35/7g17/7ffffffbf3g14/bff7g11/7ffffffff3g35/bfffff3ffbfff",
  "ffff67g23/bffag13/7ffffff7ffbf7fffffffff3f6fff6ffbg11/7ffffffefffffffffbbg35/bffbg43/b",
  "bffeg89/7g17/7g75/bffffbbg64/bg23/3g251/eeg129/3fffffffffbg13/7g11/3fffbg13/3fff3g19/7",
  "g270/7g11/3bg28/aaf2ff7ffbg14/bg41/7ff7g26/bbfbg23/bg21/bffffbg299/7g35/7g14/7g44/7g11",
  "/7g17/bff3fffffbg35/7g44/7ffbffffffffeeg22/bffbg14/bafbffffffffeg29/abg16/bffffffffbff",
  "fffff6g11/bfffffeffffffbg10/7g12/7g16/67g35/bg17/eg11/bg12/eg16/affffffffbg14/bff3ffbg",
  "11/ag26/7g50/eafafffffffeeffefffefag73/efefffffeg16/bg23/bg17/bg16/bffffffbg23/bffffeb",
  "ffffffff3g25/eg30/ag23/bff3g267/eg99/66eg10/7ffff77ffffffeg21/77g35/7g35/7eg10/7g30/af",
  "fff7g12/efffffbg51/77g10/3bg10/3bg22/3g13/eg10/bg40/"]

/-- Packed bitset 79 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask79 : Nat := sunMask% [
  "g30/67ffef66fffffeefef7e7fef66ffeg11/efeeg16/e76fffffeffffeg18/6fffff6f6g21/afbfffffff",
  "ffefefff2f2g11/3fffffffffbg17/6fffffbfffffffafffffffff7fff7fffeff76g22/3ffaff7ff7fbbaf",
  "af7f2f2ff73fbfabff3fff7f3fafff2ffbg10/676fffa7afffbfffbfffffffff7g33/bfffaffeffeffaefb",
  "fffefefffffffbbffaffffffffaffeg14/eefffbfefffffffag21/7g25/2fffff6fffffag17/6fff3fafff",
  "bf6g15/efffffbfffffffeg31/7g17/7g11/bbg10/b3g29/bffff3bfffffbg26/7g21/bfafffffefffbfef",
  "ffff6g11/afffbf2fffff6g29/ag11/7fffffffff7g21/7f7f7f77ff7ffeffef7eff6f766feff7ff7fff7f",
  "6g20/e6g10/effeg15/7ffffe7g22/e6g16/e2g17/3g47/7g21/3g17/7g17/3fffbg11/3g25/7fffffffff",
  "bg13/efeg27/aaafbfefffeg27/bfafffbfag14/bg11/effeffbg17/77f7g20/77f7f77ffffffbfbf3b3f3",
  "g19/bbbf7g19/b7bfffbfffbffbg14/efffff7g32/affaffaff2ff6ffag11/2ffag32/ag15/efeffeef6g2",
  "6/effeffaffafffef2ffffffffaffffffff6ffbbg22/abffffbffbffbffffffff7f7ffffff77g22/37f3f7",
  "g11/3b3f3fbg15/3fffbf3g19/33g11/bffffff7f7g45/efeffeefffeeefffeeffeg31/eeefffffffeg13/",
  "7g17/7g18/7ff7fffffff7fffff7g15/7g19/7ffffff7g20/7ffffffff7ff7g21/bf3ffffffffbbfbfffff",
  "ffb7bfbff3ffbfffff7g20/3bfffb7ffffbbg46/7g15/efffffff7g65/7f7g15/bg11/aabfbf7fff7fafbf",
  "bfff7fffaebffff2ff3fffbfbfaaff7g13/eabfffffffffbfffbffbffffffff7fffffffff7f7g19/3f3f3f",
  "77g22/b3ffbfffffffbbbf3ffbg11/bbg23/7f7fffffffff7f7g19/ee2f2feeff7fffbfbffeafag15/7f2f",
  "efff2g13/efeg101/bg21/bg65/eag16/eg11/eefffffbg11/affffeag29/77f7fffffff7g11/3b7f3g13/",
  "3f7fffbfffffb3ff3g25/737fff33ffffffffbffbg166/7fff6fbfffbf3fff2g15/7g21/7f7fffbfffffbf",
  "ffafffffffff7f7ffffffff7eg21/67efff77ffffffefff7bafff67effff2g17/bg11/3bg16/bg12/7g40/",
  "bfffffb7fffff7ffff3ffffffbffffbbffffbg29/bg10/6ffffff6g10/3g17/eeffffaeg10/3ffffff7g17",
  "/bg11/7fffffaffffbafffffbg10/"]

/-- Packed bitset 80 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask80 : Nat := sunMask% [
  "g31/7ffeff6fffffeefefff7fef6effeg11/efeg19/6g29/6fffff6f7g21/efbg15/ef3g11/7g27/6g13/b",
  "fffffffff7g34/3ffaff7ff7ffbefafff6ffff77fbfffff7fffff7fefff6ffbg12/6fffbfffffbfffbffff",
  "fffff7g33/bfffbffeffeffaefbfffefeg20/affeg14/eg36/7g31/efffffag17/7fff7fafffff6g15/eg1",
  "3/eg104/bg180/7f7f77ff7ffeffefffffeffffffff7ff7fff7f6g21/6g10/effeg15/7fffff7g22/e6g17",
  "/7g17/7g47/7g21/3g35/3g15/3g25/7fffffffffbg13/efeg28/eefffeg39/bg51/7f7g20/77f7g11/bff",
  "f7fbg20/bff7g19/b7ffffbfffbg23/7g32/affbfffff2ff6ffag11/2ffag32/eg17/efffff6g26/effeff",
  "bffafffff2ffffffffeffffffff6ffbg23/bfffffbffbg11/7f7g30/37f3f7g13/7f3fbg15/3fffff3g19/",
  "33g20/7g121/7g17/7g21/7g13/7g15/7g47/7g11/7g23/7g26/7ffffffff7g26/7g270/7f7g19/bf7fbf7",
  "g35/bbff3g14/bg24/7f7fffffffff7f7g20/e6f6feeff7fffffffffefag15/7f2fefff6g206/ag16/eg11",
  "/effffffbg11/afffffbg29/77g23/7g17/7g10/7ff7g31/33ffffffffbg169/7fffeg11/7g53/efffffff",
  "ff7f7ffffffff7g23/7ffff77g16/67fffff6g29/bg107/bg40/6ffffff7g10/3g17/eeg16/3ffffff7g17",
  "/bg17/bg22/"]

/-- Packed bitset 81 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask81 : Nat := sunMask% [
  "g30/6ffffff6ffffffefff7f7fffeeg16/eeg17/77g29/6fffff6f6g21/afbfffffffffefefff2f2g11/7g",
  "27/7fffffbg17/7fff7ffffff77g22/bffaff7ff7fbbafff7f7f6ff77fbfffff7fffff3fefff6ffbg11/77",
  "fffffbg58/effeffbefbg17/effffffffaffeg19/bg63/6fffffag17/7fffffafffff6g61/7g17/7g24/7g",
  "29/bg178/7f7f7f77ff7fffffff7fffef77fffff7ff7fffffeg20/e7g34/e7g41/3g17/7g47/7g21/3g35/",
  "3g15/3g25/7g267/efffff7g32/bffbfffff2ff6ffag11/3ffag48/efffffef7g32/bffbfffff3g17/7ffb",
  "bg22/bbg19/7f7g33/3f7g11/3fff3fbg15/3fffff3g19/33g20/7g121/7g17/7g29/7fffff7g15/7g26/7",
  "g29/7ff7g23/3g11/bffffffff7fffff7ffffffff7g20/3fffff7g160/bg11/abg10/ag11/aefffffeg10/",
  "aeg17/ag36/7f7g19/3f3fbf7g35/bbff3ffbg11/bbg25/7fffffffff7f7g19/ef2f2feeg12/afag17/2g2",
  "12/bg16/eg11/eefffffbg11/afffffbg30/7g21/3g17/3f7fffbffffff7ff7g26/7ffff33g178/7fffeff",
  "fffff7fff7g63/7f7fffffffffeg21/efeg11/efffffffffefeffffeg17/bg11/bbg70/bffffff7fffff7g",
  "17/bffffbg40/6ffffff7g10/3g17/eeffffag11/3ffffff7g17/bg17/bg22/"]

/-- Packed bitset 82 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask82 : Nat := sunMask% [
  "g122/7fffff7f7g41/7g11/7g27/7g23/7fff7g30/3ffbff7ff7fffffffff7ffff7ffbfebff7fffffffeff",
  "f6ffbg70/bfffaffefffffaffbfffffeg20/affeg19/bg31/7g25/6fffff6fffffag17/6g11/6g104/bg34",
  "/bbg98/7g41/7fffffffff7g21/7fff7f77g14/effeffeff7ff7g27/7g29/7fffff7g22/eg18/7g65/7g21",
  "/3g17/7g17/3g41/7g23/eg30/affbfeg213/7g32/affafffff2ff6ffag14/ag56/7g32/affbfffffbffff",
  "ffffag11/bg23/bg20/7f7ffffff77g22/3ff3f7g13/7f7fbg21/3g19/33g18/7f7g61/efffeg55/7g17/7",
  "g21/7g13/7g35/7g27/7g11/7g23/3ffffffffbffbfffffffbfffbg38/7g68/eg201/7f7g19/7fff7ff7g2",
  "3/3g10/bbfffffbg38/7fffffffff7f7g20/effffefff7g11/ag19/efff2g13/eg125/bg66/bg35/bg17/b",
  "g29/77f7g39/7g10/3ff7g27/7fff33g178/7g15/7g37/7g25/7f7ffffffff7g22/77g22/effffff2g119/",
  "bg11/bfffffbg40/6ffffff7g10/3g18/effffeg11/3ffffff7g17/bg17/bg22/"]

/-- Packed bitset 83 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask83 : Nat := sunMask% [
  "eeg28/67ffff76feffefeefffe6fffe6g12/efff66feg16/7efffffeg21/76ffff76f6g14/76fffff2f3ff",
  "fffffffefeffb2e2fff6fbff3ff7ffffffff3feg16/7efff7g18/7fff67effff7ffff7g18/3ffaff7ff7ff",
  "bafff7feffff7ffbf73ffffffff2f2fff2ffbg10/67ffffffeg22/eg14/bg20/effffffefbg17/effffbff",
  "faffeg21/eg10/bfbg42/3ffffe6ffffe2ffffeg12/7ffffaafffff6g55/7fbfff7fffff777fffffffff7g",
  "11/bbg11/3fbfffffbg21/bffff7g18/7g12/6f6fffff7fffffffff7f7fffbfafffffefffbb7g16/b6ffff",
  "fffffbf2g39/7f7ff7g10/7fbfbff3ffffff6f7f7f7f7g13/3fff2ffffffff7ff7fffeebffffffffbg11/a",
  "beg27/efffffeff7g15/ee7fffef7ffffe7fffffffffbf3g15/eebffeff3g41/7g19/3ffbff7g17/7fff7f",
  "ffffff3ffbbf7ffffffffbffffff3g13/7fffff7g264/eefefffff7fffbffff3g23/bbf3ffaaf2ff6efag1",
  "1/3ffafeg21/efeg15/7ff7ffe6fffffef7fffbg11/6f7ffffffffeg14/3ffe6bbffafb7fff6f7ffbbffff",
  "bg36/7f7g17/bg17/bg14/bffbg17/bg170/7g10/7fff7f77g28/7fffff77ffffffff7fffff7g19/7fffff",
  "f7g17/7ff7ffffffff7ff7fffff3g11/7fffff3fffffffbfffbffffffff7fffff3ffffffff7g20/3g23/7g",
  "11/effffffffbg13/bbg20/bffffffffag29/bffffeeg11/bfbffffffff777fffff7fffffffff3ffbffe7f",
  "effabbfff7fffff2ffaffff7ffffefbfff2fbffffffff66g16/eabeg15/bfffff7fffffeffeffe7f6fffff",
  "7ffffbffff7fff3f3fef7eg11/a3fffffffff6bfbefffffffabbf6ffbg10/eabg25/7feeefeg27/bfbffef",
  "effffafbffeafafffffffeeffefffefag19/eg78/bbg22/bbffffbg11/bg29/eg14/7ffbg14/7ffffffffb",
  "fb3fffff7g19/eeff7ffbg11/affffeg21/7g253/7g13/efffffffff7fff6f3fff3f3fff3g15/efff7fff7",
  "g13/7g25/7f7ffffffff7eg10/7fbff77ffff67afff77ffffffeaffffaeff67effff6fffffffbg21/7bg28",
  "/77g11/bffff7g23/bfafffb2effffeffffbffffffeefffbbefffbg31/bfff77fffe66ffff77fffffffff3",
  "bfffff7feffffffff7efeffaffeffffffff3ffffff3ffffff6afffffffffbg11/77g27/"]

/-- Packed bitset 84 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask84 : Nat := sunMask% [
  "eg29/6fffff7effffefefffff7fffe6g16/66g18/7g29/6fffff6f6g15/efffffafbfffffffffefefff2f2",
  "fff6fffffff7g27/7g23/7fffffeffff7g23/bffaff7ff7ffbafff7ffffff7ffbf7fffffffff3f6fff6ffb",
  "g18/eg65/efbg17/effffffffaffeg21/eg61/6fffff2g17/7fffffafffff6g61/7fffff777fffffffff7g",
  "24/7g29/bg174/7f7f7f7f7g13/7fff6ffffffff7ff7g26/eg35/eg18/eg23/bg87/3fffff7g17/7g11/3f",
  "ffbg17/3g19/7g267/efffff7g38/aff2ff7ffbg14/ag41/7ff7g29/7ffffffffeg14/3ffffffffeffffff",
  "ff7ffbbffffbg38/7g35/bg14/bffbg17/bg170/7g16/7g29/7fffff77g14/7g44/7g11/7ff7g17/7fffff",
  "3g11/bffffffff7fffff7ffffffff7g20/3g23/7g11/eg53/eg34/eg23/777fffff7fffffffff3fffffe7f",
  "fffabffff7fffff2fffffff7ffffeg16/66g17/ag36/7f7g15/7fff3f3fff7g23/7g11/bbbf7ffbg11/bbg",
  "25/7g33/bfbffeg11/eafag17/ag203/7ffffffffbffbfffff7g26/bg11/ag26/7g267/eg13/6fffff3fff",
  "ff3g63/7f7fffffffffeg21/efag11/efffffbfffefeffffeg30/bg28/7g41/bfffffb6fffffeg17/bffff",
  "bg41/7fffff7g10/3g18/effffag11/3ffffff7g17/bg40/"]

/-- Packed bitset 85 in the quad geo6r10neg z certificate. -/
noncomputable def certificateQuadGeo6R10NegZMask85 : Nat := sunMask% [
  "g30/6fffff7fffffefefffffeg21/77g53/7ff7g21/bf3g14/bbf7g11/7ffffffff3g53/7g23/bffaff7ff",
  "fffbag10/7ffbf7fffffffff3f2fff2ffbg18/eg65/efbg26/bffeg83/7fffff3g17/7fffffbg67/7g17/7",
  "g54/bg167/bg28/bfffag17/bg20/abg34/eg18/eg111/3g23/7g11/3fffbg17/3g19/7g273/7ffffffff3",
  "g29/aaf2ff7ffbg14/bg41/7ff7g53/3g17/7ffbbffffbg38/7g35/bg35/bg188/7g35/7g14/7g44/7g11/",
  "7ff7g23/bg11/bg23/7g20/bg23/7g11/eg23/bg29/eg29/bffffeg12/bg28/3fffffeg11/7fffff2g29/6",
  "g54/eff6g19/3ffffffeg11/ag10/6fffefffffffafff6ffbg11/ag26/7g33/bfbffeffffffbfbffeafaff",
  "fffffeeffefffffag98/bg23/bg17/bg47/bg14/7ffffffffbffbfffff7g38/ag26/7g287/bfffffbg74/7",
  "eg10/7g10/6fafff77ffffffefffffbfff77fffffeg29/7bg46/7g23/bfffffbbg23/bffffbg47/7g10/3b",
  "g16/7effffbg11/3g24/bg40/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R10NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R10NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R10NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R10NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R10NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R10NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R10NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R10NegZMask7
private noncomputable def m7c0 : Nat := certificateQuadGeo6R10NegZMask8
private noncomputable def m8 : Nat := certificateQuadGeo6R10NegZMask9
private noncomputable def m9 : Nat := certificateQuadGeo6R10NegZMask10
private noncomputable def m10 : Nat := certificateQuadGeo6R10NegZMask11
private noncomputable def m11 : Nat := certificateQuadGeo6R10NegZMask12
private noncomputable def m12 : Nat := certificateQuadGeo6R10NegZMask13
private noncomputable def m13 : Nat := certificateQuadGeo6R10NegZMask14
private noncomputable def m14 : Nat := certificateQuadGeo6R10NegZMask15
private noncomputable def m15 : Nat := certificateQuadGeo6R10NegZMask16
private noncomputable def m16 : Nat := certificateQuadGeo6R10NegZMask17
private noncomputable def m17 : Nat := certificateQuadGeo6R10NegZMask18
private noncomputable def m18 : Nat := certificateQuadGeo6R10NegZMask19
private noncomputable def m19 : Nat := certificateQuadGeo6R10NegZMask20
private noncomputable def m20 : Nat := certificateQuadGeo6R10NegZMask21
private noncomputable def m21 : Nat := certificateQuadGeo6R10NegZMask22
private noncomputable def m22 : Nat := certificateQuadGeo6R10NegZMask23
private noncomputable def m22c0 : Nat := certificateQuadGeo6R10NegZMask24
private noncomputable def m23 : Nat := certificateQuadGeo6R10NegZMask25
private noncomputable def m24 : Nat := certificateQuadGeo6R10NegZMask26
private noncomputable def m25 : Nat := certificateQuadGeo6R10NegZMask27
private noncomputable def m26 : Nat := certificateQuadGeo6R10NegZMask28
private noncomputable def m27 : Nat := certificateQuadGeo6R10NegZMask29
private noncomputable def m28 : Nat := certificateQuadGeo6R10NegZMask30
private noncomputable def m29 : Nat := certificateQuadGeo6R10NegZMask31
private noncomputable def m30 : Nat := certificateQuadGeo6R10NegZMask32
private noncomputable def m31 : Nat := certificateQuadGeo6R10NegZMask33
private noncomputable def m32 : Nat := certificateQuadGeo6R10NegZMask34
private noncomputable def m33 : Nat := certificateQuadGeo6R10NegZMask35
private noncomputable def m34 : Nat := certificateQuadGeo6R10NegZMask36
private noncomputable def m35 : Nat := certificateQuadGeo6R10NegZMask37
private noncomputable def m36 : Nat := certificateQuadGeo6R10NegZMask38
private noncomputable def m37 : Nat := certificateQuadGeo6R10NegZMask39
private noncomputable def m38 : Nat := certificateQuadGeo6R10NegZMask40
private noncomputable def m39 : Nat := certificateQuadGeo6R10NegZMask41
private noncomputable def m40 : Nat := certificateQuadGeo6R10NegZMask42
private noncomputable def m41 : Nat := certificateQuadGeo6R10NegZMask43
private noncomputable def m42 : Nat := certificateQuadGeo6R10NegZMask44
private noncomputable def m43 : Nat := certificateQuadGeo6R10NegZMask45
private noncomputable def m43c0 : Nat := certificateQuadGeo6R10NegZMask46
private noncomputable def m44 : Nat := certificateQuadGeo6R10NegZMask47
private noncomputable def m45 : Nat := certificateQuadGeo6R10NegZMask48
private noncomputable def m46 : Nat := certificateQuadGeo6R10NegZMask49
private noncomputable def m47 : Nat := certificateQuadGeo6R10NegZMask50
private noncomputable def m48 : Nat := certificateQuadGeo6R10NegZMask51
private noncomputable def m49 : Nat := certificateQuadGeo6R10NegZMask52
private noncomputable def m50 : Nat := certificateQuadGeo6R10NegZMask53
private noncomputable def m51 : Nat := certificateQuadGeo6R10NegZMask54
private noncomputable def m52 : Nat := certificateQuadGeo6R10NegZMask55
private noncomputable def m53 : Nat := certificateQuadGeo6R10NegZMask56
private noncomputable def m54 : Nat := certificateQuadGeo6R10NegZMask57
private noncomputable def m55 : Nat := certificateQuadGeo6R10NegZMask58
private noncomputable def m56 : Nat := certificateQuadGeo6R10NegZMask59
private noncomputable def m57 : Nat := certificateQuadGeo6R10NegZMask60
private noncomputable def m58 : Nat := certificateQuadGeo6R10NegZMask61
private noncomputable def m59 : Nat := certificateQuadGeo6R10NegZMask62
private noncomputable def m60 : Nat := certificateQuadGeo6R10NegZMask63
private noncomputable def m61 : Nat := certificateQuadGeo6R10NegZMask64
private noncomputable def m62 : Nat := certificateQuadGeo6R10NegZMask65
private noncomputable def m63 : Nat := certificateQuadGeo6R10NegZMask66
private noncomputable def m64 : Nat := certificateQuadGeo6R10NegZMask67
private noncomputable def m64c0 : Nat := certificateQuadGeo6R10NegZMask68
private noncomputable def m65 : Nat := certificateQuadGeo6R10NegZMask69
private noncomputable def m66 : Nat := certificateQuadGeo6R10NegZMask70
private noncomputable def m67 : Nat := certificateQuadGeo6R10NegZMask71
private noncomputable def m68 : Nat := certificateQuadGeo6R10NegZMask72
private noncomputable def m69 : Nat := certificateQuadGeo6R10NegZMask73
private noncomputable def m70 : Nat := certificateQuadGeo6R10NegZMask74
private noncomputable def m71 : Nat := certificateQuadGeo6R10NegZMask75
private noncomputable def m72 : Nat := certificateQuadGeo6R10NegZMask76
private noncomputable def m73 : Nat := certificateQuadGeo6R10NegZMask77
private noncomputable def m74 : Nat := certificateQuadGeo6R10NegZMask78
private noncomputable def m75 : Nat := certificateQuadGeo6R10NegZMask79
private noncomputable def m76 : Nat := certificateQuadGeo6R10NegZMask80
private noncomputable def m77 : Nat := certificateQuadGeo6R10NegZMask81
private noncomputable def m78 : Nat := certificateQuadGeo6R10NegZMask82
private noncomputable def m79 : Nat := (sunMask% ["g3600/"])
private noncomputable def m80 : Nat := certificateQuadGeo6R10NegZMask83
private noncomputable def m81 : Nat := certificateQuadGeo6R10NegZMask84
private noncomputable def m82 : Nat := certificateQuadGeo6R10NegZMask85
private noncomputable def m83 : Nat := (sunMask% ["g3600/"])
private noncomputable def m84 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [90900, 235619, 40275, 40771, 9121, 27585, 155146, 40847, 169962, 98, 144237, 129379, 9266,
    103769, 9290, 83099, 100670, 178, 214843, 63183, 242786, 100687, 219474, 9472, 63355, 63320,
    38333, 38306, 261603, 242823, 86261, 33834, 35353, 31084, 22923, 163395, 83226, 230842,
    301651, 265239, 302001, 28345, 240155, 163069, 9692, 214938, 55168, 230624, 143054, 76102,
    164394, 134827, 85337, 206922, 287226, 120084, 183166, 134071, 63856, 131345, 114350, 260730,
    30139, 129468, 1091, 55902, 80804, 54529, 1404, 55709, 127563, 296417, 188671, 64238, 64128,
    213705, 164489, 23157, 49888, 1260, 83461, 31456, 170334, 1081, 134619, 76816, 250452, 196359,
    161565, 247012, 64107, 41341, 76070, 195262, 265263, 76529, 1279, 143117, 261441, 129447,
    56204, 173184, 64331, 240247, 153560, 236601, 164198, 134897, 164590, 82190, 38463, 55755,
    80797, 34293, 197431, 151958, 23522, 302539, 76172, 131680, 1578, 109712, 104448, 41404,
    10380, 28370, 91761, 1052, 23146, 104514, 170303, 22844, 41113, 137627, 3269, 170421, 98808,
    261404, 349949, 2296, 215413, 170568, 1833, 279807, 89745, 34390, 290818, 234979, 1976, 87394,
    232041, 32225, 303293, 83507, 4376, 241269, 128117, 261868, 2088, 152119, 98719, 101190,
    195329, 38834, 57895, 127514, 315120, 127529, 127854, 235791, 121217, 41769, 43267, 173815,
    137400, 13110, 132292, 109885, 102668, 65612, 1708, 34536, 1737, 92574, 226247, 11515, 65170,
    232669, 200215, 33907, 80657, 299527, 1847, 313371, 78071, 171124, 12244, 13008, 84132,
    144262, 147239, 166101, 83791, 133645, 2557, 137473, 88898, 101032, 145916, 261725, 39211,
    48405, 40382, 163493, 215509, 297387, 135093, 278835, 262321, 28587, 121595, 309697, 57966,
    247485, 156575, 306162, 156106, 263271, 78287, 102728, 293896, 32304, 220242, 224378, 177033,
    3026, 114714, 279840, 121871, 67204, 90326, 248723, 36479, 177426, 240853, 323395, 191779,
    115444, 175836, 66352, 243229, 251122, 226271, 188879, 258603, 65747, 243277, 225757, 184190,
    143136, 288940, 165313, 200312, 29017, 65993, 109834, 215535, 232025, 127813, 316763, 307474,
    175714, 296626, 66619, 266092, 250959, 161307, 66672, 31923, 143325, 14323, 58127, 274500,
    36278, 112638, 279814, 66830, 66837, 232708, 223679, 3659, 68518, 216170, 93118, 240294, 3704,
    67756, 106147, 93825, 101760, 49700, 177546, 121697, 173841, 243616, 326528, 106296, 138661,
    165650, 138926, 196841, 225141, 114653, 134284, 43856, 3007, 191996, 53485, 121793, 4048,
    340224, 42738, 78537, 43631, 66215, 111343, 110263, 53210, 4173, 263484, 51596, 252475,
    188743, 243399, 30508, 123182, 203810, 24777, 122687, 285200, 287369, 43689, 138794, 35026,
    48921, 137019, 183685, 15093, 293284, 281494, 14063, 283046, 235847, 59119, 4806, 12165,
    31711, 77341, 243430, 224455, 80942, 11943, 53151, 173518, 284519, 185957, 89006, 203772,
    147363, 293874, 303125, 3614, 192163, 198244, 118214, 77571, 128327, 66879, 148295, 4530,
    143239, 83879, 3782, 54117, 93209, 224081, 115262, 106203, 24598, 3874, 4608, 86097, 121726,
    220236, 210234, 24696, 241369, 13716, 171520, 253115, 123147, 270345, 190321, 231237, 265301,
    221644, 248748, 15058, 29373, 15544, 195543, 49757, 4844, 48971, 30307, 40566, 32154, 89953,
    215746, 137868, 260769, 37711, 106082, 192334, 68550, 324459, 166311, 249493, 87550, 249347,
    154326, 130086, 173870, 309526, 59032, 14762, 112846, 88559, 136288, 155973, 176685, 270128,
    270170, 77050, 118444, 207345, 283163, 215959, 243944, 160736]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [319294, 160771, 348552, 216249, 297770, 347976, 297784, 139108, 307596, 249573, 261960, 307365,
    347998, 161890, 320620, 119629, 144585, 177759, 241072, 358131, 344234, 233103, 342759,
    159884, 241761, 222699, 216322, 190388, 257108, 282405, 148545, 263581, 216370, 331420,
    222739, 240508, 207798, 15900, 233164, 358354, 340808, 296752, 100139, 287419, 69586, 320694,
    171742, 285539, 330428, 88787, 256433, 343066, 356010, 214127, 16168, 209464, 309757, 227336,
    307709, 348608, 360054, 221909, 253736, 16232, 216517, 113177, 335554, 306406, 195615, 257422,
    16351, 44283, 53592, 49092, 259258, 184389, 280064, 182051, 164113, 329389, 157074, 198616,
    209862, 318781, 319394, 116617, 211553, 252494, 16652, 16671, 216783, 212257, 356867, 116777,
    309000, 335585, 227762, 334478, 167585, 327680, 273369, 102297, 298116, 186760, 123391,
    190625, 320886, 352890, 195727, 236357, 335634, 123405, 212401, 86125, 140103, 34621, 134388,
    341222, 268123, 149627, 299719, 296545, 274576, 345101, 308711, 275197, 228078, 326674,
    359451, 143489, 6222, 308810, 271581, 193306, 59577, 44900, 307847, 204472, 342466, 271615,
    71382, 361313, 238906, 363201, 270607, 305381, 208468, 350619, 135505, 224260, 306644, 193679,
    132798, 135528, 84776, 304974, 149903, 232102, 326086, 210515, 193685, 174462, 301768, 128852,
    45657, 7230, 261114, 281912, 325653, 223947, 300346, 288014, 140550, 323723, 228433, 272547,
    162162, 324524, 87996, 179026, 343261, 298431, 220844, 285916, 348771, 323121, 347796, 290452,
    144643, 150115, 176020, 288146, 86150, 254506, 193937, 18152, 326744, 187191, 217740, 174609,
    289782, 297027, 26628, 84919, 217806, 303678, 268691, 212821, 334080, 346060, 316522, 258161,
    343301, 124702, 124710, 202929, 251021, 296585, 184066, 327448, 311592, 317751, 7857, 96249,
    46304, 308088, 141097, 363897, 228837, 335013, 363029, 150557, 286144, 359137, 320458, 324832,
    7900, 236966, 282826, 324723, 308148, 79652, 311294, 61217, 352320, 8259, 205964, 311304,
    308202, 143752, 350262, 205000, 61496, 346691, 277344, 282246, 323181, 239475, 332737, 364173,
    334672, 8673, 141365, 319061, 314601, 35441, 315894, 19640, 128971, 358249, 46958, 85026,
    169018, 47029, 269297, 340082, 313531, 133119, 356941, 73493, 49242, 352824, 135817, 351272,
    174930, 321171, 234297, 296048, 153879, 317884, 130823, 336754, 176124, 180093, 145803,
    245975, 331281, 277583, 234327, 324282, 136440, 361348, 221209, 350346, 279577, 326890,
    301415, 180156, 205264, 313599, 269418, 348119, 218652, 265666, 79949, 129011, 136452, 351302,
    304661, 191117, 358450, 62226, 324046, 137084, 142008, 197492, 239744, 274287, 330121, 74067,
    119451, 180356, 333191, 62312, 126251, 351486, 266581, 319772, 240757, 97808, 296269, 356243,
    224299, 47430, 175095, 352661, 255453, 74473, 30807, 269708, 133292, 288757, 269735, 142370,
    246557, 74672, 266633, 299185, 74719, 288822, 223331, 126615, 199767, 214582, 237620, 27223,
    360922, 342040, 108995, 223388, 299252, 194908, 27259, 316072, 219136, 322754, 240018, 255771,
    275833, 275660, 248587, 102145, 286727, 195052, 326320, 213621, 219239, 80081, 358268, 188430,
    181161, 265730, 111822, 335439, 142788, 360845, 269798, 75060, 33451, 304906, 175304, 196176,
    49391, 75197, 293096, 133506, 188507, 130995, 246820, 182986, 279651, 169890, 219349, 103746,
    343707, 49862, 210606, 102185]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [37172, 75376, 27516, 22290, 9076, 29825, 63118, 75458, 82, 54811, 22282, 29847, 75473, 103794,
    80193, 27473, 91397, 29874, 119824, 231396, 144830, 119849, 22604, 31036, 232005, 91441,
    27663, 50909, 40851, 22664, 76193, 326, 129882, 53924, 119949, 40914, 54877, 113784, 34835,
    34794, 91437, 704, 235928, 85428, 85835, 35526, 133629, 88410, 22692, 184824, 297361, 294832,
    232504, 197262, 80373, 9950, 86811, 242983, 211017, 152857, 309381, 10678, 203580, 98459,
    80264, 27620, 50823, 38389, 23629, 183865, 222249, 305895, 109556, 80754, 120556, 176310,
    315095, 184614, 237272, 120507, 441, 215170, 55792, 28447, 279040, 38544, 31400, 215127,
    37329, 102515, 104486, 89411, 779, 10533, 164695, 136673, 28132, 104951, 28034, 23352, 1419,
    100944, 164687, 56168, 37942, 41215, 30195, 64034, 82233, 114151, 165214, 321792, 175593,
    147000, 161573, 100023, 29103, 13679, 171494, 31289, 38710, 188683, 243248, 137979, 171053,
    54652, 261843, 322979, 98695, 11290, 131508, 203332, 121148, 12012, 53404, 222571, 3669,
    34579, 123042, 224208, 23792, 238225, 138311, 118140, 191749, 263423, 173902, 84403, 4327,
    181893, 101414, 23672, 51139, 230893, 100964, 219592, 55817, 84077, 56073, 56178, 183207,
    165175, 2194, 164832, 219758, 41522, 65196, 117950, 117972, 65704, 53079, 160568, 286884,
    243772, 162684, 222045, 25261, 56902, 56417, 173441, 57057, 81295, 207146, 31769, 263249,
    215338, 236008, 112184, 236885, 166769, 130051, 32280, 177269, 159425, 101623, 39404, 240394,
    115108, 132384, 155927, 200943, 258778, 226894, 267384, 250321, 248922, 93077, 3624, 339094,
    13448, 4564, 130379, 78473, 4038, 198311, 66965, 301689, 53198, 147407, 118340, 131466,
    128569, 41888, 253347, 177056, 147429, 338094, 14871, 305911, 270334, 278738, 66411, 297565,
    43065, 118152, 58668, 3195, 14163, 347198, 299554, 99106, 94287, 192539, 184705, 227145,
    342285, 69259, 235167, 263532, 272375, 161356, 161988, 341075, 103060, 289834, 338823, 202917,
    314170, 358212, 96503, 245695, 168818, 334546, 8543, 322948, 172288, 322593, 280924, 359575,
    300018, 290378, 175527, 262096, 351556, 160445, 218608, 206907, 263077, 108803, 305183,
    108831, 305189, 108891, 109024, 355502, 189915, 74912, 364333, 338025, 75082, 200055, 188478,
    260662, 75234]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [54783, 75396, 83134, 33569, 214828, 251510, 206052, 252536, 221455, 75858, 54393, 22369, 9244,
    63258, 48196, 55390, 49496, 103405, 63898, 900, 10731, 80245, 75703, 214967, 98582, 64513,
    260706, 105086, 34854, 27852, 215139, 91040, 91935, 37955, 55315, 137992, 51378, 146891,
    185875, 181510, 99653, 181446, 58026, 58234, 89041, 143266, 290187, 94073, 220372, 148442,
    148599, 325965, 234146, 53826, 337435, 21886, 297293]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [37184, 22350, 22369, 75396, 33569, 214828, 83134, 136613, 48196, 221455, 248695, 30034, 63258,
    219682, 214893, 63898, 54393, 80231, 75703, 50846, 214967, 37955, 10885, 98436, 63523, 10220,
    248716, 10731, 55390, 22576, 10144, 56120, 101401, 34854, 55959, 76419, 153575, 76260, 55315,
    41137, 146891, 275283, 57105, 185594, 12485, 165561, 215743, 181446, 58026, 153800, 250477,
    153207, 195376, 81456, 89041, 143266, 220372, 216267, 262779, 44332, 72775, 50051, 347313,
    9033, 337435]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [54783, 90916, 83134, 214828, 54795, 251510, 206052, 37565, 75858, 22369, 33569, 9244, 248695,
    48196, 221455, 75746, 103405, 22612, 307411, 10885, 129496, 105086, 91935, 64513, 37955,
    35321, 11864, 75874, 91040, 153575, 76458, 137992, 185875, 114231, 220052, 336786, 181446,
    58026, 58234, 72773, 9033, 142842, 313202, 21886, 126804, 297293]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [90916, 164240, 75396, 214828, 251510, 48196, 222150, 9441, 75858, 191589, 9245, 214893, 63523,
    54393, 104113, 99559, 30034, 248695, 221455, 75703, 75746, 614, 10865, 37955, 219682, 76419,
    152018, 10885, 316182, 11864, 75874, 41312, 114171, 153575, 76458, 243107, 28859, 336786,
    275283, 12485, 181446, 66273, 68200, 220372, 69422, 254695, 72773, 360788, 332867, 169065,
    9033, 341425, 142842, 21886]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7c0 : List Nat :=
  [75376, 27516, 22282, 63118, 75396, 82, 27473, 80193, 29847, 54840, 22861, 91397, 144830, 48196,
    33545, 164240, 9245, 119849, 29874, 104113, 80231, 50909, 127272, 214893, 9443, 27620, 119949,
    704, 9356, 33567, 34794, 91445, 326, 63244, 75703, 40914, 129882, 22772, 98459, 63387, 85428,
    219453, 232504, 9227, 30034, 9328, 31231, 35551, 88410, 163382, 235928, 55294, 136613, 9779,
    63523, 120004, 38389, 9950, 54393, 31095, 242966, 50823, 614, 10144, 35534, 10107, 31152,
    63721, 248695, 242983, 214913, 103496, 144453, 305895, 76608, 23286, 219682, 223570, 23629,
    40319, 821, 240228, 10220, 120556, 10678, 305259, 222249, 38544, 87370, 248716, 30085, 279040,
    37329, 28034, 153575, 64034, 89411, 11025, 120506, 767, 243107, 102515, 85835, 38710, 55959,
    23672, 51139, 164687, 1218, 120428, 345738, 10885, 80586, 326510, 130407, 81191, 146597,
    38591, 104951, 101414, 23352, 51056, 55792, 111583, 144859, 188683, 56178, 176310, 89374,
    165214, 101010, 161092, 170628, 66519, 65350, 163320, 83492, 247391, 54623, 161573, 98695,
    215338, 181665, 135125, 153480, 76736, 32453, 133760, 23800, 118140, 340127, 81456, 177103,
    315160, 58668, 14135, 181893, 34854, 113793, 152018, 30195, 114151, 165175, 2194, 159039,
    54652, 232687, 266407, 225082, 192096, 308650, 166066, 236286, 90037, 92733, 31726, 101524,
    102871, 261286, 120812, 197809, 41676, 177212, 232421, 203665, 137774, 51470, 240826, 275283,
    188709, 235772, 247165, 11290, 81320, 203332, 196963, 29076, 127831, 12012, 57185, 317114,
    102688, 90110, 32278, 111184, 134015, 290809, 77031, 192149, 222571, 186045, 161688, 243572,
    14535, 223443, 68745, 131543, 13630, 53198, 147407, 171494, 68785, 153947, 303419, 128569,
    147704, 52121, 171590, 172847, 278738, 77780, 58568, 68865, 207331, 24933, 220372, 114964,
    123305, 43065, 56120, 76419, 10084, 213730, 183207, 80822, 48502, 77252, 137652, 321792,
    215232, 155650, 155851, 287263, 272823, 65704, 28859, 147069, 295075, 207214, 236853, 243412,
    144899, 43135, 162684, 147117, 56417, 173441, 51864, 104853, 81295, 42281, 114326, 201457,
    131508, 109844, 263249, 226399, 112184, 12485, 166769, 215389, 130051, 42425, 198160, 101623,
    286876, 115108, 289259, 132384, 200943, 258778, 176554, 238296, 92320, 163098, 248922, 104031,
    14471, 226577, 148270, 34571, 13448, 135288, 78473, 173578, 206478, 123042, 238225, 67070,
    263103, 263423, 68200, 186295, 192217, 39619, 14871, 34017, 12795, 305911, 203443, 32074,
    270334, 284867, 28671, 34401, 177164, 225173, 215951, 3157, 166669, 135352, 160693, 133840,
    77924, 299554, 343055, 99106, 227074, 184705, 177820, 69422, 227256, 94538, 341075, 139595,
    349955, 178209, 26077, 192887, 233331, 240582, 70897, 289317, 348361, 351856, 346006, 182332,
    189441, 210353, 204484, 59640, 228154, 135484, 291919, 210462, 208609, 195752, 140448, 344536,
    360139, 236415, 362030, 71961, 289648, 273667, 175505, 18045, 99298, 45838, 140657, 86171,
    150233, 195833, 204736, 158080, 174607, 217760, 79408, 46216, 310592, 26697, 150315, 194012,
    168500, 295758, 202917, 153959, 254695, 72775, 96268, 273996, 214406, 61096, 168772, 361282,
    326316, 290378, 205144, 353955, 33149, 306079, 281053, 354610, 163972, 350355, 218608, 206899,
    9033, 296111, 274227, 337382, 329651, 218702, 62129, 269532, 113385, 108803, 288848, 359842,
    352448, 322709, 343652, 108891, 260598, 260639, 80037, 296321, 199920, 355502, 188342, 340693,
    360144, 142842, 188478, 321638, 219317, 188534, 75234, 136111, 133580]
private theorem eq7c0 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, 1, -4) (1, 1, 0) c7c0
  = m7c0 := by decide +kernel
private noncomputable def c7c450 : List Nat := [49448,256186,229905]
private theorem eq7c450 : m7c0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, 1, -4) (1, 1, 0)
  c7c450 = m7 := by decide +kernel
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, 1, -4) (1, 1, 0) (c7c0
  ++ c7c450) = m7 := (fastChain eq7c0 eq7c450)
private noncomputable def c8 : List Nat :=
  [37172, 41, 9076, 22290, 29825, 34170, 75458, 231396, 22350, 82106, 75473, 119824, 103794,
    22649, 242802, 113821, 184824, 22604, 297361, 10731, 49496, 63258, 183865, 10903, 55390,
    232005, 98436, 53924, 232540, 225844, 104486, 37942, 10051, 55315, 13679, 441, 1419, 31448,
    185132, 31643, 175593, 147000, 181446, 177056, 478, 80754, 103992, 23591, 215139, 75826, 1603,
    160527, 161264, 243248, 43116, 117972, 53079, 286884, 243772, 222045, 322979, 202591, 202518,
    240394, 66776, 84205, 14456, 213793, 42672, 198311, 224208, 42712, 118340, 41888, 34877,
    114993, 342285, 172288, 222100, 19508, 108831, 318438, 255655, 199873, 307222]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [41, 75438, 29825, 22290, 82018, 50734, 34170, 52, 214863, 82106, 119996, 248687, 22350, 34285,
    113821, 377, 33629, 109598, 22649, 40985, 242802, 80244, 75749, 441, 98436, 196707, 478,
    196747, 55390, 252537, 232540, 225844, 101072, 31448, 103794, 127161, 63258, 131706, 31322,
    23591, 104486, 86879, 10051, 219576, 315095, 185132, 31350, 253300, 91133, 66273, 177056,
    32132, 22509, 252683, 56213, 101401, 55974, 103992, 75826, 104424, 41215, 82379, 243248,
    225062, 176455, 284175, 3391, 261480, 101551, 222045, 11667, 38806, 65503, 202591, 147770,
    11908, 202518, 275853, 99749, 307540, 25631, 181552, 89012, 51494, 36030, 78374, 272871,
    42672, 130002, 42712, 220298, 114993, 171884, 291492, 358525, 321767, 293675, 222100, 19508,
    350534, 318438, 29657, 199873]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [37172, 9076, 90916, 22290, 54811, 34170, 75458, 231396, 33629, 119824, 22692, 63258, 91437,
    86811, 191589, 214863, 232005, 377, 184824, 297361, 76415, 170143, 221455, 197262, 232540,
    183865, 196747, 22604, 53924, 137247, 136673, 37942, 29103, 13679, 441, 1637, 104486, 184614,
    779, 176455, 175593, 147000, 32484, 78616, 4327, 80754, 100944, 222235, 41312, 56168, 1603,
    170388, 82233, 315095, 31400, 215127, 64804, 161264, 2213, 243248, 117972, 67603, 286884,
    243772, 322979, 65935, 336461, 11730, 50381, 336786, 11864, 81328, 240394, 213793, 106391,
    118340, 119781, 41888, 177056, 146046, 32563, 13979, 66411, 3195, 94287, 115651, 342285,
    289834, 316580, 172302, 169065, 237499, 108831, 341425, 255655, 199873, 189915, 313202]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [37172, 41, 22290, 35277, 34170, 75458, 52, 119824, 82106, 22350, 33629, 76193, 214863, 129928,
    109598, 40985, 127161, 184824, 297361, 76415, 196747, 252537, 98436, 86879, 37942, 315095,
    86356, 13679, 37844, 80244, 22604, 441, 10051, 176455, 120818, 202518, 14456, 66273, 56213,
    55974, 23591, 75826, 104424, 31335, 219576, 109976, 160527, 41137, 1715, 243233, 243248,
    67603, 65935, 50381, 122112, 307540, 25631, 272871, 130002, 106391, 224208, 42712, 41888,
    220298, 66411, 114993, 115678, 171884, 154654, 202869, 326790, 293675, 338315, 245617, 172302,
    222100, 350534, 356960, 61768, 237534, 199873, 307222]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [37172, 54783, 75376, 27516, 22300, 90916, 9076, 54795, 63118, 75458, 82, 221455, 37565, 144830,
    119849, 232005, 9244, 27663, 27473, 91441, 80193, 119824, 22612, 231396, 75629, 34835, 31036,
    63387, 22692, 31095, 129882, 75858, 297361, 211017, 251585, 119949, 242983, 152857, 275221,
    248695, 309389, 305895, 10385, 235954, 137233, 215127, 129928, 75746, 441, 183865, 129496,
    10533, 82266, 170143, 172831, 37329, 76574, 315095, 76458, 185132, 1637, 105086, 100944,
    63967, 64353, 55792, 230893, 41316, 23899, 30195, 89411, 31289, 225844, 136673, 104951, 56237,
    87362, 81028, 91040, 219592, 63798, 236622, 91732, 137979, 257354, 77270, 220052, 51239,
    147000, 11290, 114326, 100023, 11868, 77428, 137570, 159425, 267563, 155927, 14871, 114809,
    315161, 171590, 13904, 4327, 75874, 28034, 159014, 23043, 248904, 100964, 55817, 134935,
    56168, 241175, 91935, 82233, 10090, 64804, 1715, 161264, 321792, 98786, 41522, 226273, 98653,
    265345, 66494, 232687, 235032, 261843, 243772, 121358, 28238, 65935, 56902, 56417, 102922,
    37931, 137739, 201628, 336786, 81297, 131508, 236008, 172755, 81328, 112184, 104732, 104751,
    53404, 102679, 130051, 177269, 39404, 164066, 177287, 77031, 176554, 94173, 250321, 58234,
    130542, 3669, 315202, 226447, 78354, 147974, 66882, 177103, 28644, 305911, 203443, 270334,
    283150, 284867, 38118, 13894, 290170, 156463, 122714, 177441, 152284, 58568, 90391, 251101,
    130564, 38209, 162561, 66411, 297565, 290419, 42000, 59134, 57608, 118152, 165133, 99106,
    94287, 237754, 115651, 207603, 241729, 235167, 107066, 251917, 103060, 289834, 187400, 284454,
    72773, 61671, 97259, 47274, 126031, 351556, 218608, 206907, 9033, 311496, 9052, 282723,
    248529, 74912, 281403, 360144, 142685, 142692, 332330, 47911, 142772, 339665, 142842, 188478,
    313202, 21886, 48044, 355296, 342709, 151895, 98319]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [29825, 54811, 103794, 22282, 22369, 206052, 34794, 28102, 27620, 127231, 75473, 91437, 251510,
    98459, 38544, 31400, 40914, 232504, 113784, 307411, 103405, 10512, 708, 164695, 164687,
    104486, 37955, 120556, 114151, 10885, 64447, 161573, 127347, 38710, 10125, 215170, 226168,
    153575, 41215, 64034, 56073, 82378, 183207, 155783, 156036, 137992, 51743, 65204, 184905,
    302071, 101595, 31769, 121148, 185948, 12509, 12039, 231464, 122061, 222571, 3624, 93777,
    317297, 81530, 278738, 15087, 81614, 84403, 293225, 340279, 341075, 32723, 290378, 245790,
    305723, 355401, 355502, 255835, 260662, 337469]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [54811, 22282, 50909, 164240, 54877, 34794, 48196, 27620, 38544, 91437, 40914, 85322, 98459,
    704, 31400, 113784, 99559, 30034, 232504, 127347, 164687, 104486, 153575, 120556, 10885,
    65204, 247391, 336461, 161573, 32484, 84403, 181893, 85835, 164695, 38710, 38591, 215170,
    111583, 76419, 114151, 183207, 2194, 165214, 177212, 11730, 203665, 302582, 31769, 12485,
    231462, 200943, 132157, 317297, 278738, 90426, 342285, 69259, 340279, 341075, 187452, 96105,
    153959, 290378, 169065, 141757, 355502, 260662, 75234, 133580]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [54811, 114053, 100702, 246912, 40894, 75725, 28102, 206054, 127231, 197691, 75473, 143019,
    91437, 113784, 103405, 188594, 249233, 10516, 85322, 109636, 31594, 243242, 32271, 115580,
    127346, 10125, 226168, 55635, 76443, 53039, 56073, 262531, 114151, 64447, 155783, 11471,
    51743, 65204, 282986, 177212, 336461, 173441, 302071, 31769, 12485, 12509, 231464, 163556,
    122061, 200943, 316359, 81530, 89081, 15085, 81614, 57544, 136793, 77147, 68950, 94295,
    233183, 32723, 187452, 354584, 292517, 305723, 49261, 141757, 180097, 355401, 260662, 337469,
    98230, 48107]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [114053, 164240, 246912, 49485, 28102, 48196, 40894, 127231, 143019, 27622, 50260, 131606,
    10405, 85322, 98459, 27961, 170278, 131706, 10966, 10512, 23193, 99559, 30034, 56120, 10125,
    135066, 31594, 64447, 243242, 127542, 127346, 38710, 38591, 215170, 226168, 104373, 53039,
    206086, 11471, 312992, 336461, 101595, 12485, 12509, 163556, 12632, 200943, 32484, 316359,
    67236, 81530, 67266, 115580, 15085, 136793, 291126, 253553, 350039, 96105, 153959, 169065,
    354584, 292517, 305723, 37800, 180097, 48107]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [37172, 22290, 90916, 63118, 75458, 82, 164225, 164240, 48196, 91397, 221455, 33629, 9245,
    99559, 85322, 30034, 129882, 9328, 54877, 9441, 119824, 214893, 144830, 9506, 27622, 326,
    119849, 76193, 136154, 104113, 134879, 129928, 85523, 35551, 50260, 297365, 40894, 242983,
    82200, 241990, 248695, 251585, 9219, 50240, 86811, 556, 134841, 146692, 135060, 37598, 129517,
    275221, 111505, 23629, 23193, 313287, 614, 23899, 315095, 38544, 191589, 219453, 85428, 441,
    162340, 225844, 41312, 153575, 219682, 98459, 131706, 127542, 87370, 23278, 767, 104951,
    223587, 257064, 232504, 56120, 38591, 249233, 63967, 89578, 185132, 223615, 165214, 103496,
    1637, 136673, 104930, 111583, 86879, 231692, 76419, 31335, 37942, 76574, 971, 146803, 130390,
    1715, 105097, 321792, 98786, 171053, 175593, 137570, 248904, 64804, 48502, 2213, 137652,
    154222, 272823, 54652, 203665, 336786, 12485, 12012, 68628, 249517, 89818, 219897, 52123,
    14871, 177103, 146046, 56237, 101414, 55792, 120428, 152018, 188683, 161264, 219758, 210615,
    265345, 155699, 67603, 219789, 65935, 103867, 275283, 147329, 201457, 81320, 320539, 317103,
    203332, 65560, 81328, 241246, 252752, 104732, 112522, 135125, 13470, 221802, 132047, 210641,
    203430, 41824, 177599, 210866, 243903, 159584, 4731, 106391, 13679, 238225, 41888, 118140,
    230007, 68200, 32484, 14924, 32074, 270334, 283146, 42913, 84380, 177441, 67355, 171650,
    32563, 13983, 156542, 220372, 67496, 50998, 170981, 55817, 82233, 80822, 98782, 155621,
    197727, 92632, 287263, 28944, 235052, 249096, 201628, 51864, 11832, 197760, 121512, 38830,
    114326, 29084, 112184, 166769, 42425, 122017, 242319, 177269, 271174, 290809, 152128, 163504,
    77031, 276495, 226403, 12632, 24580, 192151, 161688, 13448, 147974, 161746, 57384, 231800,
    234958, 260881, 39055, 221832, 94193, 226478, 192188, 115270, 146005, 52028, 67978, 114605,
    58556, 211882, 48623, 148135, 13630, 176627, 224208, 207283, 24083, 23792, 166424, 303419,
    78574, 147687, 81456, 66273, 147715, 192217, 14884, 339792, 32527, 284867, 230132, 34401,
    290170, 67266, 132528, 290913, 90391, 106801, 213767, 209827, 162561, 66411, 247660, 123305,
    90426, 59134, 133840, 176739, 43065, 25035, 94240, 115651, 115678, 291126, 340279, 161988,
    110475, 99146, 212086, 253666, 314834, 5216, 167131, 317522, 320730, 331958, 350068, 300741,
    362510, 192804, 349955, 238652, 346556, 207963, 304131, 253879, 70266, 223911, 100468, 44439,
    182177, 334623, 275408, 291406, 118639, 313097, 107610, 187400, 293675, 96105, 153959, 136392,
    338315, 72773, 205790, 324747, 150695, 168772, 351831, 316580, 73130, 168865, 141336, 84981,
    294470, 134456, 91334, 169065, 205144, 97091, 162509, 237499, 20144, 97259, 284832, 61781,
    237534, 180097, 321213, 218608, 9033, 53859, 126276, 151320, 328525, 311388, 281300, 353348,
    135893, 270089, 27162, 175145, 199687, 113507, 194829, 260540, 213481, 359842, 341425, 199873,
    322744, 181055, 74912, 142772, 339665, 113640, 195076, 142823, 142842, 313202, 256107, 133580,
    49448]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [75376, 27516, 9076, 22282, 27473, 29874, 214863, 232005, 91445, 22604, 22692, 34835, 197262,
    88410, 137247, 80193, 50909, 75703, 63387, 53924, 152857, 54393, 10678, 196747, 119949, 33567,
    40914, 31095, 232540, 231396, 75746, 184824, 120556, 183865, 704, 214913, 63721, 63798,
    243107, 170135, 82266, 34794, 127347, 38710, 51056, 164687, 241175, 76458, 316182, 31400,
    65210, 161573, 29103, 28034, 51139, 100944, 1218, 230893, 56168, 30188, 10220, 10865, 28447,
    127704, 89411, 215127, 37329, 41522, 226273, 232687, 121358, 147000, 100023, 215338, 315161,
    58668, 4327, 181893, 75874, 34854, 23352, 23043, 30195, 64034, 184614, 10533, 2194, 77252,
    215232, 215248, 64883, 211297, 65704, 76931, 286884, 243772, 56902, 56417, 137739, 137774,
    173441, 11290, 207146, 131508, 263249, 226399, 236241, 130051, 32278, 66110, 200943, 213793,
    78473, 53198, 118340, 128569, 28644, 132157, 38118, 58568, 68865, 290419, 118152, 14163,
    99106, 94287, 161880, 223785, 184705, 69422, 263532, 341075, 84555, 289834, 187452, 206894,
    313141, 349189, 335908, 163972, 351556, 206907, 282723, 355502, 340693, 360144, 142685,
    142692, 188478, 188534, 75234, 142943]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [75376, 27516, 22355, 29847, 30934, 52, 22282, 34170, 27473, 27503, 246911, 214863, 91445,
    22861, 88410, 63387, 50909, 235928, 31095, 9779, 120556, 10678, 86319, 34794, 103785, 63721,
    196747, 119949, 127272, 37226, 214913, 109978, 37329, 31047, 358, 35534, 34809, 120247, 51139,
    164683, 1291, 161573, 51056, 1218, 10220, 127704, 219576, 345738, 243107, 161040, 41522,
    176455, 232687, 230033, 127492, 215338, 220298, 315160, 58664, 33567, 224314, 55959, 215140,
    23352, 113793, 76040, 1433, 64034, 77252, 155650, 65196, 65704, 147117, 137774, 235772,
    263249, 11908, 315195, 102688, 32278, 200943, 68745, 173543, 114686, 123042, 32453, 171494,
    29240, 128569, 203443, 171590, 38118, 172847, 177164, 77780, 58568, 68865, 114964, 343055,
    223785, 263532, 262778, 227256, 272375, 341075, 192887, 16422, 248374, 356960, 163972, 322709,
    361105, 355502, 360144, 188478, 88836, 75234, 49433, 256186]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [75376, 27516, 54795, 30934, 22456, 37565, 48181, 232005, 91445, 49485, 75629, 28102, 22664,
    143019, 27663, 119995, 22694, 137233, 197262, 152857, 103785, 80193, 119949, 231396, 53924,
    31095, 127231, 10966, 63387, 75746, 183865, 112045, 37329, 10385, 82266, 358, 134933, 10901,
    206086, 63721, 57643, 230893, 53039, 243107, 170135, 316182, 64706, 215127, 38710, 100944,
    63798, 236622, 28447, 76458, 10533, 226273, 257354, 121358, 207146, 315161, 127928, 105086,
    75874, 81028, 159014, 23053, 219923, 1291, 89411, 184614, 10289, 11471, 65704, 232687, 235032,
    132231, 76931, 243772, 56902, 153268, 137739, 42231, 316992, 315195, 104751, 11990, 164066,
    177287, 155927, 242131, 315202, 185759, 68064, 53198, 118340, 249420, 138273, 78555, 153291,
    216095, 36425, 278006, 316359, 203443, 38118, 81530, 122714, 24903, 132573, 58568, 68865,
    115580, 105853, 118152, 192416, 94287, 211464, 156826, 253553, 350039, 251917, 84555, 289834,
    198874, 313141, 349189, 305723, 126031, 322709, 361105, 181109, 188478, 142943]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [75376, 22355, 52, 30934, 257010, 22456, 27503, 91445, 48181, 214863, 22861, 260, 28102, 49485,
    246931, 235928, 37226, 9963, 103785, 215075, 86319, 127272, 154053, 206086, 196747, 75746,
    34794, 214913, 33567, 63244, 63445, 188630, 57643, 127704, 190036, 215127, 31047, 51056,
    230893, 10220, 87095, 184610, 10289, 64706, 358, 105086, 23817, 113793, 100944, 1433, 38767,
    160500, 243107, 161040, 37329, 10385, 215248, 24326, 226273, 176455, 111111, 262156, 25260,
    127492, 316992, 92268, 11990, 236241, 220298, 315161, 120247, 75874, 215140, 23053, 222235,
    219923, 109978, 238009, 155650, 257354, 290798, 207146, 11908, 315195, 136596, 201645, 15260,
    240845, 276223, 177287, 242131, 68745, 173543, 263401, 249420, 66980, 115363, 138273, 196856,
    153291, 36425, 278006, 181610, 177160, 106663, 58568, 68865, 207331, 181848, 343055, 192416,
    223785, 361150, 295235, 227256, 350039, 16422, 346579, 201838, 355695, 244484, 289834, 8469,
    310313, 335908, 356960, 130838, 163972, 361105, 235461, 136111]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [52, 75438, 102194, 63118, 27503, 164240, 155146, 246911, 169962, 91397, 22861, 91419, 119849,
    131578, 127272, 33567, 178, 198, 136154, 214863, 37844, 260, 9328, 63244, 85322, 33629, 9288,
    169970, 28102, 202236, 219419, 100687, 91445, 33545, 9356, 34794, 34836, 131706, 252537,
    219453, 76193, 9419, 31322, 130026, 63339, 127325, 82058, 441, 31084, 235928, 326, 63752,
    35551, 9584, 9963, 23022, 301661, 41065, 9700, 214913, 242966, 274763, 219490, 607, 162340,
    31294, 137231, 224314, 56120, 51709, 87370, 206922, 63445, 23664, 76816, 109978, 219923,
    143117, 127457, 55346, 127375, 64331, 155067, 76808, 55806, 111583, 86879, 203580, 161565,
    296417, 111505, 190036, 64224, 120286, 767, 243107, 196747, 38544, 38469, 112001, 37329,
    248695, 39146, 76415, 129517, 41129, 104951, 135060, 24298, 222235, 104424, 38767, 1091,
    10220, 23278, 56178, 315095, 109673, 27902, 129447, 51056, 100960, 223587, 114151, 100797,
    275100, 971, 103496, 55711, 170981, 113793, 64478, 231692, 164668, 155289, 248904, 48364,
    1035, 153575, 170388, 181477, 238009, 191824, 23786, 215509, 188709, 247165, 38830, 11290,
    266024, 203850, 80822, 117898, 165214, 215248, 154222, 24326, 65180, 238029, 155699, 165275,
    221564, 323046, 183220, 137774, 51846, 137802, 65458, 247130, 275283, 235772, 42271, 130350,
    195329, 11908, 118051, 65560, 262321, 29084, 42336, 101244, 92268, 243203, 281782, 77221,
    92022, 165141, 105097, 137652, 311882, 171053, 117917, 257354, 262267, 80657, 326510, 81179,
    293947, 30226, 200312, 41676, 230033, 38806, 121965, 42281, 81320, 215338, 340158, 202510,
    252752, 137402, 236241, 53403, 242122, 39345, 15194, 14269, 88992, 31923, 293896, 29127,
    186177, 66822, 236318, 83867, 143211, 3625, 243572, 77579, 260881, 131431, 165585, 240423,
    112725, 306012, 226478, 166857, 210866, 43887, 132595, 13966, 90374, 248750, 15575, 4307,
    28693, 92566, 321792, 98808, 176455, 340411, 65734, 284175, 64913, 266407, 23642, 171124,
    192096, 162410, 236286, 66519, 143144, 146951, 86385, 65350, 272904, 102871, 121328, 43135,
    65824, 28238, 271139, 92811, 56574, 109844, 102688, 122897, 138449, 99749, 290801, 307540,
    276495, 238088, 279814, 145943, 159487, 14440, 66879, 13448, 67756, 98741, 215991, 91102,
    249501, 3888, 215567, 200371, 148111, 225149, 114653, 2939, 223443, 42672, 4710, 110251,
    106430, 23792, 66273, 147725, 12795, 146046, 32074, 67303, 67355, 152280, 171650, 32563,
    156542, 138320, 165092, 237341, 12896, 166669, 181848, 247660, 4840, 43065, 155650, 215425,
    101166, 134209, 215971, 258110, 56323, 78102, 143285, 101524, 88898, 51796, 56936, 331391,
    15205, 135029, 240845, 25589, 102728, 130527, 181552, 15331, 148270, 57399, 253029, 203430,
    122992, 258820, 232755, 165650, 235829, 335499, 175805, 112821, 257927, 210234, 211906, 53485,
    32453, 133760, 220298, 78566, 118140, 295000, 166461, 93242, 36443, 32472, 188741, 34017,
    222051, 132515, 171590, 32527, 39101, 284867, 28671, 85982, 272491, 165067, 105774, 106801,
    84388, 114964, 12933, 133840, 25035, 236119, 98782, 131153, 56297, 83492, 247485, 114437,
    258764, 186249, 210641, 66920, 14715, 48623, 68745, 78438, 130002, 220242, 123042, 121793,
    14800, 153947, 173911, 68216, 39065, 39619, 51617, 89852, 14957, 101390, 243825, 177164,
    122751, 25870, 221629, 115444, 175836, 115516, 284818, 160693, 283163, 160721, 343055, 285280,
    326570, 154459, 227074, 328656, 238372, 233018, 69076, 278897, 197588, 311911, 296751, 148423,
    223785]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [347998, 244035, 275897, 344234, 159884, 148487, 323556, 69422, 296954, 241761, 186435, 340279,
    94538, 360539, 154553, 192686, 69586, 312066, 242024, 192757, 257140, 113942, 69998, 210797,
    227390, 192804, 70093, 207918, 235231, 364341, 182027, 346556, 259258, 184389, 262388, 262408,
    233331, 304131, 318781, 319394, 320206, 116630, 223911, 315346, 210656, 227532, 212257, 70354,
    178365, 309002, 339321, 330498, 182177, 275408, 81707, 167585, 149251, 273369, 107610, 161155,
    298053, 157170, 70534, 190523, 328272, 155376, 227904, 26220, 295441, 332054, 247810, 17138,
    101991, 160109, 333507, 282591, 291479, 117059, 157324, 247860, 327400, 70897, 295501, 146089,
    59390, 244748, 241584, 341222, 351856, 296545, 17459, 350144, 322293, 358476, 359451, 342446,
    251343, 273477, 304233, 128758, 305341, 59577, 358480, 193347, 241402, 71404, 238919, 261569,
    358733, 249833, 312712, 337089, 228190, 204552, 270669, 307890, 45241, 324924, 341749, 236387,
    325770, 323657, 281841, 261069, 323301, 258142, 193509, 352304, 271728, 208547, 343164, 59952,
    29538, 306621, 26409, 273817, 321767, 124347, 7364, 7381, 72420, 88807, 305119, 259751, 84892,
    259795, 357460, 217760, 7654, 275727, 163027, 228703, 187342, 145247, 273863, 190876, 308772,
    271845, 103249, 283614, 162234, 305801, 293675, 338301, 96105, 153959, 235339, 349064, 338315,
    72773, 205790, 96268, 314698, 286144, 96404, 234098, 214313, 245617, 297056, 274960, 19055,
    241636, 53691, 308202, 330033, 37497, 358579, 317792, 346691, 168772, 361282, 317810, 358604,
    298846, 73113, 323181, 179820, 8670, 205049, 229078, 19594, 19629, 141451, 290050, 205144,
    353955, 282487, 327467, 286389, 141633, 245945, 340862, 162330, 356960, 277523, 311506,
    134554, 20144, 235592, 279088, 33191, 61768, 163972, 290123, 237719, 338418, 79919, 321213,
    176140, 281144, 350355, 348119, 62061, 231323, 129011, 329651, 351302, 364028, 151125, 200609,
    352279, 195952, 333353, 202370, 286496, 136510, 141966, 223252, 205391, 36958, 248508, 338434,
    311373, 318025, 108175, 282738, 33341, 338978, 230963, 341829, 231123, 286557, 342168, 360360,
    194619, 330241, 37011, 352191, 310702, 270869, 97733, 229541, 108342, 21022, 108523, 281239,
    169464, 129076, 21138, 175093, 62610, 74473, 353348, 126308, 135895, 133266, 219003, 262931,
    74557, 142370, 21286, 260540, 117420, 213481, 307141, 363280, 27196, 229692, 307155, 126600,
    359842, 352448, 110989, 343652, 317045, 355239, 357793, 199813, 117520, 260639, 199873,
    194921, 286651, 313711, 277818, 188342, 278569, 199955, 316082, 301537, 74893, 195023, 21828,
    188402, 47893, 275675, 117603, 75060, 256007, 182936, 325316, 342973, 210589, 113669, 126763,
    293096, 188534, 211293, 136111, 248886, 133580, 343707, 49433, 256186, 328267, 327916, 102185,
    22231]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [41, 35277, 80193, 235619, 82018, 40775, 9121, 34170, 27473, 52746, 75396, 29847, 27585, 22350,
    134114, 48169, 27575, 50909, 129379, 29874, 104113, 82106, 119996, 242823, 119949, 100670,
    22772, 75749, 214893, 27620, 98459, 91513, 50848, 30034, 22576, 9443, 38333, 85523, 63320,
    98436, 219474, 48196, 104110, 35353, 38295, 109598, 40985, 86319, 120004, 31231, 129439,
    230840, 54393, 302001, 87095, 85337, 614, 338663, 305259, 63523, 76318, 101401, 76608, 99705,
    89578, 247012, 226099, 197431, 10812, 170334, 76529, 38591, 76040, 64177, 82379, 10678,
    195264, 34448, 104448, 120428, 55482, 34285, 28360, 101072, 56213, 101414, 49888, 23352,
    219576, 41404, 236601, 290822, 163069, 155259, 243084, 55959, 30139, 114350, 129464, 23485,
    54582, 10084, 55493, 202438, 232687, 1976, 11667, 77379, 2088, 147314, 296626, 122112, 14535,
    262549, 94193, 13558, 291033, 4229, 68865, 58668, 30307, 67583, 78812, 152018, 188683, 64044,
    248716, 23286, 159005, 86701, 213730, 318944, 1833, 166038, 65291, 207378, 146577, 13008,
    308651, 2454, 31726, 101551, 87394, 120812, 236746, 82417, 147117, 54623, 203665, 161573,
    340985, 190215, 128141, 101190, 196963, 43267, 166277, 309701, 284519, 90110, 121606, 275853,
    181669, 77031, 66720, 14471, 114538, 3659, 36030, 3811, 221832, 177546, 320568, 3948, 3007,
    13630, 53198, 42712, 241369, 171494, 68785, 166921, 171520, 279848, 263103, 81456, 137019,
    106763, 112983, 102548, 220372, 39738, 123305, 4821, 48971, 261749, 32132, 1052, 87129,
    243233, 282541, 266932, 41493, 225062, 98653, 54652, 263297, 53301, 11584, 207214, 3391,
    84132, 184190, 144262, 56304, 128020, 252696, 163320, 120818, 38966, 170729, 57895, 278835,
    263249, 147779, 12485, 13110, 215389, 28587, 144496, 232639, 258778, 176554, 159471, 163098,
    106082, 226577, 250469, 224081, 171352, 49700, 173841, 230102, 43856, 220236, 171431, 131543,
    173578, 289159, 238225, 177035, 53216, 221644, 24933, 305266, 114993, 341075, 69671, 212086,
    330428, 309433, 16087, 302092, 338213, 320730, 320405, 139595, 5296, 198585, 53592, 171884,
    211553, 190625, 178744, 358629, 299719, 348018, 285791, 291711, 195738, 59640, 270607, 135484,
    6821, 259458, 59923, 333085, 59979, 149867, 358548, 329046, 150233, 195833, 273844, 150315,
    72568, 202869, 326790, 60325, 194077, 187472, 79540, 276174, 254695, 72796, 205964, 199147,
    205000, 280863, 265604, 125357, 350534, 97130, 306898, 230444, 191058, 187934, 304646, 218702,
    191117, 358450, 62226, 269532, 260274, 180297, 296169, 274701, 301865, 311398, 250207, 224781,
    21362, 52414, 339087, 292879, 29657, 335457, 180846, 325687, 183803, 209038]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [75376, 22282, 54840, 100783, 40830, 103769, 22649, 63258, 33834, 377, 22509, 33643, 164687,
    223570, 27706, 63387, 55294, 31456, 40319, 478, 9950, 63721, 38710, 196359, 85835, 704,
    285114, 51139, 31448, 34495, 185132, 86356, 146597, 267454, 207331, 103905, 23591, 10051,
    144453, 195262, 53351, 65503, 202591, 202518, 153480, 76736, 50823, 83310, 260730, 37895,
    109712, 1218, 349949, 28859, 56701, 1847, 313371, 2377, 147239, 92733, 36170, 155197, 197809,
    81306, 147770, 57910, 114269, 11943, 215364, 132292, 109885, 156575, 12533, 77008, 66672,
    67668, 185981, 274500, 198244, 166407, 128569, 53505, 211427, 3157, 195543, 49757, 32154,
    44257, 349963, 123348, 345031, 291492, 26697, 296585, 214406, 289881, 265970, 222100, 354610,
    61826, 296111, 292858, 299252]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [52911, 9107, 156, 54840, 50807, 22649, 119913, 246951, 102340, 22528, 63258, 54915, 232082,
    22509, 219433, 27706, 33643, 160907, 164683, 377, 127177, 64165, 206086, 40830, 34227, 225894,
    478, 63721, 80549, 196374, 234, 111545, 103909, 51139, 103509, 163081, 23888, 34495, 27968,
    271058, 236697, 23591, 55605, 55675, 183174, 195262, 52830, 203632, 155197, 202591, 38681,
    267454, 153480, 76736, 156148, 66980, 85717, 50823, 314613, 260731, 37895, 171001, 215140,
    1218, 127704, 88679, 23522, 41137, 82385, 265345, 247290, 162399, 2377, 92733, 240327, 248779,
    53351, 161630, 165382, 2713, 135093, 25327, 81306, 57910, 114269, 109885, 138046, 12533,
    77008, 289259, 159451, 198244, 36074, 59017, 166407, 42805, 106823, 32597, 16422, 116586,
    123348, 94930, 345031, 291492, 258154, 214406, 289881, 313265, 301850, 61826, 153099, 299252,
    48106]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [75458, 40275, 103769, 54840, 40830, 33834, 144237, 120084, 75910, 146692, 160907, 9950, 63387,
    55294, 183174, 151958, 225894, 63721, 38710, 164683, 196359, 102515, 704, 257337, 1337, 51139,
    196374, 86356, 50381, 85835, 241990, 271056, 91761, 10051, 195262, 52830, 67603, 147239,
    303293, 197809, 38681, 156573, 153480, 76736, 156148, 122145, 198244, 4048, 122844, 49757,
    176739, 314613, 85866, 136673, 260730, 109712, 1218, 64165, 55902, 1291, 82233, 23522, 265345,
    117961, 349949, 146922, 1847, 313371, 92733, 36170, 165382, 188812, 57051, 200199, 236232,
    135093, 315195, 11943, 132292, 109885, 286876, 66672, 274500, 121726, 128569, 53505, 211427,
    3157, 212137, 195595, 148838, 16422, 116586, 26697, 343301, 296585, 214406, 351167, 231903,
    317934, 262206, 269757, 292858, 299252, 196176, 48106]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [75458, 257010, 156, 232080, 22649, 246951, 119913, 80284, 120150, 111545, 27706, 75910, 83327,
    146692, 33643, 160907, 206086, 38277, 127177, 80549, 163081, 91761, 34495, 285114, 257337,
    103905, 23369, 183174, 86356, 203632, 117779, 271058, 236697, 55607, 215140, 63815, 38192,
    196374, 52830, 90025, 36170, 190113, 260825, 38681, 156573, 267454, 156148, 102264, 4048,
    122844, 4292, 85866, 10419, 252667, 171001, 109712, 56021, 127704, 1291, 88679, 247036, 23522,
    247290, 349949, 162399, 1847, 28886, 2377, 12214, 153301, 161630, 222526, 165382, 236232,
    135093, 25327, 81306, 315195, 114269, 138046, 176825, 122102, 159451, 36412, 24630, 59017,
    42805, 148838, 16422, 116586, 355527, 123348, 94930, 95130, 309232, 268566, 187550, 289881,
    61826, 213230, 153099, 262206, 260525, 301524, 361105, 48106]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [41, 35277, 52911, 80193, 9107, 82018, 40775, 34170, 52744, 29843, 27585, 156, 48169, 119913,
    102340, 22369, 22350, 232080, 50807, 29874, 22528, 119873, 54877, 30034, 100670, 160461,
    22649, 242823, 246951, 117779, 119996, 83327, 27620, 104110, 82106, 48267, 80284, 91513,
    34227, 9443, 27706, 54988, 214893, 37263, 111545, 38277, 33643, 219474, 75749, 120150, 48196,
    31246, 22876, 85352, 262240, 127177, 242955, 86319, 196374, 50848, 160907, 219518, 31231,
    302001, 234876, 91801, 323358, 230840, 400, 109598, 80549, 101401, 63920, 63523, 34495, 31351,
    38192, 170330, 119949, 119707, 120428, 163081, 34502, 153560, 247036, 197431, 40475, 10812,
    34285, 243084, 260731, 32174, 55959, 236697, 49888, 215140, 23352, 23369, 101117, 87095,
    23888, 64044, 219576, 206086, 195264, 75910, 27968, 320516, 103905, 30139, 89330, 76040,
    99705, 183174, 202438, 614, 34448, 37895, 171001, 64177, 127704, 144453, 226269, 155197,
    165382, 31909, 11990, 166277, 12533, 200238, 267601, 102264, 41852, 156270, 81552, 241979,
    83310, 28360, 91659, 101072, 10419, 38591, 75896, 76608, 10443, 38745, 129464, 54582, 82379,
    236601, 54604, 86701, 52830, 225062, 54085, 290822, 203632, 11667, 155599, 2713, 147476,
    320539, 85956, 38681, 284519, 90110, 138046, 121606, 267454, 15241, 36227, 249309, 319150,
    122112, 289259, 77031, 232639, 258779, 295099, 320568, 171431, 68096, 83952, 42712, 42805,
    291033, 106763, 4229, 209827, 211454, 39742, 105837, 85717, 90417, 58664, 32132, 67583, 78812,
    80762, 56213, 252667, 1052, 127440, 10456, 23485, 56021, 88679, 10084, 77208, 265337, 159039,
    171034, 282541, 155218, 92603, 155621, 318944, 82385, 98653, 247290, 162399, 65264, 236561,
    146577, 2377, 12214, 13008, 153301, 90037, 261410, 196612, 248779, 176769, 101551, 120818,
    82417, 190113, 2064, 222526, 54623, 161573, 170729, 340985, 122853, 25327, 101190, 81306,
    57895, 278835, 243156, 147779, 12485, 183640, 215389, 112218, 144496, 128214, 275853, 119151,
    202593, 156148, 66720, 24580, 159451, 176554, 300131, 226577, 250469, 93741, 155333, 58301,
    36030, 192354, 207461, 171352, 36412, 3948, 48792, 14729, 153366, 289212, 219840, 4097, 66980,
    238225, 232918, 29240, 263089, 81456, 220359, 220372, 332858, 305266, 4292, 15137, 4821,
    77881, 114993, 233164, 320405, 5296, 280039, 53592, 313902, 16422, 192920, 110609, 116586,
    355527, 345983, 94799, 311161, 162107, 264003, 94928, 345031, 17265, 217073, 358629, 45408,
    6821, 333085, 308759, 326790, 250993, 194077, 187472, 254695, 158304, 358375, 79628, 364003,
    212992, 289881, 266540, 324392, 144193, 97130, 8868, 61756, 61826, 153099, 351578, 274978,
    358450, 260274, 180297, 296169, 224781, 213505, 21482, 307169, 301524, 29657, 180846, 27210,
    151837, 229901, 22168]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [27473, 75396, 129379, 27575, 134114, 63258, 50909, 38333, 98436, 22576, 9618, 478, 23238,
    164683, 89290, 63320, 35353, 155259, 64165, 55568, 305259, 41137, 76529, 38353, 120004, 85335,
    222022, 23591, 55841, 111986, 338663, 55493, 53351, 296626, 14535, 241369, 137906, 32597,
    30307, 98459, 50823, 120581, 64492, 104539, 103509, 89578, 30195, 188683, 23286, 41404, 28459,
    87129, 12051, 41493, 33907, 1833, 121319, 120702, 241269, 56377, 147314, 263249, 260825,
    43267, 309701, 77008, 12578, 159471, 198244, 115234, 93128, 42738, 177035, 279848, 302092,
    320730, 361643, 313628, 149867, 271870, 283701, 214406, 199147, 300168, 230440, 191058,
    187934, 52414]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [27473, 75396, 257010, 34771, 27575, 63258, 50909, 235659, 9618, 98436, 75658, 23238, 160500,
    89290, 27564, 229963, 120004, 104487, 1166, 103411, 76529, 192184, 22576, 257049, 38353,
    222022, 50283, 64492, 55841, 202462, 111986, 55568, 260746, 118008, 146863, 10385, 53351,
    296626, 241369, 30307, 37649, 50823, 134916, 10174, 120581, 41190, 104539, 103509, 55770,
    188683, 23286, 303379, 12051, 173370, 65291, 327390, 154276, 121319, 24000, 164913, 241269,
    320085, 77379, 190215, 147314, 224454, 263249, 12578, 159471, 93128, 42738, 67014, 41888,
    237695, 273202, 278549, 258154, 358681, 271870, 145442, 163951, 19270, 353522, 29586, 300168,
    187926, 223216, 265062, 48013]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [27473, 257010, 9121, 246931, 27575, 22355, 38333, 50909, 104113, 297194, 22576, 98436, 27564,
    120004, 309313, 63320, 229963, 155259, 85866, 104487, 202556, 160500, 55568, 10498, 76529,
    192184, 98459, 85335, 222022, 89578, 1291, 111986, 338663, 53351, 296626, 171520, 32597,
    163069, 103785, 1166, 1081, 188683, 23286, 41404, 303379, 10385, 33907, 65291, 28886, 327390,
    84132, 154276, 164913, 320085, 77379, 224454, 263249, 315195, 309701, 191888, 159471, 3007,
    4048, 67014, 30307, 320730, 208015, 361643, 95130, 358681, 205000, 353522, 230440, 218702,
    223210, 362009]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [21, 257010, 34771, 22355, 246931, 54954, 52912, 22456, 75658, 235659, 98438, 215075, 75786,
    23238, 231397, 85335, 160500, 224959, 192184, 37649, 38353, 50823, 63732, 222022, 55845,
    89578, 202462, 37627, 1291, 111986, 10498, 10385, 173370, 80942, 200241, 340027, 134916,
    85866, 120581, 41190, 1166, 55770, 260746, 2401, 154276, 164913, 145873, 56377, 77379, 11366,
    159471, 122267, 67813, 87317, 4048, 67014, 237695, 29340, 32126, 253821, 258154, 34630,
    358681, 200584, 163951, 19270, 204998, 353522, 318497, 29596, 265062]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [257010, 75458, 82022, 9121, 22355, 40775, 52746, 235619, 22434, 22456, 119913, 54877, 242786,
    9219, 48231, 104113, 214843, 31047, 242823, 48196, 30034, 144237, 80284, 246931, 129928, 9506,
    98459, 261603, 22923, 27622, 38333, 214893, 34748, 63320, 85428, 230624, 9441, 219474, 287226,
    22876, 226144, 109598, 50260, 134591, 64107, 120150, 31265, 31152, 160907, 82200, 188630,
    146692, 302001, 91761, 87095, 249214, 75861, 86652, 103785, 134069, 101072, 338663, 112019,
    50240, 131345, 230842, 183174, 49881, 86319, 10812, 163069, 56237, 236697, 89578, 309309,
    247012, 40475, 285135, 170334, 76529, 232504, 85335, 56204, 136673, 38591, 114350, 215140,
    76040, 31335, 160500, 89533, 104930, 63815, 127704, 197431, 10367, 302539, 120247, 85866,
    77941, 101414, 161040, 170278, 10385, 1337, 252667, 30139, 80797, 1279, 23146, 92151, 145873,
    257337, 155259, 64152, 1151, 1052, 109712, 120428, 152018, 1291, 236601, 146803, 213730,
    226271, 13008, 262156, 25260, 317103, 11990, 309701, 138400, 156573, 159494, 13470, 93209,
    184244, 262549, 192188, 49700, 177103, 272891, 176739, 243084, 1433, 10456, 188683, 52830,
    98786, 146922, 263297, 299527, 1847, 207378, 12165, 28886, 12244, 103968, 144262, 153301,
    241253, 131103, 271133, 87394, 219789, 165382, 203665, 131523, 297387, 340985, 135093, 101190,
    203332, 315195, 12485, 102668, 57966, 122017, 275853, 144712, 101262, 286876, 12632, 66720,
    258778, 112638, 114605, 24630, 173874, 173543, 4731, 30481, 66980, 171494, 53211, 123059,
    173223, 240853, 309402, 34401, 281494, 209827, 220372, 122844, 123305, 4821, 207345, 38745,
    1260, 51345, 48502, 35743, 225062, 36128, 349949, 33907, 279807, 256897, 171141, 192095,
    84132, 31868, 57722, 166101, 83789, 85408, 48673, 57051, 104684, 11832, 185309, 57895, 278835,
    320539, 12012, 183884, 307474, 176825, 191888, 222361, 92953, 66672, 276219, 77031, 121632,
    156148, 24580, 176554, 185651, 207439, 159471, 163098, 303125, 4448, 93076, 281799, 106082,
    155333, 251622, 4530, 93809, 67813, 177546, 4608, 114611, 59017, 43860, 118106, 13630, 106376,
    83952, 156590, 219897, 42805, 68200, 93995, 32484, 278006, 192018, 42883, 203810, 201577,
    190321, 80998, 66334, 181610, 106663, 12875, 303657, 231237, 221644, 15553, 105837, 105896,
    52184, 249601, 163176, 216322, 282405, 295235, 297840, 279961, 69670, 212086, 212137, 257722,
    244361, 139600, 347225, 171884, 16422, 164135, 272604, 248817, 322181, 329447, 94980, 123368,
    95019, 344089, 318469, 312224, 162621, 182257, 217097, 190684, 348018, 285791, 291711, 257745,
    295555, 258012, 186973, 186991, 329464, 238904, 214706, 71501, 328310, 359270, 349482, 228268,
    45437, 333085, 289555, 308759, 341979, 150233, 195837, 174607, 350570, 273844, 150315, 217809,
    302158, 187400, 202919, 187472, 359128, 363897, 228837, 223060, 60747, 150557, 364003, 256748,
    125016, 19139, 205964, 351167, 350441, 8469, 73130, 347041, 248374, 162379, 331711, 162467,
    30754, 258360, 221122, 218414, 97091, 26937, 205205, 262206, 342934, 223210, 110763, 62226,
    205350, 74058, 296169, 126256, 266581, 126276, 223304, 281286, 260525, 85141, 332809, 275013,
    307169, 361105, 142466, 181055, 142606, 293809, 142772, 341466, 195113, 175246, 75171, 175304,
    183803, 209038, 256107, 103746]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [37172, 43, 22290, 35277, 34170, 27473, 27585, 90900, 103769, 98, 29847, 119824, 85523, 48169,
    27575, 50848, 120004, 119949, 184822, 164225, 38295, 63721, 40985, 223607, 23522, 50909,
    33834, 196359, 55482, 23629, 102515, 35353, 358, 34809, 10678, 38192, 55493, 297361, 10419,
    195264, 75910, 104448, 159005, 261404, 120818, 303293, 50381, 198244, 3659, 24696, 42712,
    58664, 49888, 80804, 219576, 41404, 261441, 195262, 200215, 265345, 147117, 197809, 11943,
    43267, 13110, 138046, 122112, 248922, 209295, 115262, 320568, 78473, 68785, 13716, 29240,
    263484, 68865, 102548, 227256, 312026, 320730, 320405, 53592, 208015, 326790, 343301, 194077,
    296585, 350534, 313736, 151320, 311388, 355218, 335457, 75234]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [43, 21, 35277, 27585, 27473, 29847, 83327, 232080, 156, 48169, 27575, 50848, 85523, 109580,
    50909, 119996, 75606, 119949, 281, 75749, 22350, 29874, 9321, 75910, 48267, 111545, 104110,
    215075, 159340, 10678, 76318, 271058, 49888, 237274, 64388, 202438, 34285, 41040, 185087,
    28370, 101401, 1166, 24272, 163081, 38192, 102264, 267507, 224487, 58664, 241979, 129439,
    31797, 243056, 23369, 219576, 82379, 41404, 195264, 261404, 203632, 80942, 13110, 242131,
    36030, 320568, 161324, 42712, 68785, 39742, 4292, 115631, 76770, 80549, 10419, 56213, 48460,
    23485, 56021, 64044, 54582, 10084, 318944, 247290, 65291, 184190, 308651, 159202, 128020,
    2454, 164913, 222526, 316992, 215539, 173792, 81306, 226399, 38681, 236186, 115207, 226577,
    171352, 171431, 67014, 13716, 263484, 24123, 36425, 68865, 121883, 289225, 32132, 227256,
    320730, 320405, 53592, 208015, 309060, 344452, 358681, 248120, 125060, 353522, 150695, 280863,
    153099, 29657, 180846]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [37172, 75376, 21, 90900, 30934, 164225, 103769, 82, 170179, 75599, 40894, 215075, 119824,
    57643, 242983, 82190, 99559, 41375, 33834, 358, 50998, 48460, 91725, 203614, 191589, 9321,
    297365, 225844, 127683, 23817, 49888, 104448, 56021, 302234, 76770, 1637, 127542, 243056,
    49572, 23053, 63783, 1166, 80804, 164498, 195262, 200215, 111111, 303293, 51454, 316992,
    80942, 11943, 236186, 242131, 198244, 3659, 78537, 66411, 38306, 159014, 23899, 37598, 1715,
    159151, 11515, 261404, 104630, 261725, 32225, 222526, 155075, 163493, 290798, 98719, 226399,
    235711, 13110, 290903, 14416, 80734, 226917, 263401, 24696, 224208, 24083, 13716, 153291,
    263484, 36425, 67204, 248723, 114922, 35026, 137019, 59068, 13983, 78958, 227256, 350039,
    116617, 201838, 251948, 355695, 244484, 102289, 347492, 345261, 343392, 61042, 293234, 310313,
    47029, 323959, 174930, 130838, 260581, 255771, 354745, 286727, 345454, 21881]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [37172, 21, 35277, 27473, 27599, 156, 29843, 164225, 22506, 231397, 232080, 83327, 109580,
    99559, 75606, 9321, 184822, 215075, 202438, 119873, 104110, 163081, 55315, 27765, 48267,
    24286, 55945, 48460, 23369, 223607, 75910, 52912, 111545, 183241, 241979, 10419, 101401,
    171001, 127683, 1213, 56021, 23899, 164498, 203614, 302234, 236186, 31797, 23817, 243056,
    49572, 63783, 104487, 1166, 23460, 240808, 195262, 147222, 247290, 111111, 164913, 316992,
    25327, 80942, 65585, 102264, 39742, 4292, 22945, 297365, 76770, 23053, 215099, 37598, 219576,
    182992, 159039, 161630, 222526, 336659, 173792, 38681, 235711, 317114, 58204, 115207, 242131,
    31992, 80734, 257619, 36412, 67014, 4148, 153291, 263484, 36425, 186282, 308892, 215926,
    186070, 14982, 114922, 105791, 29410, 289225, 340027, 266418, 139273, 271354, 350039, 267272,
    314834, 320405, 253821, 36603, 251948, 355695, 305546, 350896, 150695, 310313, 323959, 284119,
    130838, 153099, 314293, 53855, 169524, 197531, 126560, 37117, 234743, 97957, 286692, 345454,
    21881, 181243, 308598, 360881, 323233]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [21, 43, 52911, 9107, 35277, 257010, 22355, 52744, 27599, 29843, 48169, 119913, 22528, 22350,
    232080, 75606, 119873, 22456, 156, 50807, 9321, 54954, 75749, 160461, 231397, 109580, 117779,
    104110, 246931, 83327, 48271, 34748, 52912, 80284, 111545, 75910, 34285, 160907, 48196,
    146692, 22945, 85335, 109598, 41040, 219518, 27726, 215075, 163081, 872, 297194, 323358,
    170330, 75861, 279739, 109775, 163069, 80549, 146784, 63732, 241979, 234876, 89533, 144692,
    91835, 10812, 202438, 10385, 31797, 28360, 159340, 127394, 252667, 236697, 91761, 48460,
    161040, 85352, 170267, 85866, 77941, 89330, 101117, 76040, 10456, 89578, 37627, 109690, 50996,
    101072, 120734, 24272, 260731, 23817, 243056, 215140, 23369, 1052, 1433, 129464, 215099,
    160500, 63815, 64044, 183174, 38192, 257619, 102264, 267507, 76770, 34448, 243084, 171001,
    1213, 104487, 1166, 55845, 55675, 127704, 1291, 219576, 82379, 52830, 171034, 225062, 155644,
    33907, 2047, 163472, 11667, 166159, 145873, 25260, 2064, 165382, 54623, 188962, 225104,
    173792, 81306, 147476, 317103, 80942, 315195, 85956, 38681, 172755, 38864, 236186, 159494,
    115207, 242131, 36030, 138600, 267601, 192184, 36412, 156270, 161324, 106376, 30481, 191996,
    39578, 83952, 166921, 118374, 81552, 281494, 39742, 105837, 90417, 82710, 4292, 4821, 91659,
    10419, 64152, 23485, 56021, 77208, 265337, 65047, 159039, 104818, 318944, 82385, 98653,
    147222, 66494, 247290, 207214, 131103, 54085, 290822, 203632, 248779, 164913, 219789, 11694,
    222526, 203665, 316992, 104684, 50642, 309701, 159471, 93713, 196237, 154306, 189124, 4514,
    58301, 134265, 93744, 67813, 171352, 156223, 41795, 173841, 14729, 87317, 171423, 226943,
    153366, 13630, 4731, 309736, 303797, 219840, 222485, 4097, 66980, 67014, 171494, 87578,
    138273, 42805, 114758, 24117, 36425, 137906, 29340, 106763, 332858, 122844, 289225, 224487,
    77881, 115631, 340027, 243748, 101849, 99102, 105896, 295235, 363863, 350039, 320405, 263698,
    53580, 302253, 16354, 253821, 244361, 273107, 347225, 53592, 263729, 171884, 70151, 110609,
    167341, 345983, 311161, 162107, 314012, 321862, 59895, 358681, 333085, 193621, 308759, 228315,
    358375, 158355, 364003, 125060, 212992, 200584, 286194, 204998, 353522, 150695, 134036,
    144195, 29586, 347041, 61582, 97130, 284119, 255161, 27024, 350350, 153099, 187840, 97591,
    199425, 345716, 20669, 180416, 36997, 234534, 208785, 266721, 229583, 85141, 310424, 275013,
    213505, 86253, 21482, 29659, 142466, 21606, 197240]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [40775, 235619, 75458, 9121, 104113, 27473, 54877, 22434, 242823, 281, 27575, 9443, 50260,
    214893, 29874, 119996, 50848, 30034, 9506, 27622, 237274, 76529, 219474, 230840, 197431,
    302001, 101401, 120428, 87095, 13110, 184244, 58885, 42712, 58664, 119949, 257337, 155259,
    38591, 56213, 101414, 49888, 114350, 195264, 86701, 213730, 28886, 262156, 215539, 226399,
    250469, 155333, 207461, 320568, 68096, 263484, 209827, 220372, 227256, 244180, 139600, 350441,
    61826, 27210, 229901, 103746]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [29821, 119996, 27706, 29874, 9172, 235659, 75658, 281, 75786, 31246, 30034, 98438, 34227,
    63920, 202462, 119949, 22506, 9443, 237274, 214893, 219474, 37263, 242949, 23238, 197431,
    86701, 48283, 38924, 101401, 183524, 41190, 120428, 23460, 55770, 87095, 236601, 111986,
    260746, 31992, 184244, 41852, 209827, 32126, 15137, 134916, 104394, 103444, 38591, 222022,
    55959, 75896, 1221, 64177, 236622, 117989, 54582, 144453, 195264, 54604, 155218, 92603,
    207030, 226269, 236561, 76703, 266340, 281772, 190113, 262156, 188937, 197858, 336659, 122853,
    183617, 57895, 226399, 230924, 39445, 250469, 93741, 122267, 226914, 98947, 289212, 42712,
    237695, 211454, 32132, 52184, 233164, 244180, 139600, 306548, 6821, 6965, 79628, 163951,
    19270, 130838, 117267, 246308, 265687, 349212, 151837, 182974, 229901, 323233]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [29821, 235619, 75458, 9121, 104113, 37649, 22434, 9172, 54877, 9254, 22506, 50260, 54841, 9839,
    31001, 235651, 30034, 9443, 55945, 34525, 31516, 302001, 23460, 87095, 197431, 85824, 214893,
    183241, 104930, 41190, 120428, 223607, 184244, 257337, 134916, 1337, 103444, 38591, 30139,
    114350, 1221, 31335, 236622, 117989, 35636, 213730, 266340, 281772, 77341, 336659, 183617,
    147778, 43399, 155333, 198285, 4148, 32126, 52184, 16468, 73130, 130836, 314293, 246308,
    237840, 349208, 21182, 169524, 30846, 182974, 360881, 229900, 103746, 323233]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [29821, 235619, 37829, 9121, 9164, 104113, 75786, 281, 37649, 9172, 75658, 219432, 235651,
    54841, 31001, 29874, 22506, 34227, 154033, 100835, 55945, 34525, 31493, 119949, 27982, 242949,
    23460, 37263, 183241, 1337, 55959, 183524, 41190, 120428, 200878, 27538, 85824, 48283, 134916,
    104394, 103444, 38591, 1221, 247070, 55770, 236622, 117989, 144453, 35636, 260746, 23752,
    155218, 236561, 266340, 281772, 188937, 197858, 336659, 183617, 215539, 39445, 198285, 154364,
    289212, 4148, 232187, 68200, 3166, 67458, 32126, 192230, 244180, 69918, 216638, 6965, 163951,
    130836, 117267, 349208, 169524, 30846, 182974, 360881, 103746, 323233]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [75376, 90900, 75438, 102194, 22300, 164225, 102340, 22456, 169966, 54877, 119995, 9189, 129379,
    100670, 9300, 91445, 100687, 99559, 30034, 22772, 85322, 103769, 286, 119824, 28102, 49485,
    130020, 31084, 40894, 48181, 52943, 89205, 83099, 170267, 258509, 300, 9441, 219474, 9506,
    54987, 37256, 63355, 63400, 127231, 297365, 137217, 9963, 99583, 226000, 86823, 185087,
    134135, 131071, 258393, 103785, 63856, 458, 301661, 146692, 9700, 50240, 257337, 54529,
    129468, 1553, 164668, 41316, 84077, 214031, 99664, 31456, 10966, 10385, 248695, 170334, 10405,
    251585, 235954, 57643, 100944, 80797, 196359, 76458, 261441, 257205, 120267, 230645, 64706,
    170278, 10533, 237898, 309309, 209132, 240247, 131680, 225844, 41375, 1209, 111123, 34479,
    76574, 31610, 164198, 206086, 10289, 28061, 55792, 10865, 76656, 127563, 134933, 50998,
    111583, 236622, 53039, 159014, 23053, 1058, 34295, 23899, 91732, 145528, 23146, 236601, 88921,
    56120, 56204, 249233, 104540, 247043, 82233, 30167, 64804, 1708, 261459, 23752, 2213, 210615,
    211297, 171065, 257354, 243772, 30389, 286862, 258731, 290798, 137739, 201628, 55635, 31835,
    155783, 207055, 98778, 98786, 93505, 247256, 112340, 65180, 226271, 206218, 170568, 12093,
    132231, 42161, 28944, 35748, 28995, 28238, 13040, 56883, 261635, 40434, 98695, 98719, 42271,
    65502, 81297, 201457, 201645, 56628, 56651, 183884, 65585, 137570, 119167, 84205, 232861,
    13421, 315202, 4540, 156542, 115580, 29355, 15085, 15093, 130564, 24197, 170956, 43067, 25035,
    165133, 159151, 202479, 2296, 235032, 147444, 53264, 80657, 41560, 243295, 159188, 120957,
    166127, 283001, 51771, 2064, 37915, 2088, 232421, 57843, 145812, 65972, 137388, 31559, 99740,
    316992, 272352, 80942, 315195, 127813, 102652, 262325, 137817, 127831, 130035, 165520, 38024,
    235711, 92269, 232696, 243372, 102970, 144985, 267541, 14323, 207279, 34997, 290903, 163098,
    279812, 93708, 4412, 43332, 242131, 138518, 130542, 118225, 243607, 185739, 92415, 147974,
    118319, 207495, 222594, 89810, 196856, 200793, 177103, 92430, 25796, 316359, 25813, 270334,
    123232, 122757, 152284, 68310, 290913, 132573, 112974, 13979, 221644, 90391, 162561, 121884,
    128623, 173635, 50034, 90426, 39124, 165962, 59134, 43046, 284822, 40566, 93474, 14184,
    188879, 175593, 2332, 56254, 15165, 275798, 23768, 171141, 28199, 12244, 84134, 56740, 34398,
    66519, 85408, 2547, 102920, 224455, 104732, 11990, 137400, 121238, 57185, 66619, 336476,
    177269, 207412, 188996, 90148, 111185, 215746, 222398, 99749, 39406, 271174, 105190, 66691,
    267563, 226403, 24580, 176554, 231500, 267483, 43367, 189124, 161688, 155333, 32364, 14615,
    87513, 93172, 171423, 226935, 48623, 68064, 289159, 13679, 24083, 249420, 43631, 238145,
    127895, 138273, 35415, 36425, 231828, 155973, 123084, 14884, 123147, 248723, 36479, 315161,
    30522, 106602, 290170, 270128, 101390, 14973, 177160, 35026, 24903, 85506, 207331, 112983,
    226964, 276445, 49757, 59119, 201738, 14198, 103968, 87038, 66541, 250293, 86385, 252752,
    173815, 171296, 80959, 284179, 114445, 240845, 297697, 222400, 77527, 242343, 263286, 66110,
    32304, 2776, 58301, 128344, 253250, 131543, 132116, 39570, 207283, 66215, 78574, 42805,
    148317, 4173, 257658, 12741, 68186, 263089, 263423, 147429, 121863, 209213, 251808, 122782,
    110322, 145592, 243748, 319294, 192416, 197034, 360127, 321827, 237754, 115651, 156818,
    291126, 296922, 238476, 348200, 119629, 303961, 177805, 258997, 241729]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [344234, 15701, 148476, 238527, 249601, 216322, 214457, 15829, 94481, 216370, 148589, 116043,
    207798, 189250, 237769, 256973, 350501, 212197, 174141, 157059, 356644, 5500, 335237, 249689,
    321529, 294075, 204283, 216702, 192973, 227482, 259302, 346579, 16642, 278089, 278122, 190509,
    212259, 16782, 214155, 328026, 201838, 355695, 244484, 26158, 330498, 253958, 44503, 334623,
    291406, 167522, 287703, 102289, 233429, 70552, 44646, 36663, 261030, 227897, 139919, 149416,
    354158, 361204, 237806, 329994, 26227, 154747, 167807, 178649, 212365, 17122, 149517, 227971,
    312220, 99263, 160109, 54243, 240582, 257501, 291539, 70939, 71052, 300302, 17406, 345101,
    189441, 322293, 186897, 291718, 268167, 143513, 362474, 359962, 295555, 204484, 345617,
    303321, 45017, 342466, 271613, 361313, 363201, 45082, 273817, 195837, 95834, 346036, 60061,
    283548, 274668, 153505, 228686, 79487, 334080, 316522, 187400, 135662, 140939, 150401, 316831,
    228768, 279188, 327448, 18737, 245464, 271950, 230930, 46304, 141099, 363899, 314692, 286144,
    282465, 179487, 347492, 234098, 125007, 72872, 125030, 72913, 245617, 269136, 274685, 348800,
    358764, 61056, 79652, 73017, 199002, 257818, 314239, 182592, 144195, 150781, 306872, 303087,
    320375, 350278, 8670, 223967, 349189, 363263, 189678, 290051, 316869, 150921, 73437, 169048,
    276024, 364155, 26883, 125691, 354168, 338378, 153455, 331713, 19951, 47086, 331753, 245945,
    125857, 134774, 284059, 237499, 305723, 303355, 304584, 304595, 61670, 37800, 158783, 61735,
    90874, 61781, 90884, 292567, 205850, 350321, 73633, 180097, 33235, 338418, 79919, 326894,
    169346, 20240, 342595, 62366, 323524, 62392, 296204, 339570, 223992, 349208, 37011, 356547,
    184499, 270869, 326997, 62486, 327492, 234594, 103356, 342077, 117314, 20887, 246396, 362307,
    329685, 133924, 364058, 255554, 299187, 332276, 265717, 126615, 151624, 357793, 180940,
    341425, 194848, 175194, 246634, 327059, 354745, 278654, 316082, 277828, 74911, 349800, 281403,
    102145, 52467, 208979, 353679, 181097, 181133, 333528, 29719, 117603, 75060, 313202, 235461,
    200087, 325472, 336124, 133475, 62880, 129289, 130995, 269915, 299388, 356175, 221756, 343686,
    62949, 117752, 318866, 142992, 102185, 22231, 231999]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [37172, 54783, 40771, 235619, 90916, 80193, 63118, 37565, 82, 9121, 27473, 50708, 221455,
    143019, 9219, 231396, 75629, 75458, 224833, 114053, 9472, 27961, 358, 22694, 34835, 441,
    63320, 75725, 113784, 38333, 129882, 86261, 31036, 28345, 40847, 63479, 230624, 246912,
    137233, 317401, 151910, 173123, 175409, 188594, 134069, 82266, 75746, 232532, 183865, 185132,
    215127, 275221, 309389, 64353, 315095, 80505, 109556, 230861, 10512, 50952, 302539, 129928,
    127346, 136673, 260730, 81028, 226168, 91761, 111967, 91040, 63967, 230893, 55817, 28447,
    243242, 303293, 137501, 215588, 171590, 1405, 104951, 56237, 109636, 32180, 76816, 161264,
    321792, 196784, 51239, 56902, 40382, 86411, 11868, 81328, 112184, 203772, 177426, 191770,
    38118, 177150, 230132, 81530, 122714, 136793, 1637, 75874, 22844, 114171, 89570, 23907, 80804,
    82378, 10090, 1715, 155606, 48502, 119078, 11471, 219758, 35742, 137979, 226273, 200213,
    77266, 258603, 261725, 102624, 32225, 220052, 83507, 241269, 282986, 128117, 261868, 177212,
    65935, 153268, 191676, 3559, 215509, 226732, 336786, 232025, 173473, 57895, 302071, 114326,
    100023, 92008, 33925, 213791, 241246, 109818, 41767, 104751, 12485, 236885, 12509, 102668,
    130051, 65612, 121595, 307474, 175714, 131993, 284519, 340908, 163556, 263271, 200366, 226980,
    266092, 143325, 293874, 306197, 164066, 177287, 155927, 94173, 232708, 223679, 200269, 106082,
    93099, 226447, 240294, 4595, 338078, 253114, 90326, 28644, 85704, 39101, 270345, 132157,
    13873, 285200, 191779, 115444, 294895, 92492, 58568, 251101, 281494, 38209, 127928, 66411,
    58612, 118444, 105853, 118152, 170960, 32154, 118490, 4344, 243936, 94287, 216249, 347976,
    207603, 249573, 320620, 235167, 207714, 107066, 222699, 148545, 358354, 139512, 251916, 16671,
    333011, 253933, 334805, 174262, 247714, 282949, 149198, 253980, 149219, 16883, 94712, 289834,
    293675, 304983, 72673, 82996, 283679, 153431, 361811, 284962, 336754, 145795, 299004, 234327,
    347534, 248551, 255815, 74912, 275660, 196150, 331215, 111822, 278445, 338573, 175232, 169826,
    355296, 98302, 342229, 48107, 98319, 49448, 98352, 75369]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [27516, 50679, 27585, 9076, 100702, 232005, 91437, 54795, 127150, 9244, 22612, 37654, 164476,
    197691, 155146, 55709, 27663, 31289, 219592, 309555, 152052, 77428, 67204, 163069, 302001,
    164695, 55934, 28034, 63919, 222224, 91935, 30195, 262531, 56093, 153560, 312992, 93578,
    265345, 243142, 147000, 231464, 90191, 93777, 123064, 85982, 293284, 81614, 90413, 177956,
    32723, 343301, 96105, 233979, 133119, 357106, 47274, 183786]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [27516, 9076, 30934, 232005, 54795, 202226, 75816, 127150, 155146, 9245, 22612, 23819, 119841,
    9417, 131706, 31097, 55709, 135066, 131606, 197689, 27663, 163069, 31289, 49888, 219592,
    77428, 67204, 302001, 23830, 104373, 262531, 153560, 312992, 147000, 101595, 131508, 28587,
    156100, 12632, 181552, 203810, 240853, 284867, 13894, 34401, 85982, 253553, 308926, 103060,
    96105, 169065, 47029, 133119, 126031, 286727]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [27516, 50679, 9076, 230812, 30934, 100702, 232005, 49464, 54795, 22273, 155146, 9244, 127150,
    75816, 27756, 164476, 22612, 112235, 56136, 91900, 131606, 27663, 37654, 203547, 31289,
    112100, 10320, 104600, 309684, 27502, 131706, 31097, 164695, 10176, 104373, 23855, 222224,
    56093, 221545, 93578, 147000, 98869, 138086, 85634, 13894, 316399, 85982, 81614, 90413, 57558,
    114992, 53530, 343301, 290399, 325091, 133119, 357106, 356131, 310505]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [230812, 257010, 30934, 49464, 100702, 9498, 22273, 27756, 31097, 242681, 10320, 131606, 112018,
    22612, 203206, 112235, 135066, 85824, 50260, 111505, 127161, 37654, 1004, 302228, 230690,
    28520, 131706, 27737, 114350, 249216, 222224, 262531, 56093, 112100, 11481, 209230, 154222,
    221545, 104600, 312992, 154249, 11694, 25260, 165382, 2699, 236299, 121475, 206353, 176500,
    98869, 34401, 166486, 136321, 90413, 99045, 308926, 178368, 333881, 330685, 141014, 187637,
    256995, 206661, 310503]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [37172, 235619, 90916, 30934, 257010, 37565, 82, 63118, 9121, 27503, 164240, 104113, 75458,
    9498, 75629, 9219, 9328, 246931, 214893, 214843, 136154, 75746, 131706, 76193, 358, 441,
    63586, 230624, 63479, 188594, 38306, 100766, 50260, 31172, 129928, 134069, 315095, 197262,
    134827, 275221, 64353, 111505, 191589, 112019, 33834, 64224, 131606, 135066, 23819, 1291,
    185132, 1637, 55817, 161040, 195262, 76677, 170303, 50952, 230893, 1260, 31335, 160506,
    302539, 105086, 75874, 64023, 152018, 89578, 262531, 81328, 65604, 127542, 136673, 114350,
    120428, 219923, 76816, 104411, 312992, 226273, 165275, 83507, 25260, 40382, 336786, 136939,
    122011, 297686, 263401, 220298, 67355, 260730, 215140, 109712, 76808, 231692, 37598, 41404,
    1715, 11471, 321792, 154222, 185465, 196784, 165382, 236867, 48663, 185309, 33925, 81320,
    320539, 213791, 127854, 12012, 121595, 309697, 175714, 135125, 198244, 236907, 338078, 52858,
    287292, 115363, 219897, 53210, 41888, 41911, 230007, 68200, 32484, 278006, 51631, 283146,
    34401, 122714, 176692, 67496, 136793, 176739, 86879, 38745, 188683, 51345, 98800, 49606,
    349949, 32225, 81257, 262295, 198155, 262156, 154295, 261868, 165406, 236299, 215509, 297387,
    28559, 11832, 114326, 241246, 41767, 12485, 102668, 284519, 156573, 242319, 340908, 263271,
    66672, 306197, 98869, 215763, 177287, 77031, 132391, 12632, 181552, 114502, 57296, 192334,
    93099, 134265, 14550, 240404, 226917, 14625, 4583, 14645, 215991, 43860, 225783, 177621, 4731,
    53485, 154373, 4140, 13716, 122569, 176657, 114809, 177434, 146046, 270345, 230132, 190321,
    80998, 42913, 285200, 288987, 106663, 92492, 32563, 66411, 195543, 58612, 93409, 235846,
    105853, 99045, 207345, 94240, 156815, 211464, 347976, 249573, 261960, 347677, 306259, 266418,
    325944, 350039, 238551, 308926, 320293, 161007, 350990, 139672, 304151, 297982, 16671, 334804,
    248821, 178368, 118639, 202875, 258161, 293675, 254653, 248170, 304983, 96105, 164153, 360646,
    130749, 293232, 316607, 187637, 282681, 310283, 275572, 288376, 274145, 30754, 205144, 361811,
    361227, 218414, 256995, 26937, 229264, 336754, 145803, 245975, 206661, 237534, 277583, 151066,
    175009, 318025, 209769, 338978, 62371, 191181, 308412, 202418, 36997, 234562, 199513, 142240,
    255418, 308437, 130916, 347577, 213595, 255771, 361922, 278431, 74893, 196150, 109181, 111822,
    219277, 142772, 175246, 169826, 181258, 304906, 175304, 133580, 142979, 310503]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [40771, 52, 80193, 143019, 231396, 114053, 33629, 202226, 91397, 9266, 155146, 246912, 28345,
    31047, 22694, 37218, 63320, 40847, 219453, 27663, 27961, 137233, 224833, 38333, 113784,
    230842, 38591, 309389, 75725, 183865, 9417, 37942, 23629, 197689, 303293, 151910, 98459,
    53924, 163069, 127346, 49888, 91761, 215127, 82266, 175661, 302001, 1405, 81028, 32180, 80804,
    10901, 112045, 316182, 128117, 203665, 56902, 153268, 207146, 92008, 203772, 215588, 127928,
    55709, 30139, 22844, 91040, 63798, 10512, 232669, 200213, 51239, 29017, 104751, 12509, 156100,
    15260, 226980, 143325, 164066, 155927, 223679, 240294, 57384, 3007, 24696, 23792, 118342,
    42738, 177033, 216095, 253114, 14924, 240853, 38118, 81530, 294895, 99011, 137019, 38209,
    94287, 320620, 350932, 358354, 251916, 195615, 157074, 347710, 253972, 289834, 316580, 294470,
    47029, 20148, 135975, 142462, 347534, 201511, 331215, 80081, 48107, 103746]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [40771, 52, 22355, 126, 222130, 242786, 22506, 22861, 155146, 260, 33629, 91397, 202226, 37226,
    307410, 35551, 31047, 34794, 203206, 34197, 31001, 235928, 215075, 219453, 224833, 82192,
    230842, 38591, 38333, 326, 63461, 197689, 75599, 188630, 164498, 82190, 80441, 63320, 163069,
    1433, 190036, 38544, 37329, 161743, 98459, 9417, 302001, 224314, 55709, 49888, 91761, 113793,
    1166, 23278, 111111, 11694, 127492, 105140, 15275, 203772, 173543, 114686, 177033, 9321, 1404,
    56105, 30139, 48460, 76784, 249216, 51056, 222235, 80804, 80822, 238009, 311882, 11515, 24343,
    219789, 200312, 29017, 262306, 65935, 203665, 136596, 102942, 15260, 143325, 147649, 54177,
    130002, 23792, 42738, 51596, 192028, 240853, 284867, 181610, 43689, 137019, 223789, 350932,
    340279, 341714, 157074, 304131, 223911, 275408, 8469, 73113, 141365, 294470, 356960, 277523,
    20148, 30791, 130838, 163972, 176140, 187840, 331215, 80081, 339665, 136111, 103746]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [54783, 22273, 80193, 222130, 230861, 63198, 114053, 246912, 119949, 231396, 52958, 34197,
    31097, 272455, 203206, 50906, 224833, 63320, 27961, 137233, 242681, 91546, 75761, 75725,
    104315, 38333, 112235, 309389, 10320, 302228, 136191, 175409, 151910, 37844, 113784, 1004,
    80505, 303293, 12509, 246951, 127346, 48460, 23367, 56168, 30188, 32180, 82378, 183865, 10512,
    161743, 137501, 230690, 133757, 240294, 15437, 35353, 224314, 1405, 81028, 23830, 226168,
    91761, 249216, 23379, 136921, 63798, 181477, 164902, 154249, 170549, 220052, 11694, 51239,
    282986, 152052, 261899, 128117, 185531, 197858, 226732, 121475, 86411, 92008, 101055, 105140,
    203772, 143325, 290594, 223679, 189138, 203249, 93777, 81530, 99011, 136321, 43731, 177468,
    38209, 127928, 12944, 94287, 330902, 361557, 244137, 341714, 253972, 94712, 330685, 310107,
    141014, 275598, 269274, 130838, 313263, 282908, 199524, 205486, 347534, 246688, 109385,
    355296, 98352]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [22273, 37184, 222130, 230861, 63198, 114053, 260, 232515, 80239, 52958, 22506, 235928, 34771,
    307410, 35551, 119951, 51089, 31047, 37844, 203206, 34197, 31001, 104167, 224833, 215075,
    50906, 33629, 91546, 75725, 137233, 170032, 63609, 104315, 75599, 113784, 112233, 345741,
    164498, 302228, 161743, 9321, 85824, 163069, 181331, 230690, 246951, 127346, 48460, 56093,
    185188, 316182, 10512, 37329, 137501, 77439, 105140, 15275, 15437, 325511, 98459, 99951,
    224314, 1405, 89533, 23830, 23367, 76784, 49572, 249216, 63783, 51056, 23379, 136921, 173184,
    86835, 80822, 238009, 332923, 236814, 101143, 164902, 111111, 24343, 11694, 121416, 185531,
    92008, 136596, 130498, 84191, 106082, 39034, 257889, 57384, 147649, 240992, 192028, 13820,
    81530, 181610, 287200, 177651, 43731, 177468, 12944, 223789, 350932, 361557, 341714, 167280,
    304131, 94712, 194070, 310107, 49193, 269274, 97114, 277523, 30791, 246275, 357231, 126560,
    229810, 246688, 62783, 21936, 197241, 230620]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [54783, 235619, 90916, 30934, 80193, 22273, 257010, 230812, 37565, 214796, 49464, 27473, 9121,
    34197, 50708, 31036, 222130, 50906, 224833, 75458, 100702, 246912, 22519, 119949, 114053,
    9498, 230861, 55065, 113784, 358, 144237, 75761, 111544, 52538, 75746, 63479, 272455, 75725,
    22635, 127089, 27756, 31097, 63318, 242681, 100766, 127161, 137233, 203206, 83079, 129882,
    232532, 55817, 151910, 163382, 75629, 131706, 134069, 213, 111505, 120167, 206026, 242780,
    64353, 303586, 10320, 185132, 131606, 80505, 175409, 112018, 85824, 203547, 55828, 56181,
    249258, 35391, 38774, 100357, 1004, 136673, 135066, 23855, 91900, 184652, 64271, 10768, 1405,
    112235, 56136, 23367, 63967, 50952, 23379, 230893, 38745, 32180, 56093, 112100, 185171, 55415,
    35742, 221545, 81328, 293874, 64013, 127346, 27737, 222224, 109636, 56168, 30188, 37598,
    64749, 82378, 104411, 10090, 11102, 11481, 33901, 85591, 104600, 164902, 112136, 41550, 1825,
    235987, 137501, 28520, 215344, 348189, 121595, 200366, 58145, 101270, 134265, 133757, 240294,
    24764, 285200, 200982, 58612, 235846, 99045, 170960, 1637, 127542, 105086, 127417, 23830,
    114350, 249216, 75827, 64023, 248904, 136921, 112068, 41404, 34540, 137653, 11471, 165247,
    261404, 154249, 137665, 42081, 53283, 101017, 65299, 1847, 30226, 134160, 3380, 147235, 57692,
    77326, 88898, 102624, 220052, 83507, 65874, 121358, 241269, 56876, 282986, 258895, 153268,
    159412, 215509, 226732, 336786, 232025, 92008, 206353, 184926, 118051, 241246, 293959, 307438,
    309697, 297686, 131993, 105140, 263271, 226980, 13261, 184930, 223671, 14550, 43418, 243588,
    43469, 14625, 2848, 123064, 24777, 270345, 132157, 38118, 122714, 87344, 287369, 115444,
    48921, 136321, 14010, 38209, 127928, 57558, 118444, 105853, 118152, 112511, 166687, 260950,
    347976, 207603, 300365, 249573, 235167, 207714, 308926, 174262, 195687, 227745, 293712,
    238692, 364208, 339321, 101962, 271461, 320008, 174584, 174609, 72466, 349568, 283564, 348078,
    124535, 152442, 330685, 304983, 335746, 141014, 187637, 153431, 325099, 303565, 357106,
    191004, 256995, 26937, 180093, 237534, 234327, 62371, 282908, 199513, 199524, 181258, 175304]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [37172, 50679, 63118, 9219, 27502, 34835, 54795, 29955, 38333, 63368, 315095, 38463, 75816,
    104139, 27961, 82, 22694, 164476, 11064, 82266, 33834, 22612, 276149, 275221, 91761, 183865,
    309684, 56902, 11350, 213791, 317401, 223588, 241175, 302539, 246992, 209230, 32225, 196784,
    121388, 261868, 2699, 240826, 128138, 11907, 101207, 307474, 284519, 226812, 247505, 98869,
    345596, 77579, 152261, 191770, 177150, 113007, 114992, 343301, 293675, 361811, 145795, 299004,
    338978, 308437]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [37172, 9219, 27503, 27961, 315095, 246931, 22694, 104315, 82, 22555, 275221, 33834, 91761,
    309684, 213791, 145923, 290594, 325511, 136793, 200890, 262531, 302539, 101143, 321792, 32225,
    25260, 197826, 261899, 165382, 87056, 100023, 101207, 12485, 284519, 242319, 135125, 101643,
    143325, 306197, 98869, 345596, 309715, 191770, 3166, 302613, 261960, 341714, 178368, 293675,
    361811, 331766, 145795, 130838, 299004, 338978, 308437]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [50679, 82040, 27502, 50725, 34835, 251510, 188610, 63368, 82, 9389, 1243, 63162, 29955, 104139,
    22694, 27961, 22555, 120533, 64562, 82077, 246931, 75816, 33834, 35353, 276149, 11064, 189012,
    169987, 22612, 111855, 83484, 64673, 82266, 309684, 58713, 290594, 33544, 30971, 9872, 91579,
    120247, 54635, 223588, 76418, 114171, 1498, 170361, 92611, 146582, 56849, 121388, 87056,
    247432, 128138, 11907, 101207, 226812, 143325, 247505, 309715, 165805, 191770, 325583, 275375,
    3166, 93414, 302613, 114992, 341714, 216772, 347253, 179201, 331766, 284133, 20235, 324427]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [27503, 82040, 50725, 143054, 9780, 29955, 27961, 82077, 104139, 30971, 31574, 246931, 22555,
    111855, 136610, 345741, 64562, 181331, 104315, 214417, 275221, 76418, 11064, 169987, 9872,
    134591, 262531, 83484, 219720, 309684, 58713, 290594, 256928, 120247, 223588, 31335, 1498,
    232571, 302539, 101143, 207094, 146582, 144152, 35943, 56849, 121388, 50354, 197826, 336657,
    87056, 101207, 121996, 15275, 247505, 98869, 309715, 275375, 325511, 3166, 302613, 114992,
    67543, 341714, 216772, 178368, 228032, 353884, 247908, 347253, 186991, 331766, 299004, 20235,
    308437]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [37172, 30934, 22273, 37184, 257010, 37565, 214796, 9121, 27503, 50906, 22519, 63198, 114053,
    224833, 40928, 22635, 75629, 104167, 222130, 75599, 55065, 34197, 119951, 230861, 22506,
    235928, 9498, 246931, 85824, 31003, 52538, 232515, 358, 111544, 22555, 37844, 242780, 113784,
    75761, 242681, 9780, 307410, 91546, 131706, 215075, 63609, 111092, 203206, 55098, 9930,
    143054, 27756, 83226, 297186, 63699, 30019, 75637, 134069, 111505, 275221, 131147, 75725,
    345741, 131606, 206026, 64673, 302228, 246951, 135066, 76808, 86879, 64224, 76048, 76146,
    181331, 104315, 1405, 89533, 112114, 305259, 23319, 161743, 64013, 1004, 112233, 183524,
    31335, 56093, 56181, 37280, 302539, 85591, 50952, 23379, 231692, 160506, 262531, 104411,
    10090, 10512, 196249, 164902, 154249, 165275, 137501, 56388, 247432, 293959, 297686, 43469,
    99951, 127542, 23819, 23830, 215140, 48460, 249216, 64023, 120428, 30188, 152018, 64749,
    112100, 219720, 236814, 154222, 221545, 165247, 117917, 35913, 146911, 220052, 262295, 198155,
    11694, 28520, 38642, 92008, 206353, 206608, 127506, 348189, 122011, 12499, 223644, 293874,
    93026, 93047, 98869, 92381, 14550, 133757, 15437, 181761, 161746, 58384, 263401, 219897,
    220298, 230007, 68200, 215596, 51631, 24764, 285200, 325511, 3166, 136793, 105853, 200890,
    81028, 127417, 114350, 23367, 35828, 136921, 1490, 37598, 1629, 101143, 165291, 92129, 102624,
    83507, 65872, 230690, 231447, 262156, 51239, 23786, 50354, 56876, 261899, 165382, 154295,
    57811, 153268, 185531, 121053, 51474, 320539, 77439, 129632, 121996, 307438, 12485, 105140,
    15275, 130498, 101643, 132391, 12632, 207439, 192273, 58232, 122953, 243588, 226917, 240294,
    14645, 232880, 43860, 147649, 209353, 66153, 200392, 290946, 67002, 115363, 41888, 309715,
    192028, 24777, 38118, 230132, 166486, 81530, 166568, 122714, 211622, 99011, 118415, 136321,
    177468, 15526, 57558, 93409, 302613, 235846, 12944, 159757, 260950, 249573, 207714, 350039,
    361557, 244137, 308926, 341714, 287552, 174164, 357548, 87885, 216772, 278493, 178368, 195687,
    227745, 364208, 172956, 118639, 94712, 209569, 237448, 178561, 363697, 16981, 320871, 317614,
    32835, 152442, 124660, 18475, 248170, 304983, 310107, 352424, 194106, 141014, 36823, 364003,
    150563, 359160, 7986, 319670, 130703, 309354, 234146, 187637, 275572, 49193, 46992, 187658,
    269274, 97114, 256995, 331766, 97291, 299004, 188116, 62371, 143891, 74259, 310843, 202418,
    282908, 110870, 308437, 21448, 331142, 126560, 332834, 130916, 151773, 329719, 213595, 248551,
    109181, 181258, 175304, 338601, 277981, 142979, 103750, 323235, 98352, 230620]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [54783, 90916, 235619, 230812, 80193, 75746, 164240, 83079, 260, 9219, 315095, 63479, 31097,
    31574, 52958, 137233, 100766, 38306, 10320, 80505, 151910, 33834, 185132, 175409, 75458, 9328,
    1637, 105086, 127346, 136673, 55817, 56168, 82378, 257548, 11481, 213791, 93136, 224314,
    27737, 1260, 32180, 112068, 63798, 321792, 261404, 112136, 32225, 25260, 226732, 101207,
    81328, 241246, 121595, 309697, 135125, 190321, 32563, 14010, 38209, 127928, 58612, 118152,
    211464, 347976, 275598, 361811, 26937, 237534, 151080, 318025, 338978, 234562, 205468, 319882]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [21, 90916, 164240, 260, 104113, 136154, 76193, 34771, 9328, 31574, 9219, 247, 52958, 35551,
    100766, 151910, 38306, 137233, 31047, 214893, 326, 173184, 37329, 75458, 9321, 105086, 195262,
    316182, 336659, 76770, 1637, 127346, 136673, 55741, 55817, 1260, 76816, 164891, 13448, 170842,
    41949, 58612, 224314, 120594, 91761, 80417, 223587, 52991, 188683, 100797, 51345, 64821,
    87379, 65255, 11832, 185309, 81328, 241246, 12012, 121595, 39034, 257889, 190321, 42936,
    263489, 14010, 67543, 304131, 116558, 352550, 310283, 47026, 361811, 26937, 336754, 30791,
    277583, 20235, 318025, 36997, 234562, 357231]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [54783, 90916, 235619, 230812, 82040, 29955, 50708, 49464, 242793, 34771, 63479, 900, 31097,
    137233, 100766, 136610, 50725, 75569, 31574, 151910, 38306, 10320, 22674, 247, 63967, 1637,
    105086, 127346, 136673, 120568, 91900, 175463, 55817, 241175, 32180, 82378, 257548, 64344,
    336657, 215344, 256928, 170842, 55001, 27737, 236697, 222224, 248904, 109636, 1260, 112068,
    63798, 11064, 77232, 164891, 56849, 90048, 48404, 226732, 232025, 101207, 184926, 81328,
    242295, 121595, 309697, 102980, 13261, 101270, 93136, 272491, 275375, 58612, 153634, 118152,
    67543, 327575, 293712, 238692, 319694, 275598, 47026, 298986, 237534, 20235, 234562, 326243,
    205468]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [54783, 21, 230812, 82040, 151910, 29955, 50725, 34771, 127274, 242793, 9219, 260, 9328, 52958,
    31097, 136610, 23460, 31574, 75569, 99545, 252612, 247, 103818, 91618, 120568, 1433, 104487,
    100797, 102405, 37329, 164891, 215344, 213791, 31987, 101270, 93136, 170842, 76770, 27737,
    54037, 91900, 52991, 86835, 1260, 112068, 82378, 51345, 226234, 87379, 197933, 25289, 293842,
    336657, 101207, 43237, 12012, 35813, 39034, 267576, 203783, 242041, 275375, 77781, 67543,
    323446, 220510, 319694, 269251, 47026, 336754, 298986, 20235, 310693, 197190, 357231]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [37172, 21, 164225, 80239, 75606, 22427, 260, 9321, 9328, 127161, 22506, 231397, 52958, 49485,
    246931, 127274, 119913, 104113, 31001, 164293, 34794, 131578, 54905, 31047, 232515, 235928,
    158919, 55065, 430, 48267, 232080, 214893, 85824, 9506, 326, 9963, 134069, 35551, 143054,
    176291, 183241, 9700, 219518, 297194, 22945, 55156, 85335, 120025, 9584, 50260, 75861, 63445,
    301651, 184822, 215075, 265239, 137231, 164498, 64224, 279040, 76656, 302539, 64660, 10501,
    144692, 76146, 100797, 83602, 170278, 10533, 285135, 37329, 10385, 112019, 89533, 10885,
    31621, 10657, 183174, 250417, 49881, 109690, 939, 56105, 129447, 215140, 100964, 163081, 753,
    222249, 161040, 64152, 91761, 48460, 76784, 223607, 64491, 231692, 1260, 23146, 131675,
    113793, 23053, 76808, 211756, 164668, 55945, 236697, 49572, 63783, 56021, 89578, 53039, 1433,
    1058, 111123, 143113, 63815, 112001, 76770, 80549, 252667, 28393, 23817, 249216, 173184,
    129468, 82235, 31797, 41312, 136921, 50996, 1337, 51056, 120428, 160500, 37598, 120247, 80822,
    159151, 332923, 236814, 23752, 65170, 206424, 3315, 65717, 35756, 54623, 56388, 13063, 147164,
    290798, 65972, 165412, 249096, 51846, 137802, 188991, 185309, 263312, 80942, 38024, 147351,
    235711, 183884, 99951, 224314, 104394, 117868, 238009, 297414, 48490, 98778, 155644, 117917,
    171065, 111111, 165275, 33907, 198155, 200312, 222526, 262162, 261868, 24420, 220065, 272852,
    236299, 137783, 235772, 11832, 195333, 64982, 320539, 210035, 129646, 104712, 147778, 12012,
    53403, 56651, 65585, 317114, 164773, 203850, 51345, 64821, 98786, 154222, 24326, 247256,
    24343, 161743, 164913, 81257, 262295, 262156, 11694, 25260, 130438, 154295, 120712, 57021,
    316992, 252836, 252748, 136596, 11990, 215389, 56628, 14218, 93713, 185698, 14432, 272924,
    242131, 35813, 78325, 134265, 185765, 105425, 257889, 161746, 105442, 226612, 58849, 166789,
    166842, 159524, 221855, 166381, 38897, 66980, 219897, 220298, 78566, 263089, 24764, 215922,
    39097, 41949, 114834, 243825, 122751, 225172, 287200, 106663, 172740, 285224, 114922, 105837,
    237341, 24980, 289225, 133840, 11145, 2680, 272341, 83838, 303841, 133693, 103609, 159485,
    84205, 106082, 215799, 181591, 43399, 14550, 128348, 159243, 185779, 113868, 58360, 181761,
    57384, 78375, 138193, 243877, 118302, 148016, 166311, 67829, 306002, 41781, 67918, 249364,
    343976, 41820, 4608, 58524, 210876, 243918, 153348, 48792, 54170, 87317, 59017, 43860, 226943,
    147649, 173874, 68745, 191977, 4731, 133760, 13679, 14800, 67014, 67070, 121812, 138277,
    41911, 232931, 42805, 114772, 36425, 78598, 155973, 122586, 170800, 32484, 39629, 253092,
    192028, 183660, 166951, 242041, 30522, 143273, 201577, 190321, 166486, 66334, 132528, 323395,
    191779, 176692, 152284, 171650, 78712, 305934, 77050, 165874, 284554, 52143, 81552, 112960,
    248750, 183681, 213767, 195543, 42000, 247660, 67496, 59134, 207345, 340027, 243748, 105896,
    181640, 50642, 119167, 267483, 130542, 122953, 185731, 138218, 119174, 67813, 122992, 156223,
    243616, 215565, 243657, 93949, 196845, 15461, 2939, 253078, 54177, 78438, 114686, 207495,
    106376, 53465, 30481, 106391, 303797, 287292, 35415, 123084, 188741, 278004, 123168, 51617,
    77677, 89081, 84356, 285214, 94118, 134325, 136793, 334377, 148487, 266418, 163176, 361150,
    267778, 214457, 186435, 275944, 295235, 350039, 207798, 5083, 263596, 315239, 301703, 237410,
    256426, 311818, 259091, 265503, 212122, 348226, 348248, 313757, 257722]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [257140, 317541, 113940, 238652, 148935, 44332, 167280, 335237, 352470, 304131, 16468, 167341,
    257970, 70255, 118602, 116586, 192955, 116630, 222850, 224237, 348296, 357548, 227480, 87885,
    265824, 174220, 320764, 175937, 307779, 44415, 16782, 320778, 251948, 355695, 227745, 355709,
    167498, 309000, 335577, 355725, 333024, 281507, 363716, 16836, 354134, 172773, 341493, 348009,
    272611, 157137, 178561, 178586, 211585, 16960, 276717, 352550, 262425, 354150, 237806, 259329,
    317582, 300392, 100176, 17138, 227971, 99263, 157307, 278504, 117041, 230930, 235582, 359128,
    141099, 259933, 286158, 325431, 347492, 36823, 364003, 305546, 256756, 201896, 39912, 125088,
    72948, 358764, 283789, 270842, 351802, 96589, 200584, 154912, 61400, 283829, 19213, 150637,
    8328, 361163, 335832, 37497, 277318, 324745, 150695, 231899, 335848, 133048, 218110, 8469,
    73113, 179820, 364173, 205049, 245745, 347041, 294470, 19594, 260142, 172334, 144663, 73287,
    300044, 90827, 339994, 205107, 125633, 332438, 187637, 37532, 169096, 33149, 284807, 286320,
    248410, 286409, 47101, 49220, 180046, 286417, 73515, 293474, 162330, 229201, 153670, 20064,
    237499, 277523, 284071, 331766, 174981, 8848, 185039, 20148, 296048, 255161, 73609, 336754,
    30791, 61735, 61781, 245975, 130838, 361169, 163972, 206661, 169249, 73708, 175009, 180141,
    187840, 126088, 311373, 269623, 218830, 364078, 20669, 237840, 36997, 234534, 231625, 357231,
    250118, 274730, 266581, 131313, 255467, 47476, 126308, 135895, 202072, 333209, 314871, 169524,
    214671, 199646, 126380, 194809, 172508, 239979, 151406, 263060, 151512, 260540, 172575,
    260554, 180720, 197531, 126560, 352462, 361105, 142466, 223361, 317045, 108995, 213579,
    363615, 288920, 286651, 322754, 334266, 278431, 74883, 275660, 246656, 286692, 293809, 142731,
    172647, 188430, 169668, 188440, 246753, 221304, 275675, 345470, 142772, 113640, 360845,
    117603, 75056, 182938, 293042, 21881, 337446, 246793, 269865, 304926, 175324, 281471, 133483,
    360895, 281696, 229900, 230586, 142946, 314935, 169890, 339772, 103736, 103746, 328537,
    328267, 22231]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [75376, 235619, 257010, 30934, 75458, 90900, 27503, 52, 22456, 22355, 54877, 91445, 28102,
    164240, 33629, 75599, 214863, 9219, 30034, 31322, 76193, 9441, 9498, 136154, 130026, 131706,
    50743, 99559, 441, 100644, 85322, 37844, 22939, 170032, 50240, 31172, 35711, 297365, 10966,
    230624, 82192, 41034, 146692, 100269, 226000, 257337, 23460, 145528, 41308, 104315, 56120,
    127683, 223587, 52991, 190036, 309309, 195262, 358, 63461, 1091, 315095, 170334, 91725, 57643,
    170981, 120594, 41375, 1213, 80797, 34295, 10220, 188683, 262531, 111505, 302234, 134583,
    31294, 127555, 56204, 136673, 120734, 114350, 109712, 222235, 31335, 266024, 219923, 127704,
    1291, 23278, 196786, 191838, 145873, 165382, 155075, 297387, 336659, 309701, 297686, 13421,
    13448, 105631, 127417, 111583, 51163, 86879, 1166, 64186, 104411, 197727, 257354, 134973,
    219789, 121416, 30389, 203665, 145812, 103867, 215509, 240276, 81320, 317103, 315195, 102652,
    269947, 122011, 243372, 104762, 84191, 184930, 231762, 222558, 93076, 281795, 43367, 161688,
    203411, 226917, 87513, 130002, 24083, 14826, 131457, 28329, 4154, 153291, 295000, 68200,
    186282, 309715, 13820, 24777, 32527, 177160, 67355, 15575, 200890, 127542, 55711, 135060,
    55792, 152018, 37627, 64804, 98800, 89953, 225062, 36128, 28819, 311882, 92655, 349949, 65734,
    221564, 50354, 51796, 131181, 65560, 173824, 243203, 159471, 192291, 163098, 261911, 4448,
    155333, 176898, 4530, 15437, 118283, 215991, 223443, 48623, 13630, 173543, 263401, 53485,
    23792, 156590, 68186, 118140, 177103, 92430, 316359, 14957, 156405, 230132, 34401, 80998,
    181610, 14978, 35026, 12875, 24903, 303657, 105791, 306236, 13983, 156542, 104032, 100089,
    129708, 303342, 54193, 283163, 99102, 300684, 318758, 249743, 223911, 44439, 248817, 189316,
    244484, 172956, 167605, 355061, 96258, 223060, 314698, 245551, 350896, 245617, 362722, 73130,
    240698, 340065, 266549, 158673, 310283, 323959, 26937, 229264, 279088, 292567, 8890, 333157,
    73676, 151066, 176140, 187912, 20586, 218833, 349212, 356547, 234562, 270869, 359765, 328114,
    229583, 21050, 308437, 307169, 199873, 234743, 279263, 213595, 278654, 277828, 109181, 111822,
    341466, 175246, 181258, 175304, 183803, 182947, 237088, 256107, 133580, 355974, 22144, 323233,
    102185]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [246911, 52744, 63118, 63244, 82, 169962, 91397, 242786, 119995, 286, 9121, 119824, 219453,
    63339, 100766, 9288, 219474, 40894, 31265, 170179, 33567, 258509, 188630, 23664, 23022,
    131345, 302001, 203614, 196747, 163069, 206922, 225844, 38591, 161565, 38544, 248695, 230842,
    1637, 243056, 23369, 63967, 50952, 243107, 191589, 226271, 200215, 120861, 11908, 201645,
    290903, 4412, 243572, 198244, 171494, 66411, 38306, 103496, 24298, 159014, 1052, 10456, 30167,
    153575, 41404, 80441, 1708, 176455, 147444, 32225, 28944, 323046, 271139, 36295, 39034, 4710,
    13716, 196856, 240853, 68310, 50034, 4844, 43065, 4307, 78958, 340279, 312690, 157074, 321529,
    201838, 102289, 130745, 298869, 229078, 290050, 274145, 205144, 258360, 245945, 305723, 37800,
    213208, 277583, 237719, 151087, 341829, 108342, 357793, 194921, 354745, 80081, 195113, 48044,
    136111]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [156, 246911, 52744, 63118, 63244, 169962, 91397, 242786, 104163, 219453, 9254, 9121, 63339,
    37649, 119824, 9288, 54954, 9172, 119951, 27765, 214913, 31265, 202236, 34748, 111545, 188630,
    33567, 241979, 23664, 38767, 50906, 302001, 104487, 203614, 163069, 23022, 63732, 206922,
    248695, 23831, 243056, 23369, 23377, 10456, 161565, 55315, 243107, 196747, 215248, 76983,
    11908, 236241, 243572, 4514, 170842, 4292, 169970, 75918, 82058, 103496, 77941, 24286, 1035,
    24298, 1052, 153575, 236622, 170388, 117898, 104818, 176455, 147222, 197933, 235518, 161630,
    183220, 271139, 92811, 247130, 262321, 340158, 154306, 39034, 144021, 148270, 4710, 83952,
    171494, 153947, 53211, 147725, 308892, 177107, 42883, 240853, 32074, 341879, 85982, 118457,
    192230, 43065, 363863, 340279, 267272, 329834, 253821, 347225, 70151, 320206, 202189, 36603,
    223042, 229078, 96911, 125813, 213208, 218859, 180416, 310843, 310702, 208785, 266721, 108342,
    201235, 357793, 194921, 313711, 332312, 195113, 197240, 136111]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [37565, 169966, 40847, 9300, 48181, 63198, 119995, 119951, 104167, 286, 126, 119824, 31574, 296,
    219474, 242772, 37649, 34771, 258509, 111545, 203206, 206026, 40894, 51089, 104487, 63355,
    80417, 251585, 100687, 247, 225844, 50906, 163069, 55635, 64023, 182994, 342886, 196856,
    75725, 38306, 159014, 63967, 50952, 23377, 30167, 131680, 248695, 226271, 170568, 35913,
    147444, 197933, 32225, 120861, 261635, 201645, 290903, 170842, 315161, 64013, 100803, 1637,
    23830, 249233, 91915, 1629, 236622, 64749, 170388, 64706, 80441, 219720, 49606, 65162, 65872,
    28944, 37915, 258887, 262325, 39034, 32364, 87491, 93172, 105583, 101390, 42936, 177468,
    207331, 191803, 261939, 50034, 67543, 321529, 102289, 130749, 8670, 229103, 274145, 269274,
    305723, 310843, 108296, 357793, 109047, 338557, 117752]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [246911, 52744, 169962, 9300, 119995, 63198, 119951, 104167, 286, 31574, 54954, 337, 27765,
    242780, 37649, 219474, 40894, 258509, 34771, 111545, 31265, 247, 99545, 206026, 188630,
    111854, 145368, 91618, 104487, 342886, 50906, 63732, 23229, 278687, 23022, 241979, 55635,
    23377, 235674, 182994, 196747, 163234, 22555, 77171, 24286, 23831, 23664, 1221, 1629, 226271,
    154122, 120861, 40444, 76985, 226392, 112300, 290903, 243572, 4514, 148270, 87491, 222051,
    170842, 4292, 82058, 100803, 55741, 1035, 24298, 55845, 236622, 64749, 219720, 65162, 200878,
    147222, 165283, 120702, 197933, 161630, 80674, 323046, 262325, 39034, 144021, 58392, 123042,
    122529, 308892, 32503, 177107, 240853, 191773, 147731, 68310, 32098, 177468, 138320, 261939,
    160693, 30566, 118457, 67543, 207784, 329834, 253821, 325973, 321529, 107473, 278120, 223042,
    286972, 8670, 150874, 274145, 288395, 47026, 125813, 174913, 305723, 237719, 151087, 180416,
    310843, 208785, 108342, 313711, 332312, 136111]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [257010, 75458, 52, 27503, 22355, 52744, 22456, 156, 246911, 198, 164248, 28102, 9172, 169962,
    48231, 80284, 219419, 9210, 104110, 136154, 9254, 119873, 99545, 37844, 54954, 31322, 242772,
    111545, 27765, 235651, 50906, 104163, 22528, 130026, 119951, 127325, 75910, 37649, 52912,
    82058, 76193, 441, 154033, 215042, 22939, 170032, 109580, 100929, 271088, 33567, 188630,
    91618, 23022, 31265, 270121, 241979, 170172, 278687, 145368, 63732, 23229, 100835, 27724,
    127683, 64647, 82192, 10456, 872, 10812, 225710, 104313, 23664, 203614, 206026, 134916,
    120734, 1035, 23369, 1221, 223587, 38767, 23460, 55845, 76415, 240210, 129503, 158960, 10009,
    55741, 24298, 243056, 55806, 23377, 1091, 236077, 161565, 134644, 41308, 196747, 31493, 55530,
    302234, 1108, 120594, 23831, 104487, 63960, 183524, 215099, 1629, 236622, 1291, 23278, 794,
    76273, 241157, 146813, 76985, 236241, 134591, 226144, 170981, 77937, 1213, 222235, 1166,
    34295, 64186, 188683, 37627, 117989, 34359, 197727, 92655, 98653, 203665, 225104, 336659,
    121488, 81320, 317103, 104866, 263348, 191353, 112300, 13448, 325507, 53260, 160693, 118457,
    4292, 243084, 85866, 103444, 24286, 51709, 101117, 109712, 91900, 10220, 76370, 127704, 98626,
    52830, 98808, 225062, 226247, 65162, 104818, 200878, 257354, 165283, 91964, 25218, 92151,
    197933, 155879, 196786, 145873, 121416, 92182, 28238, 51796, 92811, 215509, 52808, 109844,
    315195, 99653, 262325, 243157, 172753, 38864, 165538, 309701, 84191, 210767, 281799, 243580,
    4514, 144021, 148270, 106170, 37412, 198285, 216030, 163621, 192184, 3835, 166857, 200371,
    48623, 14826, 222329, 4148, 32474, 222051, 123204, 200974, 29340, 59068, 138320, 3166, 203832,
    284822, 192230, 77881, 283163, 48364, 100803, 55711, 248904, 266024, 153575, 164788, 117898,
    159039, 147222, 232041, 261742, 219789, 161630, 134661, 165382, 183220, 271139, 247130,
    232622, 173792, 77409, 38834, 121965, 131968, 85962, 202510, 42336, 269947, 297682, 159471,
    261911, 230926, 115207, 154306, 176898, 39034, 93744, 66879, 14601, 232904, 175738, 276505,
    138600, 249493, 112721, 106241, 175749, 41795, 106271, 102264, 235829, 154364, 36412, 87331,
    159248, 171423, 112846, 173543, 123042, 87578, 166921, 53211, 24746, 308892, 68216, 211943,
    201483, 176656, 42883, 36462, 14957, 156405, 240853, 32527, 341879, 191773, 284867, 24861,
    230132, 85982, 272491, 181610, 14982, 114850, 287373, 115444, 175836, 303657, 105791, 30543,
    159616, 171727, 114964, 67458, 106844, 93451, 15575, 118491, 99102, 285470, 207784, 251243,
    300684, 307626, 363863, 329834, 16148, 320405, 90610, 263698, 340327, 253821, 53592, 259258,
    70151, 110609, 223919, 315346, 333870, 248817, 209541, 341156, 332054, 94776, 357018, 44742,
    329089, 99868, 101991, 160099, 333507, 117059, 96268, 223042, 337291, 158355, 269091, 364273,
    350900, 245617, 213021, 277201, 315802, 168772, 301231, 292382, 96911, 338366, 158708, 125813,
    36886, 169324, 323520, 108188, 218859, 97618, 180416, 310843, 349208, 234562, 270869, 180538,
    208785, 266721, 354662, 27117, 21209, 262931, 308484, 110949, 30846, 352446, 357793, 194836,
    362009, 246617, 279263, 321371, 213595, 219136, 313711, 332316, 278654, 344760, 142810,
    341466, 197240, 182974, 237088, 136111, 133572, 22082, 270938, 323233]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [75376, 29821, 235619, 63118, 35277, 29843, 202236, 63244, 9219, 91445, 22822, 75599, 214863,
    9498, 54877, 91397, 27839, 219453, 50240, 214913, 33629, 206922, 31516, 257337, 170334, 85322,
    131706, 41190, 35711, 75489, 63339, 9443, 337, 114350, 315095, 10731, 100269, 248695, 34748,
    163069, 41034, 86879, 55315, 11908, 104762, 222572, 216146, 186282, 170842, 169970, 57643,
    10419, 104930, 89330, 31335, 219923, 55675, 23899, 262531, 170388, 105097, 48502, 176455,
    247290, 309555, 221564, 163472, 191824, 103867, 240276, 38681, 43367, 155333, 4710, 53485,
    171590, 32074, 24841, 101390, 106763, 82710, 43065, 189316, 73130, 229078, 141478, 245945,
    153099, 218833, 196108, 175246, 181243, 175304]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [43, 29821, 235619, 27599, 63118, 37302, 29843, 27434, 37829, 9164, 31084, 186, 75786, 75749,
    214863, 172802, 34285, 35277, 260746, 91397, 85322, 63244, 131706, 206922, 41129, 170330,
    100687, 337, 75658, 41190, 202434, 248695, 169970, 34748, 219921, 315095, 35636, 252612,
    105097, 247290, 33629, 109529, 170149, 136195, 265805, 38591, 89330, 50283, 48376, 55675,
    176455, 235971, 221564, 163472, 28995, 80674, 4417, 159494, 36030, 224365, 171352, 257619,
    51536, 4643, 198304, 112864, 83952, 332858, 77827, 302621, 82710, 115631, 25035, 216508,
    302253, 216638, 163750, 245578, 163951, 308202, 153099, 22175]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [75376, 35277, 30934, 37302, 37829, 119995, 146641, 9300, 9219, 91445, 100644, 109529, 9498,
    75599, 83141, 22555, 75489, 54877, 99559, 63198, 247, 33629, 50240, 27839, 337, 358, 31574,
    131706, 34771, 41034, 170334, 76518, 111854, 158933, 82118, 114350, 10966, 163234, 31172,
    57643, 86879, 31335, 219923, 262531, 309309, 89651, 235971, 240276, 122011, 243203, 104762,
    43367, 216146, 186282, 170842, 302621, 200890, 265805, 56120, 55635, 1175, 252612, 309555,
    221564, 191838, 30389, 80674, 145812, 163543, 103867, 175721, 13421, 105341, 247230, 226917,
    58392, 53485, 28329, 243699, 105583, 24841, 114831, 177468, 261939, 77827, 30566, 324683,
    302253, 107473, 178261, 189316, 355061, 167765, 167807, 249930, 286972, 73130, 47026, 359765,
    234728, 208936, 205585, 355307]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [75376, 29821, 27434, 35277, 30934, 9164, 119995, 37302, 37829, 200155, 9498, 29843, 75599,
    22822, 146641, 109529, 53943, 75489, 27839, 172802, 260746, 63198, 358, 31516, 48318, 34771,
    22555, 337, 33702, 85322, 31574, 75658, 158933, 41034, 114350, 901, 10731, 10966, 31987,
    57643, 197353, 86879, 41190, 31335, 219923, 64300, 252612, 32219, 89651, 235971, 42136, 80674,
    163234, 102920, 122240, 186282, 270353, 57536, 302621, 128641, 34748, 200890, 136195, 265805,
    320516, 260731, 35604, 50283, 27902, 55315, 156550, 247290, 309555, 121053, 163543, 103867,
    12406, 35976, 216146, 105341, 112864, 83952, 279858, 213809, 51608, 24841, 42971, 50017,
    202720, 261939, 34417, 77827, 153978, 25020, 302253, 163750, 202842, 289900, 265650, 47026,
    321273, 40090, 348955, 359765, 355307, 195236]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [75376, 257010, 30934, 22273, 27503, 22456, 40894, 54877, 9300, 75489, 91445, 50725, 119951,
    63198, 75599, 119995, 50906, 169966, 104167, 29907, 99545, 286, 28102, 99559, 30032, 38277,
    111545, 55098, 37844, 63400, 242780, 9498, 242681, 50743, 247, 31574, 63355, 22555, 91618,
    136610, 34771, 48181, 258509, 215013, 131706, 130026, 27601, 358, 50240, 219474, 82118, 9930,
    203206, 297365, 158933, 821, 103818, 131606, 206026, 10966, 55792, 23377, 80417, 52991, 89310,
    185188, 75725, 104487, 30188, 31335, 23460, 236073, 37280, 252612, 40422, 224058, 75918,
    41375, 1209, 183524, 86879, 145528, 182994, 76518, 57643, 127563, 120734, 120594, 111583,
    50952, 1221, 80797, 34293, 104313, 170334, 80674, 269947, 265805, 77171, 159014, 114350,
    109712, 55635, 35828, 109636, 23072, 261459, 112340, 226271, 87140, 170568, 197933, 120861,
    43367, 31987, 13421, 196856, 118457, 134591, 112233, 56204, 55741, 127683, 127417, 91900,
    86835, 152018, 1490, 188683, 1629, 41263, 117989, 262531, 64749, 236601, 730, 23319, 219720,
    196249, 156550, 87379, 165283, 219789, 2064, 165382, 40444, 121053, 127782, 317103, 315195,
    65560, 102652, 262325, 201645, 206608, 122011, 29092, 309701, 203411, 4514, 15437, 24091,
    209213, 309715, 32503, 170842, 24777, 191773, 123204, 177160, 190062, 261939, 325511, 302621,
    30566, 64013, 1004, 100803, 89312, 135066, 23830, 23855, 35604, 64023, 88921, 63805, 236622,
    56181, 104411, 164648, 101143, 89953, 36128, 164891, 66471, 109928, 201563, 25218, 261742,
    28995, 92773, 56876, 57811, 103867, 336659, 240276, 173792, 127506, 307438, 165538, 297686,
    290903, 192291, 43320, 39034, 43469, 105366, 267576, 236907, 226917, 58392, 131543, 263401,
    253277, 121775, 144764, 131457, 115363, 105583, 200793, 39063, 177103, 215588, 316359, 98998,
    34401, 114831, 272491, 166568, 42913, 42936, 243732, 251808, 177651, 294895, 35026, 263489,
    24903, 32098, 177468, 3166, 34431, 129708, 251172, 54193, 203832, 94138, 67543, 324683,
    227224, 15854, 361557, 307662, 363744, 257422, 350990, 321529, 107473, 270408, 278120, 244484,
    172956, 278159, 287703, 355061, 53625, 167765, 44726, 117059, 315756, 256744, 350900, 73101,
    292273, 130749, 339531, 240698, 8670, 358772, 319694, 241134, 282681, 274145, 269274, 47026,
    125691, 289186, 281053, 305723, 97267, 298986, 8890, 338418, 326894, 20235, 342595, 323520,
    310843, 349212, 37011, 344186, 359765, 235446, 213595, 278569, 277828, 353671, 338553, 109181,
    181258, 175304, 182955, 325472, 336124, 256124, 142979, 270936]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [37184, 37565, 75458, 22355, 114053, 9219, 119824, 90900, 22519, 170032, 136154, 85322, 30019,
    31172, 300, 145368, 23229, 100687, 75761, 606, 76458, 257205, 9441, 41165, 155827, 137817,
    122240, 13448, 225844, 136673, 134933, 1291, 131680, 302234, 10512, 28238, 223644, 190298,
    33629, 146641, 1405, 75874, 100944, 51014, 223587, 30167, 100269, 251585, 225062, 197727,
    65162, 185465, 35913, 147444, 220052, 191838, 137517, 81320, 241246, 12485, 161688, 155333,
    32364, 93172, 48623, 173543, 171477, 118319, 14826, 240992, 13820, 13837, 156405, 315161,
    81530, 181610, 147731, 207331, 25954, 347644, 300684, 15829, 222739, 223911, 346579, 328026,
    334623, 102289, 94712, 329994, 245551, 204895, 319670, 189678, 269251, 310283, 46992, 26937,
    97291, 234562, 270869, 326997, 234594, 108296, 328114, 255554, 357793, 80090, 188469, 313202,
    310503]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [35277, 37302, 52744, 75458, 22355, 9219, 100644, 170032, 214802, 22519, 136154, 90900, 154033,
    111854, 145368, 80334, 854, 85322, 37649, 337, 23229, 41308, 76193, 24298, 31322, 23022,
    278687, 136673, 1091, 190036, 155827, 13448, 33629, 146641, 63732, 1166, 51014, 243016,
    266024, 302234, 28238, 188797, 203665, 76985, 144021, 190298, 28329, 241979, 134924, 170981,
    24286, 248904, 223587, 1175, 1291, 23278, 100269, 65133, 225062, 197727, 65162, 104818, 64907,
    235971, 30389, 81320, 12485, 159471, 155333, 177316, 211084, 223441, 173543, 14826, 156590,
    87578, 53211, 122529, 13820, 156405, 28685, 147731, 81586, 138320, 300684, 318758, 223919,
    329994, 363186, 310283, 288395, 125813, 270869, 326997, 108296, 328114, 255554, 307169,
    279263, 80090, 341466, 355307, 182986, 310503]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [37184, 75414, 37565, 35277, 82040, 214796, 37302, 242793, 114053, 9219, 90900, 22519, 145368,
    22772, 9651, 22635, 23229, 854, 85322, 75761, 606, 63699, 154145, 257205, 122240, 93136,
    40928, 146641, 113784, 63649, 1175, 76458, 41165, 10512, 28238, 151968, 215344, 137817,
    348189, 223644, 58232, 144021, 190298, 38118, 25954, 134924, 100944, 247066, 51014, 100269,
    64879, 235971, 35913, 2061, 56883, 137517, 28543, 293842, 12485, 155333, 216161, 133757,
    232880, 93172, 211084, 223441, 173543, 13820, 24861, 81530, 25826, 67342, 275375, 147731,
    81586, 29355, 347644, 15829, 244137, 312690, 253958, 94712, 320871, 245617, 130703, 46992,
    353584, 310693, 270869, 326997, 357793, 188469, 342023]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat := [9057]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [219397, 30934, 37302, 37829, 27503, 35277, 22355, 52744, 146, 22456, 102340, 50725, 40847,
    75489, 9172, 169966, 109529, 63198, 99545, 146641, 54954, 37844, 119995, 55098, 111545, 75599,
    9300, 247, 31322, 50906, 9245, 104167, 9210, 31574, 63400, 9498, 119951, 29907, 22555, 337,
    358, 34771, 37649, 27601, 183166, 257839, 52732, 154033, 27724, 9692, 270121, 82118, 91618,
    235651, 111854, 23022, 145368, 241979, 9930, 271088, 63732, 23229, 86811, 104313, 158933, 854,
    206004, 64300, 170334, 63960, 40422, 225710, 146716, 197353, 23831, 55635, 1175, 30188, 23460,
    265262, 83187, 127683, 221783, 1221, 223587, 35828, 236077, 309308, 170201, 206026, 87112,
    302234, 75918, 120734, 24298, 114350, 1051, 183524, 86879, 23377, 34295, 109636, 1091, 202457,
    794, 114093, 10966, 103444, 55741, 249233, 247066, 1440, 86835, 31335, 55845, 89425, 241157,
    146813, 252612, 33702, 134591, 265805, 57643, 77171, 120594, 243056, 1166, 243016, 76370,
    41263, 164648, 134644, 10376, 164590, 112340, 197727, 65162, 64907, 11530, 92655, 165283,
    92182, 80674, 203665, 121053, 137539, 112174, 269947, 31987, 144021, 25020, 118457, 80334,
    134924, 10009, 56204, 127394, 91900, 152018, 64186, 1490, 1629, 236622, 10865, 252582, 37627,
    23278, 117989, 262531, 730, 196249, 156550, 65082, 34359, 65133, 225062, 238029, 164891,
    87379, 235971, 12093, 92773, 56876, 144948, 188797, 51796, 31559, 11753, 76985, 102642,
    183640, 165538, 309701, 104762, 243572, 203411, 247230, 122240, 105415, 87578, 105583, 307517,
    24861, 123204, 166540, 185399, 270353, 138320, 261939, 39712, 3166, 34417, 77827, 302621,
    53021, 4292, 192230, 67543, 200890, 243084, 28360, 24286, 1213, 35604, 51163, 87100, 117884,
    127457, 101143, 36128, 221545, 104818, 200878, 65734, 190113, 145873, 161630, 28995, 121416,
    185925, 103867, 102920, 30250, 197968, 121488, 173792, 122877, 81320, 317103, 202506, 12406,
    38864, 166241, 175721, 84191, 4514, 92381, 105341, 39034, 93744, 177316, 267576, 226917,
    67758, 110147, 15437, 58392, 211084, 106170, 3835, 114577, 67894, 267627, 112745, 215850,
    243647, 166340, 198007, 58994, 165632, 173868, 51552, 223441, 68782, 173543, 263401, 121793,
    43615, 14826, 243699, 177404, 105633, 211943, 39063, 123092, 177107, 13820, 316359, 176656,
    36462, 34401, 114831, 272491, 28685, 114850, 50017, 24903, 303657, 177468, 236350, 57536,
    201020, 128637, 3181, 153978, 39744, 54193, 203832, 15142, 121912, 324683, 118491, 285470,
    207784, 300684, 363863, 244130, 363744, 189219, 113139, 216508, 221909, 257422, 302253,
    253821, 321653, 107473, 223919, 178261, 300840, 300856, 298031, 208170, 113220, 355061, 94710,
    44742, 245556, 249930, 350900, 315030, 348823, 311271, 150617, 277201, 242512, 61421, 53707,
    46525, 199124, 96723, 363312, 96766, 301231, 141344, 39967, 96917, 254983, 47026, 158708,
    125813, 275601, 20235, 323520, 323016, 310843, 349208, 40088, 108296, 359765, 180566, 208785,
    266721, 108409, 329857, 133385, 234728, 223527, 208936, 332316, 278569, 255860, 142685,
    341862, 205585, 360616, 181258, 359690, 355307, 256124, 231166, 182986, 195236, 221408]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [75376, 75458, 257010, 99559, 100644, 130026, 170032, 91445, 242681, 50240, 22939, 136154,
    33629, 28102, 82058, 286, 258509, 219474, 76518, 203576, 1035, 51014, 10456, 145528, 232577,
    82192, 278687, 1108, 23664, 55792, 248904, 41308, 197283, 28238, 120861, 122011, 112300,
    13448, 24841, 48318, 100929, 136673, 170981, 154145, 127417, 109712, 266024, 104411, 164788,
    89953, 112131, 257354, 201563, 240276, 315195, 206608, 127506, 241220, 159471, 43367, 13421,
    176898, 66879, 222329, 186282, 93995, 156405, 230132, 67303, 283163, 167274, 321529, 117059,
    8670, 180538, 194832, 279263, 286812, 344760]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [75376, 27434, 29821, 257010, 75458, 164248, 63139, 155147, 172802, 130026, 63411, 22822, 50240,
    136154, 83141, 27839, 188630, 104110, 10456, 901, 260746, 75658, 278687, 48283, 82058, 82192,
    100929, 1035, 23664, 41190, 248904, 23249, 203614, 240210, 13448, 160693, 85360, 48318,
    317401, 1108, 136673, 170981, 154145, 260731, 109712, 50283, 222235, 55792, 64023, 266024,
    27902, 129503, 215126, 164788, 98808, 226247, 112131, 257354, 201563, 129984, 315195, 159471,
    216146, 13421, 176898, 66879, 148270, 34580, 279858, 42883, 14924, 156405, 270313, 85982,
    122729, 251243, 340327, 347233, 70151, 289900, 180538, 108269, 348953, 342023]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat := [9057]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [9057]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,7,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,5,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,7,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,5,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,3,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,3,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,1,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,3,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,1,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,1,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,7,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,5,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,7,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,5,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,3,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,3,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,1,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,3,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,1,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,1,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,-1,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,-3,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,-1,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,-3,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-1,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,-5,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,-7,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,-5,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,-7,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-3,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-1,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-3,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-1,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-3,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-1,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-5,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-7,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-5,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-7,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-3,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,7,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,5,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,7,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,5,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,3,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,3,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,1,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,3,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,1,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,1,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (5,2,5) (-5,7,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (5,2,5) (-5,5,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (5,2,5) (-7,7,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (5,2,5) (-7,5,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,3,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (5,2,5) (-5,3,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (5,2,5) (-5,1,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (5,2,5) (-7,3,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (5,2,5) (-7,1,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,1,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-1,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-3,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,-1,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,-3,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-1,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-5,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-7,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,-5,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,-7,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-3,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (5,2,5) (-5,-1,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (5,2,5) (-5,-3,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (5,2,5) (-7,-1,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (5,2,5) (-7,-3,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,-1,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (5,2,5) (-5,-5,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (5,2,5) (-5,-7,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (5,2,5) (-7,-5,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (5,2,5) (-7,-7,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,-3,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (5,2,5) (0,0,-1) (1,1,0) R10.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (5,2,5) (0,0,-1) (1,1,0) R10.union 0 :=
  done0

end Sun273568.Quad.Geo6.R10.NegZ
