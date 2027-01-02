/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R10Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R10.NegY
/-- Packed bitset 0 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask0 : Nat := sunMask% [
  "2f2f836f4f452fff23ef4f55ff0f2f6f0f01efffdf2f0f432f0f112f3f01ef4ffdaf0f03ef0f0fffcf9def",
  "8fe9ff8f992f0f277f2f8f6f66cf2f02017ff667af2323ff222fef46f12ff25f3f17d7ffffff2f2ff1ffff",
  "ffef03f16f0211fffa1d2f0221ff0211ffffff3f23a32ff2c52ff2c52ff261aff663fffa4ffff2452ff2cf",
  "bff7d32ffa592ffa63eff665aff3416ff243ffffff2ff261fff25f2ff2e1ffffff2ffaf3ffffff2ffa07af",
  "ff03fffe0f6ffa232ffa0f2ffe43fffe1b3ffb13effe47affb0b6ffe03ffff1faffef3ffff132ffa237fff",
  "c7afaa89af8a8faffa8daf8aa9ffaa8fff9b99affa8faf8eebffffffafaa89efcecdaf8b89ef8a8fff8f9d",
  "af9aa9ff8a99afaaabffefcd6f66c56f46456ff665ef4f45ffc64f6f464ffff6cf7f46476f4e55ffffffef",
  "46cfef474defceedff465defeeefffcedd6f4665ff67e5af3a892ff20f2ff209ff0209ff220f6f22f92ffa",
  "0f3f175b2f0a392f2a09eff64daf2b2b6f664fff821dff0629ff821d2f023fbf33abff3f91ff1f113fff11",
  "ff5f5dff1fff7f3f11ffff5f3f9f5b3f1f113f3ff1ff5f55bf1f11ff1f11ff1f1dbf1f31ff1f11bfff31ff",
  "bf916f67cd6f47476ff7e7ef47cfffc74f6f47556fff4f7f5f476f6f77efefedffffffef47456fe767ffdf",
  "dd6ff7f5ff4f55ffffff7f67c56f6fc52f02413ff221ffffffff8f0f6f02012ff20f3f17532f0a512f2a01",
  "effecdaf0b01ef8affff021daf8fafffffff2f02213f23a3g108/2f6fa32f6f2f2fff23af6f23ff6f2f6f6",
  "f233fff2fafeffbff6fb32fef63fffff7afff63ff6f23ffff3g13/afefbb3fefa36ff6c5af8b896ff645af",
  "0211ff0f0f6f02116ff6ff2f86432f0a112f2a0fef4765ff0309ffff01ffffff2f0621ff8a992f02213f23",
  "a3af3f89af0329aff30daf83f9ff230fff1319aff30fef674faf8b19ff2b49ef47fdaf0719fffb2bff031f",
  "bfff29ff4359af232bff67dd6f67c52faa412ff241af2241ff824f6f824f2ff24f3ff7532f2a732f3a43ff",
  "7f55af43516f02c1ff227f3f02e1ff0651af8ae93f23c16f66c57f46456ff665ff5757ff464f7f5755ffff",
  "ff6f4647ffffff6f6f47ffd7f5efffef6f46c5ffffff6f466fffcefdef66657fefc5ff66d5ffcefdfff645",
  "ff66f7ff465fff4645fff6cfff4647ffff55ff6ee5ffcecdff67f7ff4745ff47ddff4675fff655ffceedff",
  "ffdd6f66ff6f47ff6ff6f7eff6ffff56ff7f6ef7fff6ff6ffef77f4efd6f6ef5ef46f5ef4ff56f46f5ff46",
  "fd6f46f5ff46f5ff46f5ff77f52fb2a12f82f9ffffffaf82f1ff82af6f82212fff2f2f86f32faa332faa23",
  "ffceedaf8321ef82a1ffffff2f8f21ff863f2f8f21ffb3f5eff6d5af7233aff211af8291ff421feff2fbaf",
  "f21faf065fbf0a11af2f11ffffffaf1311ef02ffff125daf0635fff219fffffffff7d5"]

/-- Packed bitset 1 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask1 : Nat := sunMask% [
  "2f2f836f4f452fff23ef4f55ff0f2f6f0f01efffdf2f0f432f0f112f3f01ef4ffdaf0f036f0f0fffcf9def",
  "8fe9ff8f992f0f277f2f8f6f66cf2f02017ff667af2323ff222f6f46f12ff25f3f17d7ffffff2f2ff1ffff",
  "ffef03f16f0211fffa1d2f0221ff0211ffffff3f23a32ff2c52ff2c52ff261aff663fff24ffff2452ff2cf",
  "3ff7d32ffa592ffa63eff665aff3416ff243ffffff2ff261fff25f2ff2e1ffffff2ffaf3ffffff2ffa07af",
  "ff03fffe0f6ffa232ffa0f2ffe43fffe1b3ffb13effe47affb0b6ffe03ffff1f2ffef3ffff132ffa237fff",
  "c7afaa89af8a8faffa8daf8aa9ffaa8fff9b99affa8faf8eebffffffafaa89efcecdaf8b89ef8a8fff8f9d",
  "af9aa9ff8a99afaaabffefcd6f66c56f46456ff665ef4f45ff464f6f464ffff6cf7f46476f4e55ffffffef",
  "46cfef474defceedff465defeeefffcedd6f4665ff67e52f32892ff20f2ff209ff0209ff220f6f22f92ff2",
  "0f3f175b2f0a392f2a09eff64daf232b6f664fff021dff0629ff021d2f023f3f33abff3f917f1f113fff11",
  "ff5f5dff1fff7f3f11ffff5f3f1f5b3f1f113f3ff1ff5f55bf1f11ff1f11ff1f1d3f1f31ff1f113fff31ff",
  "3f916f67cd6f47476ff7e7ef47cfff474f6f47556ff74f7f57476f6f77efefedffffffef47456f6767ffdf",
  "dd6ff7f5ff4f55ffffff7f67c56f6fc52f02413ff221ffffffff0f0f6f02012ff20f3f17532f0a512f2a01",
  "effecdaf0301ef8affff021daf8fafffffff2f02213f23a3g108/2f6fa32f6f2f2fff23af6f23ff6f2f6f6",
  "f233fff2fafeffbff6fb32f6f63ff7ff7afff63ff6f23ffff3g13/afefbb3f6fa36ff6c5af8b896ff645af",
  "0211ff0f0f6f02116ff6ff2f06432f0a112f2a0fef4765ff0309ffff01ffffff2f0621ff8a992f02213f23",
  "a3af3f89af0329aff30daf03f9ff230fff1319aff30fef674faf0b19ff2b49ef47fdaf0719fffb2bff031f",
  "bfff29ff4359af232bff67dd6f67c52f22412ff241af2241ff024f6f024f2ff24f3ff7532f2a732f3a43ff",
  "7f55af43516f02c1ff227f3f02e1ff0651af8ae93f23c16f66c57f46456ff665ff5757ff464f7f5755ffff",
  "ff6f4647ffffff6f6f47ff57f5efffef6f46c5ffffff6f466fffcefd6f66657f6fc5ff66d5ffcefdfff645",
  "ff66f7ff465fff4645fff6cfff4647ffff55ff6ee5ffcecdff67f7ff4745ff47ddff4675fff655ffceedff",
  "ffdd6f66ff6f47ff6ff6f7eff6ffff56ff7f66f7fff6ff6ff6f77f4efd6f6ef5ef46f5ef47f56f46f5ff46",
  "fd6f46f5ff46f5ff46f57f77f52fb2a12f82f9ffffffaf82f1ff82af6f82212fff2f2f86f32faa332faa23",
  "ffceedaf83216f82a1ffffff2f8f21ff863f2f8f21ffb3f5eff6d5af7233aff211af0291ff421feff2fbaf",
  "f21faf065fbf0a11af2f11ffffffaf1311ef02ffff125daf0635fff219fffffffff7d5"]

/-- Packed bitset 2 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask2 : Nat := sunMask% [
  "ffefabffffffefff2befeg13/abffffffbfff7bffafbfbfff6befffffefefefefef2fffefffefefeffffff",
  "fafff2fffffeg43/bfbg39/bfbg24/7g32/eff7fffffff7g23/7eff7f7ffffffeffffffff7fffff7g13/7g",
  "10/6feg21/6fefff67g12/effff7efffffefffeg29/e7ffbbbbffffffeffbafbffbfbg10/bbaffbafafffe",
  "bffffffbfafebefffeg19/afbfbbffffffafffafffffeg112/bfbg10/efffebfbg18/bfbffbffeg19/efff",
  "efeg11/abffffffbffbbffffbebffbffbg10/3bg16/3bffff7fbfbfffffffbfffbffbffff77g10/3ffffff",
  "fbfbffbffbfffbfffbffffffbfff7ffffffffeff7ffeff7g14/eg13/efffffeg11/efffeff7ffffffffeg2",
  "5/eg12/7g34/efffffeg17/efffffefffffeg12/7g118/efe7g36/efefffffefffffffe7fffff7efffeg25",
  "/efffffffffe7g28/7ffffffbg11/bffbbbg17/7fffffbg11/7fffbbfffffbbffffffbffbfag10/32fafef",
  "fffff77fffff3faff32g15/ef6fefffffffeg19/2ffff7ffaffbag117/efefffffffeff76g17/7g11/77ff",
  "ffffffefeffff7f7efffefffe7f7ffffffefffeg18/7g110/efffffffffeff7ffeff7g17/7ffeg13/effff",
  "ff7ffefeff7ffe7g17/7g17/babg15/3fffff7ffffff3bffff6ffffffbg10/7bffffefffff7g22/7ffffff",
  "7g10/7g11/7ffffabfffff7g11/33fffef7fffafbfffeg13/7g15/effffff3g14/"]

/-- Packed bitset 3 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask3 : Nat := sunMask% [
  "fffffbg41/bg11/bg14/efffffeg69/bfbg41/bg24/7g43/7g23/7fff7f7g15/7fffff7g50/eg23/eg260/",
  "bfbg17/bg18/bfbffbg26/eg14/bfffffffffbg25/bg17/bffffffbfbg14/bg26/bffbffbfffbg14/7g11/",
  "7g40/eg15/eg50/7g202/eff7g36/efeg14/7ffffffeg29/eg134/7g11/7g11/7g53/7ffeg166/7g29/7g1",
  "40/efffffffffeff7g23/7ffeg28/7ffe7g35/bfbg21/7fffffffbg11/bg11/bg33/7g17/7g11/7g11/7g1",
  "1/3ffffeg48/3g14/"]

/-- Packed bitset 4 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask4 : Nat := sunMask% [
  "ffefabffffffefff2bg16/bbffffffbffffbffffffbfff6bg14/efafffefffefefefffffffag53/bfbg39/",
  "bfbg24/7g43/7g23/7g12/effffffff7g30/6g23/6feg23/eg299/bfbg25/efffefeg11/ag10/bg10/bffb",
  "g11/bg16/bfffffffbfbg14/bg16/bfffffffbfbfffffffffbg67/eg53/eg53/eg17/efffffefffffeg131",
  "/eff7g36/efeg14/7ffffffefffeg25/eg81/7g41/eg10/7eg10/7g11/7eg15/efefffffffffeg19/effff",
  "7ffeg135/7g30/7g170/efffffffffeff7fffff7g20/eg25/eff7ffeg36/babg21/7ffffffbbffff6fffff",
  "fbg11/bg10/7g22/7g17/7g11/7g11/7g16/eg41/effffff7g14/"]

/-- Packed bitset 5 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask5 : Nat := sunMask% [
  "g150/bfbg41/bg60/7fffffff7g23/7fff7f7g15/7fffff7g24/eg23/efeg23/eg262/bg17/bg18/bfbffb",
  "g40/abffffffbfffbffffffbffbffbg10/3bg16/bbffff7fbfbg11/bg32/bffffffbfffbffffffbg12/eg4",
  "3/eg11/eg54/7g202/eff7g36/efeg21/eg29/eg46/bg11/bg40/7fffbbg13/bffbg12/32fbffffffff77f",
  "ffffbffff32g15/ef6fffffffffeg19/2ffff7ffafffag131/7g30/7g27/7f7g29/7g110/efffffffffeff",
  "7fffff7g17/7ffeg23/effff7ffe7g59/7ffffffbbffff6ffffffbg22/7g22/7ffffff7g27/bg18/bffffe",
  "g25/7g22/bg14/"]

/-- Packed bitset 6 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask6 : Nat := sunMask% [
  "g150/bfbg41/bg60/7fffffff7g23/7fff7g17/7fffff7g50/eg23/efffffeg47/eg23/efffffeg13/eg39",
  "/eg124/bg14/effbg18/bfbffbffeg38/bg17/bg17/bg17/bg50/bffbffffffbg10/bg12/eg37/efffffeg",
  "15/eg11/eg38/7g202/eff7g36/efefffffeg15/eg29/eg10/7g35/bg11/bffbbg40/bg30/7g11/7ffffff",
  "ffeff7g20/eg32/7ffeg121/efffffffffeg34/7ffffffffefffffffffefffffffefffffffffeg22/7g110",
  "/efffffffffeff7g23/7ffeg23/effff7ffe7g17/7g35/bfffff7fffffffbg11/bg45/7g34/abg17/bffff",
  "efffffafffffeg36/bg14/"]

/-- Packed bitset 7 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask7 : Nat := sunMask% [
  "ffafa36f6f6f6fff2bffff7fff7fff7f3fbbffffff2feff3ffffff2fbf63ffffffff6ff7ffafafffefffef",
  "afefffafff6f6f67ffffbffff7ff6ff7ff7ff7g11/7g11/bffbfbg21/eg17/2fbfffffb7g18/ef6fffef7f",
  "ff7fffff7g13/7fffeffffff7g18/effff7g12/6fff6fffffff7ffff7fffffffffbf3ffffff7fffffbffff",
  "bfffffffffbfb3ffbffaffff3ffffff3ffbf3ffffffeg260/bag10/bffffffbfffffffffbbffbffbafbfbg",
  "13/eg11/efffefefffefffffafafffffffffeffffffbbfffbff3ffff7f7fff3fffff7fff7fffff3fbfffff",
  "7fbfbg11/3ffbffffffff7ff7ffffbfffff7fbfbff7ff7g13/bbffefffffffff7g17/7f7fff7fffff7f7g1",
  "1/efffffffffef6g23/6g21/7f777f7ff33bg12/7f3bbbffffbg13/7f7f7g27/bfbfffffff7f777ffff3bb",
  "g110/eff76fef6f6fff6g23/efefefffffffff7fff77ffffffefff6g11/7g28/7eg11/effff77fffffffff",
  "33fbg11/bg20/7f7fffffafffffffffaf2fffafffff77fffff3bbffffefeff76feff32fbfffffff777fff3",
  "bbffff32fef6g11/6f6fffffffff6f7g17/2ffff7ffefefeffff7ffffefffffefffefffffbffffbg15/bff",
  "bffffbffffffafbbfbffffffefefffffebffffefffbfffffffeg14/bfff7f7ffffff7fff7fffff7fffffff",
  "7ff7ffffffff7ffff7ffffff7fff7g64/76ffff7fffff7ffff7ffffff7efff6ff7g11/7ffffffff6ff7fff",
  "fffff6ffffffff7fff7g16/efffff67ff6ff7fffff7g10/7fffffffff6ffff7ffffffeg11/ef6ff7ffefff",
  "ff7fffffeff7ff6g12/7fffff3a3g17/bfff7fffff3bbffff2ffffff3g11/3g10/6g17/27fff7ffffff77f",
  "ffffffff7ffff777ffff33ffff7bfff7ffffff3g10/2g29/abg10/effffff7g11/7ff"]

/-- Packed bitset 8 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask8 : Nat := sunMask% [
  "ffefabffffffefff2bg14/3fbbffffffafeffbffffffbfbffbffffffff6fffffefafffefffffafefffafff",
  "efef6fffffbffff7g38/bfbg39/bfbfffffbg62/7g18/effff7g12/eg28/7g36/eg23/eg261/eg10/bg16/",
  "bfffbffbafbfbg25/efffefeg11/afffffffffeffffffbbfffbff3g26/3fbfffffffbfbg11/3ffbg16/bff",
  "fffffbfbfffff7g13/bbg44/7g21/ef6g23/6g31/7g83/7g117/eff7g36/efeg14/7ffffffefffeg40/7eg",
  "11/effff7g48/7fffffeg15/effffff7g12/eg22/7ffff7ffffff7efef6g11/6g11/6g19/effff7ffefefe",
  "g131/7g30/7g76/6g15/7g11/6ff7g11/7ffffffff6ff7ffffffff7ffffffff7g20/efffffffffeg29/eg2",
  "3/ef6ff7ffeg14/7ff6g18/7abg17/bfff7ffffffbbffff6ffffffbg11/bg10/7g17/2ffff7g17/7g17/7g",
  "22/6g29/ag11/effffff7g14/"]

/-- Packed bitset 9 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask9 : Nat := sunMask% [
  "ffefb3ffffff6ffffbg14/3fbbffffff2feff3ffffff6fbff3ffffffff7ff7ffafffffefffffafefffafff",
  "ef6f6g10/7ffffffff7g29/bfbg39/2fbfffffb7g26/7g34/7g23/7g12/7fff6g24/7g27/bfbfffbffeg11",
  "/bffffbffffffeg261/ag17/bfffffffffbbfffffbafffbg25/efffefefffefffffbfafffffffffeffffff",
  "bbffffff7g28/bfffffffbg28/7ffffbfffffffbg21/bfffefffffffff7g53/ef6g23/6g27/7g19/7g21/7",
  "g43/7f7ffffbg112/eff7ffffff7g31/eg14/7g10/eg40/7eg28/7g36/7fffffeg22/7g12/eg22/7ffff7f",
  "fffff7efff6g11/6g11/6g19/effff7ffefefeffff7g14/efffffbffffbg15/bffbg23/efefffffebfffff",
  "fffbfffffffeg14/bfff7f7ffffff7g20/7ffffffff7ffff7ffffff7g85/7g11/6ff7g11/7ffffffff6ff7",
  "g17/7g20/eg39/eg11/eg11/efefffffeg17/eg18/7b3g17/bfff7fffff7bbffff2g18/3g10/7g17/27fff",
  "7g29/bg17/bg10/2g29/abg10/eg21/"]

/-- Packed bitset 10 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask10 : Nat := sunMask% [
  "g111/7ff7ff7g29/bffbfbg39/3fbfffffbg25/ef7g34/7g18/effff7g12/6fff7g24/7g36/eg11/7ffff7",
  "ffffffeg260/bag10/bg16/bbfffffbafffbg25/efffefefffefffffafafffffffffeffffffbbfffbfffff",
  "ff7f7g13/7fffff3fbfffff7fbfbg11/3g11/7fffffffbfffff7fbfffffff7g13/bg13/7g17/7f7g33/ef6",
  "g23/6g21/7f777f7g19/7g21/7f7g39/7f777ffff7g112/efff7fef6f7g27/efffefffffffff7ffff7g10/",
  "6g11/7g28/7eg28/3fbg11/bg28/ag15/afffff77g12/effff76ffffbg10/77ffff3bbffff32g15/6g11/6",
  "g19/2ffff7ffefefeffff7g25/bg15/bg35/bg31/bg12/7g17/7ff7ffffffff7ffff7ffffff7g85/7fffff",
  "ffefff6ff7g11/7ffffffff6ff7ffffffff6g39/eg29/eg11/eg11/eg44/7b3g17/bfff7fffff7bbffff2g",
  "18/3g10/6g17/2ffff7ffffff7g15/7f7ffffbg17/bg10/2g29/ag11/eg21/"]

/-- Packed bitset 11 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask11 : Nat := sunMask% [
  "g123/7g11/7g14/bfbg39/bfbfffffbg31/7g23/effffff7g18/effff7g12/efff6g24/7g36/effff7g18/",
  "eg260/bg11/bg20/bfffafbfbg25/efffefeg11/ag16/bbfffbff3g10/3fffffffff7fffffffbfffff7fbf",
  "bg11/3ffbg16/bfffff7fbfffffff7g13/bbg44/7g11/eg11/6g23/6g30/77g39/7f7g41/7g117/eff7g36",
  "/efeg14/7ffffffefffeg40/7g17/7g13/bg11/bg28/bg11/7fffbffffff7ffffffbbffffeg10/32fbffff",
  "fff777fffffbffff32g15/6f6fffffffff6g19/2ffff7ffefffeg54/bffffffffbffbg47/bg16/7g30/7g7",
  "5/76g10/7g11/7efff6ff7g11/7ffffffff6ff7g21/7g26/eff7fffff7g20/eg23/eg64/bfff7ffffffbbf",
  "fff2ffffffbg11/bg10/7g22/7ffffff7g33/7g17/6g29/bg11/eg21/"]

/-- Packed bitset 12 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask12 : Nat := sunMask% [
  "g110/7fff3f37fffff7ffff7fffff33ffffffff3ff3ff3f3fffffffff3f3g11/3fffffbbffffffff7f33ff",
  "ff3bg17/eff7ff6ef6ffe6feff6g12/ef6ff6eg13/6ffe6fffffffeg17/6ff66ffff77f6ff6eg10/eg11/e",
  "6feffffffffe7f6fffef6ffe6feg11/7fff7fffffffefff6ffffeefffff7feffeffffff7fffffff7g11/bf",
  "fbffaffaafbfffffffaaffffbfbfaffaafafafffffffffafafafffffffbfbfbg15/bbbffffbbfafaeaffff",
  "fffff77ffffffff7ff77fef7fffffe67f6f7feffff6eg27/6fffffeeeffff77fefeeefffffff6f66fffff7",
  "ffffffff3fffaf2fffffffefffffefff6fafffafffaf3fbg21/afbfeg15/afafffbfbf2fafbg19/3fff3ff",
  "fffffff3fff7f3fbfffff7f3fbfffffffff3f3fffffffffbf3f3fffbfbfffff7fffffffff7f3fbfff3ffff",
  "fffff7fffffefef6fffefef7fffffefff6f6fff6g19/eg11/6fefffffefffffffefffffff7g233/7fff7fe",
  "f6f7fff6g19/7fff6fffefffffffff7fff6g11/6g11/7g19/7ffffffff6g11/66fff62g10/2g43/affffff",
  "fff262fffbbbfff262fffffffff7fffbf3f2fbff32fafffffff333fff3fbfaff32g15/7f6fffffffaf3fff",
  "fffbag11/2fff777fef772ffff7ffffffffbfbbff3ff37fbf73ffffbbg11/37f3g11/3f3b7g15/bbfffff7",
  "7f7f33ffff3f7fffffff3g17/6fff6ffff7fffff67f7g11/6g11/6fff6fffffffefffeffffeffffffff6ff",
  "66fffffffeffeef7g13/effffff66fffffffff667fff6ffffff6efff6g11/6eg10/6g12/7ffffff7ffff77",
  "g16/eff7ff7ff6ff6ffeff6fffff7ff7ffffffff6ff6g14/effffffffeg14/7fffff6fffff7fffff7fffff",
  "7ffffffffbffaffffffffaffffffff6ff6fffaf2fff2f2g11/2ffa2fffffffafff2ffffeafffffff6fff2f",
  "fff7ffafff6ffff7fffffeffbf7b3faffa3fafeeffffef3fefffffaffaffaf2fffffffffafafffffffffaf",
  "bfbfffaffffffe7fef2efffffb3g13/"]

/-- Packed bitset 13 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask13 : Nat := sunMask% [
  "g117/7fffff7g11/7ffffffffbffbffbfbg41/bfffffbbg30/7ffff7g14/eff7eg17/efffffffeg17/efff",
  "6ffff7fffff7g24/6g19/efff6feg23/efffffffffefffffffeg35/affbffbg15/bfaffbafafbfffffffff",
  "bfafeg27/bbbfffffffafffbg151/bfffafbfbg41/afafffffffbfffbg19/bfff3fffffffff7fffffffbff",
  "fff7fbfbg11/3g11/7fffffffbfffff7g13/bfffbg19/efffffff7g15/eg19/eg11/6g23/7g241/7fffff7",
  "g27/eg13/7g11/7g11/7g111/bf3fffbbg22/7f7fbff32fbfffffff777fffffbfaff32g15/7f6fffffffff",
  "7g19/2ffff7ffefffag27/7g19/7g15/3f7g23/7fffbg33/efff6g25/eg15/6fffffffeg17/eff76g34/76",
  "fffffffff77g11/7efff6g23/6g12/7g11/7g23/7ffeff7fffff7g17/7ffeg23/eg14/7g11/7fffff7g35/",
  "7ffffffbfffff2g17/6g11/7g22/7ffffff7g15/7f7fffff7g22/bffff6g29/bg11/effffffbg14/"]

/-- Packed bitset 14 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask14 : Nat := sunMask% [
  "g114/7g32/bffbfbg29/bbffffffff7fbfffffbg27/7fff7g19/7g17/6fffefffffffeg17/6fff7fffffff",
  "7g47/7g17/7g65/bffbafbg13/bfbffffbefbfbfffffffffbfafeg27/bfbfffffbg133/bg19/bfffbfffff",
  "ffbg41/afbfffbfbfffeg21/3fff3fffffffff7fffff3fbfffff7fbfbg11/3g11/7fffffbfbfffff7g11/b",
  "g21/efef6fffeg19/7g19/eg11/6feg21/7g237/7fef6f7fff6g23/efffefffffffff7fff7g11/6g11/7g1",
  "01/afffffffffaf2fffbfbfff7g19/6fbffb2fffffffff7f7fff3fbffffb6g15/7f6fffffffff7g19/2fff",
  "7fffefffeg47/7g15/3f7g15/bfffffff7fffffffffbg27/6fff6g13/7g11/6g11/6fff6fffffffefffeg1",
  "7/6g35/7fffffffff7fffff7fffffffefff6g11/6g11/6g45/7fffff6g29/6g23/eg81/6g29/6fffffag11",
  "/3g11/7g15/7f7ffffb3g11/7g10/bffff2g29/ag11/efffffffbg13/"]

/-- Packed bitset 15 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask15 : Nat := sunMask% [
  "g114/7g29/3ffbffffbfffffffff3fbg11/bfffffbbffffffff7fbbffffbbg30/6g41/eg29/7fffff7ffff",
  "feg37/7fffff7g83/bffaffbfffffffaaffffbfbffffaeg13/bfafafffffffbfbg17/bbbfffffbg40/e7f7",
  "ffffffffeg28/efffffeeffffffffefeeefffffff6ffeg20/afffffffefffffefffffffffafffffffbg23/",
  "bg17/afbfffbfbfeg23/3fff3fffffffffbfff7g23/3fbfffffffffbfbfffffbfbg17/bfffff7g17/effff",
  "fefffffffffefffffffff7g19/eg11/eg265/6fffff6g27/eg13/7g11/7g40/eg11/e6fffeeg64/ae2fffb",
  "bbfffff6g17/6fbffb2fffffffffbf7fffbfbfaffb6g17/6fffffffafbffffffbag17/7fefff6g23/7ffff",
  "fffffbg29/bf7g15/bfffffff7fffbfffffbf7g25/eg14/eff7g44/eg11/effffffffeffeg24/6ffffffff",
  "feg13/efffeg11/eg11/eg19/7fffff7g19/7fffff6fffffeg11/7g35/eg50/eg20/7fffff6fff6g13/2ff",
  "a2fffffffafff7ffffeafffffff7fff3g11/7g10/effffff7faffa3fafeeffffef3fffffffaffaffffag21",
  "/bfbfffffaffffffe7fefaeg20/"]

/-- Packed bitset 16 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask16 : Nat := sunMask% [
  "g116/7g17/7fffffffffbfffffffbfffffffffbf3g11/3g17/3fffff3g31/7g17/eg23/6g29/efffff7g13",
  "3/bfffffbfffffffafffffffffbfffffffefffffffffbfafefffffffbfbfbg15/bfbfffffbg127/bfffbfe",
  "fffffffefffffefffefffffafffffffbg21/afbg17/afafffffffeg23/bfff3fffffffff3fffff7g23/bg1",
  "1/7f7fffffbg17/bfbfffbg23/efff7fffffefffff6g23/eg11/6fffffffeg15/7g241/7fffff6g27/eg13",
  "/6g11/7g123/bf3fffbfbfffff7g13/bf7f7fbfff2fffffffff7f7fff3fbfafff7g15/7f6fffffffaf3g23",
  "/7f7fefff2g23/7fff7g19/7g15/3f7g23/7fff3fffffbf7g25/eg71/eg39/6fffffffff6fffff6g11/eg1",
  "1/6g37/7g25/efffffeg47/eg71/efffafefff7g13/bfff6fffffffafff3fffffag19/bfff7g15/7f3ffff",
  "f7fffefffffef7g15/eg23/bfbg11/7fff2fffffff7g13/"]

/-- Packed bitset 17 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask17 : Nat := sunMask% [
  "g150/bfbg23/bg17/bbbfffbbg30/7ffff7ffffff6fffff6ffff7eg17/6fffff6fffff7ffff76g11/effff",
  "7fffff7ffffffffeg15/efefffffffffefefffefefffffeg23/efffffefffefffffffeg15/efffffffbfbb",
  "ffffffffaffbffbfffffffafefffffffaffbafafafffffffffbfafefefffffafafbfefebafffffffffbbbf",
  "fffbffafbbafffeg111/bfbfffbfffbfefffffffcfffffefefefbfffffffffbf9fffffcg15/afbg11/efbf",
  "ffffafffdfffefdg17/5f7fbfff3fff7fffff1fffff3f3fffff7fffdfffffbf7fff3fffffff7fffdfffffd",
  "f3fffffffff3fffffdfffbfffbfffffffef7fffffffffefffffff5fffffefffef4fffefffffffdfffff6ff",
  "fffeg11/4fffefefffffffffefffffff5g231/bf6fffbf7f3fffff3fffffffff7fffffff6fbfffbfafefff",
  "ffefffffff6fffffffafff7fff6f7fffff3g13/afffffbfeg21/bffbffff1fffff9fffffffffbf9fffffbb",
  "g34/3f3fff9fffffdf7fff7fffafbfffff7f7fbff32faff3ffff377fff3f3faff32g15/3b6fefffffef7g1",
  "9/2fff77ffaff32fff7fffff7fffffbf7fffff7fff3fffff9f7fff9f7fffff7fffffffff3f7fff3f7fffff",
  "7g21/3fffff1g11/7g15/eff76fff77ffff77ffff7f7fffffffefe7g10/6f6fffffffefffffff67fffffff",
  "fefe76g22/7ffffdffffff76fffffffff47ffff4ffffff7efffc7ffffff7fff6feg15/77fffff7ffff67ff",
  "fff7g14/efeffffff7ffeff7ffeff7ffff7g12/7ffeg23/efffffff67ffffffffef6fffff77fffff7g28/8",
  "3ffffa7ffef8f2fafff2faf87ffffffffbfaf6fffffefaf8f3g21/97ffbf9f7ffffbg10/7b3fffffffff8b",
  "ffffcg12/b3fffcg11/2g11/1f3fff1fffff7b7fff3ffffffbg14/"]

/-- Packed bitset 18 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask18 : Nat := sunMask% [
  "g150/bfbg41/bg165/efffffeg23/efffffeg11/eg35/eg13/efffffffffefffffefeg11/efffffffffeff",
  "fffefeg21/eg139/eg21/bfbfffffeg83/bg23/bg35/bfffffffffbg23/eg13/efffffffffeg13/efffffe",
  "g15/eg11/eg241/eg39/efefffffeg15/efffffffeg21/eg37/bg23/bg41/bg17/bg15/bfffffffbffffff",
  "fffag23/eg35/ag131/eg29/efeg11/efffffffffefffffffefffffffffeg133/efffffffffeg29/eg23/e",
  "fffffffeg161/afffffeg17/eg11/eg51/"]

/-- Packed bitset 19 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask19 : Nat := sunMask% [
  "g150/bfbg41/bg37/7ffff7ffffff7fffff6ffff7g18/6g11/7ffff7g12/effff7fffff7g24/eg19/effff",
  "feg23/efffffefffefffffffeg35/affbffbfffffffafffffffffaffbbfafefffffffffbfafeg37/afffag",
  "135/efffffeg15/bfbfffffeg37/ag31/bfff3fff7fffff3fffffff3fffff7fffffffffbf7fff3g19/3g19",
  "/bfffbfffffffff7fffffffffeg13/efffffffffeg13/6fffffeg11/6fffeg11/efffffff7g233/6g41/ef",
  "ffffefffffffeg75/7g23/bbg34/bf3fffbg27/bff32fbfffffff377fffff3faff33g15/7f6fffffffff7g",
  "19/2ffff7ffeff72g127/efff6g17/7fffffffeg15/eg16/7ffffffffeff76g129/efffffffffeff7fffff",
  "7g17/7ffeg23/efffffff67g10/efffff77g41/7ffffff3fffff7g17/6g11/7g22/7ffffff7g27/abffffe",
  "g12/b7fffeg11/ag13/7fff3fffffff7g10/bg14/"]

/-- Packed bitset 20 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask20 : Nat := sunMask% [
  "g152/bg23/bg17/bfffffbg31/7g17/7g23/7g11/7g53/eg13/efffefeg29/efffffefffefffffffeg35/b",
  "fffffbfffffffafffffffffbfffbfffefffffffffbfafefffffffbfafbfffffbfffffffffbfbfffffffbfb",
  "fag115/bfbfffbfffbfefffffffcfffffefffeg13/9fffffcg15/afbg13/bfffffafffdfffefdg21/bfff3",
  "fffffffff1fffff7f7fffffffffdfffffbf7g15/dfffffff3g15/dfffbfffbfffffffff7g17/5fffffefff",
  "ffcg11/dg11/eg11/4g23/5g233/7fffffffbfffffbfffffffff7g13/bfffefffffefffffffeg75/5fffff",
  "dg17/bg35/3f3fff9g23/7fffbfffafffffffff7fffff3fbfafffbg15/3fefefffffef7g23/7fffefffag1",
  "5/bf7fffff7fff7fffffdfffff9f7fffff7fffffffff3f7fff3f7g27/3fffff1g27/efff6g41/6g25/efff",
  "6g27/dfffffff6fffffffff4fffff4g11/cfffffff7fff6g29/6g33/eg13/7g39/eg19/6fffff7g45/efff",
  "2fafff7g13/bfff6fffffffafff3g25/bfff7g15/7f3fffffffffefffffeg13/7fffeg11/ag11/bf3g11/7",
  "fff3g21/"]

/-- Packed bitset 21 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask21 : Nat := sunMask% [
  "g152/bg23/bg55/7g17/7g23/7g11/7g53/eg13/efffefeg29/efffffeg11/eg15/eg33/eg17/eg23/eg31",
  "/eg117/bfffbg13/cfffffeg17/9fffffcg15/bfbg13/bfffffbfffdfffffdg17/df7fbfff3fffffffff9f",
  "ffffff3fffffffffdfffffbf7g33/bfffffffffbfffbg33/eg17/dfffffefffffeg11/cg23/dg233/effff",
  "fffbfffffbg23/bfffefffffefffffffeg23/bg43/bfffffffdg23/bg35/bf3fff9g31/ag17/bfafffbg17",
  "/efefffffeg29/efffag127/efff6g27/eg11/eg27/eg133/efffffffffeg53/eg17/eg49/afffefff2faf",
  "ff7fff8g13/6fffffffaf8f3g21/dfffbf9f7g17/3fffffffffeg23/eg11/eg11/bf3g11/7fffbg21/"]

/-- Packed bitset 22 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask22 : Nat := sunMask% [
  "333f33777f7f333ffbbfbfbb777ff7ff3fb3f7bff3333f337ffff7777f77f7ff773f3f77bbbffb333f3bf3",
  "3f37f33f33777f7f77ff7ff766ff7666fe2322fafeeffe7777ffff33fbf322fa3327fa666ffe2e22fea2ff",
  "ff622ffffaaafbf333fb2a22fef223faffffff23f2fafffffff6666e22f2fabaaaaa777ff77773b3f322f2",
  "a32622f666662622a2f6ff662a2ff6baaafaffffff666676ff222a66e66ea3f22a2322b2fffffff222fbff",
  "ffff77f7f7f733b3ff22a22326a26667ee377fb3a2ffe2222feebaafaa2262ba2a22a6fa2fa2g19/776ffa",
  "322fabbaaaaf7f7fff733b3fbaaaaffffffe76666af2322abff32b33f77ffffffa3223ba32227f36f22e76",
  "666f7f66eabaaaafeeeeeaabafafeeeeeg13/baaaaabeefafeeffeffffffaaffabaaafeffaaaaafaabbaaa",
  "aaaeffffffeeeeefabfaaeaffaba7ef6fe2e22fabeaabaffffff773bf3ffeabb2726f26666f66662b2a6ff",
  "b2262ff7beaaba2f22fa2f2fb6f622b26667f627f2baf3a32376666e3b33ffffeeee777777ff33b7f32222",
  "3326a2766666362f63f2ff3f322f66faabaa32223a322266ff2223f666e77bf22a6766767666ee6666ffff",
  "eeeeffffff7777f7f7666fffffff66f666666666f6ff6f6f6f66feeffeg13/6667666767f67f66e7773337",
  "7777f3377fbbbfbfb777f77f773b3fbf333ffffff7f77f7377ff3b3ff333b7f77ffffffbbfbbbfffffff37",
  "f3f7777773ff33b2f2322f6676ef623fafaabaef77777773bb3f3232223276f6f67672e2322b3ff33aaafe",
  "ebaabaaffffff2fa366f2a3f2666766a3f32a676f6676ef6e6f6ffefeeffe77ff77f77ff7f76f66ef6f66f",
  "76f6677ff77e6ff6666ff66ffffff666f7f666f66f6eff6777f7767ff6fe32222ffffffa222fabaaffafff",
  "ffffff3b3fbaaaaa32e23ee6e66a62223a6fff2a22ff6baaaaaaf23fabf2227faaaaaee6666a3f22a23232",
  "ff6776f2223fffeefef77777f7733bff3232f33272f76676f66676fa2ff2f3a2f6ffaabaf222f3f22a32ff",
  "f232f66676f63f72ff7e66efeeeee2222fabfaeaa77777f77f7fff3222a2326fa66666f2e222aa2ff2a226",
  "f6efaaaba2622fb222aaff2a26a6feffe23faaa63f63f76f66e62f6fafafeab7ff77777f7b3f7f62363fe2",
  "666ffe666f762e3ff6262ff66fafefae2fffb62fe26f3f622eefeee63f62afffffff76f6e77fffffeefee7",
  "f7f77f77ff7f76fff676f66ffffff766f66e6ff666f6f66feffee666ffee6ff66f66f66ffffff67ff6ffff",
  "fff777f7f666ffefeefef777f77777ff7f76f66676f66766f66e6ff66ffff66efefeefeefee777f7f666f6",
  "6f66f66676f7667ff6ef3f22276f67e22fffabafaabf7f77777f3b3f3f62267f66f66f66626f262a2ff322",
  "fff66befeaaffffba62f226f6f66666f666f3f26ea32e62f66f6eaa3afabfaaaaf7ff77f73bb3f33af2a32",
  "e2fee6eeeffffffafffffa22fe6baaaaaaa2a3aef6f66ff2a2ae6ee66a3faaa"]

/-- Packed bitset 23 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask23 : Nat := sunMask% [
  "333f33777f7f333ffbbfbfbb777ff7f73fb3f7bff3333f3377fff7777f77f7ff773f3f77bbbffb333f3bf3",
  "3f37f33f33777f7f77ff7ff766ff7666fe2322fafeeffe7777ff7f33fbf322fa3327fa666ffe2622fea2ff",
  "ff622ffffaaafbf333fb2222fef223faffffff23f2fafffffff6666e22f2fabaaaaa777ff77773b3f322f2",
  "232622f666662622a2f6ff66222ff6baaafaffffff666676ff222a66e66e23f22a2322b2fffffff222fbff",
  "ffff77f7f77733b3ff22a22326a26667ee377fb3a2ffe2222feebaafaa2262ba2222a6fa2fa2g19/776ffa",
  "322fabbaaaaf7f7fff733b3fbaaaaffffffe76666a72322a3ff32b33f77ffffffa3223ba32227f36f22e76",
  "666f7f66eabaaaafeeeeeaabafafeeeeeg13/baaaaabeefafeeffeffffffaaffabaaafeffaaaaafaabbaaa",
  "aaaeffffffeeeeefabfaaeaffaba76f6fe2622fabeaabaffffff773bf3ffeabb2726f26666f66662b2a6ff",
  "b2262ff7beaaba2f22fa2f2fb6f622b26667f627f2baf3a32376666e3333ffffeeee7777777733b7f32222",
  "3326a2766666362f63f2ff3f322f66faabaa32223a322266ff2223f666e77bf22a6766767666ee6666ffff",
  "eeeeffffff7777f7f7666fffffff66f666666666f6ff6f6f6f66feeffeg13/6667666767f67f66e7773337",
  "7777f3377fbbbfbfb777f777773b3f3f333ffffff7777f7377ff3b3ff33337f77ffffffbbfbbbfffffff37",
  "f3f7777773ff33b2f2322f6676ef623fafaabae777777773bb3f3232223276f6f6767262322b3ff33aaafe",
  "ebaabaaffffff2fa366f2a3f266676623f32a676f6676ef6e6f6ffefeeffe77ff77777ff7f76f666f6f66f",
  "76f6677ff77e6ff6666ff66ffffff666f7f666f66f6eff6777f7767ff6fe32222ffffffa222fabaaffafff",
  "ffff7f3b3fbaaaaa32e23e66e66a62223a6fff2a22ff6baaaaaaf23fabf2227faaaaaee6666a3f22a23232",
  "f76776f2223fffeefef77777f7733bff3232f33272f76676f66676fa2ff2f322f6ffaabaf222f3f22a32ff",
  "f232f66676f63f72f77e66efeeeee2222fabfaeaa77777f77f7fff3222a2326fa66666f26222aa2ff2a226",
  "f6efaaaba2622fb222aaff2a26a6feffe23faaa63f63f76f66e62f6fafafeab77f77777f7b3f7f62363fe2",
  "666ffe666f762e3ff6262ff66fafefa62fffb62fe26f3f622eefeee63f62affffff776f6e77fffffeefee7",
  "f7f77777ff7f76fff676f66ffffff766f66e6ff666f6f66feffee666ffe66ff66f66f66ffffff67ff6ffff",
  "fff777f7f666ffefeefef777f77777ff7f76f66676f66766f6666ff66ffff66efefeefeefee777f7f666f6",
  "6f66f66676f7667ff6ef3f22276f67e22fffabafaab77f77777f3b3f3f62267f66f66f66626f262a2ff322",
  "fff66befeaaffffba62f226f6f66666f666f3f26ea32e62f66f6ea23afabfaaaaf7ff77f73bb3f33af2a32",
  "e2fe66eeeffffffafffffa22fe6baaaaaa22a3aef6f66ff2a2ae6ee66a3faaa"]

/-- Packed bitset 24 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask24 : Nat := sunMask% [
  "ffbfb3ffffff3ffffbbfffbbff7fffff3fbbffbfff3f7ff3ffffff7ffff7ffffffff7ff7bfbg11/bfffffb",
  "fbf7f7f7g10/7ffff76ff2ffafbg14/37fbffb2ffbfbg21/ef7fffffbaffff77ffaf3fffff37g23/eef7ff",
  "eg23/efffffff7ffffff7ffff7g11/7g12/7fff77fffffffffeeg10/bf3fffffffffeg17/bfbfffaffag11",
  "/3ffff3ffffffeg17/6g143/bffbg22/bbbfafeffbg26/eeag21/eeeg10/bbfffffffbfffffffffbffffff",
  "fffbbffffeabfffbg23/efffbfebbfffeeffffafbfffaebfffefffbffbbfffbfb77ffe6fbg13/7fffff3fb",
  "fffbe6fbfbfffffffffbf3ff7ffffffff7fe7ffbfaf7fff7fbf3f77ff7ebffffeefffff3fffefffffefef7",
  "g19/7fffffef6g13/7ffff7ffffffef6f6fffeg17/6fffffffff7fff7ffff7f77f777f3ffffbffffffff7f",
  "ffff7bfbg18/7f7ff7g42/3ff37bg110/efff7fef6f7g25/ef6fff6fffffffff7ffff7g10/67ffffff7fff",
  "7fffffffffefff7f7g12/7e7g11/bg15/3bbg11/3g20/7ff7ffeaafff67ffff3f37ffaebfff77effffffff",
  "feffffff7g17/7ffff3bffffa3ff3f2fffffffff6f6g11/6fffffffff7f6g11/27ff6f67ff7ff7ffffe7ff",
  "ffeeff6ffeffbffffbg14/a27f3g11/2ffffbffffffffef7fffaeffffffff3fffffffb7ff6fffff7ffffbf",
  "ff7g29/7ffffffef6ffff7ffffff6g11/efff67g12/6fff6fffffffefffef7g17/7g13/7f7fffffffffeff",
  "fefefffffffff7f6ff7ffffffef6f67ffffff7f6fffeffff7ffefffffffff7g43/efefeg11/eg11/efefef",
  "ffffefffffffffefefffeg18/7b3ffffff2ffffbbfffbbfff7fffff7bbffff2f6g11/2ffff3ffffffefff6",
  "7bfffafffffff6fff27fff7ff7ff77fffff7fffefffff7f7ffffafbffffbbfffffffffbfbffffffff2g23/",
  "eff7ffaabfffffffff6ff7fffebg13/"]

/-- Packed bitset 25 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask25 : Nat := sunMask% [
  "ffffb3ffffff7ffffbbfffbbffffffff3fbbffffff3ffff3ffffff7ffff7g11/7bfbg11/bfffffbfffff7f",
  "7g10/7g35/2ffbfbg39/afbfffffb7g26/7g34/7g23/7g12/7fff7g10/eeg12/7fffffffffeg17/bfbfffb",
  "ffeg11/3ffff3g406/bfffffefbg11/bg21/afffffffbg15/efffffbfffefffffffff7g19/7g26/7ffffff",
  "ff6fffffeg17/6g27/7g19/7g21/7f7g48/7g112/efffffffff7g27/efffeg14/7g10/6g11/7fffffffffe",
  "g18/7eg28/3g13/bg27/ag23/7g35/7ffff3bfffff3ffff6g11/6g11/6g24/7ffefeffffff7ffffe7fffff",
  "fff6ffeffbffffbg15/27f3g25/ef7fffeeffffffff3ffffffff7ffeg10/bfff7g29/7ffffffff7ffff7ff",
  "ffff7g65/7g29/efefffffffff7feg11/6ff7g12/effff7g60/eg11/eg37/eg18/7b3g17/bfff7fffff7bb",
  "ffff2g18/3g10/6g17/27fff7fffff7g10/eg41/2g29/ag11/eg21/"]

/-- Packed bitset 26 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask26 : Nat := sunMask% [
  "g12/7ffffbbfffbbg10/bbffffff7ffff7ffffff7g17/bg27/7g10/7fffffeg28/bag44/afbfffffbg24/e",
  "eg36/7g40/77fffffffffeeg40/bfbfffbffeg11/3g205/eg29/eeg22/eeeg125/eg29/eg29/efffffeg23",
  "/efffffffffefffffffff7g41/7g13/7fffffeg17/6g27/7g41/7f7g48/7g116/7fef6f7g25/ef6fff6g25",
  "/6fffffff7fff7fffffffffefffff7g12/7eg12/bg15/3bg12/3g20/7ff7fffag22/7g41/bbfffffbffff3",
  "fffffffff6f6g21/7feg15/ef6ffffff7ffffe7ffffffff6ffefffffffbg14/aaff7g11/ag19/aefffffff",
  "f3fffffffbfffeg44/7ffffffff7ffff7ffffff7g16/7g48/7g15/7fffffffffefffefefffffffff7feg11",
  "/7f77ffffff7fefffeffff7ffeg135/6ffffbg16/bbffff2f6g11/2g15/6fbfffafffffff6ffff7g20/eff",
  "fff7ffffffffbfffffbg20/2g41/eff7g18/"]

/-- Packed bitset 27 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask27 : Nat := sunMask% [
  "g111/7fffffeg23/7fffffag34/bafffff7ffafbfffffbg156/bfffffbg44/7g175/eg29/eeeg21/eeeg12",
  "5/6g28/e6g35/eg11/7g10/eefffffffffefffffffff7g27/7g29/6g21/eg27/7g89/7ff7g116/7fef6f7g",
  "27/7fffeg25/6g21/eg18/7eg28/3bg40/aaffff7ffffbf3g11/eg39/bfffffffff7g35/7feg11/afffefe",
  "fff7fffffffe7ffffeeff6ffeg23/aff7g31/bfffffffff3fffffffbfffefffff7g38/7ffffffef6g27/6g",
  "13/6fff6fffffffefffeg19/7g15/7g13/efeg25/6fffffff7fefffeg17/7g153/2f6g27/6fbfffaffffff",
  "f6g25/efffffff7g33/ag41/eg21/"]

/-- Packed bitset 28 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask28 : Nat := sunMask% [
  "g111/7fffff6g29/affbfbg21/efffffffbaffffffffafbfffffb7g23/eeg77/7g52/bfffffbffag11/3g1",
  "1/eg260/bbfffffffbg19/bbfffffaffffbg23/efffbfebbfffefffffafbfffffffffeffffffbbfffbfbff",
  "fff6fbg19/bfbfffff6fbfbfffffffffbfbg13/efffffafffff7fbg15/efffffffffefffffefef7g27/7g2",
  "5/efef6g21/eg13/7g13/3g41/7g50/7g116/7fef6f7g27/6fffefffffffff7g15/6g11/7fffffffffeg18",
  "/7eg28/3bg40/aag40/7g17/7ffffbbfffff3g16/eg11/eg24/7ffefeffffff7ffffefffffeeff6ffeffbg",
  "20/aff3g11/2g13/ef7fffaeffffffff3ffffffff7ffeg14/7g29/7ffffffff6g11/6g11/efffeg13/6fff",
  "6g47/7g15/eg11/eg11/eg11/eg69/eg11/eg11/efeg17/efffffeg18/7bg22/7fffff7ffffff6g29/6fff",
  "ffag11/affff7fffff7ffffff7g11/7ffffag28/ag29/ag11/effffffebg13/"]

/-- Packed bitset 29 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask29 : Nat := sunMask% [
  "g41/77ffff7g40/77g21/7fffffeg28/beg34/bafffff7ffafbfffffbfffffffff3ff3g112/eg11/7g27/6",
  "f6g33/2f6bfb6f6fffff6g27/bf3bffffffbg15/efbg27/7f7fffffffaffaffaf2fafffff2fefeffffff7f",
  "fffffeg39/eg25/efffeeefffffffffeg11/eeeg118/77fffff6fff7g13/7fffffffffe677g32/efeffff6",
  "ffff7f77ff6ff7fffeeffff7g14/7f7g23/7f7g27/7f6g21/7f7feg14/7ff7fffff7f7g53/7ff7ffffffbf",
  "fbfbffffffff7fffffffff7ff7g10/6f7fffeg25/7f7f7g41/ef6g25/7fef6f7f6g23/6f67ff6g25/67g20",
  "/eg18/7efffffffff3bfbg20/bfbfff3ff3g20/7ff7ffbaffff33fbff3f37g60/7g35/3f2fff3fafffff2f",
  "ffffefff7fffffffe77fffeeff6f6efffffffbffff7fffffffffaeff6g31/bfffffffff3f3g15/7ffbfbff",
  "ff7f7fff6g28/7676ffff7g22/67ffffffefffff6fff67ffff67efffeg19/7g15/7fffffffffefffefeg25",
  "/6fffffff6fefffeffff7ffef67ffffff7g117/7f7fff7f2ffffbg10/7g11/276g27/67bfffaffffffb6ff",
  "ff7fffff7efffefffffffffef6fff7f7ffffffbffffbbffff7g15/2g23/7ff7ffffafffffffff6f67g10/e",
  "fffffff"]

/-- Packed bitset 30 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask30 : Nat := sunMask% [
  "g42/7ffff7g63/7fffffeg28/beg41/7ffafbfffffbg165/6g41/6g38/bg22/eg29/7fffffffffbfffffbf",
  "2g11/effffff7g46/eg29/eeeg21/eeeg118/77fffff6g17/7g10/67g35/eg11/7ffffff7fffffffff7g14",
  "/7g27/7g27/7f6g21/7f7g25/7g65/bffbg20/7ff7g116/7fef6f7g25/ef6fff6g25/67g20/eg18/7eg33/",
  "bfbg27/7ffffffaffffb3ffff3f3g97/3fbfff7fffffff2fffffefff7fffffffe77fffeeff6ffefffffffb",
  "g14/bfff6g31/bfffffffff3g17/7g11/7fff7g31/7ffff7g23/7g12/7fff7fffff77g24/7g25/efffefeg",
  "33/7fefffeffff7ffefffffffff7g117/7fffffff6ffffbg22/2f6g27/6fbfffafffffff6ffff7fffff7g1",
  "4/ef7fff7f7ffffffbffffbbg20/2g31/bfffffffff6ff7g18/"]

/-- Packed bitset 31 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask31 : Nat := sunMask% [
  "g42/7g68/7fffffeg28/beg41/7ffbfbfffffbfffffffff3ff3g124/7g27/7f7g39/7f7fffff7g27/bfbg2",
  "3/eg29/7fffffffffaffaffbf2fffffffffefeffffff7ffffffeg39/eg25/efffeeeg21/eeeg118/7g35/7",
  "g41/7g23/7g14/7g25/7g29/7feg21/7g27/7f7g53/7g12/bg20/7ff7g116/7fffff7f6g23/6fefff6g47/",
  "eg18/7eg33/bfffff3g23/7fffffbaffffb3ffff3g101/bfffffefffff2fffffeg11/eg11/6eg58/bfffff",
  "ffffbf3g18/bg122/7g25/efffefeg33/6g13/efffffffff7g125/2g29/6g29/bg11/7g25/eg19/bg21/ag",
  "31/bfffffffffeg21/"]

/-- Packed bitset 32 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask32 : Nat := sunMask% [
  "g111/7fffffeg71/7g20/7ff7g152/7g35/3ffbg38/bfbg23/eg39/affaffbfafffffffffefeffffff7fff",
  "fffeg39/eg25/efffeeefffffffffeg11/eeeg118/77fffff7g27/e77g40/6g38/7g27/7g29/6g23/7feg1",
  "4/7ffffffff7g68/bg20/7ff7g42/7f7g71/7fff7f7feg25/7fffeg25/7g40/7eg33/bfbfffbg30/affffb",
  "3ffffbg63/7g35/3fbfffffeg11/efff7fffffffeffffffeffffeeg58/bg11/bg18/bffffff7fffffeg28/",
  "76g47/efffff7fffffeg19/7g25/efffefeg33/efeg21/7g119/7fffff2g29/6g29/bg23/eg15/6g17/bg2",
  "1/bg31/ag11/eg11/efffffff"]

/-- Packed bitset 33 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask33 : Nat := sunMask% [
  "g111/7fffffeg28/beg34/bafffff7ffbfbfffffbfffffffff3ff3g152/7g35/bfffff7g35/bfbbg22/efb",
  "g29/7fffffffafffffbfbfbfffffbfefeffffff7g46/eg25/efffeeeg21/eeeg118/77fffff6g28/77g58/",
  "eeffff7g14/7g27/7g29/6g23/7g16/7ff7fffff7g65/bffbg20/7ff7g116/7fef7f7g27/7fffeg25/6g40",
  "/7eg33/bfbg34/affffb3ffffbfbg61/7g35/3fafff7fefffffbfffffefff7fffffffefffffeeffeffeg22",
  "/bfff7g31/bfffffffff3fbg15/7g15/eg28/76f6g27/6g13/7fffefffff7fefffeg19/7g25/efffefeg25",
  "/6fffffff6feg13/7fffffff7g117/7fffffff2g27/2f6g27/6fbfffafffffff7g25/ef7fffff7g33/ag31",
  "/bfffffffffeg21/"]

/-- Packed bitset 34 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask34 : Nat := sunMask% [
  "g110/e7ffffe6g23/7ffffefffffffff7fefffffffffeg13/eefffff7ffffeg15/6ff7g137/7g14/7ff7ff",
  "fff7g26/3ff3g38/bfb3g11/7ffffbfbfffebefffffffefe77g11/bfffbf7fffffffafebffffbfbfffff3f",
  "efeffffff7ffeg11/bfbeg22/bbffefeeg14/bfffbfffffefffaaafffffffffafag16/bg113/77fffff7ff",
  "ff7g11/77ffff7fffff77g11/7g17/7g10/7g23/7ff6fefffffffff6feg25/7fffffff6fff7g11/efffff6",
  "g23/7fefffffefffff7ff7ff7ff7ff7fffffbffbff7ffffffff7bffffbffffffff7g11/bg20/bg12/bffff",
  "fff7ff7g10/ef6fffbg23/af6f7fbfff6g15/bfffbfffbfag11/afeg13/afffffefffef7fef7f6feffffff",
  "fff7fff7g11/7fffefffffefffffffffefffefffff7g17/eg13/effffffff76fffffffbff7g22/bfffefbe",
  "fffffeg20/bffeefafb7ffffbfefffbfbfefffffafffff7g33/bfffffff7fffff7fff7g25/2g17/efffff6",
  "fffffffefefffffffbfe2ffbffffffff7g10/abef7ff7ff7fe6g18/efffbfbfffbfffffbfbfffbffffffff",
  "f7ffbff6fff7f7ff66g13/7fff7ffff7bffff76f6ffeff6g15/efffff6ffffeffefffffffffafffff7feff",
  "eeffff7g14/7g11/7fff7fffffffffefffefeg25/6fffffffefefffffffefffff7fffffff6g117/7f7ffe7",
  "f2g15/7g11/6f6ffeff6ffeffffffffafffbfffff6fbffeag17/7feffeeffffbffffef6fffef6ffffag12/",
  "7g15/aefffffeg16/bfffffbeaffffaffffefeg10/eeffffbff"]

/-- Packed bitset 35 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask35 : Nat := sunMask% [
  "g110/e7ffffeeg23/7g14/7feg23/eefffff7ffffeg15/7ff7g152/7g35/3ffbg38/bfbbg16/bfbffffbef",
  "ffffffefeg13/bfffff7fffffffafebffffbfbfffffbfefeffffff7g46/eg25/efffeeefffffffffeg132/",
  "77fffff7g22/7fffff77g11/7g28/7g23/7g14/6g27/7fffffffeg21/6g23/7feg14/7ff7fffff7g26/bff",
  "ffffff7g32/bg20/7ff7g10/ef7g29/7f7g43/efeg23/ef7fef7f7g27/7fffefffffeg19/7g40/7eg70/ee",
  "fffb7ffffbg63/7fffff7g29/2g17/efffff7fffffffeg12/eg23/bff7fffff7feg23/bg11/bfffffbffff",
  "fffff7fffffffff7fffffeg17/7ffff7bffff76f6fffff6g21/6g17/efffff7fefffeg19/7g15/7g15/eg2",
  "5/6fffffffffefffffffefffff7fffffff7g117/7f7ffe7f3g15/7g11/6f6fffff6g11/afffbfffff6fbff",
  "eag19/effeefffffffffef6fffff7g17/7g15/ag29/bg11/efeg11/efffffff"]

/-- Packed bitset 36 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask36 : Nat := sunMask% [
  "g110/e7ffffeeg64/eefffff7ffffeg15/7ff7g188/7g41/bfbg23/efffffffffefeg19/7fffffffeg15/3",
  "fefeffffff7g17/eg28/eg25/efffeeefffffffffeg132/77g34/77g40/7g38/6g27/7fffffffeg21/6g23",
  "/7feg14/7ff7fffff7g35/7g53/7ff7g42/7g73/7fef7f7feg25/7fffefffffeg19/7g17/eg22/76g33/bf",
  "ffffbg36/7ffffbg69/7g29/6g17/efffff7fffffffeg11/eeg34/eg23/bg11/bg25/7fffffeg28/76g29/",
  "eg17/efffff7fffffeg19/7g29/efeg33/efeg21/7g122/effag35/eg26/eg20/effeg12/6g39/bg29/bfa",
  "g11/eg11/efffffff"]

/-- Packed bitset 37 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask37 : Nat := sunMask% [
  "g110/e7g70/eefffff7g20/6ff7g155/7fffff7g26/7g41/bfbg33/efe7g18/7g23/3g10/7ffeg43/eeg24",
  "/efffeeefffffffffefeg130/77g34/77g11/7g17/7g10/7g26/6g11/6g27/7fffffffeg21/6g23/7fefff",
  "ffefffff7ff7ffffffff7fffffbfffff7g23/7g45/bfffffff7ff7g42/6g33/eg37/efffff7fffeg13/7g1",
  "1/7fffefffffeg37/eg23/6g40/eg35/7ffffbfffffbfbg65/7g57/efefffffffffeeg29/7ffffeg19/eff",
  "fbfbfffffffffbg31/7g28/76ffffeg24/6ffffeg12/ag10/eeffff7g14/7g15/7g13/efeg25/6ffffffff",
  "fefffffffefffff7fffffff6g125/bg35/effeg23/eg20/effefffffbffffff6fffff7g17/7g45/bg13/eg",
  "11/efffffff"]

/-- Packed bitset 38 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask38 : Nat := sunMask% [
  "g110/e7fffff7g23/7g14/7fefffffffffeg13/eefffff7ffffeg15/7ff7g137/7g50/3ff3g38/bfbbg11/",
  "7ffffbfbffffbefffffffefef7g17/7fffffffafebffffbfbfffffbg10/7g14/bfbg24/bffffeg25/efffe",
  "aefffffffffafag130/77g22/7fffff7fffff77g11/7g28/7g26/7g11/7g27/7fffffff7g45/7g13/7ff7f",
  "fffffff7fffffbfffff7g14/bffffffff7g32/bg20/7ff7g12/7g29/6fffffff6g25/eg37/efffff7g17/7",
  "g11/7fffefffffeg13/eg47/6g70/eefffb7ffffbfefffbfbg65/7g187/7fff7ffff7bffff76fffffff6g1",
  "5/efffff6ffffeg12/efffffffeffeeffff7g26/7fff7g15/eg25/6fffffffffefffffffefffff7fffffff",
  "7g125/bg27/efffffffeg11/efffffffffeffffeag19/effeeg11/6fffff7ffffag12/7g45/bffffffafff",
  "fffeg10/eefffffff"]

/-- Packed bitset 39 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask39 : Nat := sunMask% [
  "g109/7e6ff77e6fffbfffffeeg12/3fffbfaff73afff66eg10/7ffffefaffffaaafff7f7ffffaffff3bfff",
  "ffffff33f3g15/7fefffefefff7g13/efff7fffff6ff7ffffffff7fffffeg17/6ffffffff7ffefe6ffffff",
  "ff3bbfffffffff3fbg15/7fbbffffbff73bffff7g11/7ffffb3bfffbbbfbf33fbbffbbfbffbbfbg22/7ffa",
  "bf2ffbbfffffff7ffffb3bffbfaeg19/efffffbbbf7fffffffabaf3ffbbfbffbffbg10/77ffbbbffffeeef",
  "bbfffffeeg16/bfafffbeg22/aefeffaaaeffaabbffaafafffffffeeeeeg10/eff7ff7ff2ff6ffffeeffff",
  "ffff7fbffffffeff7fafff6fefffffffffefffffafafffbfeebfafafffffafbfffbfbf6fe7ff3ff7bffbfb",
  "ffffff7f3bfbffffffff7g12/bfb7fffffff7fff7g13/bbbffffbbbbf7fff3g19/7bfbg10/efef77g23/7f",
  "f7fffffff76ff7g15/ef6ffeg17/7ff7f7fff7ffffffff7f3ff77f77f33f7ffffffff77ff7ff7f7bffbfbf",
  "fffffff7g12/7ffffbfff7fffffffbffbbg19/3ff33fffe7efffe76ffff7fffeeffffff7ff7ffffffff76f",
  "7fffffeg17/eeefeffeefefffffffffefefffffff6eef6fffff7fffffef77ef6f6ffffffeefff7fff7ff7f",
  "fffffff7fffefffffeg10/7ffffefff6fffffffe7ff7g13/7fff7f77ff7ffba6effffffffbf6fffeeg12/3",
  "bffbfaeffbffffffeg22/aeaafffa3ffffafafffbfbffef76ffff33ff7ffffffff6ffffffffefffff7ff7f",
  "f7f3bff3f36ffffffff6ff7g13/bbfffffffbafa2ff3ff6ffefffff7fe6f76ff3f73g13/3ff3ffbg20/bff",
  "73ffff77ff7ffffffff7ffffb3ff7ffbbbfffffffff3bffff3bf7fffffff33fffff3fffffffeefebfffffb",
  "ffff7ff77f77f7bff7f66f7fffff67g11/7ffffeaff6ffafefffffffff3ffeff7ff7feefeef73ff3ffffff",
  "fffeffff7ffffffefff7fff7ff7fffff7ffffffeg19/efffef6fffffff77effff7ffeff7ff7fffffff77g1",
  "15/2ef77f67fffffffbbfffff7f77ffff7fff3ff6f77ffff67ff7fffffffe7ffffafff6fbefeafffffbff3",
  "ffeff7ffffeff66ff7f77ff7eeeff7ff6fabfaffbfeafff7ff7ffffffffbfafff3afffeeefffffffffefff",
  "ffb2bfefbaabffaafa3fffefefffffffeefeeff7ffff"]

/-- Packed bitset 40 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask40 : Nat := sunMask% [
  "g111/7ff7ff7g23/7fffffbffffbg29/bbg10/bfffffbg54/eg59/eeg10/bg29/bfffffbg80/bffbg16/bf",
  "bffffaeg45/bfbfffffbg15/bbffffffffbg26/ag34/eeefffeg17/eeeg19/ag19/bg11/bg21/efefffbfe",
  "fffefefffffafbfffbfbfefefffbfffbg11/7f3g27/7g33/bfbf7fff7g33/efef7g27/7g27/ef6g40/7ff7",
  "ff77f3g89/3ff3g116/7fef6f6g27/7fffeg21/efff6g11/7g19/7ffffffff7eg28/3bg40/aafffe7ffffa",
  "fafffbfbfffffeg17/6g22/bbffffb6g41/7fffffefffffffefffeg19/7fffffbg20/bff7g27/7fffbg17/",
  "bfffffffff7g38/7ffffffff7g23/efffeg17/eg13/7g33/7g15/eg23/ef6fffffffffeg162/7fffff7fff",
  "fff6f7g23/efff6fbfffag11/eg10/77g17/7ffffag12/7g15/ag29/abg10/eg21/"]

/-- Packed bitset 41 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask41 : Nat := sunMask% [
  "g110/e7ffffe6g23/7fffffeg34/eefffff7ffffeg15/7ff7g113/bg35/bg38/bg41/bffbg11/7ffffbfbf",
  "fffaeg29/7fffffffafefffffbfbfffffbg10/7g46/eg25/efffeeefffffffffefefffffffffeeeg13/7ff",
  "7ff2g19/bffffffeg32/bfeeffefafffffafffffbfffefefffbg15/7g29/7g33/bfbg39/efef7g27/7g29/",
  "6g23/7g16/7ff7ff7ff7g68/bg20/7ff7g116/7fef6f6g27/7fffeg25/6g40/7eg28/7bg40/eafffb7ffff",
  "bfafffbfbg91/eg17/eg129/eg22/7ffffffff7g27/6g17/efffffffefffeg35/7g15/eg25/6fffffff7fe",
  "fffffffefffff7fffffff7g116/bg24/7g11/6f7g27/6fbfffag33/efffffff7ffffag12/7g15/ag29/ag1",
  "1/eg21/"]

/-- Packed bitset 42 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask42 : Nat := sunMask% [
  "g111/7fffff7g23/7g10/efff7feg23/eefffff7ffffeg15/7ff7g113/bg68/bfffffbffbg38/bffbg11/7",
  "ffffbfbffffbeg27/bf7fffffffafafffffbfbfffffbg10/7g14/bg26/bg30/efffeaefffffffffafag25/",
  "7fffff3g35/7feg17/bfffbfefffbfafffffafbfffbfbfffffff7ffffffffbffffff7ffffbg23/b7g11/7g",
  "15/bfffffbbbg28/bg14/7g27/7fffffff7fff7g41/7g16/3ffffffff3g11/7ffffffff7bffffbffffffff",
  "7g32/bg20/7ff7g12/7g29/6fffffffeg25/eg13/eg23/efffff7g17/7g11/7fffefffffeg60/7eg10/eg6",
  "4/b7ffffbfefffbfbg10/7g242/7fff7ffff7g14/eg21/6ffffeg12/eg43/7fff7g15/eg25/6fffffffffe",
  "fffffffefffff7fffffff7g153/efffffffeg11/efffffffffefbffeag35/efffff7ffffag12/7g21/eg17",
  "/bfffffaffffffaffffefeg19/"]

/-- Packed bitset 43 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask43 : Nat := sunMask% [
  "g111/7ff7ff7g23/3fffffbfffbbfff7g19/bffffbbbg10/bffffbbfffffffff3ff3g230/bff2g11/7ffff",
  "bbbffffaeg25/bfbf7g11/3ffbbfbfffffbg14/bfbffffffffbg24/bfafffbg24/effffbaeeffffffffbaf",
  "ag25/7fffff2fffffffefffffffff7g13/afff6fefffffffffefffffffafffbfefffafffffffafbfffbfbf",
  "7g12/bfbffffffff3ffbg23/bg12/7g13/bfbfffffbbbg26/bfbg10/efef7g27/7fffffff7fff7g41/7g12",
  "9/ef6ffffffffeg10/7fffffffff7fffffffeg17/eeefeffeefeg11/efffffff7fff7g15/ef6g29/7fffef",
  "ffffeg19/6g40/6g11/6fffeeg22/bffffffeg30/7ffffafafffbfbffff77ffff7g21/effffffff7ffffff",
  "ffbf36ffffffffeff7g13/bffffffffbaffffffffeffffffff7ffff77ffff7g122/eg14/7ff7ff7g41/eg4",
  "0/eg19/7g15/eg23/ef6g23/7g130/eg23/7fffbff6fffffff6fff7g13/afff6fbffeaffffffffbffeg10/",
  "77ffff7fffffeffffff7faffaffbfeeffffff7ffffffffbfafffbfffffeeg15/bebfffbaafffeefe7fffeg",
  "21/"]

/-- Packed bitset 44 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask44 : Nat := sunMask% [
  "g108/23a26b37f33fa3a2aaeaeaff6ef66e2fa22b2ff36afaa23e22a22a22aa2f66ef6fa2a22aaeaaaaa3a",
  "22bf2a22a22ab3affffff26a2fa6fa262ffffff6faaaaefaffe6ff2226ff222eff362ffa3226fa22a6faf2",
  "afff7776faff2ffaafa6fa222ffa2266fab3fffffff6fa2f233aaf737f3ffb3a2febaaafebff2f672aaf63",
  "2f3f6faa2f632a3feb2affe76e6f6f3a2f6beaefe33b3fff2b2f632aff6fffffff2a2f62faf6a37f33b23a",
  "2eeffffff2bf26a33bb3b33f36afff66e23a23a3fa23a67e76e33bb3bffffffa3aa2af3b33b3fabbafffff",
  "f27e2fa23a27a3ff33b23a2aafbaafa2ff22a63b2aa23f36afbe2faffffff33aa2b67f66ef3a22aefaaebf",
  "ffffff3a62f23af3fffffff23e2fe3baef237f73b33a6bafaaefa7af63232fe3272ff73fba632ffffff76e",
  "67e76e676f2a63fbeaebabbaefaf2a6323faf32ffffff72e6f333b37fb7ff3f3fb3bfbbbbff3bf3ff7ff77",
  "f33f3ffffffff33b33f33b73f77f77f33bf3fbfbbbf77f7fff7f77f33bbbfffffff33f3ff33b2f237f33b3",
  "3a2abbaaafa3ff222ffffff33f372ffaaaa32a22232a22a76f66632b222g19/3ab32ffffffbaaafa33a263",
  "77f77fffffffbaaafb3aff37b2b623bafbfffaa22332a223ffffff76e66732a223beaafff3a223feaf2332",
  "af33ffffff32a2f37fef667fff7f6fffeffeeffe6eff66ffff777eff66ffffff6ffff66eef6e6eef76eeef",
  "feeeefef6eff66feef666eff76ffffff6eeff6ffeeeef7f77ff7e6eefeeefefef666ffe666f6f766fee766",
  "f6e6eef7eefef6e666f6e7f6feeeeef6e6f6f6f766ffeffefffffff7e6f623a66f3ff73f33a6efaeag15/2",
  "2f76ffafe2f3fa62f22ff2f66e66fffffffaeeeaffffffff2a66faaafbfffffff26a6ff3ff3737ff33bfff",
  "ffffefeffaafaabffffff2af363faf2232af223faf22bffffff2afb23befaab2af223fef6676fff77fffff",
  "f6ef6g116/3ff73b23bfbaaabefb2af632ffffff22f772feb63f66f676g12/22b63faffebea2b63ff3b63f",
  "22bf32ffffff2fb6f26fe6677ff7ff6fefefeefefe6ef66e6ee6666ef7fffee6666ee66fffe6feffffff6f",
  "e666eeeeee6fe666feef66ffef76ffffff6eeef6g114/bffbbbabfaefffffffabfeaaeffeffabfbeafbfea",
  "febfaaabbfbbbeffeefaffeaafffaaafffffffbfeefbbfbbafffffffbfafa33a26237f33f3ba2eabaaaff3",
  "af222ffffffbafbeafafeaabaaaaa33f2faffffff32b2f2beabfa32a222f2a222g12/32a2f2"]

/-- Packed bitset 45 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask45 : Nat := sunMask% [
  "g108/67feff7ff7ffe7efffefeeff6ffe7f6fee7f6ff77fffffff67efff67ee7fffffffefff7fffeefff7f",
  "77fffe6ff77ff7fffffff77f7g111/3fbfffffffff3f7g11/7ff73ffff73f3fffbfffff7fffff3bffffff7",
  "fffbbfffffffff73f3fffbb3ff73bg27/bbe2efffffffbbf2ffbbbb3fbff3efffff6fffef7fbfa23ffff7f",
  "fbbbf3g10/a3ffbb3bfbfffbg10/7ff7bfbff7ff77f33f7bffbeaff2ff2bf67feef23f3efffefffffffff3",
  "3afff77fffff3afffffaaeffffffff3a6af33bf3ffffffff7f7fffbffff3fff3f33efffffefff7bffff32f",
  "ffffbfffffbff7ffffffff7ef7f77fffff2af7fffafffbbfffff3afbf3fbf3fffffff73ffff7bfbfffffff",
  "f3ffbbfffffff3bfbff7fff7fbffbffffffff7fff7f3bbf7f7fffffbbbf7fffbbbg13/3bbfbfffffffbbfb",
  "ff7ffffffff7ff7fe7eg19/7fff7fffffff7eff7f7eef6g35/7g121/7fffffffff7ffffffffeefffefffff",
  "ffff7f7fff6fffffff6fffff7fff7f7fffffeeefffeeefefffff7fffffeg22/efff7f77ff7e6eg10/67fff",
  "ff6ff7f77fffef7ffeeffff7fffffee7ffffeg10/7f6fff6f7g15/7f7ff6bfeffffffff3bf6efaeeg22/bf",
  "f6f7fefff6eff6f6ee6g22/a6efbbbfbfffffff3fb7g12/bffffffffeg17/bf36ffffffffeff7ffef66g14",
  "/efaaffffffffef6ffffff7g10/7g116/7ff7ff67ffffeefeff6ff6ffffffff67f7ffffffffe6g16/eefff",
  "feffefffffffff7f6ff77g10/7ff7g21/effffffff7ffeef6fffffffffef7ffeefffffeg11/ef7ffeeg10/",
  "effefffff7g127/bffbbg13/abffbfeffeffebffefffffefefffffbffbbfeffeffafffbffffeaffffffffb",
  "feefbbffbg16/eff37fb3f3beaefbfeeff3bff3fffffffbbfbfffbfffffeefff33g10/bfbffffeafff3afa",
  "7fffefeg19/"]

/-- Packed bitset 46 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask46 : Nat := sunMask% [
  "g108/7fffff7g17/7fffff7g17/7g53/7g114/3g11/3g16/73g11/bfffff7g17/bg10/73fffffbbffff3bg",
  "27/bbg10/bbffffbbbfbfffffeg25/bbff7g11/3ffbbfbfffffbg13/7bg10/33g10/2fffbf77fffff3ffeg",
  "19/77fffff3efffffafeffffffff3bfag14/7g16/bfffffffefffffffffbg36/eefffffafffbfffffffaff",
  "fffffbg13/7bg10/3g11/3bffff7g17/7fff7g13/bbff7fffbfbg17/bfffffffbbffff7g39/7fffffff7ff",
  "f7g41/7g121/7fffffffff7ffffffffeefffeg15/6fffffff6g11/7fffffeeeffffeefefffff7fffffeg29",
  "/7ff7g14/7ffffffff7ff7fffefffffeg17/eg10/7g23/7g17/bfffffeeg22/bffffffeg35/afefffbfbff",
  "fffffffbg43/6g11/7g23/ag17/7g133/eg11/6g23/e7g35/7fffff7g10/7g33/7g15/efffffeg17/ef7g2",
  "3/7g145/abg11/bffefffffffeg27/ag11/effbg26/7g17/7g20/eeg28/eff7fffeg21/"]

/-- Packed bitset 47 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask47 : Nat := sunMask% [
  "g111/efffff7g10/efffffffff7g17/6feg23/eefffff7ffffeeg14/7ff7g137/7ff7g12/bg34/7ff3fffb",
  "bbfffbbg27/bbe2ffffffffbbf7ffbfbfbffff3eg26/bff7g14/bbbbfffffbg10/7ff7g11/3bffffffefff",
  "ffffff7g13/eg15/7ffffffbefffffafeffffffffbafag25/7g23/7g29/7ffffffeg34/7g20/bfffffffff",
  "bfbg11/bg12/7g14/bff7fffbbg32/7g11/7feg25/7fffffff7eg44/7g131/7ffffffffeeg19/6fffffff6",
  "g11/7ffffffeeffffeeg43/7fffeg13/7g11/7fffefffffeg70/bf6fffeeg22/bffffffeg35/aeefffbfbg",
  "10/7g42/eg11/7g20/effbffffffffeffffffff7g145/7g14/7ffffffffeg26/eg11/eg17/7g30/7g15/ef",
  "ffffeg17/ef7g17/efffff7g145/bfffbg11/efffffffeg11/eg15/affffffffbg32/7ffbfag12/7g10/bf",
  "ffbfffffeeg22/eaffffefaffffefeg19/"]

/-- Packed bitset 48 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask48 : Nat := sunMask% [
  "g117/7ffe7ffffffeeffffffff7g17/7feg23/eeg11/7ff77g10/77f7g137/7fff7g55/7fff7g30/eeg11/",
  "eg12/efffffefffeg69/7fffffffefffffffff7g13/eg15/7g13/efeg98/eg52/7g35/7fff7g17/7g51/e7",
  "g32/7eg190/eg15/efffffff7g11/7ffffffefffffeg48/efeg10/eg16/effffeeg10/effffffeg51/7ff6",
  "effeeg27/7fefffffffff7g26/7g14/7ff7g54/7g22/eg11/7ffffff7g10/7g129/efeff6ff7g21/eg17/e",
  "fffffffefffffffff7g50/7fffff7fffffffffef7fffeg17/ef7g23/7g239/7ffffeeg11/7g20/eeg23/eg",
  "33/"]

/-- Packed bitset 49 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask49 : Nat := sunMask% [
  "g114/7g17/7fff7f7fff7g13/7fffff7fff7g11/7g11/7fffffff7fff7g152/7g23/7g23/7g11/7g30/eg2",
  "5/efffffefffffffffeg63/77ffffffefff7fffff77ffffeg17/77ffff7ffffff7efffffffeffffffff7ff",
  "eg139/7g11/7fffff7fff7g13/7fff7f7fff7g11/7g85/7efffffeefeg35/7g140/eefffefffffffff7fff",
  "ffefffffff7g11/7fffffeeeffffeefeg151/7fffeffeeg25/6f7fefffffffff7g25/efeg13/7g57/7ffff",
  "f6g35/7g133/77g10/6g11/eg12/eg22/eg12/7ffff77g10/7g33/7g17/7ffeg20/7g14/effffffff7g239",
  "/7g17/7g20/eeffff7g52/"]

/-- Packed bitset 50 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask50 : Nat := sunMask% [
  "g115/7f7fffffffffeeeffffffff7ff7g11/6g14/6effffffeffffeeeg15/7g10/67e7g117/7ffffbfbfff",
  "ffffffbff3ff77g11/bf7fff7f7fffffffff7g10/bfbg10/3b3ff73bg27/23a2ffffffff2bf66f37bfbfff",
  "f36fffffff67e77ffffffff7fffff3ff3g14/3b3bf3fbfbfffffffffe7g14/3bbfffffefffffffff7fbfbf",
  "ffff7ffbeg15/7ffffffbefafffafeffffffffbffag14/beg10/7f77ff7f6fffffefffefeg17/77g14/7ff",
  "fff6ff7ffffefffffffff6g16/77g16/3ff3g23/3ffffffff7fff7fffffff7ffffffbff3fbfbbg11/7ff3f",
  "bg27/7fe7g11/76g10/77fffefef7ef7fffffffffeffffffff6g23/7fffffffffeg21/bbfbff7fffbfb7f7",
  "bffffbffffffff7g11/77ffffffffbg19/33ffbfffffff3ff3g22/efffeeg14/6fffffff6g11/7ffffffee",
  "fffffeg42/77fffe7fffefefffff66ffff7fffff77fffe76ff6eg10/6fffff7g17/6f7eg14/7e7ffffffff",
  "7ff77f3bf6g23/76ffbfeff7ff6ffffffff7eg10/bg13/b7ffbbbfbfffffff2fb7g27/eg17/bff3fffff7g",
  "17/bffeffbffffffffeg149/afeff6af73g10/77ffffe3f66f67g14/aff3ffffebffffffff3ffbg16/7g14",
  "/7g11/6fff7f7g13/ef6fffeg17/ef6fffffeg11/efffff7fffffff6g125/abfaffffffffaffeag11/efff",
  "feefeffeffffffffefffffffffaffffeaffffffffbffffbfffbffffffffbfbfffffffff7ff7ffffaffffff",
  "fffafa2g10/bfffbfeeffefeg15/2ffffffbg13/eg14/7ffff"]

/-- Packed bitset 51 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask51 : Nat := sunMask% [
  "g117/7fffffffffeeeffffffff7ff7g26/7g12/eeeg26/7ff7g137/7g46/bg10/bbbfffbbg27/abe2fffff",
  "fffbbf7ffbfbfbffffbefffffffefef7g14/bff7g14/bbbbfffffbg10/7g14/3bffffffefffffffff7ffff",
  "fffff7fffeg15/7ffffffbffefffafeffffffffbffag28/7fffff6fffffeg45/efffffffeg26/7g20/7g23",
  "/7g12/7g17/7g49/7feg25/7fffffff7eg44/7g31/bffbff7fffffbff7bffffbffffffff7g11/7g30/bffb",
  "fffffff3ff3g22/eg19/6fffffff6g11/7ffffffeffffffeg43/7fffeffffeffffffff7g11/7fffefffffe",
  "g69/bbf6g70/bffffbbfbfffffffbff7g54/7g20/effbffffffffeg149/afeff7bff3g10/77fffffffeeff",
  "7g14/aff7ffffefffffffffbg19/7g26/7fff7f7g13/eg25/6fffffeg11/efffff7fffffff7g125/ag11/b",
  "fffbg11/efffffffeg11/efffffffffeffffeaffffffffbg32/7ffffag12/7g10/bfffffffffeg17/affff",
  "ffbg13/eg19/"]

/-- Packed bitset 52 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask52 : Nat := sunMask% [
  "g127/eg53/eeeg26/6ff7g134/bff3g17/7fffff7g33/bfbfffbg28/aba6ffffffffbbf7g11/bffffffffe",
  "fe7g18/7g21/bfbg10/7g14/bbbg29/eg25/efffafeffffffffbffag14/bg127/7g23/7g30/7g49/7feg25",
  "/7fffffff7eg44/7g34/bff7fffbg10/bffffffff7g45/bfffffff7ff7g42/6fffffff6g18/eg50/7fffef",
  "fffeffffffff7g11/7fffef6fffeg34/effeg31/bbf7g23/76ffffeg26/bg13/bg15/ag51/bg29/bg158/a",
  "fefffbffbg10/77ffffe3f6eg17/aff7ffffefffffffffbffbg16/7g26/7g19/eg57/6g125/abfefffffff",
  "fbg23/effeg23/efffffffffbg17/bfbg12/7ffffeg12/7g10/bfffffeeffefeg15/affffffbg13/eg19/"]

/-- Packed bitset 53 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask53 : Nat := sunMask% [
  "g115/7g12/eg70/7g10/6feg118/7ffffffbfffffffffbffbg58/bbfff7bg27/a3aeffffffffbbg22/7feg",
  "10/7ffffffff7g19/bfbfbfffffffffeg15/7fffffffeg23/eg15/7fffffffffefffefeg11/bg14/beg18/",
  "eg51/6ff7ffffeg44/7g35/7g11/7fffffffff7g19/7g29/7feg13/7g15/efef7eg54/eg24/bff7fffbg19",
  "/7g11/7g29/37ffbg10/bg50/7g11/7ffffffeg50/7fffeffffffeffffff7g15/ef7ffeg54/eg13/7fbbg3",
  "1/eg40/bg15/ag240/bfefffbffbg16/e3f7efeg15/eff7ffffebg11/bg43/7g19/eg57/6g125/bg11/bg6",
  "5/bg12/bfbfffffffff7g20/7g79/"]

/-- Packed bitset 54 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask54 : Nat := sunMask% [
  "g128/efffffffff7g43/eeg15/7g10/7fe7g117/7g19/7fff7g19/7fffffffff7g25/7fff7g28/e7e6ffff",
  "ffffeff6fff7g18/ef7ffffffff7fffff7ff7g14/7f7g16/e7g14/7fffffffefffffffff7g13/eg15/7g13",
  "/efeg27/eg16/7f6fffffffffefeg18/7g20/6ff7ffffeg44/7ff7g32/7fff7fffffff7fffffffff7g16/7",
  "ff7g29/7fe7g32/7ef7g42/7fffffffffeg27/7ffffff7f7g14/7g11/77g28/77g10/7ff7g26/eeg22/7g1",
  "1/7ffffffeg54/eg12/eg16/effffeg11/eg42/eg15/7ff6g32/7ff6ffffffff7g26/7g14/7g57/7g184/e",
  "ff6ef7g21/ef6g15/efffffffefffffffff7g34/7g11/6fffff7g13/efffffeg17/eg33/7g228/7ff7ffff",
  "efffffffffeff7g17/effefeg15/eg40/"]

/-- Packed bitset 55 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask55 : Nat := sunMask% [
  "227fff391f9f204f8f202f9f200fff21ff8f6fcfcffc4fef300fff22ffaff1ffffeccfdfe08fff31ff9f66",
  "6fef335fff22bfaf751fff6a7fff193f9f086f2f482f1f0a2f0f88ff0f19bf5fff2f2f1c2fcf2a2f2fffff",
  "ff8f3f1ffaaf2f28ff1f6a2f2f3b3f3fffffff39bfff2affff1fff9f0ccf0f7fef7f088f2f4ccf4f8d8f2f",
  "fa8f2f388fff2eaf2f08efff088f5fffffff28ff8f6aaf2f1b9f3f2fbfaff99ffff37fff195f5f804f4f00",
  "2f5f4f4f4f022f4f61cf5ff84f6f300f4f232f6f2f6fff010f5f44ff4f20ff4fe2ffff131f5f22bf6f351f",
  "ffbag10/98cfff998f9f9f8f8f988f9f9f8f8ffccfefffffffbaafaf98efffb98f9fd89f8ffffffffbafaf",
  "9bdf9fbabfafbddfff3b7fffffffff016f0f012f1f092f0f052f0f01af8fffffff112f4f333f3f337fff45",
  "6fff41af0fa9ff8f632faf133f9f23ffff7f7fffaaffff999f9feeefffcc8fbfcccfff8fff8f89cf8ffc8f",
  "af9f8fcffaafaf88efffa88fbfffffffb8ff8febafefdf9f9feeffeffbbfff33g10/1f5f1fffffff131f1f",
  "5f5f5f9dbffffd5f7f33bf7f33bf3f137fff555f5f519f1ffdffdf733f3f9bdf9f33ff3fb99fff3a7ffff9",
  "1f1f9c4f0f180f5f98af8f9c0f0f398f0ff88faf18ff4fbaafaf3befff180fff7baf2fb8ff5f7a2f2f1b1f",
  "5f3fbf2g115/7f7ffff31f5ff15f5ff00f5f444f6f404f4f618f5ff95f7f580f4f6b2f6f517fff400f5f50",
  "8f4ff4ff4f622f6ff39f5f66bf6f731ffff67ffff7bf3ff66f2g11/2fff3f6ff7af2ffe2f6ffeafeff66f6",
  "fff6ffff62f7ff6af2ff7fffff62faffffffff6bf2ff73fff7f7fffbbbfbf504f2f120f1fd44f4fdccfcff",
  "ffffff80f2f100f4fffffff76fffff22f3g13/722f2f131f9f32ff2f331fff2f7fff1f1f1f1f5f0fff1f1f",
  "cf5fff0f1f0f0f9f0fff5fffffff4f6f3f2f8fffff0f1f1f5f9f0fffffff6f3fff5f5f5f6fff2f7f1fff32",
  "7fff111f1f004f0f2f2f3ff88f8f040f0ff18f0ff90f2f111f5fa23f2f007fffffffff408f0f2aff2f622f",
  "2f131f1fffffff311fffffffffdfdfdf464f6f575f5f4f4f4fffffff47cf4ffe4f6f564f4f666f6fdfefff",
  "ffffff46cfcf66ffff676f6f575fff67ff7f77fffffefffff91f5ff94f4fffffffff0f4ff80ffff98fcffc",
  "0f7ff80f4fff6feff86ffff80f5ff98ffffbff4ffa2f7ffb1f5ffabffff91fffa27fff319fff004fff800f",
  "fff33fff100fffff8fffffffff102fff222fff226fff00fffff19fffb1ffff632fff131fffa3bfff311fff",
  "f27fff99bf9g13/800f0f040f0f018f0ff80f2f500f4f2f3f2ff06fff800f3fc88faf38ff0f666f6f931f3",
  "fa2bf6f757fff3a7fff111f1f00ff1f888f9f008f1fffffff018f1ff80f3fdccfdf262f7fffffff8f8f1ff",
  "fffff20ff5f632fff931f3f2fbf3fffffff"]

/-- Packed bitset 56 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask56 : Nat := sunMask% [
  "227fff391f9f204f8f202f9f200fff21ff8f6fcfcffc4fef300fff22ffaff1ffffeccfdf608fff31ff9f66",
  "6fef335fff22bfaf751fff6a7fff193f9f086f2f482f1f0a2f0f08ff0f19bf5fff2f2f1c2fcf2a2f2fffff",
  "ff0f3f1ffaaf2f28ff1f6a2f2f3b3f3fffffff39bfff2affff1fff9f0ccf0f7fef7f088f2f4ccf4f0d8f2f",
  "fa8f2f388fff2eaf2f08efff088f5fffffff28ff8f6aaf2f1b9f3f2fbfaff99ffff37fff195f5f004f4f00",
  "2f5f4f4f4f022f4f61cf5ff84f6f300f4f232f6f2f6fff010f5f44ff4f20ff4f62ffff131f5f22bf6f351f",
  "ffbag10/98cfff998f9f9f8f8f988f9f9f8f8ffccfefffffffbaafaf98efffb98f9fd89f8ffffffffbafaf",
  "9bdf9fbabfafbddfff337fffffffff016f0f012f1f092f0f052f0f01af8fffffff112f4f333f3f337fff45",
  "6fff41af0fa9ff8f632faf133f9f23ffff7f7fffaaffff999f9feeefffcc8fbfcccfff8fff8f89cf8ffc8f",
  "af9f8fcffaafaf88efffa88fbfffffffb8ff8febafefdf9f9feeffeffbbfff33g10/1f5f1fffffff131f1f",
  "5f5f5f9dbffffd5f7f33bf7f33bf3f137fff555f5f519f1ffdffdf733f3f9bdf9f33ff3fb99fff3a7ffff9",
  "1f1f1c4f0f180f5f98af8f1c0f0f398f0ff88faf18ff4fbaafaf3befff180fff7baf2f38ff5f7a2f2f1b1f",
  "5f3fbf2g115/7f7ffff31f5ff15f5ff00f5f444f6f404f4f618f5ff95f7f580f4f6b2f6f517fff400f5f50",
  "8f4ff4ff4f622f6ff39f5f66bf6f731ffff67ffff7bf3ff66f2g11/2fff3f6ff7af2ffe2f6ffeafeff66f6",
  "fff6ffff62f7ff6af2ff7fffff62faffffffff6bf2ff73fff7f7fffbbbfbf504f2f120f1f544f4fdccfcff",
  "ffffff80f2f100f4fffffff76fffff22f3g13/722f2f131f9f32ff2f331fff2f7fff1f1f1f1f5f0fff1f1f",
  "4f5fff0f1f0f0f9f0fff5fffffff4f6f3f2f8fffff0f1f1f5f9f0fffffff6f3fff5f5f5f6fff2f7f1fff32",
  "7fff111f1f004f0f2f2f3ff88f8f040f0ff18f0ff90f2f111f5f223f2f007fffffffff408f0f2aff2f622f",
  "2f131f1fffffff311fffffffffdfdfdf464f6f575f5f4f4f4fffffff47cf4ffe4f6f564f4f666f6fdfefff",
  "ffffff46cfcf66ffff676f6f575fff67ff7f77fffffefffff91f5ff94f4fffffffff0f4ff80ffff98fcffc",
  "0f7ff80f4fff6feff86ffff80f5ff98ffffbff4ffa2f7ffb1f5ffabffff91fff227fff319fff004fff000f",
  "fff33fff100fffff8fffffffff102fff222fff226fff00fffff19fff31ffff632fff131fff23bfff311fff",
  "f27fff99bf9g13/000f0f040f0f018f0ff80f2f500f4f2f3f2ff06fff000f3fc88faf38ff0f666f6f131f3",
  "f22bf6f757fff3a7fff111f1f00ff1f888f9f008f1fffffff018f1ff80f3fdccfdf262f7fffffff0f8f1ff",
  "fffff20ff5f632fff131f3f2fbf3fffffff"]

/-- Packed bitset 57 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask57 : Nat := sunMask% [
  "g114/bfbfbffffffffdffffffffbffffffffdffffffbfffffffffbfbg11/bg23/bfbfffffffbdg16/bfff7",
  "ffffffffdffffffff7fbg17/bfff7fbdffffbfff7fffffffbg15/7fbffffffdg20/effcffffffffeffeffe",
  "ffdfffffcg29/cffeffeg20/efffffffbeg10/bfffffbfffffffbfafffffffbfbfbg15/bfefffffffbfbfb",
  "fffffeg11/bfffffbfbebfbg32/dffbfffff3fffffbffffffffdff6fffff7g14/dff6fffffbfffffag19/b",
  "effffbfffbfefffffefdfffffdfffefffffafffbfff9g21/afbfffffffffbeffbfffffefffdfffeeffffff",
  "bfffbg11/bf5f3ffffffff71fffffff7fffbffffddfffb7bf7fb7g12/7f7fffff7fffffffff7f3fffffbfb",
  "fff3fbdbfffff7fffffdfffffffefff5ffffdffefff5fffffdffffddfffffff6g15/5fffffff6g15/5f7ff",
  "fff6g123/bfffff7ffff77ffff7ffefefffefe5bffffdfffffd3fefff7feffdffffef3ffff5ffefffffffe",
  "fffffffbfffe7ffeff7ffffff7fffffff3fff7f2g11/bffffffff7ff3ffefffffeffeffeff6fff7fffff7f",
  "7fffff7ff7ffffff7g10/6ff2ff7ffffff7g11/dfffbfffffff5fffffdg11/dfffbf3g37/3fff9fbg13/af",
  "ffffbf1fffbfdfafffdfffff7fffef1fafeg19/3fefafffffaf3g17/7fffff5fffefffafff7g13/3fffff3",
  "fff7fffffdfbfff1f3ff5bf3ffdfffff51f7ff77f7ffd7g23/7fbff73f3ffffffff5bg15/ef7f6ff77ffff",
  "f7g16/eg12/7f6g13/e7fffff7ffffef7f6ffffffff7ff7ff7fffffeffffffdfffffff6fffffffff5ffffe",
  "5g11/dffffcff6fff7feg27/7fffffff7ffffffffdffffeeg10/ef7fffe67ffff77ffffe7g22/67fffffff",
  "ffeffffff5g10/ef7ffff77ffff7fffffdg12/bg16/43fffee3f2faf9f3ffc9ffff45f6fbf3f6fffffffaf",
  "1f3fecffefbfff3ffffffff71f3fb7bf7ffd7ffffeffffff3f3ffffffffeffffffffbffffffff7bg16/6bg",
  "11/bf3ffffffff7ff7fff7ffff77f7g13/"]

/-- Packed bitset 58 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask58 : Nat := sunMask% [
  "g136/bg15/bg11/bg11/bg55/7g41/7ffdffffffff7g53/effcg11/effeffffffffcg29/cg35/eg24/bfag",
  "11/bg15/bg11/bfbg17/bfffffffffbfbg116/effffffffbfffffffffdg19/bfff9g23/bg13/bfffffffff",
  "dg11/bg19/3ffffffff71g16/ddffff7bf7g15/7f7g15/7f3g11/bfffbfffff7g13/effffffffdg18/dfff",
  "ffff6g15/5g23/5g233/7fffffff7fffff3g11/bg11/bffefffffeffffffff7fffffffff7f7g29/bg33/5f",
  "ffffdg11/dfffff3g37/3fff9g31/afffffffff7fffffbfbg21/3fefffffffff7g17/7fffff7fffffffbff",
  "f7g127/6ff77g35/7g16/7g168/7g59/7fffff7g23/bg16/43ffffebfafffff7ffc9g23/1f3g11/bffffff",
  "fff3fffffbf7fff7ffffeffffff3f3ffffffffeg36/bg13/7g15/7ffff7g16/"]

/-- Packed bitset 59 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask59 : Nat := sunMask% [
  "g152/bfffffffffbfbg11/bg23/bfbg25/bfff7g17/7fbg17/bfff7fffffffbfff7g23/7fbg27/effeg11/",
  "effeffffffffeg29/effeg23/efffffffbeg10/bfffffbfffffffbfffffffffbg19/bfefffffffbfbfbfff",
  "ffeg11/bfffffbg121/beffffbfffbfeg17/efffffafffffffbg21/afbfffffffffbfffbfffffefffffffe",
  "effffffbg15/bfff3fffffffff3fffffff7g13/bfbf7g15/7f7g15/7f7fffffbfbfffbfbfbg19/efff7g11",
  "/7g19/7g15/7fffffffeg15/7f7g239/3fffff2g26/efffffeffffffff6fffffffff7g28/effag25/bg29/",
  "bfbg37/bfffbfbg21/7fffbfffafffffffff7fffff3fbfeg19/3fefefffffef7g23/7fffefffafff7g13/3",
  "fffff3fff7g11/3f3fffff7fffffffff3f7fff7f7fff7g23/7fbfff3f3fffffffffbg15/eg71/eg24/eg14",
  "/6fffffffff7ffffe7g16/eff7fff7g29/7fffffff7g14/eg10/efffffeeg11/eg34/eg17/eg49/3fffee3",
  "f2fefff7ffebfffffffffbf3f6fffffffaf3f3feeffeg15/3f3fbfbf7fff7ffffeffffff7f3ffffffffeg4",
  "8/bf3g11/7fff7g21/"]

/-- Packed bitset 60 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask60 : Nat := sunMask% [
  "g108/7fffff3fffbffbff3ffbffffffff7fbfff7f3fff7fffbfff3fbfff3bbf3fffffffbfbf3ffbbfbf3bf",
  "f3f7fbf3f7bbf3fffffff3bffffaag10/2fff6fffffffabfffffeff6fafff6ffbffff3affff2eff6f6ffff",
  "faag10/aaffff7bff7f7bff7f3ffffffbfffff3ffff3fffffb3efffbaefffefefff26ffff63fffffaeffff",
  "2afff23ffff7fffffa3afff66ffff22ffffeaffff73bfff3fffff3fbfffbbg10/bbefffbbffffbfafffbbf",
  "fbfbfffeg13/bfafafffffffbbafbfffffaffffffffbbfbffbffbg13/3bg10/bbffbfabffffabaf3f6ffff",
  "fabffeg13/3bbf3f7fffffffeffffbffefffffff6bafaffbbfbf3bffff7fffffaaffffbfffbfefefffefef",
  "ffefefffafffffabffeffeag15/efefffabafffffffffbaffbffbafefffbfbffffffffbbfff33g10/3fff3",
  "fffffffbbbfff7fff7fbg11/33bf7f33ff3ff7fffff7ff7fffbfbfffffff77ff7ffbffbfb7ff3fbbffff7f",
  "ffffffff7fffefefffffffffefffffffff7fff7fffffff7fff7fffefefffffffffefffffffefffff7g11/7",
  "f7fff7g115/7fffffffff7fffff7ffeefffefef7f6eef6f7fff7fffffff7fff7f7fff7f7fffffefef7f7ee",
  "fefffff7f6eef6fffffff7fff7f7ffffffeffffffff7ff7ef6g11/7fffff6ff7ff6ffeeffffeeffff7ff6f",
  "ffefffffeffff6effff7fffff6eg13/7ff7ffff7g11/7bef2fbeeg22/affff3fafffffffff7g23/7aaf2ff",
  "bbfbf3bff3fbfbfffafffffbfff7fbfff2fffffffefffffbfbf3fefff6g11/7fffbf2fefffffafbfffffff",
  "afffffffefffffffff7fffff3fffffff33ffff3fff3f3fff3fbffffffbbfbffffffff7ff7ffbffff33bf7f",
  "b3bf3f77g10/73bfbf3bff3f73bf3f73bf3fffffff33bg15/67g35/7ffff6g17/6g11/67ffff77fffff7ff",
  "ff77fffffeg14/6fffffffffef7ffeefffffffefffeffffeef7fffeg10/eef7g14/eef7fffff7g14/effff",
  "7fffff6fffffeeg10/76g16/76fffff6ffff67ffffeefffff7fffff7ffff67ffff77fffff7fffff7g10/bf",
  "ffbg13/abffff26ffaf63ff6ffaffff72ff7f2fff2fffffffafff3feaffafffffff67ff6ff3ff3fbfff7ff",
  "7fffffeffff3fff3f2bff3faaefffabaf3fffffff23ff7ffbafffffffff26g10/bfbf3fffffff2aff7f63a",
  "fffffffff3fbf3fffffff"]

/-- Packed bitset 61 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask61 : Nat := sunMask% [
  "g127/bg16/bfffffffbfffffffffbbbg11/bffffbg12/bffffbbg27/bfff7g17/7fbffffffbfffffbffffb",
  "fff7fffffffbg11/bbg11/bff7fbffffffbg23/eg11/eg11/eg29/efffffeg40/bfffffbbffffffaffffff",
  "fffbg17/bfbfefffffffbfafbfffffafffffffffbfbffbffbg31/eg11/eg27/7g17/efffffffefffeg19/b",
  "affffbfffbfefffffffefffffefffefffffabffffffbg21/afbfffffffffbfffbfffafeg14/bbfffbbg10/",
  "bfff3fffffffffbfffffff7g13/bbbf7ffbg14/7fffffbg11/7ffbffbfbfff3fbbg14/7fffffefffffffff",
  "eg25/7fffeg11/efffffffefffff7g11/7g147/efffefefeg31/efefffffffeg41/7fffff6g26/eeffffee",
  "fffffff6fffefffffeg89/bg35/bfbfffbfbfffffffffbfffffffffbfffffbfffag19/eg19/bfefefffffa",
  "fbg31/bg17/3fffff3g11/bg11/7ffbffffffbf7fffff7g23/7fffbfbffbbf3ffffffffbbg15/eg59/eg11",
  "/eg24/eg14/6fffffffffef7ffeeg11/effffeff7fffeg37/7g14/eg10/efffffeeg11/eg34/eg71/eeffa",
  "febff7ffafffffaff7fbfff6fffffffafff3feaffag14/bff3fbfff7ffffffffeffffbfff3fafffbfaeeff",
  "fffef3fffffffabfffffbefffffffffbg11/bfbf3fffffffabff7fefag21/"]

/-- Packed bitset 62 in the quad geo1r10neg y certificate. -/
noncomputable def certificateQuadGeo1R10NegYMask62 : Nat := sunMask% [
  "g108/7fffff3g12/bg16/3fffffffbfff7fffff3bbfffffffffbfbffffbg10/7fbffffbbfffffffff3g17/",
  "6fff6g19/eg11/7effff6fff6f7fffffeeg11/effff7fff7fffff7g43/7fffff7g23/7g17/7g41/bg23/bg",
  "17/bfafbfffffffbbbg16/bbfbg19/7g27/7f7g23/7fffff7fffffffefffffffefffffffefefeg19/bbfff",
  "fbfffbfefffffffeg15/abffffffag15/effffffbafffffffffbbffbffbafffffbfbffffffffbffff3bg10",
  "/3fff3ffffffffbffff7g17/7fff7f3bg14/7fffffbg11/7ffbffbfffffffbbffff7fffffffff7fffffeg1",
  "9/7fff7fffffff7fff7fffeg11/eg25/7g121/7fffffffff7fffff7ffeefffffff7f7fffff7fff7fffffff",
  "7fff7fffffff7fffffefeffffeffefffff7f7fff6g29/7fffff6g23/7fffeffffeefffffff7fffffffffeg",
  "55/6ffeeg22/bffffffeg35/af6fffbfbfffffffffbfffffffffbg29/efff7g11/7fffff6fffffffafffff",
  "ffffag17/7g133/6g41/6g47/7g21/6g11/7g15/effffeef7fffeg11/eg16/eff7fffff7g19/7fffff6fff",
  "ffeeg10/7g17/7eg10/6fffffeeg50/bg14/bg10/ebfffffbg10/bfffbg17/afffffffefffeffbffbg19/b",
  "fff3fafff7fafeffffbff3fffffffabfffffbafffffffffag11/bfbfffffffffaaff7fefag21/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R10NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R10NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R10NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R10NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R10NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R10NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R10NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R10NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R10NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo1R10NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo1R10NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo1R10NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo1R10NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo1R10NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo1R10NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo1R10NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo1R10NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo1R10NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo1R10NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo1R10NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo1R10NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo1R10NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo1R10NegYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo1R10NegYMask23
private noncomputable def m23 : Nat := certificateQuadGeo1R10NegYMask24
private noncomputable def m24 : Nat := certificateQuadGeo1R10NegYMask25
private noncomputable def m25 : Nat := certificateQuadGeo1R10NegYMask26
private noncomputable def m26 : Nat := certificateQuadGeo1R10NegYMask27
private noncomputable def m27 : Nat := certificateQuadGeo1R10NegYMask28
private noncomputable def m28 : Nat := certificateQuadGeo1R10NegYMask29
private noncomputable def m29 : Nat := certificateQuadGeo1R10NegYMask30
private noncomputable def m30 : Nat := certificateQuadGeo1R10NegYMask31
private noncomputable def m31 : Nat := certificateQuadGeo1R10NegYMask32
private noncomputable def m32 : Nat := certificateQuadGeo1R10NegYMask33
private noncomputable def m33 : Nat := certificateQuadGeo1R10NegYMask34
private noncomputable def m34 : Nat := certificateQuadGeo1R10NegYMask35
private noncomputable def m35 : Nat := certificateQuadGeo1R10NegYMask36
private noncomputable def m36 : Nat := certificateQuadGeo1R10NegYMask37
private noncomputable def m37 : Nat := certificateQuadGeo1R10NegYMask38
private noncomputable def m38 : Nat := certificateQuadGeo1R10NegYMask39
private noncomputable def m39 : Nat := certificateQuadGeo1R10NegYMask40
private noncomputable def m40 : Nat := certificateQuadGeo1R10NegYMask41
private noncomputable def m41 : Nat := certificateQuadGeo1R10NegYMask42
private noncomputable def m42 : Nat := certificateQuadGeo1R10NegYMask43
private noncomputable def m43 : Nat := certificateQuadGeo1R10NegYMask44
private noncomputable def m44 : Nat := certificateQuadGeo1R10NegYMask45
private noncomputable def m45 : Nat := certificateQuadGeo1R10NegYMask46
private noncomputable def m46 : Nat := certificateQuadGeo1R10NegYMask47
private noncomputable def m47 : Nat := certificateQuadGeo1R10NegYMask48
private noncomputable def m48 : Nat := certificateQuadGeo1R10NegYMask49
private noncomputable def m49 : Nat := certificateQuadGeo1R10NegYMask50
private noncomputable def m50 : Nat := certificateQuadGeo1R10NegYMask51
private noncomputable def m51 : Nat := certificateQuadGeo1R10NegYMask52
private noncomputable def m52 : Nat := certificateQuadGeo1R10NegYMask53
private noncomputable def m53 : Nat := certificateQuadGeo1R10NegYMask54
private noncomputable def m54 : Nat := (sunMask% ["g2160/"])
private noncomputable def m55 : Nat := (sunMask% ["g2160/"])
private noncomputable def m56 : Nat := certificateQuadGeo1R10NegYMask55
private noncomputable def m56c0 : Nat := certificateQuadGeo1R10NegYMask56
private noncomputable def m57 : Nat := certificateQuadGeo1R10NegYMask57
private noncomputable def m58 : Nat := certificateQuadGeo1R10NegYMask58
private noncomputable def m59 : Nat := certificateQuadGeo1R10NegYMask59
private noncomputable def m60 : Nat := (sunMask% ["g2160/"])
private noncomputable def m61 : Nat := (sunMask% ["g2160/"])
private noncomputable def m62 : Nat := certificateQuadGeo1R10NegYMask60
private noncomputable def m63 : Nat := certificateQuadGeo1R10NegYMask61
private noncomputable def m64 : Nat := certificateQuadGeo1R10NegYMask62
private noncomputable def m65 : Nat := (sunMask% ["g2160/"])
private noncomputable def m66 : Nat := (sunMask% ["g2160/"])
private noncomputable def m67 : Nat := (sunMask% ["g2160/"])
private noncomputable def m68 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [41, 38735, 50274, 25154, 32687, 49220, 38787, 160, 188, 25172, 78109, 18755, 5644, 5791, 13711,
    71897, 136949, 77925, 314, 71925, 76484, 141531, 17518, 46079, 17436, 355, 61152, 76524,
    14528, 130716, 196635, 67424, 68684, 137051, 120871, 67913, 47699, 39016, 21999, 19755, 60506,
    17497, 200003, 24177, 31956, 55800, 71517, 131083, 87272, 149167, 200359, 6230, 72016, 39505,
    22457, 76769, 39344, 6546, 143623, 165618, 62819, 25646, 166029, 76619, 25800, 127902, 46542,
    130899, 66095, 25680, 31299, 134284, 150056, 46483, 150068, 30756, 25965, 56029, 17378,
    153203, 21969, 1196, 134788, 919, 5809, 97544, 96548, 25892, 130811, 90486, 87097, 47313,
    178160, 87015, 149977, 41037, 128460, 72639, 18999, 51634, 7804, 127786, 91643, 33304, 63252,
    92793, 155461, 158501, 114059, 61789, 111684, 91629, 40593, 137173, 139344, 101774, 124522,
    41018, 77242, 7757, 40644, 80781, 7788, 26649, 115299, 187453, 7808, 81275, 122909, 18146,
    135338, 97016, 67268, 1923, 149546, 62026, 122993, 80047, 20395, 47909, 15846, 144506, 26879,
    115914, 20109, 92638, 59652, 2360, 92420, 111569, 7622, 191946, 176732, 126953, 51579, 1734,
    96338, 135786, 125019, 7054, 134761, 51341, 73146, 82146, 59932, 35373, 147854, 159598,
    140284, 135359, 121326, 147982, 2567, 139399, 77386, 121333, 41183, 154572, 20791, 85131,
    212981, 35475, 85136, 153825, 8027, 163139, 126090, 121270, 197925, 18229, 150838, 77126,
    66492, 96372, 47537, 205536, 36302, 23118, 61385, 60880, 111723, 78944, 90644, 162601, 96131,
    147837, 101721, 40495, 130425, 150458, 125833, 7339, 8302, 162926, 126964, 129569, 14751,
    194023, 137119, 32959, 112169, 137467, 200135, 120955, 53466, 67061, 53378, 72899, 8457,
    110844, 20677, 120118, 51703, 168548, 47047, 7988, 9149, 51729, 3097, 165387, 113915, 188115,
    2684, 41855, 173570, 96570, 82551, 135731, 2733, 125103, 165424, 15303, 2802, 129828, 17919,
    2832, 72994, 109134, 69031, 155707, 9393, 42006, 183498, 145079, 180261, 51955, 102516,
    136207, 86254, 2286, 144208, 8961, 46838, 161735, 40700, 130581, 3057, 145049, 41831, 27199,
    197140, 193431, 15967, 143818, 166163, 159733, 69568, 151025, 118807, 64513, 126260, 9865,
    198532, 137760, 112379, 106187, 159792, 149441, 50647, 215962, 119285, 165317, 163305, 156054,
    181925, 190633, 189006, 134869, 151140, 3548, 52062, 10097, 42753, 69916, 128597, 193557,
    221948, 151219, 142302, 181687, 211055, 210986, 196730, 145513, 186143, 208533, 43195, 173634,
    208001, 10412, 132486, 112495, 198735, 206117, 196967, 106705, 128726, 212945, 151410, 222334,
    186798, 204974, 151479, 218710, 219487, 169524, 160023, 4016, 163616, 211247, 106987, 43521,
    148541, 48481, 130478, 109607, 210661, 4087, 149183, 93711, 116917, 99772, 74363, 210700,
    215344, 102813, 116978, 205646, 93935, 52182, 43878, 128984, 204428, 58392, 112989, 107365,
    44332, 182340, 83817, 152053, 165949, 123657, 130097, 37473, 149033, 152130, 176368, 44504,
    123682, 148823, 75202, 4954, 161410, 75284, 30983, 138701, 214010, 204432, 32349, 164017,
    21404, 105043, 180050, 184579, 216746, 89272, 220609, 5219, 85724, 179034, 189283, 91157,
    86680, 192860, 143246, 65006, 214111, 180824, 210302, 213619, 12529, 183266, 126697, 196283,
    149095, 202672, 123996, 197006, 111115, 167598, 206878, 190411, 133822, 199857, 198455,
    119444, 179149, 59211, 113527, 168903, 65299, 23327, 45312, 217630, 110071, 161475, 12776,
    133870, 79861, 216384]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [162764, 162655, 65409, 78719, 143469, 29327, 59335, 70380, 29354, 104471, 129847, 218790,
    16838, 162659, 188034, 194077, 18624, 148931, 198496, 30639, 174725, 157220, 70546, 157244,
    45613, 29475, 139886, 148607, 45623, 32413, 118946, 162698, 76318, 13375, 45796, 208698,
    101090, 89922, 89937, 175439, 215444, 124156, 203807]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [23493, 13609, 18678, 19373, 13565, 161521, 33676, 110619, 17147, 55651, 76475, 94638, 32604,
    55642, 52503, 61024, 49640, 144171, 21603, 126, 144086, 61119, 94623, 33914, 141138, 22556,
    33726, 378, 18728, 59589, 225, 5792, 59615, 136072, 134838, 13623, 56011, 38817, 125402,
    194036, 17412, 97444, 71387, 19682, 213, 141060, 110467, 186151, 51108, 81497, 62892, 183774,
    130783, 51189, 25667, 19980, 22315, 23756, 50894, 6048, 144141, 86700, 191279, 81652, 46588,
    62767, 1217, 18850, 936, 944, 134407, 840, 62900, 54072, 155379, 125774, 155587, 56629,
    150189, 62411, 14157, 1067, 145332, 34530, 31723, 39936, 137121, 119732, 56479, 1856, 103394,
    19923, 34726, 23928, 62693, 22640, 147789, 15527, 53214, 122243, 128436, 32004, 81215, 31370,
    98046, 32878, 121623, 114828, 67028, 77044, 32922, 178313, 112246, 60024, 41140, 114192,
    112264, 30044, 72963, 187366, 21583, 130833, 51174, 31780, 62417, 19742, 38919, 23542, 33592,
    34579, 61205, 70849, 63325, 145855, 135233, 131138, 90942, 167997, 35835, 178541, 72571,
    31382, 122743, 121649, 46994, 63217, 67049, 155486, 141544, 105500, 15189, 35271, 112189,
    20625, 35920, 150568, 9031, 8377, 70969, 113983, 162078, 181371, 3073, 35995, 2661, 77403,
    166578, 20822, 9202, 183478, 57125, 96285, 66249, 54926, 26814, 30268, 36179, 154399, 86774,
    8714, 145941, 135093, 41929, 30321, 15358, 192431, 69044, 20431, 137414, 154631, 111887,
    118209, 18339, 49980, 104735, 103823, 193071, 203527, 137744, 201231, 3445, 178602, 206535,
    197319, 18395, 180399, 137999, 16049, 16153, 173931, 106674, 170651, 206811, 91185, 138666,
    122727, 48794, 166270, 105083, 5262, 12110, 75446, 162113, 48845, 220541, 144045, 147422,
    110025, 70213, 140595, 205996, 207940, 187999, 154523, 175340, 220356, 200577, 170442, 38520,
    192958]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [13530, 13546, 30717, 159352, 17112, 88, 17100, 46156, 138, 62530, 31530, 6413, 130724, 185978,
    34030, 59542, 71991, 14501, 30743, 17475, 94690, 17347, 24347, 31080, 49473, 34594, 59636,
    25881, 51005, 59694, 121547, 186513, 181029, 196029, 189308, 183661, 152624, 160942]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [13546, 30717, 46156, 17100, 17112, 138, 88, 33696, 19442, 62530, 67011, 46143, 86126, 34752,
    49332, 326, 185978, 34030, 124166, 153191, 111542, 76597, 54188, 17347, 153731, 113847, 24347,
    46453, 31080, 25905, 165796, 55853, 25881, 59694, 124725, 9498, 121547, 148695, 137474, 51759,
    155786, 119945, 36210, 140821, 119707, 47945, 199124, 221012, 181029, 93495, 196029, 4981,
    184820, 189308, 152624]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [17130, 13546, 30717, 138, 17112, 88, 59542, 97320, 54199, 23729, 131106, 326, 81664, 124166,
    126845, 155344, 46143, 49332, 185970, 49691, 144144, 144833, 34030, 17475, 82535, 24347,
    61316, 34451, 31080, 49473, 94690, 95300, 124725, 78357, 52855, 51759, 20327, 155786, 36210,
    140821, 85061, 9322, 184820, 113294, 12425, 183661, 152624]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [13530, 17130, 25492, 46156, 31530, 131106, 59542, 326, 81664, 154617, 155344, 71991, 6413,
    24256, 94690, 130724, 49691, 17475, 39426, 51005, 135855, 95216, 61316, 5996, 34518, 49473,
    30743, 25881, 177298, 141792, 78357, 40974, 52855, 35943, 164868, 203134, 184820, 12180,
    183661]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [23493, 13609, 30717, 13546, 33676, 29710, 110619, 33696, 17112, 97283, 77910, 61024, 18728,
    54188, 88, 138, 76650, 97320, 126, 55642, 136072, 94623, 52503, 61119, 130783, 21583, 22556,
    33914, 144171, 38817, 17347, 141138, 56011, 125402, 5792, 46143, 187366, 59615, 6720, 60453,
    124166, 24237, 213, 165796, 46588, 158169, 183774, 326, 31723, 49332, 185978, 86126, 46287,
    34530, 53214, 34030, 191279, 153771, 65998, 23756, 155404, 39203, 31080, 38919, 55853, 52551,
    188877, 51108, 27361, 126845, 141060, 130833, 34752, 81497, 49452, 56629, 150189, 1217, 62411,
    24347, 51174, 6048, 944, 54072, 155038, 124725, 67028, 121649, 67049, 70801, 51759, 80274,
    31919, 63098, 51018, 14157, 55448, 62417, 38956, 34579, 61205, 22640, 25905, 147821, 6029,
    56535, 145286, 63325, 188914, 167863, 131138, 68865, 98046, 155587, 121623, 1856, 19092,
    72550, 72571, 31382, 77265, 26685, 56299, 153918, 105500, 98239, 112246, 22785, 137474,
    155786, 9202, 92728, 64103, 157550, 15358, 20908, 20431, 154631, 35666, 147789, 5972, 25667,
    70849, 15004, 79322, 26430, 63217, 23938, 112189, 150568, 9031, 112197, 8377, 70969, 24613,
    181371, 63475, 66334, 140790, 114192, 2661, 153821, 95796, 77401, 115964, 20822, 15278,
    119945, 54796, 36210, 154399, 30044, 140821, 111270, 145941, 47945, 41929, 131567, 69044,
    137414, 87759, 18339, 60143, 35662, 155856, 158090, 2304, 199124, 189914, 18395, 180399,
    93495, 196029, 106678, 44316, 122727, 75395, 184820, 154468, 12110, 144045, 100739, 113294,
    222383, 193868, 48960, 133737, 70213, 140595, 207940, 187999, 60834, 122142, 113541, 152624,
    186497, 183705, 183202, 152701, 192958, 120724, 65672, 68437, 25087, 157251, 203674, 215111,
    162850, 153092, 45888]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [161521, 13565, 19373, 55651, 76475, 62530, 46156, 46259, 378, 225, 6578, 21603, 19980, 19682,
    125774, 67011, 343, 13824, 113847, 65967, 62892, 111542, 49640, 153731, 19923, 97444, 131048,
    127797, 128436, 178313, 72963, 59589, 33897, 23928, 38987, 191056, 76597, 47185, 114828,
    32922, 46994, 146057, 36105, 119707, 8714, 126153, 137203, 86826, 134541, 203527, 183550,
    3445, 178602, 197319, 16049, 91185, 4981, 178292, 48794, 105083, 220541, 193845, 201274,
    122205, 200442, 70511]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [13555, 139286, 13691, 62530, 25507, 130735, 46156, 46259, 134195, 134344, 6588, 134184, 31847,
    67011, 131116, 50894, 13824, 113847, 108887, 68644, 168981, 134318, 90537, 131048, 134296,
    94693, 191056, 149275, 62892, 111542, 76597, 72407, 102128, 153873, 32922, 115789, 157467,
    153731, 95227, 25598, 39048, 23928, 38987, 49371, 134956, 14107, 47185, 96880, 127797, 86202,
    98085, 41071, 109020, 146057, 2655, 67287, 119707, 126153, 134541, 2948, 73622, 118140, 27526,
    203527, 183550, 3445, 216339, 130319, 178602, 42735, 70045, 201461, 78618, 120542, 220541,
    136534, 52291, 201274, 70511, 211631, 216291]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [17130, 139286, 13691, 76475, 55651, 17318, 130735, 46259, 68508, 19559, 131116, 113847, 134195,
    13824, 49463, 95227, 206494, 134344, 840, 6578, 134318, 49640, 378, 34451, 134296, 108887,
    81648, 191056, 178313, 93117, 49371, 127797, 7279, 98085, 131401, 9498, 217055, 109020,
    146057, 35995, 2655, 140119, 36105, 85061, 126153, 73622, 27526, 137242, 2322, 112317, 216339,
    16049, 52291, 122205, 139857, 171031]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [17130, 161521, 13565, 55651, 76475, 134838, 225, 17318, 19559, 94638, 378, 49691, 19980, 49463,
    18850, 62892, 131116, 71918, 840, 81652, 19682, 49640, 34451, 71387, 65967, 19700, 128436,
    119732, 114818, 7457, 178313, 112264, 72963, 73779, 59589, 23928, 153597, 97444, 47207, 32922,
    41116, 35995, 166578, 183478, 36105, 30863, 85061, 203527, 201231, 3445, 223124, 197319,
    16049, 16153, 199311, 191203, 105083, 220356, 183661, 122205]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [23493, 21, 5552, 17130, 30717, 17112, 17318, 81664, 49640, 33696, 18728, 225, 76475, 144171,
    130783, 378, 19559, 52503, 55642, 46143, 183774, 136072, 46287, 271, 23756, 30734, 23729,
    21583, 124166, 33832, 148457, 49334, 206494, 67606, 131116, 54090, 22556, 34530, 326, 68692,
    72215, 162251, 17475, 51005, 134316, 51189, 34451, 62411, 25905, 6021, 113813, 150189, 153597,
    6088, 155038, 46749, 144833, 80274, 92367, 14958, 147821, 49691, 177298, 96866, 122243,
    173541, 63292, 70801, 36210, 31919, 51174, 14157, 61316, 1016, 840, 134296, 196802, 38956,
    147789, 136561, 188914, 162946, 140380, 121623, 53449, 20202, 18100, 122743, 7130, 177231,
    113828, 87799, 60743, 181371, 35995, 68919, 22785, 82535, 155786, 15278, 183478, 144749,
    36105, 54926, 54796, 30044, 140821, 90668, 169065, 15358, 137216, 179508, 20431, 62191,
    137577, 49265, 14168, 94733, 145286, 15004, 124706, 2392, 53431, 79339, 72550, 17817, 20233,
    52855, 112246, 3073, 129863, 140790, 140111, 192105, 25338, 165421, 95796, 186705, 119892,
    71728, 51799, 8054, 150804, 186650, 129959, 30863, 86774, 85061, 131509, 135093, 53615, 85664,
    69044, 145057, 60143, 183533, 137242, 69677, 142167, 165849, 120217, 217746, 180399, 124326,
    223281, 95942, 196489, 16049, 16153, 132479, 199310, 106678, 206811, 177761, 176924, 129076,
    100285, 133302, 92051, 117286, 184820, 129224, 60834, 122205, 38520, 120724, 139857, 203674,
    200668, 164545, 79945, 153092, 29646, 84948, 188105]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [161521, 13609, 33676, 77910, 110619, 134838, 141138, 61119, 5792, 71918, 126, 65998, 88, 19524,
    54188, 94638, 144144, 94623, 49463, 194036, 51108, 18850, 944, 97444, 86700, 19980, 188877,
    24237, 67028, 33914, 1217, 6048, 31080, 22640, 71387, 25667, 63325, 131138, 155587, 35764,
    114818, 141257, 73753, 157550, 24347, 51018, 97557, 34030, 65967, 70849, 47207, 124725,
    128436, 78357, 79322, 81215, 98046, 101734, 103394, 72571, 63308, 81962, 32922, 56299, 153918,
    155486, 105500, 63475, 60024, 2661, 153821, 96285, 30264, 154399, 92728, 145941, 9341, 18339,
    146181, 3445, 137999, 122727, 105083, 144045, 187999, 122142, 125234, 170703, 193960, 52320,
    117742, 170451]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [134133, 13609, 33676, 61119, 77910, 110619, 141138, 76650, 97283, 126, 49463, 54188, 65998, 88,
    71918, 185970, 118991, 94623, 61024, 55892, 55853, 195793, 61885, 130735, 5652, 944, 31723,
    188877, 24237, 167896, 51108, 51759, 209, 34360, 31080, 38988, 50959, 190515, 56535, 63325,
    131138, 67028, 56299, 93117, 174906, 24347, 51018, 22640, 25667, 34030, 70849, 40020, 124725,
    180226, 125376, 98046, 86210, 131401, 72571, 63217, 26685, 153916, 105500, 63475, 2655,
    153821, 126047, 64103, 131567, 20908, 18339, 73622, 137434, 155856, 112317, 194346, 137999,
    122727, 144045, 113294, 143222, 187999, 122142, 125234, 170451, 12931, 162850, 45888, 184417]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [134133, 18685, 33948, 77910, 5652, 50314, 54188, 97283, 46207, 49463, 39637, 76648, 71918,
    33897, 62851, 61024, 13824, 34360, 31080, 144144, 31640, 55892, 94711, 49662, 71387, 135078,
    195793, 61885, 41753, 17525, 66077, 153248, 167896, 70863, 40020, 140734, 20188, 99021,
    141257, 174906, 120026, 41600, 1168, 6079, 38988, 50959, 34030, 124725, 101554, 135855, 40202,
    86210, 63308, 40250, 128418, 56299, 32500, 15160, 2556, 2655, 153821, 96285, 158419, 148760,
    93117, 53584, 159647, 137434, 95869, 112317, 194346, 69628, 82839, 132129, 137999, 183988,
    140295, 92171, 122142, 125234, 168322, 139888]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [45991, 161521, 33676, 141138, 76648, 33948, 46207, 19524, 94638, 25618, 94690, 34360, 5652,
    32515, 49463, 94711, 19615, 18850, 144144, 55892, 131043, 97444, 24281, 31283, 40974, 149014,
    41753, 944, 96847, 34473, 153256, 25667, 161581, 61885, 70863, 78357, 81215, 140734, 63308,
    141257, 188302, 53584, 41600, 1217, 17525, 6079, 54072, 39151, 71387, 65967, 63325, 131138,
    150363, 135855, 40202, 153862, 15636, 114818, 103394, 121840, 72571, 120883, 40250, 56299,
    32500, 105500, 63475, 2556, 153821, 2290, 182398, 105083, 100387, 179878, 144045, 92171,
    170451, 210194]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [21, 5571, 13609, 161521, 5552, 17130, 33676, 61024, 94638, 17318, 32604, 76475, 19524, 71918,
    49640, 52503, 378, 141138, 62767, 33914, 5792, 225, 46143, 23729, 23756, 81664, 131106, 38754,
    59542, 13623, 33832, 49463, 51005, 94690, 194036, 17229, 326, 6048, 161581, 134216, 18850,
    47684, 144144, 71387, 97444, 718, 731, 46216, 51174, 34530, 110467, 22014, 105156, 135960,
    1217, 34451, 68692, 5972, 6021, 49691, 101396, 148470, 17475, 31283, 944, 34726, 62900,
    147789, 39151, 136561, 78357, 2488, 121840, 62628, 97557, 61316, 92367, 134407, 153597, 54072,
    25667, 19980, 65967, 40974, 155587, 158735, 149014, 70801, 9341, 49265, 150189, 80274, 31919,
    39043, 134849, 17525, 96847, 49473, 23542, 840, 34473, 72193, 70863, 177298, 188914, 145855,
    141792, 47259, 47277, 122243, 128436, 32004, 35764, 135855, 90077, 114818, 103394, 86797,
    120883, 40250, 7457, 20233, 181371, 112246, 140111, 114192, 141257, 72963, 73779, 9322,
    137216, 51475, 179508, 22374, 19742, 23595, 92233, 63325, 95300, 47207, 122856, 166551,
    131138, 159065, 141741, 110217, 79339, 81215, 18919, 7038, 145809, 56479, 53449, 35835, 72571,
    63308, 15100, 35231, 18130, 56299, 105500, 7877, 52855, 9104, 35968, 3073, 35995, 158380,
    2661, 25336, 153821, 20774, 20327, 166578, 155786, 183478, 164868, 36105, 54926, 64073, 30268,
    51799, 90668, 135093, 77151, 145057, 111887, 118209, 104735, 183533, 30458, 204252, 212333,
    3445, 145195, 154001, 180399, 178655, 223281, 16049, 83046, 16153, 198272, 199310, 106678,
    85996, 70161, 142708, 179701, 190090, 206811, 44436, 177761, 222572, 122727, 117286, 184820,
    218864, 194871, 154120, 105083, 179878, 75446, 162113, 48845, 144045, 211014, 182815, 143323,
    117660, 193960, 147573, 141101, 38520, 117742, 211005, 65594, 13018, 77791, 162830, 78777,
    139857, 223016]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [13530, 45991, 18678, 23493, 25492, 144163, 61119, 19373, 55642, 134838, 18728, 17147, 110619,
    51108, 154617, 25881, 136072, 130783, 30743, 6413, 155379, 191279, 13565, 936, 34518, 31370,
    98046, 119732, 15358, 41406, 20431, 18339, 197319, 18395, 130113]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [23493, 17147, 19373, 13565, 144163, 110619, 134838, 55642, 46287, 61119, 18728, 17112, 62892,
    51189, 136072, 25618, 148457, 188877, 51108, 154617, 134316, 91328, 22556, 183774, 271,
    130783, 14157, 1067, 62693, 46749, 144833, 31370, 121623, 66334, 36210, 30044, 21583, 130833,
    62411, 6079, 22640, 147821, 155379, 86700, 135237, 53431, 98046, 140380, 97778, 1856, 72550,
    122743, 192105, 96285, 73753, 154399, 140821, 92728, 15358, 192431, 69044, 20431, 18339,
    18395, 107512, 91185, 5262, 129224, 187999, 220356, 120724, 25087]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [45991, 144163, 32515, 33948, 62851, 67010, 61859, 46287, 62892, 94709, 61885, 136072, 33407,
    21936, 25618, 6088, 148457, 154617, 54535, 271, 17982, 22728, 162251, 140734, 72550, 105342,
    41753, 85061, 157475, 41349, 15358, 21583, 130783, 62411, 1016, 6079, 76745, 14168, 95267,
    40034, 40202, 153862, 15636, 97778, 122743, 32500, 113873, 7130, 2556, 140790, 192105, 95796,
    53584, 20431, 41600, 107512, 91185, 100387, 129224, 120724, 203674]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [45991, 18678, 25492, 19373, 17147, 33948, 134838, 62851, 67010, 61859, 62892, 18730, 61885,
    33407, 54199, 118108, 94709, 25881, 51108, 21936, 153256, 6387, 25618, 148457, 154617, 126845,
    17982, 30743, 67722, 174413, 105535, 82534, 271, 936, 6079, 76745, 34578, 162251, 19765,
    105620, 118854, 80318, 31370, 148378, 15636, 97778, 72550, 32500, 109267, 41753, 90973,
    145941, 118184, 192431, 41600, 103823, 64741, 91185, 220507, 129224, 133653]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [23493, 54188, 94623, 97283, 31464, 126, 77910, 33696, 130735, 97320, 29748, 55701, 160, 188,
    55642, 78099, 139286, 23756, 5687, 136072, 62763, 46079, 134195, 141060, 21583, 144171, 46287,
    33897, 13824, 314, 71921, 200003, 983, 130811, 31080, 25844, 46749, 134956, 207646, 127398,
    49334, 154610, 206494, 60453, 125402, 153771, 124166, 165639, 108864, 85833, 25800, 130716,
    131083, 165798, 130132, 31640, 122790, 30756, 195793, 67424, 67606, 39497, 87176, 131116,
    81509, 46288, 24347, 167833, 149275, 171093, 76713, 19807, 25965, 62411, 1196, 134296, 130998,
    17774, 6987, 150261, 80274, 32809, 39097, 14136, 51197, 54673, 155404, 67913, 6029, 150068,
    155038, 92638, 137169, 149894, 102128, 77242, 166449, 55448, 25905, 145286, 67809, 124725,
    46801, 47327, 98046, 145422, 131401, 20202, 41037, 18100, 7778, 77265, 46991, 191755, 23938,
    7089, 103412, 113828, 20233, 145901, 14157, 15004, 96866, 94826, 180226, 56590, 101517,
    189677, 86202, 80318, 103777, 175758, 121623, 178324, 98085, 145827, 78322, 52638, 171981,
    80002, 195839, 53388, 81309, 20302, 56811, 27147, 105686, 60040, 82535, 2655, 96285, 2680,
    189749, 149904, 57405, 3241, 95828, 127429, 102356, 99161, 15391, 73809, 79523, 171113, 95852,
    155707, 8207, 27526, 24836, 41054, 35352, 20274, 78391, 182985, 73247, 155536, 70990, 119676,
    92862, 32101, 1919, 3073, 66334, 22785, 159020, 22851, 90597, 73327, 56820, 186705, 14811,
    162264, 157506, 131746, 115836, 26780, 166082, 101598, 24016, 8637, 169065, 2840, 47945,
    41349, 93117, 115914, 69044, 87710, 155653, 51934, 51944, 140434, 155667, 15917, 41991, 48014,
    97795, 73831, 19032, 98901, 97829, 149605, 63773, 134541, 104709, 131642, 51510, 36302, 79041,
    8961, 42070, 49854, 15208, 137589, 112197, 82085, 8457, 24613, 168556, 115789, 27160, 148711,
    149546, 165421, 95796, 77401, 73742, 119919, 163012, 126088, 71728, 135093, 41387, 40815,
    144526, 18294, 105961, 26929, 155692, 130272, 98434, 90833, 68117, 15967, 143818, 47138,
    20447, 161597, 168337, 24053, 71074, 2322, 203715, 109401, 216817, 194154, 145466, 202296,
    215301, 150955, 159294, 216678, 97070, 174140, 217698, 131907, 193470, 106110, 82690, 157582,
    82734, 96453, 170602, 174153, 60208, 69535, 69566, 169211, 168864, 27553, 27568, 112317,
    145571, 194346, 169217, 151061, 3335, 208514, 3403, 42502, 106225, 204897, 177407, 220811,
    110924, 186417, 120217, 130443, 136629, 166777, 156054, 217989, 177474, 157679, 190633,
    217746, 123170, 194406, 211881, 88206, 120283, 21887, 128639, 83023, 194432, 204927, 27889,
    102718, 43145, 116432, 10286, 192536, 83097, 3830, 192552, 173634, 10397, 201461, 99706,
    10469, 128984, 207514, 138601, 44265, 44316, 83805, 130097, 160555, 83866, 85811, 170006,
    147002, 179829, 194195, 160618, 107479, 37628, 175170, 160641, 107592, 185574, 129076, 164017,
    182436, 16542, 120542, 149805, 218864, 174271, 5219, 187170, 148261, 148878, 205658, 170087,
    172925, 44854, 173756, 221070, 139997, 18589, 147398, 37923, 124388, 133626, 144018, 117538,
    130241, 192860, 216042, 29178, 58993, 29204, 221086, 12494, 65006, 70192, 210302, 84379,
    183266, 199762, 167552, 84431, 167598, 206878, 60834, 202118, 125234, 152549, 143304, 144694,
    213704, 216776, 185771, 179440, 157096, 143435, 160965, 76093, 84652, 31446, 196406, 210937,
    170451, 173343, 181554, 23361, 89776, 173940, 211569, 220580, 157244, 139857, 170948, 203674,
    164545, 188048, 178091, 117862, 215128]
private theorem eq22c0 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [113604, 183718, 168243, 175387, 49027, 199586, 84793, 129807, 71800, 175480, 124111, 200702,
    124595, 173449, 139144, 59370, 164611, 117946, 191725, 149363, 220938, 68473, 210909, 202661,
    223265, 214703, 108703, 182896, 104546, 212905, 175435, 78825, 219750, 171031, 45888, 184417,
    215444, 203304, 38656, 203388, 182964, 17064]
private theorem eq22c450 : m22c0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [41, 50274, 38735, 13546, 30717, 17112, 22556, 126845, 52503, 13691, 61024, 88, 136949, 72188,
    5791, 46143, 209, 46259, 18728, 141531, 157467, 110619, 13711, 38817, 183774, 326, 25172,
    130783, 17497, 56011, 355, 76650, 141138, 81882, 17518, 53200, 118991, 60506, 6999, 71517,
    30830, 39203, 6578, 165142, 24237, 86126, 17378, 196787, 55853, 134184, 87162, 72315, 108887,
    196635, 26000, 51108, 94693, 1148, 6720, 17347, 95227, 150189, 39048, 34530, 31723, 158169,
    71819, 24177, 31847, 120871, 78120, 56029, 51018, 22032, 35031, 34030, 90537, 87015, 55800,
    944, 62417, 31933, 34752, 67674, 5972, 130822, 134318, 191056, 155488, 165348, 105431, 90486,
    56462, 14751, 19092, 115299, 137117, 15131, 63217, 70801, 80047, 64103, 2878, 96372, 15358,
    137414, 34639, 49369, 39020, 23575, 70849, 94733, 1608, 174795, 173541, 27361, 26430, 178174,
    72550, 149977, 193275, 9498, 26685, 7488, 67049, 113952, 98239, 146057, 63475, 67287, 20395,
    17919, 126153, 26879, 919, 81815, 46542, 39106, 34566, 38956, 34579, 147821, 15504, 7522,
    105256, 167863, 63252, 125376, 122653, 56369, 134761, 81962, 217055, 137467, 9031, 109020,
    9069, 63431, 181371, 137474, 41183, 25336, 187430, 154572, 9202, 68971, 15278, 140359, 82551,
    8025, 15303, 41312, 121270, 111270, 78022, 150819, 41929, 66492, 78934, 20908, 173607, 69031,
    9393, 112109, 20431, 98475, 73622, 144208, 118140, 165849, 216339, 199124, 132129, 42557,
    195920, 175621, 69901, 94979, 145513, 142361, 196029, 107365, 149033, 75202, 176777, 147066,
    75395, 180050, 37864, 184820, 149341, 111355, 105063, 12110, 189564, 75724, 48920, 193868,
    70213, 120566, 197006, 113434, 115186, 187999, 59150, 122142, 203270, 12776, 183705, 183202,
    108371, 120724, 133965, 65672, 23406, 208690, 124456, 162850, 153092, 216291, 170964]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [52, 13555, 33676, 61119, 25507, 71897, 138, 187366, 29785, 5965, 134738, 59615, 50894, 33914,
    113847, 65998, 5792, 17436, 68508, 77925, 134344, 168987, 111542, 61152, 25598, 134284, 29866,
    61205, 191279, 68644, 81497, 92728, 153731, 51174, 6048, 38919, 131048, 31299, 125019, 153873,
    67028, 31382, 187453, 22834, 51729, 154631, 105213, 66095, 52551, 188877, 14107, 56535, 47185,
    39909, 92644, 131138, 190613, 79322, 72407, 101774, 136154, 40644, 18146, 56299, 59771,
    150568, 67950, 114192, 153821, 20791, 32796, 197925, 144500, 162188, 51955, 60143, 178602,
    128597, 210986, 62300, 37669, 78618, 154468, 220541, 48960, 133737, 111075, 201274, 65656,
    68437, 211631]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [52, 153175, 155351, 22429, 134253, 138, 17698, 18754, 50826, 33914, 25507, 5965, 167896, 65998,
    134738, 29785, 113847, 6410, 76583, 168987, 111542, 5599, 153731, 14444, 40316, 153159, 61154,
    50314, 25598, 29866, 61205, 153256, 191279, 14107, 46603, 163128, 92730, 342, 50894, 61055,
    67770, 19753, 52551, 136443, 25977, 6612, 31382, 128418, 22834, 135590, 120979, 154631, 5792,
    1075, 5860, 207113, 101231, 188877, 56535, 115613, 114045, 68865, 47303, 195455, 63187,
    129943, 7457, 30959, 178475, 153890, 153916, 59771, 41071, 150568, 68004, 9229, 32796, 71756,
    18210, 69014, 57288, 171525, 69628, 112334, 196489, 62300, 78616, 133735, 201274, 200491,
    65656, 211631, 89988]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [21, 18685, 52, 5505, 17130, 153175, 22429, 158130, 71897, 60445, 50826, 18754, 134738, 71977,
    29785, 5965, 6410, 5652, 76583, 19753, 25598, 66095, 14444, 40316, 163128, 153159, 32482, 378,
    61055, 6612, 14560, 68865, 190613, 128418, 135590, 73471, 49662, 19928, 5860, 153256, 136443,
    49751, 101554, 114045, 47303, 86210, 1551, 129943, 153916, 59771, 147980, 186686, 18210,
    131509, 73592, 171525, 196489, 10412, 78616, 85724, 38571, 62374]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [21, 18685, 17130, 33676, 61119, 71897, 187366, 76524, 5965, 77925, 61152, 25598, 63098, 840,
    378, 17436, 50314, 113847, 40316, 134284, 61205, 55892, 25977, 31299, 190515, 63325, 128418,
    51729, 36105, 92730, 154631, 96550, 207113, 52551, 56535, 49751, 114045, 131138, 47303,
    190613, 79322, 86210, 153873, 178541, 128460, 67028, 40644, 187453, 122909, 153916, 59771,
    27107, 112246, 147980, 9229, 162613, 129959, 85061, 144506, 131509, 145941, 109134, 51955,
    210547, 10118, 128597, 196489, 155176, 78618, 111075, 201274, 193931, 124156]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [41, 50274, 5505, 52, 158130, 30717, 5527, 17112, 22429, 60445, 153159, 134738, 126845, 88,
    153183, 92138, 18754, 101210, 72188, 209, 46143, 50826, 18728, 183766, 25172, 29785, 141136,
    130783, 6410, 19753, 6588, 17518, 17698, 32482, 39048, 24237, 19657, 76648, 326, 5965, 101231,
    6612, 342, 55723, 136443, 134253, 49662, 17378, 22032, 30830, 86133, 568, 39203, 125626,
    65998, 61055, 53200, 158169, 130913, 81793, 185997, 110619, 26000, 24177, 17347, 71977, 95227,
    150091, 25598, 51018, 19928, 5860, 153256, 18026, 71819, 190613, 19092, 13956, 34752, 39020,
    35031, 72214, 76583, 25977, 19678, 134318, 21591, 14444, 149516, 165348, 57006, 40982, 128418,
    73161, 163128, 196826, 96374, 73471, 120979, 134235, 31917, 944, 34566, 1075, 23575, 39147,
    130822, 31847, 2349, 105256, 14560, 7541, 155488, 173541, 122653, 56369, 90486, 1551, 26430,
    134761, 129943, 15131, 67051, 98239, 9529, 146057, 60743, 27107, 63475, 22834, 86774, 17919,
    111270, 135590, 158305, 173607, 8191, 34639, 39106, 96937, 147821, 15504, 34030, 174795,
    114045, 92644, 125376, 68865, 47303, 53431, 114089, 193275, 188889, 137117, 153916, 113952,
    217055, 9516, 148039, 9031, 109020, 69162, 115936, 135156, 23060, 2002, 112276, 68971, 9229,
    186686, 18210, 2101, 121270, 94811, 78022, 30316, 69014, 20908, 90987, 73592, 51243, 112109,
    162300, 57288, 171525, 35711, 146181, 64479, 212426, 186565, 145181, 93285, 112409, 216339,
    199124, 64653, 128557, 146389, 142332, 196489, 210623, 196029, 156582, 91088, 176777, 89324,
    189564, 138900, 133744, 120566, 217689, 147566, 38403, 214677, 124416, 195092, 121196, 143556,
    124456, 62374, 216960]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [136949, 138, 38735, 5791, 31728, 14061, 141531, 72013, 25507, 5599, 196635, 29866, 196787,
    30167, 150189, 62417, 5972, 191279, 14107, 165142, 61887, 70849, 61396, 103521, 115299, 63187,
    7488, 140359, 96570, 64103, 20395, 15358, 56029, 46542, 87162, 5809, 67674, 72315, 108984,
    81962, 40316, 59771, 59939, 137467, 41071, 40713, 47844, 181371, 68004, 25336, 36063, 10125,
    37864, 149341, 86661, 203270, 89988]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [25399, 21, 49169, 5652, 38735, 79098, 31728, 25507, 31677, 167701, 196635, 140072, 33417,
    29864, 14107, 72013, 54580, 136973, 134258, 72276, 61396, 103521, 66121, 30167, 141928, 56029,
    46542, 17405, 5972, 70849, 115293, 110637, 40555, 81962, 103974, 40316, 188274, 59771, 150861,
    8748, 51882, 52869, 42517, 64571, 71124, 178572]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [21, 18685, 121219, 79098, 30734, 13784, 5652, 31728, 81178, 49468, 180221, 167701, 72013,
    129909, 95451, 17405, 19619, 136973, 61396, 145777, 101554, 40555, 188274, 68004, 150861,
    14489, 47166, 29864, 110637, 122237, 70801, 141928, 51882, 52869, 87761, 42517, 64571, 10125,
    64809, 93437, 221410, 149341, 84907, 38678]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [21, 18685, 38735, 30734, 5652, 180221, 167701, 148951, 196635, 378, 5972, 145766, 81882, 70849,
    177298, 103521, 101554, 40555, 70801, 188274, 140359, 96570, 17130, 56029, 97544, 115293,
    63252, 162946, 81962, 23015, 36063, 15278, 82551, 15358, 141928, 42517, 178572, 37864, 149341,
    182798, 212304]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [43, 21, 18685, 5505, 52, 158130, 22429, 17130, 5644, 134738, 153183, 33834, 5652, 88, 187350,
    153159, 30734, 60445, 209, 46143, 13784, 62769, 134235, 71977, 326, 141136, 32482, 25463,
    22457, 55892, 148951, 6612, 14444, 165618, 129909, 46629, 125626, 50826, 61055, 30830, 6410,
    134258, 378, 134184, 76583, 14417, 61363, 81793, 17347, 5965, 18026, 76648, 23575, 92485,
    14227, 49662, 1168, 38886, 5860, 207113, 22032, 35031, 67773, 72214, 57006, 93086, 47166,
    111515, 34752, 1275, 49369, 153256, 1306, 39147, 2349, 177298, 22692, 14560, 14580, 63252,
    7541, 101554, 114045, 165348, 125376, 68865, 190613, 104769, 86210, 26398, 34988, 217041,
    163128, 115936, 101833, 31104, 73592, 193431, 115319, 60124, 31917, 39106, 944, 76858, 34451,
    13982, 13956, 30113, 15504, 29947, 110637, 155488, 47303, 2476, 40555, 163062, 150467, 1551,
    136168, 15131, 128418, 153900, 67049, 153916, 98239, 188274, 69162, 127740, 27107, 135156,
    135722, 174877, 23060, 41215, 2002, 183485, 9229, 20366, 186686, 18210, 2101, 94811, 2181,
    41939, 26848, 96374, 158305, 141928, 52869, 174105, 23118, 51533, 47678, 35709, 168952, 24142,
    212426, 213436, 42517, 216339, 124996, 64653, 189877, 128101, 209761, 64809, 196489, 210623,
    88372, 33335, 217296, 23146, 186024, 221410, 122468, 89211, 176777, 78616, 138736, 215704,
    84090, 121453, 96604, 149341, 89324, 152288, 189564, 86977, 45065, 68338, 21463, 143323,
    179149, 200111, 38402, 152677, 166282, 174777, 162434, 157145, 215936, 38511, 124416, 76289,
    84907, 62374, 45933, 212304]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [18754, 92138, 29785, 18728, 130783, 71897, 126845, 33961, 183774, 101231, 6578, 19657, 145766,
    136443, 158169, 26000, 110619, 72188, 25598, 5834, 39016, 167843, 134318, 24177, 31847,
    122653, 19092, 15662, 70801, 147980, 17378, 97544, 39048, 19928, 34501, 147821, 130913,
    174795, 20109, 70844, 173541, 53431, 60743, 3097, 110661, 68971, 15278, 30316, 15358, 42239,
    57288, 171525, 64479, 132031, 186565, 112409, 197495, 182798, 209407, 147566, 214677, 183202]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [17112, 79098, 22555, 18754, 81178, 5527, 92138, 29785, 126845, 33961, 183766, 18728, 130783,
    180221, 49468, 46246, 72013, 101231, 6578, 95451, 19619, 568, 136443, 181605, 19657, 158169,
    26000, 110619, 25598, 46732, 5834, 47704, 39016, 136973, 130913, 24177, 145777, 68798, 15662,
    150861, 72188, 14489, 150091, 19928, 154536, 39829, 134318, 31847, 174795, 122653, 53431,
    122237, 70801, 110661, 68971, 15278, 196826, 30316, 49962, 26987, 57288, 64479, 186565, 99363,
    146389, 156097, 197495, 148647, 138960, 210312, 214677]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [17112, 79098, 19524, 22555, 18754, 81178, 5527, 71897, 29785, 31674, 130783, 62851, 49468,
    22800, 46246, 101231, 6578, 568, 136443, 95451, 34360, 46732, 5834, 47704, 196792, 136973,
    101349, 181605, 130913, 15549, 145777, 68798, 15662, 147980, 14489, 150091, 55975, 19619,
    50936, 6088, 136561, 34030, 39829, 174795, 103535, 70844, 173541, 80774, 113952, 135681,
    110661, 15278, 82544, 21666, 158220, 189729, 196826, 109338, 15358, 82488, 49962, 26987,
    57288, 55152, 204451, 95136, 12874, 119038]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [19366, 19524, 46246, 92139, 33948, 31674, 130783, 62851, 49216, 183774, 71897, 33961, 94711,
    126845, 136561, 6578, 95451, 70801, 34360, 50936, 145766, 101349, 31847, 145777, 147980,
    141866, 14489, 97544, 21969, 50417, 34030, 167843, 154669, 70844, 173541, 162946, 90487,
    53431, 56462, 80774, 135681, 154564, 189729, 109338, 15358, 49962, 203061, 16063, 197495,
    201082, 105063, 182798, 122142, 108181, 210312, 183202, 25125]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [21, 18685, 5505, 22429, 17130, 17318, 5644, 92139, 5652, 126845, 30734, 187350, 52503, 49216,
    209, 46143, 18728, 62769, 33961, 71897, 50826, 378, 183774, 25554, 130783, 326, 17497, 6147,
    55892, 148951, 60506, 168464, 67799, 22457, 171922, 18063, 115488, 55876, 23818, 6100, 14004,
    6999, 13711, 76583, 80713, 31299, 50314, 145766, 34360, 39048, 22032, 120871, 6720, 122637,
    66095, 162251, 78120, 46542, 17378, 97544, 34451, 207113, 50959, 50528, 94711, 90486, 56448,
    7130, 70801, 49662, 38886, 46493, 13956, 38956, 49369, 39016, 167843, 24177, 162946, 40982,
    140734, 136168, 128418, 15160, 72672, 96570, 131822, 919, 1016, 21969, 13982, 840, 38988,
    177298, 91643, 20109, 14580, 181353, 111684, 122243, 173541, 53431, 2476, 40555, 140380,
    86210, 178160, 72550, 82039, 46967, 18130, 30005, 67049, 153916, 98239, 114161, 27107, 147980,
    35995, 188115, 8025, 109113, 18210, 15358, 122300, 73535, 19008, 171186, 137381, 126201,
    90713, 69072, 137242, 54362, 188914, 62054, 7541, 101554, 114045, 63292, 47303, 79339, 128460,
    188889, 7808, 32937, 217055, 60743, 23060, 154572, 15278, 140359, 162613, 36210, 125103,
    51799, 140821, 129959, 15303, 2101, 111270, 131509, 96374, 150865, 192420, 179508, 98329,
    57184, 98860, 158061, 56934, 15449, 64312, 150685, 90689, 57235, 42239, 23118, 169092, 144208,
    82839, 132129, 203061, 175621, 69901, 42753, 222720, 128597, 169288, 181687, 196489, 16063,
    120309, 189982, 115333, 213865, 183947, 104116, 112441, 183988, 90425, 197495, 201082, 78616,
    37864, 84090, 165037, 184820, 134671, 149341, 111355, 205333, 85724, 218940, 107801, 18520,
    129168, 219266, 192833, 113434, 182798, 122142, 143323, 133870, 223184, 12791, 117718, 12911,
    198985, 198745, 214827, 16924, 117904, 214253, 213187, 79945, 62374, 108792, 45923, 25125,
    124156]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [41, 38735, 30717, 22556, 110619, 49640, 61024, 88, 38787, 141138, 19755, 118991, 355, 5791,
    196635, 1148, 17112, 76650, 81664, 150189, 87162, 96550, 5972, 49691, 51122, 95227, 944,
    196802, 72215, 6578, 26000, 70849, 25172, 76524, 56029, 51018, 31933, 34752, 22640, 30830,
    61885, 31847, 190515, 19092, 40644, 69031, 134184, 55800, 34566, 62417, 147821, 153248, 23575,
    35031, 34030, 71819, 22692, 114689, 125376, 57006, 131138, 87097, 26430, 149977, 9498, 81962,
    187453, 26685, 63475, 27422, 25338, 140119, 9202, 9229, 64103, 196826, 144506, 109134, 9393,
    112109, 165849, 199124, 94979, 221642, 176777, 147066, 75395, 138736, 180050, 105063, 189564,
    138900, 220290, 187999, 113541, 79861, 183202, 153092]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [41, 38735, 30717, 19366, 72188, 110619, 60445, 18754, 88, 33834, 32482, 13784, 141136, 71977,
    158130, 134738, 355, 5791, 30830, 6410, 196635, 14417, 1148, 14444, 17112, 76650, 61055,
    96550, 6578, 6612, 38863, 5972, 72214, 26000, 81793, 70849, 134184, 51018, 5860, 34752,
    155488, 57006, 190613, 113952, 25172, 95227, 55800, 81815, 1168, 34566, 147821, 30113, 153256,
    1306, 23575, 35031, 39147, 71819, 31847, 22692, 165348, 125376, 1813, 1551, 26430, 149977,
    193275, 81962, 63061, 163128, 81326, 82551, 67287, 69031, 73592, 112109, 52869, 73622, 35709,
    179404, 216339, 199124, 94979, 89211, 75395, 138736, 215704, 96604, 81060, 182585, 183202,
    76314, 153092]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [43, 23796, 19366, 19524, 46246, 72188, 134738, 60445, 88, 32482, 13784, 33832, 141136, 129909,
    19615, 71977, 81664, 62851, 61055, 6410, 33948, 134235, 17525, 125626, 76648, 30830, 51107,
    14417, 158130, 134184, 1168, 96550, 50936, 6578, 6612, 31674, 1275, 49691, 81793, 57006,
    190613, 135681, 141866, 109338, 54990, 25172, 111515, 34752, 196802, 30113, 153256, 1306,
    23575, 39147, 18026, 114689, 98985, 81962, 3057, 163128, 115936, 27422, 135156, 53584, 73592,
    52869, 60124, 35709, 212426, 64722, 23146, 221410, 89211, 222591, 138736, 215704, 121453,
    105063, 181105, 162434, 194168, 84907, 195144]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [49206, 23796, 5552, 76475, 19366, 49640, 33832, 158130, 271, 46207, 81664, 62851, 25172, 17525,
    33948, 51174, 141184, 23729, 19615, 134235, 46421, 14268, 196802, 97712, 355, 1168, 50417,
    1275, 72215, 49691, 196635, 61885, 177231, 76524, 56029, 6079, 134788, 96550, 153256, 147789,
    1306, 158034, 14417, 40250, 141866, 109338, 120026, 21936, 5809, 153203, 147821, 6088, 39147,
    34030, 53234, 114689, 87097, 18919, 178541, 40644, 81962, 32500, 41753, 2546, 27422, 68919,
    25338, 99037, 158419, 186650, 53584, 90677, 47970, 155831, 127447, 98427, 134802, 73102,
    151025, 186565, 211175, 64722, 213850, 215578, 91847, 95942, 208533, 43195, 89211, 147066,
    123850, 212484, 58866, 181109, 5376, 200111, 79861, 162434, 25391, 76318]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [23493, 49187, 18685, 22429, 19366, 17130, 19524, 49216, 5644, 178, 55642, 92139, 33696, 130735,
    46246, 14061, 76648, 5757, 187350, 33948, 33832, 144163, 62769, 68498, 134235, 382, 62851,
    71897, 342, 49662, 14136, 1168, 66077, 1254, 49672, 13982, 207113, 76745, 38988, 56190,
    136561, 6452, 53234, 167833, 62569, 14417, 129909, 17628, 148974, 80713, 87209, 19807, 24347,
    50417, 22032, 71517, 54592, 6168, 149947, 14270, 183410, 158703, 134284, 34451, 1275, 55892,
    166366, 111424, 68639, 51107, 17772, 168493, 61233, 18063, 6100, 24281, 195793, 95254, 186151,
    94711, 108864, 153771, 91569, 22671, 76858, 51197, 153201, 111515, 25905, 55876, 94656, 5809,
    1306, 162889, 125406, 38886, 49691, 153256, 13958, 50959, 96866, 62054, 71714, 61789, 79339,
    18919, 56625, 35151, 40200, 86210, 140734, 20188, 46967, 15100, 72644, 32937, 67051, 177298,
    105817, 91643, 1359, 7541, 87097, 40555, 140380, 131401, 77005, 136168, 34988, 217055, 47303,
    7788, 188889, 191755, 191286, 15150, 35369, 137467, 35909, 150541, 129592, 91664, 135156,
    22799, 129859, 22851, 173574, 42142, 166082, 178493, 126088, 51810, 115725, 41456, 98860,
    98427, 26929, 69072, 51955, 183802, 72870, 15220, 36394, 131827, 182985, 73247, 161177,
    115926, 158412, 2546, 147980, 2567, 66334, 135681, 140790, 143781, 174877, 90597, 154572,
    2002, 144749, 3136, 42155, 174833, 79462, 115705, 140821, 186686, 188302, 190701, 109338,
    15358, 53584, 40795, 90677, 60089, 47614, 85189, 105770, 64312, 30384, 63783, 155699, 153352,
    183817, 81526, 52869, 49962, 120026, 159422, 68155, 95859, 90082, 114153, 63886, 120955,
    122919, 78391, 109239, 66235, 119869, 66374, 68955, 188115, 112266, 162262, 121891, 2680,
    119958, 82291, 2181, 135194, 127429, 47970, 171113, 15917, 150657, 73831, 122318, 139427,
    79555, 87074, 36287, 20447, 41600, 24049, 203849, 215627, 220788, 93191, 96453, 60179, 206219,
    174153, 181773, 64444, 60208, 106155, 180355, 169211, 212424, 223168, 157640, 96468, 57633,
    91794, 142167, 137789, 124996, 119253, 203061, 189892, 51999, 132154, 177474, 10013, 214735,
    132218, 91833, 169279, 106302, 128597, 213850, 69950, 169288, 137999, 169322, 124328, 215578,
    64809, 16063, 132278, 173908, 217727, 207866, 189982, 10165, 165868, 99517, 10199, 151271,
    106433, 123203, 48267, 191151, 57837, 10303, 48327, 204894, 195992, 217296, 171774, 10447,
    22536, 218920, 207512, 37277, 172690, 107365, 216328, 144631, 156632, 83819, 163927, 90425,
    221410, 170006, 201082, 183163, 197526, 83933, 4966, 37635, 212088, 121924, 164017, 190240,
    121597, 5135, 185592, 78616, 100284, 152260, 218856, 191052, 180685, 149341, 148878, 44780,
    218940, 152313, 123850, 218069, 177900, 219266, 181105, 117538, 199415, 182665, 174289,
    187098, 75859, 170990, 144309, 80158, 197048, 183266, 126701, 198086, 206565, 70282, 182798,
    179149, 192910, 218966, 38402, 173324, 135577, 122087, 66915, 52353, 160965, 84652, 162434,
    157145, 38520, 129847, 124416, 103176, 220936, 45783, 71355, 198519, 182896, 108718, 62501,
    122621, 168322, 220232, 59496, 171029, 45923, 84948, 207434, 124152]
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, -2, -1) (1, 0, 1) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [21, 5552, 158130, 13784, 78099, 126845, 25172, 5652, 31464, 183774, 23756, 33961, 76524, 31674,
    30734, 81664, 21936, 23731, 19615, 13824, 148951, 150261, 168464, 271, 148457, 29884, 6999,
    67799, 196802, 39621, 103753, 85022, 46207, 51174, 131116, 17525, 22457, 127398, 49381, 14004,
    101522, 66095, 165639, 162251, 23997, 68684, 61885, 122637, 97544, 6021, 39147, 144144, 25680,
    103707, 14157, 150048, 131083, 17497, 119727, 173541, 98046, 78322, 50826, 21969, 840, 147789,
    14168, 6088, 76619, 55867, 94826, 56448, 91629, 121623, 30180, 85656, 171981, 166449, 67258,
    54428, 134296, 67809, 145844, 14580, 124725, 180226, 67834, 162946, 53431, 47313, 102128,
    178160, 76726, 35995, 68919, 149546, 149561, 135731, 137519, 54796, 148760, 109113, 90668,
    35570, 54990, 51934, 15391, 128174, 98901, 102480, 32237, 158501, 101554, 145881, 72550,
    178541, 40250, 29983, 18130, 32500, 145901, 56811, 41753, 112042, 35968, 27422, 141866,
    135883, 82535, 23060, 165421, 155786, 119919, 137314, 8025, 158419, 30034, 86774, 169065,
    145953, 41349, 98303, 150865, 192420, 141928, 73809, 19008, 26904, 47570, 131822, 64249,
    50611, 8833, 127447, 193431, 15469, 120145, 18329, 187462, 53059, 23118, 8193, 71074, 77159,
    24142, 132055, 209757, 9865, 88051, 42642, 64722, 142287, 219691, 219008, 217391, 115333,
    183947, 222132, 178688, 209203, 152130, 205173, 177761, 107477, 140295, 89211, 129076, 215704,
    133302, 84090, 121452, 212480, 113123, 58866, 138814, 5376, 92171, 206878, 143323, 129312,
    113523, 65297, 182827, 12729, 200111, 213704, 65357, 66894, 29327, 200436, 113604, 168243,
    214827, 16924, 152917, 202661, 212369, 168784, 219300, 124124, 223265, 195144, 38656, 188105,
    59507]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [45991, 5505, 61024, 31509, 49640, 134195, 130783, 46079, 171093, 54188, 46143, 139286, 21583,
    31758, 77910, 136949, 61071, 32809, 101349, 124166, 50528, 25965, 62763, 145733, 17378, 936,
    6079, 46493, 72215, 115488, 49334, 31640, 111684, 15160, 19032, 48056, 19949, 14958, 96550,
    30113, 196627, 158034, 188914, 40542, 149894, 70801, 60743, 25338, 47527, 102356, 134802,
    104751, 151025, 82991, 95942, 112441, 102718, 186991, 184820, 107801, 139888]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [5505, 49204, 49239, 5770, 134203, 54188, 314, 130783, 61055, 141136, 94623, 46143, 46079,
    139286, 77910, 153167, 134738, 21583, 139298, 5687, 59570, 141667, 101349, 124166, 32482,
    32809, 50528, 70732, 67606, 111684, 62763, 326, 14489, 46493, 30113, 23575, 72214, 115488,
    49332, 31640, 101265, 85833, 67424, 149286, 51122, 57022, 80318, 110652, 70801, 96570, 101833,
    42070, 136072, 6079, 96937, 49369, 154610, 154669, 145777, 188914, 137155, 165348, 149894,
    153900, 153916, 103412, 27107, 163128, 115936, 23011, 85136, 8054, 27225, 106013, 189729,
    158305, 102356, 171129, 27294, 115729, 73592, 27358, 35709, 8229, 9815, 71143, 136246, 112441,
    102718, 138736, 187018, 184820, 107801, 108181, 194168]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [54002, 5505, 23723, 21912, 61024, 19393, 136480, 50807, 54188, 46113, 38787, 5770, 173983,
    21583, 141667, 5687, 134738, 134203, 19545, 61071, 141136, 49369, 23575, 85979, 154610,
    171679, 50528, 62763, 141651, 32811, 70732, 30113, 72214, 49332, 80774, 70815, 24489, 145733,
    55975, 56068, 21722, 63308, 72844, 98239, 112027, 115936, 61491, 8550, 141257, 68972, 27225,
    131494, 158305, 85893, 69337, 115737, 73592, 104751, 155745, 35709, 9815, 69691, 82841,
    198693, 110715, 146371, 167731, 108181, 124040, 185771, 139888]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [54002, 45991, 50296, 61024, 49640, 23723, 46113, 136480, 54188, 38787, 141667, 31758, 61071,
    141136, 34530, 39471, 141651, 32811, 24523, 51021, 936, 6079, 26081, 85979, 171677, 196627,
    56068, 111684, 122909, 62763, 145733, 46493, 14958, 30113, 115488, 95300, 145777, 188914,
    87336, 15027, 40066, 174066, 63308, 70801, 95747, 140111, 141257, 199817, 17888, 124639,
    158307, 20955, 137372, 115737, 8898, 104751, 184648, 151025, 9815, 69691, 82841, 191458,
    24094, 108181, 126733]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [21, 136480, 5505, 19393, 158130, 13784, 31464, 97320, 78099, 5652, 49247, 5770, 134203, 59570,
    77910, 23756, 134738, 21583, 30734, 54188, 71977, 21936, 5687, 139286, 13824, 148951, 141136,
    31674, 165618, 141667, 207646, 149275, 32811, 47704, 22457, 165639, 124166, 6612, 101477,
    168464, 70732, 30113, 49332, 46629, 6987, 81793, 85022, 173983, 14489, 46288, 55975, 49369,
    101349, 68684, 95451, 50528, 131106, 62763, 14157, 25844, 15518, 23575, 39147, 85833, 122637,
    98046, 137169, 102128, 50826, 50936, 154610, 174795, 145777, 68798, 57022, 90487, 54870,
    80774, 103412, 70815, 98239, 24489, 193431, 90833, 63101, 96937, 72214, 110637, 94826, 180226,
    173541, 2476, 98085, 119767, 15636, 149894, 148657, 72672, 72844, 23060, 189749, 102267,
    101833, 27225, 17888, 87710, 51934, 19008, 128174, 57184, 131822, 115729, 73592, 82488, 60124,
    73079, 8193, 47166, 39089, 35031, 6088, 145844, 14580, 137155, 101554, 165348, 47313, 40283,
    153900, 171981, 153916, 27107, 163128, 115936, 23011, 135883, 82535, 81326, 119919, 85136,
    41862, 8025, 35570, 155814, 131494, 41349, 98303, 158766, 77445, 192420, 158305, 141928,
    49900, 102356, 15391, 47570, 48033, 171129, 15449, 27294, 15928, 130272, 102480, 110500,
    149607, 15469, 47138, 187462, 23118, 155745, 20472, 27358, 181662, 77159, 35709, 159800,
    99215, 193317, 128101, 42634, 198693, 110715, 190774, 189914, 204451, 167731, 16084, 222132,
    33335, 122468, 133165, 89211, 129076, 16506, 138736, 187018, 24959, 58800, 179065, 125591,
    38012, 184280, 200071, 68338, 12690, 143323, 108181, 200111, 185771, 204068, 152677, 166282,
    143435, 76102, 214827, 221350, 212884, 62363, 199649, 38656]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [49204, 94623, 46143, 153183, 33961, 183774, 126845, 46079, 314, 31640, 22560, 81509, 6410,
    115488, 139298, 150261, 326, 61055, 196802, 14004, 110652, 6029, 67606, 154669, 53431, 78322,
    145881, 7089, 141866, 57405, 136072, 17525, 134296, 135671, 40443, 56448, 80318, 72486,
    166449, 3073, 165421, 20366, 86774, 82590, 137561, 174105, 27526, 217391, 102718, 197495,
    195144, 184417, 25125]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [49204, 94623, 5527, 17112, 52, 153183, 46079, 79098, 72015, 314, 136072, 22560, 46732, 31640,
    60860, 326, 6410, 125626, 81509, 17347, 25596, 136973, 139298, 150261, 110652, 113952, 55701,
    61055, 134296, 5860, 6021, 6635, 80229, 190613, 7089, 141860, 101598, 21666, 19545, 6260,
    136443, 39829, 40443, 125376, 163062, 53260, 166449, 3073, 165417, 183485, 158220, 174105,
    27526, 190631, 102718, 214147, 25131]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [134133, 94623, 17076, 5527, 121245, 110618, 46113, 72015, 97297, 153183, 31509, 81509, 60860,
    22560, 25596, 6410, 115488, 168426, 171679, 79098, 173525, 85979, 60600, 91335, 7438, 21912,
    19545, 150056, 77885, 136973, 25948, 76619, 19896, 139921, 113952, 141860, 40886, 76665,
    81185, 5860, 6260, 6635, 80229, 40443, 56988, 125376, 63211, 165417, 21666, 176129, 137537,
    137561, 36224, 27526, 9865, 190631, 183892, 105068, 191240, 214155, 198467, 153655, 201138,
    214844, 65740, 210909, 171511, 113698, 25131, 108825]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [54002, 17076, 50807, 46113, 72015, 183774, 21912, 150261, 46207, 148457, 19545, 150056, 6021,
    77885, 173525, 21999, 85979, 168426, 171679, 141651, 134296, 144144, 166449, 76665, 21969,
    840, 147789, 103753, 56988, 119597, 141866, 165421, 68972, 175568, 54796, 69337, 9865, 190631,
    146371, 142287, 183892, 112426, 102764, 127668, 139034, 70407, 113604, 201138, 65740, 168784,
    195144]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [5489]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 20 m54 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [5489]
private theorem eq55 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, -4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [21, 45991, 5552, 126845, 30734, 19524, 38736, 38754, 110152, 134168, 21936, 271, 33948, 25172,
    61024, 38787, 61071, 77925, 76524, 62851, 5644, 33832, 23729, 76484, 71387, 22728, 149426,
    32698, 14012, 22601, 101436, 61241, 85014, 103716, 31758, 144144, 150156, 127398, 113783,
    97360, 49348, 46363, 22014, 65967, 67418, 165142, 15549, 207113, 85979, 936, 17525, 92367,
    153256, 66095, 17475, 56082, 1020, 196802, 14268, 6692, 86504, 772, 53296, 94709, 61885,
    171086, 61316, 34530, 14168, 6088, 72215, 17628, 51005, 135960, 134284, 76745, 76619, 130865,
    59617, 31919, 6079, 153203, 46493, 67917, 150056, 153597, 196627, 56068, 101522, 14958, 39151,
    49265, 51174, 31780, 147789, 25892, 136561, 67834, 111569, 122825, 110217, 129552, 8302,
    141814, 72392, 40974, 149014, 163063, 108996, 194023, 153862, 140734, 78966, 97778, 53449,
    183749, 63308, 72644, 68836, 7130, 141544, 177231, 70801, 127786, 140124, 9314, 41349, 66482,
    47964, 54428, 64249, 64316, 87482, 102516, 137575, 111896, 41600, 63117, 124706, 94826, 82029,
    87336, 162769, 7541, 63132, 111684, 53431, 56462, 79339, 40542, 32878, 18919, 150483, 135855,
    40202, 195455, 103394, 178541, 40250, 137092, 124676, 29987, 15100, 122909, 18130, 32500,
    166449, 87799, 41753, 92858, 2556, 35968, 115789, 141866, 9181, 140414, 140111, 77401, 141257,
    77117, 145953, 30325, 8125, 53584, 53615, 41386, 158307, 126114, 131822, 50611, 98411, 55018,
    97810, 163091, 47624, 155692, 55033, 97829, 30388, 134802, 63773, 18329, 22193, 47678, 24049,
    106044, 24836, 24142, 15004, 14580, 2392, 90644, 14655, 154552, 97945, 125911, 80736, 131231,
    150471, 145809, 15636, 81260, 145881, 35231, 15150, 35422, 181363, 121326, 68919, 148713,
    66374, 149561, 77097, 15337, 118242, 20955, 73535, 102332, 64234, 150657, 127447, 73570,
    85189, 122318, 139938, 15449, 131628, 111600, 15469, 32239, 111887, 180261, 35645, 53059,
    8207, 71074, 198026, 125019, 87015, 102308, 51475, 179508, 40876, 145057, 157605, 151013,
    151025, 204230, 158986, 209757, 186565, 145195, 221038, 66672, 136640, 142287, 106326, 64741,
    193557, 219008, 194432, 171257, 207467, 202305, 189982, 217391, 178680, 10165, 115333, 211192,
    48227, 53805, 151269, 27889, 192480, 219036, 210925, 158462, 171536, 112459, 197349, 153410,
    132440, 205261, 48327, 24094, 88372, 112495, 55228, 199310, 53079, 10469, 218920, 203318,
    181461, 43467, 219045, 3921, 74091, 52105, 151564, 185129, 163615, 176893, 83336, 80603,
    217643, 109603, 168413, 168034, 208354, 138480, 220828, 116963, 179701, 217733, 104894, 80432,
    172532, 214622, 169682, 74498, 151778, 202171, 102889, 158122, 28651, 172609, 146940, 178232,
    107247, 217886, 88936, 156513, 142742, 189164, 11455, 214550, 167303, 206803, 122183, 186991,
    152130, 146973, 176368, 160602, 202414, 81021, 4954, 222572, 177098, 191042, 117286, 147130,
    184245, 79733, 184820, 218864, 133384, 134674, 193838, 160746, 205658, 117385, 103002, 211471,
    152315, 214076, 130201, 28976, 100457, 182492, 89376, 29060, 205899, 194930, 201335, 58866,
    195481, 182554, 103088, 85408, 175299, 205928, 75657, 129184, 113136, 37923, 91157, 129224,
    205061, 30597, 199415, 173166, 170976, 144305, 58963, 219918, 65214, 111115, 113486, 160865,
    208630, 191852, 148925, 66827, 133822, 119444, 129313, 168903, 65297, 12778, 65357, 54164,
    181554, 120724, 133980, 210194, 77791, 139857, 223016, 203674, 170497, 157286, 71800, 183297,
    16959, 212369, 108632, 219300]
private theorem eq56c0 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, -2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [124124, 79945, 66985, 104521, 16966, 101090, 181227, 49119, 89937, 38613, 17028, 122621, 38641,
    220232, 153109, 215444, 203308, 118068, 13448, 121529, 139888, 84948, 45976]
private theorem eq56c450 : m56c0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, -2, 1) (1, 0,
  1) c56c450 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, -2, 1) (1, 0, 1)
  (c56c0 ++ c56c450) = m56 := (fastChain eq56c0 eq56c450)
private noncomputable def c57 : List Nat :=
  [32464, 161521, 46038, 5571, 32687, 17130, 59542, 78109, 130512, 61859, 46143, 19511, 49640,
    160, 17318, 141651, 32604, 136422, 86538, 141138, 13711, 32515, 121244, 5791, 378, 33407,
    134216, 94624, 145733, 108851, 188, 49463, 14398, 17229, 355, 72036, 81228, 31283, 67010,
    25618, 25667, 19765, 173981, 120920, 162251, 158034, 731, 31956, 39344, 23620, 718, 122637,
    46079, 131083, 134788, 115488, 97444, 149167, 25800, 61128, 97486, 18850, 34451, 23542, 49674,
    122211, 95216, 55800, 17982, 97557, 96847, 68692, 47699, 96548, 34578, 34473, 62951, 6021,
    49691, 79202, 70863, 81920, 81815, 39043, 134849, 19949, 5996, 14253, 23595, 95267, 40399,
    131316, 150363, 81215, 90077, 124522, 35835, 135338, 98238, 20233, 112042, 9149, 82534, 82287,
    149546, 25336, 219762, 197925, 77126, 96372, 164807, 9341, 144526, 98309, 8748, 115914, 9378,
    155839, 176791, 158061, 30380, 112084, 27310, 150714, 92326, 51024, 944, 34518, 47684, 134407,
    840, 61205, 134951, 94723, 177298, 92638, 155461, 47277, 15032, 159065, 105620, 176732,
    141741, 51579, 97994, 92447, 98634, 87097, 20015, 174413, 144368, 103950, 101569, 148378,
    114818, 101774, 7054, 7788, 120883, 62433, 7877, 35425, 27120, 3073, 35995, 68024, 97016,
    87654, 121333, 3120, 207827, 20774, 154572, 85131, 47507, 90973, 95577, 18229, 8107, 135093,
    157475, 120977, 92762, 118184, 101627, 109134, 105937, 103540, 73488, 87027, 149588, 140434,
    26904, 26915, 60091, 102434, 91698, 130279, 102482, 180299, 205544, 2949, 136207, 2290, 69568,
    146187, 204252, 27640, 159792, 185056, 114340, 172267, 199212, 194521, 186143, 70161, 126617,
    169636, 207009, 85315, 142708, 116978, 43878, 141339, 159165, 109692, 16402, 169832, 219065,
    88905, 194779, 182398, 105083, 100387, 179878, 75484, 94552, 221259, 211014, 167598, 182815,
    143323, 23327, 201261, 194267, 161475, 164500, 16838, 184664, 221987, 152780, 152813, 32413,
    84716, 117818, 118946, 108470, 207381, 13140, 192982, 153538]
private theorem eq57 : m56 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, -4, 3) (1, 0, 1) c57
  = m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [134826, 19373, 38735, 17147, 33676, 31271, 5792, 23796, 54199, 136949, 34724, 71897, 126907,
    31327, 46216, 124671, 52836, 46592, 23957, 124173, 94645, 6048, 6387, 90882, 55923, 1502,
    121840, 56299, 105535, 192431, 20909, 1217, 56029, 17378, 49473, 22640, 54072, 72193, 67722,
    2360, 56193, 85118, 31370, 158735, 40644, 72571, 32942, 109267, 2661, 128476, 80047, 47537,
    69031, 49915, 137381, 47612, 105789, 210485, 205646, 91185, 196222, 211005, 198496]
private theorem eq58 : m57 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, -8, 7) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [23493, 49206, 38735, 33676, 46207, 19559, 71897, 46287, 55892, 161581, 34360, 34724, 24281,
    19615, 5809, 22457, 148457, 103317, 68618, 49220, 136949, 31327, 56029, 49662, 54535, 131043,
    2360, 158735, 121840, 17362, 17378, 130811, 61231, 124222, 140380, 2488, 72550, 40644, 72571,
    56299, 135685, 140790, 20395, 188302, 137381, 118209, 144208, 144045, 92171, 216088, 198496]
private theorem eq59 : m57 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, -8, 5) (1, 0, 1) c59
  = m59 := by decide +kernel
private theorem sp59 : fastSparse 18 20 m59 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat := [5489]
private theorem eq60 : m57 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, -8, 5) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat := [5489]
private theorem eq61 : m57 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, -8, 7) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [23493, 18685, 17130, 78109, 49640, 17318, 23796, 46143, 71897, 130735, 188, 92139, 76648,
    13711, 144171, 19559, 49216, 55642, 6963, 46207, 18063, 39370, 31299, 145733, 158034, 173981,
    508, 22457, 148457, 55876, 162251, 31956, 122637, 378, 46287, 68618, 19657, 5809, 115488,
    55892, 17497, 34451, 68692, 13982, 38956, 49381, 24281, 49662, 1170, 167833, 34360, 97544,
    131083, 148974, 20188, 49672, 96550, 1275, 38988, 49691, 175446, 119727, 173541, 140380,
    78322, 171105, 21969, 47684, 25905, 6021, 50959, 177298, 141792, 2360, 178160, 17809, 99021,
    35995, 149546, 25338, 154572, 124639, 188302, 71022, 15358, 85183, 150865, 122300, 149588,
    47970, 155839, 102377, 176791, 98860, 126201, 120145, 62191, 23118, 2286, 137242, 19949,
    134296, 188914, 135207, 59652, 114045, 122243, 87097, 47313, 40555, 81920, 41037, 77987, 7788,
    154260, 46991, 20233, 217055, 52855, 56811, 112042, 9149, 63503, 135685, 22799, 129863,
    140790, 165421, 95796, 188115, 82291, 47507, 175608, 15846, 131509, 2858, 135093, 157475,
    96372, 144526, 103540, 19008, 26904, 14888, 60089, 73831, 158061, 137381, 98427, 26929,
    102482, 8874, 155707, 205536, 2240, 143818, 69072, 104751, 51955, 204252, 27640, 42698,
    128597, 219691, 169288, 137999, 124328, 223281, 95942, 120309, 191458, 123203, 199212, 183988,
    171774, 116556, 156218, 106678, 48383, 201082, 177761, 28793, 182398, 154120, 218940, 75517,
    170153, 129168, 29080, 219266, 92175, 143323, 108209, 192910, 161475, 198985, 113604, 168243,
    220936, 162698, 13375, 45796, 13388, 65800, 195144, 182957, 59507]
private theorem eq62 : m56 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, -4, 1) (1, 0, 1) c62
  = m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [161521, 49206, 18755, 76475, 61859, 21583, 355, 121244, 108851, 94624, 49463, 67010, 141651,
    25618, 5791, 32515, 19511, 17362, 25667, 25800, 136949, 130512, 130783, 55800, 86538, 17982,
    18850, 97444, 23620, 134849, 97557, 944, 96847, 47699, 50417, 34578, 34473, 134951, 103317,
    54535, 61231, 155461, 124222, 81215, 136021, 144368, 105342, 56029, 17378, 23542, 148378,
    101774, 121840, 77242, 72550, 40644, 120883, 56299, 35425, 87654, 121333, 82534, 207827,
    85131, 169065, 95577, 150838, 77126, 9378, 27310, 20431, 104735, 150714, 79050, 136207, 86254,
    144208, 2290, 180399, 157680, 91845, 185056, 99517, 172267, 186143, 182027, 105083, 179034,
    100387, 107801, 44833, 173059, 188655, 192860, 144045, 211014, 167598, 23327, 117660, 12722,
    201261]
private theorem eq63 : m62 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, -8, 3) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [19366, 49206, 49187, 18755, 76475, 5652, 52503, 21583, 54188, 46246, 355, 342, 31464, 25618,
    130783, 108864, 25965, 136949, 46079, 25800, 124166, 32515, 130512, 22032, 165639, 33696,
    62769, 103317, 54535, 31640, 62763, 17378, 51197, 26081, 34473, 1306, 49334, 53234, 1359,
    62152, 40982, 105342, 121333, 15391, 98901, 20431, 174906, 48056, 120026, 14136, 14157, 76858,
    38886, 50417, 147821, 150068, 195793, 96866, 62054, 124725, 121623, 86210, 101774, 72550,
    18999, 191755, 135156, 51729, 87654, 67258, 82535, 169065, 51934, 73809, 15917, 193431,
    153352, 136207, 86254, 144208, 95869, 2290, 157640, 64722, 99517, 186143, 182027, 199278,
    221410, 197526, 152260, 123850, 107801, 44854, 23327, 200111, 223265, 208698, 62501, 168322]
private theorem eq64 : m62 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, -8, 1) (1, 0, 1) c64
  = m64 := by decide +kernel
private theorem sp64 : fastSparse 18 20 m64 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat := [5489]
private theorem eq65 : m62 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, -8, 1) (1, 0, 1) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 18 20 m65 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat := [5489]
private theorem eq66 : m62 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, -8, 3) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [5489]
private theorem eq67 : m56 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, -4, 1) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [5489]
private theorem eq68 : m56 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, -4, 3) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,-8,7) (1,0,1) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,-8,5) (1,0,1) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,-8,5) (1,0,1) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,-8,7) (1,0,1) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,-4,3) (1,0,1) R10.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,-8,3) (1,0,1) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,-8,1) (1,0,1) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,-8,1) (1,0,1) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,-8,3) (1,0,1) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,-4,1) (1,0,1) R10.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,-8,3) (1,0,1) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,-8,1) (1,0,1) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-8,1) (1,0,1) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-8,3) (1,0,1) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-4,1) (1,0,1) R10.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,-8,7) (1,0,1) R10.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,-8,5) (1,0,1) R10.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-8,5) (1,0,1) R10.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-8,7) (1,0,1) R10.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-4,3) (1,0,1) R10.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-2,1) (1,0,1) R10.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,-8,-1) (1,0,1) R10.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,-8,-3) (1,0,1) R10.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,-8,-3) (1,0,1) R10.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,-8,-1) (1,0,1) R10.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,-4,-1) (1,0,1) R10.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,-8,-5) (1,0,1) R10.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,-8,-7) (1,0,1) R10.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,-8,-7) (1,0,1) R10.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,-8,-5) (1,0,1) R10.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,-4,-3) (1,0,1) R10.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,-8,-5) (1,0,1) R10.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,-8,-7) (1,0,1) R10.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-8,-7) (1,0,1) R10.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-8,-5) (1,0,1) R10.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-4,-3) (1,0,1) R10.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,-8,-1) (1,0,1) R10.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,-8,-3) (1,0,1) R10.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-8,-3) (1,0,1) R10.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-8,-1) (1,0,1) R10.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-4,-1) (1,0,1) R10.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,-2,-1) (1,0,1) R10.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,-8,-1) (1,0,1) R10.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,-8,-3) (1,0,1) R10.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,-8,-3) (1,0,1) R10.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,-8,-1) (1,0,1) R10.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,-4,-1) (1,0,1) R10.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,-8,-5) (1,0,1) R10.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,-8,-7) (1,0,1) R10.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,-8,-7) (1,0,1) R10.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,-8,-5) (1,0,1) R10.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,-4,-3) (1,0,1) R10.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,-4,-3) (1,0,1) R10.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,-4,-1) (1,0,1) R10.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done43 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,-2,-1) (1,0,1) R10.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,-8,7) (1,0,1) R10.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done59 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,-8,5) (1,0,1) R10.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq59
    sp59
private theorem done60 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,-8,5) (1,0,1) R10.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,-8,7) (1,0,1) R10.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done57 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,-4,3) (1,0,1) R10.union m56 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,-8,3) (1,0,1) R10.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done64 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,-8,1) (1,0,1) R10.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq64
    sp64
private theorem done65 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,-8,1) (1,0,1) R10.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,-8,3) (1,0,1) R10.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done62 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,-4,1) (1,0,1) R10.union m56 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,-4,1) (1,0,1) R10.union m56 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,-4,3) (1,0,1) R10.union m56 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done56 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,-2,1) (1,0,1) R10.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 17 19 dirs17 dirs19 (5,2,5) (0,-1,0) (1,0,1) R10.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 17 19 dirs17 dirs19 (5,2,5) (0,-1,0) (1,0,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo1.R10.NegY
