/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R10Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R10.NegY
/-- Packed bitset 0 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask0 : Nat := sunMask% [
  "2fff012ffb01ffffff2ffa23affa897ffe456ffe4f7fff11ffff452ffa01ffffff2fff23affa45affb49ff",
  "fa41g10/556ffef5fffa21fffa11bfcfc93f02097ff65dfffafbbf8ac97fc64fbf8a9d3f1f197ff75f7f42",
  "09ffffff3f6f2b3f020bbf031f3f02497f664dffffff7f46fdbf8aa9bf0219bfffbfffffff3ff37bbffbbb",
  "fffbbb7ff7777ff33b3fff337ff77fbffbfbffffff3fff33ffffffbfffbf3ff3737fff77fff7f7fff7f73f",
  "f333bff3336f4f556f56556ff6756ffe77efcedd6f46556f565d7f5f55ff5755ef46d5ffffff6ffff76f46",
  "55ef477d6f4755ffffffff565fffffff6fcef5ef4655ff0f1fff2f01ffff41ffff03ff8f89ff4ff5ffaf8b",
  "ff1f11ff5f45ff0f03ffffffffef23ff2ff3ff5f4dff8ff9ff4f6fff6f4fff4ff5ffcf21ff0f11ff2f232f",
  "3223aff26bffff2fafafab6fe6672f222f3f3f337f77772f222fffffff2f6f33ef2263af2b2b2f22f3ff6e",
  "6fff66676f66f72fa223ff33336f5f476f4f47ffff676fff47efcfef7f4f476f5f4f7f7f77ffffff6fff4f",
  "ffffff6f6f676f7f67ef4f4f7f4f476fcf4fff4f4f6f4ff7ffdf77ef4f572fff413ff2012ff241g11/d7ff",
  "665ffffff3fff136ff74d2ff2f1ffffff2fff23ffffffaff7192ff6636ff645fff6476ff6f52ff225aff2f",
  "9ffff01ff0f012fffc12ffff3af8f996f4fc56f4f4d3f1ff1efff452f8f01ffffff2f6f2f2f0f8faf0f896",
  "f4f4fff4f45ff4f456f4ff52f8fa3ffffff2f4f012f4f416fff632ffa03bfce8d6f4645ffffff3f5f91efc",
  "fdd2f5f01g15/acdefcb893f42f16f4645ff66676f47f52fe22fff4655g120/2f0f0f6f4f4daff2492ffa1",
  "baf8a89ffffff2f0209ff1ffb6f676faf8a89ffffff2f7f2b2f020daf83092f02ff6f47cdffffff6f46ff2",
  "f8329ffcedd6f4fc76f6fef6ff6d76fffc7efdecf6f4fc76f46g14/6f46c7ffffffef6fe76f46cfef47cf6",
  "f46f76f46cfff66cf6f66f76fc6e7ef46d7af0f01af8aa9affac92ffa23af8a896f5e452f1a09ffffff6f4",
  "f457f9b11g12/2f2a23ef0b09ff0a417f5f55ffcf456f6ef73ffb3faf0a116f1f1f6f0201ffffff6ffa2fe",
  "f8e8ffff6456f02897f1f11ffffff6ff223g12/ef8a89efa3097f57f56f4665ffc6f56f66f76fe665ef031",
  "f6f4f456f4647ffff456ffe47efcecd6f464f6f464d7fff556f47556f46c5ffffff6f6f676f6767ef475f6",
  "f4757ff4645ff5755ffffff6fc665ff46552faf0faf2201aff2652ffa0fffffff6f6645ffffff3fbf11fff",
  "fff2f6211ffffff2f6f232ff201af23092fa263efeecdff775f6f6ef56fe765af2f55efff4f6f76ef2ff2f",
  "3effe67af9a8bff76456f12093f1ff16f574d2f1201ffffff2f7f2fff3223af13192f12cf6f5655ff56456",
  "f56f52f9ff1ffffff6f6ff56f76656fff456ffe47efeecd6f66f56f664d7f7f556f67456f6677ffffffeff",
  "f677f7755ff67fd6fe6456f6f65ff77f5ff6ef56fe665ef6655ff0f092f22232ff2636fff03af8ae96f46c",
  "5af0229ffffffefcfcdff0201ffffff6f6ff72f4201ffffff2f82f1ffffffff4645efcefd2f9265ef56d5f",
  "f6f4dff3319fff24ffffa0bffaf89ff664dffffffff7f5dfff74fff2209ffffffff6f2fff620dffffffff2",
  "249ff6f4dff664fffffffffa2a9fff2192f8f232f06a72ffe633ffff3efceef6f4f6fffffff3f9f3bfff77",
  "72f1623ffffffafeffb2f06f3ffffff3f17736f476fffff676f46f7ffffffef8fbb3fff112f2223affacfa",
  "ffa03bffb996fc6452f022f3f5f116f47452f1221g12/2ff2f5ff0f092f42416f4f45ff46f57f46f52fba2",
  "3ef02f5ffffffefcecdaffac9ffffabaf9af9efcecdaf8ac9ffffffefcfcdaf8a89ffffffffefabaf8a89a",
  "f8bfbaf8bc9fffffffffecdefeefdaf8fe9af8b99g120/2f0fffaf02892ff2c9affa8baffa8f6f46cd2f02",
  "a97f5fdd6f67ef3f0289ffffff2fffaf6f46cdffffff6f46ef6fc6cdff46fd6f46fd2f82f9bf22f9ffffff",
  "fffac36fffc1affadbaf8ac9fffffffffac93f1fd1ff4fc52f0acbffffff2f6ff36f4ac1bf8bc92f0ac16f",
  "4ec5ffced57f5ff52f8af1af0ad1ef4f456fff656fff557fff57efcfcd6f4f656f4f4d7f5f55ffffff6f6f",
  "67ffffff6f6f676f4f65ef4f4f6fcf676fcf45ff4fc56f4fff6fcf6def4fd5g120/af1f456f02432ff2632",
  "ffa63efcecf6fe767fff2697f5f55ffffff2ff263ffffff2f6fff2f1255ff13592f02416f4645fffffffff",
  "6f72ff261af12d1"]

/-- Packed bitset 1 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask1 : Nat := sunMask% [
  "2fff012ffa01ffffff2ffa23affa896ffe456ffe4d3fff11ffff452ffa01ffffff2fff232ffa01affb09ff",
  "fa41g10/556ffef5fffa21fffa11bf8f893f02097ff65dfffafbbf8a897f464fbf8a993f1f197ff75d3f02",
  "09ffffff3f6f2b3f0209bf031f3f02497f464dffffff7f46fdbf8aa9bf0219bfffbfffffff3ff373bffbbb",
  "fffbbb7ff7773ff33b3fff337ff77fbffbfbffffff3fff33ffffffbffbbf3ff3737ff777fff7777ff7f73f",
  "f333bff3336f4f556f46556ff6556ffe77efcedd6f46556f465d7f5f557f57556f4655ffffff6ffff76f46",
  "55ef475d6f4655ffffffff4655ffffff6fc6f5ef4655ff0f1fff0f01ffff41ffff03ff8f89ff4ff5ff8f89",
  "ff1f11ff4f45ff0f01ffffffff6f23ff2ff3ff4f4dff8ff9ff4f4fff4f4fff4ff5ff8f21ff0f11ff2f232f",
  "22232ff263ffff2fafafab6f66672f222f3f3f337f77772f222fffffff2f6f332f2223af232b2f22f3ff66",
  "6fff66676f66f72fa223bf33336f4f476f4f47ffff676fff47efcfcf6f4f476f4f4f7f7f77ffffff6fff4f",
  "ffffff6f6f676f6f67ef4f4f6f4f476f4f4fff4f476f4ff77fdf77ef4f572fff012ff2012ff241g11/d6ff",
  "645ffffff3fff116ff7452ff2f1ffffff2fff23ffffffaff3192ff2636ff645fff6456ff6f52ff221aff2f",
  "1ffff01ff0f012fff412ffff3af8f996f4f456f4f4d3f1ff16fff452f0f01ffffff2f6f2f2f0f0faf0f096",
  "f4f4fff4f45ff4f456f4ff52f8f21ffffff2f4f012f4f012fff632ffa03afca896f4645ffffff3f5f11efc",
  "fdd2f4f01g15/a89afcb892f42f16f4645ff66676f46f52fe22fef4655g120/2f0f0f6f4f4d2ff2492ffa1",
  "baf8a89ffffff2f0209ff1ff96f676faf8a89ffffff2f6f2b2f0209af03092f02ff6f464dffffff6f46ff2",
  "f8229ffcedd6f4fc76f6fef6ff6d76fffc7efcecf6f4fc76f46g14/6f46c7ffffff6f6fe76f46c7ef47cf6",
  "f46f76f46cfff46cf6f66f76fc6e7ef46d72f0f01af8a89affac92ffa23af8a896f4e452f0a09ffffff6f4",
  "f453f1b11g12/2f2a23af0b09ff0a417f5f55ff4e456f6ef73ffb3faf0a116f0f1f6f0201ffffff6ffa2fe",
  "f8a8ffff6456f02097f1f11ffffff6ff223g12/ef8a89ef03097f57f56f4645ff46f56f66f76fc665ef021",
  "f6f4f456f4645ffff456ffe47efcecd6f464f6f464d7fff556f47556f4645ffffff6f6f676f6667ef475f6",
  "f4655ff4645ff5755ffffff6fc665ff46552f2f0f2f22012ff2412ffa0fffffff6f6645ffffff3f3f11fff",
  "fff2f2211ffffff2f6f232ff201af23092f2263efeecdff775f6f66f56fe665af2f116fff4f6f766f2ff2f",
  "36ffe47af9a89ff56452f12093f1ff16f57452f1201ffffff2f7f2fff3223af13192f124f6f5655ff56456",
  "f56f52f9ff1ffffff6f6ff56f66456fff456ffe47efeecd6f66f56f664d7f7f556f67456f6677ffffff6ff",
  "f677f7755ef67fd6f66456f6f45ff77f5ff66f56fe665ef6655ff0f012f22232ff2632fff03af8a896f464",
  "52f0209ffffffefcfcdff0201ffffff6f6ff72f0201ffffff2f02f1ffffffff4645efcefd2f8221ef4655f",
  "f6f4dff3319fff24ffffa0bffaf89ff664dffffffff7f5dfff74dff2209ffffffff6f2bff2209ffffffff2",
  "249ff6f4dff664fffffffffa229fff2192f0f232f06232ff6633ffff3efceef6f4f6fffffff3f1f33fff77",
  "72f0623ffffffafeffb2f06f3ffffff3f17736f466fffff676f46f7ffffffaf8fbb3fff112f2223affacf2",
  "ffa03bffb996f46452f020f3f1f116f47452f0201g12/2ff2f1ff0f092f02416f4f45ff46f56f46f52fa22",
  "3af02f1ffffffefcecdaffac9ffffabaf8af9efcecdaf8a89ffffffefcfcdaf8a89ffffffffefabaf8a89a",
  "f8bf9af8ac9fffffffffecdefcefdaf8fa9af8b99g120/2f0fff2f02892ff2c9affa8baffa8f6f46cd2f02",
  "897f5fdd6f67ef2f0289ffffff2fffab6f46cdffffff6f46cf6f46cdff46fd6f46fd2f82f9af02f9ffffff",
  "fffac12fffc1affadbaf8ac9fffffffffac93f1fd1ff4fc52f0ac1ffffff2f6ff32f0ac1af0bc92f0ac16f",
  "4ec5ff4ed57f5ff52f8af1af0ad16f4f456fff456fff557fff57efcfcd6f4f456f4f4d7f5f55ffffff6f6f",
  "67ffffff6f6f676f4f45ef4f4f6f4f456f4f45ff4f456f4fff6fcf65ef4f55g120/2f0f412f02412ff2632",
  "ffa63efcecf6f6667fff2497f5f55ffffff2ff263ffffff2f6fff2f0251ff13592f02416f4645fffffffff",
  "6f72ff261af0251"]

/-- Packed bitset 2 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask2 : Nat := sunMask% [
  "bffffbbffbg13/7g23/3g23/7fffbg31/7fffffbfffbffffefeg10/7g10/ebfbffffffbffbffbfff3bffff",
  "fffff7g17/b3bbff37g22/7fffffbafffeb3g16/7g11/bbbfffffffffbbbbffff3fff7g30/bg22/7f7fff7",
  "7g11/7g10/7ffffff77g47/7g45/77fffbf3fffbg17/bfafffffffffbfafffbg25/efffbfffffff7g11/6g",
  "17/2fffbfbfffaf2fbffffbg26/efffbfbf33ffffffffefffffffffeffff7ffbf7befeg11/ef6fffffffef",
  "efffffff6fffbf3fffff7g17/77ffffeg11/eg25/efffefffff7feg15/6g17/7g131/2bffffffeffff7eff",
  "ff7g16/efbfbffbeffff7g20/bfbg17/67ffffffeg10/bffffffefeffffffffbeg10/7ffeg21/efeg27/ef",
  "ebg11/7ffffffffefeg12/7g122/bfbfafffffffefffffefffffffabg10/efefffbffbffffffffeg17/bbb",
  "g17/efffffffefeffffffbafffffffefffeg19/efffefffffffffeg27/efefefffffffefffefffffffefef",
  "efffffffefeg139/3g23/ag11/efffff37fffffffff7g23/bg12/eg10/7fffff76fffff3g123/efefffbff",
  "bfff7ffffffeg21/bff3fffffffff7g10/eff7ffffbbffa7bfffffffffefefffffffffeff7ffffeg25/eff",
  "fe7g42/efffeg19/eg16/7g14/eg14/7fffff7ffeg11/efffffff77ffeff7ffeg23/eg11/ef77ffffffffe",
  "g11/ef7g23/eg88/befffffffffefffffbbfbg14/affbg26/eg11/effffffbg16/eg18/bfbg18/eg11/eff",
  "feg13/bg23/eg23/efff6fffffffeg15/bfbfffbg13/efff7fbfffbfffffffbfffafbfff3fefeg29/afbff",
  "fffffefff6g17/6g19/efffffffffefeg15/efffffffefefffffeg21/efeg21/efefffffffeg127/efeg15",
  "/efffefefffefffffffffefeg15/efffffffffefffeg33/eg33/eg31/eff7ffeg18/bfbbg11/efeg14/7ff",
  "fbfbfffbffefffefffffffeg33/7g19/efffefffffffefff6fffffffefff6fffffffefffffffffeg127/bf",
  "bf6g12/7ffffe7ffeg13/efffff77g20/efffffbf7fffff7fffffffffef67g11/7ffffffffbfff"]

/-- Packed bitset 3 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask3 : Nat := sunMask% [
  "g47/3g23/7g35/7g14/eg12/7g20/bffbffbg14/7g47/7fffffbffffeg18/7g23/bffbffffbg57/7fffff7",
  "g23/7g55/7g45/7g124/eg35/effffffff7g23/7g30/efeg93/eg178/7eg29/effff7g41/7g35/bg36/efe",
  "g51/efeg12/7g160/effffffffbg54/efeffffffbg46/eg27/efefffffffffeg25/eg182/7fffffffff7g4",
  "7/7fffff7g130/efffffbffbfff7g28/bff3fffffffff7g23/7g22/eff7g30/eg47/eg40/7g14/eg14/7g2",
  "0/effffffff7ffeff7g41/7ffffffffeg11/eg125/eg108/bfbg48/bg23/eg35/eg35/eg23/bfffffefeg1",
  "47/eg23/efeg173/eg27/eg37/eg33/eg31/eg66/bg244/bg14/7g77/7g11/7ffffffffbfff"]

/-- Packed bitset 4 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask4 : Nat := sunMask% [
  "ffffffbg40/3g23/7g35/7fffffffffbffffeg12/7g20/bffbffbffffbg57/7fffffbafffebg17/7g23/bb",
  "fbffff3g57/7fffff77g11/7g17/7g48/7g52/3g35/ag29/eg41/2fffffffffef6g33/eg17/eg14/7ffff7",
  "g17/7g17/eg251/2bffffffeffff7g22/efbfbffbeffff7g40/77ffffffeg28/beg35/efeg27/efeg21/ef",
  "eg12/7g122/bfffafffffffeg34/bg54/effffffffbafffffffefffeg33/eg27/efefefffffffefffeg21/",
  "eg139/3g35/efffffb7g63/76g129/efffffbffbfff7g28/bff3g23/7ffffffffe7g22/eff7g30/efffeg4",
  "3/efffeg36/7g154/eg88/befffffffffeg65/eg42/bg20/eg29/bg23/eg27/7fffffffeg35/efff7g17/e",
  "fffffffefeg29/eg13/7g17/6g19/eg35/efffffffeg21/eg23/efefffffffeg145/efffeg15/eg17/efff",
  "ffffffefffeg67/eg31/eg81/eg53/efffeg23/7fffffffefffffffffeg127/bfbf7g12/7g58/7g17/77g1",
  "1/7ffffffffbfff"]

/-- Packed bitset 5 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask5 : Nat := sunMask% [
  "ffffffbffbg37/3g23/7fffbg31/7fffffffffbg17/7g20/bfffffbfffbbfffffffff7g17/b3g28/7fffff",
  "baffffb3g16/7g24/bffffffbg34/bg22/7fffff77g78/7g56/bg29/bfag29/efffbg19/7g17/2fffbfbg4",
  "3/bfffbbg18/effff7ffff7bg16/7fffffffefffffffff6fffff7g258/7g22/efffbffbfffff7g20/bfbg1",
  "7/77g17/bg17/bg36/efeg29/ebg20/efeg293/eg27/efffefffffffefffeg19/efeg175/efffffbg65/ef",
  "ffffbg129/bffbfff7ffffffeg21/bff3fffffffff7g10/efffffffbbffe7g22/eff7ffffeg29/eg47/eg3",
  "6/7g154/eg88/beg118/bg50/bg23/eg27/7fffffffeg35/eg21/efffff7fefeg29/eg13/7g17/6g85/efe",
  "g21/efeg173/efeg25/efffeg67/eg31/eff7g21/bfbbg28/7fffbfbg52/7g19/efffefffffffefff6g11/",
  "7g17/eg144/7g22/efffff77g20/efffffbf7fffff7g11/77g11/7ffffffffbfff"]

/-- Packed bitset 6 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask6 : Nat := sunMask% [
  "ffffffbg40/3g23/7g35/7fffffbg21/7g10/efffffffffbfffffbg14/7g17/bg29/7fffffbfffffbg17/7",
  "g31/bg57/7fffff7g290/bffff3g18/effff7fffffbeg23/eg274/7eg29/effff7g41/7g35/bg14/eg21/e",
  "feg51/efeg173/eg35/bg27/efeffffffbg32/eg13/eg27/efefffffffffeg11/efefffffffffefeg383/b",
  "ffbg32/bff3fffffffff7g10/effffffffbg14/eg11/eff7g119/7g29/7ffffffffeg11/effffffff7ffef",
  "f7g38/eff7ffffffffeg11/eg131/bbg16/eg84/bg50/bg23/eg35/eg35/eg17/bg11/efeg173/eg173/eg",
  "27/eg71/eg34/7g21/bg14/eg26/bg68/eg35/eg154/7g29/7g26/bg20/7g11/7ffffffffbfff"]

/-- Packed bitset 7 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask7 : Nat := sunMask% [
  "3ffff33ffbffffffff7ffff7g23/3g23/7fffbg13/bg11/77ffff7fffffffffbffffefefffffff7fff7fff",
  "fffbg12/bfabff3f3f7b7ffffffff33bg14/232bbf237fffffff7ff7ffffffff7ff7fffffbabff6b3fffff",
  "bfffffff7fffffbffbg17/bbf3fff337fffffbffbfbffffff7fff7g11/bfbffffbg15/7f7fff77fffffffe",
  "f6f77ffffffefffff6ffff7g18/7f7ff7g18/7ffff7ff6fffefffffefeg11/7g14/7ffffffff3f3fffbfff",
  "ffff7g21/afafffbfbfff7fffff3f3g15/3fffff7g19/7fff6fffffff2fffafbfff3f77bffff3g30/bfbff",
  "bffffffbfbfffffffff7fff77ffbf7bg16/7fff7f77g10/33ffff3g245/23ffbfffffffe7fffff3g16/eff",
  "fbff3fffff7ffbf3bffffffff7f7fff3fafffbg13/77ff7f67g11/3g17/3ffffff2ffff3g18/bffffbefef",
  "ff3f7g21/efebffffeg11/67f7ef67f7ffffffff77g122/bfffafefffffffffefaffbg14/bfffbffffffbg",
  "26/ebafefffeg19/effffffffbafffefffefffefffffffefffffeg19/eg27/efffefffefefefffeg15/eff",
  "fefeg11/efffff7fffefffffefffff6g34/77g35/7ffff7g24/7f7f3g13/7ffbg20/7fff37ffffff7ff37b",
  "g15/bbg34/777ffff7g129/b3f3fffff7fffbg22/bff3fffffffff3fbffffffff7fe7fff3bbffa3bfffabf",
  "bffffffff77ffff6ff7ffffefff7g12/7ffffffffeffff7g18/7f7ff76f7g15/6fff6fff776fefff7g21/7",
  "ff7fffff7g128/afag52/bbbffffffffefffffebabffffffbfabfbffffffffefffffeffffffbefffffffff",
  "6g18/bg22/7g11/73g10/7fffff67g10/eg11/67g11/3ffffffffafefeb2ff7ff6fffef7ffffbg18/bffff",
  "bffffff7f777fffffffefeg15/bffffb7ff77fffffff6f77g10/efff7fff77fffff7ffffffeg21/ef7f7f7",
  "fefffff7f777g16/7ffff7f6fefffff7fff77ff77f77ffff7ffff67ff77ffffffffefffffefffeg31/efeg",
  "27/efffffffeg15/efeg137/efffefffffefffefeg19/eg27/efffefffeg11/eg45/efffffaffbfbg15/bf",
  "f3fbff3ff6ff7bffbfbg15/bfbbffbffafbbfb7g10/77f7ff7g12/efefefffffff6fff7g21/efff7f7f7ff",
  "fffffff7f7fffffffefffefffff7fefffffffefff7fff7fff6fef6f6fffffffefff7g123/bf7f6f7fffff7",
  "fff6f3ffffbg16/ef7f7f7fffffff3ffffbg14/7f7fff7f7fbffffb7fff7g17/6fff7fff"]

/-- Packed bitset 8 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask8 : Nat := sunMask% [
  "ffffffbffbg13/7g23/3g23/7g29/7fffff7fffffffffbg126/bg34/bbfbffff3g63/77fffffffff7g20/7",
  "g20/7ff7g23/7g26/7g23/3f7g33/bfefffbg11/7f7g21/7g23/7fffffff6fffbg367/2bg11/7fffff7g16",
  "/efffbffbg10/7fffffffff7fffffffeg17/77g17/bg17/3g11/7g24/efeg27/efeg17/efffefeg11/77g1",
  "22/bfffag31/bfffbffffffbg26/efeg25/efffffffffafffefffefffefffffffefffffeg19/eg27/efffe",
  "fffffffefffeg15/efffffeg11/efffff7g121/7g42/7g63/77g135/b3f3g32/bff3g23/7fff7ffffe7g16",
  "/7fffffeff7ffffffff7g12/7ffffffffeffff7g24/ef7g15/efffeffff7eg27/7ff7g244/eg136/7ffeg2",
  "9/bg13/7fffffffffefeg24/7ffffffffef7g11/efffffff7g13/eg21/efff7fffefffffff7f7g35/7g17/",
  "6fff7g15/eg35/eg29/eg23/efeg153/eg19/eg27/efffefffeg63/eg31/6g53/7g27/eg43/7f7fffffffe",
  "fffefffff7g17/7fff7fefff7fffffffefff7g123/bf7f7g39/7g31/7fff7g31/7fff7fff"]

/-- Packed bitset 9 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask9 : Nat := sunMask% [
  "7ffff77g11/7ffff7g23/7g23/7g172/bfffffff7fffffbffbg17/bbf7ffff77fffffbffbg26/bffffbg32",
  "/7ff7g12/7ffff7g18/7ffff7g18/7ffff7g26/7g14/7ffffffff3g35/ag17/7g23/7g23/eg11/ag380/7f",
  "ffff3g23/7g10/7g35/77ff7f77g11/3g17/3ffffff2g29/efefff3f7g23/efffffeg11/efffefeg11/7g1",
  "23/bfffbg13/bffbg14/bfffbg71/bfffffffefffeg13/eg19/eg31/eg27/efffffeg11/eg57/7g35/7g29",
  "/7g17/7ffbg20/7ffff7ffffff7g193/b3f3fffff7fffbg25/7g23/7fff7ffffe7ffffabfbffffffff7fff",
  "ffeg11/7g12/7ffffffffeffff7g18/7fffff6f7g15/7fffeffff76feg34/7g248/eg18/bg35/bg16/eg11",
  "/eg11/eg30/7ff7fffef7ffffbg18/bg11/7f7f7fffffffffeg15/bffffb7g11/eg13/efff7fff77fffff7",
  "ffffffeg23/7fffffefffff7f7f7g16/7g14/7ffff7g16/67ff7fffffffffefffffffffeg31/eg29/eg167",
  "/eg11/eg19/eg35/eg221/7f7g35/7fff7feg11/efff7g123/bf7f7f7fffff7fff7f3g23/7g11/3g21/7ff",
  "f7fffbg27/7fff7fff"]

/-- Packed bitset 10 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask10 : Nat := sunMask% [
  "ffffff7g11/7g233/7g27/bf3fff3f7g83/efffff6ffff7g18/7f7g21/7ffff7ff7fffeg19/7g14/7g14/b",
  "g29/afffffbfffff7fffff7g17/3fffff7g35/ag380/7fffff7g34/7fffffffff7f7g23/77g17/7g17/3g3",
  "8/efff7f7g23/ebg16/6ff7g296/eg31/eg45/eg56/77g140/bg172/b3f3fffff7g26/bg12/7g10/7ff7ff",
  "f3fbffffffffbbfbffffffff7g17/7g21/effff7g26/7g15/7fff6fff7f6feg34/7g194/eg17/bffbfffff",
  "fffeg13/eg51/7g12/7g16/67g22/6g12/7g17/7ffefffeg25/bg13/777fffffffffeg20/bffff7fffffff",
  "eg13/eg21/eg23/7f7f7fefffff7f7f7g31/7g21/6fff7g15/efffeg31/eg29/eg179/eg19/eg31/efffeg",
  "177/eg33/7g11/7g11/efffffffeg15/7fffffeg11/eg133/7fffff7fff6g23/ef7f7f7fffffff7g19/7f7",
  "fff7f7ffffffbg22/6fff7fff"]

/-- Packed bitset 11 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask11 : Nat := sunMask% [
  "ffffffbffbg13/7g23/3g23/7fffbg13/bg11/7g15/bg18/7g19/bfabffff7f7g10/77g15/333g16/7g11/",
  "7fffffbabfffb3g40/bbfffff3bg34/bg22/7fffff77g30/7g47/7ff7g23/7g29/bg29/bfafffffffff7ff",
  "fff7f7g15/3fffff7g31/2fffbfbg72/7ffff7g17/7fffff77g10/7fffff7g258/7fffff7g16/efffbffbf",
  "ffff7ffff7fffffffff7fffff3fbg17/77ffffeg12/bg17/bg36/efeg27/efebg16/efffeg269/efffffeg",
  "19/eg27/efffefffffffefffeg15/efffeg70/7g41/7g70/bg201/b3f3g32/bff3fffffffff7g10/7fefff",
  "f3bbffffffffbffbffffffff77g12/efff7g26/7g26/7g19/efff7g233/effffffbfbg11/bffffffffeg12",
  "/beg63/77g10/7fffff7g23/67g11/3g20/efffeg25/bg13/7f7fffffffefeg25/7fffffffeg13/eg21/eg",
  "25/7f7fefffffff7f7g23/eg11/7fff7g13/6fff7g15/efffeg31/efeg27/eg179/eg19/eg27/efffeg67/",
  "eg31/6ff7g23/bbg22/7g30/efff7g27/7f7fffffffff7f7fffffffefffefffffffeg15/7fff7feg11/eff",
  "f7g139/6g23/efff7f7g27/7f7fff7f7ffffffbffff7g17/6fff7fff"]

/-- Packed bitset 12 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask12 : Nat := sunMask% [
  "ffffff7g11/7ffefffffeff7g11/7g23/7ffffffffeg26/7ffefffffefffffeg14/7ff67fffffffffeeef7",
  "fe66fbfafbf3f3f3g27/222fbf333fbffbfffff6eg10/6ffbffaaffffe7g13/7fff7g11/bf7fffffffffbf",
  "3fff3f7g29/bfffbf3fff7g19/3fff3g13/7f7fffeffeff6ffe7fefeeff6f6f7f6g13/7g15/7fffffff6ef",
  "fff7f7f7f7f7fffffffff7e7fffffff6g19/3g13/6fffefefff7fffffafafff3f3fff7feg17/7fff3fffff",
  "7g13/6fffff6g11/2fffafbg17/7fffff7g11/7f3fffbfbfffff7g17/7fff7fffff7fffffff3fffffffff7",
  "fffff7f7g15/3g253/6fffefefffffbfbfbf6f6fef6fefefbfbfffeg17/7f6f6fff2fafbf3fff7f7ffffff",
  "f6fffffff6fffff3g32/effffeeffffeeg16/eg24/afffffbfffffbg10/eeg17/eg264/effffeefffffeg3",
  "3/7fefff66efff77eg10/6efff66eg15/6eg14/effeef6ffeffafaaafff7eef2fffafffffff6f6feg25/ef",
  "3fafffbbg10/efefffffff7fffffff2abfffffffffbg17/bfbg45/bbbfffbbbg163/bf33fffff66ffffeef",
  "ffffffff766fffffff3fbf3g21/7f6ffff22fffffffffbbfffffeefff777ffffeff7ff76fbf2f7ffffffff",
  "f7fff6fffffeffe7feffbbfff7eg14/6f7g15/7f7f7fff3a3faffbbf3f3bff6ffe7fffffff6ffeff2g143/",
  "7ff77f7fff6fffffefff76efbfbfag11/eg13/7f7ffffff2ffffffff3fb3g10/767ffffeff3ff26ffffeg1",
  "0/33fffff66ffffeffffafaffff66g11/7fffffeg21/6e6fffffffff337fffffefff666g10/2affffb3fff",
  "ffffff3fffeffeeg15/6f7fffffffbfbf3g27/2eg12/7fffff6fffffffeffeffffffffefafbg13/efffefe",
  "fff7fffffff7fff7f6fefff7f7f7f6fefeg29/6f7fff7f7fff7fff7fff7fffff6fff6fff6g15/effeeffff",
  "fffeffeg20/efefeg22/eefeg23/effeffffffffeg131/bf33fffffeffeffeefffffff6ff6efafafafff7g",
  "25/eg13/7f77fffff7ffff66g14/bf2ag11/bff6fffefeffeffffaaeg13/3f3fffff6feg21/6affbffbff7",
  "f7fff6fffefffeeff7fffff2fffffaf2g15/efff7f7fffffefffef6fef6f6fefef7f7g23/efefffff6fef7",
  "f6f7fff7f6fff6fff6fefffffff6fff6fef6g129/7f73ff7ff66fffffffffefef7fe76fffffef7f7f7g27/",
  "7f7fff737f7fff7f7ff76g13/7ff26fff7aff"]

/-- Packed bitset 13 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask13 : Nat := sunMask% [
  "g135/77fffffffffefffffffffbfefffbf7f7g27/7b3fbf737g10/7eg10/7fffffbag35/bg11/bfffff3g3",
  "5/bfffff7g43/efffffefff7fffeg47/7g11/7f7fffffffff7g29/bg17/efefffffffffafafffffffff7g2",
  "3/3fffff7g13/6g17/2fffbfbg43/bg27/7fffff7g17/7fffff7g17/3g267/bfbg15/bg23/7f7fff3fbfff",
  "bg13/7g51/eg54/bg16/eg283/efffffeg39/7fefff7fffffffeg10/7efff6g17/7g19/eg131/bg51/bbbg",
  "165/b3fffff7efffffeg21/bg23/7feffffbg10/bfffffffefff77g12/efff7g53/7g23/7g11/7g175/eff",
  "fffeg46/bg10/bg24/beg16/bg16/eg47/7g11/7g11/6g12/bg16/bfffefffeg25/bfbg43/7fffff6fffff",
  "ffeg13/eg21/efff7g25/efeg31/6fffff7fffff7fff7g13/6fff7g15/efffefffffffeg23/efeg27/eg23",
  "/eg146/7ffffffffefffeg15/efefff7g25/eg27/7g17/7g15/efffffeg25/bfffff6g23/7bffbfffffff7",
  "g45/efff7g21/efffff7g33/ef7f6fffff7fefff6g17/6fff6g139/6fffffffffefeg11/efff7f7g27/7f7",
  "fff7b7fffff7fffff6g21/7bff"]

/-- Packed bitset 14 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask14 : Nat := sunMask% [
  "ffffff7g11/7g23/7g23/7g35/7g29/7fff7fffffffffefefffffffbfafff7f7f7g27/2b2fbf3b7g11/eg1",
  "6/bafffff7g13/7g15/bg11/bf3fff3f7g33/bfffff7g43/efffff7fffffffeg47/6g11/7f7fffffffff7f",
  "7g27/bg29/afffff7fffff7g23/3fffff7g35/ag45/bg23/7fff7fffff7g17/7fffff7g17/7g309/7f7fff",
  "7g19/7g75/eg24/bfffffbg16/eg289/eg39/7fefff6fefffffeg11/efff7g17/6g15/efffff7g176/bg17",
  "2/bbffffffeg27/bfbg21/7ffffffbafffffffffbfffffffefff7g13/efff7g15/6g37/7g15/7fff7fffff",
  "ffefffffff7fffeg11/7g153/7f7fffffffffeg23/eg15/7g17/bg11/7f7g10/b6g33/eg47/6g11/7g11/6",
  "g12/bg16/bfffefffeg25/bfbf7g41/7fffff6fffffffeg13/eg45/7f7f7fefffeg35/7f7g11/7ffffffff",
  "f6fff7g15/efffeg31/efefeg193/bfbbg28/afbg29/eg45/bbg134/eg15/efffffffffeg31/efffffffef",
  "ff7fffff7fefff6fffeg17/eg129/7ffbff7fff6fffffffffefeg13/7f7f7g27/7f7fff7b7fffff7f7g20/",
  "b6fff7bff"]

/-- Packed bitset 15 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask15 : Nat := sunMask% [
  "g18/7ffffffffeff7g11/7g32/eg35/efffffeg18/7g13/7fff7fbfffbf7fff7g28/b3fbffb3g25/bffbbg",
  "23/7g11/bg11/bf3fff3f7g33/bfffff7g19/3g37/efff6fef7feg37/efffffff7fffff7g11/7fffffff6g",
  "19/bg29/ag35/bg41/bg37/7fbfffbfbg27/7fffff7g23/7g289/6fffffeg33/7g31/efffff7g38/eg22/e",
  "g30/bg16/eg18/eg269/eeg41/eg11/eg10/effffffeg37/7fffffbfbaffffffffbg49/bg21/7g19/bg65/",
  "bbffffbbg174/6g16/eeg11/7g23/7ffffe7g16/effffff7g11/6g35/bffffeg41/abfaffbbfffffffeffe",
  "g14/ag147/7f7fffffffffeffffeefbg15/eg47/7g10/aeg16/bffffff7fffffffffefeffffe6g11/7ffff",
  "feg21/ee6g11/7g11/eg10/bffffff7fffffffffbfffffffeg27/bf7g41/7g13/eg11/efeg33/7g17/7g39",
  "/7f7g21/7g23/eg33/efeg22/eeg169/bffbg20/6fffefefafbg73/bfaag11/bg16/bg51/bffbg26/bffff",
  "fbfbg19/7g11/ef7fffffffeg39/efff6fffff7f6g23/efeg132/bffffff6fffffffffefefffef6g11/7g3",
  "4/b7fffff7g22/e6ffffbff"]

/-- Packed bitset 16 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask16 : Nat := sunMask% [
  "g136/7g11/efffffffbfefbfbf7f3g29/7fbfff7g65/bg11/bfffff3g31/bfffbfffff7g19/bg19/7g17/e",
  "g59/7f7g11/7fffffffeg19/3g17/efefffffffffafafffffffff7feg21/bfffff7g31/efffbfbg17/7g25",
  "/bg27/7g29/7g295/efefeg27/6f6g75/eg71/eg289/eg39/7feg11/eg15/6feg15/7g53/eg29/7fffffbg",
  "11/eg17/eg11/bg17/bg53/bg167/7fffffffeg53/eg27/7g13/efff7g11/7g77/7g169/7g11/efffffffb",
  "fbg13/eg15/7g17/bg25/6g15/3g17/ag59/3g11/6g29/3fffffffeg25/bfbfbg41/7g13/eg13/afbg83/7",
  "fffff7fffffffff7g13/7fff7g19/eg33/efeg195/7g27/efefefff7g41/7g11/6g17/eg19/eg33/6feg25",
  "/bfffffff7fffeg17/afffffff2g19/7g19/efefeg37/ef7f6fffff7feg17/efff6fff6g139/efffffffff",
  "efeg11/efffff7g35/7fffff7g31/"]

/-- Packed bitset 17 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask17 : Nat := sunMask% [
  "ffffffbffbbg13/bffbbg37/bfffbfbffbg36/bffffbbg16/77fffffffffefefffffffbfefbfbf7f3g25/b",
  "f7b3fbf737fff7f7fff776fffffffff77ffbfebag22/77g10/bbg11/bfffff3g19/bfff3fffffffbfffbff",
  "fff7fffff7ffff7fffff7fffff77fffff3g87/5g11/5f7fffffffffdg17/bfbg15/afafffffffffafafffd",
  "fffff5g19/2fff3fffff7f7fff9fffff6f6fffefffff6fffffef2fff9fbg17/6g25/bfff7g19/bffffffff",
  "b7fbg15/6fffff6g16/b7g127/bffbffffffeg25/bfffbfeg29/ag15/efffffefffffffeffbag25/efffff",
  "bfbg11/dfefbf9fffeg17/af7f2fbf3fbg15/7f6fffffffff7fffbfbfag25/efffffffeg21/efcg30/bfff",
  "fdg11/efffefeg11/dg258/7ffffffffefffefffffffeg29/ef7fefffffffefffefffffffef67efff6fefe",
  "f67g10/5g19/eg63/bbffff3f7fffff7fffcf6fffffffbffb3ffffb3fffffffffbbbg11/efefbfbfffffff",
  "efcfefffdg33/efbbafffdfffffffeg13/efffeg25/efffeg13/efffefffff7feg27/7fefff7fffff7ffff",
  "feg13/efff6fffff7fffffffffbbfffff7efffffeg21/bg23/6ffffffbfffff3ffffbfffffefefff77ffff",
  "6fffffffefff3g25/efffffeg11/eg29/efff7g11/7g17/7g31/7fffffffffefefffffffffefffff7f7fff",
  "6g23/7f7fff7g11/6f6fffffffffefffffe7ffff6f7fffffffffbffffff77fffffefffffefffffffbfbg29",
  "/7ffffffbg22/776fffffffbfb36g15/bbg16/ag41/7fffff7g11/3fffffefffff6g12/bfffffbg10/bfbf",
  "ffff6fffffffffefeg13/bfbfbg19/ag21/7g13/ef6g11/afbg11/bfffffffefffefbfffbfffffffafffaf",
  "ffdfbfefcg21/bfffffff3f6fff5g11/4fffffffffafbf2fff5g19/efffffffbfbbg12/eg27/efafbf9bff",
  "bfbbffffdg17/eg163/efffffffefefefffdfffefeg15/eg19/dg11/cg30/bffffffffeg25/9fffff4g24/",
  "bffbfbfffff5fffefefefffdfffff7fffaffbffff0g19/7g19/efcfefffff7g19/efffefff7fffef7f6fff",
  "df7fefff6fffffffef6fffefcf6fff4g138/76fffffffffefeg11/efffdf7g25/bf9b7fffb37fffbf7fffe",
  "76g10/7fffff7ffff9bff"]

/-- Packed bitset 18 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask18 : Nat := sunMask% [
  "ffffffbg139/efffffffffbfffffbg35/bg289/bg17/eg11/ag35/bg41/bg45/bg35/bg299/eg29/eg17/e",
  "g79/eg21/eg53/efeg575/bg167/bg35/bg23/eg23/eg11/eg161/eg11/eg11/eg41/eg11/eg11/eg131/b",
  "g17/eg159/eg35/eg35/eg17/bg11/efeg29/bg143/eg183/efeg87/eg59/bg11/eg67/eg27/eg11/eg23/",
  "efeg11/eg197/bg41/bfff"]

/-- Packed bitset 19 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask19 : Nat := sunMask% [
  "ffffffbffbg107/bg17/77fffffffffefffffffffbfefbfbf7f3g27/7b3fbf737g10/7eg40/7g11/bbg11/",
  "bfffff3g35/bg22/7fffff77g135/bg17/efefffffffffafafffffffff7g19/efff3fffff7g13/6fffffff",
  "ff6fffffff2fffbfbg17/6g25/bg51/6g23/7g259/eg23/bfbfffeg19/7fefff3fbg17/6fffffffff7g41/",
  "eg21/eg32/bg20/efeg270/7ffffffffefffeg39/7fefffffffefffefffffffefffefffffffef67g10/7g1",
  "9/eg125/efffffbg11/eg39/bbg12/eg17/eg135/bbfffff7ffffffeg21/bg23/6ffffffbfffff7g12/eff",
  "fffffff6fffffffefff7g77/7g29/7g157/efffffeg46/bg36/eg15/bbg16/ag47/7g36/bg16/bfffffffe",
  "fffffffffefeg13/bg59/ef7g11/afbg19/efffffbfffbfffffffbfffffffffbfefeg29/3f6g29/6fff7g1",
  "9/eg87/eg173/efeg88/bffffffffeg31/6g24/bffbg11/eg13/7ffffffbffff2g19/7g21/efffffff7g23",
  "/efffffffef7f6fffffffefff6fffffffff6fffffff6fff6g139/efffffffffefeg11/efffff7g27/bf7ff",
  "fff7g11/6g21/bfff"]

/-- Packed bitset 20 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask20 : Nat := sunMask% [
  "g70/bg41/bfffffbg17/7g19/bfffbg33/7f7fbg15/7fffffffff7g31/7g11/bg11/bfffff3g23/bffffff",
  "fbfffbg11/7g23/3g129/bg17/efefffffffffafafffdfffff5g19/bfff3fffff7g17/efffff7fffffffaf",
  "ffbfbg17/7g25/bg35/bg15/6g283/eg19/dfffbf9g23/7fafff7g19/6fffffffff7fffbg29/efffffffeg",
  "59/dg11/efffefeg283/efffffffeg31/7fefffffffefffefffffffefffefff6fefff7g11/7g89/7g11/cf",
  "eg27/bg13/efffbfbfffffffefcfeg39/bfffffdg21/efffeg25/efffeg13/efffefffff7g29/7feg15/eg",
  "13/efff6fffff7g23/eg45/6g25/efffffffff6fffffffefff7g77/7g11/7g17/7g151/7fffffefffffeff",
  "fffffbg71/bfff6g15/bg17/ag47/7g11/3g11/6g165/bfffbfffffffbg43/bg17/7fffffffffbfff3fff7",
  "g29/bg47/bg11/dg17/eg179/dg41/dg11/cg39/eg59/bg11/efffeg13/ag27/7g19/efcfeg33/7fffef7f",
  "efffdf7fefff7fffffffff6fffefff6fff6g149/efeg11/efffdf7g39/bf7g27/bfff"]

/-- Packed bitset 21 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask21 : Nat := sunMask% [
  "g10/bg59/bg41/bfffffbg17/7g19/bfffbg31/bfff7fbg15/7g41/7g53/bg11/bg11/7g23/3g147/efeg1",
  "1/efffdfffffdg59/efeg23/7g25/bfff7g31/bg15/6g151/bg71/ag15/eg17/ag25/eg19/dfffffdg25/e",
  "g23/6g127/efeg469/7g17/bfffff3g139/efffeg17/efffff7g29/7feg15/eg13/efff6fffff7ffffffff",
  "fbg13/eg45/eg23/eg11/efffffffeg153/eg11/eg11/eg41/eg11/efffffefffffeg19/7fffffefffffef",
  "ffffffbg75/6g15/bg17/eg65/eg157/bfffffffefffeg13/bg13/eg21/bfffffffbfeg25/afbf2g47/eg2",
  "7/efafbfbg29/eg179/dfffffeg87/eg59/bg11/eg17/ag27/7g21/cfeg37/efffeg19/efefffefcf6fffe",
  "g243/"]

/-- Packed bitset 22 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask22 : Nat := sunMask% [
  "777f7f666efeffffff666eeee76e6eeeefee666efe76ee6ef77f7f777f7f76ef6e66ef6ee66e6e666f6f66",
  "6e6e66fe6f666fff6e6f6e66fe6eee6fef333f33f373fb333333bbbfbbf7f77ffbbbff3733b377777f77f7",
  "7ffb7333fffffff7ff77f333333f333fffffff73f733777f7ff77ff733f3b3b3fbb33fbf33666ffe222f2f",
  "333fb3a32fa2fffffff62fb232ff22666f66bbfffb2a2f32ffffffa22f2f226f2f222f2e62ff22ffffffe6",
  "6f6f26ffa2ffffff333f33ffffff223e23262ea3ff2f2baaaebb662eb33f2e33666e67337f33ffffff66ff",
  "67a22e63222f2f666e6fffffff6f6f6f6fff6722fe23b33f33333fff3723fa2323fa2b23faffffffebabfa",
  "27a3fa3333fa67f7fe3377fb2327fa777fffa323fa2323ffa32ffe67fffe776ffeef6ffe67f7ffa32bfab3",
  "3f733f3ffbbbbbbb3333b3ffffffbbbbbb3737bfb33333ffffffbbfbbbf33b3377ff77f77777fbbbbff333",
  "3b73ff3f7f7f77ffffff33f333b33b33bbfffbaafffaaaffaaaaffaaebffaaaaffaaafffbabaffabffffff",
  "bbffbbaaffabffffffaaffaaaaffafbaffeeeeffeeeeffeeeeffefffffffaaffeg128/66ffef66e77f76ef",
  "6f76f76feeefef76ef6f67e76f77e7ef7ff77feeffffeef76f66e77f66f7ff77f7ffefe76f66f76f66f76f",
  "6fff7f66ef63f7f332262fbfeeaab227fbfb3f2a7aaeefb2662b33262a3666667337333fa6f23666f67a26",
  "22f62632f6667ffffffff666f77666ff72ff223a26a2g121/333f33ffffffaf22622222a2f73333ffffff2",
  "e26ba322222eeeeeeffffff223322666f6ea222a62f232ffffffff2f622666f6f66ff6662f222fa2a223b3",
  "f332f2fffa22f222226f2a332a2abffaa262af233f3f366666633733322f3f2667f67e222222f232f22222",
  "a62f62fe67f6e666f66ffffffe66e6633bff32236faa233f22e3ff2a332f6fabefaf633f23f32f2f676f63",
  "3f3f3f23bf2667ff6a232f222b3ffbabafaffffffef7ff66f7ff632f2f6af3af2333fffbbbbfb3333f3333",
  "3f3b333f3ffffff3733f73333f3ffffff3bf3f33333f7f77fffb333f73733ff3f33fb7ff7fbffffff777ff",
  "7f3f3f3g134/22fafaff26f262a2ffa2a6fafaaaf622b2f2a232f6e666f373f3fa232af67f76f222a2ff23",
  "2ffaaaaafff6a2f77f7ff66ff6f2f222f23af2b3ff33f666fea26232a262a3a3f622faeaaaa66fb3b2622a",
  "e66666ffffffa26f22e76f6effffffa2f32ff262afe2f623e66f66f76ff6a6f2a2e66e66g120/333f3332f",
  "2fa3222327a22bfbfa232faeaba3672b2322332f6f6f63f7333f22332767f76ffffffbaabbf3222fafffeb",
  "a766f767f6f7632f27ffafabaf77f77f262fbf2622ff262aff773b3faeaabf762b3f26263f67667f3f333f",
  "b733bffffffff6223ff676ff2662bf2ff23f66f6ff66ff7fffffff27b23bbbfbf2226ff22262e2626eag12",
  "/2626fa33377b66e66e33773baaafaaf66f6faffeaa22272f22262a62ff2a66ff7f666f6e37f73be6ef6e3",
  "fff732f6afaff22632f22e2ef23e2affbea2f32ff3ff262efeeef3f73733f3377ffefeeaf22f2ffffff2ff",
  "26a6fff62ffffff6f6f666ff666af2a76333f3f2222fe666666ffffffef22a6aafaae373fb73333376f666",
  "6ff7337222fa6efeffeaff2262f2b2f62222ef2f66ffffffff66f66f2f2f6e22a263bff3b22ffff22ff262",
  "2ffa2f7ff33aaffae2effb232ff2a6fff6733ff3322ffa266ff66ffffffaaffaf62ff2a6bff227fff6e66f",
  "f6f62ff26a2ff22ffffff2222fa222322aaaaaae76f67aaafaae722b2feeeee66667633737322632aef6f6",
  "6a2622222732f6f666f72f622666fe6g12/a22a26g12/2f226222a2aae32262baaaaa262bb232a2226667e",
  "63373332f23f266ff66a2f22633b37fa2322a73ff336f6f6e666f6632ff2fb3fb33bfbfbbf6a2fe26af222",
  "ea6a2a7a222aeaaaa36e2f237a2a266e6e637f33326f3226fef66ffffff26a33f26aa6a66ff6666ef666ee",
  "f6626f222a7aa2ff73f737f23fa6f23226627afffffffeeebaaeeabbaffabfaefffee777333eeafaf666f6",
  "6e62322662f2f66237e66f76266ff66ffffff66f322e62b2f337f3b336bfa236a2a236aaea36b2aebeaeaa",
  "76aba7f6e6effffff33fb3f2f6b6affffffe36f2b236b2f236a3a6bfe2ag12/23fa2ab37bbf"]

/-- Packed bitset 23 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask23 : Nat := sunMask% [
  "777f7f666efeffffff666eeee76e6eeeefee666efe766e6ef77f7f777f7f666f6e666f6ee66e6e666f6f66",
  "6e6e66fe6f666fff666f6e66fe6ee66f6f333f33f333fb333333bbbfbbf7777fbbbbbf3733b377777777f7",
  "7ff37333ffffff777f77f3333333333fffffff73f733777f7ff77ff733f333b3fb333f3f33666ffe222f2f",
  "333fb3a32f22fffffff62fb232ff22666f66bbfffb222f32ffffffa22f2f222f2f222f2a62ff22ffffff66",
  "6f6f22ff22ffffff333f33ffffff222e23222ea3ff2e23aaaebb262eb33f2e33666e67337f33ffffff66ff",
  "67a22e23222f2f666e6fffffff6f6f6f6fff6722fe23b33f33333ffb2323fa2323fa2323faffffffababfa",
  "2723fa3323fa67f7fe3373fb2323fa777fffa323fa2323ff2323fa67f7fe676ffe6f6ffe67f7ffa32bfa33",
  "3f333f3ffbbbbbbb3333b3ffffffbbbbbb3733bf333333ffffffbbfbbbf33333777f77f77777bbbbbff333",
  "3b73f73f7f7f77ffffff33f333b33b33bbffbbaafffaaaffaaaaffaaabffaaaaffaaaeffbabaffabffffff",
  "bbffbbaaffabffffffaaffaaaaffafaaffaaeaffaaeeffeeeeffefffffffaaffag128/66efef66e77f66ef",
  "6f76e76feeefef66ef6f66e76f66e76f7ff77feeffff66f76f66e77f66f7ff77f7ff6fe76f66f76f66f76f",
  "6ff77f66ef63f7f332262fbfaeaab226fbfa3f223aaeafb2662b3326223666667337333f26f23666f67a26",
  "22f22632f6666ffffffff666f77666ff72ff223a26a2g121/333f33ffffff2f22222222a2b33333ffffff2",
  "622b2322222eeeeeeffffff222322666f66a222222f232ffffffff2f622666f6f66ff6622f222f22a22333",
  "f332f2fff222f222222f2a32222aaffaa2622f233f3f366666633733322f3f2666f67a222222f232f22222",
  "a62f62f666f66666f66ffffffe66e66333ff32232fa2232f2223ff2a332f2fabafaf632f23f32f2f676f63",
  "373f3f233f2667ff6a232f22233ffaabafaffffff6f7ff66f7ff622f2f2af3af2333fffbbbbfb3333f3333",
  "3f3b333f3ffffff3733f33333f3ffffff33f3f33333f3f77fffb333f33333ff3f33fb7ff7f3ffffff777ff",
  "7f3f3f3g134/22faf2ff22f222a2ff2222fafaaaf622b2f22232f66666f373f3f22322f66f76f22222ff23",
  "2ffaaaaafff622f77f7ff66ff6f2f222f22af2b37f33f666fea26232a262a3a3f222faeaaaa66fb3b26222",
  "e66666ffffffa26f22e66f66ffffffa2f32ff2622be2f623e66f66e66ff6a2f222e66e66g120/333f3332f",
  "2fa3222323222bfbf2232faaaba3622b232223276f6763f7333f22332766f76ffffffbaabbf3222fafffeb",
  "a766f767f6f7632f23fbafabaf77f77f262fbf2622ff262aff37333faeaabf662b3f26223f66667f3f333f",
  "37333ffffffff6223ff676ff2622bf2ff23f66f67f66ff7fffffff26b23bbbfbb2226ff22262a2226aag12",
  "/2626fa33373b66666e33773baaafaaf66f6faff62a22272f22262a62ff2a66ff7f666f6e33f73be66f6e3",
  "fff732f22faff22632f22e2af2262affaea2f22ff3ff262efeeef3f73733f3373efefeeaf22f2ffffff2ff",
  "26a6fff62ffffff6f6f666ff666af2a72333f3f2222fe666666ffffffaf2226aafaae373fb73333376f666",
  "6ff7337222326efeffeaff2262f232f22222ef2f62ffffffff66f66f2f2f6a22a2633ff3322ffff22ff222",
  "2ffa2b3ff33aaffaa26ffb232ff226fff6733ff3322ff2266ff66ffffffaaffaf22ff2a62ff2266ff6666f",
  "f6f22ff22a2ff22ffffff2222fa222222aaaaaae76f67aaafaa2622b2feeeee6666763373332223226f6f6",
  "6a2222222232f6f666f62f622666f66g12/a22a22g12/2f22222222a2a32222aaaaaa2622b232222266666",
  "63373332f23f266ff66a2f22233333f22222a73ff336f6f66666f6622ff2fb3fb33bfbfbbf6a2fa26af222",
  "6a2a2a7a222aeaaaa26a2f236a22266e66637f33326f3226fef66ffffff26a33f26a22a66ff6666ef6666e",
  "f6626f222a6aa2ff73f336f23fa6f23226623afffffffeeabaaeeabbafeabfaeeefee777333eeafaf666f6",
  "6e62322662f2f66233a66f72266ff66ffffff66f322e62b2f337f3b236afa236a2a236aaaa36a2aabeaaa2",
  "76aba7f6e6effffff33fb3b2f6b2affffffa36f2b236b2f236a3a63fe2ag12/23fa2ab37b3b"]

/-- Packed bitset 24 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask24 : Nat := sunMask% [
  "7f7fff7ffeffffffff7ffeg10/efffffeeg14/7f7fffffffff7fefffff6eff7f6fffff6eg10/6fffffefff",
  "7fffffff7g123/3fffbf6fffff7fffff3g21/bf3fffb76ffff7bffffbg18/2fffff3g17/efffff6g13/7ff",
  "7g12/7ffff7g18/7f7ff77f7f77g12/7ffff7ff7g21/7f7f7fffffff7ffff7ffffff3f3fff3ff3ffffffff",
  "3ffbffffffffeffbffbfabff3f3fff7fffffff77g16/33ff6f67ffefffffefffff7fffffefefff6ff7ffff",
  "2g380/7fffff7g20/7ff7ff7fffffff77g10/77fffff7g16/77ff7f77g11/7ff7ff7ffffff7f7ffbfffeff",
  "3g11/bfeefbffffff3ffff7ffffff3f7fffffffff7f6ff7fff2ffff63ffffefffffffff7f6ff7ffefff3ff",
  "fffff6eg122/3f7f3bg10/7f3ffbg14/bfffbf3f7f3g19/7f7f7fff73bf7g14/77g16/73ffffbbbg16/eff",
  "ffeg12/efffeg31/eg23/efffffffffefefffffffffeeffffffffeffeg13/7fffffffffeg16/7ff77ffff7",
  "g27/effffffffeg11/7g11/3f7fffbffffbffffff3ffbf3g15/bff3ffff7ffffff3ff3fbg15/bffffffff7",
  "ffbfbg23/3g134/32ffffff67fffag22/bef7ffef6g15/7f77fff2a7ffa3ffffafffffffefff7f7fffefff",
  "fff76fff7ff7ffffffff76fffffef7effef7ffffffffeeg11/e6fef6f6g15/ef6fffffffefffffff66g16/",
  "efffeffff7g138/7fff777g13/eefffffeg13/77f77f7g24/7f77ffffffff7fff77ffefff7ff77ffffefff",
  "f7g18/ag10/eaffffeaffff7g12/3g16/67g10/66g10/eg21/bfffbfff76ff7ffeef7ffffbg18/bg11/3f7",
  "77bffffffffeffffffffbffffff2fee7b6fff6fffffffefffefffffffffef7f7fff776ffefffffe67fffff",
  "7g24/efffef7f777g15/76ffffffff6ff67f6fffe7g10/ef6fff77ff7effffffff6fffff7fff67g12/efff",
  "eg13/6fff67ffff77g18/6fffff6fff7g17/effffff7ffff77g126/afbeffffffffaffaffffffffafafbff",
  "faag14/bffbg16/eefffffbfffffeg28/bag124/bffbg15/efbffffffffaaebfffaffffbeeg10/37bfffff",
  "fffeg12/3ffffaa7bffff6fffefefffefefffffefffab7g121/bf7f7f7f7fff7fff6f2ffeffffffffefefe",
  "fffeeff7f7e6fffffff3g19/7f7f7fffffafffff6g17/7fff7fff7fff"]

/-- Packed bitset 25 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask25 : Nat := sunMask% [
  "7f7fff7g11/7ffeg32/7f7g17/eeffff7fffff6eg10/6g17/7g127/bf7fffff7fffffbg23/7fffff7ffff7",
  "bg29/3g53/7ffff7g18/7g23/7ffff7g24/7f7g14/7ffffffff3g53/7g17/bfffff7g23/eg11/ag380/7ff",
  "fff7g34/7g36/7ff7f77g11/7g12/7ffffbffffff3g23/3g11/3f7g18/2ffff63g16/6ff7ffeg11/7g123/",
  "bfffbg41/bg28/bbg35/bg23/eg53/eg33/eg11/eg26/7g30/7g65/7f7g15/7ffbf3g18/7g11/7g20/bfff",
  "fffff7g28/7g135/6fffffff7fffeg49/7fff6ffffe7ffffeg11/7g17/7g12/6ffffffffeffef7g22/efef",
  "7g19/6fffffffefffffff76g25/7g248/7g18/ag35/3g16/e7g10/66g10/eg21/bffffffff6ff7ffeeg25/",
  "bg11/7f777fffffffffeffffffffbffffff3fff7b7g11/eg13/efff7fff77g17/7g24/efffff7f777g16/7",
  "g12/7f7ffff7g16/77ff7fffffffff6fffff7fff67g30/6ffff7ffff7g19/eg34/7g132/ag11/affag52/e",
  "efffffbfffffeg209/77g22/7ffffbf7fffff7fffffeg11/efffbg123/bf7f7f7fffff7fff7f3g23/7g11/",
  "3g21/7fffffffbg27/7fffffff"]

/-- Packed bitset 26 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask26 : Nat := sunMask% [
  "fffffffffeg22/eg23/7g11/efffff7effff7fffff6g11/6g17/7g123/7fffff6g11/3g28/76ffff7bg29/",
  "3g23/7g58/7g18/7ffff7g24/7f7fffffffff7ffff7ffffff3fffff7ff7ffffffff3ffbg34/77g16/33ff7",
  "f77ffeg11/7g11/6fffffff6g380/7fffff7g23/7g50/7f77g11/7ff7ff7ffffff7ffffbffffff3g13/eeg",
  "13/7ffffff3f7fffffffff7f6ffffff2ffff63g16/6ff7ffffff3fffffff6g123/3fff3bg10/7g49/7f7f7",
  "fff73bg16/77g17/bg23/eg17/eg35/eg72/7g26/7fff7g53/7g11/7g20/bf3g23/7ffffff3g29/7ffffbg",
  "23/3g135/6ffffff77g29/7ffeg19/77fff6e7ffe7ffffeg11/7g13/6fff7ff7fffffffff6ffffffffefff",
  "f7fffffffffeg12/efff7g19/6fffffffeffffffffeg20/effff7g159/eg107/bg11/eg23/3g17/7g11/6g",
  "32/bffffffff6fffffeeg51/effffffffbffffff2fee7bffff7g21/efff7fff77effeffffff6ffffff7g24",
  "/efffff7ff7g16/76g14/7ffff7g12/6fff77ff7fffffffffefffffffff67g12/efffeg13/effff7g24/7g",
  "34/7fffff7g417/7g23/7ffffff7fffff7fffefeg11/eg127/bfff7f7fffffffff7f3g35/3g19/7f7f7g41",
  "/"]

/-- Packed bitset 27 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask27 : Nat := sunMask% [
  "ffffff7ffeffffffff7g13/eg21/7g11/7fefffffffff7fffffffeg11/eg147/6g11/3g29/6fffffbg23/a",
  "fffff3g23/7g59/7fff7g43/7fff7fffffff7g17/7ff7ffffffff7g38/7g16/b3ff6fefffefffffefffff7",
  "g11/6fffffffeg433/7g29/7g25/7g11/3g35/3g11/7feffffff2ffffeg15/7fefffffffff3fffffffeg14",
  "1/3ffbg24/7g19/7fff7ffffbbf7g15/7g17/bfffffbg35/eg35/eg23/eg21/eg57/7g53/7g32/bg226/b6",
  "g35/eg24/7ffff6afffffffffafffffffeg17/6g16/6g23/eg11/e6fffff6g17/6fffffffeffffffff6g20",
  "/eg149/7g38/7g29/7ffffffff7g44/bg10/eeg23/3g29/6g10/eg30/eg44/bg13/eg15/afeeffffffeg21",
  "/efffffffffeffeg38/efffff7ff7g17/6g11/7ff6g17/6g17/eg23/efffeg13/efffeg25/7g39/7g393/e",
  "eeg10/eeg10/7g10/eg19/7fffff6fffefeg11/efffeg129/7g11/3g27/7fffffff3g21/7f7fffffbg35/"]

/-- Packed bitset 28 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask28 : Nat := sunMask% [
  "ffffff7g11/7g20/eg14/7g20/eg11/eg158/7g11/bg21/bf3fffbf7fffffbg29/3g77/7g57/7g57/affff",
  "fbg29/bg29/eg11/ag421/7g35/7fffff7g25/7g11/3g35/3g20/2ffffe3ffffeg11/efffffeg12/eg258/",
  "eg21/eg31/eg23/efffffffffeg11/eeffffffffeffeg44/7g32/eg50/7ffbg17/bff7g11/7ff3g17/bg17",
  "2/b2ffffff7ffffbg22/bg25/7ffff2afffffffffafffffffefffff7g10/76g16/effffffffeg27/7fffff",
  "6g17/6fffffffeffffffffeg168/7f7g20/eg17/7g29/7g12/7g10/77ffffeg23/bg35/3g16/e7g10/e6g1",
  "0/eg30/6fffffeeg25/bg11/bff77fffffffffeg19/7fffff6fffffffeg13/efffffffffeffeg38/efffef",
  "7ff77g16/6g11/77f6fffeg17/7ffffeffffffffefffffffff6g31/efffefffff7g59/7g127/afbfffffff",
  "ffaffbg16/aag14/bffbg16/eefffffbfffffeg28/bag168/eg10/77g22/7ffffee7fffff6fffefefffeff",
  "fffffeg133/7fffffffff7f3g23/7fff7fffffff3g21/7fffffffbfffff7g21/7fffffff"]

/-- Packed bitset 29 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask29 : Nat := sunMask% [
  "7ffffffffeffffffff7feg11/eg11/eeffffffff7f7fff7fffff7fefffff7fff7f7fffff6g11/eg17/6g12",
  "3/7ffff76g11/3fffffefeg20/76ffff7bfffff7g17/3fefff3fafff6g17/7g29/7f7g26/77f7f77g20/3f",
  "73g18/7fff7fffffff7fffb3ff3fb7fffffffff7g10/73g22/77g10/77ffff7fffff7fffff33ffff7fffff",
  "bg29/7g129/ag11/affffbefffag17/efffffffbffffbffffeg11/efbg11/efffefffffeg159/6ff7ff7g1",
  "7/7ef7ff7g11/effffffff7fffef7g23/7g11/7ff6ff7ffffff7ffffbffffff3f7ffffff2ffffeeg11/7f7",
  "ffffff3f77ffff6fff7f6ffffff2ffff6g15/7feff7ffffff3ffbffff6g141/7fffffff7f7g15/6f6fffff",
  "efffffff7fffff7f7f7fff7bbf7g15/6g16/bafffefabg21/7fffff6efffffeg17/effffbg29/2ffffffeg",
  "23/efffffff7fbg11/7ff7ff3g17/7ff7ff7ff77ffff3ff7fff7f7ff7ff3ff3ffbfffffbffbg18/7ffffff",
  "f3ff37fffffbffffbfffffffffbf3g21/7f7ffffffbffffb7f7g14/7ffffffbffffbg23/7g134/b6g10/67",
  "f7g20/e6f7ffff6fffffffff7f6fff7f77fff6a7ffafffffafffffffeg17/7fff7ff7ffff77fff6fffffff",
  "faf73f3eff62ffffeg11/66fffff67ffffffefff6fffff6fffffffbffffffffag20/effbf3ff7feg127/7g",
  "11/7ffffffff6fffffeg11/7f7fffff77ff7f7g27/7ffffffff7ffff7g22/77g14/63ffff7fffffeeg18/7",
  "ffff3ffff7g11/7677ff6fffff76fbffff77ffeg19/33ffffffffbfffffffffefeg39/efefefffeg11/eff",
  "fafaefbffffffeg19/efef7fffff6ffeg13/7eg29/7f77ffff7g11/76g11/7ff6g17/6ffff7ff7ffffffff",
  "feg21/efefffeg13/efffe7ffffff6g17/7g14/7g19/7ffff677fff7f7g16/bg22/6f7fff77fffffbeffff",
  "f7fff67ffffffbfffffefff7befffef7fff7fffffff6fff67ffff27g260/e7ffffff6g15/e6eg10/7fffff",
  "f7fffeg19/7fffff6g17/6fffef6fffff7g13/6f6g11/efefffffffffefffefffef7f7g17/7fff7fffffff",
  "ff7f6fffff7fff6fffffff6fff6fff7f7fffffff3g11/3f6fffff7fffffeeg10/6effffffff3fffff7g17/",
  "7g41/"]

/-- Packed bitset 30 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask30 : Nat := sunMask% [
  "fffffffffeg22/eg23/7g11/efffff7fffff7fffff6g11/eg17/6g123/7fffff6g11/3g28/76ffff7bg23/",
  "3fefff3fag21/7g29/7g28/7g48/7g11/7ffffbff7ff7fffffffff7g11/bg23/7g10/77g16/3fffff7g35/",
  "7g386/7ff7g18/ef7ff7g20/7fffeg25/7g11/7ff7ff7ffffff7ffffbffffff3ffffffff2ffffeeg11/7f7",
  "ffffff3f7fffffffff7f6ffffff2ffff6g15/7feff7ffffff3fffffff6g149/7g19/7g19/7f7f7fff7bbg1",
  "7/7g17/bfffffbbg27/eg98/7g16/7g23/7g60/7g11/7g20/bfbg21/7f7ffffffbffffbg24/bg28/7g134/",
  "b7g13/7g21/7f7ffff7g17/77fff7bfffbfffffbg25/7fff7ff7fffffffff6ffffffffaffbf3fff6fffffe",
  "g11/66fffff67g16/6fffffffbffffffffag20/effff3ff7g150/6fffffeg11/7f7fffff77ff7f7g27/7ff",
  "ffffff7ffff7g39/bg11/eg23/3g17/7g11/6g116/bffffbg30/7fffff7g16/7g30/7ff7g16/76g14/7g17",
  "/6ffff7ff7fffffffffeg23/efffeg13/efffe7g24/7g34/7ffff77g405/7eg10/7g10/eg19/7fffff7g17",
  "/efffff7g127/7g11/3g26/effffffff3g23/7g41/"]

/-- Packed bitset 31 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask31 : Nat := sunMask% [
  "g56/7g11/efffff7g11/6g11/eg17/eg129/eg11/bfffffefeg21/efffffbg25/efffbfeg51/7f7g27/7f7",
  "g23/3g21/7g11/7g85/3fffff7g419/7fffff7g18/effff7g24/eg40/efffffffff7g11/3f7ffffff2g26/",
  "3f7fffffffff7f6ffffffaffff6g15/7fefffffffff3ffbffffeg149/7g39/7f7fffff7bg35/bffffffbg8",
  "8/eg98/7g41/7g17/bg14/bg23/7ffffffffbg194/7g11/7g23/7g29/7g53/6ffffffffbff3ffeff6fffff",
  "eg11/6efffffeg17/eg16/ag23/bg134/7g20/6fffffeg11/7ffffffff7ff7g82/73ffff7fffffeeg23/3g",
  "28/76g10/eg19/bg85/bg35/7g23/eg29/7g19/7g33/6g17/eg23/efffeg13/efffeg67/7fffff7g39/ef7",
  "g21/eg25/7g21/bg379/7f7g11/eg15/efffef7f7g17/7g33/6g17/7g11/3f7g11/eeg11/effffffff3g65",
  "/"]

/-- Packed bitset 32 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask32 : Nat := sunMask% [
  "fffffffffeg34/eeg22/eg17/eg159/eg11/bfffffeg23/efffffbg23/bfefffffeg109/7g19/7g11/7g20",
  "/7g11/3g23/7g28/b3g170/eg11/bfffffeg21/eg17/eg11/efbg206/eg16/eg12/eg62/3ffffffff2g26/",
  "3ff7ffffefff7feffffffaffffeg15/7g11/3g191/7g15/bg17/7g23/bg22/7g35/bg29/2g38/7g59/7g41",
  "/7g56/7ffffffffbg194/7g11/7g23/7g18/7fffff7ffff7bg47/7ffff6ffffffffbff3ffeff6fffffeg11",
  "/66fffff6fffffffefff6fffff6fffffffbffffffffag23/bffffffeg127/7g20/6fffffeg11/7ffffffff",
  "7ff7g66/7g16/3g10/eeg18/7ffff3g18/7g10/6g10/eg19/3g61/efefefffeg11/eg15/eg21/eg25/eg83",
  "/eg41/eg17/eg44/7g524/7g13/efefffffffffefffefffef7g23/7g29/6g17/7g11/3g13/eeg10/eeffff",
  "ffff3fffff7g59/"]

/-- Packed bitset 33 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask33 : Nat := sunMask% [
  "fffffffffeffffffff7g13/eg21/7g11/7fefffffffff7fffffffeg11/eg17/eg129/6g11/3fffffeg23/6",
  "fffffbg23/3fefff3fag21/7g59/7fff7g43/7fff7fffffff7g20/7g11/bg23/7g11/7g16/b3g449/eg29/",
  "eg50/7g11/3ffffffff2g17/7ffffffff3g11/7feffffff2ffffeg15/7fefffffffff3fffffffeg141/7ff",
  "fffffff7g47/bf7g15/7g23/bg88/6g38/7g19/bg27/7g25/bfffffbg21/7g17/bg14/bg23/7ffffffffbg",
  "29/bg163/b7g35/7g24/7ffff7bfffbfffffbg25/7g16/6ffffffffbffbffeff62ffffeg11/66fffff6g17",
  "/6fffffffbffffffffag20/eg158/6fffffeg11/7ffffffff7ff7g29/7ffffffff7g44/bg10/eeg18/7fff",
  "f3g18/7fffeffffff6g10/eg19/7fffffffffbg59/eg15/ag31/efffffffff7g17/eg29/7g35/6g17/6g17",
  "/eg23/efffeg13/efffeg25/7g14/7g24/7g389/6g16/6eg10/7g10/eg19/7fffff6g17/6fffeg35/efeg1",
  "3/efffeg37/efffffffffefffffffefffeg13/7g11/3g13/eeg11/effffffff3g23/7g41/"]

/-- Packed bitset 34 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask34 : Nat := sunMask% [
  "ffffffeffeffffffff7fffffefeg27/7g11/7fefffffffff6fffffffeefffffeffeg14/effffeg21/bffff",
  "ffff77fffbbg11/77f7fff7ffff3bg16/73f7fff3fffffff7ff73g13/3ffbbffffbbfffffff6g11/3fffff",
  "ag23/6fffffbfffff7fbg15/afffffbfffff6g17/3g37/ef6g25/7g20/e6f7fff7g13/7fff6fffffff7ffe",
  "6g16/7g11/7g10/bbg11/7g28/b7g62/3g11/bfffbg10/77g15/bf3f7fff7ffff7g18/bf7fff7g17/3ffff",
  "fffeg11/bfffffefffbfafffag25/afffag11/efafffbfffffefefffefffffeg147/eg19/7g17/7fffff7f",
  "ffffffffeg12/e7fffff7g10/effffff7g37/3ffffffff3bg19/7fffff3ff7bfffff3f7fffffbff73f7fff",
  "3f7g11/7g11/3fff3ffffbbg139/3fffffffff7g21/efefffffff7fff3fffefefbfffbf7fff3g11/2f7fef",
  "6g17/afffffffffeg12/7g28/ef6ffffbbg15/bf2fffff3ffff2ag11/eg15/ee6fffffff7ff7ffffffff3f",
  "ffffbfbfffffbg12/7ffffffff3fffffffbfff7fffffbfb7ff3fffffbfbg21/3fffffffbg48/7ffffffffb",
  "ffbffbg11/bfffff7g170/7g11/7g23/7ffffff7g11/7fffff7ffff7g17/7g18/7g16/6ffffffffbff3ffe",
  "ff72ffffag11/77fffff6fffffffafffffefff6fffffffefff7ffffaag19/affafffffeeg127/7ffefffff",
  "fff7ff7fffff67ffffeg11/77g10/7ffffff7f7g50/eg23/3ffffffbfffeag18/7ffff3ffffffbg11/3fff",
  "ff7ffff6bfffffffffeg18/b3fffffffffeeg40/efefbfffbfefefafffefefffffffafffffbfffafffffef",
  "eg19/efeg25/eg29/bg17/ag11/7fffff6g17/6g35/eff7ffaffbag10/77fefefefffffffafafag13/3fff",
  "7g10/76g16/bffffab2g369/e6ffffffff7ff7ffeffe6fffeeeg10/7ff7fffff7ff7ff7fff7fefefefffff",
  "ff6fff7f7feeefefff6g13/6fff6fffeg11/efffffffff7ff7ffffffffefebag13/efffef7g17/efb7ff7f",
  "ffbfffffff6ff7ff7fffefffffff6ffbag13/7fefffffffff3ffbfffffbffffeag20/3ffbff3feg15/3fff",
  "ff3feag20/7ffefffffbff"]

/-- Packed bitset 35 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask35 : Nat := sunMask% [
  "fffffffffeffffffff7g35/7g11/7fefffffffff7fffffffeg24/eg134/6g11/7fffffeg29/bg23/afffff",
  "bfffff6g17/7g107/7fff7fffffff7g20/7g11/7g23/7g28/b7g114/7g23/bfffff7g287/7g46/eg24/7g3",
  "7/3ffffffff3g26/3g11/7ffffffff7ff7fffff7g11/7g11/3g149/3fffffffff7g31/7g15/bf7g15/3g23",
  "/bg22/7g35/bg16/bg12/2g28/efffffffff7ff7ffffffff7fffffffbg18/7ffffffff7g31/bg21/7fffff",
  "ffbg48/7g11/bg191/7g11/7g23/7g18/7fffff7ffff7g36/7g16/effffffffbffbffefff2ffffeg12/7ff",
  "fff6fffffffefffffffff6fffffffeffffffffag20/affeffffffeg139/7ffffffff6fffffeg23/7g83/3g",
  "10/eeg18/7ffff3g18/7g10/6g10/eg19/3g61/efefefffefffffffffeg15/eg21/efeg25/eg59/7fffff6",
  "g17/6g35/efffffefffeg10/7ffefffefffffffefffeg13/7g14/7g24/6g382/7ffffff6fffeeeg10/7g11",
  "/7ffffff7fffeg25/6g17/6fffeg11/eg21/efefeg13/efffeg21/bg15/efffffffffefffffffeffbag13/",
  "7fefffffffff3g13/eg21/3fffff7g17/7g41/"]

/-- Packed bitset 36 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask36 : Nat := sunMask% [
  "fffffffffeg44/7g11/7fefffffffff7fffffffeg159/eg17/eg23/efffffbg23/ag29/bg140/7g11/7g23",
  "/7g28/b7g138/bg31/eg11/bfffffefffbfeg33/eg11/efag169/eg53/eg12/eg62/3ffffffff3g26/3ff7",
  "ffffffff7ffffffff7ff7g17/7g11/bg159/7g31/7fffffffefffffffbf7g15/7g23/bg22/7g30/7ffffbg",
  "29/2g30/7fffffff7g11/3fffffbfbg39/7fffffffbg11/bg29/bg48/7ffffffffbg194/7g11/7g23/7g18",
  "/7fffff7ffff7g53/6ffffffffbff3ffeff73ffffeg11/77fffff6g17/6fffffffeffffffffag23/afffff",
  "feg127/7g20/6fffffeg11/7g11/7g83/3g10/eeg18/7ffff3g18/7g10/6g10/eg19/3g61/efefefffefef",
  "ffffffag15/efeg21/eg25/eg83/eg35/efffffeg14/7ffeg11/eg32/7g514/efffffffff7g13/efeg13/e",
  "fffef7g23/7g29/eg17/7fefffffffff3g13/eeg20/3fffff7g17/7g41/"]

/-- Packed bitset 37 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask37 : Nat := sunMask% [
  "g24/efeg27/7g13/eg17/effffffeffeg149/eg17/eg29/bg53/bg37/eg48/eeg23/eg10/eg17/7g11/7g2",
  "3/7g29/7g119/7g50/eg11/bfffffefffbfefffeg29/eg11/efffffbg17/eg147/eg66/eg17/eg44/3ffff",
  "ffff3bg19/7fffff3ff7bfffff7g10/73fffff3g13/7g11/bfffffffffbg262/7g30/7ffffbbg17/3fffff",
  "3ffffag30/7fffffff7ff7ffffffffbfffffbfbg18/7g28/b7g10/bg21/bfffffffbg252/7g11/7g23/7ff",
  "ffff7g17/7g22/7g35/eg11/bffefff3ffffeg12/7g23/6g11/7g25/affaffffffeg127/7ffeg11/7fffff",
  "6fffffeg11/7g11/7g83/3ffffffbfffeeg23/3g18/3fffff7ffff6bfffffffffeg19/3g53/efffffffefe",
  "fefffefeg17/bfffffffeg47/eg83/eg35/eg20/7ffefffefffffffefefeg28/7g24/2g379/7ff7ffffff7",
  "fffeeeg10/7ff7fffff7fffff7fff7fffeg13/7g11/6g13/eg19/efffffffff7ff7g10/efeg13/efffef7g",
  "19/bfffffffbg13/7fffefffffffeffbg14/7g11/3ffffffffbfffffeg20/3ffbffffeg24/bg32/"]

/-- Packed bitset 38 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask38 : Nat := sunMask% [
  "g26/eg27/7g13/eg177/eg17/bg65/eg17/bg140/7g11/7g11/bg11/7g29/7g78/bg35/7g23/bfffff7g25",
  "/eg11/bfffffefffbfafffag25/efffeg11/efffffbg17/eg147/eg19/7g17/7fffff7g22/e7g16/efffff",
  "f7g37/3ffffffff3bg19/7fffff3fffffffff7g10/73fffff3g13/7g11/bfffbg268/7g28/ef6ffffbg16/",
  "bf2fffff3g17/eg16/e6fffffff7ff7ffffffffbfffffbfbfffffbg12/7ffffffff7g61/bg60/bg191/7g1",
  "1/7g23/7g18/7fffff7ffff7g17/7g35/effffffffbffbffefff2ffffag12/7g23/6g11/7g25/affefffff",
  "eeg139/7ffffffff6fffffeg23/7g59/eg23/3ffffffbfffeag18/7ffff3g18/7fffff7g34/b3g10/eg42/",
  "efffffffefefeg53/eg25/eg65/6g17/eg35/efffffaffbag10/7ffffefefffffffefefeg28/76g21/bb2g",
  "379/7ff7ffffff7fffeeeg10/7ffffffff7fffff7fff7fffefeg11/7fffffffefff6g13/efffeg15/effff",
  "fffff7ff7g30/eg21/bfffffffbfffffff6fffff7fffefffffffeffbg14/7g11/3ffbg10/ebg20/3ffbfff",
  "feg54/bff"]

/-- Packed bitset 39 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask39 : Nat := sunMask% [
  "ffffff77g10/77ffffffeeffffefffffffff7g11/77g10/77efffffeefff7ffff77fffff7fffff7g10/77f",
  "eg21/7ff7fbbbffffff77ffbbbff3fb7ff7fff7f77ff7ffbf33g14/bb33fbff33ffffffff3f7bg13/33f3b",
  "fb3fbbfffffff66fffffeff7fbbbfbffbffbfffffffffafbf3bff3f76ef7fbbffffeeeg10/aef3faaffbf3",
  "3bf7feaffbg13/2fffbg22/eefffffffffef6fefeeff6feeg10/ef6g21/eeffe7ff6f7fff7fffffff7fff6",
  "fffffff6fff6g13/77fffff7ffff7g12/bffffffafff3fbg10/3ffff6feffff7ffffffbfffe7ffffb3ffff",
  "67ffff7g11/67ffffa3ag22/3ffbffffffffbffbf3fffbfbbg10/bbffbfffff7f77ff7fffff7ffbfffff3f",
  "f7ffbff3f7fff7g13/bfff3g248/6fffffefefff7ffffffff7g10/effffff7ff7ff7ff7ff7ffffffffeff7",
  "ffffefff6g11/efe7ff7ff7ffffffff6g17/afeffffffff33fffffbf6g14/7fffff76efff3bfffffeeg10/",
  "af2fffff3ff77f7ffffffff77efffffffff3ffffff6eeg255/6ffeff7fffffff6efffffeffffefffffffff",
  "6efeff7f7fffef7fff6ffeffee6effff7effffffffef6eff7ffeg15/eeefffffff23b6ffffffff3fbfffab",
  "bafffbbefffff7ff7g11/73f3ffffffff67g11/3ffffffbbg20/77f7ffafbg10/bbffff7ffff73fbfffbg1",
  "0/7fb7ff7bbbffffffff7bf3fffff7fffffffffbbbg33/7f7g136/e6fffeff6ff7g13/eeg11/7g14/ee76f",
  "f6ff7ffee6eg16/eeff7g11/6f66ff6g13/efffffeffbffbbfefff2ffffaffefffffbffb3fffff6fffffff",
  "efff6fefff6fffffffaffb2ffffbffeffeag13/affeg141/6fe7f7bffffbff23ffafabf3ff6fffffffffef",
  "ffffff3bffff77ff6g10/bafbbf33f3ffffffff77ff7fffffffbafafffafabffffffff2e2fff6fe6ff3fbf",
  "ffff3fffaeaefffe6fffbfb7fffff6ff3f3fffff7g10/ee6g10/77ffaffeff7efeg14/2fb6ffffffff6a6f",
  "ff6feeff7g16/afa6ffbbbf7ff6ff6fb3f73feeefeff7fffffffeg10/b77ff2ff2g13/b7ffffeeef6fffff",
  "ff6ffefffffe7fffffffeff7ffffffff6ff7ff7g11/7ff77ffff77g10/6ffffffff7ff77f6fff7g13/6ffe",
  "7feffeg10/effff7fe6fffffffefe6ffeffeef7fffff7fff7fffefeffff7ff6fefeg10/67g14/7f66g20/7",
  "ef6g127/afa2ffffffefbfbbbfffffffafbfafefaebg13/3ff3ff6fe7ffefefeg10/3af7ff7fffff6af7fe",
  "feg13/bfaag129/7f7fff6ff6f7fffffeff66ffeeeef7fe7ff7g11/77f77f7ff77f6fefefffffffe6f77f7",
  "7ff7f66ff6f77efffffffff66ff6fefeeg10/abffffffefffbfbfffffffefebafffffffffbbffffffeffff",
  "ffffeefefefefeffeefefffffbfffbbffeeffffffffefffffffeefbag13/33fbfffffe6f3bfbbfbbeb6ffb",
  "ebeffffebf7fff7fffffff37fb3f7fef6ffffffffbff3ff7fb2f33ff7f7bg16/77fe6fb7fbbf"]

/-- Packed bitset 40 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask40 : Nat := sunMask% [
  "ffffff7g11/7g23/7g11/7g11/7ffffffffeg60/7g15/bbffffffff7fff7f7fff7ffff37g15/b33fbffb3g",
  "10/7g14/bffbbffffbbfffffff7fffffffff7fbfffffffffbg11/bf3fff3f7fff7g25/efffff3fff7g19/6",
  "g26/eg10/efffefeeffeg15/7g21/eeffeg21/7fffffff6g17/7g11/7g19/afff3fbg29/bg33/7fffffffa",
  "g37/bfbfffbfbg11/bg11/7fff7fffff7g17/7fffff7g17/7g299/7g11/7g23/7g43/3ffffffffeg14/7ff",
  "fffffefff3g20/afffffbff7ff7g10/efffffffff3fffffffeeg258/eg10/eefffffeg22/7g12/efffe7eg",
  "17/eg21/eeg10/bfffffffff7fffffffbeffffbeg20/7g31/bg21/7g32/bg35/bg17/bg173/7ffffff6g16",
  "/eeg35/7ffff6eg17/eg16/76g40/eg12/7fffff7g13/efff7fffffffeg29/eg147/7f7ffffffffeg29/7g",
  "29/7g12/7g16/eg23/bg10/eaffffeg18/3g16/eeg11/7g40/bffffffeeg25/bfbf7fffffffbfff7g29/7f",
  "ffff6g21/ef7g16/e7g19/efffff7g32/6ffffffff7ff77f6g17/6fff7ffffeg17/e6g10/effefffeg17/e",
  "g65/7g370/7g18/efffeeeg22/77fffffffefefefffffffefff7fffff7fefff6fffefffffffffefff6fffe",
  "eg128/7ffbfffffe6f3ffbffffefefffebefffffff7fff7fffffff3ffbg18/7ffffb7f3fff7f7g17/7fff6",
  "ffffbff"]

/-- Packed bitset 41 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask41 : Nat := sunMask% [
  "g18/7g13/eg21/7g11/7feg177/6g11/bfffffffffbfffffffffefffffffff7fff7fbg23/ag11/eg17/7g3",
  "9/7fffffff7g15/7g43/7fff7fffffff7g49/bfffffbg29/bfffeg11/eg17/eg77/7fff7fffff7g19/7fff",
  "7g17/3g269/7g10/eg35/eg24/7g37/3ffffffff6g26/3g20/6g20/7fefffffffff3fffffffeeg276/efff",
  "feg17/7g18/eg39/eeffffffff7ff7ffffffff7fffffffbg12/7g14/7g53/7g50/7g17/bg190/e6g60/7ff",
  "ff6eg17/eg17/6g16/effffffffbffbffefff2ffffeg12/7fffff6g13/efff6fffffffag29/ag149/7ffff",
  "ffff67ffffeff7ff6g17/7g38/7fff7g16/eg23/bg10/eeffffe6g12/7ffff3g18/7g21/eg18/b7fffffff",
  "ffeeg26/bfbfffffbfffffffffbg39/eg21/efffffffff7g20/7ffffffff7ff7g14/7ff7g17/6g14/6g17/",
  "6ffffffffeg26/eff7ffefffef7fffffffff7fffffeffff7g35/7g24/7g389/6fffeeeg22/7g10/efeg23/",
  "6fffeg13/6fffeg11/eg21/efffeg17/eg37/efffffffffefffffffefffeg13/7g11/3ffbfffffb6fffefe",
  "ffffeffffff7fffffff3ffbg18/7g13/7g26/bff"]

/-- Packed bitset 42 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask42 : Nat := sunMask% [
  "ffffff7g11/7fffffffeeffffeg21/7g13/eg42/eg26/bffffffff77fffbbg12/7f7fff7ffff3bg16/73g1",
  "6/7g14/bffbg14/6g21/bfffffffffefbg49/eg17/afffbg33/efefffffff7g38/eg20/7fff6fffffffeg7",
  "1/eg29/eg63/bf7g27/7fffff7fffff7g19/7fff7g287/7g17/7fffff7g22/eg17/e7g43/3ffffffff7g20",
  "/7fffff3g20/7g20/7g11/bg301/efeffff7g17/6eg23/eg15/eeefffffff7ff7ffffffffbfffffbfbffff",
  "fbg21/7ffbg58/bg48/bg11/bg190/e6g54/6fffff7ffff6eg16/eg18/eg16/effffffffbffbffefff3fff",
  "fag11/b3g13/efffffffff7g37/affeg146/7ffffffff77ffffeff7g20/7ffffff7g31/7fff7g16/eg23/b",
  "g10/eaffffeffffffb7fffff7ffff3g18/7g40/b7fffffffffeeg28/bfffffbfffffffefffffbfefefeg51",
  "/efefffffff7g17/eff7ffffffff7g38/6g14/6g17/effeg32/eff7ffefffeg11/7fffefeffff7ff6fefeg",
  "29/6g21/ef6g370/7g14/eff66fffeeeg19/7ff7ff7fff7fffefeg19/efff6f7feg17/eg11/eg35/bbffff",
  "ffeg23/eg23/efffffffeffbag13/7g11/3ffbffffff6fffebefffffbg13/3ffbbf7fef6g25/7g20/eefff",
  "fbbf"]

/-- Packed bitset 43 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask43 : Nat := sunMask% [
  "g18/7ffffffffeg14/7g32/eg35/eg35/77ffbbbffbfbfff7fff7fffff7g20/bbf3fbff33g10/7g14/3bf3",
  "g14/7g18/bffbfffffffffefbf3fff3g13/eeeg10/aef3faaffbfffffffeeg16/2g37/efffefeeff7g15/7",
  "g21/eeffffff7g17/7fffffff6g17/7g11/7g12/bffffffafff3fbg17/eg11/bg15/7g17/7fffffbbbg34/",
  "bffbf3fffbfbbg26/7fffff7ffbg20/7g13/bg273/7g38/eg23/eg109/bg26/bg278/6eg32/eg11/ee6eff",
  "ff7effffffffef6ffffffeg15/eeg26/bfbbg80/7fffffbfbg11/bg29/bg35/bg174/7g23/eeg11/7g14/e",
  "ef6ffeff7ffee6eg16/eg18/6ffeg32/3ffffag12/7g13/efffffffff7fffffffaffbbg25/ag149/7fffff",
  "bff37ffbfabfbg27/7ffeg11/eg20/7ffffffffbfafffefeg34/eaffffefffffff7fffff6g21/ee6g14/ef",
  "fffffffeg14/afb7fffffffffbg27/effffffbbf7fffff6fffffffeeefeg26/eg22/eeef7g28/7ffffffff",
  "7fffff7g21/7g10/7g14/7g21/7g34/effeffeeg15/efefffffffefefeg10/eg40/eg131/b3g20/efbfbfe",
  "fafbg19/7g20/3bg10/7g22/aag149/e6fffeeef7fefff7g25/efefffffffeeff7fffffff6effffffeg15/",
  "efeeg129/bfbg16/ef6fffebeg27/ef6g16/b7g28/e6ffffbff"]

/-- Packed bitset 44 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask44 : Nat := sunMask% [
  "ffffff72effaffffff72e2fe63e2fa63e6fa7fe6fbfffbff72e2fa76fefffeeffef6e7fe62e6ff6af2fbff",
  "ffff66f6fa6ee6ffffffffebfafa7af2ffffffff33b33b7fb33333b3ff77b37b73b33bf3b73f77f77f33b3",
  "7f33b3337fff77ffffff33b73f3bf337ffffff33b7337ff777ffffffbbfbbbf3bbb3ffffff22b72a6fe766",
  "ffffff23f32a33a32a32a7b233b33ffffffff2ab236eef66f6e7662aa72f2af333ffffff22b7326ee76eff",
  "ffffabfbaag12/aaeaaa6ff2e2ffffff23e22a67e66e33f733bfffbfffffff32f223fffffff7f7f722e62f",
  "2af223g12/7fe666ffffffaffaba33e322ffffff22f23f6ff3b277f7ffffffff33f23f72f6323bf33fbafa",
  "ba3ff2336eff76f6f67626f7bf2ef233ffffff62f6326ff776ffffffeffefe32f2f6ffffff3fbf7bffbbbb",
  "3bb3f73bff3bfbb33b7ff77fbbbbbfbbb333ffffff7fff77fff7773bb73g13/3bb7f77ff777g12/3bb333f",
  "fffffefe66eefa22effffffa3a22aa3fa2ab3a63afbb33ff2af2abba22beeef6ef7f77fb2a62faaf22ffff",
  "fffe6ff7eeee6eeffffffabfaaab2af2ag14/abee33a2f63fa26a3fa66abbbefa33bf7f33a262ffffff7ef",
  "f67fee676ffffff3af263ffffffbabefag12/bbfaea32af62ffffff6aa23a6fa3327abff66fe77e6ba23a7",
  "aa6327bb33f7bf3337aa233fffffffee6f76aa63f7af23fffffff6ab6326ee676ffffffebfebag20/b3333",
  "3b3f7fff33bbbfffbf3b73777ff7f73b33333b33f7fff77ffffff33b73f7bf333ffffff33b7337ff7f7fff",
  "fffbbfbbb73b333fffffff2f22afffaaafffff6fbfaaaf3f22af2f632f3ff3ff2ff22f2f223feffeef6f66",
  "6f6f66ffef223fffffff2f632fef6e6fffffffbfaaafffff2g127/2aa2affbf22f2aaf6f3ffaef7aa2af3f",
  "f33f3bbfff2aa22f2ea2ffeef66f7ff77f2ae2ffafa23fffffff2be32fefe66g10/baf3ea27ffffff33f3f",
  "b7fb33bb3b3f733b33bffffff33b73333b33ff3f33b33b3337fff7ff7f77733b7ff3bf337ffffff3fff33f",
  "ff777g12/3fb333ffffffebbfbaefbbaafbbffefbffbffbbbaafbbfbafbbbfffbbfaafbbbabffffeeffffe",
  "eebbfefeg11/ebbfbaefffeeffffffeffbaaffbfaaffffffbbbffbefaff2bbbff7abaffaafaffebaaff2fb",
  "bfffbaaff3baaff7eeeff7fefff6aaafffaffff3fffffffabff6eeeff7ffffffaffffabaaff2ffffffffe6",
  "6effef66f6e6f6f7e66ef7e66efffffff7f7fff7f777f6ef67feef6ff7f666f6e66g14/6f6f6fef7e6ffff",
  "fffffeeef6e66fffffff33bbff7fbb333fbbf733fb3fb3bbbb3bbfb3bffb3fffffff33bb337ffff7f7ff77",
  "3fff3f3bfb33ffffffbbbfbbffff77ffffffbffbbf33bb33ffffff22a22a6faf22ffffff33a22b33b33f3a",
  "fe7233b37f33a22232a2237eef66f6e6662ff63f3ff223ffffff22b6336ee666ffffffebfbaa32a222ffff",
  "ff22fabb7ff33332f2f723f33aabf23f32f6f233f33f32f23ff2f2336eff76f6f67f66ff7f2af233ffffff",
  "abf6b26ef677fffffffbfafab2f232ffffff22e22f6fe22f32e2fff3e2af37e26fb2e63f33f37fb2f22ffa",
  "e22f6fefeff6f66f2fef2f2af22fffffffa2ff3f6ef66fffffffaffaaf32e22ffffffffeaaaaefaaaffaaa",
  "feffefeefbbbbbfaaebafbbbbffaaaaafaaeafeeefeefeeeefffffffeaffbbg12/eeeeeeffffffebfbaafa",
  "aaaaffffff23f3ffffa3fa7fa3fe6fe7fe23e3fa37a7fa33b3ff33a3ffbbabff7ffffff7e7ff23f7g14/23",
  "b7feg12/effffe33f3fag12/6fa66232a2ff23f6fb23f22af2a6f233b33f3fa2a232a2236eef6fffe66622",
  "a62f2afaf3ffffff22bf32g19/2a22g127/22a2abffaafab2a2f677f77f67f76ef2a6b2bbbbbf32f2b232a",
  "2236eeff6f7f666ffa62f2af223ffffff33b733efe667ffffffabfeaa32a22fffffffaafaaaeffbfabafaf",
  "eabfaaaabfaaabafebafffbbfbafaaafeg11/efeeeaaffafbbfbbbffffffbafebaeffeeeg12/bafaaaffff",
  "ff26a22fefff6f36a2ff27a22f37a22f36a63f3fb33f36a22f36a22f7eef7fffe76fffffff2eff3fffffff",
  "26bf3f6eefffffffffaffaaf37b33fffffffb2a22a6fa22233a2f6g12/32a63233b33fbaaaaa72a227ffff",
  "fff6e66622a62ffaf223ffffff22b63f6ef666ffffffaffaebg12/33f33b7fe2f23ae2f633e22a33f26f32",
  "f63a33f3bfffffff3ae2237eef67f6e66effffff7af223ffffff3ff733g15/eee33f3b7"]

/-- Packed bitset 45 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask45 : Nat := sunMask% [
  "ffffff62effaffffff72e2fe63e2fa63e2fa7fe6fbfffbff72e2fa76f6fffeeffef6e7fe62e6ff6af2fbff",
  "ffff62f6fa6ee6ffffffffebfafa72f2ffffffff33b33b7fb33333b3ff33b33b33b33bf3b73f77f77f33b3",
  "3f33b3337fff77ffffff33b73f3bf333ffffff33b7337ff777ffffffbbfbbbf3b333ffffff22b32a6fe766",
  "ffffff23f32a23a32a32a73233b33ffffffff2a3236eef66f6e76622a72f2af333ffffff22b7326ee766ff",
  "ffffabfbaag12/aaeaaa6ff222ffffff23e22a67e66e33f733bffbbfffffff32f223fffffff7f7f722e62f",
  "2af223g12/6fe666ffffffabfaba33e322ffffff22f23f6ff33277f7ffffffff23f23f32f63233f33fbafa",
  "ba3ff2336eff76f6f67622f73f2af233ffffff22f6326ff776ffffffeffefe32f2f2ffffff3fbf3bffbbbb",
  "3bb3f73bff3bfbb33b7ff777bbbbbf3bb333ffffff7fff77fff7773bb73g13/3bb7f37ff777g12/3bb333f",
  "fffffefe66eefa22affffffa3a22aa3f22ab2a63af3b33ff2af2ab2a22beeef6ef7f77fa2a62faaf22ffff",
  "fffe6ff7eeee66effffffabfaaab2af2ag14/abea32a2f63fa26a3fa26ababefa33bf7f32a262ffffff7ef",
  "f67f6e676ffffff3af263ffffffbabefag12/bbfaea32af62ffffff6aa23a6fa3327abff66fe77e6ba23a7",
  "aa6327bb33f7bf3337aa233fffffffee6776aa63f6af23fffffff6ab6326ee676ffffffebfabag18/7fb33",
  "333b3f7ffb33bbbbbfbf3b73377f77f33b33333b33f7fff77ffffff33b73f3bf333ffffff33b7337ff7f7f",
  "fffffbbfbbb33b333fffffff2f22afffaaafffff6fbfaaaf3f22af2f632f3ff3ff2ff22f2f223feffeef6f",
  "666f6f66ffaf223fffffff2f632fef666fffffffbfaaafffff2g127/2aa2affbf22f2aaf6f3ff2af3aa2af",
  "3ff33f3bbfff2aa22f2aa2ffeef66f7ff77f2ae2ffafa23fffffff2be32fefe66g10/baf3aa23ffffff33f",
  "3fb7fb33333b3f733b33bffffff33b73333b33ff3f33333b3337fff77f7f77733b7ff3bf333ffffff3fff3",
  "37ff777g12/3fb333ffffffebbfbaefbbaafbbffefbffbbfbbbaafbbfbafbbbbffbbfaafbbbabffffeefff",
  "feeebbfafeg11/ebbfbaefffeeffffffebfbaafbbfaaffffffbbbffbefaff2bbbff7abaffaabaffabaaff2",
  "bbbfffbaaff3baaff3eeeff7fefff6aaafffaffff3fffffffabff2eeeff7ffffffabfffabaaff2ffffffff",
  "e66effef66f6e6f6f7e66ef7e66efffffff7f7fff7f777f6ef67feef6ff7f666f6e66g14/6f6f6fef766ff",
  "fffffffeeef6e66fffffff33bbff7fbb333fbbf733fb3f33bb3b33bf333ffb3fffffff33bb337ffff7f7ff",
  "773fff3f3bfb33ffffffbbbfbb7fff77ffffffbbfbbf33bb33ffffff22a22a6faf22ffffff23a22b33b33f",
  "32b63233b33f32a22232a2236eef66f6e6662ff63f2ff223ffffff22b6336ee666ffffffabfbaa32a222ff",
  "ffff22f23b7ff33332f2f723f33a23f23f32f6f233f33f32f23ff2f2336eff76f6f67f66ff7f2af233ffff",
  "ff23f6326ef677fffffffbfafa32f232ffffff22e22f6fe22f32e2fff3e22f23e22f32e63f33f33f32f22f",
  "f2e22f6eef6ff6f66f2fef2f2af22fffffff22ff3f6ef66fffffffaffaaf32e22ffffffffaaaaaefaaaffa",
  "aafeffefeefbbbbbfaaebafbbbbffaaaaafaaaabeeefeefeeeefffffffeaffbbg12/eeeeeeffffffebfbaa",
  "faaaaaffffff23f3ffffa3fa3fa3fe6fe7fe23a3fa33a7fa33b3ff33a3ffbbabff7ffffff7e7ff23f7g14/",
  "23b7fag12/effffe33f3fag12/6fa22232a2f723f2fb23f22af2a6f233b33f3fa22232a2236eef6fffe666",
  "22a62f2af2f3ffffff22bf32g19/2a22g127/22a22bffaafa32a2f677f77f67f76e32a632bbbbbf32f2323",
  "2a2236eeff6f7f666ffa62f2af223ffffff33b7336fe667ffffffabfaaa32a22fffffffaafaaaeffbfabaf",
  "afeabfaaaabfaaabafebafbfbbfbafaaafeg11/efeeeaaffafbbfbbbffffffaafebaeffeeeg12/bafaaaff",
  "ffff26a22f6fff2f36a2ff27a22f27a22f36a63f3fb33f36a22f36a22f6eef7fffe76fffffff2eff3fffff",
  "ff26bf3f6eefffffffffaffaaf37b33fffffff22a22a6fa22232a2f6g12/32a63233b33fbaaaaa32a223ff",
  "fffff6e66622a62ffaf223ffffff22b63f6ef666ffffffabfaabg12/33f33b7fe2f232e2f633e22a33f22f",
  "32f63233f33fffffff32e2237eef67f6e666ffffff3af223ffffff3ff733g15/eee33f333"]

/-- Packed bitset 46 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask46 : Nat := sunMask% [
  "ffffff77g10/77f7fffff6ff67f6ff7g30/7ffff6ffefffff6g11/7g20/7ffeg21/bbbffffb37ff3b37fff",
  "bf3fffff7ffff77g20/bbf3ffff33ffffffff7f7ffffff7ffffffffbfbfff3fbbfffffff6fff7g13/bbff2",
  "fffaf2fb2afbf3bffbg13/6eefffffffff2aef2ffaffbfffffff77g16/afffag13/efeeg16/efef67e67f7",
  "7ff7g32/ef66ffef76g17/6fffffffeffeg14/77ff7fffffff7g12/3ff3ffbffbf3bff3g13/6efffff7ff7",
  "f2ffffffeg10/66ffffffff7fffffffefffff32g23/bg11/bf33f7fff7fbbfbfffff77fffffff7fff7ffff",
  "77f7ff77g16/7ffffff7g13/3bg10/efeg19/efefffefffeg21/eeefeffffffffeefeffeffeffffffffeff",
  "fffeffeg38/bfbffbff2ff7ff6ffbbfffffbffff7ff7g15/efefffffffffef6fffffffffefeg14/bbfaff3",
  "ag12/ef7g17/7f6ff67f7eef7f7fff7ffff77g14/ee6ff6ee67ffff77fffffff6ef6g14/eg30/bbbffffff",
  "bffffffffbbfbg38/bfbbg25/bfffbg266/3bffffbffbffffffff3ff3ffffffffeef6ffffffffeff6ff7ff",
  "7ffaaefffffa2ffffffff6fefffeff6g15/ee6g20/3b3fffbb3fffffffff3g29/7g48/bbffffffffeg12/b",
  "bffffbffbffffffffbbfbffbbbg18/efffffefebbfeg13/eg157/e67ffffffff7f7fffff66ffff66g26/ee",
  "f6ff7f66ffee66g16/6g18/eff6efeffffffff7g12/bbfffbff3fb7bbbfbbffffbffbbg20/7ff7fbfffbff",
  "bfbbg25/bfffbff3bbg128/effeffffffff73f3ffbff33ffbf23fb2ffffbbfbfffeg10/6fff7ff6f67ffff",
  "ffffaf23g14/eg11/bfafffafabfffffffffe67ffffffffbf3ffffe2afffe26ffaef7fffff7ffff76g11/e",
  "fffffffffef2ffbf33ffffffffefffffeff6g10/aaffaeb2fffffffffeeg21/bbbbffaaffffbbbbffeefef",
  "ffffffeeefeg14/affbg14/effefffffffebfbfffaabafffffff67g13/3fffff7ff23f3ff37ffff3bfbff7",
  "ff7ffffffff7ffffffff7ff2ff7g14/67f7g14/efffff3g32/6ff27f22ff2afff3bbb7fffefeg19/2af62f",
  "fafag33/aaa2g127/efe6g10/bbffffffff6ff76fffafbg19/6feffffff66fffb6affff22fffffff7ff7ff",
  "ffef6g15/aa2g20/bfbfffbfbbfbbfbbfbbffbg35/bffbfbg45/7ee7g16/e6f7fee6f76ef7f7ffffffeefe",
  "g15/efeffffffffeff7fffffff66fffffeeg15/77g12/e7ffffffff73b3g15/aaffffbbbffffffeg14/6e7",
  "ef7ea7affbffbg14/effeg11/eg14/7f77g14/bf66ff7f36ff2ff3ffffbbg14/eef6g14/ef22g10/7g17/e",
  "eff3fbbf"]

/-- Packed bitset 47 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask47 : Nat := sunMask% [
  "g18/77g10/77g35/7g71/bbfffffff7ff3bf7fffbfbfffff7fffff7g23/7fffff3ffffffff7g17/bg16/7g",
  "18/bffbffffffffeafbf3bffbg13/eeeg10/aef3fffffbfffffff77g16/ag37/efef67ef7g41/6fffff7g1",
  "7/6fffffffeg17/7g11/7g12/3g10/7g17/7efffff7g22/76g23/6g23/bg11/bff7fffffffbbffffffff7g",
  "11/7fffff7fffff7g23/7g287/7f6fffffffeg13/7g14/eefffffef7g13/7eg56/bg53/bg296/7g41/eff6",
  "ff7ff7ffeefffffffeffffffffeffffffff6g17/7g159/bg35/bg199/eg26/eefeff7fffffeeg40/6g32/3",
  "fffffbg35/7fffffbfffffbg175/7bffffbfff7ffbff7fbeg26/7ff6ff7g38/bfffffeg23/bffffffffbff",
  "feffffeefffffff7fffff6g21/ef6g14/effffffffeg11/affeff7g32/bbfbffeeffffbbfbfffffeffffff",
  "feeefeg17/bg25/ebfffffeeg33/7g11/7fffff7g11/7g29/7g59/afffafffffffbfbfffffefeg23/bg38/",
  "eeg143/bfffffffff6fffefffafbg19/6fefffffffeg11/ag15/efeg167/6f7fff6ffeefff7g25/eg13/7f",
  "ffffff66ffffffeg39/73bg22/bbg37/bg65/6ff7ff6ffeg24/ef6g17/6g29/eff7ffff"]

/-- Packed bitset 48 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask48 : Nat := sunMask% [
  "ffffff7g20/eff7g108/bbffffff77fffbf7g11/7fffff7g20/bff3fffff3g10/7g15/bfbg14/6g18/bffa",
  "ffffffffefffffbg16/6eeg10/aef2ffaffbfffffff7g17/afffag33/efef6fef7f7g38/effffff7g17/6g",
  "10/eg26/7g24/bg16/6g29/6g48/bg16/7ffffffbfbg69/bg252/eg19/7fffff7g11/7fffff7g14/eeffff",
  "fff7fffff7ffffffffefeg54/bg53/bg25/bfffbg266/bbg28/eef6ffffffffeg11/aaeffffff2ffffffff",
  "efeffffff6g15/ee6g21/bffffbbg89/bg22/bbg22/bbbg27/bbg15/eg157/e6g11/7g39/eef6fffff7ffe",
  "e6g17/eg21/eg25/bffffff3fffffbg10/bbg23/7g37/bg149/7bf3ffbff3fffbfffffefffffbfbfffeg17",
  "/eg11/ag29/bfafffafag10/e6fffffffffbf3ffffffbfffeg13/7fffff6g21/ef6fffff7ffffffffeffff",
  "ffff6g14/eff6g10/eg27/efffffbbfbffeffefffffffeeefeg14/affbg25/effffffeefeg28/7ff6g14/b",
  "g14/7g14/7g14/6g17/eg38/7ffffff2ffffffffbbb7fffefeg62/aab2g129/e6g52/eg12/6bfffffbg10/",
  "7ffffeg17/eag130/eeg18/7f7fefef7g31/efeffffffffeff7fffffff6effffffeg29/efffffffff7ff7g",
  "22/bbffffffeg14/eefeffeefefffffbg17/eg44/bff6fffff6ffeg26/6g14/eff2g28/eeffffbbf"]

/-- Packed bitset 49 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask49 : Nat := sunMask% [
  "ffffff7g23/6g41/7ffefffff6g11/7g23/eg36/7g11/7ffff77g23/7ffff77ffffffff7f7ffffff7g14/7",
  "g10/eg21/efffef6g25/6g11/7fef6g51/eeg16/efefefef7g38/efe6ffff76g17/6g26/7g26/7fffffff7",
  "fff7g13/6eg10/7g17/7g80/7g23/7g50/efeg21/efffeg25/eeffeffffffffeefefffffeg17/eg46/eg39",
  "/efeg84/7g16/77g14/efefffeff7ffff77ffffffffef6g405/7g32/7g29/7ffffffff7ffffffff7g17/7g",
  "191/efffffeg13/eg157/e6g11/7fffffeefffffeg26/effeffffeg23/6g21/6eg118/7g133/eg11/7g38/",
  "7g20/eg35/eg23/7g10/effffeffffffff7ffff76g11/efffffffffef6ffff77ffffffffeffffffff7g14/",
  "eff6g38/eg12/efefffffffeeffeg209/efffffff7fff7fffefeg62/eef6g129/e6g24/6g40/eeffffeeg1",
  "0/7ffffef6g147/eg21/7g11/7fffffffeg39/7g48/7f7g105/7g20/efffffeffeg43/6eg10/7g21/7ffff"]

/-- Packed bitset 50 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask50 : Nat := sunMask% [
  "g30/77g40/7g78/7ff7g11/7fffff7g23/7fffff7ffffffff7ffffffff7g29/7g17/efffef6ffeffff7g17",
  "/6eefffffffff7eef6g69/efefefef7g38/eff6fffff7g17/6g25/7g35/7g17/6eg10/7g17/7g89/7g294/",
  "eg34/6fff7g17/7g23/7fffff7fffffff6eg407/7g32/7g11/7g17/7g17/7g17/7g197/eg197/eg26/eefe",
  "ffffffffeeg40/6eg34/7g268/6g69/7g15/efefffef6ffeffffffff7fffff6g11/efffffffffef6g14/ef",
  "ffffeff6g14/eff7g38/eg12/efefffffffeeefeg50/eeg157/effeg12/efeg62/eeg157/6g27/eg19/eg1",
  "7/6g149/7g19/7fff6fffffff7fffffffefeg29/7fffffff7g48/7g128/eff7ffeffeg23/eg20/eg32/7ff",
  "ff"]

/-- Packed bitset 51 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask51 : Nat := sunMask% [
  "g24/67e6ff6fffff7ff6ffffffff7feffff7g11/7e7ff7g18/7f6ffeg41/bbbfff77f77f7fbf7fffffff7f",
  "f7ff7ff77ffbf7bg14/bf73fffff7fffffff7bf73fffff7fffffffbbfbbff3fbbfffffff67g16/23ff2ffb",
  "af2ff7ffff3bbg10/3ffff7g11/2bbf2ffbff3fffffff67ff7g13/afffag31/7be32fffffff7ff77fffffb",
  "fffffff3bffbg13/3efe2ffeff7g13/7fff6g10/abg14/6f6ffffffff7ff7g12/3ff7f67f3bf73ffeg10/6",
  "eff7ff7fe7f2ff7fffeff7fffffff62ff3f7fff7g10/eg26/3bb7g14/7ff7ffbbbbfffff7g17/7fffbb7g1",
  "5/bffff7g18/bbfffffffffeffeg14/effebfabffaffffefffbffbg13/eeffeffffffffefeeffaffbg13/e",
  "fffeg14/bg22/bbbfffbfaeefffefeffffeffbbbfffffefeg14/eeeg21/afeg14/bffeeg14/eeg19/7fffe",
  "f7ffff67ffff77ffff77ffff7fffffffffee6fffeff7ffeff7ffffffffefeg17/eg26/3ffffffff3bg10/7",
  "7f7fffff7ff7ff3ff3bf7fff7fffffff3ff73fffff3g13/7g11/bfffbffffbbg248/7g11/3bg28/eef6ff3",
  "fbbg14/abe2fffff3g17/eg16/e6fffffff7ff7fffffffffbbfff7bbg12/7ff7ff3ffffffff7bfbg11/7ff",
  "7bb7fffbg36/bbg21/bbg22/bbg10/bg17/bbg174/7fffffffff7f7g23/7fffff77ff7ffffffff7ffff77g",
  "22/7g21/7g11/7g10/bfbbfffbff3fffbfbfffffffbffb3g20/7ff7fffff7fffff7ffffffffbffffffff7f",
  "ffffffbffbfff7fbbfffffffefeg22/bbfbffffffffbbfffffefeffbffffffeg19/bfffffffebffbfefffe",
  "ffffffffbffbfffffafffffff6ffeffffffff3bf3ff2ff3fffbffff77f6ff3bf3fffffffff3f3g11/7g39/",
  "bfefff2fafffffffffef6fffffffffbf3ffffffbfffeffffef67ffff77ffef76ffbf3bfffefeg11/2ffaff",
  "7ffffffffaffffffffeg14/afb2ffffffffefeg21/bbfbffefefffbbfbffeefeffbffbfeeefeffeefeffff",
  "ffffaffbg13/eg11/ebg34/6fe7ff6beffffff7ffbbfbffffffffbbfbff7g11/2bf7g14/63f7g14/efffff",
  "f3fbg21/bbfff23f7ffffff2fffffff3bb33fffefefffffffefefeg26/2ff7g20/abb2g129/e6g24/7ffff",
  "eg11/7fffff7ffffeffffff67ffff67fffff7g10/7ffffef7g26/efeg17/eefffffeg34/eeffeg26/eg25/",
  "76e6ffffffff77f7ff77f77f7fefef77f77f7ff7fffff7ff77ffff7fff7fffe7effffffffeff7fffffff66",
  "ff7g20/7g12/eeffffffff77f7g17/effffbbbfffefef77g11/7f7ff6fbeafffffbg13/7fffefffffffeff",
  "ag14/77g10/3bf3fff3f76f3bff6f76f67fbffbbfffffff3ff3bfffffeff6e6fffffffffaff3g11/bg16/e",
  "eff3fbbf"]

/-- Packed bitset 52 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask52 : Nat := sunMask% [
  "g26/eg12/eg28/eg27/eg41/bbbffffff77f7fbf7g10/7ff7fff7ffbf7bg14/bf73fffff7fffffff7bf73g",
  "13/bbfbfffbfbbfffffff6g17/bbff2g26/bffff7g11/abff2ffbg10/6fff7g13/bfffbg33/efefffffff7",
  "ff7g14/7g20/e6fffff7g13/7fff6g10/eg15/eg53/eg17/eg11/ag46/7bg16/7ff7g35/7g15/bffff7g18",
  "/bg10/eg17/efffbfabffag25/eeffeg11/effaffbg17/eg14/bg131/eeg19/7fffef7ffffeffffff7ffff",
  "f7g14/effffffff7ffeff7ffffffffefeg44/3ffffffff3bg10/7ffffffff7fffff3ff7bf7fff7fffffffb",
  "fff3fffff3g13/7g11/bfffbg266/bbg28/eef6ffbfbbg14/bbe2fffff3g17/eg16/e6g10/7g10/bffffbb",
  "g12/7g15/bfbg58/bg23/bg34/bg17/bg175/7g11/7g23/7g24/7g22/7g47/bffffff3g17/7g23/7g37/bg",
  "149/3bf3ffaff3fffbffff7ff6g17/3g51/bfffffafafffffffffef6fffffffffbf3ffffffbfffeffffff6",
  "fffff77fffff7ffbf3bg17/3ffeff7ffffffffag23/eff7ffffffffefeg27/efefffffffffeefefffffbfe",
  "eefeg14/eg16/eg47/efeg12/7g14/bffbg14/aff7g14/6g17/effffffffbg26/eff7ffffff2g10/77fffe",
  "fefffffffefefeg26/aff7g20/abb2g367/7eeeffffffff7fffffffff7fffefeg19/7fffff7fff7fffffef",
  "fffffffeff7fffffff6eff7g33/efffffffff7ff7g30/ef7g19/bfffffffbg13/7fffeg10/bg14/7g11/3b",
  "fbfffbff6f7bff6ffefeg14/3ffbbg20/aff3g11/bg16/eeffbfbbf"]

/-- Packed bitset 53 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask53 : Nat := sunMask% [
  "g50/eg17/eg24/effeg50/7ffffbg12/7ff7fff7ffff7bg14/bf7ffffff7fffffff7ff77g13/bbfbfffbfb",
  "bfffffffeg65/effffffbg10/eg17/bg36/bebbg25/bg17/bffeeg34/ag15/ef7g11/7g23/7fffeg11/eg1",
  "3/7g15/ag119/bg23/bbfffffffffeg17/efffbfabffag25/eeffeg11/effbffbg32/bg131/eeg58/eg70/",
  "3ffffffff3bg19/7fffff3ff7bf7fff7fffffffbff73fffff3g13/7g11/bffffffffbbg260/bg29/eef6ff",
  "ffbbg14/bff2fffff3g34/e6fffffff7ff7fffffffffbffffffbg18/7ffffffff7ffbg21/bg36/bbg75/bg",
  "175/7g11/7g23/7g24/7g22/7g47/bfffbff3g17/7g23/7g11/7g45/eg22/bffbg15/eg31/bffffffffbff",
  "bg14/bffffffffafffffff6ffeffffffffbbf3fffff3fffbg13/7g11/bg51/bfffffafag21/bf3ffffffbf",
  "ffeg16/efffffff3bg17/3fffff7ffffffffag23/afb3g50/eefefffffffeeffeffeefeg25/eg47/eg29/b",
  "g17/ag17/eg17/eg30/bffffabffffffffbg10/7ffffefefffffffefffeg26/aff7g20/afb2g367/7ee6ff",
  "ffffff7ff7fffff7ffffeg12/7ffffffff7fffff7g29/7eg36/eeg11/7g30/eg21/beffffffbg28/ag14/7",
  "g11/3bfffffbfffffbg22/3ffbfffffffffeeg10/bg40/"]

/-- Packed bitset 54 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask54 : Nat := sunMask% [
  "g24/77g10/7ffeffffffff7feffff7g12/eg76/7ffffffbf7g17/7fffffbg14/bffffffff7g11/7g14/bfb",
  "fff7g10/67g16/abfffffbff2ff7g17/7ffff7g11/afff2ffbff7g25/bg36/bfbbg25/bg17/bffeag34/bg",
  "17/eg29/eg29/eg68/7fbg15/7g36/bbg16/bg34/eg17/efffbfafffag25/eeffeg11/eg170/eeg19/7g10",
  "/e7g11/7g14/efeffffff7fffff7g55/3ffffffffbbg11/7f7g11/3ffbbf7g21/7g13/7g270/7g11/3bg28",
  "/eef6ff7ffbg14/bfeffffff7g35/7g26/bbg30/bg15/bbffffbg60/bg238/7g35/7g14/7g44/7g11/7g17",
  "/bff3fffffbg35/7g44/7g12/eg22/bffbg56/bffbfeg12/bg16/6ffeffffffff3ffbffeg11/7ffeff7g14",
  "/bg69/eg11/bfbg10/effffffeg12/7ffffbbg17/3ffbff7ffffffffag26/7g38/efefffffffffeefeffff",
  "fffeeffeffeefeg73/efeffffbeg40/bg16/ebg47/bbffffbffffffff3g11/7fffefffffffffeg30/aff7g",
  "23/7g367/76eefffffffff7ffff77ffffffefffffffff7g11/77g34/77g23/7g12/eefffffffff7g30/eff",
  "ff7g18/beg35/bg14/77g10/3bfffffbffff3bfffff6feg14/3ffbfffffffffeeefffffffffbg40/"]

/-- Packed bitset 55 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask55 : Nat := sunMask% [
  "g25/7f7ff6fffff7ff6g15/7g12/efff7g20/7g53/77fffff7g10/7fffff77ffff7g17/7ffffff7g10/7g2",
  "1/7g10/e7g16/e7ffffffef6ff7g17/7ffff7g11/6fff6g69/efeg10/77g32/efe6ffeff7g44/7f6g11/7g",
  "15/7f6ff7ff7g14/6efffffffeff6ff7fffeg10/66ffff7g59/7ff7g11/7g23/7g20/7g29/eg17/efffffe",
  "fffeg25/eeffeffffffffeffeffeg16/eg50/eg39/efeg21/efeg34/eg19/7fffef7ffff67g10/77ffff7f",
  "ffffffffeeefffeff7fffff7g64/7g11/77f7fffff7ff7fffff7ff7fff7g17/7g13/7g282/7g29/eef6ff7",
  "g17/efeffffff7g34/e6g382/7g29/7fff7g37/7g21/7g32/7g86/7g133/eg11/7ffeff7ffffffff7ff6g7",
  "7/eg23/7g10/effffef67ffff77ffff76ffff7ffffffeg11/6ffeff7ffffffffeg23/eff6g10/eg27/efef",
  "ffffffffeefefffffffeeffeg14/eg64/efffffeg41/eg17/eg54/7f7ffffff6fffffff7ff77fffefeg38/",
  "6g23/eff6g129/e7g24/7g40/77fffff7g10/7ffffeg147/77eg10/7fffff7ffff7fefff77ffff7g11/77g",
  "23/eg10/77g23/7g12/eg10/7f7g30/eff7g20/eg50/7g13/7fff7f7efffff6ff6f67g16/7ffffffeffeee",
  "fffffffffeff7g32/7ffff"]

/-- Packed bitset 56 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask56 : Nat := sunMask% [
  "286f8ff82f8f08afff002f6fffffff032f4f99bf9f133f1f182f0fffffff402f5ff72f2f54ef4ffffffff0",
  "af0f466f4ff93f5f802fff002f0f002f1fb17f9f197f1f19df1f11df5fffdfdf11ff1fd9df9f337f3f995f",
  "5fffffff515f5ff77f3f915f1f1fdf1f115f1fd75f5ff95f5f115fff315fffffffff280fafffffff2fcf2f",
  "204f7ffc8faf212f2fa88faf711f3f3a2f2fffffff600f6fff2f2f300f2f2f5f2f711f3f6f4f6ff91f7f64",
  "cfff2f0fff200f3f200f8f882f0f088f0f000f4f988f8f012f0f888f8fffffff180f2fffffff4f0f4ff73f",
  "3ff41f0fff1f0f004f0ffffffff80f4f0fffff04ff0f0f0f1ff91f9f082f8f288f9f080fcfffffff093f8f",
  "faafaf5d5fdf181f8fffffff680fffff3fbf1f1f8f0f5fff080fff4e4fcfff0fcf4f2fff080f8f081f9fb2",
  "7fafffffff3aff2f727f6fbaffaf33ff7fbaffbf3b7f3f3a7f2fffffff727f6ff67f2f327f2f3fffaf327f",
  "2f76ff6ffe7f6f327fffffffff3b7fffffffff8faf8g13/9c8f8f8faf8fccffcffd9f9f9dff9fffffffcca",
  "fcffeafaffc9f8f8f9fff8c8f8fcecfcffc8fcf8c8fff8c8f8f9d9f9f280f8f0c2f0f088f0f2f2fff9f9fb",
  "ffb2f0f999f9fffffff9c8f8fffffffc8ffeffeaf3f182f0f4f5f5f080f0f4e6f4ff80fcf5d5fff080fff0",
  "81f1g13/888f0f801f5fd99fdf0fff0fa98f8f9f9f9f180f1fffffff400f4ffe2f2f112f0f1f1f1f000f0f",
  "464f4ffffffff10fff0f0f1f888fffbf8f8fafafaf8f8f9fcf8fcfff8f8f8faf8fffcfcf9f9fdfffffafff",
  "ffffcf8fcfffafffffffff9f9f9f8f8f8fcfcfcfffafef8f8fffafafaf9f9fdff11f9ffd3f1ffffffff11f",
  "5ff99f9ff33f3ff99fbff75f5fff1f1ffffffff19f5ff73f3ff11f1fff1f1ff75f5ff75fdffb9fdff11fff",
  "f11f5fffffff3f9f9f0f2f0f8f8f0f0f0f4fff8fffff2f0f9fcf8fff1f1f9f8f8fffffff4f1f5fff2f2f3f",
  "2f2f0f9f0fffffff4f4f4fff8fcf4f4fff4f0f0f0f0f1f280f8f882f0f088f4f222f6f98ff8fffffff89ff",
  "9f1f1f1f191f1fffffff401f4ff63f2fffffff8f9f8f2f2fffc64f4ff80f4f333fff000f0f191f1f322f8f",
  "982fff9f8f8f910f4f988f8f193f3f988f8fffffff180f0fffffff500f5ff63f2f10ff1f5f5f6f940f0f57",
  "4f4ff88f4f322fff101f0f900f1fbfbfbf8faf8f9f8faf8f8fcf9f9f9fffffff8f8f8fdfdfdfbf8f8fffff",
  "ffcfcfcfffbfbfbfafaf9f9f8fcf8f8fffdfdfff8fffafafff8f8fefffffff20ff8f08ff0ff8ff4f00ff4f",
  "f8ff8f1fff0f88ff8fd1ff1f3bg10/51ff5ffeffff14ff0f0fff0f54ff4f46ff6ff9ffdf00ffff8fff0f00",
  "ff1ff8ffcff82fcff89fcff22feff89fcffdbfcffffffff19fdff80fcffffffff00fcff62feff00fdfffff",
  "fff88fcff64fcffa2feff00ffff40fcff00fdff14f8f5f6f0f3bff2f5f4f4fd98f8f312f0f99ff8g19/550",
  "f5ff72f2f110f8f9f9f9f110f0f57cfcffd0f4f554fff556f4f11ffff680f9f6e6fef088f9f2a2fff988f8",
  "f1f2f8fcecfcf191f9f180f8fffffff480fcfff2faf18ff9f8f1f8f4a4f8f4f4fcfff1fcf888fff2a2faf8",
  "88f9f201fcf18ff4f4cdf4f005f4f9f9fcf013f4f889fcfffffff181f4fffffff611f5ff67f6f341fff8f9",
  "fef001f4f465f4ff89fcf8a9fff423f4f889fdf30ff8f1a2f0f7cef4f102f6ffaaf8fd56f4fbaafef757f5",
  "f1c2f0fffffff502f4ff62f6f112f4f1fffaf102f0f57ef4ff83f4f102fff902f0f10ff1fe88f8ffcaf8fa",
  "aafafa88fcfffffff99af8f888fff999f9f9faf8fffffffc88fcfffffff999f9f9fbf8fcccfcfffdfdffff",
  "fffaaefff888f8f888f9ff1bf9f1b7f3f1dbf1f313f7f9fff9f333fbf99bf9fd9bfdf1dbf1fffffff5f7f5",
  "ff73f3f373f3f1f3f1f133f1ffffffffd3f5f1f3fff953f1f133f1fffffff18ff0f188f4ffffffff89fcf3",
  "3ffaf988f8f111f5f980f0g15/2fff101f0f3fbf6f108f0f766f6fffffff988fff544fff180f3f28ff8f08",
  "ff0fc9ff8f04ffff9cffaf2fffff99ff9f11ff1f18ff0fffffff40ff4fffff3f11ff1f8fff8f20ff0f46ff",
  "4ff8ff4f01g10/00ff5f210f8f092f0fffffff030f4fffffff132f0f898f8fd31f1f198f1fffffff410f4f",
  "f72f3g13/43ff2f575f5ff90f4fffffff412fff89af9f282faf2faf2f08af4f0aaf5fbaefaf092f0ffffff",
  "ffd7f9f382f0g14/e2f2f19ff0f1f3f1f6c6f4f4e6f4ff82f4f082fff082f0f082fff208f8ff82f0f08af0",
  "fffffff988f8f0dff0f888f8f13ff9f1aff0fffffffcaffcff73fff3f0fff0f1f4f010f0f664f5ff84f4f0",
  "00fff8f8f8f311fff391f9ff93f1f59ff3f311f5g13/999f9ff19f1f191f1fffffff5f1f5ff73f3fffffff",
  "1f1f1fb33f3f777f7fff1f5f111fff5d5f5f151f1fff0faff8ff0ff88ffff66feffccfcff72f2ff88f8ff1",
  "1f1ff90g10/00f4fffffffff0f0fff1f0ff00f9ff7df5fffff4ff11ffff00f4ff19f1f"]

/-- Packed bitset 57 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask57 : Nat := sunMask% [
  "202f8ff82f0f08afff002f4fffffff012f0f99bf9f113f1f182f0fffffff402f5ff62f2f546f4ffffffff0",
  "2f0f466f4ff93f5f002fff002f0f002f1f315f9f197f1f19df1f115f5fdfdfdf117f1f99df9f337f3f195f",
  "1fffffff515f5ff77f3f115f1f1f5f1f115f1f575f5ff95f5f115fff115fffffffff200fafffffff2f8f2f",
  "200f7ff88faf212f2fa88faf311f3f3a2f2fffffff600f6fff2f2f300f2f2f1f2f311f3f6f4f6ff91f7f64",
  "4fff2f0fff200f3f200f8f082f0f088f0f000f4f988f8f012f0f888f8fffffff180f0fffffff4f0f4ff73f",
  "3ff01f0fff1f0f000f0ffffffff80f4f0fffff00ff0f0f0f1ff91f9f082f8f088f9f080fcfffffff093f8f",
  "faafaf5d5fdf181f8fffffff480fffff3fbf1f1f8f0f1fff080fff4e4fcfff0fcf0f0fff080f8f081f9f32",
  "7fafffffff3aff2f327f6fbaffaf337f3fbaffbf337f3f3a7f2fffffff727f6ff67f2f327f2f3f7f2f327f",
  "2f767f6ffe7f6f327fffffffff337fffffffff8faf8g13/9c8f8f8daf8fccffcffd9f9f9dff9fffffffcc8",
  "fcffeafaffc9f8f8f9fff8c8f8fcecfcffc8fcf8c8fff8c8f8f9d9f9f280f8f082f0f088f0f2f2fff9f9f9",
  "ff92f0f999f9fffffff988f8fffffffc8ffcffe2f3f180f0f4f5f5f080f0f4e4f4ff80f4f5d5fff080fff0",
  "81f1g13/088f0f001f5f999f9f0fff0f888f8f9f9f9f180f1fffffff400f4ff62f2f100f0f1f1f1f000f0f",
  "464f4ffffffff10fff0f0f1f888fffaf8f8fafafaf8f8f9f8f8fcfff8f8f8faf8fffcfcf9f9f9fbfffafff",
  "ffffcf8fcfffafffffffff9f9f9f8f8f8fcfcfcfffafef8f8fffafafaf9f9f9ff11f9ff93f1ffffffff11f",
  "5ff99f9ff33f3ff99f9ff55f5fff1f1ffffffff11f5ff73f3ff11f1fff1f1ff55f5ff75f5ff99fdff11fff",
  "f11f1fffffff3f1f9f0f2f0f0f8f0f0f0f4fff8fffff2f0f8f8f8fff1f1f9f8f8fffffff4f1f5fff2f2f3f",
  "2f2f0f1f0fffffff4f4f4fff8fcf4f4fff0f0f0f0f0f1f200f8f082f0f088f0f222f6f98ff8fffffff88ff",
  "9f1f1f1f191f1fffffff401f4ff63f2fffffff8f9f8f2f2fff464f4ff80f4f333fff000f0f111f1f300f8f",
  "182fff9f8f8f100f4f988f8f113f1f988f8fffffff180f0fffffff500f5ff63f2f10ff1f5f5f4f100f0f56",
  "4f4ff80f4f322fff101f0f100f1fbfbfbf8faf8f8f8f8f8f8fcf9f9f9fffffff8f8f8fdfdfdf9f8f8fffff",
  "ffcf8fcfffbfbfbfafaf8f9f8f8f8f8fffdfdfff8fffafafff8f8f8fffffff20ff8f08ff0ff8ff0f00ff4f",
  "f8ff8f0fff0f88ff8f11ff1f3bg10/51ff5ff6ffff10ff0f0fff0f44ff4f46ff4ff9ff5f00ffff0fff0f00",
  "ff1ff8ffcff82fcff89fcff22feff89fcff9bfcffffffff11fdff80fcffffffff00fcff62feff00fdfffff",
  "fff88fcff64fcffa2feff00ffff00fcff00fdff10f8f192f0f3bff2f5f4f4f998f8f112f0f99ff8g19/510",
  "f5ff72f2f110f0f9f9f9f110f0f574f4ff90f4f554fff554f4f11ffff280f9f6e6fef088f9f2a2fff988f8",
  "f0f2f8fcccfcf191f9f180f8fffffff480fcfff2faf18ff9f0f1f8f080f8f4e4fcfff1fcf888fff2a2faf8",
  "88f9f201fcf08ff4f4cdf4f001f4f9f9fcf013f4f889fcfffffff181f4fffffff401f5ff67f6f101fff8f9",
  "fcf001f4f465f4ff89fcf889fff001f4f889fdf30ff8f182f0f5cef4f102f4ff8af8f556f4fbaafaf557f5",
  "f182f0fffffff502f4ff62f2f102f0f1fff0f102f0f566f4ff83f4f102fff102f0f10ff1fa88f8ff8af8fa",
  "aafaf888fcfffffff89af8f888fff999f9f9f8f8fffffffc88fcfffffff999f9f8f9f8fcccfcfffdfdffff",
  "fffaaafff888f8f888f9ff13f9f193f1f19bf1f113f5f9fbf9f333f3f99bf9f99bf9f193f1fffffff5f7f5",
  "ff73f3f333f3f1f3f1f113f1ffffffff93f5f1f3fff113f1f113f1fffffff18ff0f188f0ffffffff89f8f3",
  "3ff2f988f8f111f1f180f0g15/2fff101f0f3f3f2f100f0f766f6fffffff988fff544fff100f1f20ff8f08",
  "ff0f88ff8f00ffff98ff8f0fffff99ff9f11ff1f18ff0fffffff40ff4ff7ff3f11ff1f8fff8f00ff0f46ff",
  "4ff8ff4f01g10/00ff1f210f8f092f0fffffff010f4fffffff012f0f898f8f111f1f190f1fffffff410f4f",
  "f72f3g13/01ff0f575f5ff90f4fffffff010fff898f9f282f8f2f2f2f08af0f082f5fbaafaf092f0ffffff",
  "ff93f1f182f0g14/e2f2f18ff0f1f3f1f4c6f4f4e6f4ff82f4f082fff082f0f082fff200f8ff82f0f088f0",
  "fffffff988f8f01ff0f888f8f11ff1f18ff0fffffffc8ffcff73fff1f0fff0f1f0f000f0f464f5ff80f4f0",
  "00fff8f8f8f111fff311f9ff93f1f19ff1f111f5g13/999f9ff11f1f191f1fffffff5f1f5ff73f3fffffff",
  "1f1f1f333f3f777f7fff1f5f111fff555f5f111f1fff0f8ff8ff0ff88ffff66f6ffccfcff32f2ff88f8ff1",
  "1f1ff80g10/00f4fffffffff0f0fff1f0ff00f1ff75f5fffff4ff11ffff00f0ff11f1f"]

/-- Packed bitset 58 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask58 : Nat := sunMask% [
  "fffffffdffbffdfffffdg14/effffffff7fffffdg11/5ffffffffbg14/5g11/dfffffcfffff4ffafffffbg",
  "17/7g17/3fffffbg11/7g14/77f7fbf7f7fbffffff77f7ff7ff7fff7fffff7g27/bfff7g11/bfffff7g11/",
  "3g14/7ffffffff3fbfffbfbfffbff7ffffffff7fffff7fffffffbffffff7ff3g20/cffeffeffffffff6g14",
  "/dff7fffffffeffffff7ff7fffff7ffffffffdff7ffffffffcff6fefffffe6g29/cg11/dffeffeffeffddf",
  "ffffdg47/dfeffffffffeffeffeg16/bfff7g17/7fbeffffbfff7fffff6ffffffff7fffffeg17/7fffff6f",
  "f6ffeff6ffeg142/bfffffbg11/bg66/eg17/efffffeg20/7ffeffffffbfffffffafbfffffbfbfffff7f7f",
  "ffffffffbffffe7f2fbf3fbfbfbfbff73f3ff67f6ffffffff77fffbf3f3g17/bg11/efffffafffffbg25/e",
  "fffeg21/dfbfefffefffffffeg265/bfffffff7fffffffbg36/73ffff77f7g15/3ffff77f7fff7f7ff77g1",
  "1/3g15/bg18/dff3fbfffbfffffffff5f6ffffffff53ffff6ffffbfff3fffdffff51f3ff7ff7ffcdf6ffff",
  "fffb41f2ff6bf3fffffffffbfbg11/eg13/efdfefffdfffffdfffffffffeg19/bfafffdg21/efffeg14/df",
  "fbffffffffcffeffeffffffff2faeffaff5ff7g14/5g14/3fefffaff5ffffe6ffeffdg10/afff2ff6ff3ff",
  "ffffffdbg13/efffbffffdffeffffffff5dg17/3ffff77fefff9g10/d9g13/efff7ffff5ffeff77g25/eff",
  "fbfafffffbfffffag20/77fffffffafff7fffffbfbfff3f7fffffefffffffff7ffff77f6g20/dg12/bfaff",
  "fffaffedfefff3fbffd5feffffffffd7fffff7fafffffbfff3fffffdfffff7feffffffffcfffffe3faffeg",
  "11/dfffffdff7ffcffefffffeffdff7fbeg11/dg17/6ffffbg12/5g11/dffeffefffff6ff6g15/bfbfffff",
  "7ffeffeffebfafffff6ffffffff7ff7fff7feffffffff77ffffeffefff7f7fffffffffbfbff7ff6fff7f6f",
  "f67ffff6ff2ffeffbg131/bffffffffdffffbfffbfffffbfbffffffdffffffff7fffffffff7ffff7ff3fbf",
  "ff3fffbfbfff7f7ffffffffd7fffffffffb53f3fff7f3g11/bfbdg12/bg10/effefbf9ffffdffeg19/bfbf",
  "bffffffffd9fbg14/cg12/bg46/7ff7fffffeg11/efffff7fffff7ffffffff7ff7g26/7ff7fffffffbg27/",
  "2fffffffffdffffddf7ffffffff57ffff77f3g14/7ff3ff77f7ffd5g19/bfffffffbfffffbdff7ffeg23/d",
  "g34/bffffffdff7fefff6ffdff7ffcffffacff7ffeg11/dffffffff7g11/effdffffefffeff7g16/efffef",
  "f77fffff7fffef5feff5df7fefff7ffdffffec7fffefdfeff77g13/bfffff7g26/7ff7g15/3ffff77f7g14",
  "/73f3fffffffff7g11/7f7ff73g10/dg17/eg11/efffffdfffffddg11/bg11/9fffffbfffffbg16/dfffff",
  "c9fffffbfff"]

/-- Packed bitset 59 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask59 : Nat := sunMask% [
  "g10/bg32/7fffffdg20/bg38/dffffffffbg17/7g23/bg33/7f7g14/7ff7fffffffff7g31/7g11/bg17/bg",
  "23/3g11/bg11/7g20/7ff3g140/eg17/effeffddfffffdg58/effeg23/7g20/effffffff7fffff6g14/eg2",
  "3/6ff6g236/eg17/efffffeg20/7ffeg32/7g14/e7f7fff7g16/67f6fffffffff7fffff7f7g435/7g23/7g",
  "11/7g11/7g53/df6g14/7ffffffff7g14/7ff7g14/51f3ff6ff3g128/dg11/cffeffeg11/effeff5ff7g29",
  "/7fffffeffffffff6ffeg17/6fffff7fffffffffbg13/efffbg16/5g23/77g35/7ffff5ffeff77g29/bfbg",
  "11/bg29/bfff7fffffbfbg21/7ffff7g23/dg14/afffffffffdfffff7fbffd7feg17/bfffffbfff3g11/7f",
  "eg41/7ffdffefffffeffffffffeg11/dg17/6g41/6ff6g15/bg10/efffffebg16/7g23/eg23/7g17/6ffff",
  "feg134/bffffffffdffffffffbg23/7g17/3fffffbfffbg28/73f3fff7g16/dg12/bg10/effeffffffffdf",
  "feg21/bg209/dffffdg89/eg23/dg65/cfffffeg11/dffffffff7g11/eg11/eg26/77fffff7fffffffeg21",
  "/7fffffdfeff77g243/"]

/-- Packed bitset 60 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask60 : Nat := sunMask% [
  "g136/7g23/bg31/bfffffbg53/bfff7g11/bg17/3g23/bfffffffbfffbg25/bfffffffff3g20/efffffeg2",
  "6/7g44/eff7fffffffeeg29/eg17/effeg68/effeg19/bfff7g19/beffffbfffffffff6g14/eg23/eg11/e",
  "g142/bfffffbg11/bg84/efffffeg23/effffffbg15/bfbfffffff7g14/e7f2g15/3f3ffeg16/bf3f3g29/",
  "eg79/eg325/7g29/7g17/7g15/bg39/eg33/3f3g11/efffffffff3f3fffff3fffffffffbfbg11/eg13/eff",
  "feg39/bfag25/efffeg26/effeffeg10/eeffefffff7g31/eg12/eg16/efffefffff7g23/eg45/7feg41/e",
  "g33/bfbg11/bg39/bfbfff3g61/eg11/eg11/eg17/eg65/7ffeffefffffefffffffbeg29/effffbg30/eff",
  "fffeff6g15/bg10/efffffebg40/eg18/bg11/7ffffefffffefffffeg134/bg13/bfffbfffffffbg15/7g1",
  "7/3fbfffbfffbfffffff7g19/bf3f3fff7g13/bfbg24/effeg11/eg19/bfbfbfffffffffbfbg14/eg12/bg",
  "221/7g40/eg58/bg11/eg17/aefffffeg20/7g11/efffffffefffeg37/ef7fefffff7feg12/effffefffef",
  "ff7g148/eg11/eg36/bg11/bg22/effffffbfff"]

/-- Packed bitset 61 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask61 : Nat := sunMask% [
  "fffffffbffbf7bffff73g10/7bff6fffffff77ff7g17/7ff7ff7f7fff6ffffffff3ff3f7fffffffff7ff7f",
  "ffff3ff2f73ff3g17/7ff3g11/bff3fffffbff3ff3fffff7g20/bff7fffff3ffbffbff7ffffffff7ff7fff",
  "ff3g22/2fff6fbbffffffffaf2faf2faaafaf7bff3g13/eeefffffffff3aef2fafffaf73bf7f6fffffffff",
  "7f66ffff2fffff76ef7g11/7feeffef66efffffefef6fef6g17/7g20/eff6fffff7f7fff7ffffffffeff6f",
  "ffffff66g16/3fbfbf2affff7eefffffffff2bbfbffaafbf7g17/6eefffffffff3fbfffefffff3bbfff6ef",
  "fffffefff6fffff6effff2abfbg13/bffffffbg11/bff7fbbffbfbbffff7fff7fffffff7fff7fffff7g11/",
  "bf3bg14/7f7g11/3bg136/baffff3fffffbg11/bbg23/efffffeg16/7ffffffeg10/7fffff3affff3ag16/",
  "bbffffe2bffffbbfff2fff2fefefefbfbfbf7fff7fffffffefefeffeef6f3baf2fbfbf3f33bf3f6eg11/7f",
  "fff3fff3g13/bfffbg17/bg53/bfffffbg284/afffff2affffbffeffffffffbg23/eff6ff7ff7g11/effff",
  "ffff6fffffeef6ff7ffffffff7fffff7g13/bfffffbfafffbbaffffbbfffbbg10/7fefffffffff7g25/bg1",
  "1/efffffffff7fffffbbag11/bfbfffffffefag15/efafafffffffffefefffffffffeg19/ag25/efffeg13",
  "/bbfffffaffffbbfffffbffffbfffffeefffffbg28/beffffag11/eeg16/afffffaag17/effeff6eg13/ef",
  "fffffff7g17/eefeff6ffeffeeg22/effeffffffff6ffeff7eg15/3bffff7ffffffbffbf3bbfbfbbg22/7g",
  "11/3bbfbfbfbfbf3bbf3g13/7fffff77ff7g19/eaffffabffffbfffafbfffafeeffefbfffbfffffeffffff",
  "feeffefffffeffeffffag11/eg11/eefffffbffafbaffbfffffffbbffff7eff6f32ffffbfbfef3bbf6fbab",
  "g13/efffffff7fff7ff6ff6fffffffbfffef33bf7ffffffffefffffeffff72ff6fbabg10/bbf3ffeff6ff2",
  "affffbafafffff6ffaafeff7ff7fffef6g11/7fffffffffef6fffffffffbfbff7fffffeff6ff6fffff2ff2",
  "ff2ff3fffffffffbfbfaaffefbbbfffffffffbbafbfaaag11/efffffffffeeefeg13/bfbfag19/efffffaa",
  "ffbfefafbffffffffbff3fbfff7f3fffffbfffbf7fffffbffffffbffff7fff7fffffff7fff7ff7ff7f3fff",
  "3fffffff77ff7g13/7ffffff7ff7f3fff3g11/bfbeffeg13/bfffafbeafefbfbfffffefeg15/efffbfffaf",
  "bfbfffbfbfbg14/eg10/beafbg127/bbg10/abafffffffff3bbfafabafaff3bfbg13/6feffff7g16/73fff",
  "f77ffffffefeg13/bbafbfffffffbfbfbfbbffffbbbffffbffbg47/bfbfffbg25/bffffffbbg13/7f6eff6",
  "fffffffffefef7fffffeeefef7g29/7fefffefff6f77ff7f66g23/7g12/bf3f7fff7f33bg22/3bf3f7g21/",
  "7fffffffffbf3fb3bf3g11/7fffffff7fff7ff7bf3ffffffffbfffffeg12/efffffeffffaeffff3g17/eeg",
  "46/2g10/"]

/-- Packed bitset 62 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask62 : Nat := sunMask% [
  "g34/eg77/eg23/7g17/7fffffbffbff3fffff7g20/bg11/bg46/bfff7g11/bfffff7g11/3g31/bfffbffbg",
  "22/bg37/efffffff7g17/7g35/7g11/7fffffffeeg18/bg28/aafbg21/eg11/bg16/effffffeg10/efffff",
  "affbg13/bg21/7fbbffffbfffffffff7g17/7g14/bg14/7g151/bbg10/bg42/eg41/affffbeg23/effffff",
  "bfffefffefefefefbfbfffffff7fffffffefeffffeef6fffbfbfbfbfbfffbf3ffeg16/bg39/bg463/bg23/",
  "bbg12/eg35/bg11/eg17/eg11/bg27/efefefffffffffeg11/eg19/ag25/efffeg43/eeg40/eg12/eg16/e",
  "ffffffeg38/eg35/eg41/efffeg31/bg53/bfffbg169/7ffeffffffffefffffefbag14/eg14/eg17/bg11/",
  "efffffefffffaff6g14/bbfffffff7ffefffffbafafffff6g11/7fffffeg33/bfbg11/6ffefffffaff2ffa",
  "ffbg128/bffffbg11/bfffbfffffffbffffffbffffffff7g17/7fffffbg11/7g23/7fbg17/bg24/eefeg11",
  "/eg23/bfffffffffbfbg14/eg10/bg131/bg29/bbffbg73/bbg17/bg64/bg29/bffffffbbg19/7ffffffff",
  "fefefffffffefefeg37/efffefffff7feg156/bg18/eg10/ag24/eg46/ag10/"]

/-- Packed bitset 63 in the quad geo6r10neg y certificate. -/
noncomputable def certificateQuadGeo6R10NegYMask63 : Nat := sunMask% [
  "g18/7g11/7g11/7g93/7g17/7fffffbfffff7fffff7g23/7fffff3g49/6fff7g11/bfffef7faaafbf7fff3",
  "g13/eeeg10/aef3fbfffbfffffff6g11/6effffag23/eeg12/efff6fef7g17/7g20/eff7fffff7g17/7fff",
  "ffffeg24/eg23/bg53/eg23/ag38/7fbbffbfbbffff7fff7fffffff7fff7fffff7g29/7f7g11/bg138/eg1",
  "0/bg11/bbg23/efffffeg23/eg10/7ffffffbffffbag34/6fffffefeg13/7g14/eefffffeg15/7eg34/bg2",
  "1/bg579/bg27/efafbg21/eg19/ag25/efffeg140/effeg17/eg26/eefeffeffeffeeg37/efffeg31/bg47",
  "/bfbfffbg169/7eff6f7fffffbfffefffffefbag14/efffffff7fff7ffeg29/efffffefffffbffeffeg11/",
  "bfffffeff7fffffffffefafffff6g11/7fffff6g21/ef6g20/eff6g11/affaff3fffffffffbfffeeffeg15",
  "/efffeeeg21/eeefeg37/effffffbffffefafbg17/7g13/7g17/7fff7fffffff7fff7fffff7g62/effeg21",
  "/bg11/efeg23/afbg24/eg10/beafbg127/bbg22/7fffefebafbg19/7g37/eg46/bffbg47/bfbg36/bg16/",
  "eeff6fffffffffefef7ffffffeefff7g35/efff6fffffff6eg40/7fffff7g108/bg29/ag82/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R10NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R10NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R10NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R10NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R10NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R10NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R10NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R10NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R10NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R10NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R10NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R10NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R10NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R10NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R10NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R10NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R10NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R10NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R10NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R10NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R10NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R10NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R10NegYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R10NegYMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R10NegYMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R10NegYMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R10NegYMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R10NegYMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R10NegYMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R10NegYMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R10NegYMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R10NegYMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R10NegYMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R10NegYMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R10NegYMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R10NegYMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R10NegYMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R10NegYMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R10NegYMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R10NegYMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R10NegYMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R10NegYMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R10NegYMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R10NegYMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R10NegYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R10NegYMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R10NegYMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R10NegYMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R10NegYMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R10NegYMask49
private noncomputable def m48 : Nat := certificateQuadGeo6R10NegYMask50
private noncomputable def m49 : Nat := certificateQuadGeo6R10NegYMask51
private noncomputable def m50 : Nat := certificateQuadGeo6R10NegYMask52
private noncomputable def m51 : Nat := certificateQuadGeo6R10NegYMask53
private noncomputable def m52 : Nat := certificateQuadGeo6R10NegYMask54
private noncomputable def m53 : Nat := certificateQuadGeo6R10NegYMask55
private noncomputable def m54 : Nat := (sunMask% ["g3600/"])
private noncomputable def m55 : Nat := (sunMask% ["g3600/"])
private noncomputable def m56 : Nat := certificateQuadGeo6R10NegYMask56
private noncomputable def m56c0 : Nat := certificateQuadGeo6R10NegYMask57
private noncomputable def m57 : Nat := certificateQuadGeo6R10NegYMask58
private noncomputable def m58 : Nat := certificateQuadGeo6R10NegYMask59
private noncomputable def m59 : Nat := certificateQuadGeo6R10NegYMask60
private noncomputable def m60 : Nat := (sunMask% ["g3600/"])
private noncomputable def m61 : Nat := (sunMask% ["g3600/"])
private noncomputable def m62 : Nat := certificateQuadGeo6R10NegYMask61
private noncomputable def m63 : Nat := certificateQuadGeo6R10NegYMask62
private noncomputable def m64 : Nat := certificateQuadGeo6R10NegYMask63
private noncomputable def m65 : Nat := (sunMask% ["g3600/"])
private noncomputable def m66 : Nat := (sunMask% ["g3600/"])
private noncomputable def m67 : Nat := (sunMask% ["g3600/"])
private noncomputable def m68 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [41, 63103, 82018, 40274, 52911, 9126, 37837, 52744, 128, 156, 40292, 129949, 29875, 63139,
    9164, 9311, 22495, 49511, 127060, 129397, 186, 119877, 235645, 200155, 281, 38277, 35297,
    54915, 63278, 27673, 127186, 127036, 234, 9386, 53943, 34797, 100720, 49584, 242816, 127295,
    34227, 89247, 318459, 9618, 234823, 127329, 226075, 40989, 50259, 63665, 111632, 114076,
    200183, 38353, 34436, 63728, 117824, 265275, 145700, 34329, 98489, 223548, 181406, 243016,
    76432, 91689, 86936, 249214, 214241, 64135, 262668, 300114, 118008, 86924, 175582, 131712,
    234868, 51117, 56675, 33710, 111592, 86701, 202434, 91010, 23831, 262530, 76551, 77937,
    130275, 81050, 242223, 231718, 24286, 63760, 1221, 41190, 64637, 1440, 215099, 64177, 23684,
    221484, 81056, 272804, 103440, 10174, 37611, 76214, 38498, 55985, 1255, 91733, 323358, 1551,
    225843, 80762, 56131, 120581, 127990, 247070, 63945, 55605, 89704, 241157, 1579, 10447,
    226144, 10456, 131921, 2017, 82417, 190202, 92208, 252325, 173446, 121950, 11315, 278834,
    38850, 39335, 34933, 137949, 23753, 11163, 101452, 224073, 77992, 170676, 65821, 66572,
    196811, 137726, 236868, 102901, 152015, 215727, 166160, 166193, 65487, 275282, 65541, 121126,
    121155, 121997, 181523, 241220, 14467, 216156, 303746, 242372, 92394, 148158, 4097, 131457,
    111332, 278720, 12771, 4748, 122529, 137584, 111254, 176436, 137609, 159041, 165188, 34338,
    184157, 257345, 102822, 241655, 211052, 131799, 170598, 2401, 128037, 25158, 145860, 196277,
    163321, 121319, 209188, 202560, 128092, 241278, 185925, 40366, 130472, 54104, 87421, 247130,
    30463, 81306, 185571, 325565, 109863, 112300, 48714, 132324, 12533, 242328, 119150, 247502,
    185993, 300131, 294989, 345595, 78292, 32334, 14418, 231760, 226899, 115215, 248916, 43349,
    57328, 15374, 51508, 176620, 93110, 226914, 13455, 14601, 66130, 145972, 98750, 43832, 57430,
    110202, 114652, 253079, 223441, 118100, 128508, 289212, 225041, 211373, 211990, 279858,
    213809, 226642, 52077, 144572, 78753, 67413, 165088, 40546, 77827, 93435, 81628, 118466,
    58675, 67592, 68901, 209388, 82485, 155653, 42045, 65244, 101166, 89987, 210111, 285168,
    236097, 207205, 191630, 100381, 137357, 82597, 343851, 1901, 131841, 83792, 221975, 35785,
    112179, 341794, 198181, 128214, 135122, 25478, 66651, 58764, 226811, 105984, 57235, 132380,
    106028, 188725, 185981, 13268, 143339, 77520, 37672, 121648, 13338, 101677, 290893, 176545,
    163529, 135188, 43284, 196831, 211031, 42459, 230924, 200780, 66850, 251788, 200241, 4476,
    243794, 312680, 144530, 152157, 43510, 138602, 183324, 67841, 152161, 215894, 102264, 235825,
    267507, 53169, 4642, 43571, 3927, 122390, 156270, 2955, 201700, 112817, 138951, 91133, 207288,
    43615, 232914, 195518, 191732, 42820, 133820, 59068, 159617, 68884, 198081, 110340, 15553,
    39719, 102548, 12917, 39119, 82710, 251180, 289223, 30574, 115631, 93466, 135382, 37485,
    155240, 53284, 242012, 38168, 36170, 251151, 103832, 2496, 36190, 101550, 25213, 240865,
    305014, 128202, 275853, 15195, 34981, 163151, 15205, 185600, 14255, 306187, 15269, 58067,
    205707, 112581, 25613, 105261, 252888, 12633, 159451, 13360, 57313, 33968, 78322, 203411,
    222449, 101300, 261928, 106316, 53513, 67361, 262277, 210249, 15748, 286943, 139273, 113102,
    100118, 204013, 287406, 192604, 207743, 260974, 358690, 139305, 15857, 346735, 296511, 115982,
    360480, 190441, 285508, 342296, 110481, 178012, 211717, 69561, 190489, 223849, 356841]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [216443, 263110, 69605, 297860, 267861, 167036, 263663, 167068, 5168, 49767, 300728, 320733,
    192803, 349395, 148816, 287500, 53580, 340327, 174138, 345878, 207978, 212208, 287563, 224530,
    263793, 352466, 84533, 359648, 304144, 259284, 319397, 312130, 118984, 329911, 313419, 227498,
    300825, 208071, 359490, 220575, 32780, 84601, 211585, 330237, 5762, 281544, 197102, 276722,
    332623, 321558, 319224, 204383, 298159, 291498, 354328, 79242, 289326, 157353, 356671, 264112,
    123415, 264154, 336548, 129777, 340864, 357377, 333980, 237140, 313954, 271527, 71157, 44862,
    356677, 271566, 360221, 71302, 6257, 241402, 128792, 132729, 360395, 274633, 190739, 238930,
    291839, 261578, 363786, 273554, 240636, 193367, 268320, 209638, 167841, 178942, 123933,
    193663, 236930, 196431, 323115, 354411, 259609, 344547, 268786, 292106, 154846, 314914,
    316731, 305513, 360687, 136836, 296662, 124767, 295796, 233914, 60489, 245441, 337232, 249919,
    289870, 248250, 96274, 271958, 153847, 314549, 315768, 323827, 342575, 360430, 357078, 201904,
    131496, 283793, 280782, 158441, 242530, 330042, 158518, 250061, 161204, 8550, 363187, 265637,
    316983, 360434, 229070, 8753, 218384, 221122, 218417, 274202, 284117, 49275, 125971, 338412,
    169277, 236991, 337362, 141820, 296080, 214765, 355406, 352353, 107791, 180182, 330079,
    151131, 300190, 180257, 133245, 188029, 126181, 117248, 108055, 189823, 249039, 301436,
    269568, 213300, 235399, 191529, 310349, 229490, 345712, 327262, 250675, 240720, 252236,
    108232, 288564, 292790, 241559, 21030, 117341, 296235, 169437, 142261, 308457, 117369, 218964,
    37054, 119470, 344717, 312588, 126522, 267234, 37544, 126551, 356742, 137099, 137106, 219078,
    274392, 80012, 339603, 265997, 50140, 130943, 199805, 304857, 108917, 321338, 265028, 279239,
    47720, 321376, 352048, 169851, 33460, 129853, 324802, 22019, 344991, 310857, 133598, 88324,
    129351, 246849, 346652, 49433, 176277, 172697, 142993, 229946, 221408, 54544, 337491, 109505]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [37173, 261377, 29814, 22329, 30941, 54796, 91379, 27467, 22355, 29847, 80344, 127003, 158862,
    52716, 85303, 235478, 63258, 91370, 33571, 100783, 98431, 54890, 235659, 100624, 22649,
    119825, 232082, 127154, 397, 302055, 83134, 98436, 83188, 31202, 136633, 33742, 80335, 27929,
    22576, 34758, 38291, 214809, 34836, 75786, 75662, 206990, 27706, 127322, 304, 48277, 104204,
    232004, 33567, 33861, 214863, 127094, 161558, 75634, 34748, 314612, 55959, 164734, 55675,
    85540, 99603, 256879, 234851, 185187, 37263, 55014, 33678, 203576, 27903, 111996, 23554,
    75680, 109580, 37895, 10227, 145523, 120208, 31351, 250930, 111922, 104300, 251728, 22912,
    134916, 1597, 54059, 258537, 240204, 42223, 1558, 171000, 251604, 55784, 82346, 31448, 226043,
    54582, 38199, 155197, 161630, 295140, 235047, 65983, 137389, 49682, 14456, 11047, 51666,
    154154, 243056, 98601, 120621, 1157, 63978, 170497, 30061, 164737, 170376, 88941, 188703,
    1196, 1292, 76839, 10078, 77233, 90975, 206346, 266940, 102789, 332940, 66504, 287114, 103537,
    87186, 247448, 87234, 24528, 101663, 33962, 122929, 51951, 98941, 112466, 144020, 58792,
    105399, 266824, 159248, 78544, 58648, 41101, 76767, 31796, 159009, 164683, 248896, 99705,
    131123, 55870, 23707, 109733, 111138, 64769, 213713, 80620, 35884, 81100, 82550, 42026,
    287255, 156079, 80832, 314741, 91965, 153158, 65948, 130322, 48682, 57066, 38984, 129985,
    243507, 86400, 92015, 192122, 203333, 196963, 285192, 25347, 311901, 183640, 165546, 53409,
    152781, 200342, 118163, 147816, 128239, 290873, 112609, 152077, 57298, 122199, 3585, 260768,
    37632, 37710, 93746, 43442, 122287, 105376, 176947, 211083, 93188, 12668, 201685, 85679,
    159550, 290663, 52859, 263406, 159265, 25746, 14802, 253326, 114693, 265416, 300240, 251165,
    203465, 176731, 207368, 25994, 219909, 91164, 82289, 43079, 111733, 35434, 100454, 295251,
    227294, 107183, 261537, 212175, 244311, 139778, 214502, 154721, 244577, 295050, 82863, 338257,
    338840, 152539, 153708, 290347, 46378, 254817, 320227, 320253, 260100, 125547, 324636, 197146,
    73807, 319105, 312571, 251477, 142211, 175087]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [22266, 22282, 103794, 106, 98406, 258488, 75548, 50762, 242802, 83229, 158946, 169973, 336,
    214703, 232504, 64034, 88731, 196747, 109662, 184657, 119927, 164313, 80780, 30159, 221782,
    76116, 56178, 190079, 77287, 290434, 80917, 87438, 173258, 39345, 144713, 203764, 210165,
    111674, 36376, 146022, 77068, 134324, 178208, 212249, 157178, 79110, 242486]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [22282, 106, 103794, 34170, 75461, 75548, 242802, 249171, 246919, 33629, 185110, 336, 164313,
    111059, 232504, 102515, 127205, 64034, 55711, 101437, 80780, 219662, 23403, 56178, 196747,
    64478, 302178, 87438, 144830, 198, 27575, 235962, 160922, 2128, 38924, 30159, 104487, 102208,
    104608, 77287, 290434, 191636, 14230, 39345, 203764, 105358, 25734, 146022, 77068, 261749,
    352852, 328773, 300785, 261008, 5479, 5516, 157178, 60979, 199026, 195944, 325805, 194562]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [27434, 22282, 106, 37302, 34170, 98406, 75461, 109531, 75999, 33629, 111545, 164248, 158946,
    30159, 64034, 136880, 224034, 48318, 136199, 76116, 117989, 109662, 184657, 191636, 198,
    235962, 10009, 160922, 32174, 80780, 237113, 23888, 64478, 104622, 43165, 56377, 42180,
    314814, 39345, 92940, 144713, 111674, 145891, 281799, 224881, 42649, 306236, 25020, 178208,
    148931, 79110, 124925, 73141]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [22266, 27434, 40836, 98406, 75999, 75548, 50762, 158946, 169973, 336, 83229, 109531, 221459,
    54810, 164313, 88731, 48318, 75461, 136880, 235962, 85360, 10474, 117989, 181345, 109662,
    119927, 198, 215042, 160922, 240887, 3217, 321713, 101437, 30159, 235678, 76116, 219642,
    190079, 184657, 77287, 290434, 56377, 92941, 144713, 210165, 111674, 36376, 42649, 43028,
    25020, 93451, 291215, 178208, 79110, 309870, 305582, 97475, 194690]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [37173, 22329, 54796, 22282, 22355, 34170, 29847, 48158, 75461, 164248, 100624, 33567, 100783,
    106, 127274, 214863, 63258, 33629, 91370, 85303, 22576, 214809, 22649, 34758, 127094, 127154,
    119825, 54890, 9332, 75658, 98431, 235659, 37649, 397, 260, 34836, 98436, 33742, 111545,
    38291, 75786, 232082, 63523, 75807, 109598, 184812, 83188, 136633, 257049, 234851, 232004,
    203576, 111085, 250930, 64478, 56178, 144453, 85540, 111996, 134096, 243107, 196747, 153740,
    144830, 198, 226035, 27903, 197665, 753, 235962, 9584, 101072, 1151, 80780, 55784, 1292,
    85428, 134916, 2128, 80740, 32174, 24292, 222235, 104487, 241185, 31448, 170388, 42223,
    129985, 49682, 191636, 136195, 55711, 38924, 154154, 23238, 248896, 88941, 1196, 64034,
    109978, 10078, 155197, 163473, 166158, 25261, 65439, 235047, 2713, 52808, 57140, 185341,
    136596, 87263, 159248, 220387, 160922, 57642, 10419, 1035, 243056, 98601, 120621, 1157,
    109733, 260746, 155601, 11175, 49666, 206346, 37357, 102789, 104622, 302178, 222047, 103537,
    295140, 155918, 48682, 24485, 87234, 184203, 25347, 231202, 236894, 183640, 165546, 112218,
    200323, 39345, 66751, 152077, 122929, 52583, 198225, 281799, 93188, 266824, 258685, 177387,
    52859, 130002, 170785, 13662, 166902, 192005, 251165, 90417, 123315, 91154, 32132, 41101,
    224969, 31797, 185206, 31303, 159009, 99705, 55870, 89416, 64769, 80823, 165175, 160619,
    243122, 287255, 78010, 261834, 43165, 314741, 91965, 56377, 165485, 263251, 285192, 109882,
    152781, 118163, 128239, 122923, 153192, 307536, 293894, 232639, 122167, 144924, 238296,
    230067, 235057, 237198, 181754, 100406, 143358, 80725, 93746, 251622, 147947, 43442, 105358,
    122287, 226592, 12668, 201685, 32402, 200371, 253069, 290663, 25734, 209358, 290675, 314586,
    25746, 153816, 134316, 14802, 78525, 253326, 219881, 87581, 147415, 135339, 106810, 106823,
    209827, 203465, 30548, 100082, 48934, 14135, 77924, 4944, 253579, 319327, 148480, 35434,
    339146, 209414, 161375, 204060, 211520, 212175, 139595, 346263, 70140, 300785, 174144, 116490,
    35072, 182052, 148935, 351007, 139778, 214502, 44619, 70778, 311543, 82863, 319521, 319583,
    338840, 153708, 96258, 290347, 350896, 46378, 60979, 254817, 179639, 19006, 199026, 19024,
    163951, 61251, 96620, 46600, 125334, 301241, 324636, 151087, 73807, 231323, 144094, 319105,
    110806, 296174, 312571, 194562, 326358, 250129, 175087, 108530, 311398, 151512, 133366,
    130898, 86243, 199738, 339631, 260581, 316310, 21606, 342679, 202155, 311010, 126922, 169937,
    188590]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [261377, 27585, 30941, 22369, 91379, 103794, 127003, 75680, 33571, 75548, 27706, 48277, 111922,
    80344, 232504, 185110, 215080, 145523, 55315, 127322, 31202, 33861, 54905, 164313, 309312,
    206990, 111059, 104204, 127205, 89430, 161558, 184235, 230868, 102515, 260731, 55959, 49888,
    54059, 131123, 219662, 54582, 99603, 10731, 113832, 87438, 247448, 249171, 22528, 75634,
    80335, 320516, 170981, 101437, 171000, 82346, 170376, 76839, 23403, 258537, 104300, 117898,
    77287, 159159, 243156, 311901, 226789, 101663, 290873, 222559, 144020, 215991, 146022, 343890,
    216093, 306236, 36494, 82289, 5516, 157178, 295050, 195944, 327978, 180297, 264798, 250238,
    151700]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [27585, 22350, 22369, 22427, 103794, 75749, 30032, 9290, 75680, 40851, 27706, 172730, 231397,
    34285, 75548, 48277, 152857, 83134, 158949, 215080, 145523, 88679, 33861, 164313, 219518,
    185110, 127205, 10657, 22528, 31322, 214893, 111059, 104204, 82303, 33643, 102515, 309312,
    241979, 215052, 320516, 170981, 260731, 49888, 250452, 99603, 137652, 40380, 184235, 200238,
    50823, 55741, 55755, 155289, 76040, 219662, 23403, 235738, 120712, 132280, 243156, 267454,
    226789, 176591, 145956, 3704, 215991, 119174, 67835, 146022, 216093, 173902, 32563, 15544,
    211454, 48971, 37759, 238652, 157178, 168670, 229306, 327978, 180297, 223235, 231099, 20621,
    219150]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [27434, 27585, 22350, 22369, 37302, 91379, 22427, 113772, 127003, 27910, 109531, 75749, 31047,
    169970, 231397, 34771, 81029, 23072, 80344, 22528, 80279, 219518, 10657, 224959, 111922,
    211756, 102515, 127322, 260731, 146863, 119065, 92182, 230868, 34285, 48271, 309312, 170981,
    64152, 155289, 131123, 33861, 23554, 35743, 32126, 48971, 214893, 215052, 320516, 55741,
    215140, 237113, 55902, 258537, 137652, 1745, 130360, 200238, 58243, 145956, 3704, 88527,
    67829, 222470, 121775, 66980, 306236, 32563, 66458, 82303, 302253, 268842, 228859, 180297,
    231099, 20621, 310424, 277759, 109477]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [27434, 261377, 91379, 37302, 127003, 31047, 27910, 158862, 242802, 224034, 109531, 30159,
    31156, 80279, 31202, 81029, 80344, 127322, 48318, 104204, 54059, 939, 83602, 27706, 111922,
    13063, 230868, 119870, 75634, 251604, 131123, 63978, 23707, 33861, 161558, 99603, 104300,
    23554, 3431, 42180, 243507, 42649, 75999, 37895, 170376, 76839, 117989, 258537, 109662,
    213715, 238192, 53149, 311901, 92940, 144713, 101663, 290873, 222559, 37632, 58243, 145956,
    113870, 306236, 32563, 25020, 82289, 295050, 268842, 135769, 47493]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [37173, 21, 9088, 27434, 37302, 22355, 34170, 29843, 75461, 80344, 27910, 214863, 127003,
    136880, 9332, 260, 109531, 224034, 37649, 31047, 75807, 33629, 22649, 33567, 91370, 235659,
    34771, 85303, 75999, 127322, 38291, 48271, 83229, 219516, 188613, 231397, 111894, 23554,
    88394, 81029, 261443, 111996, 31516, 64478, 196358, 224959, 23072, 31303, 236077, 27903,
    54016, 215052, 86334, 98601, 232158, 31448, 226043, 83602, 136195, 103999, 76784, 197665, 753,
    258537, 104394, 160922, 77175, 215140, 131123, 28751, 219921, 237113, 146837, 42158, 121965,
    83310, 134916, 31797, 80740, 101072, 23238, 63978, 248711, 28189, 219942, 104622, 176455,
    190113, 3431, 65983, 165408, 64978, 52808, 58243, 171352, 198, 10009, 1370, 57642, 56148,
    243056, 155289, 55675, 76839, 117989, 164788, 114194, 261818, 37357, 247290, 78010, 56377,
    152096, 295140, 225104, 48682, 24044, 130360, 311901, 191636, 100324, 87263, 122929, 281799,
    289265, 113870, 224881, 138218, 258685, 13470, 202682, 148111, 42649, 130002, 134316, 112864,
    302629, 303810, 132579, 306236, 201503, 315146, 64152, 38924, 51125, 82346, 63999, 23888,
    89416, 65047, 155814, 287255, 104838, 185309, 38830, 105029, 210033, 166241, 112403, 198225,
    181754, 210629, 251622, 145956, 138551, 88527, 207457, 52007, 67861, 261504, 262350, 253069,
    57515, 4002, 106380, 170785, 166902, 314586, 301681, 121775, 130122, 166440, 42796, 200414,
    230009, 68383, 15054, 39657, 174023, 220372, 160689, 160970, 58664, 66458, 123315, 91164,
    82303, 32132, 253579, 115945, 285470, 157008, 107183, 139420, 318266, 178071, 320407, 110542,
    69918, 139595, 116490, 182052, 148935, 359731, 26091, 334435, 297309, 198749, 312192, 96404,
    315788, 19364, 179795, 258478, 260124, 360509, 234276, 187814, 335076, 153099, 326358, 352947,
    97684, 348953, 97760, 97780, 250129, 47493, 255568, 332536, 332834, 355241, 117515, 108951,
    301591, 335187, 333668, 22078, 50181, 40250, 246869, 318874]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [261377, 22329, 54796, 397, 158862, 63258, 119825, 214809, 100783, 127154, 111545, 109598,
    119870, 48318, 234851, 54890, 232082, 99603, 10812, 80279, 83188, 164734, 10657, 203576,
    256879, 104300, 64621, 314612, 251604, 260746, 42223, 159248, 85428, 75662, 24292, 170497,
    109733, 85540, 215214, 92537, 34359, 43165, 42180, 235047, 37996, 87234, 165517, 231202,
    33962, 222559, 105397, 224969, 1012, 185206, 1558, 222030, 159009, 1157, 98535, 85889, 164737,
    188703, 1196, 1292, 64769, 213715, 80823, 165175, 332923, 314741, 155197, 165485, 316382,
    263251, 109882, 235057, 110060, 37632, 43442, 122287, 226592, 93188, 12668, 85679, 129520,
    87581, 138964, 78544, 203465, 58639, 25020, 303873, 319327, 227294, 212175, 244311, 309784,
    290347, 46378, 60979, 254817, 19023, 141416, 231099, 203089, 241936, 129094, 250245, 86243,
    316310]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [22329, 54796, 22350, 219397, 100783, 75749, 397, 80279, 63258, 111545, 119825, 9172, 109598,
    234851, 169970, 75786, 100624, 127274, 119870, 232082, 317393, 83188, 102381, 127094, 10657,
    203576, 243107, 211756, 34285, 75658, 144453, 85540, 260746, 119065, 13063, 42223, 287292,
    24258, 260731, 55741, 236697, 109733, 43165, 235047, 129985, 87234, 192163, 32126, 90417,
    224969, 55711, 320516, 222030, 32174, 1035, 171001, 23369, 248896, 1157, 55770, 64044, 109976,
    64769, 165175, 314741, 155197, 42180, 165485, 136596, 109882, 93700, 3704, 226592, 93188,
    38911, 87581, 291025, 32563, 209827, 159287, 319327, 4962, 36534, 212175, 302253, 35072,
    161155, 214175, 124915, 290347, 46378, 254817, 37795, 294947, 231099, 20621, 86243, 323341,
    133606]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [29821, 219397, 9172, 75599, 80279, 82106, 22822, 40928, 75749, 22506, 75786, 247, 169970,
    63429, 100624, 54905, 22528, 119870, 104163, 127272, 29863, 317393, 102381, 172802, 158935,
    224969, 24258, 10657, 85540, 256879, 170330, 34285, 24298, 49895, 203576, 127570, 260746,
    48283, 75658, 55741, 171001, 159009, 38763, 160500, 206004, 99603, 164591, 213715, 2167,
    92537, 34359, 43165, 219807, 13063, 190217, 165517, 66761, 43801, 215823, 1012, 55711, 260731,
    197353, 248896, 23460, 23485, 55770, 55856, 37598, 109976, 203623, 252612, 49977, 165175,
    28834, 91964, 51244, 42180, 76732, 316382, 296889, 109882, 159471, 93188, 276394, 191961,
    138626, 91107, 359012, 24708, 4175, 291025, 32563, 90417, 272970, 339146, 207764, 36534,
    139445, 360061, 318986, 309776, 302253, 352489, 161155, 214175, 300392, 107729, 46378, 19270,
    223172, 353574, 37795, 294947, 246294, 362433, 264829, 355876, 98220, 352092, 48061]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [75383, 261377, 54796, 75599, 397, 158862, 9172, 247, 169970, 75786, 48318, 215075, 22506,
    127154, 158946, 234851, 127272, 232082, 119825, 80279, 102381, 256879, 215115, 129953, 34285,
    158935, 82326, 164734, 85889, 98535, 221459, 104300, 92537, 34359, 219807, 42180, 235047,
    11244, 87234, 165517, 66761, 33962, 43801, 122287, 1012, 222030, 197353, 24292, 251604,
    114345, 23377, 1157, 170497, 99603, 64769, 213715, 80823, 112131, 238192, 65826, 51244, 51871,
    37996, 316382, 25347, 231202, 37632, 226592, 129520, 146017, 138964, 201724, 13987, 25020,
    148480, 207764, 309784, 257468, 290347, 257316, 346393, 353574, 110862, 319122, 339043,
    266652, 321887, 214583, 316310]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [21, 9107, 261377, 22329, 9088, 27434, 54796, 37302, 75461, 80344, 27910, 158862, 52716, 100624,
    127003, 119870, 54890, 75999, 53970, 85303, 232082, 119825, 397, 127154, 158946, 109531,
    224034, 83141, 219432, 127094, 75512, 98406, 83229, 667, 314612, 80279, 27929, 98436, 75662,
    654, 215042, 198, 136880, 224024, 27706, 48318, 256879, 234851, 185187, 127322, 104388, 85889,
    85540, 111996, 37291, 145510, 129953, 127106, 203524, 10009, 321713, 37895, 31303, 76785,
    98535, 164734, 236077, 83310, 1012, 31796, 3217, 27903, 221459, 82130, 215214, 104300, 23554,
    91511, 11047, 77175, 24292, 251604, 55784, 28411, 248711, 99603, 148118, 136199, 86334, 1558,
    222030, 63978, 170497, 55675, 117989, 226043, 127379, 203623, 258537, 64621, 155197, 65983,
    87234, 110060, 98941, 4002, 129520, 87581, 265416, 78544, 160922, 2128, 80740, 57642, 56127,
    56148, 49895, 23238, 1157, 76116, 30061, 38605, 188703, 76839, 77233, 282541, 152096, 42180,
    295140, 235047, 165408, 48682, 37996, 192122, 52808, 165517, 231202, 87263, 33962, 3585,
    222559, 4483, 113870, 211898, 290661, 253253, 192005, 119272, 201724, 166440, 22912, 91659,
    103999, 159009, 131123, 82346, 237113, 23888, 76368, 164737, 170376, 23707, 109733, 64769,
    213713, 80620, 28787, 92537, 80823, 65060, 90975, 275335, 81100, 247290, 78010, 238192,
    215628, 30219, 207175, 225861, 127763, 3431, 162683, 51426, 56377, 104838, 57066, 38984,
    130360, 190226, 203333, 316382, 258571, 25347, 311901, 177306, 89789, 145891, 37632, 42495,
    58243, 37710, 186044, 122287, 105376, 247574, 176929, 256329, 105397, 224881, 12668, 201685,
    85679, 48765, 258855, 159583, 38884, 24644, 28595, 257926, 121775, 128525, 130122, 13997,
    221510, 106794, 25942, 29394, 58639, 43028, 25020, 93451, 105863, 91164, 82289, 25052, 207764,
    267022, 322042, 237368, 99161, 212175, 244311, 309784, 321515, 211152, 297928, 250591, 330369,
    35072, 178208, 148931, 167258, 201809, 198749, 161445, 309870, 117022, 217366, 360402, 318803,
    224273, 304339, 161473, 124925, 284476, 212944, 290347, 338889, 198952, 96543, 298605, 298620,
    228868, 19023, 316934, 61342, 158552, 320227, 326397, 135769, 73141, 125547, 61547, 169142,
    141807, 117280, 311060, 265687, 189859, 129094, 108575, 330163, 129180, 49328, 341791, 332536,
    130898, 355241, 231977]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [22266, 75383, 29814, 37173, 100783, 40836, 22714, 235651, 27467, 214863, 85360, 304, 30941,
    29847, 91370, 83188, 75622, 22649, 169973, 164313, 48277, 55014, 63258, 240887, 1678, 243056,
    56006, 1292, 219689, 252618, 89608, 156079, 314741, 42223, 138964, 203465, 77792, 291215,
    295050, 320253]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [37173, 27467, 34170, 30941, 22355, 29847, 91370, 75807, 100783, 22649, 33742, 235651, 63258,
    33567, 214863, 214809, 219516, 83188, 196358, 104204, 82326, 31351, 31516, 38291, 55014,
    134916, 243056, 98601, 10227, 1292, 42223, 225104, 137389, 122929, 14456, 145956, 154154,
    80780, 114345, 54059, 232158, 31448, 219689, 104622, 314741, 153158, 320085, 185553, 197450,
    260768, 281799, 251622, 43442, 226592, 93188, 36376, 52859, 166902, 134316, 138964, 144402,
    306236, 203465, 210937, 227294, 107183, 161375, 346263, 295050, 46378, 317186, 320253, 141416,
    326358, 110862, 250129, 278333]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [75383, 34170, 27482, 85360, 29843, 247, 75807, 235651, 104163, 54383, 214863, 111058, 54810,
    102339, 22822, 63258, 31516, 33567, 22506, 48277, 158933, 30166, 196358, 161229, 104204,
    197353, 243056, 56006, 102381, 82326, 1678, 160938, 28145, 10227, 11448, 134670, 225112,
    121965, 122929, 102224, 192164, 14456, 138964, 114345, 232158, 215115, 89608, 77956, 34359,
    37357, 104622, 183070, 197450, 66761, 43801, 66846, 210767, 251622, 145956, 102479, 106380,
    226493, 306236, 15142, 99071, 272970, 253579, 267735, 210937, 79103, 315554, 257316, 249990,
    320253, 282312, 97684, 110862, 343637, 332834, 321885]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [75383, 29814, 27467, 30941, 75449, 127017, 27482, 40836, 22714, 169973, 30965, 85360, 104163,
    22822, 158933, 102339, 54383, 111058, 102407, 83188, 196358, 169985, 48277, 240887, 30166,
    104204, 82326, 1678, 28145, 1175, 56004, 33678, 161229, 144020, 145956, 138964, 54810, 114345,
    136900, 232158, 56034, 56061, 89608, 34359, 37357, 92698, 314741, 51244, 320093, 91999, 30438,
    66761, 43801, 260768, 4419, 235807, 29340, 93398, 203465, 272970, 198362, 116564, 220585,
    257316, 249990, 97684]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [37173, 34170, 22355, 52744, 29843, 164248, 48196, 128, 156, 91370, 129939, 91397, 50807, 260,
    9332, 22822, 169970, 231397, 232004, 33567, 235659, 75807, 83327, 48271, 31412, 53943, 75658,
    75786, 75749, 117779, 119873, 54905, 22528, 186, 111545, 34285, 34227, 37263, 127177, 31231,
    275221, 215052, 270121, 241979, 9931, 111894, 63609, 40989, 136613, 242949, 317393, 27726,
    111632, 146712, 214982, 103905, 55741, 171001, 236697, 50283, 23888, 100249, 240177, 35841,
    154062, 55841, 219921, 237729, 10657, 203576, 111986, 111085, 35650, 146863, 211756, 170330,
    86334, 31797, 821, 31643, 153740, 134916, 1196, 219576, 206068, 64647, 170193, 133975, 10812,
    41129, 202434, 109976, 146784, 241157, 753, 260746, 323358, 38924, 24272, 100824, 215099,
    109672, 54604, 164591, 80549, 1151, 135060, 104487, 38763, 55675, 55770, 64478, 100803,
    160926, 91659, 38591, 64152, 260731, 155289, 222235, 23485, 81056, 262530, 23403, 1221, 83310,
    28360, 1370, 103440, 320516, 23238, 170388, 215140, 248896, 77221, 207030, 164913, 66572,
    188937, 196811, 13063, 153172, 165408, 42293, 185341, 85956, 38681, 42336, 137839, 183640,
    109882, 55711, 41190, 48376, 49977, 213728, 215603, 332923, 104818, 226269, 64907, 104622,
    66494, 173370, 43165, 221564, 163472, 293831, 40366, 197968, 263314, 42281, 105029, 224454,
    104689, 121155, 136596, 303841, 240865, 35976, 10419, 247070, 88679, 159041, 52830, 90975,
    155218, 154222, 65826, 252325, 31909, 104838, 64978, 38830, 320539, 11366, 28576, 165546,
    112218, 37357, 92603, 82385, 98653, 153158, 191824, 87421, 147476, 138387, 251761, 200323,
    162760, 34981, 203238, 188725, 98896, 307536, 36280, 159471, 230071, 101714, 192334, 138218,
    84258, 36412, 200371, 57488, 3948, 148111, 156270, 106380, 192001, 301681, 287292, 52050,
    127903, 29240, 32061, 24117, 51608, 100057, 176656, 42883, 248722, 51631, 320550, 315160,
    242041, 270315, 173948, 35014, 114850, 112492, 225804, 252379, 35033, 237695, 332858, 305266,
    82725, 59134, 30116, 123315, 271302, 28955, 331391, 90110, 102948, 112522, 181669, 330881,
    15205, 57225, 92279, 112581, 289259, 200238, 101677, 29127, 276495, 159451, 300131, 43320,
    267483, 37694, 237134, 66822, 226907, 248916, 14467, 143354, 122267, 143390, 192354, 14645,
    37412, 43510, 67829, 138600, 119198, 171352, 29164, 249364, 132471, 138626, 215890, 58524,
    105535, 159248, 226943, 42649, 25734, 4693, 153366, 289212, 314586, 112864, 43615, 105541,
    219881, 166921, 138715, 232187, 220270, 127678, 303810, 200414, 291025, 4748, 39629, 25779,
    32508, 278004, 80983, 192028, 173930, 28638, 211692, 78648, 123166, 138745, 165829, 317283,
    290170, 171646, 84356, 123204, 271224, 42971, 93355, 68317, 165075, 190344, 106726, 166605,
    166622, 67361, 202262, 32563, 284621, 183681, 106823, 68446, 220359, 105837, 128637, 93409,
    100082, 90417, 289225, 201503, 303873, 181893, 115016, 121606, 238073, 128214, 191885, 161666,
    267454, 185614, 36227, 161296, 297705, 105261, 295120, 258779, 186200, 261911, 36346, 222463,
    43442, 177316, 243794, 52007, 112745, 262350, 253069, 4097, 66980, 131457, 67014, 213809,
    156619, 85491, 13862, 181610, 68383, 94092, 39742, 82710, 160693, 32132, 101849, 349303,
    249539, 285273, 360120, 258116, 227074, 211464, 101899, 326590, 294030, 296743, 113080,
    156837, 69218, 349316, 119631, 115838, 320659, 222683, 296688, 139236, 87755, 186349, 43924,
    4962, 36534, 15852, 357329, 5071, 350039, 349825, 257695, 360539, 356841, 318264, 279961,
    349376]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [244241, 312087, 337711, 116212, 253713, 238609, 320407, 210310, 192773, 263698, 214476, 49780,
    69957, 210797, 70096, 318986, 302253, 70140, 350509, 263729, 182052, 148935, 263774, 347233,
    163750, 139645, 110613, 167304, 253879, 351007, 312130, 355527, 161403, 182109, 356851, 87892,
    360557, 294100, 251958, 296651, 116784, 276703, 330517, 79046, 281507, 294133, 330557, 331026,
    301969, 361871, 161155, 5704, 268056, 273388, 54217, 211585, 227904, 322248, 300392, 116995,
    321558, 99868, 311161, 228030, 202869, 308841, 268786, 60316, 355774, 35127, 268821, 18499,
    245381, 135654, 268842, 60360, 319521, 136836, 228764, 205773, 190912, 319609, 164155, 309501,
    356918, 245441, 104071, 283668, 284319, 337232, 204835, 286082, 124896, 358375, 271958,
    239301, 337289, 335337, 223084, 254757, 343365, 302168, 364003, 60820, 249957, 46378, 250002,
    260029, 18936, 72948, 269204, 283785, 274960, 308172, 130715, 19006, 163951, 286194, 277291,
    363736, 309291, 46600, 61462, 350269, 194216, 19270, 46647, 351172, 353522, 310251, 46826,
    29596, 353180, 46877, 266355, 316635, 141386, 292364, 73256, 125551, 362092, 213136, 335880,
    141478, 310293, 310313, 172389, 286409, 189722, 252201, 280977, 276188, 356938, 241906,
    162330, 61528, 275074, 61561, 306885, 306898, 356986, 284117, 335076, 34722, 321193, 294947,
    158826, 27024, 47364, 134789, 236997, 73708, 169300, 169324, 175013, 281144, 296080, 102049,
    274978, 329651, 334566, 231341, 223210, 194495, 337928, 107888, 352902, 180297, 36919, 223235,
    231349, 79980, 110822, 255281, 347138, 249039, 323520, 199425, 40640, 235399, 231099, 202412,
    304757, 117277, 345716, 199453, 205421, 180430, 97671, 205983, 345612, 180509, 344180, 97684,
    108232, 180566, 194654, 208799, 229541, 310391, 266721, 182817, 218964, 281273, 62602, 307061,
    301865, 301885, 206159, 27123, 151346, 108655, 74599, 151512, 246521, 80012, 86253, 339087,
    199763, 255643, 352462, 29659, 130943, 229753, 40671, 316310, 108919, 362762, 321909, 21637,
    319257, 194836, 246621, 316072, 219136, 109046, 322752, 332316, 175197, 333221, 97957, 118818,
    196108, 276115, 176199, 52472, 111492, 142684, 334286, 353671, 142731, 296366, 109165, 360018,
    351315, 321407, 52491, 169748, 252285, 176238, 360616, 21936, 33460, 339705, 304906, 353281,
    129296, 333668, 98256, 229901, 256142, 109396, 275687, 328536, 256186, 176279, 191568]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [41, 82018, 63103, 22282, 22350, 9126, 27585, 37837, 22369, 85303, 22576, 100624, 75461, 22427,
    9311, 127094, 30032, 9290, 27706, 63258, 119996, 35297, 63278, 172730, 22649, 33629, 22495,
    397, 119825, 198, 98438, 37649, 214863, 235962, 89247, 214893, 232082, 40292, 127274, 63523,
    9575, 34771, 224959, 197665, 119707, 200183, 9584, 247036, 257049, 41040, 137178, 197431,
    250930, 144830, 158949, 250452, 85540, 118008, 34836, 49584, 556, 130275, 914, 231718, 243107,
    35592, 33643, 83188, 152857, 131712, 234876, 101072, 183174, 309620, 196747, 23441, 80244,
    309312, 159340, 32174, 63920, 231692, 243016, 56178, 144453, 134096, 86701, 318459, 219518,
    23352, 76040, 86879, 120428, 64637, 1440, 76432, 129464, 10043, 64044, 53424, 38353, 224969,
    136195, 57642, 80762, 154154, 87370, 63760, 1035, 31303, 10443, 31448, 35743, 155197, 241278,
    191686, 81295, 11315, 185594, 25347, 87263, 253079, 170785, 225041, 82303, 222022, 30139,
    38498, 98601, 127990, 202556, 91733, 10078, 82379, 92022, 165175, 159039, 155601, 34338,
    92553, 92634, 176455, 102822, 314741, 25261, 190202, 247130, 25327, 121936, 49682, 263251,
    53403, 241220, 242328, 138463, 232639, 13360, 192163, 235084, 15374, 200241, 93744, 3704,
    170780, 110202, 4029, 130002, 13658, 138951, 196851, 216093, 78772, 209827, 43745, 57608,
    48971, 50823, 226144, 63945, 37895, 55605, 10174, 120581, 99705, 1059, 55902, 137652, 188871,
    287255, 78010, 170676, 91965, 82417, 56377, 104684, 52808, 284519, 144496, 12533, 152781,
    319150, 122112, 77520, 293896, 135188, 345595, 32334, 181754, 203411, 210629, 93118, 147947,
    105358, 36030, 66130, 215991, 93188, 43824, 106170, 57430, 119174, 258685, 202682, 105457,
    307499, 152197, 53169, 200300, 223441, 290675, 219840, 153816, 91133, 232918, 13704, 147415,
    114714, 230009, 106763, 135339, 165092, 211454, 93435, 284644, 210898, 236119, 344032, 319327,
    37759, 329214, 302092, 192749, 317522, 307727, 320733, 279672, 212175, 207923, 346263, 238652,
    116490, 32780, 329034, 198761, 293734, 272403, 295761, 174685, 277338, 19364, 125934, 182673,
    20144, 151087, 352353, 187892, 144094, 352625, 304715, 327831, 133245, 312571, 229472, 191529,
    20621, 250675, 344668, 252214, 250129, 21030, 169437, 308468, 316005, 311398, 332536, 47659,
    50572, 130898, 277759, 307169, 339631, 21606, 240794, 74773, 197240, 282794, 343715, 221408]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [54796, 52, 214809, 34758, 34797, 100783, 102515, 48169, 40851, 242816, 106, 83134, 22509,
    113772, 54890, 164313, 215080, 129397, 109598, 33861, 33710, 98431, 249171, 104110, 235645,
    50259, 76214, 109733, 86936, 100720, 1157, 111910, 38537, 23753, 136633, 185110, 55755, 75826,
    55870, 188683, 88941, 219662, 10084, 202560, 40380, 66920, 106810, 15544, 91154, 48277, 76551,
    170981, 101401, 55985, 1292, 64847, 1708, 3265, 81100, 51394, 65821, 65439, 65458, 48682,
    325565, 112300, 289247, 58775, 163529, 235057, 176591, 39439, 12668, 114652, 135288, 146022,
    4066, 87581, 279858, 203465, 30548, 251180, 69941, 52650, 192803, 139595, 313902, 179639,
    223171, 73805, 327978, 20639, 74449, 142874, 118859]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [27503, 52, 214809, 35277, 200155, 100687, 164313, 22509, 106, 54890, 219453, 40851, 27620,
    83134, 53924, 41065, 48169, 104110, 137217, 109598, 29874, 249171, 82106, 76810, 86936,
    100722, 185110, 22876, 252667, 91915, 188683, 101190, 242282, 203465, 246903, 34448, 55755,
    37598, 88941, 1292, 3269, 243233, 81100, 170729, 56574, 66920, 25035, 48277, 9700, 170981,
    56213, 101401, 23591, 10084, 165141, 51394, 2017, 120818, 65458, 243156, 102669, 247502,
    249309, 77008, 58775, 13342, 15331, 235057, 211084, 210641, 306012, 122992, 253415, 253300,
    146022, 42738, 279858, 32126, 24206, 161375, 107277, 285687, 211520, 313902, 35072, 214175,
    179639, 126088, 73805, 231079, 175093, 142874, 200087, 256087, 325585, 118859, 229933]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [21, 29821, 27503, 257010, 27434, 52, 35277, 100687, 54954, 9172, 200155, 164313, 119913, 48169,
    104110, 75910, 246903, 22876, 86936, 29874, 137217, 252667, 55985, 38192, 33702, 31322, 9700,
    34448, 81029, 160500, 129517, 3265, 243233, 147046, 30250, 170729, 262321, 101401, 23369,
    37598, 165141, 98808, 120818, 190217, 28559, 56574, 247165, 35785, 243156, 102669, 2743,
    15331, 210641, 306012, 122992, 66920, 78752, 15544, 77827, 32126, 24206, 25035, 53592, 313902,
    175493, 214175, 231079, 321273, 47499, 195179, 325585, 229933]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [21, 29821, 54796, 37302, 34797, 27434, 100783, 164313, 242816, 200155, 127186, 41065, 129397,
    82106, 127036, 235645, 50259, 81029, 86936, 33710, 23072, 100720, 252667, 55985, 109733,
    23753, 76214, 1157, 23554, 243233, 55755, 23369, 37598, 88941, 64847, 81100, 202560, 120712,
    235756, 65487, 247165, 325565, 2743, 114652, 66252, 15544, 203465, 30548, 77827, 32126,
    339166, 161375, 258253, 299581, 52650, 192803, 211520, 139595, 16321, 35072, 175493, 214175,
    234276, 321273, 195179, 325585, 126922, 29803, 229933]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [41, 82018, 257010, 52, 22350, 27503, 35277, 22369, 27585, 246911, 155146, 169962, 29874,
    119996, 54954, 27706, 200155, 34771, 9288, 34794, 91419, 235928, 219474, 198, 33629, 98438,
    214893, 172730, 160461, 37649, 119913, 214863, 31084, 48169, 127272, 40292, 232080, 75910,
    48283, 104110, 22649, 63523, 100687, 41065, 38407, 22876, 109598, 9700, 31246, 119707, 301661,
    219419, 219453, 130026, 257049, 41040, 86936, 197665, 181402, 23098, 31322, 56213, 224959,
    40475, 54988, 214913, 206922, 86879, 100960, 64177, 161565, 247036, 10498, 118008, 265263,
    400, 38353, 49888, 89330, 76415, 27902, 144692, 38192, 34836, 50823, 137217, 159340, 252667,
    1035, 56021, 197431, 195264, 86701, 129517, 101072, 80762, 101401, 32174, 30139, 24298, 87095,
    64044, 144453, 196747, 33643, 219518, 234876, 131675, 87370, 23369, 101117, 76040, 120428,
    10443, 231692, 91915, 202462, 10084, 183174, 206086, 303379, 243107, 56377, 56936, 41715,
    247165, 262321, 253078, 15575, 34448, 164668, 37895, 23352, 51056, 76810, 63920, 129464,
    266024, 104539, 10043, 54582, 82379, 114151, 56178, 219670, 77208, 3269, 243233, 206346,
    225062, 311882, 188879, 318944, 165275, 2064, 181500, 271139, 155599, 92811, 170729, 247130,
    121950, 65560, 252752, 102669, 165561, 242328, 138463, 156148, 32334, 176568, 235084, 143211,
    251680, 112672, 122992, 154347, 102264, 41852, 207495, 210234, 153816, 225041, 42712, 166461,
    303863, 57608, 25035, 222022, 55607, 120581, 99705, 10456, 265337, 165141, 238009, 117898,
    159039, 171034, 92566, 98808, 65133, 32219, 155644, 226247, 176455, 247290, 120818, 236746,
    82417, 155197, 11667, 25261, 323046, 161573, 65458, 190217, 104684, 25327, 28559, 185553,
    56574, 81306, 11908, 12485, 243203, 284519, 144496, 12533, 284325, 267538, 226830, 249308,
    319150, 114437, 88992, 122112, 232639, 181552, 15331, 200241, 200269, 147609, 93744, 147947,
    36030, 98947, 119174, 170780, 210641, 306012, 66920, 166857, 152197, 53169, 165688, 223443,
    253300, 13658, 220242, 123042, 38897, 83952, 232918, 13704, 147415, 42796, 263486, 106763,
    78752, 236342, 15544, 165092, 209827, 211454, 121883, 114964, 247660, 32126, 4292, 15137,
    77881, 235174, 319327, 52184, 186435, 53592, 313902, 16396, 318781, 190523, 345983, 175493,
    198761, 160059, 107724, 162107, 308772, 326790, 271845, 271870, 187472, 254695, 317751,
    245502, 308202, 228983, 144193, 318497, 218438, 97130, 20144, 8868, 153099, 350355, 351578,
    187892, 300168, 144094, 260274, 311373, 142055, 231079, 229472, 246308, 321273, 328965,
    175093, 133266, 151448, 213505, 130898, 117476, 277759, 318440, 301524, 231976, 21606, 199813,
    334208, 234745, 197240, 260662, 195179, 325585, 22168, 22231, 221408]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [37829, 63103, 9126, 75461, 9311, 9443, 40851, 83523, 22861, 50848, 37844, 53924, 30032, 397,
    200183, 235962, 27620, 106, 318459, 242282, 63258, 102383, 309312, 23591, 35297, 22576, 55806,
    10078, 315095, 237876, 134096, 43116, 24343, 226214, 185594, 25660, 119949, 224969, 1578,
    154154, 55959, 202556, 103509, 188683, 31448, 85540, 155601, 53351, 101190, 263251, 166277,
    77008, 13360, 110202, 170785, 146022, 42738, 52084, 43065, 302092, 359473, 211520, 250993,
    352367, 187926, 312571]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [21, 40775, 63103, 80193, 9443, 63118, 75461, 9172, 40851, 50909, 230840, 83523, 37844, 242823,
    63244, 131578, 127325, 326, 318459, 50848, 27620, 30034, 22576, 35297, 120004, 160500, 127704,
    315095, 134096, 53351, 192184, 211906, 81552, 119949, 76193, 219490, 129447, 55806, 38745,
    202556, 10220, 103509, 163081, 188683, 248716, 122853, 195329, 278835, 263251, 93128, 110202,
    87336, 170785, 53485, 42738, 238225, 43887, 39679, 43065, 99102, 324392, 352367, 21482,
    199873, 48013]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [21, 29821, 37829, 63118, 9172, 37844, 63244, 50848, 30034, 22456, 136154, 27620, 131578,
    127325, 9443, 119949, 80284, 131706, 160907, 315095, 10385, 63278, 91835, 52912, 326, 1052,
    1166, 160500, 163081, 80942, 192184, 309736, 129447, 55959, 55806, 1433, 55985, 10220, 37598,
    37627, 127704, 76816, 37329, 76873, 122853, 185309, 195329, 57895, 250802, 172755, 308860,
    267601, 215567, 170785, 211906, 43887, 145592, 43065, 99102, 253821, 119414, 200584, 204998,
    324392, 126308, 343707]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [21, 29821, 37829, 63103, 75461, 9172, 206201, 37844, 30032, 27434, 200183, 127325, 318459,
    63278, 137178, 315095, 35297, 52912, 154154, 160500, 163081, 80942, 192184, 309736, 224969,
    57642, 130275, 55985, 202556, 37598, 31448, 85540, 127570, 24343, 185309, 185594, 172755,
    2743, 43298, 181754, 14601, 258685, 267601, 110202, 170785, 121777, 52084, 86372, 43065,
    264363, 352367]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [43, 21, 29821, 257010, 52, 22350, 27503, 27434, 37829, 35277, 9172, 246911, 9321, 22456,
    200155, 9164, 34771, 104113, 54954, 34794, 9290, 235928, 198, 22506, 37844, 119913, 31084,
    37649, 127325, 63278, 52912, 232080, 75910, 219419, 100687, 104110, 22876, 9700, 206922,
    137217, 252667, 75861, 22945, 127272, 219490, 86936, 91835, 1035, 76415, 27902, 144692,
    100797, 100835, 159340, 163081, 183174, 161565, 48283, 1108, 104394, 131675, 89533, 28393,
    24298, 101117, 144453, 195264, 87370, 89330, 1166, 56021, 37627, 240210, 196747, 101072,
    55607, 23369, 183524, 64044, 226247, 166159, 43298, 163600, 76551, 76770, 234876, 129447,
    56131, 164668, 243056, 23664, 100960, 23460, 266024, 1091, 10220, 153575, 127704, 76816,
    243107, 98808, 32219, 225062, 91964, 78134, 145873, 2064, 2682, 190217, 173792, 83838, 195329,
    52808, 80942, 262321, 243203, 2743, 32334, 143211, 36030, 14601, 192184, 257619, 102264,
    154364, 4642, 309736, 303797, 137886, 52084, 78752, 236350, 121883, 284822, 25035, 136195,
    77941, 81029, 76784, 76040, 10456, 10478, 160500, 37598, 117989, 226043, 265337, 165141,
    117898, 196253, 159039, 171034, 92566, 104804, 155644, 247290, 11667, 11694, 161630, 271139,
    92811, 30250, 247130, 104684, 235772, 185309, 56574, 195350, 35785, 131968, 250802, 77439,
    220131, 236186, 196237, 176568, 154306, 189124, 243580, 138518, 250469, 58301, 77571, 93744,
    148270, 106170, 119174, 267601, 198285, 216030, 122992, 41795, 196845, 210876, 147649, 177387,
    207495, 170785, 83952, 222329, 36425, 106763, 165092, 77827, 145592, 247660, 32126, 128641,
    4292, 77881, 82303, 237386, 329214, 244180, 69918, 257140, 340327, 253821, 53592, 216638,
    318781, 198633, 223919, 190523, 345983, 175493, 214175, 149391, 257309, 94776, 158355, 60730,
    269095, 213021, 200584, 311304, 308202, 158508, 324392, 301231, 168897, 283921, 19594, 187792,
    125958, 73609, 234316, 191040, 333157, 153099, 311373, 108175, 239802, 202005, 323016, 349208,
    321273, 175093, 270089, 239939, 133266, 151370, 108713, 30846, 197240, 304926, 175324, 182974,
    117688, 325585, 22231]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [27599, 75461, 155146, 29874, 119996, 172730, 206201, 30032, 98438, 48169, 214863, 27706, 10498,
    56213, 315095, 22649, 441, 38353, 197665, 23554, 31322, 214893, 257049, 10043, 197431, 252612,
    181406, 38291, 41040, 214913, 50823, 103496, 34448, 80762, 31303, 23249, 31448, 85540, 3269,
    165275, 235084, 33629, 270195, 219518, 32174, 30139, 86879, 63920, 55985, 120428, 64637,
    87095, 202462, 89416, 33702, 155197, 56377, 155591, 197858, 121936, 317095, 185594, 114269,
    191636, 31992, 181754, 251680, 200241, 112672, 210629, 93118, 98947, 306012, 110202, 154347,
    166857, 53169, 42712, 209827, 320733, 207923, 264363, 20144, 229472, 250675, 180538, 279697]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [63118, 27599, 155146, 29874, 119996, 75606, 119949, 131706, 48169, 136154, 80284, 214863,
    98438, 27706, 246931, 63244, 130026, 214893, 441, 257049, 38353, 872, 197665, 197431, 160461,
    31322, 160907, 214913, 315095, 120518, 86701, 22649, 38291, 41040, 50823, 103496, 80762,
    56213, 55806, 165275, 31992, 43887, 209827, 131578, 33629, 63445, 219518, 34448, 85866,
    127394, 32174, 76808, 63920, 55985, 120428, 202462, 236622, 89416, 37329, 190113, 219789,
    56377, 155599, 56936, 197858, 122853, 121950, 317095, 109844, 191636, 112672, 98947, 306012,
    66920, 166857, 53169, 41852, 42712, 43065, 233164, 295441, 160059, 107724, 179820, 20144,
    352191, 343707]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [27599, 37302, 50906, 29874, 75606, 136154, 80284, 85824, 48169, 104163, 214863, 246931, 130026,
    131578, 160907, 145368, 23229, 315095, 63244, 35552, 55945, 23554, 31322, 441, 63445, 214913,
    10043, 3269, 76808, 55806, 23377, 105097, 92655, 165275, 235084, 33629, 109529, 337, 50996,
    34448, 10009, 85866, 120734, 321713, 127394, 23817, 236622, 146813, 279739, 33702, 23752,
    235971, 33907, 155591, 197858, 315195, 191636, 230926, 39445, 43349, 251680, 134265, 306012,
    343976, 166857, 87331, 4148, 3166, 284581, 203832, 43065, 243748, 240508, 208004, 295441,
    160059, 357018, 333507, 37497, 179820, 180538, 287071, 255467, 22175]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [30934, 27599, 37302, 50906, 155147, 75606, 104163, 27706, 214863, 246931, 63244, 160907,
    111131, 441, 23554, 31322, 158935, 50823, 10043, 197665, 92655, 38291, 337, 127394, 31303,
    23377, 31448, 161075, 170676, 66761, 77557, 33629, 109529, 270195, 34448, 10009, 85866,
    321713, 35604, 38498, 55985, 1629, 236622, 89416, 252612, 33702, 235971, 190113, 56377, 84156,
    30258, 191636, 43349, 198225, 343976, 110202, 166857, 53169, 87331, 359012, 211990, 3166,
    302621, 184313, 320733, 360081, 295441, 149491, 264363, 316751, 338412, 352191, 180538,
    240775, 255467, 22175]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [21, 29821, 22350, 37302, 37837, 27434, 35277, 85303, 27910, 9172, 75461, 155147, 9164, 22649,
    22506, 35297, 206201, 200155, 111942, 63278, 40914, 9472, 198, 98438, 33629, 34771, 104113,
    82106, 37649, 214863, 242816, 22495, 271088, 38291, 9575, 203213, 50259, 158935, 111863,
    223548, 9584, 203614, 197665, 181406, 23072, 134841, 200183, 27839, 130275, 85540, 190036,
    127570, 48283, 82192, 270195, 31448, 86936, 33702, 75999, 31621, 914, 296419, 287244, 27902,
    224959, 104394, 103999, 64637, 144453, 23554, 38353, 31303, 23369, 38498, 55985, 76432,
    160500, 131712, 252667, 76214, 41389, 64177, 226043, 77208, 91964, 190217, 76551, 10009,
    56131, 63760, 81029, 243008, 63999, 232158, 171034, 161075, 32219, 206209, 252418, 170676,
    190113, 2630, 49926, 120712, 30250, 24044, 285192, 102669, 14218, 192163, 258685, 89854,
    136662, 136195, 57642, 101072, 77937, 56148, 222022, 243056, 76784, 230684, 98601, 37598,
    117989, 92553, 65821, 202560, 241278, 2682, 92811, 170729, 185309, 49682, 247165, 86400,
    35785, 112379, 220131, 325565, 132292, 87263, 2743, 135188, 14374, 32334, 93700, 43349, 15374,
    181754, 251622, 36030, 231800, 106170, 67861, 110202, 68623, 196851, 52084, 77653, 39065,
    123114, 84307, 67293, 78772, 209827, 77827, 43745, 210249, 118466, 82303, 120581, 99705,
    89416, 34933, 196253, 176455, 235971, 11694, 56377, 129984, 121936, 38850, 210033, 345595,
    176568, 198225, 200241, 4476, 101732, 147609, 105341, 138518, 250469, 122283, 14601, 66130,
    43832, 2886, 207461, 138926, 53169, 165688, 130002, 170785, 138951, 211990, 166440, 42796,
    4175, 263486, 122597, 32472, 67203, 326555, 215926, 24841, 173955, 134683, 166568, 111631,
    41953, 25870, 66353, 154412, 177172, 102771, 15054, 110340, 236350, 67413, 159287, 3136,
    190178, 121883, 54685, 93435, 160970, 24206, 77881, 57608, 129720, 222699, 223849, 184313,
    258253, 317522, 320733, 69918, 285687, 113175, 192803, 207923, 340327, 253821, 116490, 280143,
    148988, 116660, 227482, 223911, 26103, 267925, 263898, 149245, 359490, 175493, 214175, 107729,
    96404, 315788, 254819, 269186, 321059, 325546, 264363, 354530, 158518, 125304, 364172, 360509,
    248350, 309509, 275589, 320345, 277492, 234276, 20148, 338412, 337362, 153099, 187892, 246294,
    239802, 326358, 250675, 20747, 252214, 321273, 339017, 250129, 169437, 47499, 102108, 310979,
    361708, 277800, 175211, 278431, 27309, 347938, 255929, 113640, 265219, 197240, 335187, 360689,
    279697, 325585, 33510, 142993]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [41, 27503, 63103, 9126, 9290, 100624, 63139, 80344, 119825, 397, 232082, 119065, 136880, 89247,
    119707, 91689, 231718, 127036, 109531, 41040, 102381, 196358, 40292, 127186, 83202, 243107,
    214893, 318459, 50823, 1579, 1035, 30078, 195264, 10498, 83602, 86701, 258551, 127274, 9311,
    49584, 556, 87370, 55605, 37611, 63920, 127990, 10447, 86835, 64044, 92634, 155197, 42192,
    102901, 30463, 3704, 224969, 234876, 77175, 159340, 154154, 1440, 202462, 23441, 34338,
    137652, 155653, 287255, 147046, 78010, 185553, 130360, 87234, 278834, 39335, 241220, 33968,
    200780, 210629, 93744, 93118, 93188, 307499, 154347, 102264, 57515, 359012, 225041, 114714,
    78753, 165088, 302621, 93466, 319327, 216485, 322118, 279672, 304144, 124915, 228859, 179795,
    182673, 37795, 352353, 20621, 344668, 282794, 195179, 229933]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [41, 27503, 27599, 63103, 30934, 257010, 27706, 100687, 9290, 172730, 119996, 160461, 232080,
    54954, 22456, 119913, 104110, 119707, 9700, 76415, 29874, 41040, 231718, 23193, 40292, 214893,
    137217, 127274, 318459, 556, 22876, 34448, 1035, 89330, 163081, 64044, 243107, 92634, 63183,
    9311, 75910, 50823, 22945, 76770, 159340, 89533, 55607, 127990, 119740, 129464, 202462,
    183174, 195264, 10498, 24343, 155197, 262321, 235084, 144021, 257619, 154347, 102264, 224969,
    234876, 23664, 183524, 63920, 100960, 10043, 161565, 53952, 165141, 98808, 164904, 287263,
    77992, 147136, 235052, 56574, 173792, 185594, 39335, 127854, 143211, 210629, 93744, 93118,
    307499, 192184, 154364, 253078, 222329, 78752, 4292, 25035, 319327, 329214, 351637, 107449,
    318781, 229472, 323018, 239939, 48072, 22231]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [43, 27503, 30934, 257010, 75606, 100687, 119996, 136880, 9290, 232080, 22456, 119913, 50906,
    104163, 9321, 219419, 54954, 337, 9700, 76415, 40292, 127272, 104110, 137217, 111131, 196358,
    23193, 109529, 83187, 206922, 183174, 22945, 89533, 1166, 23249, 86835, 163081, 64044, 243107,
    252612, 185465, 75910, 24258, 159340, 197353, 1035, 55607, 89330, 101117, 183524, 119740,
    129464, 225062, 24343, 42158, 235052, 258551, 66761, 144021, 102264, 77175, 120734, 321713,
    24298, 23664, 23377, 117868, 23460, 55856, 1629, 37627, 53952, 98808, 112131, 173792, 202506,
    173808, 4417, 163600, 93744, 184245, 192184, 210876, 154364, 359012, 137886, 302621, 4292,
    287383, 329214, 207832, 244180, 263110, 110542, 16396, 291275, 318781, 341146, 334989, 316751,
    301231, 323018, 239939, 175324, 22175]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [80214, 9088, 30934, 257010, 9126, 127003, 80344, 75599, 136880, 9321, 49511, 29863, 219419,
    104163, 247, 224034, 40292, 127036, 24258, 248711, 196358, 91689, 30078, 104110, 109531,
    127186, 225682, 318459, 256850, 250454, 231718, 42158, 65911, 86786, 23020, 102381, 22945,
    23249, 64044, 302543, 190019, 252612, 23434, 131921, 147136, 49584, 159340, 197353, 23664,
    127990, 31335, 261622, 112131, 130472, 152096, 102901, 121977, 66761, 12668, 102264, 77175,
    1579, 24298, 23377, 1440, 23460, 55856, 53952, 83602, 86701, 165175, 219942, 34338, 261818,
    155814, 155653, 287255, 51244, 42192, 130360, 114269, 173808, 33968, 43801, 163600, 210629,
    93110, 148270, 57430, 359012, 91133, 137886, 25833, 12839, 29340, 78753, 272970, 110542,
    309776, 291275, 334989, 360430, 333122, 337355, 323018, 35221, 196079, 355876, 246846, 22078,
    129351, 355594, 22175, 229923]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [37173, 29821, 35277, 30934, 27434, 37829, 37302, 9164, 146, 91370, 155147, 75606, 99545,
    104110, 9321, 9332, 22822, 22506, 172802, 54954, 109529, 22861, 127272, 9245, 113762, 235651,
    104113, 219419, 104163, 91513, 34771, 50233, 75910, 252537, 37649, 23098, 235962, 75658,
    85360, 48283, 27646, 337, 27724, 22945, 134841, 103785, 257839, 100929, 35551, 27839, 86786,
    23022, 270121, 271085, 146681, 31231, 9780, 242699, 158960, 317393, 160470, 302055, 158935,
    83187, 297186, 154033, 1108, 76551, 134924, 1221, 1166, 23249, 37627, 23278, 63960, 111131,
    55845, 111917, 83445, 23554, 55530, 64344, 29949, 24286, 197353, 55741, 23831, 55770, 821,
    91065, 219682, 252612, 33702, 10787, 76370, 37598, 10657, 901, 76273, 114126, 260746, 86319,
    170201, 183514, 164532, 215126, 117884, 1629, 111920, 146849, 285135, 103444, 91659, 56200,
    183524, 23377, 31335, 76816, 326484, 767, 263213, 48364, 10009, 161040, 321713, 24298, 101117,
    50283, 243016, 81056, 27902, 260731, 35604, 76146, 81029, 258731, 153172, 137802, 104394,
    320516, 49977, 65133, 155218, 243126, 28467, 11530, 200878, 51417, 235971, 91964, 190113,
    65826, 164947, 161630, 195297, 120712, 13063, 235052, 24442, 162651, 152011, 163543, 121488,
    85962, 243157, 112174, 76214, 76784, 154083, 219942, 90971, 248759, 65162, 238185, 112131,
    87142, 153158, 11694, 11753, 129984, 105029, 137839, 220131, 278030, 100326, 243199, 109882,
    222301, 196253, 154218, 165999, 203659, 3307, 78011, 92182, 51780, 30250, 258551, 191636,
    38864, 42385, 86426, 241628, 102942, 147509, 286876, 85483, 43349, 14601, 311073, 57410,
    243877, 171325, 24606, 90279, 58964, 243918, 243820, 57488, 3925, 87331, 192217, 156416,
    270315, 29303, 316399, 123204, 122729, 305934, 101835, 261435, 192230, 2061, 101609, 243871,
    121606, 122102, 15292, 13197, 135029, 102980, 138449, 161296, 297705, 98869, 271175, 105216,
    105234, 226864, 132391, 156164, 192273, 93700, 58204, 242131, 101732, 143390, 357027, 122283,
    67758, 88513, 113884, 34580, 295099, 165569, 37412, 184245, 138600, 52614, 106231, 192184,
    3835, 106271, 106281, 221853, 243895, 235829, 3948, 148111, 105527, 171423, 148144, 222485,
    226493, 232187, 118374, 137886, 266116, 52084, 114772, 230009, 51608, 275297, 25813, 36462,
    211832, 177434, 138745, 13862, 28677, 176692, 78698, 105716, 78716, 50017, 252373, 285245,
    102771, 43739, 29340, 68884, 3181, 67458, 77827, 302621, 90417, 235846, 113030, 99045, 160970,
    77881, 30116, 144964, 267454, 240373, 66659, 319150, 128258, 12618, 25631, 242339, 12632,
    3581, 196237, 4417, 203411, 163600, 186253, 93744, 192354, 266824, 240423, 191961, 258820,
    132077, 15461, 68623, 154364, 165688, 153366, 359012, 257927, 206479, 106430, 146017, 87578,
    279858, 13705, 166440, 4148, 200414, 4175, 176653, 86372, 93242, 203711, 278006, 115399,
    67203, 192028, 41949, 114850, 165067, 106671, 106726, 14094, 24181, 58639, 14125, 30574,
    93451, 66456, 82289, 159673, 101863, 279126, 227062, 102279, 275867, 253526, 69102, 331278,
    311910, 319211, 303942, 115779, 345751, 338124, 311941, 335523, 274516, 197302, 314830,
    287383, 4962, 186386, 262778, 186426, 94470, 207784, 110449, 357329, 285527, 223866, 301703,
    49029, 253653, 113139, 216508, 148669, 16148, 148721, 110542, 192773, 198546, 195595, 113940,
    111755, 207923, 195614, 302253, 175932, 359383, 162860, 212238, 44332, 163750, 280143, 139664,
    84556, 148988, 244432, 359918, 161403, 223919, 267925, 291318, 44390, 263904, 167446]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [208170, 221655, 202842, 209541, 110677, 294141, 354136, 341493, 16948, 220605, 5762, 210812,
    149391, 139917, 32787, 107729, 44742, 157287, 178639, 100176, 311161, 333507, 202875, 179218,
    249891, 182515, 179256, 154849, 194077, 304983, 179308, 185017, 72642, 292169, 327446, 312413,
    293400, 331648, 293408, 248265, 249930, 289900, 250002, 335785, 143734, 269154, 260029,
    348823, 357086, 252099, 239327, 18975, 231865, 298638, 19057, 351144, 96766, 194216, 160373,
    150662, 158508, 231903, 125318, 317810, 301252, 320482, 315895, 261145, 224709, 265650, 96917,
    335880, 19735, 96942, 19754, 326190, 37532, 264634, 282489, 49209, 332778, 337355, 141610,
    158742, 361227, 277492, 234240, 354047, 321172, 20148, 284119, 293488, 310680, 54331, 294947,
    361356, 134789, 197146, 169346, 334173, 73933, 318000, 327969, 135861, 335974, 345357, 327853,
    249039, 323520, 239802, 338993, 288508, 348943, 201137, 323018, 349208, 142138, 321273, 35221,
    213387, 318059, 108269, 348955, 208785, 310391, 325187, 201188, 246398, 111438, 175073,
    301865, 239957, 266614, 151370, 307121, 229652, 30846, 332312, 37133, 142654, 209937, 200008,
    293809, 182922, 327507, 360867, 188449, 281430, 356301, 113642, 343824, 246793, 21959, 339705,
    195166, 62867, 99524, 256124, 22082, 275687, 342023, 113704, 29775, 48139, 22175, 318874,
    85289, 118865]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [21, 9088, 257010, 34170, 129939, 22456, 52746, 40292, 22355, 50906, 9172, 224034, 54915,
    136880, 40928, 50807, 200155, 22528, 127036, 63278, 169970, 242816, 9472, 53943, 75786,
    214901, 29863, 358, 231397, 48271, 111863, 242949, 215052, 271088, 75599, 27673, 22555,
    173113, 9575, 203213, 63461, 114076, 143054, 127186, 102381, 48300, 22603, 23460, 203614,
    23238, 91835, 302234, 120734, 1051, 23888, 109691, 23434, 170330, 75999, 136195, 243056,
    215140, 155289, 48376, 109672, 243084, 38591, 1579, 171001, 159009, 51125, 55675, 89416,
    133975, 322026, 170676, 196811, 83310, 24258, 77175, 77937, 31303, 247070, 1440, 10456,
    237113, 226043, 265337, 297405, 2239, 164913, 188937, 92811, 38850, 112179, 236241, 31987,
    23369, 55985, 99705, 160500, 232158, 219921, 55856, 248711, 117989, 109756, 190019, 111254,
    87129, 159041, 196994, 171034, 261818, 32219, 51244, 243441, 219807, 130472, 104838, 121977,
    143156, 42332, 30258, 303841, 173808, 35976, 29092, 89011, 66761, 14374, 281799, 105341,
    119198, 4642, 87316, 301681, 266742, 176656, 51631, 288987, 110300, 236350, 201016, 106845,
    160693, 24206, 118457, 123315, 67592, 31797, 101072, 100824, 41190, 143085, 207054, 37357,
    104630, 247290, 272838, 137539, 11244, 35785, 240865, 2743, 43284, 14414, 216146, 58272,
    122267, 198261, 251622, 177316, 68557, 43832, 12668, 253038, 67861, 267621, 162425, 206457,
    106316, 42649, 289212, 42724, 52050, 29240, 207505, 127678, 232929, 100057, 39065, 307517,
    215926, 186070, 24841, 67293, 134681, 181610, 25870, 271224, 42975, 200974, 190344, 192075,
    165928, 110340, 315146, 15142, 57608, 261748, 118464, 349825, 356841, 318266, 184313, 261006,
    320733, 263698, 16354, 340327, 343923, 244400, 347233, 139725, 198633, 149014, 167341, 178368,
    251958, 268011, 228030, 302168, 284494, 269125, 360228, 315788, 18936, 269186, 213021, 264363,
    200584, 316751, 19270, 158518, 364172, 360509, 275589, 172389, 282873, 269290, 47023, 333122,
    158708, 286389, 189722, 275074, 306079, 49275, 153099, 318025, 74252, 274322, 362433, 20747,
    97684, 40088, 358918, 196079, 135893, 202072, 172477, 308484, 151512, 292970, 277800, 319903,
    80101, 360079, 325585, 133596, 325364, 129351, 129364, 142993]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [75383, 50725, 100624, 214863, 100703, 75461, 275221, 80344, 29843, 50742, 85322, 35297, 75749,
    49511, 126978, 33567, 318451, 50894, 33629, 34285, 82192, 40989, 23485, 223548, 234851,
    111942, 225682, 256850, 247, 103999, 127990, 914, 30078, 231718, 203623, 30386, 31412, 11047,
    63760, 38498, 64637, 131123, 35828, 164591, 323358, 120225, 104622, 98653, 76716, 2630, 42180,
    148270, 105837, 38343, 160582, 1012, 1348, 57642, 56131, 41389, 287244, 197665, 213715,
    155814, 92603, 189934, 56377, 152096, 42192, 92790, 102901, 165408, 42280, 43801, 198225,
    31791, 251691, 223441, 211990, 24708, 122597, 315160, 317283, 25886, 15054, 221508, 128637,
    59126, 289225, 210249, 272970, 222699, 36534, 318986, 360194, 281511, 198749, 182210, 352385,
    319061, 274125, 337362, 246294, 255359, 241559, 182817, 175211, 342014, 321407, 279697,
    229923]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [80212, 80231, 9210, 29843, 214863, 75461, 100687, 186, 85322, 31322, 241990, 232515, 232080,
    85824, 83202, 33567, 111894, 1035, 75749, 86261, 111545, 111632, 82192, 250454, 198, 23485,
    223548, 34285, 80549, 154062, 43165, 111942, 38498, 38763, 109976, 134897, 164591, 64647,
    10812, 202434, 98653, 42136, 42158, 203832, 31412, 38343, 129464, 163081, 153575, 127704,
    31448, 183174, 241157, 41129, 155814, 92655, 189934, 191824, 2630, 40366, 165408, 51796,
    236186, 31777, 181754, 192334, 148270, 102264, 210876, 36412, 42883, 105837, 131712, 76770,
    1348, 56131, 236697, 23664, 41389, 117868, 63999, 56021, 236622, 1291, 197665, 323358, 64478,
    98808, 92603, 164891, 145873, 56377, 121936, 173792, 136596, 135189, 159471, 77557, 32334,
    93713, 144021, 43510, 114577, 156216, 200371, 253069, 223441, 121793, 211990, 32074, 317283,
    115444, 175836, 30543, 128637, 134325, 289225, 210249, 36534, 279961, 320405, 318986, 192892,
    360081, 360194, 79046, 281507, 341146, 354512, 8391, 301231, 248350, 213136, 230419, 276188,
    221207, 360103, 182817, 255467, 110949, 230620]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [88354, 100624, 83079, 9210, 63139, 22708, 75489, 31574, 50742, 100703, 232515, 33567, 27937,
    111545, 278687, 1035, 31001, 55065, 63411, 86261, 23817, 232080, 85824, 91524, 232483, 83141,
    160582, 247, 31322, 35516, 82192, 50998, 183174, 64238, 55404, 98653, 126978, 23662, 154145,
    236622, 234851, 252794, 48545, 122877, 148270, 114577, 110212, 165030, 203832, 134591, 131675,
    127394, 39150, 1213, 113793, 35828, 117868, 202457, 1291, 10405, 2181, 89466, 156550, 92655,
    48673, 173792, 42280, 201456, 159471, 222558, 14727, 202689, 223441, 144754, 24708, 317283,
    166523, 25886, 99011, 24903, 128637, 25020, 36534, 148512, 237386, 259091, 320405, 216528,
    360081, 348296, 198670, 281511, 116903, 279083, 227952, 313308, 294644, 21192, 110949, 129853,
    230620, 22209]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [88354, 75383, 82040, 100624, 75461, 80344, 22708, 75489, 31574, 100703, 63139, 232515, 49513,
    50742, 27937, 91524, 232080, 85824, 63411, 86261, 318451, 232483, 50894, 55404, 234851,
    215115, 31322, 252455, 247, 63519, 160582, 57642, 154145, 35828, 126978, 258511, 35516,
    131712, 1012, 23662, 103999, 114345, 1213, 236622, 76839, 221459, 197665, 100357, 10405,
    156550, 155814, 92655, 189934, 48545, 122877, 88474, 31777, 223441, 24708, 165030, 315160,
    166523, 25886, 221508, 135361, 272970, 222699, 148512, 198670, 360194, 281511, 116903, 292753,
    175211, 299388, 22209]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [21, 257010, 129939, 22456, 52744, 80239, 164248, 119913, 9210, 22355, 146641, 50906, 9172,
    127161, 200155, 50807, 37844, 22528, 232080, 85322, 169970, 33567, 83141, 53943, 31322,
    111545, 75786, 9472, 38343, 137217, 85824, 215042, 260, 109580, 37263, 9931, 278687, 1035,
    231397, 86261, 114076, 170149, 48271, 82192, 241979, 271088, 232515, 203213, 75861, 143054,
    120734, 160907, 9700, 203614, 50996, 28360, 51056, 64224, 302234, 170330, 136195, 89533,
    250454, 64300, 91718, 10731, 91835, 104313, 82058, 76770, 38591, 243056, 215140, 222235, 1433,
    23460, 1091, 64647, 129503, 10501, 134591, 80549, 77937, 38924, 155289, 113793, 117868,
    163081, 153575, 127704, 109976, 133975, 100357, 92655, 2088, 24258, 131675, 171001, 10456,
    55675, 236622, 226043, 100797, 241157, 146813, 10376, 323358, 77221, 154105, 225062, 226247,
    98653, 33907, 164913, 2064, 183220, 303841, 121996, 236186, 50642, 35976, 203832, 85866,
    129447, 77171, 127394, 39146, 127683, 23817, 48460, 23664, 100824, 247070, 173184, 48376,
    232158, 219921, 183174, 265285, 265337, 98626, 332923, 98808, 32219, 24326, 197727, 164891,
    89502, 147222, 200312, 145873, 28995, 121416, 38966, 2682, 130472, 137539, 165412, 51796,
    92811, 56574, 173792, 320539, 131968, 136596, 38850, 202506, 42336, 165514, 14374, 251788,
    144021, 148270, 112721, 114577, 243616, 102264, 210876, 36412, 200371, 87317, 42883, 123182,
    51617, 32527, 42971, 114922, 284621, 236350, 276445, 94092, 105837, 100082, 160693, 24206,
    118457, 4292, 83310, 31797, 164668, 64152, 23369, 129464, 160500, 56021, 117989, 240210,
    41420, 297405, 155644, 247290, 241278, 104684, 235772, 185309, 210033, 240879, 2743, 135189,
    159471, 77557, 32334, 93713, 216146, 4514, 105341, 43399, 222463, 77571, 166311, 67894, 41795,
    343976, 162425, 206457, 267507, 253069, 14727, 42649, 289212, 112846, 133760, 41911, 232931,
    36425, 176656, 215926, 143273, 317283, 191773, 24841, 181610, 35014, 115444, 175836, 285224,
    200974, 190344, 30543, 3166, 332858, 128637, 153978, 54193, 134325, 82725, 136662, 59134,
    289225, 115631, 285470, 237386, 318264, 279961, 259091, 320405, 263698, 340327, 253821,
    192892, 335237, 360081, 348296, 248817, 251948, 309002, 116806, 281507, 268011, 341146,
    190523, 268056, 256556, 228030, 358375, 337289, 60734, 60747, 364273, 18936, 269186, 213021,
    96589, 200584, 8328, 363312, 316751, 19270, 353522, 150695, 168772, 306843, 301231, 205074,
    19594, 96911, 339994, 172971, 141478, 133080, 320345, 158708, 286389, 230419, 189722, 221209,
    153099, 281144, 187844, 311373, 108175, 40028, 188208, 20747, 260427, 345612, 97684, 108232,
    231625, 360103, 266721, 255467, 21192, 135893, 21209, 239939, 356230, 308484, 110949, 292970,
    277800, 74893, 296366, 188440, 275675, 321407, 21881, 126763, 197240, 304926, 355307, 325585,
    230620, 22231]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [80212, 246911, 29843, 34170, 27503, 186, 63278, 75749, 34794, 242949, 40928, 242816, 198,
    100687, 136613, 111894, 23485, 31412, 76415, 23434, 34227, 188630, 109672, 76656, 10812,
    75999, 31303, 31448, 41129, 202434, 161075, 42136, 111942, 358, 23238, 99705, 38767, 10220,
    23888, 109756, 164591, 165141, 221564, 170676, 173808, 143211, 284822, 234876, 101072, 56131,
    236697, 1440, 119740, 191824, 51244, 188937, 35785, 315195, 30258, 121217, 252752, 14414,
    154306, 232861, 36030, 43510, 4643, 123042, 144754, 83952, 42724, 220270, 14957, 171646,
    67293, 134683, 271224, 121883, 93435, 128641, 99071, 243748, 244180, 349376, 184313, 257140,
    347233, 79046, 345983, 149491, 228859, 354512, 264363, 308202, 364172, 36886, 276188, 27024,
    169300, 20235, 74252, 361189, 126309]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [80212, 246911, 52, 29843, 27503, 31084, 186, 119951, 235928, 134069, 34794, 91397, 242949,
    9963, 22350, 198, 100687, 246931, 75749, 206922, 55065, 164293, 130026, 127325, 136613,
    131578, 31001, 31412, 188630, 76415, 63244, 34227, 34748, 441, 31303, 38767, 23485, 64044,
    10812, 89651, 28238, 120247, 234876, 1337, 120594, 100960, 146784, 144453, 41129, 202434,
    10385, 165275, 221564, 35756, 188937, 155591, 236299, 143211, 35813, 4821, 76193, 63445,
    159340, 236697, 76808, 266024, 10220, 279739, 243107, 76656, 165141, 191824, 315195, 154306,
    134265, 39034, 36030, 185731, 257619, 156223, 166857, 4643, 144754, 83952, 77050, 82710,
    284822, 243748, 295235, 240508, 244161, 244180, 349376, 347233, 345983, 178561, 149491,
    364003, 245578, 308202, 37497, 179820, 347041, 245945, 36886, 27024, 180538, 169526, 270938]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [219397, 246911, 50725, 29843, 27503, 75489, 119951, 134069, 235928, 9498, 34794, 164225,
    246931, 75749, 31574, 55065, 22555, 9963, 31432, 63411, 131578, 164293, 358, 188630, 31001,
    230625, 154145, 159009, 109690, 158919, 63445, 38763, 10885, 76415, 794, 89651, 171296, 31987,
    15142, 430, 48318, 136613, 120594, 91900, 64023, 119740, 266024, 10220, 164590, 76656, 131629,
    170278, 156550, 165275, 35756, 65972, 102920, 236299, 35813, 220298, 57536, 120247, 57643,
    136673, 236697, 76808, 120428, 100960, 35828, 1260, 223607, 38463, 37329, 65082, 34359,
    309555, 111111, 163234, 315195, 78325, 92381, 39034, 128348, 243376, 185731, 243657, 110212,
    123042, 83952, 222049, 307517, 30522, 67293, 77050, 202720, 261939, 34417, 25020, 93435,
    128641, 284822, 184313, 79046, 345983, 101991, 245578, 37497, 179820, 364173, 347041, 47026,
    36886, 74252, 40090, 344760, 339772, 195236]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [88354, 83079, 75489, 119951, 31574, 126978, 34170, 40928, 232483, 55065, 242949, 75749, 23434,
    173113, 31001, 27673, 63411, 29863, 164293, 22555, 154145, 52797, 109691, 10405, 214901,
    159009, 51125, 109672, 89651, 75599, 22603, 120594, 1051, 99705, 35828, 234851, 156550, 30258,
    173808, 31987, 243376, 110212, 57643, 89416, 261818, 34359, 87379, 35785, 42332, 29092, 65585,
    35813, 4643, 202691, 307517, 67293, 134683, 190169, 25886, 99011, 261939, 34417, 4266, 25020,
    15142, 184313, 347233, 227952, 74252, 362433, 40088, 282419, 250696, 169526, 344675, 22209]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [9057]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 20 30 m54 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [9057]
private theorem eq55 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, -4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [21, 75383, 9088, 9164, 127060, 40292, 100624, 63139, 129397, 100703, 127036, 104163, 117779,
    53970, 234, 50742, 247, 82085, 22822, 225682, 27765, 38343, 54954, 50807, 29863, 75662,
    109531, 224034, 50235, 9732, 145368, 484, 214993, 224024, 170172, 23229, 318451, 275262,
    98465, 91618, 100937, 143046, 173124, 50894, 83229, 91524, 158933, 102381, 86800, 23020,
    38432, 256879, 236077, 237890, 162688, 50972, 111507, 64118, 161229, 214241, 10913, 232572,
    131629, 49895, 55856, 23888, 102407, 234851, 215115, 103999, 1051, 23460, 76839, 91733, 88679,
    203623, 215214, 49574, 23377, 23705, 88449, 749, 99603, 82130, 28116, 103905, 203220, 131123,
    1440, 1175, 63978, 89704, 50331, 252455, 1012, 160922, 24272, 91010, 64627, 82350, 111131,
    219921, 55770, 111138, 87112, 143085, 91659, 77175, 34268, 232158, 202457, 117884, 164648,
    221459, 224308, 104388, 83310, 57642, 159009, 23238, 243016, 48376, 55845, 117989, 76138,
    3217, 51125, 159374, 219965, 87379, 191648, 261834, 98662, 211976, 28907, 170671, 131732,
    232979, 203632, 146971, 220032, 101550, 272838, 2047, 76716, 3431, 51426, 320093, 130472,
    42180, 77400, 151976, 53365, 56497, 51871, 104838, 56540, 165441, 121977, 165517, 311901,
    43284, 237313, 37632, 237958, 14552, 190298, 311073, 36074, 34580, 122403, 156299, 4693,
    289294, 253293, 222485, 121777, 249312, 28328, 290965, 308892, 101348, 68211, 39063, 32508,
    170842, 24766, 24861, 190353, 13987, 165088, 25933, 94129, 135361, 135378, 123315, 272970,
    154083, 213715, 265337, 11448, 28787, 243222, 307456, 196253, 219942, 77956, 297331, 34359,
    37357, 243126, 41492, 176376, 118916, 272473, 247290, 257345, 78026, 188761, 155232, 136653,
    210111, 242012, 247075, 78061, 243284, 146577, 93602, 41601, 327390, 81201, 243411, 261487,
    92741, 90983, 38168, 56336, 83661, 65779, 92151, 170699, 155879, 266719, 57791, 51244, 243443,
    152096, 57844, 92790, 252831, 102901, 165408, 166164, 243494, 197413, 275282, 42280, 130360,
    37996, 38681, 88474, 2743, 189117, 89011, 230067, 43801, 14414, 230926, 66850, 51951, 281799,
    58243, 36346, 186044, 177317, 58792, 186262, 223441, 131446, 192001, 105541, 201724, 207519,
    166440, 24708, 232187, 106535, 266116, 67138, 52100, 67157, 42856, 123059, 156619, 122639,
    93260, 67203, 113893, 215926, 247616, 266765, 166523, 146058, 147731, 221622, 36102, 42975,
    154412, 112940, 201016, 185416, 58639, 251180, 324881, 82289, 49977, 80620, 51328, 165190,
    90971, 275335, 261818, 114285, 89645, 89733, 28834, 89987, 211048, 166712, 90046, 196277,
    195409, 65385, 53330, 286883, 260803, 336659, 57066, 11244, 252351, 101179, 64978, 147476,
    39312, 296889, 136956, 109863, 186200, 66761, 231762, 145891, 251691, 243580, 58272, 247589,
    211907, 138964, 90288, 68147, 237996, 256364, 24117, 92431, 29278, 13862, 341879, 89859,
    14982, 132559, 106671, 105716, 50017, 172901, 12856, 285245, 201422, 14115, 113030, 136662,
    15142, 192230, 105863, 58648, 77881, 145600, 57621, 14191, 137584, 114357, 77359, 185925,
    144948, 24548, 176947, 24802, 190169, 39657, 221508, 210249, 198362, 267735, 186349, 100114,
    287406, 94470, 339146, 241779, 207764, 207784, 263548, 36567, 206127, 190430, 241805, 357329,
    307632, 323446, 253641, 5093, 237368, 285510, 354963, 189276, 99161, 213988, 204056, 216427,
    280028, 309784, 220431, 211170, 119367, 273152, 207978, 116490, 244400, 263759, 148931,
    161134, 263774, 352466, 26091, 334435, 319397, 149014, 201809, 244446, 182090, 361955, 79010]
private theorem eq56c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [273274, 330969, 227566, 360187, 300856, 298017, 360194, 347701, 345935, 238693, 330543, 281511,
    309009, 358402, 276293, 331041, 79103, 90733, 353453, 312192, 278188, 139967, 326652, 227952,
    87920, 312243, 268150, 348705, 360221, 350597, 140160, 90760, 354336, 71339, 209877, 228128,
    209625, 311173, 291862, 59741, 291875, 132746, 329474, 240902, 242447, 88635, 167841, 123882,
    220754, 132769, 228357, 134700, 217417, 318813, 223020, 160211, 301087, 347281, 281921, 54722,
    190773, 349515, 18031, 281979, 157847, 134733, 45799, 353777, 162188, 187159, 245020, 220903,
    302127, 72233, 310019, 289090, 288161, 124301, 272744, 45899, 18137, 150213, 339930, 264282,
    95755, 88013, 306043, 18235, 248054, 79379, 262820, 268650, 245193, 95888, 187265, 193967,
    7679, 187319, 233852, 18359, 95965, 302158, 7787, 357251, 124489, 7821, 60238, 359106, 282443,
    60627, 356370, 269019, 354473, 269091, 245556, 160302, 289900, 284494, 249990, 357066, 360228,
    352385, 230305, 358763, 86221, 283785, 239327, 83027, 248331, 326407, 290031, 26797, 168857,
    318497, 29586, 239524, 19522, 46927, 302313, 280941, 363842, 150838, 347594, 125547, 73311,
    179866, 213133, 150874, 187593, 79733, 19754, 79766, 332445, 309509, 47023, 288395, 336343,
    133080, 34703, 245899, 360240, 280950, 49209, 333122, 350308, 146391, 286413, 335928, 248436,
    240957, 277492, 255135, 35484, 194387, 335966, 353574, 306885, 296040, 284110, 169219, 125934,
    234302, 310680, 338945, 29618, 54331, 33258, 255212, 153099, 180141, 246052, 20239, 205244,
    218609, 61933, 326910, 354189, 218814, 262886, 274319, 194556, 40032, 292753, 20698, 362433,
    97684, 328568, 294644, 264829, 251477, 255421, 49816, 231027, 267234, 180764, 341791, 129839,
    357159, 294696, 335148, 237603, 265997, 117455, 321887, 199746, 264950, 21514, 310707, 355241,
    313640, 108917, 279239, 47720, 246621, 199888, 194879, 304872, 321371, 288920, 292970, 277800,
    213607, 286664, 333232, 339965, 52472, 109138, 319903, 319904, 113648, 176238, 360618, 357323,
    175248, 75146, 355876, 206704, 318852, 352092, 113685, 335187, 126777, 130986, 269888, 339714,
    325585, 22078, 50181, 263155, 53911, 22175, 246869, 176279, 328266, 311523, 323233, 221406,
    191569, 314480]
private theorem eq56c450 : m56c0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -2, 1) (1, 0,
  1) c56c450 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -2, 1) (1, 0, 1)
  (c56c0 ++ c56c450) = m56 := (fastChain eq56c0 eq56c450)
private noncomputable def c57 : List Nat :=
  [9107, 52512, 52911, 75414, 261377, 27434, 37302, 75461, 27482, 52744, 129949, 98406, 27910,
    102339, 80344, 89247, 128, 127003, 54383, 232082, 52716, 22495, 224838, 48277, 22732, 27673,
    235923, 200155, 158848, 219432, 30965, 203524, 235645, 214901, 22708, 49513, 145402, 9367,
    127186, 209076, 63278, 127106, 9254, 85360, 181283, 256850, 164382, 203213, 80279, 232483,
    131586, 63728, 169985, 34749, 37236, 156, 34436, 278685, 667, 111058, 134206, 185187, 63214,
    75999, 22974, 31796, 263228, 263238, 272804, 323358, 129957, 9386, 31369, 33710, 176324, 654,
    56004, 111996, 9311, 53943, 34797, 86334, 120639, 10456, 30166, 85889, 173183, 258537, 48318,
    1551, 77937, 63945, 77199, 55985, 55675, 64077, 76146, 134902, 33842, 10009, 11047, 82326,
    80740, 25074, 56127, 101072, 120734, 28145, 114345, 76235, 127990, 41389, 81050, 1255, 164734,
    109733, 248711, 197665, 112131, 196766, 197450, 316382, 137839, 122214, 4483, 159583, 76551,
    100801, 1579, 1678, 160938, 63760, 51117, 251604, 100828, 38498, 76432, 136900, 63999, 28751,
    56021, 55878, 164737, 38597, 23906, 226043, 92537, 80823, 321454, 261622, 82389, 114224,
    215628, 30219, 121283, 251726, 121362, 202560, 38961, 137516, 295140, 87052, 121936, 11364,
    85962, 132011, 33982, 196831, 200770, 210767, 57336, 98941, 4476, 195448, 235807, 215823,
    247574, 211898, 129520, 25746, 148144, 111332, 86433, 173216, 41928, 24841, 30285, 159316,
    131712, 136199, 2128, 23831, 120581, 28409, 10199, 23249, 237113, 76116, 103945, 76368, 88941,
    1681, 80635, 225722, 137949, 173699, 155814, 282541, 92603, 154239, 165221, 155653, 207030,
    147046, 12071, 118020, 284393, 225861, 92698, 181419, 247088, 120653, 1891, 190105, 314741,
    65821, 249339, 290833, 56377, 13051, 226540, 128105, 40366, 196811, 91999, 65983, 235528,
    54104, 252331, 127493, 76732, 38984, 134956, 57083, 190226, 28261, 41753, 177306, 88498,
    14418, 196237, 115189, 226907, 66846, 110060, 43360, 78322, 215798, 190277, 145956, 122287,
    105376, 14601, 243612, 105397, 253253, 24644, 257926, 132111, 262718, 210113, 119272, 213809,
    130122, 282502, 266742, 67194, 66303, 156386, 222049, 192043, 171614, 325576, 272492, 134681,
    92434, 275373, 122766, 51632, 271224, 172740, 173996, 238319, 122789, 106744, 78753, 67453,
    41992, 77913, 276465, 129720, 91164, 25052, 78813, 274535, 309613, 223811, 222732, 209425,
    296511, 189200, 279945, 360373, 208107, 182175, 119001, 294146, 178942, 193663, 174421,
    323115, 324981, 338765, 149964, 304339, 285857, 172168, 18153, 289681, 323816, 96390, 200556,
    290347, 257316, 124981, 363455, 361977, 338889, 198952, 342567, 346366, 96520, 320227, 153232,
    229062, 319070, 293446, 73229, 213115, 169142, 155054, 97240, 49254, 49275, 236991, 141807,
    158790, 158807, 246092, 296179, 191529, 117280, 250675, 213374, 348953, 241559, 319130,
    343645, 137099, 219078, 332834, 266652, 360321, 114008, 332316, 175197, 189916, 27309, 265130,
    47841, 188425]
private theorem eq57 : m56 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -4, 3) (1, 0, 1) c57
  = m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [30941, 221770, 27467, 63103, 54796, 50215, 397, 75449, 9126, 127017, 54810, 169973, 37837,
    127094, 38277, 196358, 158981, 76785, 91718, 98489, 181406, 75512, 27929, 127154, 35297,
    118890, 10447, 56034, 175582, 34933, 345595, 3585, 173520, 42845, 41093, 240887, 55605, 98535,
    56061, 170376, 81056, 104300, 77233, 65117, 101166, 120940, 131841, 121319, 252714, 172877,
    186143, 92208, 170749, 203333, 260768, 42495, 189145, 148118, 279784, 4680, 53482, 225041,
    232914, 279858, 177647, 186072, 41945, 322042, 191435, 71867, 301095, 305498, 72314, 308040,
    284476, 201904, 150820, 260137, 328494, 358925, 214583, 109100]
private theorem eq58 : m57 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -8, 7) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [37173, 80214, 54796, 63103, 75599, 397, 9126, 281, 38277, 31047, 37837, 146655, 100767, 215075,
    196358, 127154, 22506, 35297, 231397, 91718, 190036, 98489, 75807, 27929, 37895, 223548,
    181406, 134670, 31303, 55605, 76785, 10447, 98535, 91689, 104300, 137628, 121965, 345595,
    87496, 225843, 320516, 56131, 23662, 56148, 23369, 34933, 176436, 159041, 77233, 48644,
    137726, 52808, 57132, 3585, 102224, 222559, 248916, 189145, 251622, 148118, 118100, 106380,
    91133, 232914, 279858, 137886, 42845, 177647, 93398, 306236, 68884, 58675, 253579, 204013,
    284476, 201904, 320253, 214755, 213312, 341829, 310349, 189859, 310702, 21030, 133930, 21334,
    214583]
private theorem eq59 : m57 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -8, 5) (1, 0, 1) c59
  = m59 := by decide +kernel
private theorem sp59 : fastSparse 20 30 m59 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat := [9057]
private theorem eq60 : m57 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, -8, 5) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat := [9057]
private theorem eq61 : m57 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, -8, 7) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [37173, 29821, 27434, 129949, 37837, 37302, 75461, 27910, 80344, 52746, 63278, 200155, 40928,
    235659, 91370, 155147, 75599, 127272, 22495, 31047, 156, 34771, 252537, 75786, 235923, 49513,
    9321, 172802, 214901, 53943, 22555, 9332, 22506, 99545, 27601, 27673, 127186, 9987, 27839,
    256850, 63642, 203213, 34436, 146655, 270121, 278685, 64344, 111996, 75807, 50259, 120225,
    22603, 190036, 203614, 197665, 323358, 33710, 223548, 76146, 31369, 753, 10787, 104315, 76551,
    901, 164532, 114345, 215140, 50275, 215126, 131712, 136195, 86334, 24298, 171001, 251610,
    23831, 23249, 41389, 1255, 112131, 120702, 137527, 137726, 77937, 260731, 31303, 155289,
    38498, 99705, 55675, 237113, 248711, 89416, 226043, 92537, 32219, 102820, 173370, 238192,
    65826, 121362, 121053, 30250, 203711, 24258, 11047, 100803, 54534, 225843, 120734, 63760,
    23369, 76784, 55985, 10456, 63999, 160500, 56021, 23278, 271278, 65133, 155653, 203659,
    164913, 153158, 190113, 249333, 202560, 2576, 56377, 267435, 129984, 196766, 121965, 316382,
    11364, 38850, 191636, 240865, 325565, 109882, 87263, 29092, 33982, 200780, 57328, 105341,
    215823, 113884, 86433, 52084, 198049, 266742, 166478, 176656, 323624, 78716, 43710, 306236,
    201503, 160970, 91164, 10009, 1370, 2128, 80740, 320516, 56127, 101072, 1579, 64152, 56148,
    197353, 100824, 127990, 207054, 155814, 282541, 28819, 65162, 266045, 170676, 241278, 219807,
    120712, 137539, 54104, 121488, 35785, 42332, 243199, 57313, 93700, 43349, 3625, 216156,
    101732, 163600, 251622, 145956, 122287, 14601, 66130, 58360, 219840, 301681, 91133, 146017,
    226493, 29240, 137886, 200414, 177084, 67198, 275297, 307517, 84307, 315160, 173955, 41945,
    122705, 288987, 110300, 172740, 257397, 165075, 284554, 106744, 78753, 110340, 67413, 101835,
    67453, 190178, 14094, 3181, 54685, 315146, 118464, 129720, 32132, 107020, 314830, 253579,
    309613, 282851, 222732, 15857, 157008, 177983, 178012, 195614, 340327, 233329, 349116, 148988,
    359741, 349141, 189969, 339260, 119001, 208170, 167637, 359490, 99214, 149338, 295420, 198749,
    107729, 272401, 60762, 353314, 257316, 198952, 342575, 315788, 260099, 125437, 357103, 364172,
    223172, 73368, 269290, 143786, 141596, 336354, 290098, 340854, 158766, 221122, 354047, 130803,
    284119, 49275, 303576, 151089, 169388, 355406, 272122, 142114, 348953, 205878, 21030, 175197,
    276115, 189916, 27309, 342014, 225647, 188425, 98153, 279697, 33510, 63003, 142993]
private theorem eq62 : m56 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -4, 1) (1, 0, 1) c62
  = m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [261377, 80214, 27482, 34170, 29875, 127003, 235645, 9126, 102339, 158848, 33567, 34797, 137147,
    22708, 38277, 185187, 231397, 9311, 100767, 80279, 214863, 111942, 181283, 81050, 263228,
    48283, 111058, 136900, 85889, 64659, 181406, 232483, 35297, 48318, 37236, 91689, 272804,
    134902, 92129, 145402, 160938, 28145, 51117, 55605, 10447, 242223, 31448, 104300, 154239,
    131921, 38961, 196811, 295140, 345595, 122929, 4476, 4002, 89247, 134924, 82326, 56131, 23662,
    243056, 28751, 164734, 258537, 159041, 66572, 40366, 65983, 87052, 181523, 135188, 177306,
    226907, 248916, 210767, 98941, 215798, 105376, 68072, 314586, 119272, 232914, 111332, 12771,
    282502, 77653, 192028, 41928, 287358, 25833, 200974, 114889, 238319, 122789, 53513, 68884,
    198081, 77913, 58675, 209425, 327267, 208107, 107556, 335629, 323816, 96390, 200556, 290347,
    361977, 319070, 264600, 218417, 169142, 141807, 214765, 310349, 213374, 292790, 241559]
private theorem eq63 : m62 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -8, 3) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [30934, 80214, 34170, 29875, 127003, 34797, 22355, 9172, 85303, 75606, 33567, 126978, 169970,
    37649, 214863, 22708, 160461, 33629, 86786, 337, 317393, 91835, 40989, 160582, 91689, 914,
    170330, 258511, 130275, 81050, 10657, 181406, 231397, 48283, 111942, 134924, 196811, 42192,
    104113, 35297, 75749, 85360, 51117, 35604, 41190, 10447, 31448, 260746, 159041, 261622,
    104622, 131921, 13063, 4476, 118457, 48364, 82326, 226144, 38591, 56131, 55741, 243056, 28751,
    23684, 37598, 164591, 252612, 215603, 209997, 91964, 30386, 40366, 76732, 85962, 345595,
    14374, 196831, 14467, 211990, 77653, 192028, 317283, 172845, 25833, 66353, 15054, 236350,
    235846, 160693, 58675, 139445, 163752, 268011, 182210, 300392, 302168, 200556, 96404, 141463,
    189722, 169142, 294947, 337362, 327262, 250675, 323018, 349208, 292790, 241559, 133598,
    246849, 318874, 327916]
private theorem eq64 : m62 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, -8, 1) (1, 0, 1) c64
  = m64 := by decide +kernel
private theorem sp64 : fastSparse 20 30 m64 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat := [9057]
private theorem eq65 : m62 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, -8, 1) (1, 0, 1) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 20 30 m65 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat := [9057]
private theorem eq66 : m62 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, -8, 3) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [9057]
private theorem eq67 : m56 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, -4, 1) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [9057]
private theorem eq68 : m56 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-3, -4, 3) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,-8,7) (1,0,1) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,-8,5) (1,0,1) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,-8,5) (1,0,1) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,-8,7) (1,0,1) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-4,3) (1,0,1) R10.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,-8,3) (1,0,1) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,-8,1) (1,0,1) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,-8,1) (1,0,1) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,-8,3) (1,0,1) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-4,1) (1,0,1) R10.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-8,3) (1,0,1) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-8,1) (1,0,1) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-8,1) (1,0,1) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-8,3) (1,0,1) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-4,1) (1,0,1) R10.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-8,7) (1,0,1) R10.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-8,5) (1,0,1) R10.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-8,5) (1,0,1) R10.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-8,7) (1,0,1) R10.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-4,3) (1,0,1) R10.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-2,1) (1,0,1) R10.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,-8,-1) (1,0,1) R10.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,-8,-3) (1,0,1) R10.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,-8,-3) (1,0,1) R10.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,-8,-1) (1,0,1) R10.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-4,-1) (1,0,1) R10.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,-8,-5) (1,0,1) R10.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (5,2,5) (7,-8,-7) (1,0,1) R10.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,-8,-7) (1,0,1) R10.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (5,2,5) (5,-8,-5) (1,0,1) R10.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-4,-3) (1,0,1) R10.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-8,-5) (1,0,1) R10.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-8,-7) (1,0,1) R10.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-8,-7) (1,0,1) R10.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-8,-5) (1,0,1) R10.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-4,-3) (1,0,1) R10.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-8,-1) (1,0,1) R10.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (5,2,5) (3,-8,-3) (1,0,1) R10.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-8,-3) (1,0,1) R10.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-8,-1) (1,0,1) R10.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-4,-1) (1,0,1) R10.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,-2,-1) (1,0,1) R10.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-8,-1) (1,0,1) R10.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-8,-3) (1,0,1) R10.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,-8,-3) (1,0,1) R10.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,-8,-1) (1,0,1) R10.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-4,-1) (1,0,1) R10.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-8,-5) (1,0,1) R10.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-8,-7) (1,0,1) R10.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,-8,-7) (1,0,1) R10.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,-8,-5) (1,0,1) R10.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-4,-3) (1,0,1) R10.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,-4,-3) (1,0,1) R10.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,-4,-1) (1,0,1) R10.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done43 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-2,-1) (1,0,1) R10.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-8,7) (1,0,1) R10.union m57 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done59 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-8,5) (1,0,1) R10.union m57 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq59
    sp59
private theorem done60 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,-8,5) (1,0,1) R10.union m57 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,-8,7) (1,0,1) R10.union m57 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done57 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-4,3) (1,0,1) R10.union m56 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-8,3) (1,0,1) R10.union m62 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done64 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-8,1) (1,0,1) R10.union m62 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq64
    sp64
private theorem done65 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,-8,1) (1,0,1) R10.union m62 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq65
    sp65
private theorem done66 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,-8,3) (1,0,1) R10.union m62 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done62 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-4,1) (1,0,1) R10.union m56 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,-4,1) (1,0,1) R10.union m56 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (5,2,5) (-3,-4,3) (1,0,1) R10.union m56 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done56 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,-2,1) (1,0,1) R10.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 19 29 dirs19 dirs29 (5,2,5) (0,-1,0) (1,0,1) R10.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 19 29 dirs19 dirs29 (5,2,5) (0,-1,0) (1,0,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo6.R10.NegY
