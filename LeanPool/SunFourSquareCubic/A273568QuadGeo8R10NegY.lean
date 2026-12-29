/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R10Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R10.NegY
/-- Packed bitset 0 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask0 : Nat := sunMask% [
  "2ffa0f2ffa112fff05fffe893ffbf5affaabaffe892ffa81affa8d6fff4f6fff45fffabd2ffa972ffa033f",
  "ff13g18/2ffa7f6ffa01bffbg11/a9dg12/3ff2297f460d3f86093ff26fbfeabbg14/decd7f0b4ffffffff",
  "f02393f128f3f220bff3f19ffffffff575dffffff3f423f7ff309bf02093f22bbff233b3f2e6d3ff33f3ff",
  "fb33ff7373fff3f3ff3f3ffffff3fff333ff333fff33f7ff373fff333fff3377ff3bf3ff3b33ff773g27/3",
  "3fbff333fffb33fff3333ff3337f575f6ff655ffffff6fc6576fff75efeeffefcfddefcedd6f76756fc75d",
  "6f4655ff46f5efcedd6ff65f7f77f5ffffffff5755ffffff6f467f6ff655efc6556f4655ff4657fff6d5ff",
  "0f0fffff45ffdf8dff8f01ff1f61ffafabff2f27ff5f91ff5f11ffaf63ff0f01ff0f31ff0f85ff6fffff3f",
  "11ffffffff3f73ffffffff0f3fffff01ffff01ff0f11ffffffff2f212f32ff3ff3332f66372fa6233f3373",
  "afaaab2ff6232f63236f32636f23632f2223ff22b3ffffffeffeeg13/3f3333ffffff2f223fffffffaf322",
  "32f2f33fff2332f2fa36fcf4f6fff67ffffff6fef4fffffffefefef6fff476f4f576f5ff7efcfcf6f4ff7f",
  "f4ff77f5fd77f7f577f7ff7ffffff7f5f57ffffff6f4fffffff47ffcfc76f4f57ff4f5fefefcf2ff22f7ff",
  "6456ff6f5ffffff2ff2e3ffffff2fff012ff201fffffffff7c56ff209fff2312ff28f3ff2033ff711fffff",
  "f3fff11ffffff3ff23ffff203aff2016ff233fff2112ffa212fffffffff012f4f256faf012f3f63ffffff2",
  "f0f0f2fcf03ffffff6f0f4f2f0f11ff0f312f0f952f2f0f7f7f55ffffff3f1f5fffffff3fff3f7fff19af0",
  "f01af8f99ff0f112f2f232f624f2ff2812fce0dffc6452f5261affaab6f47452fc2093ff2096f53f12f420",
  "fff6231affa8f2f62033f7f31ffffff3f5311ffffff6f567f6ff201af42012f4211ff7f512f620g145/af8",
  "a9f6ff24fefc60d2ff709ff1269efeeefaff6493f53192f52896f1349ffffffff0a392f02fdaf620b3fb71",
  "9ffffff3f3319ffffff2f02bf6ff209af2f093f8299ff1f192f22096f46cf6ff6c76ff6c7ffffff6f56f7e",
  "feeef6f46e76f4fcf6f76e76f47c7ff46cfffffff6fc6c7ffffff7f7ff7ffffff7f57d7ffffff6ff6fffff",
  "6c7eff6c7ef46d7ff46d7ffffff2f0a0f2ffa012f4e05ffffff2ffa61afaaab2f0f8f2f4a012f5a01ef8bc",
  "9af0a11ff0a332f0f85af2ac73f3f11ffffff3f1b11ffffffaf9abf6ffa21af2a232f2a1fff0f112f2e056",
  "f020ffff20f6f46056fff81ffffffeffaab6f86096f42f17f12016f83416f0221ff0a337f06857f3f1b7f7",
  "755ffffff7f3333ffffffff263f6ff223ef02016ff233ff46d5ff6209fffedf6ff6456f46f5ffc6456f76f",
  "7ffffff6f46456f46456f56556f67777f4645ff4e757f46c5ffffff7fff55ffffff7f5755ffffff6f66ff6",
  "ff645ef46456f4e55ff5ed56f66452f220fffffff2fe6052fa6092f3a61afaaebafaf892f62013f320f6f6",
  "3412f2203ffa2312f22852f26033f3f3dffffff7ff7f5ffffff2f22ff7ff311af220f2f2273ffff512f220",
  "1ff320f7ff2f12f76072f96052f1a61bfbaeb2fff233fd311af9f896f13412f1201ff9ab92f12cfaffbab3",
  "f3715ffffff3f1f1fffffff2f12ff6ff245ffffffaf3f33ff1215ffffffff775ffff6456f66456fe64f6ff",
  "665efeeefefffcdeff6456f7747ffff456f6645ff66ff6f66c57f66477f7755ffffff7f7ff7ffffff6f667",
  "f6ff6e7ff77556f66f5g12/6f0a0ffff2412f47152f860f3f1371efaebbff16212f6221ef56457f1351ff0",
  "2f1ff2f312f1a8faf22033f3f11ffffff3f5311ffffff2f263f6ff201bf9b99ffffffff131f2f2201ff220",
  "ffff7f9ff6e0dffae0fff3269ffaaabffaf89ffef89ff3719ff2369ffffffffaafdff228dfff20bg14/331",
  "9ffffffff2f3ffff2abffffffff26fbff2219ff22092f462f3ff62b2f66272ff6333ff773afaeafff462f2",
  "f46236f56676f0f632f2723ffffff2f06af2f26637f7777ffffff3f3737ffffff2f06bfffffffbf17332f0",
  "6fbff8ebb2ff6a32f020f2ff2812f46052f8f016fd665afaeab2f06012f42412f52016f83413f131fff9bb",
  "92f02872f2f0f3f3751ffffff7f1393ffffff2f2f3feff221ffffff2f0211ff46f5ffffffaf8f8feffecda",
  "fcefdaf8f89affaedbfbbfbafaeabffffffef9a89ffcbc9ffffffff8ab9bf9bffefaaffbfbf9dffffffbfb",
  "bfbffffffaf9abfeffaa9afce89af8a99ff8f99affaa9g144/2f46ff6ff6892f668d2f878b2f12e9afaaab",
  "2f07892f4a892f16896ff3c92f02a9ffffff2f2faf2f238b7f77ddffffff3f1399ffffff2f02ff6ff6cdff",
  "2fab2f72bbff0f9d2f228f2f2edf2ffac12f7ee72f8ecf3f1ae1afaaeb2f0fc1afcbc92f3ac16f2be7ffff",
  "ffff0af12f0fc7afaacf3f3fd1ffffff3f1bd1ffffff6fceffeffac5affbc13f1bd1ff6ed52faae16f4f5f",
  "6fff456f4ff77fcf456f5f65efefef6f4f656f4f456f5f456f5f45ffffffff6f7fefcfcd6f6f477f7f5fff",
  "ffffff5f55ffffff6f4f7fefff55ffffcd6f4f55ff4f556f6f45g144/2f025fffffff2f4e452fa6632f126",
  "fafaafbaf26632f42412f12f1ffffff2f0249ff6f75ff02c56f66477f3751ffffff3f1b51ffffff2f02ff6",
  "ff241bf0a413f22f1ff025f2f2a41"]

/-- Packed bitset 1 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask1 : Nat := sunMask% [
  "2ffa0f2ffa012ffe05fffe893ffbf1affaabaffe892ffa01affa896fff4f6fff45fffab92ffa852ffa033f",
  "ff11g18/2ffa3f6ffa01bffbg11/a99g12/3ff2093f460d3f86093ff26fbfaaabg14/decd7f034ffffffff",
  "f02393f028d3f220bff3f19ffffff7f575dffffff3f023f7ff209bf02093f223bff223b3f22093ff33f3ff",
  "f333ff7373ff73f3ff3f3ffffff3fff333ff333fff33f7ff373fff333fff3333ff3bf3ff3333ff733g24/7",
  "ff33fbff333fff333fff3333ff3337f575f6ff655ffffff6fc6556fff75efeeffefceddefcedd6f56556f4",
  "7556f4655ff4675efcedd6ff65f7f77f5ffffff7f5755ffffff6f467f6ff655ef46556f4655ff4655fff65",
  "5ff0f0fffff45ffcf8dff8f01ff1f61ffafabff2f23ff5f11ff1f11ff2f63ff0f01ff0f31ff0f85ff6ff7f",
  "f3f11ffffffff3f33ffffffff0f3fffff01ffff01ff0f11ffffffff2f012f22ff3ff3332f66272fa6233f3",
  "373afaaab2ff6232f62232f32236f23632f2223ff2233ffffffeffeeg13/3f3333ffffff2f223fffffffaf",
  "22232f2f33fff2332f2f236f4f4f6fff67ffffff6fcf47ffffffefefef6fff476f4f476f5ff7efcfcf6f4f",
  "f7ff4f777f5fd77f7f577f7ff7ffffff7f5f57ffffff6f4fffffff47ef4f476f4f57ff4f5fefefcf2ff22f",
  "6ff6452ff6f5ffffff2ff261ffffff2ff6012ff201fffffffff3412ff201fff2312ff28f2ff2033ff711ff",
  "ffff3fff11ffffff2ff23ffff201aff2012ff233fff2112ff2012fffffffff012f4f052f8f012f3f63ffff",
  "ff2f0f0f2f4f01ffffff6f0f4f2f0f01ff0f312f0f852f2f0f7f7f55ffffff3f1f1fffffff2fff3f7fff11",
  "af0f01af8f99ff0f112f2f232f420f2ff2012f4605ffc6452f5261afeaab6f46452f42012ff2016f43f12f",
  "420fff4231affa8f2f62033f7f11ffffff3f5311ffffff6f467f6ff201af42012f4211ff4f112f620g145/",
  "af8a8f2ff20f2f460d2ff609ff1269efeeef2ff6093f53192f12096f0349ffffffff02392f02fd2f220b3f",
  "3719ffffff3f1319ffffff2f023f6ff209af0f092f0219ff0f192f22096f46cf6ff6c76ff6c7ffffff6f56",
  "e7efeeef6f46c76f46cf6f76e76f47c7ff46c7ffffff6f46c7ffffff7f77f7ffffff7f57d7ffffff6ff6ff",
  "fff6c7eff6c76f46d7ff46d7ffffff2f0a0f2ffa012f4e05ffffff2ffa61afaaab2f0e0f2f4a012f1a01ef",
  "8bc92f0a01ff0a312f0f852f2a033f3f11ffffff3f1b11ffffffaf8abf6ffa01af2a232f0a1fff0f112f2a",
  "016f020ffff20f6f46056fff01ffffffefaaab6f06016f42f16f12016f03416f0201ff02316f02857f3f13",
  "7f7755ffffff7f3333ffffffff223f6ff201ef02016ff233ff4655ff2201effecf6ff6456f46f5ffc6456f",
  "76f7ffffff6f46456f46456f56456f67676f4645ff46756f46c5ffffff7ff755ffffff7f5755ffffff6f66",
  "ff6ff645ef46456f4655ff46556f66452f220fffffff2f66052fa6012f3261afaaabafaf892f62012f320f",
  "6f23412f2201ff22312f22852f22033f3711ffffff7f77f5ffffff2f22ff7ff311af220f2f2233ffff112f",
  "2201ff120f2ff2f12f56052f96012f1261afbaab2fff233f5311af9f896f13412f1201ff9ab92f128fafba",
  "8b3f3711ffffff3f1f1fffffff2f12ff6ff201ffffff2f3f33ff1211ffffff7f775ffff6456f66456fe64f",
  "6f7665efeeefefeecd6ff6456f7645fff7456f6645ff66776f66c56f66477f7755ffffff7f77f7ffffff6f",
  "667f6ff667ff77556f66f5g12/2f020ffff2012f46052f860f3f1371afaaabff06012f42016f56457f1351",
  "ff02f1ff0f312f028f2f22033f3711ffffff3f1311ffffff2f023f6ff201bf9b99ffffffff131f2f2201ff",
  "220ffff3f9ff660dffa60fff3269ffaaabffae89ffef89ff3319ff2349ffffffffaab9ff228dfff20bg14/",
  "3319ffffffff2f3ffff22bffffffff22fbff2219ff22092f062f2ff6232f66272ff6233ff773afaeafff06",
  "2f2f46236f56676f0f632f0623ffffff2f06a72f26237f7777ffffff3f1733ffffff2f063fffffffbf1733",
  "2f06f3ff8ebb2ff6232f020f2ff2012f46052f8f016f5665afaaab2f06012f42012f12016f03413f131fff",
  "9bb92f02852f2f0f3f3711ffffff3f1311ffffff2f0f3f6ff201ffffff2f0211ff46f5ffffffaf8f8feffe",
  "cdafcefdaf8e89affae9bfbbfbafaeabffffffaf9a89ef8bc9ffffffff8ab9bf9bfdafaafbbfbf99ffffff",
  "bfbbbbffffffaf8abfeffa89af8a89af8a99ff8f99affa89g144/2f02ff2ff2892f468d2f86892f12e9afa",
  "aab2f06892f42892f12896ff3c92f0289ffffff2f2faf2f228b7f77ddffffff3f1399ffffff2f02ff6ff6c",
  "dff2fab2f22bbff0f992f228f2f0acf2ffac12f6ee72f8ecf2f1ae1afaaeb2f0ec1afcac92f1ac16f2be3f",
  "fffffff0af12f0fc5afaacb3f3fd1ffffff3f1bd1ffffff6f4eff6ffac1affac13f1bd1ff4ed52f2ac16f4",
  "f4f6fff456f4ff56fcf456f5f65efefef6f4f456f4f456f5f456f4f45ffffffff4f7fefcfcd6f6f477f7f5",
  "fffffff7f5f55ffffff6f4f7f6fff45efffcd6f4f55ff4f556f6f45g144/2f024fffffff2f46452fa6632f",
  "126fafaaeb2f26632f42412f12f1ffffff2f0241ff4f75ff02c56f66473f3751ffffff3f1351ffffff2f02",
  "7f6ff241af02412f02f1ff025f2f2241"]

/-- Packed bitset 2 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask2 : Nat := sunMask% [
  "fffbg26/bffbfbg11/7bffbg17/bfffffff7bffbf7g24/bffbfffffbfbbffbg11/bg23/7efffffffbfff6f",
  "bfebfbg16/efffef6g10/7fffff7g23/77fffffffbff3fffffbabbff33fffefffffffffbfefffbff33g24/",
  "7g21/bfffff373fffbfffffbbfffffffbff3bg34/bbfbff333ffff7ffffff7fffbfbfff77g52/77g23/7g1",
  "6/77g10/77g10/7f7ffff7ffff7g10/bf2g11/efffffffffbg13/7g17/6fffbfefffbf3g41/3fffffeg11/",
  "7fffffffffbfffbfbfffffffffeg11/bfff73afafabffff77efff77ffffefffffffefeg15/eg29/afffbff",
  "fffffafffbbffff7ffffff3afaffbefffeg13/eg11/eg11/efff77efffffefffefeg10/7fffff7ffff77g4",
  "0/efeg11/eg149/ag19/bfffafbfebg12/efffefffffffefbf6fffffffffbff3fffff7afff2g17/7ffffff",
  "fbg15/73g30/eg11/effff3eg11/eg11/eff3f7ffffffffe3f3efffffeff3f3g24/eff7ffefffffffe3f3e",
  "g11/eff3g146/afabffffffffeg13/bffbefefeg13/affbffffbbebffffffffebbfffffffbffbbbg15/bfb",
  "ffffffaffbbffffbebafefefffefffffffffbfbbg14/efffefffffffefffffefefeg13/efffefffffffffe",
  "fffffffffeg51/efffeg174/7eg34/baffff373fffbafffff33fffff7ffff3bg15/77g10/73ffffbfbfff3",
  "23ffff7ffffff7fff3fbg146/efeg10/7efffbffbffffefffbfebg10/efffffeffff7e7ffffffffafbg10/",
  "7ag16/7g11/7ffffffbbffe7ffffeffffffff3ffbfffffffeg11/efeffff7ffffe7g11/7ffffffefffefff",
  "fff7efffefffffffefffffefffeg25/efffffefffefffffffeg10/7g10/7g23/77ffeg13/77g10/7ffffff",
  "fffeg13/77g41/7ffeg19/eg13/bg15/bbg16/eg10/bfffffffbffffffbffbbg16/bbg19/bfffbbfffffff",
  "ffbffbffffbffabg22/bffbffabfbg20/abfbffffffffefffffeffffffffbg33/bg16/abfbffabffafff2f",
  "ffffffefffefafffffbfffffafffefffff7fefff7g11/6fffffeg13/afff6g17/7fffffffafffbfffffffb",
  "fffbfeg11/eg17/efffefbfbfffefff7fafafffffffffefff6fbfffbfefff6fffffbfffbfbg41/3fefffeg",
  "15/eg11/efefffffffefffffeg29/efffeg15/efffffffffeg29/eg11/efefefefffffffefffeg149/efef",
  "ffffffffefffefefffffefffeg13/efffefefffefffffffefefefffffffefefffffffeg43/eg13/efffafa",
  "fffffffffefffeg29/efffffffefbbe7ffffffffabf3efeff7affbeg16/bfbffffffefffffeffbg16/eff7",
  "efbbfbg12/eg11/efffefefffffffff7fffff7fefffefefff6g11/7fefffffefffeg17/7fffffffeg181/a",
  "g13/effffff7bfbfffbfaffbg10/eg21/eff7ffeff7ffffe7g16/7bffffffbg11/bfef63ffeg11/affb"]

/-- Packed bitset 3 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask3 : Nat := sunMask% [
  "g30/bffffbg41/7fffff7g35/bbg38/7ffffffffbfffffffebfbg20/eg12/7fffff7g43/bbff3ffffeg72/",
  "3fbfffbg14/bffbg43/bg21/7g53/7g41/7g23/7f7g194/efffffffffeg17/eg17/eg41/eg16/7ffffffeg",
  "17/eg29/efffffefffffeg16/7fffff7g42/eg185/eg17/eg34/7g47/7g30/eg11/effffbg12/eg11/eff3",
  "f7ffffffffe3fbefffffeffbg32/efffffffe7fbg15/7g146/efefffffffffeg16/bffeg15/ag29/bffbg1",
  "9/bg18/bfffffffefffffffffbffbg14/eg19/eg15/eg79/eg174/7g35/bfffff7f3fffbg13/7fffffbg15",
  "/7g19/bfffbfbg15/3fbg146/eg29/bffbg21/7f7ffffffffag50/bffe7ffffeffffffffbg24/eg29/eg10",
  "/7eg11/efffffeg47/eg10/7g38/eg92/7g89/bg48/bffffbfffffffffbffbffffbg26/bfffffbbfbg20/a",
  "bfbffffffffefffffeffffffffbg50/abfbffbbffeg11/efffffag23/eg35/ag89/efffffbfafffffffffe",
  "fffffbfffffeg13/bg45/eg31/eg15/eg49/efffffffffeg41/efffffefffffffeg153/efefffffffffeff",
  "fffefffffeg23/eg11/eg11/eg53/eg17/efefffffffffeg41/efbbg10/efffefefffaffbg32/eg25/bbg3",
  "14/bfbfffbfbg50/7g36/bffffbg14/bfff"]

/-- Packed bitset 4 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask4 : Nat := sunMask% [
  "g30/bffffbg41/7bffbg35/bfbbffbg35/7efffffffbfffffffeffbg20/eg12/7fffff7g41/babbff3ffff",
  "efffffffffbg63/73g18/bff3bg35/bfbff733g11/7g64/7g23/7g17/7g24/7g76/6fffffeg53/eg57/efe",
  "fffffffefff7g13/eg17/eg41/eg16/7g318/afffebg12/efffefffffffffbf6fffffffffbff3ffffffaff",
  "f2g42/bg47/bg12/eg11/eg13/eff3efffffeff3f3g38/e3f3g15/7g175/bffefeg16/bffffffebfffffff",
  "fefffffffffbffbbg18/bg16/ebafefffffeg12/bg18/eg31/eg79/eg174/7eg34/bbfffff73g11/3fffff",
  "7ffff3bg33/bfbg21/3fbg176/bffbg32/eg30/7g19/bffe7ffffeffffffffbg22/efefffffffffeg19/eg",
  "10/7efffeg13/efffeg35/efffffffeg10/7g168/bg15/bbg35/bffffffbffbbg41/bbfffffffffbffbfff",
  "fbg33/bg22/eg11/efffffeg59/ebfffffbg20/eg15/efffffffefff7g11/7fffffeg13/afffeg17/7g25/",
  "eg33/efffffffefffffffefffffffffefff6fffffffefff6g59/eg43/eg49/efffffffffeg41/efefffeg1",
  "77/efefffffefffeg19/eg11/efffefffffffefffffffffeg115/efbg11/efffefefffaffbg32/effbg22/",
  "bbg26/efffeg17/7fffffffefff7g19/efffeg17/7g211/bfbfffbfbg38/7g11/7g16/7bg18/bffffbg14/",
  "bffb"]

/-- Packed bitset 5 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask5 : Nat := sunMask% [
  "g33/bfbg41/7g39/bfbg15/bg23/7efffffffbfff6fbfeffbg20/ef6g10/7fffff7g24/7g16/babbff3fff",
  "fefffffffffbfeg54/bffffff7bg18/bffbbg34/bbfffff3bg76/7g23/7g17/7g24/7g34/eg41/6fffffef",
  "ffbg49/eg21/bg15/eg11/bfff73afffabfffff7g18/eg17/eg41/afffbbg11/7affffbg316/ebg26/bfeg",
  "18/7g22/7g24/bg30/eg16/bg24/eg13/effbefffffeffbfbg38/effbeg11/effbg302/efffeg13/efefeg",
  "13/eg13/efffffffffeg51/efffeg175/eg34/bfffffffbg22/bbg33/bfbffffabg15/bfbg160/effffffb",
  "ffffffffbfebg22/e7ffffffffeg13/bg16/7g18/bbffe7ffffeffffffffbg22/eg11/e7g29/7ffffeg53/",
  "eg18/7g168/bg52/bffffffbffbg43/bfffffffffbffbffffbg26/bfffffbbg22/ag11/efffffeg42/bg17",
  "/bffffabg14/efffefeg15/eg23/6fffffeg13/afff7g37/bfffbfeg11/eg17/efffefffffffefff7feg23",
  "/efff6g59/eg43/eg49/efffffffffeg41/efffefeg11/eg161/efffffefffffefffeg19/eg11/efefefff",
  "ffffeg67/eg15/eg41/efbff7ffffffffefffefeff7affbg17/bfbg35/7efbbfbg12/eg11/efffefeg23/e",
  "fff6g19/eg21/7g211/bfbfffffaffbg32/efffffeff7fffff7g16/7bg18/bfef63g14/affb"]

/-- Packed bitset 6 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask6 : Nat := sunMask% [
  "g30/bffffbg11/7bg28/7fffff7g35/bg48/bfffffbffbfbg33/7fffff7g43/bbff3ffffefffffffffbfeg",
  "54/bfffffffbfffbfffffbffffffffbffbg43/bg17/bg300/eg11/bffff3affffbffffffeffff7g12/eg17",
  "/eg41/eg16/3ag317/eg17/eg11/eg22/7g47/7g30/eg11/effff3g12/eg11/effff7ffffffffe3fbeffff",
  "feffbg40/eff3eg11/eff3g146/bfabffffffffeg13/bffbefeg15/ag29/bffbfbg15/bfbg18/afefffffe",
  "fffffffffbfbbg14/eg17/efeg15/eg13/eg65/eg218/bfffbg19/bg35/bfffffbg15/bfbg146/eg17/bg1",
  "1/bffbg23/7ffffffffeg30/7g19/bffe7ffffeffffffff3g29/7fffff7g29/7g77/7g38/eg14/7g167/bg",
  "53/bfffffffffbffbffffbfffbg22/bfffffabg22/ag11/efffffeg65/abffbg11/efffffeg11/bg11/eg7",
  "7/bfffffeg11/eg29/efffffafafffffffffefffffbfffffeg13/bg77/eg65/eg221/efffffffffefffffe",
  "fffffeg17/eg17/efefffffffffefeg65/efffbg11/eg41/effff7fffffffffbffeffff7affbg56/effbg1",
  "4/eg11/efffffeg23/eg17/efffffeg211/bg21/bfbfffffbg50/7g36/bffff3g14/bffb"]

/-- Packed bitset 7 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask7 : Nat := sunMask% [
  "fffffffffbf3g11/bfffffffffbfbg36/7ffff73ffbg35/bfbg33/3fbfff76fffefffffffffbfefbbg18/7",
  "f2f6fffffffff67ff7f77ff3f232bg16/7g16/babff77ffffefffff6f7fffag14/bffffffbfffbg13/7fff",
  "f7g16/77g12/7fffff3ff3b3g33/bbffff777g10/77g26/eg27/7f7f7f6fef7fffffffff6ff7efefff6fff",
  "7g39/eff7ffefffff6f77g38/afbfff7g11/7f3fffff6fffffffff2g49/eg21/af3g11/b7ffff77g12/bff",
  "fbbfffff7ffffff7f7f7g43/bfffbbg34/377fbffbg298/efffff67ffffbfffffeg27/3f6fffffffff3ff3",
  "ffffffff3f2g17/7g17/bbffffeg28/3f3ffffffffefffffffffeg17/3ff3ff6f7ff3ffefffffeff3effff",
  "f2f63f3g12/3ffbf3g18/ef67f7eg11/6ff7g155/bg20/efefeg13/affbffffffebffffffffeffbg24/bff",
  "bfbg16/abefefefffeg25/efffffefffffffeg23/eg13/efefffffffeg51/efffeg26/7g12/eg11/7g17/e",
  "g13/7fffffffffef7ff7g30/eg11/efffffff7ff7g21/7ffffffbbfffffffffbbbg12/7f733f7fff73ffff",
  "ffff7ff37f77f77f7f3bg33/bbbg21/77g161/effffffbffffffffafebg14/33bfff6febffffffffag11/e",
  "fag16/7f7g15/bbbff67ffffeffffffffbffe7g17/76fefffefefffefffffef7g11/efffff6fff67efffeg",
  "13/efffeg35/efffffffefffffff7f77g159/bfbffffffbfefbfffffffffafbbg20/bffbffefffffaffbff",
  "ffffbfabfbg34/eg15/bbbffffbbbg32/ebg16/77ffff6g11/efffffeffffff3g35/bg10/efffff6bffffe",
  "3g11/7fbffffffeffffbffffffefefefff77ffffffffefffff6f6f6bffefefffffffffefffaf676bg12/bf",
  "f77g25/efefffffffbb6ff7bbfffffffff7e7ffff67ffffefefffefefffeg19/6fff6g15/7ff7g40/effff",
  "fffefffffff7ff7g16/efffffffefefffffffeg19/eg19/efffffffffefeg39/efefefefefffffffffeg15",
  "9/efffffefefffefefffefefeg15/eg11/efffefffffffefffffefefeg31/efffeg21/eg14/bfffff7ffeg",
  "15/7f7fffffffff3f3bff6f3ff7ffffffffeff36f6ff7afabg14/7ffbf3g12/effbffeg13/6ff76ffbfbg2",
  "0/efffefffefefefff7f7fffffffff6f7f7f6f7f7fffffffff6fffefefffefefeg17/7g13/eg25/eg179/e",
  "g15/3f7g17/6fffff6fff7f6g15/3fff7bg20/efeg13/7feffb"]

/-- Packed bitset 8 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask8 : Nat := sunMask% [
  "g35/bg41/7bffbg35/bfbg226/77g18/bff3f3g34/bffff77g11/77g64/7g23/7g53/77g44/7g13/7fffff",
  "6fffffffff3g49/eg21/bg452/7g10/eg27/3f6fffffffff3ff3g10/2g17/7g23/eg70/3ffeffff3ffffff",
  "ffeff3efffffeff3f3g17/7g20/67g17/7g178/efeg16/bffffffebffffffffeg30/bfbg16/ebefefefffe",
  "g31/efffffffeg23/eg23/eg51/efffeg83/7g14/7g50/7ff7g57/37fffff73g11/3fff7f7ffff7bg33/bf",
  "bg21/77g177/affbg14/b3ffff6g11/ag30/7g17/bfbff67g13/bfff7g18/efefffffffffeg19/eg10/7ef",
  "ffeg13/efffeg35/efffffffefffffff7ff7g184/bbg35/bffffffbffbg53/bbffffbbbg33/bg101/bffff",
  "fbg20/eg15/efff7g17/6fffffffefffffffffefffafffeg16/7g26/efefffffffbffff7g18/efffffffeg",
  "93/eg15/7g27/eg29/eg19/efffffffffeg41/efefffefeg175/efefffffefffefffeg15/eg11/efffefff",
  "ffffefffffffffeg111/bfffef7g15/ef6fffag35/eg19/6g33/efffefffffffff7g13/7fef7f7ffffffff",
  "f7fffffffffefffeg273/7fffff7g25/7g43/"]

/-- Packed bitset 9 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask9 : Nat := sunMask% [
  "g72/7ffff77g220/bffffffbfffbg13/7ffff7g16/77g12/7ffffffffbf3g34/bfffff77g10/77g60/7fff",
  "7fffffffff7ff7ffffff7fff7g42/7g10/77g44/7g29/3g524/7ffffbg33/3f7fffffffff3ff3ffffffff7",
  "f7g70/7g38/3ff3ff7f7ff3ffffffffeff3ffffff7f67f7g12/3g23/efeff7eg11/7g158/bg41/bfffffff",
  "bg36/bg22/bg34/eg13/eg23/eg15/eg59/efffeg26/7g24/7g31/7g11/7ff7g53/7g29/bg27/3ff7ffff3",
  "ffffffff7ff3ff7ff77f7g36/bfbg21/7g202/7ffbffffffffag11/eg18/7g17/bfbffe7g13/bfff7g20/e",
  "fffefefffefffffff7g11/efffff7ffff7efffeg13/efffeg35/eg17/77g362/efffffeg53/efffffebfff",
  "ffbg11/7ffffffffeffffbg15/7g14/7f7f7bffffefffffffffefffbffffbg12/bff77g25/efefffffffbb",
  "7ff7fbg17/7ffffefefffeg89/eg35/efffffffeg29/eg29/eg41/efffffeg179/efffffeg23/eg11/eg19",
  "/eg235/efffffffff7g13/7fff7f7g23/eg253/3g19/7fffff7g21/3fff7g37/7fffff"]

/-- Packed bitset 10 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask10 : Nat := sunMask% [
  "g72/7fffff7g220/bffffffbfffbg35/77g12/7g45/bfffff77g10/77g56/7f7f6fef7fffffffff6ff7fff",
  "fff7fff7g39/eff7ffefffffef77g44/7g29/3g71/eg451/77g38/7f7fffffffff7ff7ffffffff7f7g17/7",
  "g52/3g10/eg30/3ff7f7g11/eff3ffffff7f63f3g12/7g25/eff7g12/7g303/efffffeg107/eg30/7g12/e",
  "g11/7g17/eg13/7fffffffffef7ff7g30/eg11/efffffff7ff7g29/bg27/bfffffffbg11/bg11/bg33/bfb",
  "g191/bg26/33ffff6ffbffffffffag11/eg36/bfbffe7g13/bffe7g18/6fefffefffffeg19/efffff6fff6",
  "7eg17/efffeg35/eg15/7f77g159/bfbg56/affbffffffbfaffbg34/eg15/bbbffffbbbg68/efffffeg53/",
  "efffff6bffffe3g11/7ffffffffeffffbg14/77g14/ef6f7bg18/bf676bg12/bff7g26/efffffffffbbfff",
  "7bbg16/6fffffefefffeg89/efffffffefffffff7g19/efffffffefffffffffeg19/eg29/eg41/efffefeg",
  "11/eg159/efffffefefffefefffeg19/eg11/eg11/efffffefefeg57/eg171/efffeg23/7fefff7g13/eff",
  "fffefffeg255/7g17/6fffff7g21/3fff7g37/7fefff"]

/-- Packed bitset 11 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask11 : Nat := sunMask% [
  "g33/bfbg41/7bg38/bfbg39/76g13/bfefbbg20/af6g10/7ffff77g24/7g16/babff77ffffeg11/ag21/bg",
  "39/7g22/bbg34/bbffff77g77/7g23/7g42/7ffffffff7g47/7g13/bfffff6fffffffff3g49/eg21/bg19/",
  "77g23/7g95/7g350/bf6fffffffff7ff7g28/7g17/bbffffeg49/eg20/bffeg13/effbffffffeffbfbg38/",
  "efffeg11/eg309/eg31/eg13/efffffffffeg51/eg87/7g14/7g50/7ff7g39/bbbg15/bbffffffbg11/bg1",
  "0/bbg33/bfbg184/effffffbffffffffafebg15/3bfffffefffffffffeg13/bg16/7g17/bbbff67ffffeff",
  "ffffffbffe7g18/eg11/eg29/e7ffffeg53/eg15/7ff7g168/bg13/afbbg26/efffffaffbffffffbffbg52",
  "/bbfffffbfbg32/ebg22/eg11/efffffeg59/7bffffe3g20/eg11/efffefff7g17/ef6fffefeg13/afff7g",
  "17/7g25/efefffffffffeg21/6fffffffefffffeg23/efff6g15/7g43/eg15/7g27/eg29/eg19/efffffff",
  "ffeg41/efefefefefffffffffeg165/efefffffefffefefeg15/eg11/efffefffffffeg67/eg20/7g20/7g",
  "15/efbff7ffffffffeff7ef6ff7ag22/bg12/eg19/6ffffffffbg24/efffefeg17/efffffefff7ffffffff",
  "f7fffefffffeg21/7g13/eg205/eg35/6fffff6g25/7bg20/efeg15/effb"]

/-- Packed bitset 12 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask12 : Nat := sunMask% [
  "ffffff7ffeg11/eg11/efffffeg14/7fffff7ffffffffeff7fffff7g56/eg17/2ffffe66f3fa62f7fff6fb",
  "fffbg16/eef7feg11/263f7f76ff3f3fffff3fbfffffffff7f7g13/7ff32fff66ffff6fffff23bfbfaeeff",
  "fffffbfffffbfff3f3fff3f7g29/7g15/bf7fffff3fffbg35/3fffff7g11/7fbfffbfffffff7g21/7fffff",
  "ffffeg11/7f7f6fefffefeeffff6effffffff7ffe7fff7g27/6ffe7fefeeffef6f7fff6e7g23/afffaf2g1",
  "1/afff6g13/3fffafffff7f6fff3f3g15/3fbg29/2fffff6fff7f7fffffffffefffffffff3fffffbfff3ff",
  "fffff7fff7fbfffbf7g15/7fffffff7fff7g31/3fff3g23/7fffff7fffff7f3fffbg301/afef2f7fbf3f6f",
  "7f7g25/6fafff6fff7fff6f7fef6fff2f2f3fff7fffffffff3f3f7g13/7fff3fefefeg13/2faf2g10/bfff",
  "feeffffeeg11/eg17/bg16/eeg10/eag35/affffeeffffeg318/6efffffffff7fffffffefff6g11/7effff",
  "efffff67efffffffffe6g22/77g18/effffeefff7fffff66g14/effeffafffafffffff6fffefafaag20/ef",
  "afffff6effff2ebf6f6fffaf2fffff3fbfffffff7fbbbg13/6ffaafefeeefefffffff6fbg16/bffffffbg1",
  "6/bbg15/bbbfffbg13/bfffffffffbfbg34/bg182/bfe76fbffeffffffefffabefffefffffffffbf333f7f",
  "efff7f666fffe67f7ff6ff3f2fbfffffbfffffff7ff7g14/7ffb3fff666fff6f7fffff7f7fe67fffffff7f",
  "faffaffe3f2fbebfff7fffbfbag14/afbfbf6fbfff6f7f7fffbfbf6f7effaffbbfff3fbg25/effe7ffffff",
  "fef7f7fff3a3g160/2ffbff73f3fb63f7f7f7ffffebfff76g10/7f6f7fbfffff76ffff3f3ffffeffbf32ff",
  "ffffbfffffff7f7g15/7ff22g15/333f3fb33g15/ee6fffeeg10/aaafffeg11/bfbfffag11/eeffffeeg22",
  "/333g16/2ag15/333fffa22g10/effffffffeffeffffff7fbfbfffff6effffffffeffeefefefffff6f6g10",
  "/effaf2e7fff7fffffffffbf3fbg21/7f7fef6fffffbebfeffeafffffff6fffffefef6f6fef6f6fff6feff",
  "fef7f6g15/6fffff7f7g11/7g43/6fffffffefffffff6g15/effeffffffffefffffffffefffffffffeefff",
  "fffffeffeg16/eeffffffffefeeg32/effeefefeeefefefffffffffeffeeg151/effeffafeeaf6fe7efef7",
  "fefefeeef7fefffffffffeff6efffffff6f66efffffff6f7fff2f2fbg13/3f3fbg13/6fffefffffffff7ff",
  "fff2fbf2fa2bfffffff2ffeffaffeef7feeef7f7fffafafff7f6fffffffffaf3aef6fag11/aeff6f6fffaf",
  "fag17/bg34/6effffaaeg13/efffff7fff6fff7f6fefeg15/ef7f6f6g13/6fffefefff6fef7fff7g11/7f7",
  "g13/efff7fffffefffff7fff7f7fffeg161/eeffffffff7f7f6fffebffffeeg10/76g16/6f7fff6fff7f66",
  "7fff77ffffffff7f7b7g13/7ff26fff7e6fffffffff6fff7feb6f"]

/-- Packed bitset 13 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask13 : Nat := sunMask% [
  "g159/76g11/6fbfffbg21/eg12/7ffff77g12/bg11/7g16/32fff67ffff6fffffffffbfeg21/bg59/bfffb",
  "g35/3fffff7g73/efeg25/7fff7g27/efff7fefefffffff7g29/ag21/7g25/efff3g17/3g31/6g21/eg19/",
  "3g13/bfffbg65/3g357/7g29/bg11/7g17/7g13/7g17/3g76/bg16/eg12/bg40/eg324/7efffffffff7g35",
  "/eg12/7g23/7g24/efff7g43/eg39/7g17/7g31/eg41/bg16/bbg16/bg30/bg34/bg185/7eg11/efffafeg",
  "16/7g16/eg30/7g17/bffff67ffff6g11/e7g28/7g47/7g11/7g41/7g177/bfbg35/bg11/bfffffffffbff",
  "bg53/bffbfbbg34/ebg22/eg11/efffffeg42/bg17/bffffebg20/efffffffff7fbfffffff7fffffffffef",
  "ffffffefffffefeg13/afff7fff7g35/7f7fefefffffffffeg21/6fefffffefff7feg23/eg19/7g43/6g43",
  "/eg29/eg19/efffffffffeg41/efefefefefffffffffeg165/efeff7ffef7fefffeg15/eff7ffffffffefe",
  "fefffffffeg41/efffefffffffff7g11/eg29/7g24/bffefbg11/afffef6fffaffbg17/bg40/bbg28/7f6f",
  "efeg15/efffffeg13/6fffefefffefffffff7g13/7g13/efff7g197/7fffebg34/6fffff6fffffff7g34/b",
  "ffff7f6g19/"]

/-- Packed bitset 14 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask14 : Nat := sunMask% [
  "ffffff7g71/7g74/bffffff6fffefafffffffbfffbg19/7feg11/6fffffffff3f3fffffffbg25/7ffb2fff",
  "ffffffeg11/afffffffffbg11/bfffbg31/7g63/3fffff7g17/bg39/eg11/7f7f6feg11/6fffffffff7fff",
  "7fff7g27/6fff7fefefffffeg53/6g29/3g17/3g53/efffffffff7fffffffff3g17/bf7g15/7g43/3fff3g",
  "37/7g309/7g51/7g11/7f7fff7g13/7g17/7g34/bg10/eg30/bg16/eg11/ebg40/eg359/7g73/eg25/eg17",
  "/eg29/eg13/7fffffffffef7fffff7g27/6g11/eg50/bg17/bg65/bg186/eg15/efeg15/3bffffeg11/eg1",
  "1/afbfffffbg28/bbfffefefffeg11/efffffffff7fffffffff7feg29/efffff6fffffeg17/efffffff7g2",
  "7/efff7fffffffeg170/bffffff3g17/bg15/7f7f7fbg11/3fffffffffbf3bffffffbfffffff7g17/7fff6",
  "g19/7ffb3g33/efffffeg29/efffffeg65/ebg20/eg13/bfffff6fffffffffefffefefeg21/af2f7fff7ff",
  "fffffffbfffbg25/eg11/efffbfffffff6fffffffff6fffffefefffefefffff7f7g35/7g43/6g31/eg11/e",
  "fffffffffefffffffffefffffffffeg19/efffffffffefeg39/efefefefefffffffffeg155/eg11/efefef",
  "efffefefeg15/efffefffffffeg17/afafbg13/bfffbg13/efffeg21/abg168/efffffefefeg19/6feg13/",
  "efffffefffefeg33/efff7g21/eg179/eg17/7g17/6fffff6g21/7ffb7g16/bffffff6g13/7feb7f"]

/-- Packed bitset 15 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask15 : Nat := sunMask% [
  "ffffff7ffeg11/eg11/efffffeg29/effffffff7g74/bffffff7f3g11/bfffbg19/7g23/3fffffffffbg25",
  "/7ffb3g31/bg11/3fffff7g29/7g23/3g39/3fffff7g17/bfffffff7g21/7fffffffffeg13/7f6feg21/7g",
  "35/7fff7fefefffffff7g51/eg101/efffffffff7fffffffffbfffffff7fffffffffbg17/7fffffff7fff7",
  "g31/3fff3g37/7g311/7fffff6fff7g25/efffff6fff7g31/7fff7g13/7fff7feg32/bg11/eg11/eg17/bg",
  "16/eg12/bg35/affffeeffffeg337/efffeg12/effffefffffefeg10/eg42/effffeeg28/eg14/7g38/eff",
  "ffbeffffffffbg19/bbg14/7ffafffffeg29/bg23/bg16/bbffffbg60/bg186/7g11/eg23/7g11/7fffeef",
  "ffffeg46/ee6fffef7fffffffffee7g17/3fag11/bffag14/afffbfffffffefff7g13/affbbfffffbg25/e",
  "ffe7fffffffefff7g166/affffff7f7ffeff7fff7ffffeg18/7f7ffffffffeg11/effbffbg32/7ffa6g19/",
  "7fff7g17/7ffffeg10/efefffeg29/eeffffeeg23/b7g16/aeg21/ef6g19/effeffffff7fffffffffeefff",
  "fffffeffeffefefffffefeg10/effefff7g15/bfbg25/eg14/eafffffff7fffffffff7f7fffffffff7ffff",
  "fff7g17/7g63/7g31/effeg28/eeffffffffeffeg16/efffffffffeg35/effeefefeeefefeg13/eg163/6f",
  "ffffffffefefeeeg13/eg11/efeeeg13/2fffbg13/3fffbg13/6fffeg21/aabfffffffbg25/bg15/bfbbff",
  "ffbg21/bffbg59/bg30/6g19/efffff6g13/efffffefffeg39/7g21/eg179/efffffeeg28/efffffeg24/b",
  "g17/aeffffe6g19/"]

/-- Packed bitset 16 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask16 : Nat := sunMask% [
  "g160/efbfffffffff6fbfffbg21/eg29/7fbfffffffff7g19/2fff6fffff6g11/eg21/bg59/bfffbg35/3f",
  "ffff7g13/bg43/eg15/efefffeg21/7fff7g27/efff7fefefffefff7g29/ag21/6g23/7fefff3g17/7g41/",
  "7g11/eg15/bfffbg11/7fffffbg29/7g31/bfff3g29/7fffffffbg317/ef7g27/efeg11/6fffef6g11/7g1",
  "1/7f7g17/7fefefeg15/eg71/eg53/efffffeg329/7fffffffeg21/efffff6g35/7g25/eg31/bg17/bfag2",
  "3/afffff6fffff3fffff7fffbg19/bg23/eg337/efffefefffeg23/6fefffeg53/6fefff6g11/eg77/7g11",
  "/7g41/7g171/bfff7fbfffffff7f7g27/bg11/3fffffffffbg39/6g19/bfbg35/afffffeg17/eg11/effff",
  "feg23/3g41/ag21/efffffffff7fffffffff6fffffffffefffffefefffff7f6g13/afff7fff7fffffffffb",
  "f3g27/ef7g31/7g11/7fffffffff7g23/7g11/7g43/7g63/eg29/eg55/efffeg177/efffffef7fefefefff",
  "ffefffffffffeg11/ef6feg49/efffefffffffff7g11/eg15/afffefffffffff7fffffafffffeg15/efag1",
  "1/afffef6fffag61/ag15/eg15/6fefeg21/eg13/6fffefefffefffffff7g11/7f7g13/efff7g197/6fffe",
  "fffffeg35/efffffff7g41/6g19/"]

/-- Packed bitset 17 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask17 : Nat := sunMask% [
  "fffbffffffffbg21/bfbfffbfffffffbffbg17/bbfbfffffbfffffbfffbg28/bg17/bg24/efbfff7fbfff6",
  "fbffbbg21/eg12/33fff73g10/7f3fffffffff7f7g16/32fbf632fff67ffffffffbfeffffffbbg10/73fbf",
  "ff7g28/3g11/33ffffbbfffffffbffbbg34/33fffff3fffff7ffff7fffffbffff777g33/dg17/dfffff577",
  "fffdg13/7fff77g10/dg18/77fffd77ffff77ffff7g10/2f3g11/afffbf6g15/2g23/0f6fff1f3g15/7f7g",
  "29/7fffffffffdg11/2ffffff7ffffffffbff7ffffffffbfff7fbffbag16/7ffffffffbff32ffff3g53/3f",
  "fffff7ffff3ffbg152/bafffffffeg11/bg11/afffag19/effbaffffbbfaffbfffffbbfbfffbg11/bg16/b",
  "afbffbg14/affbg22/bf7fafbfffffffffaf1f3g13/ef9g11/5fffff1g11/7f7fffffffff5f7g17/3fff5f",
  "3g13/af3ffffffbffffffffeg11/effffffffbffffcg15/efffffefcbffffebffeffbffeffbg32/effbfff",
  "fcfffeg11/effbg292/4fefffffffeff7efffffffff5fffefefefeg11/eff7ffefefffff47g10/d7g22/57",
  "g20/efffefff57g18/6fffffffbfffbfffffffbfff6fbfabffff1fafffffffbffbffffffffbf0bbfff1b3f",
  "bf2fffbfffffbf3fbfffffffff9bbg17/2fbf6b2fff6f7g15/8g13/bg16/bbfef8feg10/bffefffffef8ba",
  "fff8fbg11/bg15/bbbg13/effbffefefafeg13/ebg14/efffffffff6g13/efff6fffffffefffffeg15/7g1",
  "7/7g25/efff6g27/6feg15/bfefffffefffbbefffafeg10/7g10/67efffe7g16/3g12/7g17/bffff63ffff",
  "67g10/33ffff7feg11/efffffefff7fffffffeg29/efffffffff7g11/7g11/7g29/7g17/77g11/77ffff7f",
  "fffff6fffefeg27/efffff67ffff67ffffff7fffff7fffffffff7g18/7efff777g21/7f6fffffffbff77fb",
  "fb76fbf3f7g22/7ffffbg11/3f7fbf3fffbffbffff7f7fffffffff77g23/bg11/3ffbfbfffffabg16/bfff",
  "ff3fffffabffffag17/ag11/afffffag23/3bg17/bg17/bffff2bffbf6f2fffffffafff2fefff7fbfffffb",
  "fffafff6f2g15/efffaf2f6g13/afff7fff7f7fffffffff3g21/bf7f3fefefffffffffeg17/afff2faf9f7",
  "fefdf7fafffffaf8fafffffffbfffffef8fffbfdfbfff9fbfbf1g23/1g19/2g11/7g15/cfefffffffbffff",
  "fbfffefffffffbfbbffbfafag10/bg16/8fffbf9bffffffffbfbfbfffffffffbbg17/bffbfffafffcfffff",
  "ffffbffbg148/dfffffffffefffffefdfefefdfefffffffefcfefffffffefffffefffffefcfefffffffefe",
  "g23/dg15/efffefffffeg15/efffbf2fffffffffafffefffffefff3g11/8feg10/bffefbg11/0bffaf2fff",
  "affbg16/3g41/abg14/efffffffdfffef5fefefeg21/eg13/6f7fefcfffefffffff7f7fffffffff5f7g17/",
  "7g171/93ffffffffbfffffbfb76fbfbf6fffabffbfaf7g19/bff37fffffffffafffffff7fffb77ffffffff",
  "f9g18/bffffcf6ffff7ffffffffbfabff"]

/-- Packed bitset 18 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask18 : Nat := sunMask% [
  "g72/bfffffbg89/bfffffbg89/bfffffffefffffffffbfeg81/bg211/ag59/ag77/ag27/bfffffbg107/bg",
  "347/eg83/eg29/eg29/eg13/efffefffffeg43/efffeg11/eg469/eg29/eg11/eg53/eg17/bg59/bg227/e",
  "g29/bg35/eg53/efffffeg191/eg135/bg47/bfffffbg59/bg61/ag11/efffffeg65/ag15/efffffeg41/e",
  "g65/eg11/eg17/efffffffbfffefffffag23/eg91/eg65/eg231/efffffefffffeg35/efefffffffffefeg",
  "65/efffbg11/eg41/eg17/afffffag77/eg17/efeg21/eg17/efffffeg211/bg15/bfbfffbfbfffffbg105",
  "/bfbfff"]

/-- Packed bitset 19 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask19 : Nat := sunMask% [
  "fffbg44/bffbg17/bffffffffbg38/bg17/bg24/efbfffffbfff6fbffbg35/7ffff77g24/7g16/32fbf63f",
  "fff6fffffffffbfeffffffbg59/bfffffbbfffffffbffbbg34/33fffff3g16/bg148/2g13/efffbg17/7g2",
  "3/afefff3f3g47/7g21/ag27/bfff7fbfffag29/ag65/7fffffffbg313/bfffafbg27/efbg11/7g31/7g17",
  "/7fffff7g31/eg41/eg13/ebffffffffeffbg40/efffeg11/effbg292/6fffffffffeff7efffffffff7fff",
  "efefeg13/eg13/eg36/7g24/efff7g43/efffffffff7g29/7g49/efffffffff7g17/bg30/bbg16/bg10/bb",
  "afffbfbg11/bg16/bbg16/bffffffag165/6g25/efffbbeg16/7g16/eg30/7g17/bffff63ffff6g17/7g23",
  "/7g47/7g53/7g177/bfbfffbfbg29/bg11/bfffffffffbffbg53/bffbfbfffffabg28/abg22/ag11/effff",
  "feg42/bg17/bffffabffbf6fffffffffefff6feg11/bfffffff7g17/efffffafeg13/afff7g37/bf7f3fef",
  "efffffffffeg17/efff6fffbfffefff7feg17/bfffffefffffffffbfffbfbfff7g43/6g27/eg65/eg55/eg",
  "175/efffffefffffefffeg19/eg11/efefefffffffeg41/efffeg21/efffbf2fffffffffefffeg34/bffef",
  "bg11/abffef6fffaffbg58/bbg14/eg13/7fefefeg21/eg15/7fefffffeg21/7g17/7g171/bg23/bf7fffa",
  "g41/efffffff7g39/ef6g15/afff"]

/-- Packed bitset 20 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask20 : Nat := sunMask% [
  "g12/bg21/bfbfffbfffffffbg21/bfbfffffbfffffbfffbg73/bfffffffff7fbfffbg35/3g15/7f3ffffff",
  "fff7f7g17/3fbf7fbfff7fffffffffbg21/bg47/3fffffbfffffffbfffbg35/3fffff3g165/2g13/ag21/2",
  "g23/1fefff5g17/7g41/dg11/ag15/bg15/7fbfffbg25/bfff2g65/7fffffffbg313/bfffeg11/afbfbg13",
  "/ef9g11/5fffff1g11/7f7fffffffff5f7g17/3fff5f3g13/afbg57/eg13/efffffffffeg43/cfffeg11/e",
  "g295/eg23/5fffefffefeg11/efffffefefffff4g11/dg45/efffeg47/efffefffff7g23/4fffff5fffff6",
  "g11/7g11/dg19/efff6feg21/8g31/bfeg17/efffffef8fffffffbg11/bg15/bfbg19/efffafeg29/eg23/",
  "efffeg13/eg15/7g17/7g29/6g27/6g25/efffffeg27/6fefffeg17/7g35/6fffff6g17/7g23/7g47/7g11",
  "/7g11/7g29/7g171/bfffffbfffffffff7g41/7fbfffffbfffffffff7g49/bfffffffag35/ag17/ag11/ef",
  "ffffag23/3g41/ag159/bfffbfffbfffffff7fffffffbfbfffffffffbg11/bfffbfffffbfff3g23/bg19/3",
  "g27/cg33/bfefag27/cfffbf9g23/bg21/bfffafffcfffffffffbg151/dg15/efdfffefdfefffffffefeff",
  "fffffffefffffefffffefcfefffffffefeg43/eg21/efffbg39/eg13/eg17/afffffag77/efffffffdffff",
  "f5fefefeg21/eg13/6f7fffffffefffffff7g11/5f7g17/7g171/9g17/bfffffff6fffafffffag25/7ffff",
  "fffffafffffff7fffbf7fffffffff9g23/cf6g19/"]

/-- Packed bitset 21 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask21 : Nat := sunMask% [
  "g12/bg21/bfbfffbg29/bfbfffffbfffffbfffbg73/bfffffbfff7fbg39/3g17/3g11/7g17/3fbfff3g13/",
  "bg21/bg47/3fffffbfffffffbfffbg35/3fffff3g165/eg13/eg21/eg23/efeg63/dg11/eg15/bg11/bfff",
  "7fbfffbg25/bfff2g65/7fffffffbg173/bg35/efffafffffbfbg15/bg11/bg17/afbg17/ag41/efdg15/e",
  "fdg11/dfffffdg23/df7g17/7fffff7g43/eg13/cg15/eg13/efffffffffeg43/efffeg11/eg319/dg47/d",
  "g93/bfff6fbfafffffdfag21/afbfffdfffbfafffbfffffffbg11/dg29/ef7g169/eg41/eg15/7g17/7g29",
  "/6g27/eg17/bfffffffefffbg29/efefffeg17/bg35/efffffeg315/bg11/bfff7g41/7fbfffffbg59/bff",
  "fffffag53/ag11/efffffag23/bg41/ag159/afffefffbfffffffffefffffafefeg15/ag13/bg27/bg19/2",
  "g27/cfffffffffbg23/bfefag27/cfffbf9fffffffffbfbfbfffffffffbg21/bfffag13/bg151/dfffffff",
  "ffefffffefdfffefdfefffffffefcg15/efffffefefefffffffefeg23/dg19/efffffeg15/efffbg39/eg1",
  "3/eg17/afffffag77/efffffffdfffffdfefefeg37/7g17/7fffffffffdf7g17/7g313/"]

/-- Packed bitset 22 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask22 : Nat := sunMask% [
  "76ff7f666e6ef66e6eeeeeeefffffffeeeeee66efeff6eee6f7e6f6f6f6e666e6eefeeee6f6e6f6f6fefe6",
  "6e6effffffff6efeg12/eefeee67ef6e676f7ef66e6effffff33377f373333f77777bfffbb333f33fbffbb",
  "ffffffff33f33f33bf777f7fffffff333f3373ff3f3f3333333f33777f777f77f73bb333ffffff3f333377",
  "f777333737733333733333222f6faaafeaf77f77aaefaa62af26faffaa622ff6ff3f333f3f2f322f2276ef",
  "f6222f22632f2a2f2f2f222f22272f22afafee3f3f33ffffff226f2266ef66f22f32222f22622f22332f6f",
  "fffffff66f67aaeeaf222f27ffffff222ff3ffeeab3f3f2f222f33ffffff222e636f2e2b2fae2f223ef726",
  "3e23ffaeaf333f3fffffff222e2b66eef72f6e33222e23ffffff2323fffffffff767feffffff23fffafbab",
  "faffffffff23fa3ff3ff232ffa777fff3337fbff23faafbffa2f23fa3733fbafeffeg12/2323fa67e7feff",
  "ffff2323fa6763ff33337f777f77f77777bbffbb333fb3fbfbbf3333f3ff333b3f733fffffff7777f77777",
  "f77f333b3f33333373333f33333f373733f333ffffff333337f7f77f3337ff3bb337773333eaffffaaffab",
  "fffffeaafffaabffaeffffffaafffaffffffafffafaaffaaffffffaaffaaebffaabfffaaaaffbaafffabef",
  "ffaebbffbfffffffbeffaafefffeaaffbaefffeeeaffaag152/6e7ef66e76fffffff66f76fffffff77ffff",
  "feffeff7efff66f76f66e76ff6e76ffeefeff7e76f76e76f66ff6ff6e76g13/66e76feeefefffffff77f77",
  "g12/2262aff6e667eeeeef337f33fefeefaaeafbff62233f733f227f2366e767226f23ffffff2fe22322e2",
  "2326e2232f6627337333ffffffaafaab66ee67226633626223626f23g144/aaabef32222fffffffabeeaa2",
  "62f32faaaaaaabfffff6a322f722f226f22eeeeee226e22732f2affffff22a2f226222f2fae26g12/22222",
  "266e666322632667666ffffff22236ffaafaaf66766aaefaa22af23fbbaaa6f66f6ff32f22f3a3faaafaa6",
  "66766ffffff63222affffff2222222722f26f6666333333ffffff622222fefeee22f63222f222622222233",
  "3ff6676f6f676f6fafeff223ff2fefffe22f2f2ff32f22fffffaabffa6e76f62236ff6f32fa2f32f26676f",
  "62632f2ffb6f63333f3ffffff2232f266f6f62af6f22232f262f2ff3333fffffffff77ff7fbfffb733ff3f",
  "bbbfbbbbbfbff77f73f33ff33bff37777f73337f3f33fff3f33f33333f33773f3ffffff373bf3ffffff377",
  "3f3ffffff33b7f37373f37777f7g145/2336ffff222f66766feeeaaf22f22feeeeef666f6ff6666ff33fff",
  "22f22f77777f2262ff7a22aff2622f2fa22f62322ff26f6f33f33fffffffa2232f6e66ff22632f32262f62",
  "22fa263ffa26223fe766faaeeafe6ef66ffeaaab373f3ff6332af7a2fa27f22e66666a26632efeaafaf6a2",
  "2b37337b66f22ffffffb37333ffffffa66222eee666a26f32aaeabeg150/32677ff2f232f66676ffffff32",
  "2f32faaabaffffffff223a3f3b3f322f3276e676322732fbbabf3f22723222b63622327f6f76g12/362632",
  "76e6f6762632322232722a32ff676ff2f633f66667fffffff3ff33feeeeff262fbff6f23fffaaff3ff33f6",
  "6667ff6667fbeaabffffffffe223f66a23ff7737f3733ffffffff36223f6e767f26ff3f26333f2622363a7",
  "6f7666feffffffabefaaa26f2afaaeaf22e6ffff262aaffeaf262f2af6666e22ff2a63262a2f262a262e2e",
  "37773b2f662eg12/a2f62affffff2226fa2226af62262a6f23ef2f2262ff6666bfeeea6f6f66ffaaee2f22",
  "f2ff6262afbaef6f2f62ff77663f377b7f337bffffff2f62f23f22622f26663f3373ffffff6f66667fee6f",
  "affefa2f22626f2f62a323efb33337f67666aaeefe222f66fbbbbf2222f6ffffff2f322fffffff77777726",
  "662673333f6f2226666ef62622262f26a77777f7ffffff62a22e66e6ee222e762f6226622226a2ff6f22ff",
  "f2f6ff66aaffaa22ff22faffaa22fff2ffff222fff2f26ff2277ff77baffaa63ff2affffff62ff32g10/27",
  "3bff33ffffffaaffaaf6ffe722ff3222ff2262ff2222237fafaaaaf6666faaeeaa6f6f66faaaaa2222f2ff",
  "66662fff2ff22ff266f66622a622e3322a2f23222a2a22f662222f2f263bf733ffffff622f62ffffff2236",
  "33a32226632a6f22236f22222fff6666aaeeaa232f22ffffff2622f2ffaaaa2f32ff226f22f6666f22a622",
  "63223aafaaaa2f22222e2222fff666333337ffffffa2a22666f67633373322222262f232a7a36f66a222fe",
  "efeefeefaa26af23feaaae26a2faffa2a22fb22f26af226fef66eeaeafefaaaa2fa62266a22226ef232fa6",
  "a637b333ffffff26a222eeeefef7f73beeeeee66a36277f37f6f2322f67766eeefaa666f22ffffff6623f2",
  "ffa3227f3b2fe6ff2f66f76666afe26f632a6fa32266a732e723226ff72f773333fffffff7333bffffff66",
  "373366f722662322276b6fe76efef76efeffffff236f2afbefaaffffffff6a2a2f7a2ff36f6affffff636f",
  "3af36a2bffffff236a2aff6f2a2f7e6e337b3bffffff2f6a2a67fe6e336efa236a2af36a2f"]

/-- Packed bitset 23 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask23 : Nat := sunMask% [
  "66ff6f666e6ef66e6eeeeeeefffffffeeeee666efeff6e6e6f7e6f6f6f6e666e6eefeeee6f6e6f6f6f6f66",
  "6e6effffffff6efeg12/eefeee66ee6e666e7ef66e6effffff33337f333333f77777bbffbb333f33fbffbb",
  "ffffffff33f33f333f777f7fffffff333f3373ff3f3f3333333f337777777f77f7333333ffffff3f333377",
  "f777333733333333733333222f6faaafaaf77f77aaefaa222f22faffaa222ff2ff3f332f3f2f222f22666f",
  "f6222f22632f2a2f2f2f222f22262f22afafae3f3f33ffffff222f2266ef66f22f32222f22622f22222f6f",
  "fffffff66e67aaeeaf222f23ffffff222ef3ffaeab2f3f2f222f23ffffff222e236f2e2b2f2e2f222ef326",
  "2e23ffaeaf333f3fffffff222e2366eef72f2e33222e23ffffff2323fffffffff767feffffff23fffafbab",
  "faffffffff23fa3ff3ff232ffa777fff3337fbff23faafaffa2f23fa3733fbafaffeg12/2323fa67e7feff",
  "ffff2323fa6323ff33337f777f77f77777bbffbb333f33fbfbbf3333f3ff33333f333fffffff7777f77777",
  "777f333b3f33333333333f33333f373733f333ffffff33333377f7773337ff333333733333aaffefaaffaa",
  "fffffeaafffaaaffaaffffffaafffaffffffafffafaaffaaffffffaaffaaebffaaafffaaaaffaaaeffaaaf",
  "ffaebbffbfffffffaaffaafeffeeaaffbaeeffeeeaffaag152/6e76f66e76fffffff66f76fffffff77ffff",
  "feffeff7e7ff66f76f66e76ff6e76ffeefeff6e76f66e76f66ff6ff6e76g13/66e76feeefefffffff77f77",
  "g12/22622ff66667eeeeef337f33feeeefaaeafbff62233f733f226f23666667226f23ffffff2f62232262",
  "232662232f6627337333ffffffaafaab66e667226633226223626f23g144/aaabef22222fffffffaaeeaa2",
  "22f22faaaaaaaafffff22222f322f222f22eeeeee222622632f2affffff2222f226222f2f2626g12/22222",
  "266e666222632666666ffffff22236ffaafaaf66666aaeeaa222f22faaaaa6f66f6ff22f22f322faaafaa6",
  "66666ffffff63222affffff2222222622f26f6666333333ffffff222222feeeee22f63222f222622222223",
  "3ff6676f6f676f6fafeff223ff2fefffe22f2f2ff32f22fffffaabffa6676f62236ff6f32fa2f32f26676f",
  "62632f2ff36f63333f3ffffff2232f266f6f622f6f22232f262f2ff3333fffffffff777f7bbfffb333ff3f",
  "bbbfbbbbbfbff77f73f33ff333ff37777f73337f3733fff3f33f33333f33733f3ffffff3333f3ffffff333",
  "3f3ffffff3337f33333f37777f7g145/2236ffff222f66666faeeaaf22f22feeeeef666f6ff6666ff33fff",
  "22f22f77777f2262ff3222aff2222f2f222f62222ff26f6f33f33fffffff22222f6e66ff22632f22222f22",
  "22fa263ffa26222f66666aaeeafe66f66ffeaaab373f3ff6222af722fa26f22e66666a26622ebeaafaf622",
  "2b37333a66f22ffffffb37333ffffffa26222e6e666a26f32aaeaaag150/32237ff2f232f66676ffffff32",
  "2f32faaabaffffffff22323f333f322f32766676322632fbaabf3f22323222323622327f6f76g12/322232",
  "76e676322632322232722232ff676ff2f223f66667fffffff37f33feeeeff262f3ff6f23fffaaff3ff33f6",
  "6667ff6667fbeaabffffffff6223f66223ff7737f3733ffffffff26223f6e667f26ff3f26223f262232227",
  "6f6666feffffffaaeeaa222f2afaaeaf2226ffff262aafbeaf222f2af6666e22ff2a63262a2f262a22262a",
  "37373b2f262eg12/22f62affffff2226fa22262f62262a2f236f2f2262ff6666afeeea6f6f66ffaaea2f22",
  "f2ff2262afbaef2f2f62ff66663f37737f337bffffff2f22f22f22622f26663f3373ffffff6f66666fe66f",
  "affefa2f22626f2f6222236f333337f66666aaeefe222f26fbbbbf2222f6ffffff2f322fffffff77777722",
  "262673333f2f22266666f62622262f26267777f7ffffff22222666e6662226362f222662222622ff6f22ff",
  "f2f6ff66aaffaa22ff22faffaa22fff2ffff222fff2f22ff2277ff77aaffaa63ff2affffff22ff22g10/26",
  "33ff33ffffffaaffaaf6ff6622ff3222ff2262ff2222236fafaaaaf6666faaeeaa6f6f66faaaaa2222f2ff",
  "66662fff2ff22ff266666622262263222a2f2222222222f622222f2f2633f333ffffff222f22ffffff2226",
  "3222222262222f22236f22222fff6666aaeeaa222f22ffffff2222f2ffaaaa2f32ff222f22f6666f222622",
  "63222aafaaaa2f2222262222fff666333333ffffff22222266f66633373322222262f22226a36f26a222fe",
  "efeefeeeaa26af22feaaaa26a2f2ffa2222fb22f26af226fef66aeaeafefaaaa2fa22226a22226af222fa6",
  "2637b333ffffff26a222eeeefef7f733eeeeee66a22277f37f6f2322f66766eeefaa662f22ffffff6623f2",
  "ff23226f332f66ff2f66f766662f226f232a6f23226623226623226ff72f773333ffffff773333ffffff66",
  "273266f322662322236b6f676efef76efeffffff236f2afbeaaaffffffff6a2a2f7a2ff36f2affffff236f",
  "2af36a2affffff236a2af76f2a2f6e2e337b3bffffff2f6a2a67fe6e236efa236a2af36a2f"]

/-- Packed bitset 24 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask24 : Nat := sunMask% [
  "g14/eeg22/eeg11/eff7g13/eeffffffff7f6fffff7g33/7g178/bfffff7bfffbfeg11/7ffff7g12/7fffb",
  "7ffffff6ffff37g16/3g17/bg17/7ffffbb6fffb3g22/7g24/7ffffff7f7f7f7f7f7fffffff7f7ff7fffff",
  "f7fff7fff7ff7g30/7ffff7ffffff7fff77g30/eg23/3ffbff7g11/3f37ffffffffefffffff33g10/eg21/",
  "6fe7ffffffff6ffbff6fe3g442/7fffff7f77g32/7fffff7f7fffffffff7ff7ffffffff7f77ff7ff7g10/7",
  "g51/76fffff7g32/3ff3ff7f7ff3ffffffbf6ff3ffffff7fe6f7fffff7ffffff3fe7ffff7ff7g12/7feef7",
  "bffffbffffff7ffff7g153/3g12/bbg24/7f73ffff7f3bffffff3f7ffb7f7g12/3fbffffff3fff7g29/bb7",
  "fff7g17/efffffefffefefffffeg10/eg11/eg12/efffffffffeeg22/efeg22/eeg10/eefffeeg10/7ef7g",
  "12/eg11/7ffeg23/eff6f7effffffff6f7ff7ff7ff7g14/7ff7g17/7efffffeffff77ffeg16/7ffffffffb",
  "g24/3ff3ff7ffff3ffffffff7ff3ff7fff7f7fffff77f7g14/7ff7g18/bffffbg166/e7ff6767g20/eeg16",
  "/7f3fffffffffaefffff6ffffaf37fffbb7ffffffffafffff3ff7g14/e66fffffffffaa67ffa23ffffffff",
  "f76e7fffeefefefefefffefffffffff77ffffffffeffeffffff77effeefef7effffffffefefefff77f7g14",
  "/7g23/eg168/ef7g36/7f7f7fff7f7ffffeff7f6ff7fffeffff6ff7ff7ff7ffffff7feg29/efff7fff7f7f",
  "fe77g14/6eg22/eg24/effffeeffffeeg28/7g17/efffffefffffebffffe2g10/76ffffffffeffffbg14/e",
  "6ffffffffeffeff7f7f3bffffefffffff7f66ff3f662bff7fbfffffffbff72g25/afeffb7ffeaf7ff6fbff",
  "ffffff7ef7ff7ee7ffffefefffeg19/effeg35/7f7ffffff7ff76g25/eg35/efffffeg11/7ffff7ffffff6",
  "fff7g19/7fffffeg10/7g17/7g12/7fffffefffff7fff67efff77g153/effffeeffafffbfeg13/efffffff",
  "ffafffbfffffffeffeffafafffefffffafafffffbfbfffffffffeg27/bfffbffffbbfffaag154/b3fbffff",
  "ffffefffffffefffffffffe6g10/b27fffff7fffffffffaeffffeeffffee6fffb3fbffffffffbfeg22/eg1",
  "6/affbg158/6eg32/2f7g15/6f6fffff6eg20/3fff6fff7g21/bfffffffef6fffee7f"]

/-- Packed bitset 25 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask25 : Nat := sunMask% [
  "g51/eg16/eeg229/bg10/bg13/7ffff7g17/7g11/77g52/7g11/7g60/7fff7fffffffff7ff7g10/7g42/7g",
  "10/77g74/3g53/eg509/7f7fffffffff7ff7ffffffff7f7g70/6g38/3ff3fffffffbg11/3ffffffffe7f7g",
  "12/3g25/eef7g12/7ffff7g153/bg41/bfffffffbg11/bg24/bg57/eg40/eg12/eg10/eg47/eeg10/eeg18",
  "/7g24/7g31/7g11/7ff7g53/7g29/bg27/3ff7ffff3ffffffff7ff3ffffffff7g263/7g11/eeg10/eg41/e",
  "6g10/effffff7g17/effefffefefffeg19/efffffffff77effefffffeg12/eg214/eg149/eg52/eg59/eff",
  "fffebfffff3g11/6ffffffffeffffbg15/7g14/7f7f7bffffefffffff7ff6fffffffbg12/bff77g25/efff",
  "fffffeaf7ff7fbg11/7fffff7ffffefefffeg133/eg17/7ffff7ffffff6fff7g19/7g53/efffffffff77ff",
  "ff77g153/efffffeffefffbfeg27/bfffffffeffeg16/ag55/bffffbg155/7g18/eg10/7g10/b67fffff7f",
  "ffffffffbeg11/eeg60/bg192/3g19/7g27/3fff7g35/7fffff7f"]

/-- Packed bitset 26 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask26 : Nat := sunMask% [
  "g51/eg16/eg241/bfeg11/7ffff7g17/7ffffff6ffff77g52/7ffffbf7fffb7g47/7g12/7f7f7fffffff7f",
  "7ff7g10/7g37/7ffff7ffffff7fff77g30/eg41/7ff7g16/bbg10/eg21/6fe7ffffffff6ffbff7ff7g442/",
  "7g47/7f7fffffffff7ff7ffffffff7f7g69/76g38/3ff3fffffffbffffffbffff3fffffffff7f7g12/3fe7",
  "fffffff7g12/7feef7bffffbffffff7ffff7g153/3g41/7ffff7ffbffffffff7ffb7g16/bg10/7g30/b7ff",
  "f7g27/efeg28/eg12/eg33/efeg22/eeg11/eg43/7g29/7f7g14/7g20/7ff7g17/7g11/7g29/bg24/bffbf",
  "f7ffff3ffffffff7g11/7g45/bffffbg167/7g44/7g11/eg11/eg17/efffff7g17/efefffffffffeffffff",
  "77fffffffff7g15/efffefffffffff77ffffffffeffeffffff77g22/eg21/7g192/eg197/eg71/bg16/76f",
  "fffffffeffffbg15/7g14/7f7f7bffffefffffff7fffffffffbbg12/bff76g25/afefff7fffff7ff7fbfff",
  "fffff7ef7g10/efefffeg19/effeg44/7fff7g61/eg17/7ffff7ffffff6fff7g19/7g34/7g12/7fffffeff",
  "fff7fff77ffff77g441/7g18/eg22/e7fffff7g41/eg22/eg212/3g17/7f7g27/3fff7g25/bfffffffff7f",
  "ffff7f"]

/-- Packed bitset 27 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask27 : Nat := sunMask% [
  "g39/eg14/7g13/eg11/eg39/7g189/bfeg11/7g17/7fffbfffffff6g63/bfffffbg55/7fff7f7fff7fffff",
  "ff7g15/7g37/7g47/eg29/7g11/7ff7g16/b3g32/6fe7ffffffffeffbff7fe7g492/7g23/7g70/6g38/3ff",
  "3g14/bfeg12/6g14/3feg21/7feeffbg11/7g158/bg12/bg25/7g51/7g29/bg33/efefffffeg22/eg22/eg",
  "23/efeg23/eg10/eefffeeg38/7g101/7g53/7ff3ff7g32/7g258/3fffffffffag11/afbg15/afffffbg17",
  "/eeefffffffffafffffe67g10/6g12/efefffeg19/efffffffff7g23/effff7g209/eg38/7g17/7g29/7g4",
  "1/7ffeg40/eg83/eg12/bffffe2g11/effffffffeg19/eeffffffffeffeffffffbg21/eeag13/bfffag25/",
  "affffffffefffffeg26/eg23/effeg35/7g74/efffffeg11/7g11/6fff7g73/efffffffffefffff7g442/7",
  "g18/efffffffffeeg11/effffff7g15/eg25/eg22/eg16/eg195/3g17/7g29/3fff7g25/bg15/7f"]

/-- Packed bitset 28 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask28 : Nat := sunMask% [
  "g69/effffffff7g227/bfffbg13/7g35/7g57/bfffffbg55/7fff7f7fff7g19/7fff7g53/7g75/bg17/bg3",
  "5/eg17/eg451/7g41/7g23/7g70/6g38/3ff3g16/efffffffff7fe7g14/3ff7g22/eeffbg11/7g303/efff",
  "ffeg34/eg22/eeg47/eeg10/effffeeg11/eg14/eg11/7g26/efffffeffffffffeg47/eg65/7ff3ff7g23/",
  "7ffffffff7g215/76g41/7fffffffffaefffff6ffffaf3ffffbbg33/e66g11/7fffe67g17/efefffefefff",
  "eg19/efffffffff7feg17/efffeg214/eg42/7fffff7ffffeffffeg11/eg15/7g39/7f7fff7g16/eg52/ef",
  "ffffeg53/efffffebffffe2g11/6ffffffffeg20/7ffffffffeffeffffff7g15/e6ffbfe66g13/bff7g26/",
  "affffffffefffff6g18/efffffefefffeg58/7g38/eg35/eg17/7g11/6fff7g19/7fffffeg47/effffffff",
  "f7fefff7g154/efffffeffefffbfeg23/ag11/effeffffffffefffffafag49/bfffffbfffaag155/7g10/e",
  "fffffffeg10/7g11/effffff7fffffffffefffffeeffffeeeffff7g35/eg16/eg195/3g47/3fff7g25/bff",
  "fffffff7fffff7f"]

/-- Packed bitset 29 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask29 : Nat := sunMask% [
  "ffffffff7g30/effffeeff7ffeff7f7g11/eg11/6fffffeeg32/7feg171/afag11/efff6g11/7ffff7ffff",
  "f7ffffff3fbff7fffff76faff77fffffffaffffffff76fffffbfefffffbg17/eff7ffffffffbg27/bfffbg",
  "13/7ffff7ffffbbffbf7fbf3f33ffffff3f3ff37fffffffff3fff3fff7fffffffbfbg19/7ffff7ffffbfff",
  "bfbbg62/3g11/37g10/bfffff33fffff3g29/7g11/bffff77g152/afffbg13/eg23/afffffbfffbbg11/bg",
  "10/bbfffffbbfffffffffag25/bffffbefffffffffbbg152/6eg16/7g17/effffffeffff7ffffffef7ffeg",
  "11/7ef7ff7ef7ffffffffeg23/eeg26/7f66g14/7g14/effffeafb3ff3g14/bf7ff3fffffffff6f7fffff7",
  "bfffff3feffffffff3g12/7feef7bffffbffffff7ffff7g150/3ffbg12/ab7f7g17/ebfb7fff7fbf7ffbff",
  "ffffff7ffb7g13/ebfb3fffffffef2g21/efefffefbbg22/bg11/afffffeg16/bfffffabg10/7g23/3ffff",
  "f3ffffffeg23/eg10/eeg31/7f3g14/7fffff3g12/7ffff7ffbg11/bff3ff7ff77fffffffbfffff3ff3g17",
  "/7g12/7g28/bff7g18/7f7ffffff3ffff37ffff7ff77g10/7bffff77f73ff7g13/bg18/bffffbfffbfbg16",
  "0/37ffffffffefag16/7f7ff7777ffffffff3fbffff7f7ff27g10/afbffffef7fff7ffff2fffff3ff7g14/",
  "efefffffffffaeffff373fffffffaf7233g12/efffeg10/7ffff7f33affb3g15/7g12/bebff73f7bg13/7f",
  "f7g15/667g10/bg160/ef7g12/7g20/eff7fffff7g10/77g16/7fff6ffffffff7g41/7g33/3g10/effff6f",
  "33fffbbfffffbffffefffff7f7g26/7f3g21/e777ffeffbfffbbbg14/eeffffffffefeffbeg14/efffffee",
  "faffebfbfbfbbg20/bfbbffaeefbfffffbfefag25/afefffffbeffffbfbfffffffff7ef7g12/6f7g17/7ff",
  "7effeg11/7f77f77g17/7f77ff7ff7g23/7g19/7ff7fffffffff7ffffffffefffffeg11/7ff7f7ffffff6f",
  "f77fffffff7ff7f7ffffff7ffffffff7fffffff7eff7g13/7g12/7fffffeg14/777g11/7g10/ab6fff2g23",
  "/bfffff3g13/6g16/3g36/afffbfffffef7fff33g297/7g12/efffff6g10/eg11/e7fffff7g27/efefffff",
  "ffffefeg21/eeg10/eeeg31/eg21/6g13/6fffffffefff6fffffffef6g13/7fff6fff7g33/7g53/3g17/7f",
  "6g27/3f7g27/bfffffffefffffffff"]

/-- Packed bitset 30 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask30 : Nat := sunMask% [
  "g51/eg16/eg239/efffeg11/7ffff7g12/7fbff7ffffff6fag11/ag15/bfeg23/eff7g36/bg22/7g14/3f7",
  "bffffff3f3ff3g14/3g11/bg21/7ffff7ffffffffbffbg74/37g16/33fffff3g29/7g11/bg448/7eg41/ef",
  "fff7ffffffeg17/effff7eg35/eg28/76g35/aff3g17/bf7ff3fffffffff7fffffff7bfffff3feffffffff",
  "7g12/7ffff7bffffbg165/bg12/bbg21/bff7fffffff7ffbffffffff7ffb7g14/bfb3fffffffff7g29/bbg",
  "63/eg175/7fffff77g16/7g17/7g41/bg21/7ffffffff7ffff3ffffffff7g11/7bffff77f73ff7g32/bfff",
  "fbg166/b7g32/777fffffffff3g11/bg11/bfbffffff7fff7ffffbfffffbg29/bfffffffbg10/abg13/eff",
  "feg10/7ffff7f3faffbbg28/bebff73f7bg13/7g18/eeg11/bg160/ef7g33/eff7g17/7g16/7fff6ffffff",
  "ff7g110/eg71/bg31/bg24/bfffbffffffbg22/bbffffffbfffffbfffbg25/bg25/7ef7g12/eg19/7fffef",
  "feg35/7f77fffff7g65/efffffeg11/7ffff7ffffff6fff7g19/7g16/7eg16/7g12/7fffffeg458/7g18/e",
  "g22/e7fffff7g27/efeg11/eg22/eg212/3g17/7f6g27/3g29/bfffffffefffffffff"]

/-- Packed bitset 31 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask31 : Nat := sunMask% [
  "g39/efffffefffffeffff7g251/efffeg29/bfbg11/bg11/afffffffffefffffbfeg23/eg39/bfffbg33/b",
  "fffffffff3g15/bfff3g13/bg19/7fffffffffbfffbfbg75/3g17/7g497/7g42/effff7ffffffeg17/efff",
  "f7eg34/eeg44/7g20/aff3g17/bf7g12/7ffffffffbfffff3feg21/7fffffbg183/bf7f7g18/bff7fffffb",
  "f7g11/7g18/bffbfffffffffbg94/eg262/7g18/7ffffffff3g25/7bffff77ff3ff7g32/bg171/bg28/7ff",
  "fff7g36/bg10/7g59/7bg13/efffeg10/7g41/beffffbffbg32/6eg11/bg175/7g20/eff7g38/6ffffffff",
  "7g86/effffffbfffffbg10/efffff7g28/7fbg22/7ffffeffffffbbg55/bfffbfbg27/bfffffffbfffffbf",
  "ffbg25/bg25/7g15/6f7g21/eg47/7g23/7g32/7ffffffffefffffeg14/7ffffffffeff7g38/eff7g32/eg",
  "39/bfffffag23/bg73/eg495/eg13/eg19/efeg13/7fffffff7g87/3g17/7f7g27/3f7g35/efffffffff"]

/-- Packed bitset 32 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask32 : Nat := sunMask% [
  "g39/efffffefffffeg28/eg41/eg185/efffeg29/bfbg23/afffffffffefffffbfeg23/eg57/7g15/7g37/",
  "7g29/7g109/b3g35/7g174/bg13/eg23/afffffbfffbg31/bfffffffffag25/bg15/bg196/eg11/eg23/eg",
  "34/eeg44/7g14/efffffaff3ff7g14/bg14/7ffffffffbfffff3feg21/7fffffbg167/7g15/bf7g23/7fff",
  "7fbg35/bfffffffff3g65/bg22/bfffffebg10/7g23/7fffff3g110/7g128/7ffffffff3fffff7g20/bfff",
  "ff7ff3ff7g32/bg171/3g11/bg16/7g18/bffff7g29/7g59/73g13/efffeg19/bfff3g28/beffffbffbg32",
  "/66g11/bg175/7g20/eff7g38/6ffffffff7g86/effffff3fffffbfffffbffffeg36/3g22/77g10/bbg25/",
  "efefffeg14/effffffffaffebfbfbfbg21/bfffffbeefbfffffbfefag25/afeg13/bg25/eg23/eg104/7ff",
  "ffffffefffffeg23/eff7g38/eff7g32/eg639/eg13/6g19/efeg13/7g95/3g47/3g29/bg17/"]

/-- Packed bitset 33 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask33 : Nat := sunMask% [
  "g39/effffffff7ffeff7g13/eg11/eg39/7g175/bg11/efff6g11/7g17/7fbfffffffffefag11/afffffff",
  "ff6fffffbfeg23/eg11/bg61/7fffff7g31/7g29/7g109/b3fffff3g29/7g11/bfffff7g443/eg41/eg11/",
  "eg23/eg35/eg29/6g14/7g20/aff3ff3g14/bg14/7ffffffffbfffff3feg21/7fffffbg11/7g171/bf7g23",
  "/7g41/3fffffffff3g94/eg35/7g47/eg32/7g43/bg11/bg17/bfffffbg33/7g50/7ffffffff7g26/bffff",
  "f7ff3ff7g32/bg217/bfbfffffffffbg11/bfbg10/7ffffbg35/bffffff77g10/6bg13/efffeg17/3fbffb",
  "bg28/beffff3ffbg32/eeg11/bg160/eg14/7g20/eff7g38/6ffffffff7g41/7g51/7g53/7g21/e77g10/b",
  "g17/effffffffefeg18/effffffffaffebfffbfbg21/bfbfffbeefbfffffbfffag25/afeffffffeg32/6g2",
  "3/eg47/7g56/7ffffffffefffffeg11/7ff7ffffffff6ff77g37/eff7g32/eg14/77g442/7g12/eg16/eg1",
  "1/effffff7g41/eg22/eg10/eeeg53/eg13/eg19/efeg109/3g19/eg27/3g29/bfffffffefffffffff"]

/-- Packed bitset 34 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask34 : Nat := sunMask% [
  "ffffff6feeg26/effeffffffff6fffff6g11/effeg10/effffffeg10/eg21/6fefff7fffffffeg17/b73g1",
  "1/bf7fff7g16/3ff3fffbg13/bfffbg25/7fffffffbg15/7fff7f7fff3fffbbbf7ff7g10/afffffffffbff",
  "fff6g11/6fbg11/bfffbfbfff7fffffefffffffafffffafffffbfff2fefffafafff7g19/efffffefffbfbf",
  "ff7fbg24/eefffef6fffffff7feffffffeef7fff7g16/eefffffffffefeffffeff7ffeffffefeg19/7feff",
  "f7fef7g87/bg11/b3fffff3g29/7g17/7ffffffff7fff7g25/7ff3fffff33f3ff33fffffff7ff7g10/bf3f",
  "fff37ffffbffbfbbffffbf7f7ff3g18/7f3fffffbfbbff7fb3ffffffffafffbfffffffafffffeg11/eg11/",
  "afffffafffag11/ag11/efffffffbfffffffffbg25/bfffbg165/eeg16/ef7g29/7ffffeg10/efffffff7f",
  "fffeg12/7g21/eeg44/7fff7g10/bfffffbff3ff3bf3g26/77ffff7ffbfffff3fff3ffff3g14/7fff7fbff",
  "ffffffbbg157/3fff3fffffffbfffaf7feg21/7fff7f3fff2fffffffbfffafffff3g13/3fefffffef2g21/",
  "ef6g27/eg11/efafffef6g16/afffffa3g10/7g10/af3fffffffffb3ffffb3ffffef6fffbbg18/eg10/eef",
  "ffe6g26/7g11/7ff7g20/7ff7ffbfffffffbfffffb7fffff7ffbfbfffffbfffffb7g14/7ff7ff3g11/7ff7",
  "g47/7ffffffff3fffff7fffffbg14/3fffff3fffff3g11/bg20/3ffffffffbg161/77g28/7g23/7g12/7ff",
  "fff7g10/7g36/7g10/7ffffffffaff63g13/efffeg16/3ffbffb3fffff3fffffffafffbfffffeffffb6fff",
  "f3ffbg14/7g17/66fffff7fafffbg160/67g13/7fff7g16/e7f7fff7f7fff7f7g26/6ffffffff7fff7g19/",
  "7fffff7g11/7g14/eg28/ebffffff3fffffbfffffbffff6fffffeg17/2ffffefffffff3ffff3g16/e77g10",
  "/bbfffe2g10/eeffffffffafefafefefefffffffefeeffffffffaffebg10/effffffafffafafffbfefffbe",
  "efbfffffafefag25/afefffaffeffffaeffffffff2g11/bfffff6g11/6g11/afffff6g11/bg29/2fffff7g",
  "29/ag17/bfb7bfffffffafefff6g11/efefffffffff2ff33fffffff7ff7g10/bf3fffaf6fffffffafa3fff",
  "fafag25/6fef7fffefeffff3g456/eg15/eefffff6efeffeffefff6f6g13/efeg19/6fefef7ff7g14/efee",
  "ffffffffefeeef7fe7ffffffff6fb7bg13/7feg11/a3ffffffag13/7ff7g10/efffffa3effff7ffffabff7",
  "fffff7fb3g20/6fffbfffffafffb3g50/3g25/eg21/3fffff7ffbg14/7ffeff3fffffbfefffffebff"]

/-- Packed bitset 35 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask35 : Nat := sunMask% [
  "g39/effffffff7fffff7g25/effffffeg10/eg23/eg173/ag15/6g11/7g17/bfbfffffffffefffffffefff",
  "ffafffffffff6fffffbfag23/eg11/bfffffbg31/7fffffff7g15/7g37/7g29/7g109/b3fffff3g29/7g17",
  "/7g48/7fffff7g45/bf7g33/bfffffbg300/eg18/7g29/7ffffeg18/7ffffeg35/eg65/bff3ff3ff3g35/b",
  "fffff3g23/7fffffbg167/7g15/bf7g23/7fffffbfff3fffffffbg23/7fffffffff3g23/7g27/eg36/bfff",
  "ffabg10/7g10/eg18/3ffffeg36/effffe6g26/7g11/7ff7g23/7g16/bffffff7g10/bfffffbg18/7g14/7",
  "g50/7ffffffff7fffff7g20/bfffff7fffff7g41/bg215/7g18/7g10/7g47/7ffffffffeffeg14/efffeg1",
  "9/bffb3g28/beffffbffbg32/e6fffffffbfffbg160/eg14/7g20/eff7fffff7g32/6ffffffff7g41/7g43",
  "/efffffff3fffffbfffffbg28/ag12/3g21/e77g10/bbfffe2g10/eeffffffffeg19/eeffffffffeffebg2",
  "1/efffffbfffffbeefffffffffefag25/efffffeffeffffaeg26/6g23/efffff7g98/7ffffffffefffff6g",
  "23/6ff77fffffff7ff7g26/eff7ffffffeg25/efffffffffeffff7g456/eg15/eefffff6effffeffffff7g",
  "15/eg25/eg21/eeg10/eeefffe7ffffffffefbg37/ag27/efffffefeg10/bg36/bfffffffffbbg50/3g25/",
  "eg21/3g29/bfffffbfefffffefff"]

/-- Packed bitset 36 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask36 : Nat := sunMask% [
  "g39/effffffff7g31/effffffeg10/eg21/7feg11/eg177/eg31/bg17/efffffafffffffffefffffbfag23",
  "/eg11/bfffffbg233/bg36/7g118/bf7g33/bg19/bg13/eg23/afffffffffbg31/bfffffffffbg25/bg224",
  "/eg10/eg12/eg34/eeg65/bff3ff7g29/7ffffffffbfffff3g23/7fffffbg171/3g11/bf7feg21/7fff7ff",
  "fff3g39/ef3g21/eg43/bfffeg18/bfffffe3g10/7g10/eg11/bbfffff3ffffef7fffbg30/eg32/7g35/7g",
  "19/bfffffffffbfffffffbfffffbg21/bg62/7g14/7g20/bfffff7fffff7g32/bffffffffbg162/7g28/7g",
  "23/7g18/7g10/7g59/73g37/bfff3g28/beffff3ffbg32/66fffffffbfffbg196/eff7g38/6ffffffff7g1",
  "05/bg28/eg12/3g21/e77g10/bbfffeeg20/efefffeg14/effffffffaffebg21/efffffbfffffbeefbffff",
  "fbfefag25/afefffaffeffffaeg26/eg23/eg104/7ffffffffefffffeg23/eff7g38/eff7g32/eg639/eg1",
  "3/7g13/eg21/7g95/3g25/eg21/3g35/bg11/"]

/-- Packed bitset 37 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask37 : Nat := sunMask% [
  "g39/effffffffeg31/effffffeg10/eg21/efefff7fffffffeg171/bg17/eg19/bg17/afffffafffffbfff",
  "efefffbfag23/eg11/bfffffbg24/eg58/efeffffefffffeffffefeg21/efffffeg138/7g17/7g47/7ffff",
  "f7g11/7g10/bg12/bffffbbffffbffffff3g28/bbg26/eg17/eg11/afffffffffbg31/bfffffffffbg25/b",
  "fffbg220/eg10/eg12/eg34/eeg65/bff3ff7g29/77g13/3fff3ffff3g14/7g14/bbg346/e7g21/af3g15/",
  "b3ffffef7fffbbg29/effffe6g26/7g14/7g20/7ff7g10/bfffffb7ffffffffbfbfffffbfffffb7g14/7ff",
  "7ff3g11/7ff7g329/7g23/7g12/7fffff7g58/7g50/bfff3fffff3g17/eg10/bffbg32/e6fffffffafffbg",
  "238/eg38/7g11/7g44/bg18/bg28/affffefffffff3ffffbg16/e77g10/bbffff3g20/efffag13/effefff",
  "fffffeffeg11/eg10/afafffbffffffeefffffffffefag25/efffffeffeffffaeg38/eg11/eg83/eg29/ag",
  "17/eg11/afffbg23/3fffef7fffffffafe3ffffefag25/efef7fffffeffff3g456/eg22/6ffeffeffffff7",
  "f6g37/efef7ff7g16/eeffffffffefeeef7fe7g26/7g14/3ffffffbg13/7g13/efffffb3g10/bfff7fffff",
  "7fb3g20/6fffffffffafffb3g50/3g47/3g23/7ffeff7fffffbg11/"]

/-- Packed bitset 38 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask38 : Nat := sunMask% [
  "g39/effffffff7g31/effffffeg10/eg23/efff7g169/bfffffffffbfffffeg29/bfbg17/efffffaffffff",
  "fffafefffafag23/eg17/bg270/7g17/7g48/bfffffbg29/7g17/7g23/7g25/bg11/ag17/eg11/efffffaf",
  "ffag23/eg17/bg25/bfffbg215/7ffffeg10/efffffff7ffffeg12/7g21/eeg65/bff3ff3ff3g41/3fff3g",
  "19/7fff7fbg327/efffeg18/afffffe3g21/eg17/b3ffffef6g23/eg15/e6g26/7g11/7ff7g20/7ff7g16/",
  "bfffffffffbfbg11/bg15/7ff7ff7g11/7g86/bfffffbfffffbg233/7g23/7g18/7g58/7ffffffffbg41/b",
  "ffb3fffff3g22/b6ffffbffbg32/e6fffff7g166/7g35/eg14/7g26/eg32/7fffff7g11/7g43/ebg18/bff",
  "ff7g23/affffefffffff3g21/e77g37/eg19/eeffffffffeffeg22/efffffbfeffffeefffffffffefag25/",
  "eg13/aeg26/eg11/6g11/efffff6g41/eg53/bfb7ffffffffag17/efefffffffffeffbbfffffff7g19/af6",
  "fffffffefe7ffffafag25/6fef7g10/3g456/eg22/6fffffeffefff6f6g13/eg23/efeg19/efeeg14/7fe7",
  "g26/7feg11/e3ffffffbg13/7g13/eg17/ag33/6fffbfffffffffb3g50/3g25/eg21/3g23/7fffff7g17/"]

/-- Packed bitset 39 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask39 : Nat := sunMask% [
  "ffffff77fffff7eeg22/eeg14/7g13/eeffffeeffffeffff7g12/eg18/eff77effff7g25/3fff7f77fbfff",
  "bg31/77ff7fffffff37bfbff7ff7fbfbbbfb3bfbfffffff7fffffffbf3g10/33f7ff7fff3ff7g19/aaffff",
  "ffff7fbfefbf6eeg10/eg16/7faf3ff6ffff26afbff7ef7fffafffb3g10/afafffffbfbffffffffeef3ff6",
  "ef7fffafffffffff7faf3g19/efeeffffff6fffffff67efffffffff7fff7f67ef7fffffff67eeeg11/eff7",
  "g14/eg17/7f67efffefef7g26/7efffffffffeg23/3fffff67afff77fffff7ffffffefffffffffbfbfffff",
  "ffffeg18/befff67eg15/7fefffffffff77ffffffff7fffffff7g11/77g14/3fffffff77ffff7fffffffff",
  "7fffff7fb3ffbg11/3ff3g17/7ff7fb3g10/7fff3g304/e7ffffffffeff7g26/6ff7ffffefffffefffffef",
  "fffff7ff7g14/7g20/eg28/b2f2g10/eeff7g12/eeeffffffff3ff3ff72g10/37efffffffffbfebfff3f3f",
  "fffffff3feffff3g11/afaff77eeffb2efffffffff7feg298/efffff7f7ffffefeffeefefffffffffeg12/",
  "efffeefeff6f7fffffffff7e6eg21/efeg16/6effefeeg15/eeffffffffe7f6fffffeffffffff6g11/67f7",
  "g23/6ffa7b6fffff7ffafbbg16/bffff3bg10/bfaff67f6ffabg10/7ffeg15/7g34/7fb3ff7fbfff77ffff",
  "f7f7g10/bbfff3b3g15/7g13/3g183/6e76ffffefffeefeffffffff7g13/7fff6ef6ff7f7fff6e6efffe66",
  "fffef6ff7g12/effff7ff7ffffffffee6fffee66ff6ef7fffffffffe67fffffffaffaffffff7fffffafeff",
  "f6g19/affbbfefff2fefffffefffbffffeefaffb2fbffbbg17/7g10/e6feffe6fafff3g164/2f2fff6fe7f",
  "ffffff7fff7g23/7f72fffff6f6ff76fffffffeffbffbffb3fbbfffffff7g20/63ff6ffffffffbfffffff7",
  "ffb7g14/6e66g20/eeg12/efffbg12/eeefffeeeg10/bg12/7ff3ff7ffffffffbf2eff6e76g15/e26fffff",
  "fff6f6ffffffffefffffffff7fffffffe6e6ffffffffaffebfe6af2ffeffffa6ffaff7e66fbfaf2fb7bfff",
  "ffffffafefag14/bf6ffffffffa2bg11/a62fffffff6fffffffff7fffffffefff7fffffff6ffeffffffffe",
  "ffeff6fff7ffff7ff7ff7fffff77g10/7ffffffffeg20/67g19/7fff7ffffffff7f7g10/eeff7g11/6fe6f",
  "fffffff6ff67g10/7ffefefeff7f7ffefeffff7g10/7feffff7g12/e66fffffffe7ef7g10/67g151/affaf",
  "fffe6efafefafffffefffffffeg11/2g11/effeff2fa6afffffffafafafbfbfbfffffff2fafafffffbffff",
  "fffffefefffffffbfbfbfffffffffaag159/effffffefeg14/6e6g11/effe6ff6g15/eeefefef6ffff7fff",
  "fffff6fffefffff7ffffffffef66feeeeg14/7fe7ffffffffeffbfffeffefefefffeeeg10/eg17/effbfee",
  "ffffffbfffffefefefefefffffbg29/bfffffffeeffbfffffffffabaffffffff7fefff7eeg32/3ffag14/7",
  "feffff7ee6g19/3fff6ff3ff3fffffffffea2f77fe6fb3g12/eb2f"]

/-- Packed bitset 40 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask40 : Nat := sunMask% [
  "g39/eg14/7g14/eg50/7g32/3fffff77fffffbg31/7fff7g29/bg28/b3f7ff7g26/bfffffffff7fbfffbfe",
  "g29/7fff3g59/3fffff7g17/bg53/7f6fef7fffffffffeeg48/7f6fefffffeg63/bfffff7fafff7g25/bg2",
  "9/efff7feg15/7fefffffffff7fffffffff7g19/7g15/7g47/3g25/bg11/7g309/7g41/7g23/7g17/7g52/",
  "3g10/eg27/bff3ff7g13/eg11/eg36/eff7feeffbg11/7g308/7ffffefeg28/eg11/7g10/e6g41/eefffff",
  "eg15/efffffffffeffeg14/eg11/7g26/effffbeffffffffefbg17/bg18/effeffeffeg68/bg65/bg184/e",
  "76g39/ef6ffff7ffffe6fffff6ffffefeg39/e66g15/e67fffffffeffeffffff7fffffffeg23/efffffeff",
  "f7feg17/eg38/e7g178/eg42/7f7ffffffff6g11/eg20/7g20/e7g19/7fff7g15/eeg22/eg29/eeffffeeg",
  "64/e2g11/effffffffeg19/eeffffffffeffeffefaf2g15/eeffbfaf6g13/bfffbg25/ag14/ebfffffff6f",
  "ffffffff7fffffffeg11/7g11/effeg11/7g23/7g29/e7g61/7ffeffffffffefff7g25/eg38/eefffffffe",
  "g14/e7g453/efeg15/e6g11/effefff6g15/eeffefef6ffff7g30/7ffffeg16/eg161/eeg32/bg19/effff",
  "feg21/3fff7g15/eaffffffffbg13/eb7f"]

/-- Packed bitset 41 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask41 : Nat := sunMask% [
  "g39/eg14/7g13/eeg10/eg17/eg207/bfffbf6g29/7fff3fffffffefefffffefffffeg15/afeg23/ef7g47",
  "/7g19/7fff7f7fff7g61/7g47/eg29/eg31/bg33/eg47/7g11/7g15/7g47/7g23/7fbg15/3g317/7g29/7f",
  "fffefffffeg12/7g17/7g49/bff2g14/7g23/3ff3ff7g11/bfeg27/3feg21/7feeffbg11/7g315/efffffe",
  "g22/eg11/7g10/eg23/efeg23/eg15/eeg26/7g11/7ff7g23/7ffffbg11/bg17/bfffffbg18/7g14/7g53/",
  "7ff7ff7fffff7g20/bfffff7g258/6ffff7fffffeg10/ef7g15/eg23/eeeg15/e67fffffffaffag12/afef",
  "ffeg19/afffbfffff7fffffffeg14/b2ffffbg42/bg166/eg14/7fff7g23/7g43/7g41/7fff7g39/eg29/e",
  "eg30/7g21/ef7g15/e27g10/effffffffeg19/eeffffffffeffeffefbfag15/efffffafafffbfffffffffa",
  "fefag25/ag14/eafffffff6g17/eg23/effeg11/7g32/eg56/7g14/7g11/7ff7ffffffff6ff77g10/7g62/",
  "eg14/77g455/eg15/eeg11/effffff6g15/eg25/eg22/eg16/efffffffffeg17/eg49/efffffeg59/efeg4",
  "9/3g19/efffffeg21/3fff7g25/bg13/ef6f"]

/-- Packed bitset 42 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask42 : Nat := sunMask% [
  "g39/eg40/eg17/eg54/3g12/bg61/bfffbfffffff7fffffffbg15/7ff7ffffff7g31/bfffbf6g33/bg15/e",
  "f7fffefffbg11/afeg23/ef7g13/7g23/effeffffff6fffffff7fefffffffff7fff7g29/eg17/eg19/6fef",
  "ffffef7g67/eg29/bg35/eg29/7g17/7g11/7g15/3fffffff7g21/7g17/7g23/7fbg11/7g321/7g29/7fff",
  "feg18/7g17/7g49/bff3g38/3ff3ff7g41/3g23/7fffffbg11/7g315/efffefeg22/eg46/efeg23/eg15/e",
  "g27/7g11/7ff7g23/7g16/bbg16/bfffffbg18/7g101/bfffffbg258/6ffff7g10/ef6fffef6g15/eg23/e",
  "eeg15/e6ffffffffaffag12/bfeg23/bffbbfffff3g22/b7fbffbbg34/e7fffff3g166/6g14/7fff7g23/7",
  "g85/7g43/eg12/eg35/bg12/7g21/e77g15/eg21/eg19/eeffffffffeffeg22/efefffbfeg15/efag25/eg",
  "13/aeffffffff6g17/eg11/7g11/effeff6ffffffff7g32/eg56/7g28/efffffffffeg14/7g16/eg17/eg4",
  "2/7g456/eg15/eg12/effefff6g15/efeg23/eg22/eg14/7fe7ffffffffeffbffffffffefffffffeg47/ef",
  "efffefefffffbg37/efffbfffffffffbbg50/3g25/ef6g19/3fff7g23/6g19/"]

/-- Packed bitset 43 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask43 : Nat := sunMask% [
  "g39/eg29/eg47/eg35/3ffffffffbfffbg31/7fff7fffffffffbfffffffffbfbffffbffbg28/33f7ff7fff",
  "bff7g19/bbffffffff7fbfffbf6eeg27/7fff3ffefffffeefffffefffffeffffbg29/eef3fffef7g15/efb",
  "g29/7fffffffffeg13/7f6g63/7f6fefffffff7g67/7fffff7g54/befff7feg15/7fefffffffff7g17/7g1",
  "1/7g15/3fffffff7g24/bffbg11/3g23/7fbbg10/7fff3g314/eff7g26/eff7g23/7g17/7g49/bffbg38/b",
  "ffbg26/bffbg35/bffffffffbg327/effeeg11/eg12/efffeffeffef7g11/6g42/efffffeg15/eg27/7g43",
  "/bfffffffffbfbg17/bg16/bfbff7ffffffbg72/bg23/bbg35/bg186/7ffffffffeefeg22/7fffeff6ffff",
  "7ffffeffffff6ffffeg34/ee6ffffe66ffeef7fffffffffe77g23/bfefff7g19/afffbfffff3feg17/affb",
  "7fffffbg28/e7fffffffafff3g164/bf2ffffff7fffffff7fff7g23/7ffffffffef6fffefffffffeffbffb",
  "ffffffbg29/3g11/bfffffff7fff7g17/7g20/eeg12/efffbg12/eeffffeeg24/7g14/bf2eg21/ef6g19/e",
  "fffffffff7ffffffffeeeffffffffeffeffeeffaffeg12/eeffffaf7g17/bg25/eabg12/e2fffffff7g21/",
  "7fffffff7g17/7fff7ffff7g11/7g41/77g23/7g39/eeffffffffeffeg16/efffffffffefeg35/efefffff",
  "ffefeg12/eg164/efffbg25/eg11/effeg14/efag19/bg29/bfffffffffaag168/eg14/eeg12/effeeff6g",
  "15/eeffefeg42/eg16/eg156/eg58/efffffeg41/ea6ffffe6ffbg16/"]

/-- Packed bitset 44 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask44 : Nat := sunMask% [
  "ffffff6ae3fa73f3g14/62f2faeaeafbf3f3fbeeeefee2e2fa66e3fbg12/e2effaeafafa6feffe72e3fb63",
  "f3ff62f2ff6af2fafbfbfb62effa62e2fafff3fbfffffff3b3f333b3ff37f3b3ffff773bb33f33b3f3bfb3",
  "ff33b3337ff777g18/73b333bbbbbb3fbf7733b37b33bf3fb3f33f7ff7773fb7f373bf73f3b33733f7f3ff",
  "ffff32a3f27fb33333f3b36eeff622a332aaabfbf2a32222a332efabab2ea3f2fffffff2a32f26a3a2abbb",
  "aa26e367a2a32a37b36f66f76f2ae322f6a3662fef3223af2332a3f3ffffff22e3f277f77722f2a2eeef66",
  "67ff7622e2f3a2e22322e2327fe2f226e2f2fffffffff33322e3afaafafa2fe266fae32e67f6ff22f22f3a",
  "f22222efe222ef3667e6e6g15/3f233f33722f2ba6efff622f232a2f2f3b3f232f2fa3262f23f26f2f3fff",
  "ffff2f27222ff32aaffbea7f27622fb3a67f67f22ff3f2af63222f272a2ff332ff23a7ef6f7ffffff3bb3f",
  "33fb3333bf3b37fff7fffb3333bf3f3fbb333fbb3337ff3373fb7f3fffffffbb3b33bbf3bfbbbbb3fb3773",
  "bbf3bfbb33ffff3bf3fbf333bb3733bbff33bb3333fb3f3ffffffb2f3fab3b33ba2f2baffffffa2aafaa2a",
  "2fbe6f2faa2a2fae2a2afa6af6afffffff2b23aeeef6eabbafafffffff3f33ba3b22fa6f22fbbb3fba2f26",
  "fa2af3ae2e22bb2a2fbffffff36a7f2bbbbfbf2f2e2fffffff2a272ffa2f3f6ff66ffffff72a662f6a262f",
  "ffffff2b27232a762ffffff76aa6ef2a36af7ffff32f26f3aa26232a26233bf7332a26a32f2f3ffffff6ab",
  "3f27bbbf36af2b26eef7e6baf3ffbbffbeaaf36ffffff6aa2326fa67ffffffffaaafa6ff776ebbabefffff",
  "f6ea33a7bf23f7af33f6aa2326aa2f26bff32eaa232faaafbffffff33b3f3bbbbbb7ff3f3ffffff37b3333",
  "3bffff3b33337b3f373b37fffbbfbfffffff3f33fbbfbbbbbbbbb77b37733b33b33bb3f77f77f3bb33333b",
  "b7333bf3333b33333b3f3fffffff2f3faf3f3f3f3f3b3ffff66f2f332fafafbf2f32ff2f2b2f2f222f6f36",
  "2fffffff3f33bf2f722fefeeef6f666f2f32afffffff2f22ffbf333f2faf2f2ff32f2ff22f2f2f3g151/6e",
  "ff6f3bb33f2fbe2feef66f2aa3ff2aaf3f2aa62f6fe76faaaaaf6af62fffffff2be22f2ab23fffffff6aa6",
  "6f6ef6ef3ba2ffefeefffaa22faaa62f3ff33f2aa22f6eef7ffffff33b3f3b3b33373f3bf7fff7733f3337",
  "3f3f3b3b33333f333ffffff77b373ffffffffb33333b3b7ffffff3fb77f33b33bb3b73f33f33f3bb33377f",
  "77773ff3333ff3333b3f3ffffffeffffffbfbbbebfbaaefffefebbbfaebbbfbebbbbafbbbbaebbbaaefffe",
  "afffffffbbbafebfbaaebbbfaefbbeefbbffaefbbafebffafefbbaaffffffefbfbefbbbaefbfbfbffffffa",
  "aaffebbbff3fafffaefeff6bbbff3aaafffaafff2aaaff2eafff2feaff2fffffffbbff3ffffffaffffaaea",
  "ffebaeffaabbfffaag10/aaaff2aaaff2aaafffbaaff3g13/7f777f6fee6feef66f6e676f6f7f7fffffff6",
  "e776f6e666f6e7f6fffffff6e667f6ef66fffffff7eef6f6ef6ef7ff7ff6f66ffee6e6fefeeef6ef7ef6e6",
  "66ffe6f7g12/33bb3377fff77fff7733bb3333bffbb3bbf333fb3373bb3b3ffb7bfffffffbbffb33bb3bbb",
  "bbbb37bf7733bbbb33bb3f3bfb3fffff777bfb7333bf33bbbfbg13/22a3f237b33b2ff2a2eeefeee2a2722",
  "2a2f3a2af2222a23262ae2237b373fffffff2a2fa22a362ffffff26a26622f33a27b22f66ff6f6ea222fff",
  "fff23aff222a26232b2ffffffff22f3f233f33362f2b27fff7f22fa32ffffffa6f23aa2f232ffffff26f37",
  "2fffffffafaba22f332aafabaffffffafffbaffffff22ffbf2aff322af2fa22ffb232f23a33f3f3ffffffa",
  "aebff33f33fffffff6eef6f22e27f22e3ffa2e22f22ea7ffbfbbffef26ffffffff2e22f22e32fabfaaf26e",
  "2ff3ffb3f23f32f22f22f7bf33f66e66fffffff33f33f32efffffffffeaabfaffbffbeafaaaeeefeefffff",
  "ffaaafbeaaaaaeeeefefffffffeaaeafffffffaaaabeabfaaeefeeeeeaaefffabaeeffeefeafaffeaaafae",
  "aeaebeabfbaeaaaaafaaaffffffff23affabbbbfba3f3ffefeffe23a3fa2baffbb3b3ff23a3fa6fa3faf7a",
  "3fafffffff3a3fa2ba3faabbffaf7affe2fa3fe63b3ff2bf3ff2bf3fag12/23a3fab3a3fbfffffff2bff23",
  "3b33322f2a26eef7666a27222aaf3baa262eaaaba62a2227fb373fffffffbb22622af22eabafae7e66632a",
  "32b27b62fe6f66f2aa322baaaff22af3226f22233f3f3g150/23e3f233fb332ff3a2feef66f2a23622e2f7",
  "a2a26666e6f6e2a262eeaafafffffff2a62622a322aabbaa2ea266e6e76e33b22f22f22f6fe66723a26222",
  "afb22fa26233a2f3ffffffaafbffbffbbbaafaaaeefffeaafabeaafafbaffaaaaffabaeafaaag13/afaeaa",
  "afbabaefafaaffaeeaafbabfbfaafeefeffaafaaefafaefbbffbbaafaaafafag15/7f7ff2ff2afefefefff",
  "ffffa6affff6e67fafaabf66a62f26af6ffffffff6a22f26a32faefaaffffffff6e76f27b22f26f22f2ea2",
  "2f26aaef26af3fffffff36a2ffffffff22a3f233b3f32af2f26eeff6ffffff22e2ffa6f22222ef3262a222",
  "37bf73fffffff2a22222a322aababaaeaeefffffff23b22f2ffaff2eb232aafaff62ff3222aa22f2b2f3ff",
  "ffff32f3f233fb337af2a2feefff32e37232e2f3b2ffaa32ff32ffffff37f37bfffffff6e263ffffffbafa",
  "fa36e26633e32a3bf22f33f33f3aea2272f2667bff3332e622ffffff"]

/-- Packed bitset 45 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask45 : Nat := sunMask% [
  "ffffff62e3fa73f3g14/62e2faeaeafbf3f3fbeeeefe62e2fa66e2fag12/62effaeafafa6feffe62e3fa63",
  "f2ff62f2ff6af2fafbfbfb62effa62e2fa7ff3fbfffffff3b3f333b3ff33f3b37fff7733b33f33b3f3bfb3",
  "ff33b33377f777g18/33b333bbbbbb37bf7733b33b33bf3f33f33f7ff7773fb37333bf33f3b33333b3f3ff",
  "ffff22a3f23fb33333f3b36eeff622a332aaabfbf2a32222a332efabaa26a3f2fffffff2a32f22a322aabb",
  "aa26a36622a32a23b32f66f76f2aa322f2a3622faf3222af2232a3f3ffffff22e3f277f77722f2a26eef66",
  "66ef7622e2f3a2e22222e2326fe2f226e2f2fffffffff33322e32faafafa2fe266f2e32a67f6ff22f22f2a",
  "e22222ef6222ef3266e666g15/3f233f33322f2b26efff622f23222f2f3a2f232f2f23262f23f26f2f2fff",
  "ffff2f23222ff32aaffba26f27622f33a67f67f22ff3f2af23222f27222ff322ff23276f6f7ffffff3bb3f",
  "33bb3333bf3b37fff7f3bb3333bb3f3bbb333fbb3337bb3333fb373fffffffbb3333bbf33bbbbbb3fb3773",
  "bbf3bfbb33ffbf33f3bbf333bb3733bbff33bb3333bb3f3ffffffa2f3fab3b33ba2f2aaffffffa2a2faa2a",
  "2fba2f2faa2a2fae2a22fa6af6afffffff2a22ae6ef6eaabafaffffffb3b33ba3b22fa2f22fbbb3fba2f26",
  "fa2af3aa2a22ab2a2fbffffff32a3f2bbbbfbf2f2e2fffffff2a272ffa2f3f6ef66ffffff72a262f6a262f",
  "ffffff2a26232a362ffffff36a266f2a36a77ffff32f26f3aa26232a26233bf7332a26232f2f3ffffff6aa",
  "3f27bb3f36af2b26eef766aaf3ffbbffbeaaf32ffffff6aa2326ea27ffffffffaaaba6ee776eababafffff",
  "f6aa33a6bf23f6af23f6aa2326aa2726aff326aa232faaafbffffff33b3f3bbbbbb3ff3f3ffffff33b3333",
  "3b3ffb3b33333b3f373b33fbfbbfbfffffff3b33fbbbbbbbbbbbb37b37733b33b33b33f77f77f3bb33333b",
  "37333bf3333b33333b3f3fffffff2f3f2f3f3f3f3f3b3feff66f2f232fafafbf2f22ff2f232f2f222f6f26",
  "2fffffff3f333f2f322fefeeef6f666f2f32afffffff2f22ffbf333f2f2f2f2ff32f2ff22f2f2f3g151/6e",
  "ff6f3bb33f2faa2feef66f2aa3ff2aaf3f2aa22f6ee76faaaaaf6af62fffffff2aa22f2ab22fffffff6aa6",
  "6f6ef6ef3ba2ff6fe6fffaa22f2aa62f3ff33f2aa22f6eef7ffffff33b3f333b33333f3bf7fff7733b3333",
  "3b3f3b3b33333b333ffffff37b373ffffffffb33333b333ffffff37b37f33b33b33b33f33f33f3bb33377f",
  "77733bf3333bf3333b3f3ffffffeffffffbbbbbebfbaaefffefebbbbaebbbfbebbbaaebbbbaebbbaaefbfe",
  "afffffffbbbafebbbaaebbbfaefbbeeebbffaebbbafebfbafebbbaaffffffebbfbaebbbaafbbbfbffffffa",
  "aaffabbbff3fafff2eeeff6bbbff3aaafffaafff2aaaff2eafff2feaff2fffffffbbff3ffffffaabffaaea",
  "ffeaaaffaabbfffaag10/aaaff2aaaff2aaafffbaaff3g13/7f777f6f6e6feef66f6e676f6e6f7fffffff6",
  "e676f6e666f6e6f6fffffff6e666f6ef66fffffff6e6f6f6e76ef7f77ff6f66ffee666fefeeef6ef76f6e6",
  "66ffe6f7g12/33bb3377fff77fff7733bb3333bff3b3bbf333bb3373bb3337bb73fffffffbbfbb33bb33bb",
  "bbbb37bf7733bb3b33bb3f33fb3f7fff7733fb7333bf33bbbfbbg12/22a3f233b3332ff2a2eeefee22a232",
  "22a2f3a2af2222a23262a22237b373fffffff2a2f222a322ffffff26a26622f32a23b22f66ff6f2aa222ff",
  "ffff22aff222a22232a2ffffffff22f3f233f33322f2b26eff7622f232ffffffa2f23222f232ffffff26f2",
  "72fffffffafaba22f332aafabaffffffafffbaffffff22ff3f2aff3222f27222ff3222f23233f3f3ffffff",
  "aaebff33f33fffffff6eef6f22e23f22e2ffa2e22f22e23ffbfbbff6e26ffffffff2e22f22e32faafaaf26",
  "e2ff3ff33f23f22f22f22f3bf33f66e66fffffff33f33f32efffffffffeaabfafbbffbeafaaaeeefeeffff",
  "ffeaaafbeaaaaaeeeefeffffffeeaaeafffffffaaaaaeaafaaeefeeeeeaaefefabaaeffeefeafaffeaaafa",
  "eaaaeaeaafbaeaaaaafaaafbffffff23affabbbbfb23f3ff6feffe23a3fa23affbb3b3ff23a3fa6fa3faf7",
  "a3fafffffff3a3fa23a3faabbffaf7affe2fa3fa23b3ff23f3ff2bf3fag12/23a3fa33a3fbfffffff2aff2",
  "33b33322f2a26eef6622a23222a2f3a2a222aaaaba62a22237b373fffffff2a22222af22aabafa66e66622",
  "a32a23b22f66f66f2aa222aaaaef22af3222f22233f3f3g150/22a3f233b3332ff2a2feef66f2a23222a2f",
  "3a2a22266e67662a222aeaaeafffffff2a22222a322aabaaa26a26666e76e23b22f22f22f6ee66622a2622",
  "2af322fa22232a2f3ffffffaafbffbbfbbbaafaaaeefffeaafabaaafafbaffaaaaffabaeafaaag13/afaaa",
  "aafbaaaafafaaefaeeaafbaafbfaafeefeffaafaaafafaefbbffbbaafaaabafafbg12/77f7ff2ff2afeeef",
  "efffffff26afffe6e66faeaabf66a22f26af6ffffffff6a22f26a32faebaaffffffff6e76f27b22f26f22f",
  "2ea22f26a26f26af3fffffff36a2ffffffff22a3f233b3f322f2f26eef66ffffff22a2ffa2f22222af3262",
  "a22237bf73fffffff2a22222a322aabaaaaeaaeeffffff23b22f2ff2ff2aa222aafaff22ff3222a222f2a2",
  "f3ffffff32e3f233f33332f2a27eefff32e23232e2f3b2ef2232ef32ffffff37f373fffffff2e222ffffff",
  "bafafa36e26632e32a33f22f33f33f3ae22232f26233ff3332e222ffffff"]

/-- Packed bitset 46 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask46 : Nat := sunMask% [
  "ffffffeg24/7f6ffeffeffffffffefffffefffff67g16/eg11/eg26/6ffffffff67g13/7g11/3fffbbffff",
  "7f3bfffff7ffbff3ff3b3g10/bfffffff7g21/bbffffbfbffffffff7b3fffbbfbg10/77ffff7fff3bf7fff",
  "fffff7f7ffffffffbaffffffbfbf3bffff6eeffff6af3g21/afaf2eeg10/3af2f3fafffbbfffffeefefaaa",
  "fafbfbg10/eef2ff6ef7fffeg10/eag10/6f7ffffffff77f7ffeeef6ff7ff7feeeeffffffff6ffe7f7feg2",
  "1/7fefffffffff6ff66ffeefeg16/66f66efef6fef7g25/bbffbf33g16/b3g14/3f62ff3f37g22/bfffbfe",
  "7ff7f33ff3fffffffaffffffaff3f66ff7g13/7eg10/3bf3ffbfffbfffffff7fff7ffff33f3bf3g11/33ff",
  "fffff3ff7g11/7ff7fff7fffffff7fffffffff3g10/bffffff3ffff77f3bg10/7ff3g20/eeg16/eeefffff",
  "ffffefffffeeefeg53/efffffffeeffffefeg10/eefffffffff7ef7ffbbg17/afefffffbg14/7afffffff3",
  "fffffffffbf2g14/7efefffaf3ffffffffbffafffaf2ffffffff7bg10/7ef2ffffffff7g11/6ef6ff6eef7",
  "fffef7g19/6eef7f6fe6g10/eeff6fff7g14/ef77g19/6eefff6fff7ffffffffeeeffffffffbffbg11/bg1",
  "4/bbbg11/bbfffbbg21/bffbfffbfbbg13/bbbfbffffffffbfbbfffffffbbbfbg308/6fffffbbfbff2fbef",
  "feef6ff2fb3ff2ag12/e7ffaafaff6ag10/3be3g14/7fffff6ef6ffffbbffffeefffee2ffeffeff3ff3fff",
  "fffff6eg10/7f3fffbg17/7f7fff3f3g22/b3g10/b3ffffbbg21/bbg10/bf3fff7f7fffbg22/efffffffff",
  "bfebfbafefffeffbbbffebbbg14/efbfafeg12/bbfafeffbfffbbbffffffeffbbfffffbbbfffffaffffbff",
  "ffffffefbfbg182/eefeff6e67ff6f7g11/77ff6ef6ffee7fffffffff7e66fffef7ffffffff7effff7ef6g",
  "14/ee6effefeeff6ef7fffffffffe7g16/bfbff7ffffffff7ff3bb7g16/bbff3bf3fbffbg14/bfbb7fbbbb",
  "bff7ff7fb3bbbfbbbbbffffbbfffff7fffff7fb3bf3g164/2f3ffbfffbf6fffbf7fff7ffffa3g16/23ffff",
  "ffff6f3fffffffffbfaff2ffbffbbfbbfffffffeg15/bffbff3f7ffffff3ffbfffffff77g17/bffbg14/be",
  "f7ffaebg11/efffbffbg14/bea2g10/bbffee6fffffb7ffbffbffffaaffbf3bffee66g15/eg10/eg10/ebf",
  "aag14/aaaffffffffeffefffffffffeag10/baaafefbg17/ebafffffffeffafffbfbffeffeffeabg10/eaa",
  "ffffffff23ffffbbffffabffffeffffff7f7ff2g11/6ff3ff7ffffff7f3fffffffff3f3ff2ffbffbbfffff",
  "7ffffeffbfffbfbffaffbfffff3g21/7g11/6ffffbbbfbffaf2bffffffff6b37f22aaffffffffefbabffff",
  "fff7fb3fffffffffbb26fafef7ffffffff7e66f32f36fbfbfffeffeeffae32g20/7f3g152/7g11/6ff3aff",
  "fff6fffffffeff2ffffffff6ff6ffffaf6fefaag10/e6ff6faf7fffbfbf6fe77fefff6fffbfbffffbffffe",
  "66fffffff6fafbfffffffffaaffffffffbbfbffbfffbfbbfbbffffffffbffffbbfbg11/bbffbffbg14/bff",
  "ffbffbffbffbfffffffffbfbbffbg11/bfbbg22/bg23/eeg14/6efffffffffeffeff66ff6g15/eeefefeg1",
  "6/6ef6fffffffeffeefffffffeeeeg14/76eeffffffff72f3fffbbfff7affff7eefffffffff72e3fffffff",
  "f7fffbfffffff77bg11/e3fffffffffbfbbffeefeg16/bffffffbffffffff2ffbffffffff6b3fffffffff2",
  "f3fffbffbffbf3fffffffffaeffffaeag12/3ffffffff7f3fffffffff7ef6ffffffffbfbfff6e67fffffff",
  "fbfbbffffbfffaea2ffef66ffbff3g13/"]

/-- Packed bitset 47 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask47 : Nat := sunMask% [
  "g60/77g104/bfffff7fffff3g15/bfffffff7g21/bfffffffbffffffff7g20/7g11/7g19/bbffffffffbf3",
  "fffff6eeg29/afbf6eg11/3afff3fbfffbbffffffefffbbbg16/eef3fffef7fffeg11/ag10/7g16/efef6f",
  "ffff7fefeg13/7f7feg21/7g39/7f6fefffefff7g26/bffff7g17/b7g16/76ffff77g29/7ffffbbg17/aff",
  "ff7g17/7g11/7fffffffffbfffffff7fff7fffff3g17/3fffffff7g17/7fff7fffffff7fffffffff3g25/b",
  "bg10/7g299/7g11/6fffff6eef7g25/eeefff6g13/efff6fff7g17/7g19/efeg27/bg71/bfffffffffbg29",
  "/bfffffffbfffbg308/6g14/effeef6ffffffffeeg13/7fffefeff6g11/7g17/7fffff7ff7g17/efffffef",
  "f7ff7fffffffffeg165/eg13/bfffefbg15/efbfffeg13/bg238/eefefffeffffeg17/6efeg14/7efffffe",
  "g10/7effff7g17/eefffffffeff7eg11/eg19/bg11/7fffff7g17/bfffff3g19/bfff7g11/7g23/7ffffff",
  "fbfff3g164/2g10/7fffff7fff7fffff7g17/7ffffffff7g11/bffffbfffffbbg32/7ffffffffbg10/7g21",
  "/bg15/ef7ffaeg16/bg17/beg13/bg11/7g17/bg21/eg10/eg10/efffag14/aefffffffffeg12/eg11/baf",
  "ffefbg19/bg14/bffffefffffeabg21/7g29/7g17/7g23/7g72/eg28/aeafffffffffefbfbg21/bfffefeg",
  "11/efefbg18/eefag187/6fffafffffefffffffeg11/eg11/eg17/6fafffffffbfffeg25/efffffffffbfb",
  "fffffffffag169/eg14/6eg15/e6ff6g15/eg22/7g42/efffffffff73fffffbbfff7fffff7g11/73g22/77",
  "g23/bffbg29/bffffffff3ffbfffffffffbg10/6g24/efffffeg34/7eg10/bffffffef7g21/ef6fffff6ff",
  "bg16/"]

/-- Packed bitset 48 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask48 : Nat := sunMask% [
  "g39/eg77/effffffff7g39/bfffff7g57/bg17/bg12/77ffff7ffffff7g10/7g20/bfffff6eeg29/bfaf6e",
  "eg10/bafffffafffbbg10/afafefbg12/eef2ffeef7fffeg11/bg27/eeef6fffffffeeeeffffffff7fff7f",
  "7g25/efffffffff6ffe6fffefeg19/6eefff6fef7g31/bg35/efffff7g23/bg11/bg23/6g17/7g41/3bf3g",
  "11/3ffffffff7g14/7g14/7g35/3bg10/7ff3g311/eg36/7fffeeg10/efffffff7g17/7g20/eeg72/bg35/",
  "bg29/bbfffffffbfffbg323/effeef6fffffffffeg12/e7ffbbffffeeg11/bg23/ef6ffffbg11/eeffeffe",
  "ffbff3ffffffffeeg40/bf3g34/b3ffffbbg21/bbg10/bf3fffff7fffbg34/efffffeg12/bbbg16/bg16/b",
  "bffffffbfffbbbg29/bg195/eefeg10/7g11/7ffffff6g15/efffffef7fffffffffefffffeg16/ee6fffef",
  "eeg15/e7g53/bbfffff3g22/b7fbffbffffff7g23/7fffff7fbfff3g181/7g26/6fffffffffeg11/bfbfff",
  "ffbfffbfbg50/7g42/aebg11/efffbffbg32/ee6ffffff7ffbg11/bf7bg21/eg21/efffag14/aeefffffff",
  "feffefffffffffeeg10/bafffffbg17/efag14/bg10/eag12/aeg20/bfffffeg11/2g11/effbff7g20/7ff",
  "ffffffbg11/effffffffbg11/7g62/6eefffffffffeffbbfffffff7g12/bb3ffffef7fffffffffe76fbg18",
  "/bf33g22/3g168/bg16/2g23/eg11/7ffffeg11/e7g22/e6g12/bfffffffffeag168/eg14/eg10/effeffe",
  "fff6g15/eg25/eg19/eeeeg14/7eeg27/7feg10/ee3ffffffff7fffbfffffff7g13/ebg16/eg25/bffffff",
  "ffeffbffffffffeb3g40/eag12/3g21/eg17/eg10/bfbg10/eaaffefe6ffbffbg13/"]

/-- Packed bitset 49 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask49 : Nat := sunMask% [
  "g33/6ffeffeffffffffeg11/eg17/eg38/6ffffffff6g56/7g18/7g38/7g19/77ffff7ffffff7g10/7g20/",
  "7fffff7fffffffeg23/efefeg12/7ef6f7g17/efefeg15/ef6ff7ff7fffeg36/7g16/eeffffffffeffffff",
  "feg33/efff6fffefeg25/efef7g31/7g35/e7g38/7g13/effffffeff7f77ff7g13/7g38/7fffff7g11/7g2",
  "3/7ff7g11/7g35/7g11/7ff7g50/efffffffefeg81/eg34/eg59/efeg17/eg29/eg23/7g119/eg486/7g23",
  "/7g287/efeg15/eg17/eg13/eg192/ee6fffff7g11/7fff7efeg14/7efeg15/effff7efeg15/e6g22/e7g5",
  "7/7g38/7ff7g20/7g187/7g14/eg17/6g44/eg41/7g43/eg12/eg39/ee6ffffff7g10/eeffff7fffff77g5",
  "7/eeffffffffeffeg10/eg11/efefeg19/efeg25/eeg12/eeg182/6fefffffffffeg26/76fefff7fffffff",
  "ffe76ff7g19/77g22/7g167/7g17/6g16/ef6ffffeg10/e7g16/e77fffff6g15/e6eg21/eeg194/effeffe",
  "g19/eg23/eg39/7feg21/7fffff7g14/7ffffffff7g116/7fffffffffefffffffeg33/7ffeg14/ef6g23/e",
  "eg25/"]

/-- Packed bitset 50 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask50 : Nat := sunMask% [
  "g126/7g36/7ffffffff7g29/7g38/7g20/7ffffffff7ff7g31/7fffff6eefffffeg23/efffeg13/efff7g1",
  "7/eeffeg14/eef6ff7ff7fffeg11/eg27/eeef6fffffffefeg17/eg40/effeg17/6fffffffefff7g31/7g3",
  "5/6eg59/eg22/7g29/7g53/7g11/7g35/7g11/7g239/7g24/eg10/7g11/7g23/7g35/eeffffeg65/6g477/",
  "7g44/7g53/7g184/efffefffffffeg57/eg31/eg186/eefeg26/6efffffeg10/7eg17/effff7ffeg14/eef",
  "effffffff7eg11/eg31/7g26/7g38/7ff7g20/7ffffffff7ff7g175/7fffff7g71/eg41/7g39/7fffeg52/",
  "effffffff7g81/efffffffffeg29/eg21/eg25/eeg12/eg185/eg53/efeg20/eefeg227/7g15/eg17/ef7f",
  "ffff6g15/ef6g21/eg201/6fff7g15/eg25/6g37/7feg21/7fffff7g11/7g90/7g131/effeg25/"]

/-- Packed bitset 51 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask51 : Nat := sunMask% [
  "g33/6ffeffeffffffffeffffffff7ff77g18/effffffeffffffff7feg27/6fefffffeg31/bfffff7ffbfff",
  "f3fb3ffffffff3fffbfffff7g37/7fffffbbbg15/3fb7ff7fff7ffbbbbf7ff7g20/3fffbf7ffffffbafffa",
  "bafffffffff7fff7fffbfafefeg11/af2fffafeffbbfef37ff7fafafaf37g17/7ef7f2fefffbfbfbf7fbg2",
  "1/3ff7bfffff7fffffff3ae2ffffffff3ffbfffffag22/e3effbfaff3ff66fffef2fffffffbfffbfffffff",
  "7aefef3fef3g31/3g12/3f3g21/3f2bf7g14/3g17/affffffbfffffffafffbfffffff22f37g10/eff7ef6g",
  "34/b3g17/3fffffbff7g14/7ffffbffffffbffbfbbffffbffffbb3fffffbfffffffffbbfff3bffffbbbbff",
  "7ff3g20/bg12/bffffaafeffffffffaffffffbffag14/bffbfffffeffbfeg12/bffbfefffffebg13/bfffb",
  "ffffffffafeg33/aag22/bffefffeefffffffffbbfffffafeffffffffeaeefffafefffffffbg13/eefffbf",
  "fffbabefffafeg23/7g10/eg24/67fffeefffffffffeeg12/eg12/7ffff7g15/ee6fffffffffeeffffeeeg",
  "23/7g11/7g14/3ff3fffff7g17/73g19/3fff3ffffbg14/7g14/bbg328/bfff2ag12/e7ffbbbfffeeg11/b",
  "f3g14/7bbffffef6ff7fafffffeeffffffffaebeffbff3ffffabffeeeg26/7g11/7bf3g20/7g13/b3ffffb",
  "3g10/bg10/bb7g20/7bg10/7bb3g33/bbg22/bbg16/bbg10/bbg11/bfffffbg211/7ffff7fff7f7g11/7ff",
  "f7f7fff7g11/7ff7fffff7ffffffff7ffffffff7g40/7g34/bbg14/bffb3ff3bb3g15/bffffffb7ffbbbff",
  "b7bf7fffffffbbbbffbffbbffffffffbfb7fbfff3fbfbfbg29/bg13/eg13/bfbffbbg16/bafffffafeffff",
  "fffefefefffffffefbfffefffeg14/beffffbafeg38/2fag14/bff2fffffffff6g19/3fffafaffffffffag",
  "23/3efbff6fffffbfffff7bfbg33/eeffffaebg11/efffbfbbffefeg17/bfffffaeffee6ffffff3ffbf3ff",
  "fffaaffffffffee66g41/bg14/aeeffffffffeffefffffffffeeefffffffffaafaffffffffefeefeeaeeff",
  "fefafeffeg20/ebffffeeeefffbaeg20/bff7fffffffff3fbff2befffffffff2ff3fffff3ffffeg10/7e7f",
  "ffff3fffbffffffefff2fefff63f3ffaffbg20/abebfffbeg25/bfffffffffefffeeefffffffffeffbbfff",
  "ffff7g12/bb32fffaf6fffffffe7e76fffffaf3fb7g14/bfbbg12/effbf3g167/7g17/6g17/77ffffeg10/",
  "e7ffffe7g10/e67fffef7g10/eg11/67fffffffffeeffffeeg33/efeg17/efffffeeg14/effffffffeffff",
  "eg23/efffffffffefeeg10/eg29/7g15/6g10/effefff7f76f67eg11/efeffffffffeg12/efef6ff6g15/e",
  "eeg14/7ee7g20/7ff7ff7g12/7e2ffffffff6fffbfffffff77g12/ebefffb3fffffeffffbfffffffff6fb3",
  "ffeffag14/6fffbfffefafffb2g23/7fffffffffeefffffe2ffffffff3fff3fffffff77g11/6fb6g10/eff",
  "f6e2ff3fff7f3bf3ffbffbbfffffff73fa6f7bff3fbfffbfffffff"]

/-- Packed bitset 52 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask52 : Nat := sunMask% [
  "g33/effeffeffffffffeg31/eg17/eg27/6feg37/bffffffffbffff7fbfffffffffbfffbg49/bbbg15/7ff",
  "7ff7fff7fffffff7ff7g20/bfffbf7g12/bag17/bfafffeg11/ef2fffafeffbffffbfffffafafeg21/ef7f",
  "ffefffffffff7fbg39/7ee6ffffffff7g31/efefffffff7ff66fffefeg19/7eefff7fef7g134/eg17/eg37",
  "/3g17/3ffffffff7g29/bffbg32/3bg10/7ff3g20/bg17/eag10/effffffbffag23/effbg14/bffbg22/bf",
  "ffbffffffffeg180/eg25/7fffeeg10/eg25/7g20/eeg54/7g14/3ff3g44/3fff3g19/7g344/bg17/e7ffb",
  "bffffeeg11/bf3g15/bbffffef6ffffbg15/effeffbff3ffffffffeeeg39/bf3g34/bfffffbbg10/bg10/b",
  "bg36/bg33/bbg22/bbg16/bbg10/bbg17/bg216/7fffff7g36/7fffff7g58/7g35/bg14/bffbbfffff3g22",
  "/b7ffffbffbfff7g29/7fffff7g190/ag14/bffafffffffffeg19/bfffbfbffffffffeg23/7eg16/7g37/e",
  "ffffaebg11/efffbffbffefeg23/bfffeefffffff3ffbg17/ee67g41/bg14/eeeffffffffeffefffffffff",
  "eeg11/afag15/bfffffefag25/eg13/aeg20/bg17/6fefffffffffaffbg40/efffeffffffffbg34/eg39/e",
  "eefffffffffeffbbfffffff7g12/bbf7fffef6fffffffffe76fffffafbfbg36/3g471/eg10/effeffffff6",
  "f6g13/efeg21/efeg20/eeeg14/7eeg27/7g13/e3ffffffff7fffbfffffff7g13/eg17/bg33/7fffbfffff",
  "ffffb3g33/eeffffffbffffffff3fff7g23/6g15/efff3fff7fbbfbg14/7ffe6f7bg16/"]

/-- Packed bitset 53 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask53 : Nat := sunMask% [
  "g33/effeffeffffffffeg31/effffffeg10/eg27/7g39/bffffffffbffff7fbfffffffffbfffbg49/bfbg2",
  "1/7fff7g31/bg17/ebbg17/bfffefeg11/efffffaffffbbfffffffffafag29/eg11/bg21/bg18/aeag40/e",
  "beffbfafffffeefffefag25/bfefbg44/bfbg105/ef7g34/bbg17/3g28/bg11/bbffffbffffff3g21/bg34",
  "/bg12/bffffeag10/efffffffffag26/bg14/bg25/bfffbffffffffag180/eg29/eeg10/eg12/eg104/3ff",
  "3g44/3fff3ffffbg364/eg12/e7ffbbffffeeg11/bfbg15/bbffffef6ffffbg33/eeeg26/7g11/7bf3g20/",
  "7g13/bfffffb3g10/bg33/7g11/7bf3g75/bg11/bg241/7g101/7g35/bg14/bffb3ffbff3g22/bfffbfbff",
  "bfff7g71/bg27/bfbffbbg16/bafffffefefffffffffefefffffffffbg22/beg46/afag14/bg36/afaffff",
  "ffffeg29/6g11/7bfbg39/bebg11/efffbffbg22/bfffffafffeefffffff3ffff3g60/bg14/eeeffffffff",
  "effefffffffffeeg11/afaffffffffefeefffbfffffefag25/eg13/aeg20/bg29/ag47/ag69/bg13/eeeff",
  "fffffffeffbbg27/efefffffffefe7ffffffafbg36/bf3g471/eg10/effeffffffff6feg22/eg12/efff7f",
  "f7g32/7ee7g40/e2g12/bg21/efffffb3fffffeffffbg11/b3g34/b2g33/eeffffffbffffffff3g42/efef",
  "f3g29/7bg16/"]

/-- Packed bitset 54 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask54 : Nat := sunMask% [
  "g33/effeffeffffffffeg12/7g18/effffffeffffffff7feg67/bg15/bg13/bfffff7g45/bg25/7g31/bg1",
  "8/bbfffffffff7fffffffffbg15/efafffafeffbbfff3fff7fafafeg27/efffffffff7fbg21/bg18/aeaff",
  "ffffffbffffffffbg23/bfffbfafffffeefffefag27/efbg70/bg83/eg34/bbg17/bg28/bg11/bbffffbff",
  "fffbbfffffbg15/bg10/7ffbg20/bg29/afffffffffeg41/bg11/bg17/bg189/eg25/7fffeefffffffffee",
  "g12/eg12/7g91/3ffbg44/3fff3ffffbg364/eg12/e7ffbfffffeeg11/bfbg15/bg18/eeg14/bg11/eeeg4",
  "1/bg34/bg17/bg34/bg13/bg33/bbg40/bbg29/bg238/7g140/bff3ff3g26/bffffffff7g71/bg13/eg13/",
  "bfbffbg17/bafffffefefffffffefefeg13/efffeg14/beg48/ag14/bffbg29/bfffffaffffffffag41/7g",
  "42/aebg11/efffbfbbg22/bfffffafffeefffffff7ffffbfffffeg54/bg14/eeeffffffffeffefffffffff",
  "eeg10/eafaffffffffefeefeeaeefffefag39/aeg20/bg19/efffffffffag25/eg10/bg10/bfefffffffff",
  "eg31/eg25/bg13/eeefffffffffeffbbg37/efefffffffbfffbg36/bg363/effffffffeg98/6g10/effeff",
  "ffffff67eg22/eg12/eg39/7eeg41/eeg21/7g12/efffffbbfffffeg16/bbfffffag28/bag33/eeffffffb",
  "ffffffff3g11/7g12/eg17/eeaff3g11/bffbg15/bg16/"]

/-- Packed bitset 55 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask55 : Nat := sunMask% [
  "g33/6ffeffeffffffffeffffffff7fff7g18/eg15/7feg27/6feg54/7g18/7g64/7ffffff7g10/7g26/7ff",
  "fffffeg15/7fff7fffffffeg13/ef6fffeg15/efefeff7g17/7ffff6fefffffffff7g26/7g15/ee6g17/eg",
  "35/66fffef6g27/ef7g68/7f6g35/eg14/eg11/77f7g14/7ffeg35/7g17/7g23/7g50/7g11/7ff7g50/eff",
  "fffffffeg116/eg59/efeg47/eg23/7g10/eg24/77fffeeg10/eg25/7g76/7g23/7g17/77g19/7fff7g19/",
  "7g348/eeg12/e7fffffffffeg13/7g34/eeg27/eeg467/7fffff7g11/7fff7f7g15/7g67/7g57/7ff7g35/",
  "7g35/7g190/eg17/6g44/eg41/7g42/eeg12/efffffffffefeg27/ee6ffffff7g10/eeg10/77g56/eeefff",
  "fffffeffefffffffffeeeg10/efeg21/efeg25/eg13/eeg50/eg47/eg83/eeefffffffffeg33/7fffffffe",
  "fe76fffffff7g38/7g167/7g17/7g18/7g15/e7ffffeg11/e77fffef7g39/eg184/6g10/effefff7g18/eg",
  "23/eg39/7feg24/7g16/e7g21/7g12/eg90/7fffffffffeefffffe6g12/7ffffffff7g11/7ff6g14/ee6g3",
  "6/7g13/"]

/-- Packed bitset 56 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask56 : Nat := sunMask% [
  "88afff0f3fff80ff0f0fff0fffffffff2f0f822f0f902f8fc8af0fffffff006f0ff06f0f112f0f002f9f8f",
  "ff8fffffff88bfag13/01g10/2f2f0f1fffff0f2fff337fff597fff99df9f115f3f135f1f3fff9f9bdf9ff",
  "fffffd55f1f19dfff117f3ff1ff1f555f5f515fff9ddfbf555fff555f7g13/1f7f1f355f1f115f1f3fffff",
  "1f5fffa00fff302fffe0ff2f200f3f222f2f2f2fffffffffa2ff2fe00f2f200fff226f2ff8cfaf390f2f31",
  "1f3ffffffffccfef201f6g13/200f2f220f2f200faff3ffff2f2fff020fff00afff809f0fffffff040f0f2",
  "f6f4fca8f9f882f0ff22f2f0f0fff012f0ff1ff5f11ff1f200f1fccdfffffffff081f2g13/020f2f511f1f",
  "22ff2f13ffff0f0ffff80fff086fff889f8f4c4feg11/cf0a0f8f882f8ff80f8f08ffff083f8ffa4f8ffff",
  "fff191fff88df8ffc4fcf283fag13/280f8f080f8f191f9f3fffff0f0fffbaffff337fffbfffbfffffff32",
  "7f2f3fff3f767f6fb37f2ff27f2f777fff327f2fff7f6fbbffaf367f3ffbffbf767fff327f6g19/727fff3",
  "37f6f33ffff3f7fff8c8fffffffff8c9fcfaccf9fafafffafaf8f8e8f8ffcaf8fcf8f8f8c8ffffcaf8ffcc",
  "f8f9d8f9ffddf9ffddfffccffdf8d9fbg13/ccaf8f8c8f8f8c8fafdfffff8f8fff0a0fff4c6fffa89f0f08",
  "ff0f080f1fff2f0f1f1f1fffffffff0f0ff80fff086f8ff85f0f0bff0f081f1fffffff5d7f5f481f2g13/0",
  "80f8fffffff3b3f3f1bffff0f4fff202fff102fffffffff2a2f2f222f2fffffff820f0f802f4fe00f0f888",
  "fff04ff0ffc4f4f010f0fffffff89dfcff44fff001f2g13/831f0f400f0f010f4f13ffff2f0fff8f8fff9f",
  "bfff8f9fff8f8f8f8f8f8fafaf8f8f8f8fafaf9fff8f8f8g13/cf8fffffff8fff9f8fff8fcfcfcg19/8f8f",
  "9f8f8fff8f8f9f9fffff8f8ffff19ffff33ffff19ffff11f3ff3ffbfff3f1ffb3f1ff9bf9ff15f1ffb9fff",
  "f13f1fff5f1ff11f1ff15f1ffddfbff5df5ff15f3g14/11f1ff11f1ff99f9ff3ffffff5fff0f8fff4f6fff",
  "8f9f0f1f1f1f0f2f0f3f6fcf0f1f0f9f3f1fcf0f0f0f1fff0f2f2fff4f0f0f0f0f0f0fffffdf8fcfff4f1f",
  "9f7g13/2f2f3f0f0f0fcf8f8f9fffff0f1fff000ffff0afff80bf0f000f0f800f0fafff8f020f1f802f0fc",
  "00f0f000fff002faff3ff4f811f0ff00f1f88df8f444f6f081f6g13/111f1f889f8f81ff0f13g10/101fff",
  "14afff98df8ff44f4f124f0f3f6f2f520f2f913f1fdc8f8f100ffff42f0ff24f0f110f0f900f5fb9dfff75",
  "4f4f101g15/322f2f3f2f2f722f3f13ffff5f4fffff8fff8fafff8f9f8fffffffafffafffaf8f8f8f8f8fa",
  "fffdf8f8f8f9fff8faf8fffff8f8f8f8fbf9f9f8fdf8fcfefcf8f9fag13/afbfaf8fff8f8f8fcfbfffff8f",
  "8fffffffff0fffff80fffff0ff0ff1ff0f3fff1g14/0ff8f00ffff00ff0fffff4f2bff2f1fffff88ff8f44",
  "ff4f01ff2g13/00ff0f88ff8f0fff0f13ffff4ffffff06g10/09fcffffffff00fcfff3fdffa0fcff62fcff",
  "11fdff44ffff02fcfff4fcff30fcff88fdfffdfdff54fcff19feg14/00fcff00fcff22feff3ffffff2fff1",
  "f4fff1f2fffffbf2f110f8ff10f0f3f2f0fffffff91bf1fd10f2f110fff1dff0ff14f0f110f4f998f9f99d",
  "f9fd54f4f111f2g13/110f0f11ff0f110f0f13g11/80fff5f7fff889f8f080f8f880f8fafff8f8a8f8f882",
  "f8ff90f8f080g10/84f8f09ff8f988f9fccffcf4c4fcf2a7g15/080f8fffffff080f8f5fffffff1fffc45f",
  "ff803fff849f4f001f5f311f5f2f7f6f021f4f80ff4fc65f4g14/05f4f091f4f801f5f88dfcf555f5fccdf",
  "eg13/233f6f1f1f5f989fcf17ffff0f1fff10afff182fffb2bf2f102f0f103f0f3f2f0f122f0fb2afffd13",
  "f1f98afff182f0fff6f0f55ef6f102f3f98ff8fffffff103f6g13/3f2fag13/13ffff1f2fff888fffcceff",
  "f88df8f888f8fa88f8fffffff8a8f8f88af8fc8cf8faaefff88afaff9cf8f999f8f888f9f8cdf8fcccfdfa",
  "fbfag19/89cf8f888f8f9bffffcf8ffff13fffffffffd5ff5f957f1f133f1f7fff7f1f3f1fd57f5ff17f1f",
  "5fbfff113f9ff17f1f113f1f113f5f99ff9f557f5f9bbg15/913f1f313f1f11ff1fffffffff3fff100fff1",
  "22fff909f5f50ff0fffffff7fff4f130f0fb0af0fd00f0f900fff142f2ff0cf0f310f0f118fff98df8ff44",
  "f4f311f3g13/100f0f180f8f9f8f8fffffff1f0fff88fffff0ffff80ff0f00ff0f00ffff2fff1f82ff0f82",
  "ff0fd1ff1faaffff10ff1ff2ffaf11ff0f0fff1f98ff8fc4ff4f00ff6g13/c9ff8f08ff0f11ff9f53ffff2",
  "fffff011fff013fffffffff050f0f0f0f4f2f2f4f034f0f81af0fcd6f4f011fff012f0ff54f0f032f0f010",
  "f1fffdf9f4f4f6f05ff2g13/454f4fffffff110f0fffffffff0fff2f2fff993fffffffff4a2f0f482f0fff",
  "2f1ffa2f0f882fffe82f0f082ffff93f3ff86f0f2b2f2f082f1facff8f6c6f4f2c3f2g13/88af8f482f1f1",
  "93f3f1bffffff2fff8f8fffffffffa09f0ff80f0ff00f0f6f2g10/02f1ff22f6f001g10/06f0f898f8f888",
  "f9f99dfcfffffff001f2g13/513f1f0f1f0f002f0fffffff6f6fff111fff113fff919f9f111f9f139fff7f",
  "7fff13ff1f913f9ff31f5f111fff113f1ff15f1f115f3ffffffff9df9fdddfdf33ff3g13/111f1ffffffff",
  "11fbf9bffffff9ffff11ffff02ffff09ffff00f0ff00f0fff2f0ffe8faff9bf8ff80f0ffffffff0ff0ff04",
  "f0ffffffff11f1ffaffbff44f4ff01g16/22f2ff00f0ff0ff0ff3g10/"]

/-- Packed bitset 57 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask57 : Nat := sunMask% [
  "88afff0f2fff80bf0f0fff0fffffffff2f0f022f0f802f0fc02f0fffffff002f0ff06f0f012f0f002f1f8f",
  "ff8fffffff88bfag13/00g10/0f2f0f13ffff0f2fff337fff117fff99df9f115f1f115f1f3fff1f9bdf9ff",
  "fffffd15f1f115fff117f1ff1ff1f555f5f115fff99df9f555fff555f7g13/1f5f1f115f1f115f1f3fffff",
  "1f5fff200fff202fffa0ff2f200f2f222f2f2f2fffffffffa0ff2fe00f2f200fff202f2ff8cfaf210f2f31",
  "1f3ffffffffccfef201f2g13/200f2f200f2f200f2ff3ffff2f2fff000fff002fff809f0fffffff000f0f2",
  "f2f0f8a8f8f802f0fe22f2f0f0fff002f0ff1ff1f11ff1f000f1fccdfffffffff001f2g13/000f0f111f1f",
  "22ff2f13ffff0f0ffff80fff082fff889f8f4c4fcg11/cf0a0f8f882f8ff80f8f08ffff082f8ff84f8ffff",
  "fff191fff88df8ffc4fcf081fag13/080f8f080f8f191f9f3fffff0f0fffbaffff337fffbfffafffffff32",
  "7f2f3fff2f767f6fb27f2ff27f2f777fff327f2fff7f2fbbffaf327f3fbbffbf767fff327f2g19/327fff3",
  "27f2f33ffff3f7fff8c8fffffffff8c9f8f8c8f8fafafffafaf8f8e8f8ffcaf8fcf8f8f8c8ffffcaf8ffcc",
  "f8f8d8f8ffd9f9ffcdfffccffcf8c9fag13/8c8f8f8c8f8f8c8f8f9fffff8f8fff080fff4c6fff889f0f08",
  "ff0f080f0fff2f0f1b1f1fffffffff0f0ff80fff082f0ff84f0f09ff0f080f1fffffff5d5f5f081f2g13/0",
  "80f0fffffff3b3f3f1bffff0f0fff000fff002fffffffff222f2f222f2fffffff020f0f802f0fc00f0f888",
  "fff00ff0ff44f4f010f0fffffff88df8ff44fff001f2g13/000f0f000f0f000f0f13ffff0f0fff8f8fff9f",
  "bfff8f9fff8f8f8f8f8f8fafaf8f8f8f8f8faf8fff8f8f8g13/cf8fffffff8fff9f8fff8fcfcfcg19/8f8f",
  "8f8f8fff8f8f8f9fffff8f8ffff11ffff13ffff19ffff11f1ff3ff3fff3f1ff31f1ff9bf9ff11f1ff99fff",
  "f13f1fff5f1ff11f1ff11f1ff9df9ff55f5ff11f3g14/11f1ff11f1ff99f9ff3ffffff1fff0f0fff4f6fff",
  "8f9f0f1f1f1f0f0f0f2f2f0f0f0f0f9f3f1fcf0f0f0f0fff0f2f0fff4f0f0f0f0f0f0fffffdf8f4fff4f1f",
  "1f3g13/2f2f2f0f0f0f8f8f8f1fffff0f0fff000ffff02fff809f0f000f0f000f0fafff8f020f0f802f0fc",
  "00f0f000fff002f0ff0ff0f010f0ff00f1f88df8f444f4f001f2g13/111f1f888f8f00ff0f13g10/100fff",
  "102fff989f8ff44f4f100f0f3f2f0f120f0f913f1fd88f8f100ffff02f0ff04f0f110f0f100f1f98dfff54",
  "4f4f101g15/322f2f3f2f2f322f2f13ffff5f4fffff8fff8fafff8f9f8fffffffafffafffaf8f8f8f8f8fa",
  "fffcf8f8f8f8fff8faf8fffff8f8f8f8f9f9f9f8fdf8fcfcfcf8f9fag13/afafaf8fff8f8f8f8fbfffff8f",
  "8fffffffff0fffff80fffff0ff0ff0ff0f3fff1g14/0ff0f00ffff00ff0fffff0f23ff2f1fffff88ff8f44",
  "ff4f00ff2g13/00ff0f88ff8f0fff0f13ffff4ffffff00g10/09fcffffffff00fcfff3fdff20fcff02fcff",
  "11fdff44ffff02fcfff4fcff10fcff88fdfffdfdff44fcff01feg14/00fcff00fcff22feff3ffffff2fff1",
  "f0fff1f2fffbfbf2f110f0ff10f0f3f2f0fffffff913f1fd10f0f110fff11ff0ff14f0f110f0f998f9f99d",
  "f9f554f4f111f2g13/110f0f11ff0f110f0f13g11/80fff5f7fff889f8f080f8f080f8f2fff8f8a8f8f882",
  "f8ff80f8f080g10/84f8f09ff8f888f9fccffcf4c4fcf2a3g15/080f8fffffff080f8f5fffffff0fff445f",
  "ff003fff809f4f001f4f111f5f2f3f6f021f4f80ff4fc45f4g14/05f4f011f4f001f5f88dfcf555f5fccdf",
  "eg13/223f6f1f1f5f889fcf13ffff0f1fff102fff102fffb2bf2f102f0f102f0f3f2f0f122f0fb22fffd13",
  "f1f98afff102f0fff6f0f556f4f102f1f98ff8fffffff103f2g13/3f2f2g13/13ffff1f2fff888fffcceff",
  "f889f8f888f8f888f8fffffff8a8f8f88af8fc88f8faaafff88af8ff8cf8f898f8f888f9f88df8fcccfcfa",
  "fbfag19/888f8f888f8f9bffff8f8ffff13fffffffffd5ff5f113f1f113f1f3fff3f1f3f1fd57f5fd13f1f",
  "1f3fff113f1ff17f1f113f1f113f1f99ff9f557f5f99bg15/113f1f113f1f11ff1fffffffff3fff100fff1",
  "02fff909f0f10ff0fffffff7fff4f120f0f902f0fd00f0f100fff102f0ff04f0f110f0f100fff98df8ff44",
  "f4f111f3g13/100f0f100f0f9f8f8fffffff1f0fff88fffff0ffff80ff0f00ff0f00ffff2fff0f02ff0f80",
  "ff0fd1ff1faaffff00ff0ff2ff2f01ff0f0fff1f88ff8f44ff4f00ff2g13/88ff8f00ff0f11ff1f13ffff0",
  "fffff010fff012fffffffff010f0f0f0f0f2f2f0f030f0f812f0fc54f4f010fff012f0ff14f0f010f0f010",
  "f1fffdf9f4f4f4f01ff2g13/454f4fffffff010f0fffffffff0fff2f2fff193fffffffff082f0f082f0fff",
  "2f0ffa2f0f882fffc82f0f082ffff93f1ff86f0f2b2f2f082f1f88ff8f4c6f4f083f2g13/88af8f082f0f1",
  "93f1f1bffffff2fff8f8fffffffff809f0ff00f0ff00f0f2f2g10/02f0fe22f2f000g10/04f0f898f8f888",
  "f9f88df8fffffff001f2g13/111f1f0f0f0f000f0fffffff2f2fff111fff113fff919f1f111f1f111fff7f",
  "7fff13ff1f913f1fd11f1f111fff113f1ff15f1f111f1ffffffff9df9fdddfdf33ff3g13/111f1ffffffff",
  "11f1f9bffff9f9ffff11ffff02ffff09ffff00f0ff00f0fff2f0ffa8f8ff8af8ff00f0ffffffff0ff0ff04",
  "f0ffffffff11f1ffaffaff44f4ff01g16/22f2ff00f0ff0ff0ff3g10/"]

/-- Packed bitset 58 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask58 : Nat := sunMask% [
  "g12/bdg20/bfb6ffbfbeffaffcg10/bfffaffcffffbfffffb4ffffffffag73/b7ffffbfff3fbfffbg19/bg",
  "12/7g20/bff77fffff7f7g13/bfff3fbf7f3ff77f7fffffffbg21/bg25/bfff3fffffffb7fffff7ff3ffff",
  "fffbfffffb7ffbg31/bfff3fffff3g43/eeffffefffffeeffffeeffeff6g11/7ff6g14/4ff7ffcg32/6fff",
  "ff7fe6ff7fffffffefffffffdg10/cdfeffedg16/edffffeffeffcfffffefffffcffeffeg11/ddfffffdfe",
  "fffdg34/ddg27/bg11/bfff2fbfff3g11/2ff6fffff7ffffb6ff2fffffffbfffffb6g11/7g35/7ff7fffff",
  "ffbg162/eg10/bg35/bg11/bfffffbeg58/bfffffbfbg22/e3f2fffffffb73f3fbfbf6ffeffffbebfffb7f",
  "f3fff7fffbf3g13/efff7fffff7f7g13/bfff3fff3f3fff7f7fffffffffbfffffdg11/dfffefffffefffaf",
  "ffffffffdfafeg11/eg23/efffbfffffeg29/bfffffffefdfffffffffefdg310/7ffffff1f7fbfffffbf1f",
  "7fbfbffff7ffffb79ffff73g11/1g16/75f7g19/bfff7ffffffff7ff7g25/bcdfafffffffbeff2fbf7f3ff",
  "71f2fbf3f3ffcffffb49ffff43fbfffffffbf3fffb43f7ffffffff55fffff5g15/bfff2fbf3f3ffe7f7g15",
  "/9g29/bfbfefffefefbg11/9fffefbfffffffffefffffff9fbfffdfbg35/bfeg29/affffff4g14/3g14/cf",
  "fffa5fffff4ffafffffffbg12/cffag11/7g13/bfffafffffffeg19/7g10/d9g10/dffefff3g13/eff5fff",
  "ff5fffffd3fefffffffff3ffffd9fffffdfffff7fffffdg19/efff3ffff77g11/bfffff7g13/eff7ffffff",
  "3f3fff3f3fffffffffbf3ffffffff7bfffffff2ff77fffff3g16/77fffff7f7g23/bff77f7g15/1g10/c9f",
  "fffc9ffffebfafffffbfffffffff3faffdfffffcg11/eg11/c9fbffdffefffffffff7g19/ag37/bdffffb4",
  "ffffbfff7fbfff7fffffffbeffeg20/cg10/b4ff7fbdfffff7ff7g19/bfff6g27/bg16/ebffffe3g10/63f",
  "2g14/ebg28/effafffffffff7f7g17/ag21/bg165/bdffffbfbf3fffff7fbf3fffff7f7fffffffffbfffb5",
  "3fbffdffffbfffffb53g11/7f7g23/3ffffffff5ff7fffffffffbfffffdfffffffffbc9ffffdg16/bfffaf",
  "bfbfbffdfffffc9g10/cdfffbf9fffff9fffbcdfag31/bfffbg13/bf9g16/efffff6fffffeffffffff7ff6",
  "ffeffeff6ff7g11/eff7ffeg17/effeff7ff7fffff7g17/efffff7ff7g16/bf5g15/efdfffafff6fbf7f7f",
  "a7df3fafff2fedffffa5ffffa57f2fffffffag27/7g17/6ffffffff77f7fffffffffdfffbg17/eefffffff",
  "f7ffffffffeff6faefffffcffffaefffffdfffffcffffafffffaffffffcffeffdff7fffff7g55/eedffffe",
  "dfffff5f6fef7g11/7f7ff6ffffe6g11/47fffffdffffcdfffffdg11/5f7g17/7fffffffe47f7fffffffef",
  "ffffff3g11/bfbfb7bfffbg11/b7ff3fbf3fffffffffb7bfffb73f7ff77fffbg15/bg25/bfff7ffffffff7",
  "7g17/9g10/ebfffffbffffcbfffffbffffebfffffbg16/dfffffcg11/ddffffeg12/dg23/bg21/"]

/-- Packed bitset 59 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask59 : Nat := sunMask% [
  "g34/bfffffbg26/dg11/7g83/7ffffffff3fffffbg32/7g20/bfff7g25/3fff7f3ff77g31/bg38/7fffff7",
  "ff3g14/7ffbg35/3fffff3g165/dg10/ddfeffeg17/eg17/efffffdffeffeg18/dg40/ddg43/2fffff3g26",
  "/6ff2g62/7g342/7f7g14/eg12/7fffff7g17/7g25/7fff7f7g21/dg11/dg13/ag11/eg41/bfffffeg29/b",
  "fffffffffdg11/dg317/5g11/7g23/7g11/5g82/ddfbg11/2fff7ffff73f2g20/63fbfffffffff3g17/7ff",
  "fffdg23/7f3ffe7g178/4g14/7g20/7fffff6g23/cffeg57/7g22/dffefff3g22/5ffffff3feg57/7ffff7",
  "7g34/7ffffff3fbfff3g31/bff77fffff3g71/5g10/d9fffffbfffffbfafffffbg20/dg26/bg35/bg44/4f",
  "fffffff7fffff7g32/dg11/7ff7ffdffffffff7g51/bg16/ebg16/63g17/bg83/bg185/bg17/bffff57fff",
  "fdg11/7g12/7f7g23/3g27/dg11/9ffffdg47/ddfffff9g10/cdfag35/bg15/9g149/dg17/dg34/dfffffd",
  "g78/dg40/effeg117/dffffedfffff5fefff7g34/4g18/dg11/dg19/7ffffffff47g303/"]

/-- Packed bitset 60 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask60 : Nat := sunMask% [
  "g162/bfffffbfff7fbfffbg53/bfffffffff7f7g17/3fbf7fbfff7g31/bg47/3g13/bfffbg35/3fffff3g5",
  "5/eeg26/7g53/7fffff7fefff7g26/effeffeg17/eg11/efffffefffffeffeffeg88/bg11/bfff6fffff3g",
  "14/eg10/beff2g73/bg173/bg47/bg65/bfffffbfbg22/e3fffffffffbf3f3g14/ebg11/7fffbf3g23/7f7",
  "g17/3fff3f3g15/bg43/eg13/eg23/efffbg35/bfffffffeg331/7g11/7g23/7g11/7g81/bfffafffffffb",
  "fff6fbf7fffff3f2g15/bfffff3fbfffffffbf3fffbg39/2fbf3f3fffff7g15/bg31/bfeg23/efbg19/bg4",
  "1/bfeg29/effffffeg14/7g19/effffffeffeg53/eg27/7g25/efff7g29/7feg57/7fffff7g17/7g29/3g3",
  "1/bfff7fffff7g23/7g29/7g43/eg89/eg43/beffffbfff7fffff7g43/bg67/bg16/efffffeg11/e3g17/b",
  "g41/7g41/bg165/bfffffffff7fffff7fbf3g17/bfffbf3fbfffffffbg45/3g21/bg15/beg22/bfffag14/",
  "ebg10/eg16/bfffbg31/bfffbg13/bg151/7g29/7g29/7g65/7g15/bg18/eg17/effeffffffffeffffeg17",
  "/afffffag77/eefffffeffffffff6fef7g16/effffeeg11/e7g29/7f7g17/7ffffffffeff7g159/bg10/eg",
  "11/ebfffffbffffebg28/eg76/"]

/-- Packed bitset 61 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask61 : Nat := sunMask% [
  "fbffff7g27/2ffbg14/bfffffff73ff2fffffff7bffff7fffbfffffbg25/7bg14/3g14/3g17/3ffffffff7",
  "fffffbg26/bfffff7g20/bff7fffff7ff7g17/3fffffbff7ff7g14/2afffbbffffe3ff3f3bffff6eef7f6f",
  "eg21/62afffa2ef2fffefff3bafff3fbf3ffffffffeefefa2bf6g13/aeef2fffaf3ff6bfffffffffbfafff",
  "77ffff77g16/6eef6f6fff6feeeg10/6ff7f6fefff67ef6ff7g10/7g18/effeg13/6eff6f7fffffefff7g1",
  "4/aafff7fffffaabfbf6eg16/2eag10/bffbf6affff2abfbffeg17/bffbfffffffaabfbg13/2aefbffffff",
  "fbfbfbfffffff3fefffbbffff3fffffbfffbfffffff7fff7f7fff3f7g12/bff3fffffff3bff3fffffffbbf",
  "fff7fff7fffffff7fffff3bff7g25/bg11/3g149/baffff7ffffffaffff3affff7g36/bfffffeffff3bfff",
  "f7g11/7ffffffbg16/3ag10/bg11/3fffff22afff33g10/6fffff6eef7fffffffb3bg15/eaafff2fff2ffe",
  "efffa3afffffffffbffffff6efff22bf6g13/bbff3f6fafafa7af7fffffffbfafffbfffffbg23/bfffbg17",
  "/bg25/bfffbfbfffbg25/bfffbfbfffffbfffbg308/7fffff3bffff6fffffeef7ffffffff2ag10/6ff7ff3",
  "affff2afeffffffff3bfffffbf7ffffffff7ff7ffeff6g17/7fffffeff7ff7g13/3bffff3ffffffbg10/7f",
  "efff3ffffffbg16/7fafffffafffffefff3bbfffbfafffffffff7fffff3bbg15/3bffff3fag23/afffefff",
  "ffffffbg11/efffbfefefag11/bfbfefbfffefffafffffffefafffffbfbfffffffefefefffbfag13/effff",
  "fefffafefag27/aafffffag10/bg23/eaffffbg11/bbg10/bg11/abg16/bbffffag24/7eg10/6g11/eefef",
  "fffffffeffeffffffff7fffff6fffffeefffffeffff7efffffeg10/7effff7ffeg14/eefefffefeff7eg11",
  "/efff3g13/bf3f33ffffffff7f3fbf3g14/bffbf73bfff3fff3ff7ffff77ffffbfbfbffffffff7ff7f33bf",
  "bg19/3fff3fb7bf3g14/ag10/aaffbfaaffffeeffefefffag14/bffbffag11/effffafffffbfffbfffffff",
  "eeffefbag16/aaffag26/6ffffb3ffffb6bf7f32ffff7fff7f3fff7f33bg13/7g14/6fffffbffffbfbf7fb",
  "fffff77ff7fffffeg13/3bff6ffffffffebfffffffff3fbffff2ag10/2bf3ff2ffffffff7fffaf2ff2afef",
  "fffffffbbfbffaeg11/effff7eg10/bffbffffffff2bf6g15/efag21/afffaaafffffffffaaffbfebg17/a",
  "afefffffffeeffffeaefffaaafafffffffbbbfffafag15/afbfag19/afefafaebfbg14/3g11/7ff7fbffff",
  "f7fff7f7fff7f3g12/3ff3f7ffffff3ffbff7ffff33ffff3fff7fbfffbf77fffffbg17/bff3g25/bfafffb",
  "fffffbebffffeg14/efbfafeffffffffebfbffeafffffbfbffeefffbfbfffbfafffbfffffffefefbfbg16/",
  "eefafbfafafbfafbfffffffbg149/23bfff33g10/27ffff6fefef6fefef23g10/efffff63ffffabafaffff",
  "fff77eg13/bf6fffffe7ffeg13/6fffefffffffb7ffbfffffffffafffbfbfffbbg11/bg12/bfbffbbg10/b",
  "bfbffbbg15/bbbfffbfffbfbfffbg11/bg21/bfbg15/bfffefefffffffffe6ff7ffefffffeff6f6g18/eff",
  "ff66g11/6efffefefffefeg16/6ff6g13/7fff7g19/7fefffb3bfff33ffffb3bfff33ffff7g11/33g11/3f",
  "f7f73bfff33bf3fffffff3g12/bffbg25/3bff3ffffffff7bfbfffffffffbffff3fffff3fffff2fffff2ff",
  "fffeefffffeffffeeg22/2fffffeeg16/bg11/7g17/aefffffeffff7g16/"]

/-- Packed bitset 62 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask62 : Nat := sunMask% [
  "g64/eg107/7fffffbg53/bg11/7g17/3fffffbg32/bff3g44/bff3ffffffffbffffbfffbg35/3fffff3g49",
  "/efffffeeeg10/effffffefffffeg51/efff7fffffffefff7g15/ag10/affbffeg17/eag10/bfffffaffff",
  "fabffffeg20/bfffffffffbg19/bg21/eg15/bfffbg11/7fffff3g25/bfff3g31/bg41/bg210/bg11/bg64",
  "/bfffffbfbg15/efffffeeff7fffffffbfbg15/eeafffbfff3ffeefffffag21/bfbf7g17/3fffbfbfffff7",
  "fffffffbfag37/bg47/bg35/bg470/bg16/bffffffbg18/afffffag10/bbfffbg17/bfbg21/bfbg23/ag29",
  "/bfffeg19/bfffefffag17/bg31/eg11/eg29/eefffffeg34/eg117/eg33/efffffeg59/eg11/eg35/bg23",
  "/bfffffffbg17/bg15/bfbg199/bfff7fbaffffffff7fffff7g32/efffffbffffbfffffbg33/6g19/bffff",
  "fffeg16/ag12/ef2ffaag16/aeg11/efffffeg13/bfffffffffbf7g17/ag21/ag165/bfffffffff7fffff7",
  "fbg24/bffbffffffffbffffbg39/7g25/bfag33/bfeg10/efffffeag10/eefffffbg21/bfbg21/bfffbfff",
  "efffffffffbg149/bg35/bbg17/bffffbbffbg79/bfbg16/bg12/bffffbbg10/bfffffbbg16/bbfffbg61/",
  "bg15/eefffffeffffffff6g20/effffeeg11/eefffffeg25/7g17/7g21/eg160/afffffafffffeffffffef",
  "fffeeg22/bfffffeg17/bg58/"]

/-- Packed bitset 63 in the quad geo8r10neg y certificate. -/
noncomputable def certificateQuadGeo8R10NegYMask63 : Nat := sunMask% [
  "ffffff7g53/7g17/7g35/7g57/7fffffbg53/bg29/7g31/bbffffffffbf3bffff6eefff6g25/affffeef7f",
  "ffeffffbafff3fbg34/eef3fffff7fffbfffffffffbfafffffffff7g17/eeff7fefffffeeeg10/effff6fe",
  "g21/7g35/7fff7f7fffffefff7g26/bfffffeg29/bfffffafffffeg35/bg52/7fffffbfffbfffffff7fff7",
  "f7fff3g25/7fff7g13/7fff7g13/3bff7g25/bg11/7g155/7g66/bffff7g18/bg16/7eg22/3g23/6fffff6",
  "eef7g25/eeefff6fff7fffffffffeg21/7fff7g17/7fffffffefef7fffffffffefffffffffbg71/bffffff",
  "fffbg29/bfffffffbfffbg605/bg15/bfffefag15/efbfffefffefffffffffafffffbg232/eefeffffffff",
  "eg17/efffffeefffffeg11/eg34/eeg11/eg11/eg19/bg11/7fbfff7g29/7g13/bg21/bg25/bfff3g164/b",
  "ffffbfffff7effff7fff7f3fff7g32/eg10/bfffffbg29/7fff6g19/3g24/eg12/ef3ffaeg10/bfffffag1",
  "2/efffffeg13/bg11/7g17/ag21/eg16/bffbfebg17/eefffffffffeeffffeaeffffeefeffffffffbbfffe",
  "fag17/bfbg25/eebg43/7f7fff7f7g17/7g23/7fff7g35/7g31/bg12/eg16/bfag10/eg17/eefffffbffff",
  "fag15/bg18/eefafffffffbfafbfffffffbg167/6fffffffffefffefff2bg10/effffffbffffefefefffff",
  "ffffeg39/7fffefffffffbfffbfffffffffafffffffffbbg41/bfffffbg17/bffffbfffffffffbg11/bg71",
  "/6g25/6eg11/eefffffefffefeg19/7g13/7fff7g19/7fefffffffff7g11/7fffff7g35/7g53/7g42/bg11",
  "/eg11/eg29/eg17/bg29/eg28/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R10NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R10NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R10NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R10NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R10NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R10NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R10NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R10NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R10NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R10NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R10NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R10NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R10NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R10NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R10NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo8R10NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo8R10NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo8R10NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo8R10NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo8R10NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo8R10NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo8R10NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo8R10NegYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo8R10NegYMask23
private noncomputable def m23 : Nat := certificateQuadGeo8R10NegYMask24
private noncomputable def m24 : Nat := certificateQuadGeo8R10NegYMask25
private noncomputable def m25 : Nat := certificateQuadGeo8R10NegYMask26
private noncomputable def m26 : Nat := certificateQuadGeo8R10NegYMask27
private noncomputable def m27 : Nat := certificateQuadGeo8R10NegYMask28
private noncomputable def m28 : Nat := certificateQuadGeo8R10NegYMask29
private noncomputable def m29 : Nat := certificateQuadGeo8R10NegYMask30
private noncomputable def m30 : Nat := certificateQuadGeo8R10NegYMask31
private noncomputable def m31 : Nat := certificateQuadGeo8R10NegYMask32
private noncomputable def m32 : Nat := certificateQuadGeo8R10NegYMask33
private noncomputable def m33 : Nat := certificateQuadGeo8R10NegYMask34
private noncomputable def m34 : Nat := certificateQuadGeo8R10NegYMask35
private noncomputable def m35 : Nat := certificateQuadGeo8R10NegYMask36
private noncomputable def m36 : Nat := certificateQuadGeo8R10NegYMask37
private noncomputable def m37 : Nat := certificateQuadGeo8R10NegYMask38
private noncomputable def m38 : Nat := certificateQuadGeo8R10NegYMask39
private noncomputable def m39 : Nat := certificateQuadGeo8R10NegYMask40
private noncomputable def m40 : Nat := certificateQuadGeo8R10NegYMask41
private noncomputable def m41 : Nat := certificateQuadGeo8R10NegYMask42
private noncomputable def m42 : Nat := certificateQuadGeo8R10NegYMask43
private noncomputable def m43 : Nat := certificateQuadGeo8R10NegYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo8R10NegYMask45
private noncomputable def m44 : Nat := certificateQuadGeo8R10NegYMask46
private noncomputable def m45 : Nat := certificateQuadGeo8R10NegYMask47
private noncomputable def m46 : Nat := certificateQuadGeo8R10NegYMask48
private noncomputable def m47 : Nat := certificateQuadGeo8R10NegYMask49
private noncomputable def m48 : Nat := certificateQuadGeo8R10NegYMask50
private noncomputable def m49 : Nat := certificateQuadGeo8R10NegYMask51
private noncomputable def m50 : Nat := certificateQuadGeo8R10NegYMask52
private noncomputable def m51 : Nat := certificateQuadGeo8R10NegYMask53
private noncomputable def m52 : Nat := certificateQuadGeo8R10NegYMask54
private noncomputable def m53 : Nat := certificateQuadGeo8R10NegYMask55
private noncomputable def m54 : Nat := (sunMask% ["g4320/"])
private noncomputable def m55 : Nat := (sunMask% ["g4320/"])
private noncomputable def m56 : Nat := certificateQuadGeo8R10NegYMask56
private noncomputable def m56c0 : Nat := certificateQuadGeo8R10NegYMask57
private noncomputable def m57 : Nat := certificateQuadGeo8R10NegYMask58
private noncomputable def m58 : Nat := certificateQuadGeo8R10NegYMask59
private noncomputable def m59 : Nat := certificateQuadGeo8R10NegYMask60
private noncomputable def m60 : Nat := (sunMask% ["g4320/"])
private noncomputable def m61 : Nat := (sunMask% ["g4320/"])
private noncomputable def m62 : Nat := certificateQuadGeo8R10NegYMask61
private noncomputable def m63 : Nat := certificateQuadGeo8R10NegYMask62
private noncomputable def m64 : Nat := certificateQuadGeo8R10NegYMask63
private noncomputable def m65 : Nat := (sunMask% ["g4320/"])
private noncomputable def m66 : Nat := (sunMask% ["g4320/"])
private noncomputable def m67 : Nat := (sunMask% ["g4320/"])
private noncomputable def m68 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [41, 102994, 52530, 66879, 157742, 69637, 9990, 48813, 66776, 94223, 239547, 201, 49221, 45185,
    69811, 78926, 220091, 180173, 63175, 111537, 94299, 301592, 285629, 34697, 157826, 268024,
    94085, 100663, 52581, 63136, 293776, 346, 10186, 68311, 44637, 157871, 43715, 112127, 287201,
    138733, 129754, 53608, 221352, 79471, 293182, 193440, 79400, 27864, 221964, 10561, 53520,
    291494, 150355, 322201, 61690, 280966, 327124, 291477, 112159, 10894, 139320, 108829, 242274,
    385134, 42606, 123129, 269932, 217582, 300189, 107804, 317100, 357138, 52728, 109356, 46095,
    45855, 10731, 115486, 107105, 310725, 147136, 319307, 179236, 43817, 300270, 163352, 112140,
    95466, 103488, 266853, 35882, 35062, 79949, 115801, 259361, 80279, 210910, 163881, 266477,
    286842, 64914, 63301, 36040, 109464, 61803, 123523, 101631, 280362, 64395, 94996, 112497,
    107966, 63683, 111843, 49976, 28278, 53961, 108754, 68535, 28604, 12112, 70779, 140026, 94622,
    150971, 11059, 64782, 52809, 27937, 136412, 63277, 12035, 44104, 294010, 35078, 1299, 95509,
    150608, 208243, 80561, 52895, 222844, 400881, 167073, 67413, 313064, 164111, 103705, 261401,
    151556, 67449, 223634, 130210, 46859, 127698, 12610, 200791, 293230, 378819, 112618, 222717,
    247847, 272584, 12768, 343372, 95747, 221166, 159115, 82113, 128790, 2264, 242412, 82252,
    268304, 164120, 3018, 170184, 160913, 151497, 83039, 73057, 149158, 167352, 36334, 124973,
    254978, 209189, 317661, 54977, 311628, 140722, 65138, 4250, 113194, 82662, 379425, 409849,
    149276, 304878, 48313, 140874, 300700, 153360, 281060, 303975, 28741, 180525, 188315, 104641,
    12712, 170145, 188248, 3826, 236481, 104793, 375453, 254906, 250201, 13589, 82853, 200927,
    284807, 200948, 67344, 206323, 114996, 285695, 12890, 2662, 180596, 36251, 112680, 71699,
    161440, 108003, 261572, 166255, 299413, 116302, 82097, 361565, 13132, 261225, 304038, 261382,
    123631, 187762, 223309, 71457, 139409, 149951, 54959, 80891, 250326, 138762, 400913, 143158,
    211934, 29899, 164492, 317824, 131662, 16481, 268346, 153156, 378835, 389146, 261963, 102031,
    83180, 242435, 189769, 151689, 72383, 123396, 282697, 312692, 223006, 111926, 212009, 170853,
    229711, 55854, 244066, 159328, 50940, 250355, 29993, 84764, 109859, 190151, 130892, 107495,
    222287, 53110, 43204, 105024, 136850, 105604, 15439, 113379, 82685, 5572, 46539, 144127,
    331675, 310256, 85071, 229796, 255953, 282252, 320114, 162344, 4893, 38458, 201463, 285454,
    50377, 279426, 223512, 84301, 153087, 97281, 107306, 103421, 13462, 97376, 112633, 97403,
    80804, 160888, 123303, 71544, 111371, 81831, 300395, 186375, 201623, 179437, 169253, 322567,
    63245, 208286, 360508, 357155, 137100, 171143, 168596, 159207, 176096, 95974, 273019, 229690,
    31208, 115064, 357179, 170317, 290916, 244315, 143934, 262020, 55714, 65383, 325287, 402660,
    243867, 143348, 74423, 181388, 149204, 116949, 4348, 294795, 179522, 288308, 16912, 105599,
    31351, 212575, 113264, 367382, 139488, 242191, 280511, 105684, 44902, 344142, 170463, 84948,
    272945, 267121, 291708, 147512, 132303, 56063, 315109, 162022, 313134, 412513, 241077, 123909,
    163272, 63658, 171113, 363941, 188566, 5024, 55537, 17712, 30574, 84217, 153034, 206189,
    350943, 97204, 206211, 74239, 98407, 269991, 266899, 125713, 49732, 185805, 304675, 163867,
    43041, 49765, 36307, 17833, 299516, 112725, 151637, 389400, 50697, 282669, 348682, 43172,
    116502, 40907, 300491, 152475, 236854, 151737, 229964, 170897, 300534, 249534, 149254, 132151,
    206680]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [85026, 152773, 294370, 294385, 126397, 241439, 208332, 228141, 248661, 335766, 171589, 171627,
    243214, 196838, 145000, 292578, 402731, 262698, 310606, 341422, 213247, 410767, 313251,
    362619, 315816, 18871, 335849, 315142, 372586, 357933, 402760, 234036, 383602, 392974, 201857,
    317910, 255070, 201914, 320837, 213401, 310630, 86715, 69113, 56943, 206934, 256276, 6143,
    290409, 274309, 401069, 86767, 188679, 351164, 378976, 108512, 312315, 331881, 171740, 86904,
    258651, 419387, 148170, 305491, 235797, 145617, 195546, 383211, 145691, 47294, 138013, 133848,
    194578, 423215, 202622, 237839, 337216, 208348, 296058, 323328, 327768, 171938, 230816,
    253754, 87616, 87664, 172082, 389491, 150016, 245122, 352524, 392211, 424816, 167703, 47390,
    320901, 98945, 427284, 224399, 412529, 363902, 355804, 396134, 379930, 306065, 389252, 352597,
    179655, 399785, 74882, 106248, 413185, 128078, 416430, 362852, 417117, 323611, 430379, 411325,
    57883, 339740, 154035, 344906, 424842, 7112, 88215, 362937, 407940, 119326, 7167, 344943,
    388496, 331173, 338725, 88685, 159807, 269193, 192027, 154456, 41756, 234344, 21578, 330074,
    58535, 420403, 395304, 21716, 21785, 275344, 275361, 426649, 395794, 275407, 172819, 202934,
    361961, 252185, 76115, 354231, 76143, 334783, 76170, 313942, 417277, 339116, 393925, 99320,
    314027, 22774, 339148, 424700, 283811, 360840, 22797, 353010, 257309, 306937, 227449, 339186,
    215303, 90041, 8416, 162669, 328584, 90179, 177752, 22988, 340249, 293599, 297162, 399124,
    348296, 429115, 23165, 369502, 411892, 242256, 347469, 416968, 128332, 314154, 110964, 394995,
    405127, 386536, 284025, 188970, 357067, 343742, 192717, 47628, 356332, 347548, 215663, 269249,
    41921, 174059, 333013, 386889, 429140, 184389, 289526, 307254, 156051, 276387, 365295, 9240,
    162740, 23773, 349544, 377741, 349607, 429154, 90892, 360129, 403564, 321104, 349646, 381139,
    339520, 420596, 156534, 333227, 404577, 106677, 271440, 174652, 410547, 216298, 77438, 307850,
    77472, 432908, 9910, 384275, 429172, 385847, 421497, 219614, 401696, 391984, 134295, 302417,
    121861, 146308, 134364, 111113, 265222, 216487, 77781, 238594, 303516, 400288, 77839, 156879,
    342703, 373671, 413936, 141504, 77998, 388995, 318912, 227573, 129428, 216577, 384778, 324619,
    280051, 225891, 290661, 235382, 174992, 238751, 25072, 52042, 259958, 134741, 342776, 386957,
    386171, 257942, 92453, 308159, 326599, 227643, 252397, 368221, 242066, 156919, 188042, 271241,
    285903, 291177, 134878, 62844, 258081, 318978, 386262, 78358, 259025, 25534, 92591, 122369,
    333362, 409755, 285377, 405001, 238952, 405236, 260002, 185339, 301461, 378683, 235940,
    324808, 66142, 411763, 233022, 375569, 403946, 217012, 424979, 429186, 62904, 368263, 383181,
    314717, 317442, 330708, 149788, 146793, 135426, 165758, 416242, 269577, 366950, 379382,
    165793, 221950, 66264, 429207, 420870, 308733, 314787, 387118, 375597, 353697, 423476, 124359,
    329597, 147087, 157562, 371120, 258374]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [48101, 315665, 26601, 37510, 108705, 37543, 100653, 26627, 269869, 78906, 157810, 94224,
    150257, 27257, 53431, 10053, 266336, 48478, 124440, 123048, 226448, 43595, 123060, 260681,
    260689, 397, 94014, 94198, 34794, 115404, 269597, 44580, 44566, 49251, 34745, 94458, 26768,
    42766, 10491, 61605, 93986, 100847, 157882, 285, 42951, 124499, 10393, 26849, 293748, 157951,
    448, 27168, 39118, 284623, 35439, 44556, 139964, 157798, 126940, 69862, 243576, 49127, 48239,
    103360, 42974, 312825, 94016, 100677, 178917, 107124, 196422, 284627, 27570, 175717, 186887,
    151066, 1638, 163770, 42741, 302306, 139906, 289948, 129868, 198452, 196009, 150400, 39319,
    34671, 529, 10779, 129967, 261048, 158125, 70851, 227850, 64468, 53976, 101543, 107982,
    112368, 310175, 222547, 117973, 12304, 49576, 260868, 101588, 46703, 115766, 63323, 208176,
    142925, 209452, 140225, 211842, 199900, 44194, 30930, 291568, 45869, 35022, 28048, 260920,
    44019, 368545, 104534, 49892, 28372, 79627, 48908, 11828, 1833, 299013, 115833, 266641, 38989,
    95534, 1698, 150636, 37979, 81634, 272517, 96211, 29400, 96227, 322520, 112945, 2471, 288144,
    46791, 400381, 2786, 13012, 50060, 277941, 2973, 71881, 5331, 54448, 38307, 95886, 187104,
    209560, 181290, 66530, 206586, 29856, 239855, 261940, 140687, 304460, 262039, 125868, 17949,
    236691, 351922, 300506, 163579, 337412, 62017, 272089, 61750, 128638, 150786, 80510, 268251,
    158394, 34849, 11037, 125779, 53902, 61771, 357750, 220405, 80965, 97353, 130110, 109675,
    149151, 247117, 299192, 252802, 242011, 2556, 2765, 44166, 291543, 55672, 266994, 112473,
    304019, 300613, 105343, 220810, 373565, 30980, 229369, 73076, 304073, 253536, 316689, 65356,
    266780, 161562, 233724, 72219, 303242, 280473, 180850, 300445, 162158, 211951, 31191, 29942,
    123720, 322613, 261970, 73344, 48548, 5375, 175933, 105435, 167464, 236826, 319381, 236684,
    143387, 255905, 130787, 97930, 229946, 113174, 171162, 255758, 280829, 15233, 164598, 18010,
    73636, 16801, 152496, 322777, 344126, 84768, 16882, 72535, 132031, 84839, 197661, 180992,
    16960, 194240, 63411, 408416, 170976, 178338, 82695, 66619, 241405, 312993, 212592, 131151,
    41186, 39819, 282596, 152945, 85414, 47136, 97153, 51193, 132742, 17729, 85533, 72730, 84233,
    200761, 5263, 74580, 168974, 84334, 98588, 326540, 191018, 65800, 56732, 227009, 428321,
    86491, 148138, 285029, 6285, 425528, 235784, 133537, 202198, 67700, 259304, 110606, 422577,
    430675, 194663, 395957, 207306, 114449, 173421, 418132, 316794, 120419, 302218, 394413,
    184071, 343569, 363326, 285842, 315909, 238173, 394840, 215483, 340505, 114540, 238312,
    215567, 342165, 121052, 241795, 76922, 121150, 174240, 418030, 345549, 216124, 99861, 340596,
    193257, 179843, 232446, 24556, 409314, 121950, 399360, 403082, 246615, 92280, 422786, 397347,
    336911, 252339, 141553, 431391, 249388, 238812, 259019, 292065, 292086, 146607, 346484,
    122459]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -4, 3) (1, 0, 1) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat :=
  [26586, 10073, 340521, 94143, 293762, 205429, 267993, 27700, 282296, 111563, 199433, 260271,
    205478, 10091, 94981, 480, 293838, 189455, 115430, 48875, 235467, 136366, 27124, 1346, 49636,
    40548, 205855, 2322, 209162, 2885, 359703, 129472, 72316, 236872, 70070, 104417, 12287,
    115745, 158202, 28360, 300274, 35117, 169230, 168474, 1465, 158424, 95438, 70647, 149117,
    1909, 2511, 185782, 2070, 201100, 340883, 304258, 96650, 14276, 304691, 229877, 117520, 84500,
    15065, 15104, 84554, 15356, 311194, 312919, 85835, 161629, 105184, 85476, 103869, 43305,
    383034, 149376, 278247, 356710, 397583, 255446, 207237, 114261, 214082, 195770, 354104,
    412568, 241791, 343612, 340617, 384225, 91599, 77527, 401679, 210529]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, -8, 7) (1, 0, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [38771, 69618, 93957, 293762, 43562, 310417, 94135, 127347, 195227, 199433, 42541, 94921, 10091,
    129689, 282296, 27700, 39125, 27078, 78866, 285994, 272391, 314938, 64491, 107092, 480, 10597,
    189455, 115430, 235467, 126944, 80078, 27124, 293838, 1346, 158206, 125641, 168474, 95652,
    205855, 140068, 304258, 82354, 220864, 104417, 12287, 217729, 28360, 12334, 169230, 1465,
    208843, 163790, 317757, 188269, 2511, 180570, 185782, 2070, 71340, 2885, 175885, 96577,
    124665, 96650, 14276, 84500, 167151, 15103, 15104, 16654, 128916, 46939, 164617, 188486,
    273113, 30001, 108035, 181681, 321298, 164672, 18118, 74015, 29245, 43305, 383034, 5631,
    149376, 278247, 356710, 41450, 262678, 419916, 191075, 397569, 255446, 194593, 251449, 353190,
    161723, 391967, 9518, 384225, 91599, 204363, 77527, 285236, 210533]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, -8, 5) (1, 0, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [38771, 48166, 69618, 34396, 136219, 93957, 53409, 270370, 43562, 42541, 310417, 293194, 61678,
    129689, 27078, 52611, 285994, 94847, 139305, 78866, 64491, 272391, 243543, 136366, 94981,
    80078, 107092, 48867, 1346, 161418, 101005, 101577, 168474, 2885, 151185, 82354, 16654,
    236872, 208198, 39553, 1465, 158424, 127502, 188269, 2511, 180570, 185782, 71340, 175885,
    96650, 14276, 167151, 15065, 84554, 226646, 40306, 376081, 151769, 321298, 311194, 273532,
    108862, 164672, 18118, 161629, 74015, 103869, 29245, 149376, 5191, 178228, 356710, 41450,
    397569, 251449, 358135, 146271, 421095, 361251, 120962, 412568, 391967, 176996, 91599, 204363,
    77527, 276963, 254878, 210533]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, -8, 5) (1, 0, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [26586, 69618, 93957, 310417, 205429, 136219, 111563, 106960, 199433, 61678, 267635, 94847,
    205478, 69658, 285994, 480, 385419, 52611, 94981, 136366, 79242, 48875, 70647, 217585, 52571,
    27124, 1625, 49636, 209162, 359703, 222396, 72316, 4363, 236872, 312919, 104417, 115745,
    161418, 101577, 28360, 300274, 35117, 198628, 1465, 188269, 69012, 185782, 167065, 175885,
    340883, 81425, 73231, 229877, 117520, 15065, 15104, 84554, 144015, 266789, 311194, 235686,
    151987, 18118, 161629, 103869, 43305, 5629, 5191, 356710, 146271, 421095, 114261, 394801,
    195770, 186228, 120962, 235193, 238431, 343612, 385115, 91597, 204363, 423537, 210533]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, -8, 7) (1, 0, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [48101, 26601, 34396, 38771, 69618, 100653, 37543, 26627, 43562, 10091, 269869, 78866, 124440,
    69667, 266336, 27078, 48478, 10097, 94224, 266321, 43595, 26792, 93957, 260681, 78906, 157810,
    27257, 42541, 44566, 150257, 43628, 123060, 285, 26768, 308, 178917, 397, 10132, 157798,
    48513, 94010, 310425, 94458, 100677, 139305, 129689, 44580, 49251, 10395, 104257, 94921,
    42766, 211437, 269597, 64491, 103360, 243576, 107124, 107092, 272391, 27915, 248829, 285994,
    400348, 35439, 80078, 125641, 195350, 177301, 139964, 236321, 48493, 302306, 284627, 70070,
    142818, 1346, 12304, 1639, 108383, 314938, 261048, 208176, 187740, 53976, 35022, 39125, 12334,
    101588, 35997, 158125, 169230, 80427, 125779, 1465, 114880, 293987, 185782, 164040, 71340,
    209175, 31019, 293949, 28048, 260920, 158202, 71518, 115768, 63705, 227850, 1800, 208843,
    61771, 1741, 945, 140068, 2053, 400381, 82046, 2973, 38307, 82354, 209560, 139051, 71446,
    30980, 152165, 64662, 12287, 44019, 368553, 49576, 49892, 1592, 29273, 30721, 28252, 107982,
    79627, 48908, 36028, 235467, 272517, 96227, 12680, 2786, 199900, 241318, 82266, 282120,
    304258, 176056, 280786, 124665, 181290, 291570, 316689, 14276, 261940, 167151, 126173, 153245,
    73614, 40306, 317781, 116986, 72535, 212583, 68740, 41186, 3542, 181184, 217729, 35036,
    150786, 34849, 43749, 208198, 53902, 260855, 79806, 163790, 111865, 1752, 13415, 317757,
    127502, 188269, 220405, 112959, 247117, 180570, 242009, 38200, 36182, 2070, 235715, 54448,
    29856, 65356, 200361, 14317, 211951, 302346, 340924, 217865, 137195, 147697, 170027, 304460,
    175933, 16654, 255758, 18010, 163579, 164617, 294599, 170364, 241301, 259274, 273113, 108035,
    72544, 197661, 181681, 321298, 168624, 63411, 170976, 375456, 3472, 171213, 108862, 282596,
    186725, 47136, 74015, 51193, 252974, 17699, 322852, 17729, 376096, 84233, 85554, 322680, 5191,
    178224, 267202, 326540, 262678, 256166, 230248, 400977, 18768, 305268, 425528, 86821, 397569,
    320425, 87042, 133537, 270487, 67700, 274656, 194593, 251449, 219049, 422577, 283215, 87643,
    331484, 41569, 302761, 38623, 420902, 361251, 316794, 22853, 347353, 394413, 364105, 315909,
    238173, 394840, 76622, 238312, 90572, 249206, 69164, 106597, 203722, 412328, 176996, 204363,
    77527, 77585, 387927, 185097, 285236, 299837, 276963, 269377, 329890, 252312, 265532, 146607,
    210533, 345916, 374118, 404757, 410645, 421234, 26308, 353686]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -4, 1) (1, 0, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat :=
  [34497, 315665, 108705, 94198, 26689, 94135, 34794, 282296, 61605, 94537, 53431, 127347, 27708,
    112182, 199433, 94016, 93986, 124499, 907, 175717, 42951, 11899, 48508, 189455, 284623, 96128,
    63323, 42741, 139906, 142088, 42523, 100847, 104534, 70483, 312825, 129868, 13012, 50060,
    44194, 66530, 220864, 27124, 45869, 35416, 196009, 101539, 95247, 11828, 1833, 268474, 115833,
    95547, 205855, 1698, 196422, 357750, 46791, 2765, 291543, 55672, 96577, 287379, 177069,
    162158, 31191, 317763, 153230, 97930, 300506, 280829, 188486, 30001, 132031, 341147, 300672,
    148795, 62355, 83792, 39819, 97153, 29245, 85533, 5631, 62017, 5263, 319607, 419916, 428321,
    255446, 110606, 351209, 184071, 285842, 238216, 161723, 335063, 24556, 252326, 239011]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, -8, 3) (1, 0, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [34497, 26654, 195208, 63112, 10234, 26689, 94135, 42579, 34794, 43709, 208122, 37584, 280293,
    94537, 94261, 222004, 199433, 94016, 303686, 260733, 127347, 61605, 94578, 11537, 42741,
    124499, 189455, 148673, 2298, 405457, 222862, 96577, 115430, 34730, 158082, 95247, 96128,
    268474, 285658, 13012, 360449, 128857, 151387, 315121, 42523, 39274, 186577, 28489, 35416,
    104534, 68497, 1833, 205855, 180533, 164132, 142252, 287379, 229503, 302332, 31191, 162162,
    386707, 153230, 181444, 118074, 188486, 30001, 84835, 341147, 39819, 36823, 270851, 220864,
    293320, 383110, 110606, 313485, 285842, 238216, 252326, 298026, 406939, 210496, 382869,
    415619]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, -8, 1) (1, 0, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [34497, 26654, 195208, 136219, 48166, 26689, 205426, 280293, 94261, 127347, 11537, 271407,
    260733, 42741, 303686, 279566, 43709, 61583, 189455, 210774, 96128, 139906, 255580, 43667,
    158082, 95547, 312825, 34730, 35053, 104534, 68497, 142186, 11828, 299013, 180303, 148969,
    28144, 158663, 140687, 15103, 162162, 108459, 315121, 157882, 115430, 35416, 95247, 1833,
    1663, 37979, 27570, 46265, 357750, 180533, 55672, 164132, 304696, 363935, 118074, 188486,
    15351, 346772, 159474, 144211, 36823, 5631, 5263, 419916, 19253, 213550, 271054, 57682,
    247411, 238216, 264608, 252326, 284292, 210496, 239011]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [315665, 108705, 94198, 48166, 136219, 270370, 34794, 529, 293762, 10491, 53431, 61678, 293194,
    10640, 42951, 151066, 93986, 124499, 907, 136366, 247086, 42741, 104162, 175717, 302466,
    63323, 101639, 139906, 39118, 48867, 129967, 104534, 70799, 101577, 11828, 196422, 312825,
    129868, 151185, 66530, 66619, 128638, 196009, 101539, 68497, 95631, 1833, 188390, 115833,
    1698, 35453, 27570, 407609, 46265, 2885, 175885, 291543, 158663, 303242, 162158, 140687,
    15103, 317763, 262039, 300506, 280829, 188486, 151769, 159474, 212592, 131151, 83792, 335669,
    39819, 97153, 315121, 85533, 62017, 356710, 319607, 428321, 182120, 110606, 184071, 148387]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [21, 48101, 38771, 34396, 69618, 48166, 37539, 26627, 43562, 270370, 93957, 48478, 136219,
    269869, 69667, 27078, 64483, 308, 266321, 10132, 514, 27257, 42541, 136228, 280293, 157882,
    94182, 310425, 115404, 43595, 34671, 43667, 61583, 94847, 49251, 10393, 293194, 49329, 27642,
    280335, 28173, 271407, 104162, 80078, 10547, 68320, 39180, 48513, 211437, 10640, 210774, 1465,
    315683, 236321, 180261, 28144, 272391, 64662, 28252, 139964, 27570, 63705, 208843, 235126,
    286077, 35439, 312825, 1592, 945, 12304, 261048, 68497, 37979, 35453, 101005, 227850, 64987,
    185782, 166285, 368553, 125641, 34849, 188390, 36028, 104619, 39553, 158424, 29428, 242011,
    71340, 273304, 16409, 38377, 158663, 101931, 161562, 317763, 367365, 367356, 55132, 335669,
    103290, 128638, 268236, 163820, 29273, 30721, 1154, 169230, 63210, 136624, 407609, 29400,
    112945, 140595, 39687, 175885, 151185, 54448, 14111, 300613, 282120, 82354, 139051, 176056,
    280786, 400907, 209175, 31019, 29856, 65356, 140360, 147697, 16654, 153245, 212517, 343421,
    170364, 73614, 40306, 118074, 74535, 14448, 180676, 62312, 108035, 16928, 46469, 267067,
    140857, 66581, 321298, 36591, 84960, 143449, 408416, 170973, 273499, 170487, 151924, 17180,
    4852, 159474, 344251, 109036, 3472, 98177, 108862, 3542, 294740, 43342, 5263, 267202, 62068,
    64754, 28466, 64160, 70799, 70954, 147219, 95631, 48908, 1639, 1663, 125779, 299013, 95520,
    1698, 111865, 170099, 188269, 46265, 96153, 180407, 147293, 282399, 194004, 327176, 322536,
    400381, 282507, 277941, 166260, 304006, 55672, 2973, 222049, 272787, 128822, 164132, 158594,
    38040, 291568, 14317, 175933, 262039, 294341, 130787, 255758, 212041, 294599, 43220, 151769,
    210993, 17022, 4549, 243945, 132221, 337412, 144211, 273532, 209314, 151987, 181106, 40459,
    105169, 74015, 181184, 17699, 322852, 31950, 144789, 305193, 393710, 171638, 248982, 182120,
    18768, 230322, 310615, 113941, 213346, 323039, 56959, 145341, 402015, 290426, 425530, 86821,
    425082, 397569, 87035, 362683, 419947, 254545, 253078, 247411, 422577, 87643, 41569, 302761,
    328605, 238312, 23270, 69156, 264608, 314177, 423390, 425568, 386921, 412328, 121585, 180152,
    204363, 404641, 368142, 403082, 235868, 284292, 425753, 388206, 412446, 345779, 392523,
    280698, 210533, 162876, 281543, 258133, 387016, 308423, 404757, 138987, 61150, 252701, 277733,
    124338, 335405, 416256]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26601, 315665, 52611, 94198, 260681, 150257, 226448, 124440, 78906, 53431, 53409, 26792,
    108705, 10491, 178917, 94224, 129689, 529, 139305, 157810, 285, 397, 61678, 124499, 42951,
    243576, 107124, 108383, 243543, 310175, 284627, 11372, 80301, 94014, 101639, 261006, 314938,
    129868, 175717, 70070, 70766, 35036, 49576, 49892, 101543, 101577, 107982, 63323, 61771,
    193778, 66619, 41186, 62017, 107092, 272089, 53976, 129967, 44019, 150786, 71518, 290019,
    151066, 101588, 35997, 115768, 115833, 38989, 1800, 260855, 11537, 220405, 80700, 140068,
    247117, 2786, 55691, 209560, 304275, 30980, 227813, 124657, 181290, 66530, 304073, 253550,
    160986, 304460, 268676, 255905, 300506, 72535, 194240, 170976, 3423, 375456, 131151, 132231,
    85052, 83792, 164672, 39819, 186725, 376096, 85533, 152113, 326540, 256166, 428321, 148138,
    320425, 133537, 67700, 392868, 315909, 238173, 215447, 423784, 247512, 249206, 363856, 340596,
    259019, 403877, 216992, 64334, 239146]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -8, 3) (1, 0, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [26601, 166769, 26654, 266309, 10091, 124440, 150257, 94261, 139305, 78906, 78866, 10097,
    178917, 397, 94057, 26792, 205426, 129689, 285, 94010, 157798, 243576, 107124, 104257, 189455,
    248829, 284627, 279566, 43709, 94458, 34730, 158082, 314938, 27915, 293987, 255580, 49892,
    96128, 95547, 54023, 61771, 11537, 177301, 148969, 82046, 166994, 304275, 3423, 41186, 85052,
    315121, 53976, 70698, 150786, 158202, 71518, 34884, 35997, 80371, 115768, 43749, 205828,
    226557, 70980, 1782, 11505, 208198, 53902, 1800, 1741, 1752, 272517, 220405, 12363, 140068,
    142139, 2786, 199900, 167091, 14113, 209560, 30980, 206542, 124665, 170027, 97954, 300506,
    164617, 188486, 72535, 68740, 170976, 344161, 108459, 290223, 186725, 252974, 5631, 152113,
    326540, 256166, 19253, 320425, 67700, 331484, 38623, 428082, 238216, 9019, 177002, 373289,
    252326, 317214, 374118]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -8, 1) (1, 0, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [37517, 166769, 266309, 53392, 27222, 94261, 94198, 295, 26792, 53429, 94057, 26922, 205426,
    129688, 94281, 94458, 124499, 247, 94010, 311050, 311430, 243576, 208466, 37575, 95095,
    248829, 53976, 158050, 243543, 314938, 199663, 43709, 94921, 70766, 247812, 107124, 205578,
    61611, 68364, 10906, 101577, 303892, 209019, 80371, 28549, 61771, 11074, 310175, 282421,
    201579, 30980, 259397, 309109, 41186, 44029, 158086, 54065, 11042, 44074, 70980, 1671, 104753,
    115833, 205848, 54023, 11537, 36077, 357752, 13485, 80700, 228324, 247117, 340888, 14113,
    55691, 304275, 43101, 284725, 81510, 13323, 266775, 272884, 170027, 160986, 53084, 176115,
    115075, 268676, 164617, 82653, 304508, 130952, 181681, 132050, 212579, 193778, 382932, 164340,
    108459, 131151, 290223, 181507, 186725, 252974, 17693, 193848, 295009, 189950, 206197, 348739,
    421591, 182249, 251175, 323073, 417082, 19253, 320425, 195554, 238216, 342165, 235193, 9019,
    413796, 177845, 373289, 252326, 317214, 134694, 368149, 403877, 235659, 104016, 359578]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -8, 1) (1, 0, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [93895, 315665, 166769, 94198, 226448, 53429, 53409, 150257, 295, 129688, 205426, 529, 124499,
    157810, 94281, 61678, 26922, 397, 94458, 267635, 311430, 161345, 108705, 284627, 243543,
    129868, 260939, 43709, 68364, 10906, 101639, 61771, 66619, 101577, 46703, 104753, 63321,
    54023, 205946, 193778, 41186, 85052, 62017, 193848, 70766, 272089, 44019, 150786, 49578,
    35231, 290019, 151066, 95362, 35117, 115833, 38989, 220405, 80643, 80700, 142139, 209560,
    304275, 43101, 30980, 227813, 66530, 304073, 272884, 14292, 53084, 55762, 268676, 226646,
    255905, 140755, 31513, 311194, 369573, 382932, 65619, 262147, 131151, 132231, 96979, 161459,
    320718, 326540, 410974, 256166, 19253, 320425, 319687, 171792, 57111, 274675, 358135, 315909,
    215447, 60129, 373289, 317214, 259019]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -8, 3) (1, 0, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [21, 315665, 9971, 26601, 34396, 69618, 48166, 108705, 52611, 93957, 269869, 226448, 285, 53409,
    150257, 157810, 270370, 94198, 529, 136228, 136219, 10393, 68274, 115404, 94847, 94014, 10491,
    310417, 157798, 397, 34794, 104069, 123060, 34745, 157882, 293194, 385419, 42951, 27168,
    124499, 10680, 312825, 61678, 103394, 284627, 161345, 115415, 10640, 35439, 267635, 48251,
    243543, 129868, 175717, 179062, 261006, 80301, 198452, 46703, 163770, 139964, 27570, 157842,
    48875, 107124, 243476, 188390, 108382, 158163, 310175, 222547, 44019, 101588, 35117, 1671,
    39553, 101639, 64662, 196009, 101543, 260874, 70954, 101577, 151066, 30721, 63323, 227850,
    49599, 286077, 351637, 45869, 272089, 115745, 49872, 49578, 101005, 34849, 70801, 44077,
    299013, 37979, 209452, 268550, 176056, 123647, 176115, 195874, 408416, 159474, 98106, 241405,
    132231, 85052, 241419, 129967, 64160, 128638, 80081, 161418, 70799, 48908, 115833, 1698,
    46265, 81634, 29400, 149151, 12757, 242011, 46295, 82082, 175885, 151185, 293236, 55672,
    95886, 187104, 81425, 201161, 14145, 304275, 66530, 291568, 253536, 14292, 52760, 198602,
    55762, 262039, 226646, 222961, 304794, 300506, 343421, 40984, 73594, 40306, 130817, 367356,
    236872, 46469, 197661, 170976, 193778, 311194, 170495, 66619, 41186, 96979, 273532, 83792,
    294898, 181106, 335669, 115183, 132742, 62017, 62052, 150786, 261039, 125703, 147229, 290019,
    115912, 1663, 38989, 95534, 150636, 188269, 96153, 357752, 220405, 322520, 112945, 193975,
    327176, 236468, 233611, 269650, 46770, 130442, 259379, 226759, 250651, 45485, 346253, 340929,
    209080, 35557, 400381, 169717, 266994, 5331, 128822, 300613, 158594, 30980, 200330, 280786,
    63744, 304073, 137036, 304460, 129346, 268676, 319381, 153245, 116517, 255905, 255758, 376081,
    140755, 16801, 311182, 15267, 175947, 41056, 4363, 4371, 14448, 229720, 4467, 151747, 132031,
    16928, 151769, 126259, 16944, 159369, 180992, 194240, 118099, 159460, 84960, 105697, 4833,
    85016, 65619, 262147, 131151, 148795, 151987, 54719, 39819, 152945, 18118, 97153, 161629,
    74015, 5050, 140571, 85533, 31950, 350485, 5191, 178228, 193868, 313150, 356710, 74196, 74580,
    84334, 326540, 410974, 317897, 335809, 148045, 290350, 428321, 182120, 227036, 86491, 362632,
    285029, 425528, 407710, 320425, 319687, 87035, 133537, 191230, 202198, 145712, 6650, 67700,
    419970, 375653, 422591, 302719, 358135, 146271, 421095, 302761, 254206, 365996, 416544,
    336238, 313853, 388218, 315909, 215447, 424444, 238251, 23170, 340505, 114540, 388643, 312035,
    215567, 342165, 120962, 235193, 238431, 246083, 194975, 76922, 267528, 161723, 121150, 215787,
    161131, 423390, 425568, 276474, 386921, 340596, 248478, 193257, 385115, 403628, 430365,
    216280, 204363, 387418, 185017, 386626, 425753, 225908, 176609, 422786, 397347, 412446,
    379359, 249388, 238812, 259019, 375914, 292086, 280698, 210533, 162861, 345868, 157109,
    122459, 66156, 216992, 387016, 426575, 108681, 160535]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [26586, 93895, 37510, 48101, 94224, 43595, 78906, 27257, 106960, 37543, 26826, 269597, 205429,
    448, 61605, 303898, 69862, 266537, 34322, 199433, 178917, 10914, 100653, 94038, 199465, 10779,
    79242, 158139, 337412, 312919, 348763, 71518, 1625, 28372, 107982, 79627, 104619, 53902,
    185782, 340883, 112473, 38307, 259759, 252908, 67567, 212592, 235686, 108862, 181184, 17729,
    43342, 249600, 247225, 325323, 235784, 63841, 87022]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -8, 7) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [48101, 100653, 37543, 78906, 94224, 43562, 27257, 124440, 53431, 43595, 178917, 125501, 48478,
    269597, 260681, 49251, 69658, 26627, 42766, 69862, 266537, 243576, 39180, 10779, 211437,
    64483, 34671, 53976, 1154, 235126, 35453, 16654, 71518, 107982, 115766, 169230, 70851, 104619,
    61771, 39319, 185782, 199900, 252908, 337412, 348763, 103290, 368545, 95631, 79627, 1465,
    53902, 112368, 64987, 247117, 180562, 44166, 2786, 13012, 277941, 151228, 2973, 304019,
    317614, 181290, 65356, 130787, 164598, 84768, 16882, 72535, 73764, 259759, 235686, 108862,
    47136, 43342, 247225, 148138, 235784, 397569, 251449, 430675, 363326, 238312, 91597, 403082,
    235868, 336911, 162876, 363610, 407450, 404756]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -8, 5) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [93895, 34410, 78906, 37539, 106960, 43562, 53429, 69658, 61605, 295, 125501, 266321, 27222,
    196029, 26922, 37575, 37743, 10914, 39180, 79242, 211437, 260939, 52571, 129156, 1154, 64934,
    235126, 13985, 38960, 158139, 142139, 164081, 124749, 218058, 170973, 31513, 259759, 132221,
    15659, 103290, 70698, 368553, 95631, 95362, 125779, 104619, 28719, 54023, 44801, 180562,
    151228, 222049, 112473, 239586, 139051, 65356, 419464, 338250, 117680, 85664, 382692, 255830,
    382932, 337412, 132327, 209314, 16281, 43342, 348763, 325323, 133262, 268888, 362687, 365865,
    172853, 51691, 193039, 366445, 284176, 265105, 219751, 375839]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -8, 5) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [93895, 37510, 34410, 93929, 157769, 53429, 106960, 26826, 125501, 205429, 69658, 27222, 38789,
    196029, 61605, 34322, 27792, 195990, 71518, 127271, 205441, 66359, 10914, 199774, 52571,
    79242, 35925, 53757, 64934, 258416, 1154, 158139, 260855, 42974, 235126, 71853, 164081,
    299280, 259759, 348763, 70698, 38960, 11988, 95631, 11036, 66980, 104613, 53902, 28719,
    268130, 45431, 40661, 148779, 163134, 340883, 239586, 74407, 170069, 84649, 74476, 117680,
    17979, 164594, 31513, 167536, 252908, 65644, 164340, 132327, 287470, 294969, 338181, 322848,
    85511, 43342, 249600, 325323, 235784, 245084, 365865, 230801, 44415, 287770, 51691, 276108,
    385265, 361025, 424928, 366445, 314406, 284176, 390682]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -8, 7) (1, 0, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [48101, 69618, 43562, 26627, 66776, 37539, 43606, 69667, 27078, 269597, 94223, 10097, 308,
    10132, 27222, 64535, 205426, 280293, 100677, 94085, 64491, 310425, 115404, 142043, 125131,
    61588, 26970, 79101, 147107, 94458, 94261, 68311, 94010, 104335, 61583, 34932, 26792, 64035,
    48239, 43709, 43715, 139305, 226477, 115567, 34730, 63985, 287954, 27915, 248829, 249491,
    243576, 138723, 277848, 266421, 115430, 272391, 10735, 250110, 27864, 125209, 289969, 285697,
    965, 11537, 255580, 136296, 114864, 139954, 945, 314938, 199663, 385134, 11372, 53865, 80078,
    242274, 205578, 39067, 48493, 187740, 46018, 180303, 142818, 52895, 46001, 188238, 247956,
    1752, 166007, 103488, 64754, 63277, 195350, 79559, 205537, 261048, 48908, 70980, 291477,
    95631, 1283, 80585, 158082, 272420, 205882, 112368, 69388, 35036, 368553, 1592, 279585, 68535,
    226557, 94996, 1543, 158202, 1497, 1134, 68497, 80371, 1639, 63307, 108383, 79806, 1741,
    95104, 95218, 28252, 95520, 1465, 208843, 53978, 268236, 150764, 36028, 95547, 53902, 125641,
    163881, 284661, 1800, 195360, 36110, 61853, 42884, 341063, 14113, 128657, 36356, 140360,
    72187, 95438, 136512, 303975, 272533, 378819, 29404, 97376, 209019, 193996, 247855, 321284,
    200184, 291529, 13985, 38287, 166260, 304006, 228196, 166994, 268538, 14089, 164132, 14103,
    266741, 35646, 130005, 304038, 158594, 123631, 400907, 142252, 226847, 316689, 223662, 130067,
    14317, 54977, 39125, 39548, 163889, 95509, 243334, 130362, 194004, 180570, 242009, 327243,
    335544, 2053, 178116, 44166, 292885, 300418, 208911, 167091, 163602, 2973, 175810, 261225,
    81453, 38040, 235728, 312858, 176056, 181279, 187762, 280786, 206542, 80822, 208282, 124973,
    209175, 31019, 139409, 200347, 68566, 46723, 180533, 12680, 111580, 282399, 272571, 249517,
    12427, 71340, 220496, 400881, 277941, 177406, 268304, 82354, 315008, 81466, 124665, 158663,
    381194, 67449, 360508, 72219, 143756, 341090, 140687, 211951, 302346, 181649, 15166, 143934,
    143356, 15210, 44276, 181378, 372244, 229946, 97954, 50875, 243909, 205970, 118074, 74535,
    339707, 166365, 105619, 5478, 64219, 367382, 212579, 132096, 63421, 31513, 273478, 143470,
    17180, 170081, 179572, 152030, 312211, 36700, 46595, 85223, 209359, 132433, 31813, 187838,
    163274, 127900, 252974, 131379, 14674, 200721, 294740, 304696, 237091, 147462, 103773, 304709,
    164492, 270117, 411229, 169970, 299516, 159207, 176096, 273019, 117995, 115064, 102043, 50697,
    16563, 104983, 317107, 162162, 55714, 65383, 123396, 160986, 175923, 5390, 137240, 139444,
    130787, 223027, 294599, 162249, 40306, 243893, 317781, 65158, 67212, 130892, 285749, 180676,
    43220, 253933, 229964, 84835, 125987, 310500, 181681, 164288, 15490, 36591, 3308, 408416,
    170973, 107523, 85760, 273499, 344161, 170503, 102239, 83750, 144211, 3472, 31580, 229839,
    55264, 178152, 326701, 282134, 85821, 211141, 236954, 282269, 132450, 179944, 140969, 200604,
    62425, 144391, 293544, 56169, 290063, 325243, 199974, 267736, 201439, 228429, 311673, 40457,
    96066, 209714, 262249, 129374, 201462, 16210, 201500, 17693, 17709, 206193, 74124, 84301,
    112891, 12363, 140595, 269991, 226827, 74353, 167151, 188459, 277972, 159227, 229690, 83172,
    130709, 212490, 362051, 40845, 125896, 56346, 236691, 73650, 317702, 140451, 151771, 212575,
    137423, 65559, 368312, 17022, 229579, 309109, 321298, 36567, 280417, 143449, 40352, 304878,
    83672, 288365, 108459, 171213, 151987, 185886, 171085, 36796, 205770, 30423, 47150, 294370]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [161027, 85906, 422110, 218517, 362271, 132837, 353881, 171338, 132870, 410932, 268798, 356871,
    362443, 351691, 320250, 337718, 320744, 393710, 86302, 394458, 378885, 256158, 139645, 302177,
    301686, 250972, 18645, 248982, 171662, 56736, 191052, 373600, 5864, 315158, 419625, 209731,
    432090, 110458, 5908, 305307, 133328, 383602, 256269, 316592, 213356, 400684, 133382, 6143,
    56959, 302014, 405504, 407054, 402015, 244788, 311287, 378976, 374711, 312315, 258617, 268980,
    244843, 317980, 86974, 145532, 397569, 419385, 87042, 19444, 348981, 145621, 218915, 380003,
    19611, 256441, 396849, 313439, 427031, 310805, 350886, 422129, 213652, 263118, 98705, 305659,
    333833, 223910, 182572, 415263, 381798, 337214, 213810, 325147, 219005, 57483, 395166, 202593,
    138126, 356953, 381871, 326907, 133848, 194578, 171906, 305898, 411308, 394315, 310834,
    146176, 332180, 296125, 332236, 102523, 87643, 379054, 38623, 150016, 191529, 271159, 309724,
    76143, 334783, 361251, 385725, 313942, 306842, 99307, 324161, 128175, 99320, 320981, 76379,
    184033, 363309, 401487, 377398, 41876, 66699, 428082, 162669, 66724, 425180, 23030, 8571,
    297179, 166916, 51668, 184188, 238327, 90572, 198063, 417581, 76788, 76852, 48382, 47618,
    9019, 386889, 174090, 410418, 264608, 351779, 345504, 336610, 37286, 420582, 417327, 409174,
    264639, 428139, 203668, 257495, 203688, 232150, 425184, 366411, 174240, 335063, 391939,
    333075, 429154, 321085, 276463, 156151, 203813, 360129, 393590, 221815, 186573, 174316,
    342360, 386604, 411263, 345608, 425209, 176551, 349707, 165404, 156296, 410502, 396256,
    174391, 384751, 409238, 60451, 329018, 414984, 48392, 410515, 401629, 430625, 162797, 276674,
    287166, 375744, 402607, 257644, 370305, 24322, 9666, 333227, 9719, 276795, 33799, 77330,
    276828, 424232, 417519, 156671, 210485, 114771, 195969, 174724, 300204, 385863, 254239, 24651,
    249313, 342550, 403701, 134458, 146373, 342588, 24944, 160248, 287734, 232722, 300167, 301724,
    252326, 238682, 394260, 382432, 238720, 25072, 227606, 403123, 227616, 386957, 403877, 326599,
    278892, 232843, 353519, 66097, 25283, 342879, 210496, 358982, 277206, 265578, 400093, 336970,
    258068, 431807, 258081, 204511, 92591, 241885, 308269, 175122, 162876, 33921, 384344, 350737,
    364281, 377095, 377106, 308375, 387016, 234813, 388115, 135347, 345965, 424989, 135370,
    408021, 109157, 265817, 401819, 380958, 404757, 409535, 61126, 102943, 329308, 265836, 383181,
    138500, 382869, 351477, 277457, 157333, 378703, 379382, 301581, 374508, 298557, 52408, 418568,
    93262, 93269, 394130, 42459, 26023, 384478, 63002, 266069, 157447, 226382, 420866, 185549,
    363820, 327021, 142686, 415619, 421897, 386657, 104032, 205350, 168330, 205374, 271327,
    241952]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [41, 102994, 48117, 69637, 26654, 34396, 38771, 9990, 26689, 34497, 48813, 195208, 124440,
    78866, 10091, 93957, 180173, 48478, 266321, 157798, 37584, 34794, 26768, 43595, 112127, 10234,
    45185, 123062, 150257, 42541, 63112, 78926, 129689, 260733, 208122, 397, 78906, 94182, 43628,
    10395, 27257, 285994, 48513, 94578, 34420, 199190, 79176, 396004, 70070, 34671, 43667, 221954,
    28450, 222004, 271407, 27745, 108829, 303686, 189455, 211437, 147206, 1058, 220358, 236321,
    100740, 63136, 400348, 299100, 369460, 46072, 239, 104257, 10669, 28489, 35062, 80427, 293987,
    42523, 94921, 310725, 280335, 260920, 114880, 302306, 44580, 27642, 179221, 95466, 1346,
    35053, 107124, 52728, 12287, 35997, 70531, 150971, 96128, 2298, 177301, 280966, 235415,
    235467, 223320, 103290, 293949, 35416, 95247, 12334, 30721, 169230, 158424, 260855, 163790,
    13415, 35461, 2113, 222862, 95866, 83039, 95903, 103705, 167352, 130210, 287379, 15538,
    315121, 12304, 217729, 128709, 1299, 142186, 63705, 125779, 28278, 111865, 107306, 44118,
    12608, 247117, 170145, 320604, 38200, 178948, 82097, 193607, 187680, 169249, 48345, 242412,
    158576, 223309, 181290, 266760, 151556, 71457, 54959, 302328, 386707, 282697, 170364, 73614,
    205958, 346772, 108035, 16912, 62351, 41186, 270826, 40479, 161619, 302561, 367117, 266383,
    44019, 80631, 35078, 27937, 34884, 11059, 11042, 79627, 208198, 127502, 188269, 322471,
    103421, 269971, 112618, 112633, 12404, 2070, 63371, 163625, 128857, 181248, 65356, 80891,
    242428, 152241, 195840, 147685, 389545, 244315, 130747, 190102, 147697, 190370, 153245,
    212009, 181444, 229711, 259274, 367357, 294787, 5440, 294808, 240755, 72535, 15351, 151737,
    62312, 16928, 105604, 241363, 15439, 267886, 132060, 4549, 113379, 68740, 110210, 170976,
    272945, 67546, 151896, 344251, 304547, 132289, 85052, 137508, 18033, 320114, 108862, 300707,
    38458, 147535, 152831, 261751, 144278, 36823, 162372, 3586, 322852, 84201, 50377, 248255,
    144939, 400977, 293320, 392974, 86715, 402030, 425528, 86821, 396824, 6455, 383110, 419967,
    67700, 271054, 251438, 118764, 20207, 57682, 422577, 41552, 214077, 231908, 22853, 394840,
    348296, 59511, 238216, 76622, 375544, 269249, 349544, 310061, 297757, 370329, 204363, 134133,
    45069, 24817, 426731, 285236, 121911, 265222, 276963, 259132, 269377, 77839, 425753, 134741,
    388103, 156944, 62844, 391088, 25517, 25534, 265660, 345916, 378683, 392550, 216951, 374118,
    421234, 265885, 246967, 175515, 26308, 136058, 375589, 373460, 329577, 317293]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [100653, 94135, 260681, 52581, 157742, 269869, 44566, 26994, 127347, 94224, 220091, 285, 44637,
    10272, 26925, 94299, 199433, 129678, 293776, 42579, 161274, 10561, 61605, 300189, 94537,
    140054, 42741, 109464, 405457, 139051, 96585, 236638, 285629, 186577, 101588, 94622, 1833,
    268474, 12035, 208176, 49465, 400381, 14276, 168624, 364410, 270851, 178917, 148673, 64662,
    150786, 71518, 111843, 43749, 61771, 280362, 69011, 112959, 201100, 4089, 129342, 30980,
    46409, 36334, 46859, 220831, 168596, 217865, 248230, 379425, 29993, 84764, 137357, 126259,
    16944, 159369, 270402, 113264, 139488, 105082, 315109, 39819, 85554, 190883, 341422, 413441,
    310952, 188679, 19253, 331926, 41569, 238173, 429115, 103973, 333267, 24556, 77527, 235940,
    410645, 317442]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [34383, 160677, 69710, 260681, 94135, 26925, 239547, 94224, 26994, 220100, 10272, 129678,
    199433, 361411, 68244, 259172, 61605, 94537, 109255, 53636, 300189, 64884, 28126, 109464,
    64822, 405457, 96585, 236638, 34612, 70589, 1833, 268474, 208176, 260894, 167324, 40690,
    46409, 181307, 15058, 97826, 258513, 168624, 364410, 164340, 74022, 315574, 103221, 64662,
    70698, 158255, 198150, 29321, 46151, 284714, 129342, 30980, 36326, 168596, 217865, 97940,
    270402, 312982, 305014, 85554, 220864, 206861, 190883, 341422, 18793, 374136, 413441, 331926,
    419946, 41569, 155160, 297113, 238173, 429771, 347528, 314368, 24556, 77527, 391978, 298065,
    416170, 232943, 412459, 403959, 377131, 106829, 410645]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [21, 37517, 34383, 160677, 69834, 38845, 199433, 129678, 239547, 26994, 220100, 259174, 94358,
    61611, 163797, 279566, 514, 94057, 39274, 28126, 109464, 49120, 160717, 205379, 68364, 103221,
    64884, 1782, 42598, 185782, 167324, 13323, 97826, 97940, 74022, 315574, 70698, 128638, 70503,
    158255, 111843, 1663, 407609, 29321, 2433, 284714, 39604, 139051, 129342, 46409, 236638,
    258513, 84764, 67253, 270402, 113264, 140857, 69050, 170473, 312982, 164340, 305014, 206861,
    244594, 323039, 19253, 429018, 6600, 419946, 429771, 347528, 314368, 24556, 412459, 240357]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [21, 37517, 48166, 52581, 94224, 220091, 44637, 199433, 239547, 293776, 100663, 285, 287201,
    10561, 28144, 279566, 300189, 109464, 27570, 185782, 139051, 157826, 64662, 94622, 12035,
    42606, 112959, 221166, 13323, 84764, 82685, 157742, 285629, 178917, 266853, 111843, 43749,
    28604, 280362, 136624, 159115, 129342, 30980, 236638, 97826, 379425, 29993, 126259, 16944,
    301944, 159369, 210993, 113264, 171190, 69050, 168624, 105074, 85554, 341422, 413441, 113941,
    323039, 188660, 188679, 19253, 41569, 238173, 429115, 419815, 339487, 333267, 284292, 235940,
    353697, 329597]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [41, 102994, 48117, 26654, 34383, 38771, 26689, 34497, 160677, 38845, 195208, 78866, 239547,
    48478, 10232, 94135, 195245, 34794, 94182, 42541, 69834, 63112, 34467, 123062, 38876, 27257,
    286008, 26994, 78986, 43667, 43595, 235277, 129678, 129689, 10272, 266450, 279566, 260733,
    208122, 10395, 205379, 34420, 61611, 44634, 34459, 220100, 107247, 199190, 79176, 94358,
    48513, 303686, 100859, 94537, 266518, 221954, 27642, 220358, 361411, 108829, 69916, 94921,
    189455, 10661, 48203, 1299, 247974, 27290, 39274, 400, 193399, 109464, 177860, 271407, 236321,
    299100, 293987, 34667, 42523, 109255, 179221, 280335, 70589, 177301, 319343, 44580, 259174,
    103221, 111865, 35438, 49120, 52715, 239, 161322, 163797, 49928, 70725, 208198, 38989, 176009,
    235415, 233568, 235467, 11794, 52728, 160717, 103290, 64777, 260920, 44593, 1146, 64884,
    151011, 80427, 196429, 46409, 266383, 163352, 1346, 12152, 158236, 34884, 150971, 96128,
    169230, 39649, 28278, 260894, 217578, 405465, 116677, 303668, 35585, 284714, 83037, 103705,
    111425, 14249, 96614, 223437, 151737, 143721, 310311, 108367, 28489, 217729, 35416, 35053,
    35861, 199232, 80631, 1181, 27937, 12003, 80234, 11042, 44074, 193878, 2298, 28126, 11505,
    94799, 35461, 29321, 44118, 266895, 38200, 12404, 167052, 179442, 294442, 82097, 222862,
    82186, 101820, 128857, 167324, 95901, 40690, 140348, 95913, 222647, 123346, 181307, 73093,
    159156, 302328, 327364, 15058, 304405, 97826, 282697, 97940, 294580, 311164, 18002, 16789,
    170364, 98006, 259274, 137382, 67253, 346772, 270402, 84861, 212746, 140857, 15538, 3406,
    56440, 261751, 161629, 74022, 305014, 367117, 315574, 206174, 287257, 131550, 5652, 206861,
    112868, 70684, 70698, 115778, 95245, 12334, 35997, 28186, 70531, 158255, 79646, 115768, 63705,
    407609, 107306, 127502, 369339, 322471, 12608, 177385, 375263, 199800, 13532, 2433, 255871,
    112633, 288144, 311076, 248905, 2070, 187427, 272485, 113062, 193607, 67019, 129342, 50574,
    54938, 261112, 31024, 130186, 54959, 338000, 212469, 117483, 31123, 217843, 243826, 195840,
    101981, 190102, 16629, 147697, 258513, 48548, 44256, 170853, 16736, 181444, 131973, 205958,
    367357, 316714, 5440, 15363, 108035, 15439, 267886, 50976, 132060, 126276, 186027, 98052,
    62351, 170976, 31525, 151896, 147808, 312982, 267121, 212622, 152734, 370721, 266816, 4893,
    229626, 126373, 162372, 186725, 41294, 40479, 30574, 54743, 31941, 248255, 190883, 284985,
    149506, 144939, 322905, 374136, 244594, 18983, 268928, 392974, 320828, 86821, 86914, 348971,
    331926, 19512, 419946, 383110, 365771, 118764, 20207, 422591, 41552, 296072, 214077, 425356,
    328431, 245768, 398574, 23140, 173844, 412868, 429771, 307138, 194942, 375050, 297757, 204363,
    24556, 225663, 45069, 417354, 426731, 285236, 121911, 47863, 276963, 216524, 298065, 25256,
    48780, 409740, 25517, 232943, 285377, 412459, 392550, 216949, 385343, 403959, 157188, 265744,
    377131, 407423, 319995, 106829, 146762, 382517, 407468, 329318, 100296, 146823, 217390,
    240357, 373456, 329938, 329577, 157542, 122978, 433111, 254308, 413865]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [48805, 93957, 104179, 9990, 124440, 235251, 10091, 48884, 397, 37584, 78906, 45185, 43628,
    293838, 288020, 285994, 68244, 310725, 376023, 107124, 114880, 27745, 94224, 228019, 71472,
    34612, 293949, 72016, 167352, 26768, 10419, 28450, 300189, 147206, 12287, 198150, 268474,
    1782, 104769, 375434, 101271, 109553, 236455, 181290, 291607, 364410, 144539, 53636, 186577,
    400348, 161421, 142186, 125765, 64949, 255689, 63371, 239787, 169249, 158576, 248943, 243795,
    48366, 151556, 229503, 152241, 290827, 72316, 217865, 386707, 73614, 31326, 159369, 236910,
    272945, 304547, 209677, 44341, 84201, 400977, 396824, 231908, 394840, 269249, 51910, 265222,
    259132, 134741, 156944, 25534, 317293]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [21, 53383, 470, 104179, 93957, 78782, 138, 235251, 124440, 37586, 94057, 10419, 45185, 26854,
    293783, 61554, 78892, 43628, 300189, 376023, 114880, 48884, 157885, 94465, 123256, 34612,
    48257, 26768, 161400, 266439, 198150, 266485, 104769, 375434, 101761, 167352, 364410, 65652,
    53636, 147245, 70670, 35852, 161421, 168458, 29273, 95405, 71010, 103389, 64949, 116644,
    255689, 2531, 185782, 39981, 239787, 54421, 331056, 248943, 261250, 236455, 206553, 181290,
    243297, 116436, 386707, 73614, 344126, 151752, 291607, 236910, 105082, 144278, 84201, 126405,
    428745, 206934, 383843, 409138, 264463, 371006, 215786, 25534, 25756, 106897, 317293, 129126]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [21, 37517, 48805, 78782, 78926, 138, 470, 279233, 235251, 37586, 34444, 94057, 376023, 48884,
    78892, 26854, 157885, 10419, 161400, 70146, 48257, 11617, 66880, 34612, 79452, 115691, 53636,
    311042, 169467, 279574, 95405, 95015, 104619, 266485, 104769, 198503, 61554, 163754, 266439,
    186577, 128638, 35852, 29273, 198150, 1663, 71010, 64949, 82815, 375434, 181238, 185782,
    71796, 239787, 28963, 331056, 261250, 48366, 243297, 299494, 116436, 344126, 151752, 181017,
    236910, 105082, 140479, 84201, 428745, 64264, 334077, 176507, 106897]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [21, 37517, 48805, 78926, 93957, 279233, 48884, 124440, 37584, 45185, 43628, 248201, 158050,
    94057, 376023, 107124, 157885, 310725, 26854, 66880, 169467, 28450, 311042, 186577, 400348,
    95015, 267664, 104769, 198503, 72016, 266321, 266439, 12287, 128638, 35852, 168458, 29273,
    1663, 125779, 104619, 103421, 116083, 375434, 81038, 266713, 181238, 101271, 170145, 185782,
    239787, 163625, 39604, 158576, 331056, 147326, 13323, 151556, 130210, 386707, 419464, 73614,
    151752, 272945, 67546, 164340, 41186, 84201, 86715, 396824, 274744, 269249, 176507, 111010,
    134694, 134741, 317293]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [21, 43, 37517, 48117, 26654, 34383, 38771, 48805, 195208, 160677, 10121, 38845, 94183, 239547,
    235277, 279233, 48884, 10234, 38876, 266321, 26994, 226448, 220100, 78926, 43667, 129678,
    157885, 26922, 69834, 286008, 66880, 279566, 26854, 199190, 34444, 44634, 205379, 94057,
    48513, 34667, 94358, 169467, 39362, 177860, 189455, 94561, 100885, 280335, 220358, 290002,
    94921, 103221, 177301, 109464, 125661, 115691, 61611, 79452, 266383, 68364, 63210, 35438,
    233568, 293987, 311050, 235467, 109255, 266439, 35852, 101602, 267664, 94799, 196429, 163797,
    151069, 1146, 193878, 266485, 45284, 158236, 142186, 158255, 64884, 11042, 79646, 115768,
    28587, 221449, 44118, 303668, 266967, 13323, 103290, 70698, 115778, 34884, 70503, 28186,
    95362, 1154, 44074, 63709, 28126, 95015, 1663, 11505, 28278, 260894, 82815, 29321, 322471,
    235162, 375263, 266895, 96227, 81038, 228324, 181238, 198503, 206298, 270789, 205946, 179442,
    294442, 71796, 71298, 127546, 82186, 284714, 290151, 16417, 28963, 39604, 167324, 389022,
    233704, 331056, 140348, 181307, 96614, 299494, 97826, 258473, 211999, 338150, 111927, 83516,
    16736, 181444, 98006, 82662, 316714, 16882, 137382, 67253, 151752, 270402, 132060, 65586,
    126276, 190182, 211114, 140857, 170463, 161629, 74022, 117906, 137644, 259287, 363980, 206174,
    206189, 54741, 30628, 206861, 357491, 62068, 100978, 44029, 128638, 35882, 80631, 140313,
    28341, 163826, 29273, 70531, 300570, 2298, 61803, 293889, 104619, 208198, 49950, 136624,
    64960, 407609, 107306, 369339, 13532, 294150, 112633, 101271, 199850, 71810, 187427, 193607,
    222862, 101820, 40690, 201213, 110059, 123346, 228098, 54959, 338000, 268662, 107464, 419464,
    153245, 118048, 46939, 170853, 374603, 18010, 16789, 73560, 167490, 343433, 248945, 65525,
    346772, 108045, 210993, 50976, 72653, 84974, 162306, 140479, 140908, 206680, 30254, 218107,
    162022, 266816, 4893, 229814, 261751, 261470, 229626, 126373, 267176, 36823, 41294, 109064,
    85445, 96085, 126405, 152113, 405685, 427068, 230322, 267232, 244594, 322952, 323039, 86715,
    288630, 86821, 335951, 65894, 133626, 6589, 6600, 419946, 133637, 118764, 224193, 118841,
    274744, 328605, 406512, 369498, 353121, 194942, 269249, 176507, 51757, 378404, 368026, 388051,
    418285, 63917, 284131, 297757, 404602, 134694, 298065, 317220, 25256, 78292, 424536, 333322,
    33909, 25580, 285377, 412457, 377070, 298772, 372414, 26301, 217390, 235006, 350862, 333680,
    254308, 427019]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [34511, 93957, 34794, 27257, 49251, 78866, 248201, 10395, 79176, 208122, 553, 37584, 514, 34467,
    123062, 48478, 42541, 260733, 236321, 303892, 43595, 39274, 376023, 129689, 221954, 27642,
    27570, 34420, 10661, 48875, 147219, 107124, 42598, 11794, 217582, 63112, 259174, 42950, 70146,
    108367, 35053, 170145, 12404, 166306, 282697, 170364, 305014, 112868, 28489, 260920, 217729,
    169230, 80427, 95679, 111865, 235415, 35461, 142125, 405465, 266713, 288144, 112703, 113062,
    82097, 35585, 235715, 198534, 300612, 83037, 209560, 163168, 139051, 129342, 322000, 103705,
    261401, 222647, 14249, 130210, 151737, 267886, 212746, 15538, 31525, 142428, 3406, 40479,
    322852, 30574, 131550, 248247, 19253, 396824, 6547, 358641, 307138, 425442, 386226, 24556,
    134741, 92538, 216951, 329938, 329577, 413865]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [78782, 34511, 38754, 138, 27257, 49251, 34794, 195245, 45181, 235251, 10395, 79176, 553,
    298915, 34467, 123062, 10547, 48478, 163754, 39274, 260733, 27642, 42541, 78892, 376023,
    150422, 108829, 11617, 34459, 161322, 1016, 10661, 161400, 70146, 48257, 43595, 34420, 193409,
    236289, 70766, 64777, 35053, 279574, 95405, 71010, 39649, 236321, 198654, 82625, 170364,
    201270, 63112, 104745, 108367, 28489, 260920, 70684, 44593, 169230, 80444, 95679, 103391,
    176009, 64949, 35461, 405465, 266713, 288144, 211682, 113062, 268170, 82097, 35585, 198534,
    83037, 95901, 209560, 322000, 13265, 103705, 261401, 222647, 14249, 168565, 229492, 304446,
    48548, 341015, 189862, 151737, 181017, 15538, 31525, 3406, 229796, 40479, 31941, 248247,
    322905, 201859, 64264, 312341, 343229, 307138, 425442, 347718, 386226, 204363, 24556, 409740,
    216949, 106897, 329938, 389112, 169144]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [48166, 34511, 38754, 138, 78806, 45181, 553, 107824, 69705, 298915, 34459, 514, 78892, 303892,
    42541, 136217, 39274, 161400, 180253, 335515, 11617, 161322, 10661, 376023, 27570, 48257,
    189260, 42950, 70146, 104745, 46240, 176009, 63112, 481, 70766, 39377, 279574, 147229, 39399,
    1676, 95679, 170633, 198654, 72104, 341015, 5468, 44593, 35414, 158283, 95405, 280362, 64949,
    42598, 177385, 405465, 266711, 288144, 228160, 113062, 159115, 242412, 325273, 201669, 112357,
    198534, 168503, 83037, 163168, 288275, 43101, 222647, 71457, 326516, 229492, 83350, 96798,
    4205, 337601, 201270, 83615, 181017, 64206, 187193, 139530, 301962, 31525, 294385, 31941,
    194349, 3655, 409467, 322905, 64264, 19253, 213541, 202617, 343229, 358641, 397177, 207563,
    425442, 347718, 424466, 433358, 248529, 216951, 329938, 329597]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [166769, 48166, 34511, 34794, 138, 49251, 38754, 79176, 48478, 553, 69705, 298915, 514, 10395,
    136217, 78892, 39274, 303892, 42541, 34420, 236321, 94847, 42950, 48875, 176009, 27570,
    170145, 384870, 72104, 259397, 189260, 236289, 70766, 279574, 147229, 70877, 115833, 80444,
    95679, 103391, 42598, 198654, 166306, 189862, 170364, 294385, 35414, 290988, 37875, 44049,
    11839, 169230, 208243, 3724, 280362, 170633, 266713, 112703, 159115, 242412, 163168, 139051,
    43101, 341079, 229492, 4205, 341015, 41056, 83615, 181017, 267886, 64206, 212746, 187193,
    142428, 3407, 17220, 197727, 181214, 5631, 50377, 30663, 19253, 222447, 133934, 343229,
    358641, 397177, 76903, 207563, 259489, 347718, 339510, 433358, 271440, 329119, 219822, 92538,
    248529, 329597, 359578, 389112]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [21, 37517, 166769, 69637, 38771, 26654, 48166, 48813, 34396, 195208, 180173, 93957, 48478,
    266321, 248201, 43595, 94164, 139832, 123062, 45185, 239547, 26922, 78926, 27257, 140006, 514,
    205379, 34420, 10304, 34671, 279566, 79176, 94057, 61611, 42541, 43667, 208133, 94299, 48513,
    49251, 38934, 160694, 147179, 279255, 45757, 293776, 280335, 10547, 94921, 271407, 311050,
    48875, 1058, 228052, 236321, 269932, 189455, 68364, 293859, 177301, 217582, 310725, 39029,
    109464, 107124, 27570, 353843, 344028, 158050, 45369, 205828, 267664, 63210, 35438, 28144,
    34884, 158255, 286834, 169230, 158424, 111865, 243534, 42598, 94847, 128638, 142186, 111843,
    1154, 11505, 28604, 44118, 81038, 170145, 35882, 79706, 70779, 290980, 29273, 11042, 44074,
    63705, 13485, 311076, 142139, 193549, 205946, 166306, 82165, 67413, 282120, 39604, 50122,
    13323, 74399, 330369, 62455, 103290, 44029, 115778, 35231, 147219, 11067, 227850, 28587,
    282507, 112703, 167073, 160907, 139051, 284725, 123346, 54959, 137036, 117468, 147697, 197635,
    288292, 282697, 212009, 181444, 73560, 170364, 16882, 105604, 267886, 4549, 140857, 69050,
    15538, 300700, 360538, 85205, 261816, 126042, 84088, 161629, 117906, 315121, 322852, 200763,
    30628, 30663, 295009, 267202, 206861, 62068, 70698, 61803, 104619, 36040, 136624, 127502,
    188269, 322471, 80653, 188248, 12404, 127765, 187427, 63371, 361565, 322000, 223309, 151556,
    71457, 65356, 80891, 101931, 268178, 143293, 16654, 115075, 84621, 118040, 249770, 153245,
    96875, 149206, 152475, 164617, 73614, 229711, 260288, 310255, 365432, 230040, 62312, 130952,
    15439, 210993, 50976, 249534, 280511, 72653, 171190, 151869, 170463, 131026, 149276, 54666,
    170473, 140908, 3407, 267121, 132221, 164340, 304547, 290223, 197727, 320097, 162022, 313134,
    320114, 108862, 312655, 83851, 144320, 83902, 218456, 303231, 196645, 47084, 141000, 209391,
    65733, 97126, 18118, 367117, 43312, 30574, 131514, 5631, 54743, 189950, 144789, 405493,
    305193, 5735, 427068, 337788, 5839, 230322, 113941, 320828, 323039, 86715, 56943, 290409,
    188660, 19253, 38583, 86870, 396824, 256369, 305491, 6547, 254545, 213724, 271762, 19835,
    423656, 118841, 57682, 247411, 41569, 202724, 214077, 241613, 47539, 339781, 348296, 238216,
    90369, 419815, 269249, 314211, 33624, 303485, 63917, 340765, 51800, 411636, 314368, 204363,
    329201, 129428, 379323, 284292, 425753, 134694, 235382, 373680, 398435, 92538, 246775, 396534,
    62844, 185327, 345916, 78503, 373370, 233238, 337049, 319212, 139803, 354369, 419170, 217220,
    246967, 240353, 353754, 329938, 350862, 329597, 104016, 359578, 254308, 416256, 373525]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [41, 34383, 9990, 52589, 112127, 220091, 150257, 10395, 10091, 157742, 37691, 10234, 397,
    129689, 136219, 260733, 157826, 235126, 27745, 108829, 78866, 94182, 27642, 210774, 239,
    63136, 35053, 151069, 293987, 104162, 46095, 35062, 96128, 37934, 104257, 221954, 95466,
    64662, 112497, 70799, 115768, 125779, 37979, 115801, 280966, 233568, 11794, 148969, 28741,
    222862, 242412, 300613, 170027, 188486, 132060, 113389, 266383, 35416, 52809, 35078, 136412,
    95247, 12334, 30721, 70531, 2298, 208198, 163790, 28278, 180407, 112633, 208872, 320604,
    322536, 2786, 159115, 199900, 235715, 209560, 304275, 35656, 181248, 103705, 261401, 167352,
    46859, 223320, 205958, 55089, 151737, 16912, 46469, 98052, 170976, 272945, 3423, 344251,
    85052, 137508, 36823, 186725, 209393, 126397, 152113, 326540, 248661, 341422, 244594, 244617,
    309415, 290426, 188679, 32571, 429115, 400819, 342703, 388206, 378683, 216951, 353648, 266175,
    413865]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [41, 48117, 34383, 160677, 34511, 34794, 220100, 10395, 129678, 279233, 26994, 195245, 10234,
    69834, 199190, 129689, 68288, 260733, 94182, 208122, 39362, 42950, 28201, 78866, 221954, 1346,
    35053, 35062, 220358, 293987, 94358, 27642, 163797, 196429, 239, 103221, 150971, 96128, 80427,
    125779, 94799, 11794, 228324, 208895, 242412, 167324, 151737, 270402, 132060, 113379, 36823,
    357491, 266383, 35416, 1299, 70503, 70531, 1146, 64884, 115768, 2298, 28126, 208198, 28278,
    260894, 233568, 142125, 103421, 29354, 294150, 112633, 303668, 82097, 222862, 35585, 82186,
    235715, 163168, 181248, 261401, 143109, 338000, 168565, 127642, 205958, 67253, 113264, 98052,
    170976, 272945, 312982, 344251, 85052, 126373, 40479, 3586, 144939, 244594, 222447, 368429,
    6600, 406512, 368026, 297757, 156944, 252461, 412459, 216951, 135972, 266175, 317293, 413865]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [43, 38754, 48117, 34383, 160677, 226448, 220100, 10121, 26994, 129678, 199190, 10234, 69834,
    94281, 481, 235126, 68288, 136217, 39362, 28201, 27642, 101602, 220358, 293987, 303892, 69705,
    94358, 79452, 129527, 163797, 72104, 259397, 70766, 35414, 151069, 70503, 208198, 167324,
    228098, 299494, 270402, 132060, 187193, 36823, 294385, 126405, 357491, 266383, 64662, 95362,
    70541, 64884, 79646, 115768, 2298, 28126, 115833, 95679, 39553, 205848, 28278, 260894, 94799,
    64960, 103421, 29354, 294150, 228324, 181238, 159115, 193607, 222862, 242412, 82186, 163168,
    43101, 143109, 338000, 229492, 50171, 118048, 46939, 55089, 41056, 64206, 288328, 272945,
    3423, 266816, 126373, 186725, 209393, 41294, 181214, 405685, 244594, 417082, 288630, 222447,
    65894, 320425, 133626, 6600, 133934, 355702, 274744, 406512, 347718, 339510, 385825, 221831,
    324625, 233395, 353648, 26301, 333680]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [100614, 9990, 52589, 220091, 27024, 157742, 10121, 63175, 10393, 129678, 129688, 270370, 295,
    94182, 136219, 199364, 94281, 37575, 293194, 39362, 68288, 228035, 108829, 247, 157826, 46095,
    10906, 70766, 70936, 235126, 360399, 104162, 45893, 27642, 79452, 112497, 94622, 11074,
    303892, 63136, 210774, 35062, 222006, 37934, 27562, 259397, 52809, 37979, 80700, 201579,
    82186, 300613, 206013, 14448, 357830, 132050, 113389, 178396, 69705, 272002, 64662, 161418,
    209419, 70799, 35078, 163820, 30721, 150963, 299013, 205848, 115801, 280966, 228324, 242412,
    43101, 30980, 261401, 167352, 50141, 143109, 46859, 125830, 287379, 272884, 229492, 118048,
    82653, 292333, 55089, 16928, 55132, 46469, 304508, 113264, 187193, 113319, 272945, 382932,
    344251, 132557, 126379, 186725, 209393, 294385, 126397, 261488, 31950, 341422, 141193, 244594,
    305316, 310615, 274309, 417082, 309484, 222445, 376276, 320425, 32571, 342165, 307254, 423390,
    368026, 364941, 339510, 388206, 205140, 388933, 235659]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [48101, 37517, 38754, 38771, 48805, 48166, 27024, 266321, 69705, 124473, 129678, 10121, 10132,
    27222, 26922, 208466, 69834, 136217, 268024, 114842, 226448, 64491, 514, 34671, 94057, 115417,
    43667, 64153, 27290, 285994, 94358, 303753, 48513, 260689, 94281, 115400, 94010, 106960,
    61611, 34590, 481, 63987, 45961, 39304, 310725, 279255, 208133, 150318, 260806, 291005, 10832,
    39118, 396005, 311050, 69005, 272265, 408046, 139969, 45814, 138733, 94921, 66359, 68364,
    95025, 142750, 136265, 169467, 35438, 95202, 959, 314938, 195808, 108319, 205545, 303892,
    42598, 220762, 11811, 27570, 70442, 199668, 340879, 260966, 79880, 37997, 139904, 317565,
    180289, 266530, 39513, 150764, 140061, 104213, 114825, 290988, 123523, 965, 11537, 1045,
    158086, 286834, 61803, 388260, 293948, 11839, 45284, 44049, 28549, 70766, 64754, 35882,
    158238, 140313, 270046, 101602, 70980, 53902, 1283, 44074, 104753, 28587, 70698, 128638,
    95484, 147229, 96114, 140026, 95362, 70541, 163885, 95015, 63210, 103488, 28332, 266477,
    11074, 39125, 71083, 35231, 208243, 280362, 200011, 294150, 61853, 270776, 166255, 282507,
    38019, 2122, 13084, 273304, 95534, 407609, 103421, 104579, 235162, 29436, 322521, 111580,
    101271, 404020, 39987, 220510, 159115, 360454, 304008, 242412, 325273, 161915, 195859, 107937,
    14076, 351901, 39604, 110059, 341079, 284725, 111425, 228098, 72104, 117468, 270915, 2379,
    68566, 45422, 200060, 194004, 272584, 325017, 206298, 270789, 199850, 299413, 64858, 236522,
    116302, 189238, 294257, 337977, 247163, 272472, 176041, 158553, 178842, 304255, 44218, 28963,
    35642, 167314, 43101, 400907, 123346, 13321, 335599, 95679, 220451, 244203, 127502, 303971,
    46265, 130090, 382683, 140125, 308908, 54145, 62215, 384870, 241318, 272810, 163168, 206542,
    124657, 226847, 71457, 123660, 65356, 80891, 123368, 125830, 125748, 140631, 299516, 151637,
    190033, 97714, 16534, 340911, 190074, 270165, 351911, 118048, 17959, 259397, 107231, 310255,
    206013, 140825, 340093, 30061, 164292, 197665, 132050, 261422, 126276, 196219, 229579, 187193,
    407827, 164369, 341038, 330369, 401986, 294683, 136902, 200641, 319364, 148709, 161629,
    262249, 137644, 17693, 252976, 261488, 55568, 68831, 348709, 136624, 196473, 272099, 372227,
    226620, 82502, 116467, 287900, 188457, 112725, 15103, 83127, 74372, 85620, 249591, 236811,
    193737, 242435, 212295, 104983, 189776, 15166, 325289, 160986, 190390, 74399, 346266, 178296,
    131867, 118040, 301914, 262362, 40892, 50768, 96845, 137240, 40267, 74419, 181388, 72454,
    217885, 130787, 4205, 170849, 83516, 223027, 15235, 159287, 152475, 73560, 243884, 149224,
    82653, 292333, 294795, 84768, 117761, 273434, 130905, 65525, 149952, 31321, 273162, 201266,
    151752, 5468, 140451, 151769, 83615, 64206, 164647, 288320, 14534, 139530, 69050, 149076,
    301962, 131026, 105702, 110224, 38409, 209283, 364443, 108088, 212622, 143553, 159515, 152836,
    55303, 178170, 312655, 83851, 290096, 212630, 252927, 17360, 164396, 102281, 236954, 179944,
    369271, 62455, 322378, 137543, 84040, 208953, 208301, 209391, 261462, 124910, 105169, 103850,
    302557, 262232, 294385, 218164, 295087, 131503, 200763, 150126, 350902, 112855, 295009,
    350929, 354844, 62068, 187750, 267048, 105367, 167134, 31182, 115045, 72366, 17900, 131799,
    72383, 170033, 3067, 66557, 105493, 163571, 84740, 229711, 3187, 316714, 43220, 4420, 166365,
    117806, 132011, 108045, 112828, 304508, 50976, 139488, 108052, 268415, 170463, 31513, 40352,
    284887, 105097, 288357, 271614]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [46560, 132151, 312982, 255855, 291708, 108332, 262155, 209652, 82749, 181507, 56454, 49020,
    343879, 85201, 98235, 171016, 126315, 54694, 144375, 261816, 397857, 47124, 164747, 325243,
    212104, 141002, 335669, 69255, 131365, 17606, 17709, 17729, 50366, 241446, 138874, 50377,
    189950, 316728, 149433, 405736, 137706, 367400, 329670, 381504, 132837, 310527, 364314,
    230106, 125301, 341206, 132870, 273868, 400668, 352062, 431677, 331749, 406833, 171447,
    419877, 383078, 357894, 378887, 404093, 418705, 56668, 56717, 274097, 427068, 247293, 392811,
    305316, 425419, 270450, 341501, 63815, 313312, 389121, 390558, 213360, 267268, 113977, 86715,
    397911, 56959, 63833, 290413, 407050, 288630, 271033, 19253, 362646, 405534, 65894, 177609,
    320425, 182321, 333777, 287831, 182392, 360212, 195554, 333801, 344651, 87164, 350884, 213679,
    332015, 414096, 182501, 57278, 293148, 251356, 383682, 145885, 133709, 359927, 148239, 337214,
    133725, 334963, 141308, 114221, 394593, 382733, 218985, 182608, 344809, 390848, 102493,
    374213, 383769, 256553, 219042, 237838, 313454, 263426, 149634, 118841, 133934, 407102,
    416370, 6768, 253754, 149650, 230833, 20446, 274766, 32571, 260361, 425356, 334779, 183968,
    364073, 22643, 245768, 349355, 402846, 313942, 423761, 339116, 297036, 247435, 377381, 424700,
    301108, 155251, 240044, 393171, 339938, 326100, 402861, 421996, 173647, 228761, 106557, 99460,
    47539, 76472, 8586, 238207, 184158, 339958, 369498, 186546, 297221, 128301, 372067, 343229,
    90454, 173861, 264411, 394377, 360875, 264437, 403515, 402333, 358641, 284025, 353121, 402920,
    432731, 192713, 241714, 163299, 397177, 428042, 184300, 342243, 155725, 307153, 321045,
    369444, 8979, 411951, 347548, 207563, 121127, 289526, 60030, 314177, 114603, 232103, 174145,
    394904, 420582, 23680, 215728, 378404, 180103, 422709, 365405, 328813, 349603, 259489, 369001,
    320374, 418285, 301189, 379799, 350322, 353327, 394007, 60215, 412652, 176551, 63874, 330606,
    53255, 165404, 204001, 324404, 174353, 337287, 393338, 184734, 264860, 371913, 178899, 399216,
    342479, 24117, 319864, 48392, 197252, 33740, 174518, 347718, 121541, 339510, 63917, 248478,
    353362, 166707, 349785, 399264, 370305, 433358, 174593, 204258, 385825, 24422, 121645, 430121,
    174608, 271440, 371014, 248525, 371511, 77374, 373289, 385016, 385296, 271352, 376927, 156643,
    134133, 297836, 408199, 236267, 121788, 252258, 91853, 219661, 156758, 426318, 146308, 350704,
    429383, 425382, 403701, 276963, 377807, 121950, 277007, 156860, 331267, 402205, 418514,
    428850, 329201, 42222, 301724, 326240, 122019, 219751, 122041, 345686, 345701, 216594, 216644,
    290661, 134694, 235382, 324625, 285322, 225978, 325475, 433276, 252339, 270353, 265545,
    371797, 387551, 210496, 424039, 141602, 315502, 317346, 391546, 148504, 278910, 248529,
    269473, 122369, 378611, 265660, 391113, 342937, 424173, 284412, 157109, 301461, 281541,
    204681, 240689, 48062, 122507, 52408, 175384, 217139, 135647, 326976, 427957, 429086, 135664,
    52426, 204793, 226141, 433634, 277579, 26073, 394170, 210863, 122692, 217204, 66240, 337964,
    217274, 26176, 139275, 61411, 325135, 252701, 217339, 327070, 372414, 388933, 279145, 217390,
    217393, 100522, 136104, 235659, 329597, 314862, 354947, 176812, 185688, 271290, 359578,
    427017, 160626, 363846]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [21, 166769, 34396, 43562, 66778, 26627, 103009, 124417, 69811, 52571, 69667, 125131, 53392,
    205426, 61588, 94166, 310425, 180173, 239547, 78926, 270370, 208489, 64035, 43606, 10304,
    293776, 64535, 49241, 61583, 68311, 26731, 280293, 94458, 34697, 358, 260741, 26715, 37575,
    247, 94299, 279566, 79452, 287954, 188215, 94847, 293194, 27864, 48875, 136396, 175805,
    205578, 129527, 48908, 166007, 228035, 79646, 209419, 136296, 136347, 243534, 157826, 45369,
    248829, 35032, 368553, 80371, 11428, 272331, 44029, 70936, 299013, 227848, 359962, 79706,
    37875, 70799, 70969, 11059, 169230, 63321, 115833, 49976, 195360, 64662, 150716, 63277, 29273,
    111843, 1663, 104619, 205848, 36040, 199736, 115691, 27562, 375263, 170145, 196577, 112703,
    64160, 300361, 68497, 95631, 30721, 39548, 1639, 267664, 39553, 111865, 44118, 193919, 80965,
    130394, 198672, 13985, 107200, 82186, 2973, 268562, 46859, 55699, 96875, 46469, 117825,
    255949, 344201, 206813, 272962, 163274, 285450, 348739, 84301, 40533, 80561, 45233, 142186,
    1154, 63709, 284661, 11505, 180525, 271544, 12680, 30806, 46281, 110008, 71340, 178060,
    151228, 163602, 164132, 300613, 304038, 139051, 176056, 181279, 30980, 187772, 209189, 29856,
    14317, 229492, 197635, 262039, 338148, 205970, 310228, 16883, 260288, 365432, 267886, 140857,
    321298, 84897, 280511, 113319, 218067, 209314, 85223, 171085, 65733, 117306, 62538, 117906,
    206197, 223527, 103290, 1543, 28341, 54023, 272533, 112967, 201579, 136661, 163125, 167073,
    164432, 3016, 331056, 378072, 101434, 158663, 151556, 54959, 101931, 65385, 362051, 53084,
    291363, 17949, 40845, 125896, 50171, 153245, 140409, 212041, 40968, 300519, 55089, 118074,
    46208, 107513, 4410, 255328, 164278, 67223, 239721, 180676, 230040, 126243, 229964, 62312,
    84835, 66581, 151869, 98058, 369573, 46533, 142428, 382932, 140908, 147816, 3407, 290223,
    151987, 320097, 15732, 83829, 65680, 361643, 190500, 132433, 372510, 211141, 65253, 126042,
    144391, 196661, 30412, 103828, 97126, 124771, 161027, 5021, 5024, 17585, 209714, 129374,
    144539, 294736, 30628, 86302, 190918, 5692, 285527, 405685, 320260, 141193, 422848, 133328,
    323039, 305409, 145353, 413477, 244843, 305491, 428904, 396068, 118600, 19835, 354803, 141273,
    111746, 57483, 296019, 355702, 138131, 241155, 247411, 146173, 32480, 332236, 309654, 150030,
    179761, 238147, 243024, 90239, 340249, 120745, 348298, 432483, 418471, 128324, 192644, 59685,
    174028, 269249, 59834, 9019, 431362, 417327, 366371, 425184, 23746, 163326, 425424, 33624,
    203983, 257595, 232299, 121233, 24143, 264904, 174470, 348053, 156477, 339520, 420596, 51800,
    347836, 174941, 129436, 387957, 134653, 373680, 353519, 324697, 424536, 122333, 413389,
    345868, 405001, 315533, 298557, 93155, 252642, 135798, 401921, 252682, 333604, 246967, 136058,
    104016]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -4, -1) (1, 0, 1)
  c44 = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [93895, 157742, 220091, 26838, 38934, 10393, 69618, 107018, 37539, 93957, 45185, 139832, 199364,
    63175, 94261, 64454, 42541, 157746, 27078, 43709, 140006, 236321, 243543, 199663, 295, 189455,
    269932, 284627, 49303, 10547, 150545, 26792, 34932, 272002, 210774, 1105, 280966, 385134,
    10906, 112497, 63307, 1058, 344028, 37934, 268236, 70779, 53998, 266639, 163797, 95509,
    158424, 29306, 139964, 188269, 177374, 107346, 14113, 315008, 81510, 222400, 113389, 300700,
    31580, 281631, 326701, 137521, 46654, 14674, 53978, 35062, 125641, 28252, 125779, 37979,
    13485, 293230, 54766, 142839, 209019, 320455, 400881, 81406, 14089, 13178, 83039, 82354,
    284748, 140360, 176115, 175923, 115075, 372244, 170331, 212009, 294599, 149276, 193778,
    267121, 149281, 18048, 181151, 261788, 209393, 147582, 5629, 322687, 242498, 376276, 86870,
    397569, 427585, 381798, 209940, 251378, 41533, 87643, 352506, 8571, 76603, 314211, 360129,
    345608, 303485, 197208, 419548, 333227, 417343, 390148, 78061, 252326, 329469, 350795, 205140,
    375597, 350862]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -8, -1) (1, 0, 1)
  c45 = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [100612, 195208, 108705, 37539, 269597, 69618, 107018, 26994, 10393, 27078, 93957, 10097, 38934,
    142043, 94261, 139305, 108277, 205379, 107824, 104123, 199190, 39274, 10735, 104366, 43709,
    49303, 39362, 103223, 266383, 112497, 236321, 269932, 45879, 222006, 166945, 199663, 140006,
    63307, 220358, 291477, 385134, 290151, 34932, 53978, 35414, 70501, 103391, 188238, 79559,
    2341, 3796, 158202, 1592, 34884, 151069, 268096, 272420, 139954, 11372, 80078, 242274, 64960,
    13485, 209019, 200184, 187427, 63371, 228196, 209175, 249770, 143356, 50811, 326701, 46654,
    268236, 125641, 163797, 11042, 80444, 49950, 46723, 311076, 272711, 325741, 44166, 209130,
    4015, 400881, 115010, 222858, 52838, 67413, 304276, 49783, 315008, 228218, 175923, 115075,
    96825, 46939, 97954, 294599, 343433, 253933, 313088, 288219, 17022, 30246, 218107, 281631,
    249776, 83902, 137521, 40434, 293544, 18118, 85445, 54741, 350484, 209731, 302014, 405504,
    312315, 86870, 396824, 397569, 87042, 211229, 394514, 223910, 208589, 41533, 62641, 62663,
    87643, 38623, 8571, 334033, 76852, 379279, 360129, 303485, 69309, 390148, 265366, 252326,
    92271, 26301, 350862, 185640]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -8, -3) (1, 0, 1)
  c46 = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [111266, 108705, 285439, 26820, 78806, 43848, 107879, 139832, 39078, 108277, 69762, 139305,
    37669, 104069, 104123, 157746, 375980, 322447, 11653, 64454, 94200, 69945, 45875, 104366,
    281559, 37769, 70284, 284627, 295, 38934, 107824, 312799, 45788, 220358, 79918, 205379, 34913,
    70501, 2341, 315008, 39274, 35414, 68371, 1267, 38962, 46121, 1519, 268096, 125221, 369339,
    223112, 13485, 268487, 269971, 3796, 304160, 195280, 14176, 30037, 242927, 70582, 94996,
    268236, 163797, 101577, 158139, 49950, 64960, 85600, 209019, 272711, 304265, 83039, 49783,
    103703, 228218, 81510, 97640, 123675, 284750, 158680, 304773, 364429, 115075, 73469, 138812,
    343433, 288219, 56400, 371572, 51003, 190199, 194240, 83714, 326701, 381383, 177467, 40434,
    137655, 105247, 181214, 54741, 322687, 3655, 177577, 209731, 425129, 312315, 87042, 211229,
    309606, 296128, 421946, 392510, 428941, 238682, 406939, 398452, 249711, 279129, 210612, 26301,
    350862, 185640]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, -8, -3) (1, 0, 1)
  c47 = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [111266, 93895, 108705, 285439, 26820, 107879, 43848, 139832, 10393, 26838, 108277, 93957,
    37669, 63177, 69618, 64454, 53413, 236321, 11653, 39078, 94200, 107824, 45788, 37769, 295,
    312799, 39294, 37961, 281559, 284627, 260939, 34913, 103391, 70284, 303719, 39274, 10561,
    1105, 101577, 267635, 3796, 38962, 46121, 1519, 104594, 125221, 269971, 81510, 157746, 79123,
    210774, 70582, 112497, 163797, 1435, 28360, 70501, 95509, 36028, 303703, 188269, 288048,
    304160, 2500, 282421, 49783, 103703, 123675, 284750, 209598, 102106, 364429, 73469, 222400,
    193778, 82719, 83714, 181151, 381383, 137521, 3589, 137655, 105247, 153034, 5629, 322687,
    313385, 429021, 87042, 234206, 211229, 427585, 145963, 87643, 42182, 406939, 240918, 204837]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, -8, -1) (1, 0, 1)
  c48 = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [21, 48117, 34396, 108705, 66776, 269597, 26627, 38845, 103009, 52571, 157817, 43848, 125131,
    78806, 26994, 61588, 199190, 142043, 107018, 27078, 205426, 64035, 180177, 48884, 239547,
    104069, 205379, 49241, 94183, 38934, 69762, 45181, 64535, 61583, 68311, 126940, 48239, 49303,
    280293, 279566, 108277, 107824, 10304, 10735, 94458, 104123, 79452, 308, 139305, 39362,
    104366, 322447, 290002, 385134, 39274, 27864, 45879, 248829, 180253, 319317, 217497, 220358,
    205578, 129527, 70501, 79646, 222006, 125661, 48908, 272420, 79996, 11592, 79559, 166007,
    160879, 103223, 266383, 158202, 79904, 11899, 103034, 35032, 1366, 115846, 243534, 291477,
    11797, 44029, 95104, 63277, 80371, 1676, 359962, 129769, 80631, 233644, 28341, 163797, 151069,
    142186, 28126, 1663, 115691, 82815, 177385, 375263, 290151, 70582, 100978, 54061, 1543, 30716,
    1130, 163826, 310438, 63709, 199769, 11428, 227848, 125221, 221449, 29321, 268487, 3796,
    12680, 266967, 71796, 308960, 177374, 13985, 107200, 201669, 140348, 140144, 187762, 117825,
    40434, 132450, 46654, 65726, 3589, 53965, 71513, 1267, 80561, 45233, 37875, 70877, 1617,
    101577, 39548, 268096, 293889, 115833, 95547, 36040, 107306, 369339, 44118, 351038, 29354,
    147267, 198640, 104626, 254674, 304179, 268124, 178116, 325741, 355298, 400881, 220174, 52838,
    44189, 164081, 400356, 163602, 304038, 233704, 331056, 54560, 228218, 299494, 55699, 97826,
    258473, 197635, 82612, 50811, 138812, 205970, 236708, 343433, 36515, 164278, 65586, 140857,
    321298, 63421, 218071, 85030, 209315, 46576, 46608, 85223, 30365, 126344, 242927, 56167,
    161027, 117306, 17593, 85445, 171124, 139173, 117906, 131379, 137655, 285450, 5146, 54741,
    350484, 348739, 152113, 103290, 94996, 35414, 268236, 1377, 29273, 104594, 104619, 80444,
    103391, 49950, 39553, 64960, 116052, 117360, 190325, 299329, 147307, 188315, 170141, 205946,
    179442, 201661, 193607, 222858, 82186, 167091, 2973, 82419, 109553, 315008, 181265, 200313,
    206562, 255325, 243297, 158663, 54959, 109756, 158680, 326516, 127303, 65385, 362051, 96798,
    125896, 15210, 419464, 73469, 242376, 96875, 335600, 111927, 97954, 40968, 162249, 56385,
    167490, 107513, 255328, 67253, 288219, 127106, 250390, 200469, 255804, 371572, 51003, 190199,
    73858, 194240, 209278, 162306, 140479, 140908, 3447, 30246, 313038, 218107, 17220, 290223,
    273532, 151987, 85154, 46595, 36738, 334193, 190479, 111669, 65680, 281631, 29112, 294923,
    85258, 209359, 15940, 132433, 372510, 144391, 62467, 299991, 229626, 267176, 4948, 143640,
    311673, 85846, 149101, 30628, 3655, 161640, 206193, 97203, 262625, 144800, 118286, 408289,
    190918, 380332, 177577, 244473, 5692, 209731, 312281, 267232, 218730, 244594, 337671, 429741,
    244637, 431469, 249035, 417054, 230477, 365718, 425129, 323039, 145353, 64264, 106127, 312315,
    407710, 244843, 213541, 87042, 6600, 349022, 138029, 394514, 230606, 396068, 87202, 400205,
    206995, 330458, 337497, 118764, 202617, 296019, 427985, 309654, 23030, 184103, 155525, 192644,
    280596, 340277, 194942, 23460, 76852, 221802, 232012, 269249, 349493, 176507, 345504, 307278,
    60067, 417327, 184421, 257495, 232148, 9240, 425184, 360129, 349685, 393999, 328908, 343904,
    156249, 203983, 410502, 162797, 424466, 339520, 199160, 174941, 252326, 238682, 92271, 298065,
    398452, 403123, 353519, 66097, 285892, 219922, 424536, 416238, 333362, 345864, 122388, 277509,
    233238, 350781, 61273, 135812, 279129, 210612, 298772, 235006]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -4, -3) (1, 0, 1)
  c49 = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [166769, 100612, 69618, 37539, 34383, 43562, 69667, 310425, 180173, 124417, 78926, 10097,
    220100, 53392, 43606, 293776, 188215, 199663, 94847, 358, 44634, 48875, 195360, 34932, 100885,
    94261, 140006, 287954, 375980, 53978, 208823, 94544, 253933, 163274, 43715, 95631, 28186,
    169230, 136296, 136396, 222731, 71298, 112703, 187427, 198672, 166310, 228196, 268562, 209175,
    260288, 137382, 55160, 344201, 272962, 125641, 261048, 68497, 28252, 11042, 2298, 10944,
    284661, 63321, 94799, 11372, 27562, 242274, 378819, 29400, 71340, 151228, 139051, 176056,
    151556, 209189, 175923, 143356, 338148, 46939, 294599, 67223, 239721, 126243, 267886, 46533,
    3407, 309057, 137521, 226519, 293544, 233831, 129374, 30663, 19350, 62574, 19444, 133626,
    111746, 138131, 296125, 238119, 8571, 432483, 420396, 342165, 345475, 366371, 278617, 420596,
    329119, 390148, 92538, 308269, 122876]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -8, -5) (1, 0, 1)
  c50 = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [63070, 166768, 69618, 100612, 37539, 310417, 34383, 298915, 49509, 38876, 43606, 10097, 26884,
    26654, 157885, 199413, 78892, 286008, 94465, 177301, 293987, 94215, 220100, 553, 100885,
    195360, 69945, 34932, 39377, 115886, 94544, 11617, 43715, 44634, 287954, 10504, 53978, 44593,
    115778, 208823, 267059, 161322, 94261, 44556, 375980, 104745, 80346, 80608, 279574, 28186,
    158139, 335515, 11372, 48257, 322471, 266711, 222731, 187427, 228196, 65433, 137380, 346772,
    55160, 163274, 34884, 136413, 39399, 95631, 28252, 2298, 10944, 269911, 94799, 114864, 53865,
    239787, 71340, 272485, 113062, 359982, 200241, 389022, 83350, 143356, 338150, 46939, 337601,
    17022, 243944, 85760, 309057, 176969, 226519, 293544, 126390, 129374, 170601, 131550, 340099,
    322905, 201859, 335949, 6589, 182592, 114238, 420419, 345475, 278617, 329119, 412728]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -8, -7) (1, 0, 1)
  c51 = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [266309, 63070, 166769, 37539, 340027, 34383, 26884, 43606, 49509, 298915, 79123, 286008, 430,
    199413, 26715, 157885, 44634, 281559, 199662, 163741, 39078, 220100, 10330, 842, 26940, 69945,
    61678, 358, 188215, 100885, 63605, 115886, 136346, 269959, 193351, 94261, 61690, 10504, 53978,
    38962, 208823, 11845, 94544, 293544, 375980, 300361, 39377, 279574, 291514, 112545, 158139,
    94799, 376049, 266711, 222731, 195280, 12720, 377877, 82106, 304773, 4873, 53594, 107067,
    80608, 125641, 104439, 168458, 34884, 136413, 39399, 28186, 210953, 108383, 10944, 63321,
    11942, 49551, 48257, 1857, 322471, 180525, 71298, 239787, 272485, 359982, 200241, 65308,
    228196, 151228, 243661, 50597, 143356, 65433, 198617, 337601, 300519, 310228, 137380, 17022,
    55160, 313002, 15995, 196660, 288344, 309232, 331548, 170601, 340099, 327498, 352221, 201859,
    270464, 139709, 120745, 8571, 297190, 286466, 289483, 345473, 433088, 278617, 179848, 286140,
    226002, 135798, 141847, 399610]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, -8, -7) (1, 0, 1)
  c52 = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [111266, 285437, 166769, 180173, 39078, 43562, 157746, 199413, 53392, 43606, 316922, 139832,
    26731, 37575, 26715, 281559, 11653, 34697, 293192, 37769, 66797, 195360, 69945, 79123, 48875,
    284627, 260741, 287954, 38962, 115886, 11059, 136296, 136347, 27562, 375980, 53594, 53978,
    368553, 299013, 158139, 63321, 195280, 304265, 268562, 152197, 272962, 94261, 209419, 46254,
    30721, 150631, 269971, 376049, 271544, 103552, 83037, 201213, 151556, 304773, 364429, 404045,
    338148, 260288, 4873, 83714, 288344, 267195, 233831, 352221, 428904, 213763, 133901, 323349,
    249711, 60787, 289802, 135798, 141847, 350794]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, -8, -5) (1, 0, 1)
  c53 = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [9937]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, -4, -3) (1, 0, 1)
  c54 = m54 := by decide +kernel
private theorem sp54 : fastSparse 24 30 m54 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [9937]
private theorem eq55 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, -4, -1) (1, 0, 1)
  c55 = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [21, 93895, 69618, 157742, 63102, 208489, 69705, 226448, 136228, 514, 125501, 139832, 26838,
    52581, 10491, 52611, 147107, 68274, 37575, 94014, 64155, 346, 64454, 295, 27222, 272002,
    34597, 49303, 69834, 64535, 103061, 136219, 270370, 253597, 10906, 10924, 27792, 281605,
    79495, 39193, 272331, 293192, 322417, 125579, 376002, 37961, 169467, 311430, 28173, 287954,
    210774, 408046, 49329, 267635, 111329, 813, 124499, 103394, 282348, 163741, 109432, 64107,
    175805, 303719, 286077, 287986, 64700, 139363, 49664, 310175, 80166, 196029, 259361, 11345,
    37979, 197536, 243543, 261006, 127271, 284627, 260939, 368553, 150716, 161418, 101577, 11067,
    188390, 115833, 95520, 128638, 112497, 39513, 39553, 30721, 35109, 11036, 95416, 1663, 299013,
    101639, 1543, 52809, 45284, 1105, 70969, 54023, 1134, 28360, 11839, 43749, 272351, 53757,
    64934, 63210, 53998, 96124, 95509, 205848, 70779, 95631, 64914, 1698, 227850, 64782, 70801,
    1154, 286834, 3724, 158151, 70799, 104753, 71042, 293948, 61750, 28466, 28482, 303971, 130090,
    96153, 369134, 357752, 220405, 288048, 299179, 112967, 229439, 71544, 252774, 284807, 286826,
    101304, 54305, 159018, 179437, 84380, 158527, 39721, 166255, 116704, 82222, 223605, 112473,
    5358, 236189, 13170, 158594, 139051, 43101, 256052, 110063, 268562, 30980, 103703, 187772,
    82439, 46853, 38391, 129346, 221206, 341015, 255758, 244056, 40306, 244066, 218058, 344150,
    84974, 31513, 284887, 190214, 110248, 85016, 41186, 181106, 31586, 181708, 181151, 62387,
    361643, 261788, 262192, 17401, 140969, 132557, 98264, 294683, 113485, 31813, 322243, 132662,
    61986, 335669, 97126, 123902, 220446, 153034, 62060, 43342, 313150, 206197, 350929, 310311,
    112891, 208322, 340677, 189586, 29360, 180525, 196487, 54766, 80700, 226751, 112633, 140595,
    241204, 222717, 188248, 36160, 96249, 39918, 160890, 250623, 104822, 310212, 179371, 179298,
    300395, 206337, 250651, 272726, 2650, 201644, 43970, 151108, 2043, 71340, 400885, 116321,
    2878, 200226, 273304, 107346, 72990, 164081, 13149, 164132, 167302, 3018, 95886, 73024, 62289,
    235486, 254521, 81453, 291568, 123346, 81510, 96604, 404889, 292509, 29856, 284750, 71498,
    35682, 96796, 176115, 268676, 74407, 56350, 84649, 74419, 282697, 195437, 4158, 212517, 4250,
    222400, 294581, 149224, 107484, 193778, 255830, 288357, 382932, 266810, 312982, 397885,
    241405, 262147, 109036, 148795, 190249, 201375, 287468, 17245, 36700, 116536, 105142, 282132,
    164403, 45581, 255978, 196645, 369271, 171232, 290063, 141000, 317733, 131341, 62482, 126379,
    137603, 124771, 16206, 137655, 14703, 386182, 152052, 201502, 322848, 223074, 50366, 31929,
    193848, 112855, 178228, 5249, 113561, 186078, 12610, 269971, 272544, 239606, 266690, 293230,
    29428, 12716, 282421, 272584, 322536, 130442, 178251, 111369, 67102, 206401, 300587, 294220,
    127765, 331631, 151185, 291543, 240422, 67409, 54473, 229335, 73011, 357217, 46408, 130026,
    97618, 223634, 137036, 14292, 36390, 130270, 116498, 354418, 65086, 181378, 140722, 102186,
    16789, 408420, 143470, 261703, 132221, 65652, 66619, 197517, 149281, 273532, 209314, 98177,
    40396, 85100, 18048, 15835, 212630, 208531, 181567, 164764, 196661, 30412, 17557, 56507,
    131399, 85500, 149101, 16281, 102340, 74092, 261488, 186737, 5240, 74124, 351574, 36110,
    45422, 81020, 236731, 104795, 200087, 112647, 54817, 325660, 254910, 186903, 300407, 339660,
    101174, 272884, 319381, 4833, 147816, 171213, 151987, 341038, 199961, 38503, 144539]
private theorem eq56c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [223092, 5629, 423040, 373582, 393710, 248693, 400966, 383536, 230195, 239969, 86374, 418709,
    56677, 56717, 331345, 148045, 251007, 268876, 5800, 268888, 251009, 18782, 392811, 218711,
    285002, 313251, 271033, 6285, 242502, 258621, 32164, 415977, 288702, 429021, 320425, 196856,
    362687, 305491, 234206, 402278, 235797, 182394, 380003, 291054, 305596, 311311, 145712,
    287848, 271729, 182501, 102477, 118600, 57311, 19835, 274496, 344673, 354803, 400335, 400176,
    145885, 288783, 396870, 358034, 337214, 133725, 65931, 352341, 350273, 402055, 145969, 20023,
    410984, 390836, 344809, 118773, 20269, 316291, 380214, 208348, 182714, 422591, 219088, 41552,
    392302, 57724, 253752, 87643, 172065, 134011, 287570, 32563, 254782, 119101, 422624, 358264,
    323658, 406477, 402209, 288961, 372837, 352685, 352701, 251644, 403298, 191771, 179673,
    275034, 58009, 114299, 129267, 114319, 408924, 422899, 166127, 293340, 159817, 67891, 183408,
    387167, 220661, 202803, 332613, 402448, 58535, 328029, 255250, 179713, 180083, 33067, 306506,
    89038, 192212, 231565, 22044, 214702, 154723, 345299, 345334, 356108, 372948, 267511, 41820,
    348029, 318395, 376584, 296759, 208382, 386289, 219291, 328238, 111501, 214793, 401435,
    412052, 409030, 59066, 296820, 283655, 316439, 418443, 194835, 120035, 425541, 203271, 296907,
    376624, 275741, 89416, 383990, 278454, 296940, 162628, 249871, 75940, 410268, 220683, 176905,
    420733, 51592, 173317, 412782, 51602, 285134, 257238, 192607, 247762, 108652, 269226, 120745,
    47572, 394840, 406512, 8571, 412791, 120757, 424444, 23165, 369498, 380791, 347431, 23170,
    51668, 76603, 325412, 289300, 429026, 303427, 329865, 215515, 428283, 386839, 240622, 203615,
    270321, 99660, 394904, 33523, 297312, 184501, 9251, 425184, 23729, 23746, 433766, 423390,
    377733, 333075, 90877, 369001, 425568, 9445, 156169, 321257, 234516, 9459, 156176, 395645,
    163324, 280192, 91021, 429051, 184591, 333091, 187456, 386360, 60252, 318748, 174353, 156296,
    291271, 121233, 377762, 365200, 184760, 106651, 60329, 370270, 370274, 210839, 179827, 297580,
    414975, 193191, 376891, 207783, 264906, 156477, 77082, 427681, 386921, 9523, 174526, 339510,
    350968, 195166, 193257, 385115, 199164, 265020, 358883, 44512, 265047, 385825, 24422, 33799,
    248525, 187397, 156600, 314406, 355109, 216280, 284176, 347836, 156653, 310107, 282006,
    146404, 235868, 300167, 129436, 326832, 382432, 302288, 412446, 175032, 92347, 325500, 350016,
    386947, 388788, 240918, 325512, 257956, 392523, 78239, 217012, 234813, 290721, 284441, 233128,
    359173, 368259, 407475, 34037, 422485, 359222, 333481, 330708, 377153, 280729, 366979, 260056,
    160535, 52377, 188099, 308587, 93176, 327038, 370577, 429086, 122628, 175447, 204837, 350187,
    394170, 248550, 210578, 343043, 93374, 388914, 227683, 329469, 248187, 228009, 394176, 422507,
    26165, 61399, 66256, 308725, 308747, 329528, 234981, 106902, 375589, 353697, 220071, 136112,
    122982, 359668, 386657, 176812, 425002, 123004, 160626, 308820, 279230, 353824, 175706]
private theorem eq56c450 : m56c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -2, 1) (1, 0,
  1) c56c450 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -2, 1) (1, 0, 1)
  (c56c0 ++ c56c450) = m56 := (fastChain eq56c0 eq56c450)
private noncomputable def c57 : List Nat :=
  [66304, 66879, 9971, 93910, 315665, 48166, 34410, 93957, 108705, 66776, 129688, 53409, 269869,
    10393, 529, 53429, 111537, 142043, 48817, 94153, 199391, 26820, 285629, 61605, 199364, 112127,
    166769, 208662, 27212, 220091, 112235, 106960, 34697, 63177, 42674, 38789, 286003, 52571,
    243476, 239547, 157842, 44557, 252724, 78926, 10167, 260741, 285439, 208133, 157826, 333723,
    78842, 68311, 138723, 322201, 80029, 312825, 94847, 66359, 139964, 42606, 205441, 61678,
    236321, 208703, 39577, 166950, 10198, 44637, 211437, 95202, 385134, 78942, 10186, 10640,
    290019, 317548, 317526, 327124, 161349, 258416, 68497, 111843, 79242, 63683, 211492, 39102,
    385419, 35882, 63277, 163885, 70981, 115912, 44801, 166238, 115745, 94622, 49617, 1671,
    158139, 36040, 79540, 28604, 268128, 222547, 103290, 261039, 38960, 95357, 49918, 70954,
    101631, 158927, 327176, 152463, 116949, 132327, 294898, 241419, 132570, 53961, 64160, 266853,
    150786, 49886, 101005, 142162, 1101, 163820, 147229, 151066, 63301, 49976, 28719, 163770,
    64395, 2421, 243625, 320604, 80756, 250201, 175869, 45485, 84358, 161440, 56282, 48960, 64997,
    200256, 35618, 201138, 128822, 268550, 167352, 129491, 55762, 262039, 236684, 124749, 254710,
    278163, 143506, 167536, 98106, 65644, 147512, 206688, 15659, 320099, 255955, 85174, 85240,
    343469, 211141, 17451, 261837, 132597, 144424, 117202, 200641, 126352, 80491, 64662, 94996,
    196009, 290988, 321884, 266639, 136412, 95218, 140030, 101014, 70565, 169230, 199774, 150760,
    108382, 39857, 49599, 13462, 223148, 81043, 30770, 322520, 304160, 200852, 2471, 209452,
    236468, 12757, 123303, 200948, 67344, 96315, 285695, 2662, 180596, 72915, 201623, 72940,
    74310, 360405, 82113, 128790, 82252, 16409, 351637, 81425, 236618, 239586, 83039, 327311,
    176056, 123631, 242293, 80822, 223309, 208282, 151556, 130186, 229369, 67449, 110084, 123368,
    244019, 126149, 56327, 45533, 116517, 55823, 55030, 374603, 195874, 241282, 74509, 140755,
    130817, 311194, 187616, 65619, 164340, 300700, 131151, 370723, 282252, 159533, 189929, 144356,
    273237, 250717, 171100, 17483, 293544, 253560, 55482, 294969, 18118, 161629, 16167, 74015,
    363941, 5050, 235509, 338181, 55545, 18174, 43305, 17712, 376097, 30574, 241439, 62019,
    350485, 356710, 249600, 206211, 325323, 112901, 237029, 410974, 144906, 171627, 393733,
    133262, 148021, 290350, 56781, 18800, 19884, 310960, 337497, 118657, 118716, 401135, 207047,
    57461, 207099, 344845, 202480, 430688, 245084, 247411, 365865, 323330, 171938, 6768, 421095,
    364644, 287770, 58479, 306442, 365996, 202841, 395304, 416544, 428225, 172977, 421696, 126685,
    257133, 383936, 58890, 416922, 231705, 275611, 275630, 173130, 336366, 23108, 8609, 51691,
    388647, 312035, 162759, 210371, 351320, 340596, 412930, 9710, 333227, 9744, 417793, 184938,
    216298, 225638, 307850, 185017, 403748, 42227, 225937, 385032, 235384, 216728, 379359, 48755,
    372397, 366893, 62904, 146793, 61150, 165758, 377169, 298557, 289903, 266008, 204851, 330773,
    135798, 357470, 234898, 407814, 252682]
private theorem eq57 : m56 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -4, 3) (1, 0, 1) c57
  = m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [267834, 34396, 34322, 9990, 93929, 48813, 69658, 26944, 157769, 157798, 45719, 205429, 268010,
    94198, 397, 147124, 260157, 281561, 111514, 45185, 37743, 44077, 34745, 49221, 148650, 48908,
    115846, 217582, 169435, 35925, 193500, 104613, 167013, 123129, 129868, 157810, 198452, 70698,
    101543, 270044, 101588, 46703, 45381, 235126, 210910, 300600, 71853, 268304, 243658, 127476,
    343421, 268235, 35062, 161518, 35202, 1299, 11988, 150774, 266477, 1638, 11525, 37908, 28741,
    209032, 46770, 12867, 12890, 346253, 209080, 2264, 13132, 82998, 261401, 261280, 253536,
    80891, 109582, 222961, 300506, 259759, 252908, 55396, 110310, 46670, 206096, 30382, 153531,
    400401, 373930, 182120, 344742, 274562, 19905, 423026, 389411, 87325, 241551, 20096, 358558,
    282146, 128332, 234446, 385265, 290661, 249388, 390682, 259019, 409771, 108681, 239193]
private theorem eq58 : m57 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -8, 7) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [48101, 100614, 34396, 9990, 180173, 48813, 69637, 169435, 157810, 201, 45185, 280293, 49221,
    147124, 26922, 397, 107804, 269932, 94198, 228052, 107105, 310725, 115846, 129868, 34745,
    217582, 68364, 46703, 123129, 180191, 94281, 112140, 101543, 38989, 235126, 115801, 180562,
    375673, 268304, 151497, 343421, 85080, 320718, 70698, 35062, 125703, 101588, 107966, 45381,
    61803, 150636, 11525, 28741, 169824, 148779, 205946, 2776, 82082, 82097, 167073, 178060,
    13132, 160986, 153245, 85664, 170463, 143449, 170973, 132231, 161459, 85223, 40459, 273621,
    115183, 140571, 182120, 344742, 19905, 389411, 87325, 355672, 327768, 87695, 302761, 128332,
    403564, 404577, 106677, 410547, 373289, 318912, 219751, 290661, 134694, 259019, 387016]
private theorem eq59 : m57 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -8, 5) (1, 0, 1) c59
  = m59 := by decide +kernel
private theorem sp59 : fastSparse 24 30 m59 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat := [9937]
private theorem eq60 : m57 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, -8, 5) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat := [9937]
private theorem eq61 : m57 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, -8, 7) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [48101, 37517, 34396, 48813, 48166, 93957, 266321, 66778, 166769, 129688, 10393, 53429, 78926,
    53392, 125131, 239547, 43667, 180173, 63177, 199364, 10121, 94299, 286003, 26715, 94458,
    94281, 68311, 260741, 303753, 124473, 26922, 208466, 34561, 157826, 34697, 312128, 293859,
    208133, 302480, 45369, 279255, 138733, 94921, 310725, 10547, 228052, 11811, 95095, 27864,
    139964, 236321, 42606, 10132, 45889, 95202, 150545, 129771, 269932, 79880, 26731, 39577,
    68364, 129156, 945, 385134, 260966, 180191, 49578, 111843, 61803, 169230, 243534, 199668,
    290988, 290019, 1045, 44029, 261039, 115912, 268128, 70698, 115745, 35882, 68497, 28604,
    37908, 194004, 170145, 64160, 101005, 27937, 142162, 266639, 29273, 266477, 195360, 375263,
    61853, 375453, 164432, 178060, 161629, 103290, 64662, 64754, 49918, 35231, 136412, 94622,
    29306, 11074, 49648, 36077, 169813, 13462, 68423, 249517, 206298, 2122, 220496, 159115,
    167073, 242412, 325273, 166285, 82252, 304038, 83039, 176056, 149158, 284725, 13323, 158663,
    151556, 209189, 14317, 262039, 72474, 170455, 113389, 170973, 3472, 85223, 171085, 261816,
    250717, 261837, 144424, 55482, 273621, 163272, 294385, 18174, 17693, 131503, 50377, 350902,
    237029, 94996, 147229, 140026, 95362, 150971, 1639, 63301, 150760, 199736, 111865, 127502,
    188269, 12624, 116119, 378819, 80643, 271544, 169824, 140074, 46291, 142139, 201579, 163125,
    304008, 103652, 62273, 200256, 261225, 300613, 315012, 54938, 208282, 71457, 80891, 250326,
    31092, 160986, 197635, 249770, 83398, 16717, 40892, 137232, 40267, 55806, 72454, 85664,
    243884, 46533, 260306, 152603, 4852, 267121, 164340, 300700, 131151, 144211, 290223, 181507,
    56454, 161459, 31614, 241419, 83851, 17360, 240770, 290839, 273237, 51141, 331339, 148709,
    65733, 272962, 18118, 161027, 74015, 209714, 218164, 262249, 147582, 43312, 84217, 31950,
    190918, 133262, 56781, 262698, 341422, 182120, 270241, 19253, 222445, 376276, 378992, 182309,
    38594, 195554, 425288, 383211, 427585, 293148, 254564, 133709, 32288, 209934, 209940, 224079,
    410114, 57483, 202572, 138126, 415375, 352422, 118874, 247411, 274675, 323330, 171938, 352506,
    150030, 283248, 354691, 47539, 293599, 418471, 402333, 264608, 307254, 375363, 316852, 168142,
    60112, 60129, 365405, 328813, 33624, 339394, 364941, 337287, 398140, 303732, 91221, 60393,
    197208, 324455, 264974, 402607, 420596, 340374, 77374, 373289, 204363, 216298, 310066, 307850,
    24591, 326240, 122019, 219751, 216644, 134694, 410622, 329424, 139803, 135798, 61293, 252682,
    333604, 148604, 314787, 388933, 279147, 124338, 398261, 157635]
private theorem eq62 : m56 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -4, 1) (1, 0, 1) c62
  = m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [315665, 100614, 34410, 43562, 9990, 285629, 269869, 169435, 220091, 94153, 108705, 53413,
    199391, 285439, 49221, 44637, 69637, 45185, 94057, 26820, 94198, 142043, 280293, 61678,
    112127, 107105, 129868, 111537, 221964, 112140, 317548, 327124, 312825, 217582, 529, 38989,
    79540, 64483, 140006, 49976, 115801, 166950, 79571, 222547, 61611, 385419, 125641, 35078,
    70954, 63683, 28719, 158424, 243625, 55762, 98106, 15659, 325310, 266853, 35062, 39125,
    163820, 107966, 49617, 163885, 70565, 28549, 104619, 101631, 158927, 44801, 49599, 28741,
    30770, 322520, 304160, 247847, 149151, 320604, 237050, 13985, 82113, 16409, 35618, 226827,
    351637, 81425, 38377, 110084, 125830, 126149, 153245, 236684, 229711, 149276, 311194, 344251,
    65619, 56086, 132433, 211141, 62455, 132597, 223451, 117202, 152945, 5050, 376097, 30574,
    279426, 222316, 137931, 206983, 118657, 202480, 245084, 6768, 316073, 297162, 23108, 114540,
    128332, 193039, 163666, 114664, 343837, 48392, 340596, 333227, 410547, 185017, 318912, 385032,
    235384]
private theorem eq63 : m62 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -8, 3) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [100614, 38771, 27078, 43562, 157746, 220091, 205426, 195245, 69637, 26627, 44637, 94057, 53409,
    285439, 69667, 27024, 26820, 42541, 45185, 48513, 481, 52571, 106960, 314938, 199663, 205578,
    94261, 312799, 61611, 66359, 79452, 79776, 80371, 217582, 64491, 140006, 79242, 107105, 35078,
    49976, 303892, 48908, 70980, 280293, 529, 125641, 28549, 1465, 158424, 79540, 115801, 1058,
    115691, 81043, 2973, 340888, 110084, 149276, 62455, 294740, 55568, 295009, 266853, 35062,
    163820, 107966, 28252, 1671, 104619, 101631, 71083, 11537, 180533, 30806, 38019, 13985,
    101369, 54448, 16409, 222049, 107937, 14089, 14113, 82354, 140360, 65385, 125896, 153245,
    212041, 152475, 54666, 218067, 344251, 108459, 31580, 320097, 313134, 330369, 190500, 132433,
    211141, 206758, 164747, 117202, 208953, 325310, 209391, 267736, 250581, 5050, 17709, 30574,
    131514, 84301, 98407, 153087, 394456, 369756, 41533, 332236, 128332, 360129, 225349, 343837,
    60451, 399244, 48392, 363856, 339520, 51800, 333227, 432908, 318912, 235382, 185658, 106942,
    359578, 427017]
private theorem eq64 : m62 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, -8, 1) (1, 0, 1) c64
  = m64 := by decide +kernel
private theorem sp64 : fastSparse 24 30 m64 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat := [9937]
private theorem eq65 : m62 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, -8, 1) (1, 0, 1) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 24 30 m65 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat := [9937]
private theorem eq66 : m62 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, -8, 3) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [9937]
private theorem eq67 : m56 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, -4, 1) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [9937]
private theorem eq68 : m56 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, -4, 3) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,-8,7) (1,0,1) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,-8,5) (1,0,1) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,-8,5) (1,0,1) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,-8,7) (1,0,1) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-4,3) (1,0,1) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,-8,3) (1,0,1) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,-8,1) (1,0,1) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,-8,1) (1,0,1) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,-8,3) (1,0,1) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-4,1) (1,0,1) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-8,3) (1,0,1) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-8,1) (1,0,1) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-8,1) (1,0,1) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-8,3) (1,0,1) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-4,1) (1,0,1) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-8,7) (1,0,1) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-8,5) (1,0,1) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-8,5) (1,0,1) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-8,7) (1,0,1) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-4,3) (1,0,1) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-2,1) (1,0,1) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,-8,-1) (1,0,1) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,-8,-3) (1,0,1) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,-8,-3) (1,0,1) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,-8,-1) (1,0,1) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-4,-1) (1,0,1) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,-8,-5) (1,0,1) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,-8,-7) (1,0,1) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,-8,-7) (1,0,1) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,-8,-5) (1,0,1) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-4,-3) (1,0,1) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-8,-5) (1,0,1) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-8,-7) (1,0,1) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-8,-7) (1,0,1) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-8,-5) (1,0,1) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-4,-3) (1,0,1) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-8,-1) (1,0,1) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,-8,-3) (1,0,1) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-8,-3) (1,0,1) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-8,-1) (1,0,1) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-4,-1) (1,0,1) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,-2,-1) (1,0,1) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-8,-1) (1,0,1) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-8,-3) (1,0,1) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,-8,-3) (1,0,1) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,-8,-1) (1,0,1) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-4,-1) (1,0,1) R10.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-8,-5) (1,0,1) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-8,-7) (1,0,1) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,-8,-7) (1,0,1) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,-8,-5) (1,0,1) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-4,-3) (1,0,1) R10.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,-4,-3) (1,0,1) R10.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq54
    sp54
private theorem done55 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,-4,-1) (1,0,1) R10.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done43 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-2,-1) (1,0,1) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-8,7) (1,0,1) R10.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done59 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-8,5) (1,0,1) R10.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq59
    sp59
private theorem done60 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,-8,5) (1,0,1) R10.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,-8,7) (1,0,1) R10.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done57 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-4,3) (1,0,1) R10.union m56 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-8,3) (1,0,1) R10.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done64 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-8,1) (1,0,1) R10.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq64
    sp64
private theorem done65 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,-8,1) (1,0,1) R10.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq65
    sp65
private theorem done66 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,-8,3) (1,0,1) R10.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done62 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-4,1) (1,0,1) R10.union m56 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,-4,1) (1,0,1) R10.union m56 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,-4,3) (1,0,1) R10.union m56 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done56 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,-2,1) (1,0,1) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 23 29 dirs23 dirs29 (5,2,5) (0,-1,0) (1,0,1) R10.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 23 29 dirs23 dirs29 (5,2,5) (0,-1,0) (1,0,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo8.R10.NegY
