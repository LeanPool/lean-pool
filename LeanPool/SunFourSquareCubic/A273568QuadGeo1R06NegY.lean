/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R06Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R06.NegY
/-- Packed bitset 0 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask0 : Nat := sunMask% [
  "4f91f54f5677cfdf997f33b3cf988fcff8896f10815f1041ff1ff3ffffff5f5f4ddffaf9cf56476f322f5f",
  "f0414f9081ff3803eff0650281f40001810f1108000180888bf888c988a1818012034f8f89f88f8bf8080b",
  "c88ff9fadddfdd08110008f54041018f8fa9ff21f5200283f4ccffcf12f780400384b99b99ccdfcc210b80",
  "5647448f83f2bbbbbb000b8a8ffbf8446764000300f0f3c04007a0152300b9ffb98e8fffffffff0604000c",
  "04808efe888ccf88ffffff5644444ffff08d8c88262e2a8ffef8444746fffffffcf4404404802424f02ff4",
  "20ffffff2410012622220600908c898f8cc888250080f600402fa2f28dc8ac04180f8ff8f8445644050f80",
  "44f040ffffff4c20f0aff8a80a80f4888c8b0a0400195991feaaaaf8e8882900801a00510f00f0898888ff",
  "ffff8ff8ff6e7e660af0000ff1c1f800800f204039f1310f80f4444445121000111191888888eaffaaffff",
  "ff1200420f04f08f888c623faa8ff8f8ffffff454f4498fac8c888fc0f210022f22222abf63263f3f667f6",
  "3333f3efabfaeaebfa2323f2b263f2bfabfaebeffaf33bfbaffbfa6667f6a26ff22ff3f2e223f66667f622",
  "f3f2ffffff3bffb332aaa222a2a2ffffffabeafa67e6ee32e2e22fa2f2bbbfbb22aabeaffafa7ff7f7g18/",
  "26a2fff3f2a21f84fd1f8f899f8a88ffa2ba9f98a8dfccccffffff3f804c1f80f89f888cff99199g11/1f8",
  "129ffffffdf8f9f1fa0483ff428cacafc00404113fff12040c089c8c8fffffff1f0c11f51511f40f2afc8c",
  "8ffffffaffafb444646g12/c052c005604120f06g325/1ac0f618068f1bf08318008abafabe98ca8f3d10c",
  "29a00e21f11f399fdfb18f88abff8fa5c4ff6188f9218f0c67c44c6ffffff38f0a246c4f48440110240800",
  "000f088888898c88a210f801300400f10f08989ce01080ccffcfcf6666608000000f442444ff0042800fff",
  "060g108/aa8afdffffffae8889aafaabf99bd9a8caf9b99999bb99d9af88f9fffffff8888baff8f9fdffdd",
  "f88889a8f8f9ffffffaca889ffffff1688fd04088147fc450428818c98898cc9a9654cc5162f4fffffffef",
  "aaef040f09afffff544e4f040c01fcf8cf440881f5280524fc21g108/"]

/-- Packed bitset 1 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask1 : Nat := sunMask% [
  "4f91f54f5677cf9f997f33b3cf988fcff8896f10815f1041ff1ff3ffffff5f5f4ddffaf94f56476f322f5f",
  "f0414f1081ff30036ff0650281f40001010f1100000180888bf888c98821018012034f8f89f88f8bf8000b",
  "488ff9fadddfdd00110000f54041018f8fa9ff21f5200283f4ccffcf12f700000384b99b99ccdfcc210380",
  "5647440f03f2bbbbbb000b0a8ffbf8446764000300f0f3404007a0152300b9ffb98e8fffffffff06040004",
  "04808efe888ccf88ffffff5644440ffff08d8c88262e2a8ffef8444746fffffff4f4404404802424f02ff4",
  "20ffffff2410012622220600908c898f8cc888250080f600402f22f28d88ac04180f8ff8f8445644050f00",
  "04f040ffffff0420f0aff8a80a80f488888b0a0400191191faaaaaf8e8882900801a00510f00f0898888ff",
  "ffff8ff8ff6e76660af0000ff141f800800f204039f1310f80f4444445121000111191888888aaffaaffff",
  "ff1200420f04f08f888c223f2a8ff8f8ffffff454f4498fac8c888fc0f210022f22222a3f63223f3f667f6",
  "3333f3afabfaaaebfa2323f23223f2bfabfaabaffaf33bfbaffbfa6667f6222ff22ff3f26223f66667f622",
  "f3f2ffffff33bfb332a2a222a2a2ffffffabeafa67e6e632a2e22fa2f2bbbfbb22aabeaffafa7ff7f7g18/",
  "26a2fff3f2a21f80fd1f8f099f8a88ffa2ba9f98a8dfccccffffff3f804c1f80f89f888cff99199g11/1f8",
  "129ffffffdf8f9f1fa0483ff4288acafc00404113fff12040c089c8c8fffffff1f0c11f51511f40f2afc8c",
  "8ffffffaffafb444646g12/4052c005604120f06g325/1a80f618028f1bf083180082bafabe98ca8f3910c",
  "21a00e21f11f399fdfb18f88abff8fa5c4ff6180f9218f0c67c44c6ffffff38f0a246c4f40000110200000",
  "000f088888898c88a210f801300400f10f08989ce01080ccffcfcf6666600000000f442400ff0042000fff",
  "060g108/aa8afdffffffaa8889aafaabf99bd9a8caf9b99999bb99d9af88f9fffffff8888baff8f9fdffdd",
  "f88889a8f8f9ffffffaca889ffffff1688f504080147fc450428818c98898cc9a9654cc5162f4fffffffaf",
  "aaef040f09afffff544e4f040c01fcf8cf440881f5280524fc21g108/"]

/-- Packed bitset 2 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask2 : Nat := sunMask% [
  "g16/bbffbg12/cdg47/bffffeffffddcfffbeabfffefffeg14/affeeg10/dffdfffff8bfeag17/afcfffff",
  "fffdffdfffffbbfcfffbffffcg11/abg121/e3faffe3g10/dffdffffffffefeg17/eaffffffff4ff4fffff",
  "fffcf4fff45feff636ffffffbg11/bff6afb3feg11/ddfcfff3f93ffbffbg16/8ffffffff4ff47f75fbff4",
  "g11/e2fffffffabfffffeffffbfff76f6g27/cfbg28/77fffffbfff5g10/62eafff777g109/afbfeffffff",
  "f6fff6f3f3g17/3f2fag29/6fffff3fffffff3fbfff7fefff7fffff3g21/6fefeffffffffeefffffefefee",
  "efeg14/aefeg11/7g20/bffff7fff3g10/bffffafefffafefffffffffeg11/bg17/9dg16/93bg10/dffffb",
  "7fffff3ffafffefffbfffffffffbf3g17/2f3fffbfbg25/eg19/6f6fff3f3fef6g327/efdfefffffffffaa",
  "bg14/eefffffffffe88fag15/cceg13/bdfbbf8fafffcdccefffffffffefafefff6ffffbffefffaf9affef",
  "ffffffdg12/cg17/cfeeg17/bfefffag140/eeg15/ddffffffddg21/ddfffffffffdffdffffffffcfdg11/",
  "eeg10/effffffbg10/8g10/efffff7cc7ffag17/afabg16/3g10/eg11/e27g108/"]

/-- Packed bitset 3 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask3 : Nat := sunMask% [
  "g99/efffffffffeg17/eg23/eg29/dffdffffffffeffffffffdg164/eg29/dffdffffffffcf4fff55fffff",
  "f7g88/7g32/eg39/dg30/77g21/6fffff7f7g113/eg13/7f7g57/7g13/7fffff7fffff7g21/6feg21/eg33",
  "/7g25/7fff7g21/eg59/dg27/efffeg15/7g71/7f7fff7f7fef6g435/efff6g79/efffeg199/dffdffffff",
  "ffcg25/eg101/eg110/"]

/-- Packed bitset 4 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask4 : Nat := sunMask% [
  "g33/cg65/efffffffffeg17/eeg10/dffdffffffffeeg28/dffdffffffffeffffffffdg152/dffdfffffff",
  "fefeg27/dffdffffffffcfcg11/eg121/eg39/eg53/eg117/efffeg37/eg29/eg53/efeg10/eefffffffff",
  "eeeg83/efefffffffffeg29/dg17/dg27/efffeg67/eg29/efeg327/efdfeg26/eefffffffffeccg39/cfe",
  "fffdfddg10/efffefffeg13/deffefffffffdg12/eg17/dg22/efffeg158/dg29/dg10/dffdffffffffcg2",
  "5/eg28/eg11/eg60/eg110/"]

/-- Packed bitset 5 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask5 : Nat := sunMask% [
  "g92/ddfffffefffffffffeg17/eg23/eg29/dffdg17/dg164/efeg17/efffffffffdffdffffffffefefffe",
  "fffffeg163/eg53/efeg119/eg121/efeg21/eg19/efeg63/eg41/dg17/dg27/efffeg67/eg19/efefffff",
  "ffefeg327/efdfeg37/edcg17/cg21/cfefffcdedefffffffffefeg19/dg42/dg22/eg192/dg10/dffdfff",
  "fffffcfdg11/eg11/eg101/eg110/"]

/-- Packed bitset 6 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask6 : Nat := sunMask% [
  "g87/eg11/eeffffefffeg17/eg20/cg23/effffffffdffdg17/cg140/e7g24/eg17/eeffffffffdffcffff",
  "ffffcf4fff45fefff77g27/eg18/7ff7g22/effffffffeff67f7fffff6g12/7g54/cg41/dg11/eeg120/eg",
  "13/7f7g57/7g13/7fffff7fffff7g21/6feg17/efefffffeg15/efeg11/7g29/7g21/eg59/d7g11/dg14/e",
  "fffeg15/7g71/6f6fff7fffefeg329/dfeg38/dcfeg16/eg20/dfffffddedefffffffffefefffff7g79/eg",
  "170/dg32/dg11/cg14/eg10/eg17/dg16/7cc7g22/eg40/eg110/"]

/-- Packed bitset 7 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask7 : Nat := sunMask% [
  "g20/bffbfffffffffdfffffeg10/bffbffffffffdg12/eg16/9dfffffefffffffffeaffeffffffffbfbafe",
  "efffffbffefdffdfffbffafeag28/dffdfffffbbfcfffaffaf9g11/baffcbfffffffffaffbffafbffffdb9",
  "ffedfdfffffffffcfffff8bg10/8bfffffffffefffffbfbbffafbfffa8ffffffb9ffbffbg14/ebfbaffeff",
  "affffdefcffdffffffffefedg26/cffdffffffffcfdfafeafbefcfeg17/bfbffbbfaff88feff89ffffdcff",
  "ffbffbff9dffffaafafffffffff8g11/eg11/9fafffffffffafffffafafe88feffffbffefefef9d9dbg15/",
  "efeff8edg26/efefffbfbfbfffffffa88befffedfffffffffeefefffffffababafbbbffffaabefeg11/aaa",
  "ffffbffbfffffffafffbg19/afbfffbbbfffffbbffffffffafbfefffbfbfefffefbfbfffffbfefeg11/efb",
  "fffffffbfffffffbg11/eg13/bfffffbfffffffffbfbg21/afag10/eefffffffffeeeffffaafag49/bfbbb",
  "ff8cffffffbfffbebaffbffbff99bfffccg10/bbffff88faffffffff99g17/9bbg15/affffffbg10/bfbff",
  "fffffbf9fffff8g11/afbfff9fffff8fag19/efeg15/bfefefffafffefeg327/ecdfeffffbffbfabbfffff",
  "ffffefefceeffffbafffa88ffff99fbfffffff8f8fbg13/bffbbfcfbfffcccdefffffffffefafeccfefffb",
  "bffafabef88afaffaabffcccg10/ccfffffafbffffffffc8g17/9bbf8fdfaffcffefefafffffafeg122/bf",
  "bffefefbffffdfffceg27/d9ffbfffffffdffdffffffffcfdfbfffffffcfedfffffffffaag17/bdbff9a9f",
  "ffeffffffeffffefdg15/effbg16/bg16/a9fffffbg109/"]

/-- Packed bitset 8 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask8 : Nat := sunMask% [
  "g20/bg41/dg36/efffffffffeg14/befeeg10/dffdffffffffeeg28/dffdfffffbbffffffffbfbg12/bg12",
  "1/ebfbg11/dffcffdffffffffefeg27/dffdffffffffcfdffffbfbffffeg22/bffbfffcffffcdfffffeg10",
  "/bg18/dg23/dg11/efffffefbfff8g11/efeg26/eeg37/bg15/edg26/bbbffffeefefeg12/bbg19/bg19/a",
  "fbffffbbfffffbfffffffffafbfffffffffefffefbfbfffffbfefeg11/eg29/eg19/bg11/bg21/efeg10/e",
  "eg10/eeffffeeg70/bebaffbfffffd9ffffeeg10/bbffffcdg10/99g17/9bbg15/bg27/bfbfffffag17/bg",
  "27/eg25/bfffffeg327/efdfffffffffbfabbfffffffffefefeeefffffffffe88ffffddg27/bffbbfcfbg1",
  "9/bfeg11/affbff9affeffeffffccg11/cg17/dg20/bfefffafffffffeg146/dfffceg28/dg10/dffdffff",
  "ffffcfdfffffffffdfedg10/ag17/bdfffde9fffeg11/eg20/bg16/bg16/a9g115/"]

/-- Packed bitset 9 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask9 : Nat := sunMask% [
  "g23/bg38/dg46/eag13/baffffffffbffefdffdffffffeffeg28/dffdfffffbg23/bbg122/bfbg14/cffdf",
  "fffffffeg29/dffdffffffffcg11/cg24/bbfafffbffffcfffffdfffffbffbffbffffffbfbfffffffffbg2",
  "3/bfefffffffffbfffffbfbffdbg75/bfffbg16/dg26/bfbfffffffffeg12/eg20/bg19/afbg11/bbfffff",
  "fffeg11/efffefbfbfffffbfefeg11/efbfffffffbg19/eg31/bg21/bfbg28/bbg53/bbfffag11/bfbafff",
  "ffbff9bbfffcg11/bbffff8bfbffffffff9bg17/bbbg15/bffffffbg20/bfbfffffbg23/bfag19/eg25/bg",
  "333/ecg10/bfbbbg11/efeefffffbbfffefbffff9ffbg25/bffbbfcfbg19/bfeeg10/afbbff9fbffffabff",
  "ffcg11/cg17/dbg18/bbfffffafffffffefbg132/bffffffbffffdfffcg29/9ffbg19/cfffbfffffffcffd",
  "fffffffffeg19/dfffdfffffeg11/eg55/dg115/"]

/-- Packed bitset 10 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask10 : Nat := sunMask% [
  "g39/eg22/dg12/eg23/efffffffffeg14/bffeeg10/dffdffffffeffeg28/dffdfffffbbffffffffefbg11",
  "/bbfffbg12/bffffbfffffb9g34/bg17/bbffffbg11/bbfffffbg18/bg13/dffdg11/dg26/dffdg17/bffd",
  "g25/bfaffdbg10/defffffffbffdg18/ag11/eg11/bg11/afffffafbfedag37/effceg27/efefffbfffbff",
  "ffffffebbefffedg20/bfbbbfbfbffffeffefeg11/eebg15/afffbg19/efbfffbfffffffbbffffffffeg11",
  "/efffefbfbfffffbfefeg13/bg15/bg31/bg11/bg21/afag10/eeg10/eeffffeefeg51/bbbffdeg11/ebaf",
  "fffffffdbbfffceg11/bffffeefefffffffffbg17/bbbg15/affffffbg20/bfbfffffag11/efffffbfffff",
  "efeg19/efeg19/efffafffffeg327/eg11/bfabbfffffffffefefeeefffffefffefag15/cfeg15/bffbbfc",
  "fbfffeeffeg11/bfefefffffffffafabff8caffffeabffcceg10/cffffffeg10/cag18/bbfdffffffeffef",
  "efafffffag126/bffefeffffffdfffceg27/ddffbg10/dffffffffcfffbfffffffefeg11/ag17/bdfffdaf",
  "fffeffffffeffffefdg15/effbg33/adg115/"]

/-- Packed bitset 11 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask11 : Nat := sunMask% [
  "g33/dg65/efffffffffeg14/bffeeg10/dffdffffffffeeg28/dffdfffffbbfffffbffeg13/bbg121/effb",
  "g11/dffcffdffffffffefeg27/dffdffffffffefffffefffffefeg25/bfffeg11/eg29/eg35/efffffefbf",
  "ef8fffffffffefefeg26/ceg33/bfffbg15/eg117/efffefffffffefffefbfbfffffbfefeg11/eg43/bg17",
  "/bg21/efeg10/eefffffffffeeeg61/bg15/ebaffffffffd9ffffccg11/bg16/d9g17/9bbg15/affffffbg",
  "20/bfbfffffag17/bg27/eg19/efefffbfffefeg327/efdfefffffffbfabbfffffffffefefeeefffffffff",
  "af8g17/8g15/bffbbfcfbfffeeefeg11/bg13/afffff9efffffefbffcg12/cg17/cg20/bfeg11/eg146/df",
  "ffceg28/dg10/dffdffffffffcfdg11/eg11/ag17/bffffdedfffeg11/eg17/effbg150/"]

/-- Packed bitset 12 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask12 : Nat := sunMask% [
  "fffbffffffffefdffffffbffffdafffffbg28/dfffffffffeffeffeffafffffffbffdbfbfffafbefffffbb",
  "ffffbfffbf9fdf9fb9dfff99dffff9dfdfb9ffff9bdg15/99dfffffffffddffdf9fffbf99ffffdfdf9ffff",
  "fffbfffbffffbffffffdfffffdffffbfffffb9fffffdffffbg17/bbffffbg17/bbg11/bffffbffffffbfff",
  "dg11/dffbg10/bbdddfdbffffffffdg20/bfffffffdffdg24/bg12/bffffbbeeffaffffffbg11/bfeefbfe",
  "eefag12/bffefffffffffefefebffffafefffbfffffffeeefefffefabadaffbfcf9fdecedeb9dg10/8eaff",
  "bbeafa9acafbffffff99da9ag13/efefeffffff9ffffbffcafabfeafabbfbbbg109/efffebfebfbfeeffeb",
  "bfbffffebfaeaeffbafebfafbfffaffffffebfffafbfbfbffffffeffffeaefffbeffffbeffbffefeffebef",
  "bg20/aaeaffffffffabeafbfffffffeeefeg12/bbfbg39/bfbbbbfdeff9fdf9b9ffa9affffff9fdbffdfce",
  "dfffffffbfeafeffffff9fdb9fffdbfbg12/9ffbbbffffffffefbfbfeafefffefefadafedfdfdbdffffff8",
  "daff9ddadafffffffffafbbffbfbffffffefdefeg12/ccffdg13/eafafaaffaffaafag327/efffe9fefffb",
  "bfabbfcefffbafabe98eadfffffff9afafeffffff99fffbdcfag14/99ffbab8fffffceedeffffffbbfafaf",
  "fdfff9febfb9adbfebacbffbaefbf9acbdbffffffdfcffeffffffbbfbde9bcbg14/bfffbbdbffffdedffab",
  "eebfefffbfbg109/edaffffffffbecf9baefafffddbdfaccafffdfbfbffdffbg13/ddafbfffffffdffdffe",
  "fabbacfffbffffffaeeafbffffffbefaff9ffbdfffffffeceaffdcdadffccbfbfdeeff9eefffffffffefea",
  "ff8ecffbfffffffcfedf8cfefbfdffffcccedfffffffbefefbg108/"]

/-- Packed bitset 13 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask13 : Nat := sunMask% [
  "g27/eg34/dg29/dffffffeg24/bffdg11/dffdg38/dffdfffffbffdffffffffdg11/bffffbg17/bfffffb9",
  "fffffdffffbg23/bg17/bbg16/bg39/dffdfffffffffdg28/dffdg44/efffbg23/bg21/efffffffffeg11/",
  "eg13/efffffefbfffaffffffbffefefeg25/aceg27/efffeg20/eag121/effffffffeffefbfbffffebfaff",
  "eg10/bg19/bg13/eg11/bffffffffeffffffbg21/efeg10/eefffffffffeeg61/bbfffeffffffbffffebaf",
  "ffffffffbfffffeg11/bg17/bfbg15/bbbg15/afffffffffefffeg13/dfffffffeg45/eg17/efefeffffff",
  "fefeg327/efffefffffffbffbbfffffffffefeffeefffffffffafag17/ag15/9ffbbf8fffffceedeffffff",
  "fffafag13/afffefbdfffffefbg15/cg17/cg19/bbffffffffdfffffeg131/effffefeffffffdffdcefffd",
  "g24/dg10/dffdffffffffcg12/eeg11/eg17/bffffdadfffeffffffeffffeg17/effbg10/dg139/"]

/-- Packed bitset 14 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask14 : Nat := sunMask% [
  "g62/dg12/eg23/eg24/bg14/dffdffbg44/bff9ffffffffbg11/bffffbg17/bg12/dffffbg23/bg18/bg11",
  "/bffffbffffffbg18/bg16/dfffffffffdg31/dg44/efffag23/bg21/eg11/efefffffbfefffbfffffffee",
  "efffffefbfafag15/bg19/efefaeeg29/efeg14/ebfeffeeg117/eg11/efffefbfbg39/bfbg13/eg15/bg3",
  "3/afag10/eefffffffffeeeg57/bffbbffdeffffdfffffffbag14/ceg11/bg17/bfbg15/bbbg14/eafffff",
  "ffffbg17/9fbg17/bfbfffbg57/bg329/eg11/bfabbg13/ceefffffffffafag15/cfeg15/9ffbbf8fffffe",
  "effefffffffffefbg13/afbfefacbfffffffffeg12/cg18/bg18/bbfbfffffffffefeg131/effbbfefeg10",
  "/cefffdfffbg19/ddffbfffffffdffdffffffffcfffbfffffffeeeg11/ag17/bg10/effffffeffffeg17/e",
  "ffbg150/"]

/-- Packed bitset 15 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask15 : Nat := sunMask% [
  "g21/bg11/bg28/dfffffffffeffefffffag11/bfffffaffeg11/bfffffbfffffb9g11/9ffdfbbffffbg17/",
  "b9g16/bfffbfb9ffffffffbfffffffbffffffffbffffffdg10/bg12/dffffbg17/bbffffbg18/bg11/bfff",
  "fbffffffbg33/dfdfffffffffdg31/dg37/bffffbbeg22/bfeffbg18/bg16/ebffffafefffbfffffffeeff",
  "efffffafafaffffefbffffffffbg17/bebfafaeag11/abbg15/efeg14/ebfafffbfbfbffbbg113/ebfeffb",
  "ffefffbbfbg32/ebfffbfbfbfbffffffeffffebfffffeffffbeffbffefeffeg24/aafeffffffffefeeffff",
  "fffffeeg58/bffbbbfdeffbfff9fbg19/cedfffffffbfeaffffffffbfdbbffffbfbg12/bffbbbg14/eefeg",
  "12/dfdfdffffffffddg35/dg15/ddffdg356/efffeg13/ceg10/cefdffffffffefeg14/dcfeg15/dfffffc",
  "g30/effffaffffffdbg10/ebg10/cg10/bfbfffbfbg18/bbfbg11/efffefffffbg109/edg10/effffeefaf",
  "fffffffecdefffdfbfbffdg16/ddffbg13/efabbfcfffbffffffeefafbffffffbg20/ag10/ebg10/efffff",
  "ffffefeeffafeffbfffffffffeffag137/"]

/-- Packed bitset 16 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask16 : Nat := sunMask% [
  "g27/eg34/dg18/eg17/eg27/dg11/ddfdg27/dg22/dg56/dg107/dfffffffffdg31/dg44/eg29/eg41/eg2",
  "5/effffdg24/efffffffffefefffffffffdfefeg17/eg21/efeg119/eg23/eg11/eg17/eg17/eg23/eg39/",
  "efffffffffefffeg63/eg29/eg11/eg53/efffffffffefffeffdg10/cfefffffefeg43/dg17/efffefffff",
  "ffeg329/efffeg21/efefdffdffffffffefefffffffffdfffffffeg15/dfffefcfffffefffeg25/eg30/df",
  "feg11/effdg166/efffffefeffffdffffddefffdffffffdg17/dg10/dg11/cg13/eg29/effffdedfffdfff",
  "fffeg17/eg18/dffffeg134/"]

/-- Packed bitset 17 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask17 : Nat := sunMask% [
  "fff7fffffeg10/77fffffecg33/df4dfffeffffff67ffff6ffff7f7ffd7d5ff7e67fffe67f7f7fdfffffff",
  "ff77ff77fffffdffdfddfdffdd7f5g20/5fdffffffffddfddfff75ffdf7f5f557dg10/777g128/77ffffff",
  "fffdffddg19/dfffdff7f7ffffffdf5dfd7fffffffff7f7f55ffff777f7g19/6ffe7g10/efffffffff7ff7",
  "feg14/efff7f6ffffffff6ff67f7ffe7f6g11/e7fffffffeffffefffefeeffefffeg15/efefffffffefefd",
  "fffffffdffecfffffffffeg12/ddfffffdfffffffffeeeg119/6fffffffff7f6ff77fffffffefffffeff77",
  "f6fffffeg11/eff7g14/6fffff6fff7f7ff77ffff77fffff7feg13/7fff7f6f6g11/efefff6eefefffeg15",
  "/efeg11/7g19/6f6fffff6e6fff7g12/effff6g23/eg11/eefffff5g16/76g11/dffff66ffff66ffefffcf",
  "efefffffffff6f6ffffdefcg29/dfffffffffefff6g17/ed6f6f7f7fffefeg327/ef7f6fefeffffffe7fff",
  "ffffffefefffeg11/efefffffffdfffffffecffffffffcfff6fefff6fcfffffc76cefffffffff6e6g13/ef",
  "ffef77fffffdffffffffeffffffffdffcg11/eff5f7ffffffcfffff6fefff4f6fff7fffffff67f7fffff7g",
  "122/eg12/dfddfddefdfddfddffdffdg14/decffffffffdfffdfffffffcfefdfffffffffeeg28/effffdec",
  "dffdffdff5ec5g15/eefff7f6fffffffffdf5ffffee7fffeg17/e6g109/"]

/-- Packed bitset 18 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask18 : Nat := sunMask% [
  "fffffffffeg10/77g60/6ffff7fffff7f7ff7ee7fffeg75/dffdfffffdg11/dg141/7g52/ddfdg10/7fff5",
  "fffff777g46/7ff7g16/efffffeffffffffeffeff7ffe7f6g12/7g54/eg53/eeeg119/eg15/7g17/7f6g41",
  "/6fff7fffff7fffff7fffff7feg19/6feg17/efefffffeg15/efeg31/7fefffffef6g21/eg23/eg11/eg24",
  "/7g11/dfffff7ffffefffefffeg13/7f7g69/ef6f6f7f7fffefeg327/efffefffeg35/efeg15/eeg14/eff",
  "fefcfffffcffdefffffffffefeg59/eg23/efeg170/dg32/dg11/cg43/eg16/7ec7g15/eefffffeg11/dff",
  "ffee7g21/eg110/"]

/-- Packed bitset 19 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask19 : Nat := sunMask% [
  "fffffffffeg10/77fffffecg47/7fffff7ffff7ffffd7d7fffeeffffe7g32/dffdg38/dffdfffffdg11/dg",
  "141/7g10/dffdg20/dg17/5ffdg10/7fff77ffff777g21/6fff7g10/efffffffff7ff7g22/effffffff6ff",
  "67f7fffff6g20/effffefffffffffefffeg27/efffffffffdfffeg39/efeg119/eg11/6ff77fffffffefff",
  "ffffff7f6g45/7f7ff77ffff77fffff7g21/efeg11/eg13/eg15/efeg63/eg23/eg11/eg24/7g11/dg10/e",
  "7ffefffefffeg11/7ffffdeg45/eg17/ed6f6fff7fffefeg327/efffefffeffffffeg10/efefffeg11/efe",
  "fffffffdfffffffeeg20/cfffffcfecefffffffffefeg13/efffeg41/eg25/efff7ffffffff7g145/dffdd",
  "g40/dg11/cg13/eeg28/effffdecfffffffff7eg17/eefffffeg11/5g28/e6g109/"]

/-- Packed bitset 20 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask20 : Nat := sunMask% [
  "g20/77fffffeeg33/dfcg11/6fffff6ffff7fffff7fffffeffffffeff7g17/77g10/ddfdffffff5g20/5g1",
  "0/dffddffff5g11/dg141/7g10/dffddg19/dfffdff7g10/5ffdg12/7fffffff777g21/effe7g10/efffff",
  "ffff7ff7g16/efff7feffffffff7ff67f7ffe7f6g12/7fffffffeffffefffeg25/eg11/efffffffffdfffe",
  "g39/efeg119/6g11/6ff7ffffffffeffffffff77f6fffffeg11/eff7g14/7fffff6fffff7fff7ffff77g41",
  "/efffffefefffffeg51/effffffeeg16/effff6g23/eg11/eefffffdg16/76g11/dffff76fffff6ffefffe",
  "feg11/6f6fffffefeg29/dg13/7g17/ef6f6f7f7fffeg329/efffeg10/eg10/efeg15/efefffffffdfffff",
  "fffcg18/efcfffffcffceg10/eeg13/efffef77g38/eff5g20/df6fff7g10/7g128/eg17/ddefdfffffdff",
  "dffdg14/dfcffffffffdfffdfffffffcfefdfffffffffeeg28/efffffeeffffffdff7efdg15/eefff7feg1",
  "1/5ffffee7g22/eg109/"]

/-- Packed bitset 21 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask21 : Nat := sunMask% [
  "g20/77g42/eg17/6ffff7fffff7ffff7efffffeeg39/dffdg34/ddffffdffffffffdffdg141/7g41/7f7g3",
  "2/777g24/eg21/7g19/efff7f6ffffffffeffefffffe7f6g12/7fffffffeffffefffefeg35/eg53/eeeg11",
  "9/eg11/eff7g17/77f6fffffeg14/7g20/6fff7fffff7ffff77fffff7feg19/6f6g17/6feg23/eg31/7f6f",
  "ffff6f6g21/eg23/eg11/effffff7g17/7g11/dfffff7ffffe7ffefffeg13/6f6g69/ef6f6f7f7fffefeg3",
  "27/efffeg10/eg28/efefffffffdffffffffeffffffffefffffffff6fcfffffcffcefffffffff6e6g13/ef",
  "ffef77g38/eff7f7g18/df6g168/dfddffdffdg29/dfffffffcfffdfffffffffeeg45/7fcdg16/efff7f6g",
  "11/dfffffe7g22/eg109/"]

/-- Packed bitset 22 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask22 : Nat := sunMask% [
  "f88fffef8bfbebaffbea8afbfffffffddfffeceefff88affffffffe88affee8affffffffeccefff8eafbec",
  "fbfbff9ffbf8aafbefaefbbaaabf98ab9bbbaabab8abbafffffffceedf98aafa9faa9fbfbafa9ffa9a98aa",
  "feffffffdceede98ebbadcfffedaaf9affffffbfaebaba8a9ffa8bdfbaaabefa8a9efffffffededf9afabe",
  "df8aff9f9ade9a8bbe9a8afefffffffeeeffdacabefa8bfeda8f9fbaeabfbfbfbfba8a9f988b9aeaabbaaf",
  "aabaffffffeccedfa8abba988abfff9eda888a9ag13/ccede88cabaa8abfadb9fbbccceg14/a8cbdbaafaf",
  "fa88adbffffffeccedf88affb988adfbffbfbffffff888affffffffccceff8acafb8c8ffbfaffdbf88adbf",
  "aaefbf88a9ffccfdfffffffb99b9bfffffffddfdffaaeba988aff9fbffadd8a9a9c8ffaffffffdccede98c",
  "aba989bfada8f9a9f8adbbaaebbbabfbfdccfdebbbbbba88b9affffffeeffdfaaafba988b9f9fdbda88ab9",
  "a888bfag13/9cbba888bfaea8fba889b9fffffffb88aff888bfafaaafab99bffffffffeccfff88aafa98fa",
  "ffff9afa888afaf88afbffffffcccefe8cdaff888bffca8ffbcfceffbaaeffba8a9f8acffaffffffaaea9f",
  "ffffffeecedf9bbbbbdaca9f9f9adaffffffaa8afaffffffcfcedeceefff8ecfffca8f9affffffbaaebab8",
  "8abf888b9eaaaebab9bb9bffffffefcedfcabafa988a9fdfdede999b9bf88afaffffffcccede99dbbb898f",
  "faffffff888afbaaaebab99bbff99bbbbbbbbbb99bbbfffffffddfffddffff999bbf9f9bfb9f9fbbg12/dd",
  "dfffffdbbbffffffdfdfffffffffbbbfbbb99b9fa88b9eaaaabeaefabefffffffccedfa8aabeb8fa9fffff",
  "fff99b9fa88afeg12/abcabea88bfefb8f9fe98a9fbaaebeg109/ccedfccffdeffffffeccedg11/dfcfeef",
  "effffffdfdedecdcedecccefeffffffeeeeffcccefeccfffececfdecccedffffffffecedf888b9aaaaabba",
  "88b9afffffffccedf8caabfffffff9f9afbffffffccfefeg12/99dfbb888bffca8f9acccfdfaaaefabeeaf",
  "fbaabbabaaabef88a9afffffffccedfbafaba988b9f9f9adbb88a9a988afag12/b8cebad98ffada8f9a988",
  "a9bbaaebab9aabf88ab9faafebab9bb9bffffffeceeff88aababfbbbf9fbbdbaaaabe8faafaffffffcfeed",
  "e88eaba88bbfacaaf9a88febbaaaebab88f9fa88b9afeafbaa8fa9affffffeecedfa8aabab89e9fbf9edaa",
  "88a9aa99ffaffffffeecedef8cabaa88bfaeecfdea8aa9bfeeefebeaabfeefffeaefebffefabafffffffee",
  "effbebabfbeeabfbfbafaaeaabaaeaffaffffffeeeeffaeefbfaeabfaffffffaeaabfaeffbab8cf9f88cb9",
  "faaefbfa8fbdfffffffedcfdf88efbf98cbff9fdbff88fbdf88cbg14/8ccfbf88cbfffacfbf88cb9fafefb",
  "f"]

/-- Packed bitset 23 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask23 : Nat := sunMask% [
  "f8dg10/bbffffabffbfffffffdfffffefffffe9g16/e9g10/dfffffbfffffcg11/cbg23/efbaffffbeffff",
  "fffdffdffefffeffefbg26/dffdfffffbbfcfffeg16/bbffcbbffffffffaffbffafbbffffffffedfdffefb",
  "ffffcfffff9bdfffffffff8bfffffffffefffffbfbbffacbg11/bbfffffbg15/abbbfffbfffffffffccfdf",
  "fefbfbfedg28/cffdffffffffceffbfffffffcdg22/afbfffa8bfffffffffefffffebffbff9ffffffbfbff",
  "fffffa8bfffffffffeg12/cffbfffffffe9bfffffffbf8cbg15/9db9bfffffffdffdffefffeffcg28/efff",
  "ffbfbfbf8dg11/dfdg20/bbbbbfbbbbffffffffefffffebffffe8b9g14/8fffbg13/bffbbf8cbg10/9b9ff",
  "ffffffceg10/eeffaf9bbfffffffffcg11/efbfffffffbfffffffaag18/bfff8eg22/aabbg14/bebbfffff",
  "ffffeg11/efffffbbfag23/efffffffeeg19/bbfeabfffffffffeafbaffffbbffffffffcfdffffffffeabb",
  "fffdfdefffffffd8bg17/bbbg13/c9bffffffbbfffbbg14/9fbbg28/bfbg53/bg325/ecg10/afbbbf88bfa",
  "fffffffeefffffbbg10/9bfbfffffffcg17/bffbbfcebg22/eg11/efffffcffeffffffffcffffffffeffcg",
  "17/cg26/effffffffdg13/bg11/baffffbbg17/affffbfffffdg12/bg10/dfffffbbfffffag10/bfffffbb",
  "fc8g10/eefbafcff9affffffffcfdffebffaffff9g14/d9ffbg10/dfffffbbfdfffafffffffcbfdfffffff",
  "ffabbg16/bbbffffffffefffffbbffffefbg15/effbg16/bfffeg11/bbbfffffbg109/"]

/-- Packed bitset 24 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask24 : Nat := sunMask% [
  "ffdg20/bg20/9g17/9g61/bg14/dffdffffffeffeg28/dffdg29/bbffcg10/afffffbfbg15/effffffcfff",
  "ff9bg10/9bfffffffffefffffbfbfffafbg11/bg22/bg16/cffdffefffffeg29/cffdffffffffcg11/cg25",
  "/bfffffbg19/bff9ffffffbfbfffffffffbg25/bfffffffffbfffffffbffdbg15/9fbdg56/bfffbg16/dg2",
  "6/bfbfffffffffeg11/ecg16/9fffbg19/8fbg11/bbg20/efffaf9fbfffffffffcg11/efbg81/bfbg28/bb",
  "g54/bfffag11/bfbafffffbffffffffcg11/bbffffdffeffffffffbbg17/bbbg15/bffffffbg20/bfbg29/",
  "bfbg379/ecg10/bfbbbfffbfffffffffeefffffbbg10/9ffbg25/bffbbfcfbg22/eg29/cffffffffeffcg1",
  "7/dg26/eg35/eg23/eg82/bffffffbffffffffcfdffebffbg19/d9ffbg19/dfffbfffffffdffdfffffffff",
  "eg29/eg11/eg171/"]

/-- Packed bitset 25 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask25 : Nat := sunMask% [
  "g14/bg16/dg11/e9g17/dg10/dg11/eg11/cg26/bag23/effefbg29/dg29/bbg13/effbg20/efbffffcfff",
  "ff9bg10/9bfffffffffeffffffffbg16/bbfffffbg17/bg14/cfffffefbfffeg29/cffdffffffffcg11/cg",
  "54/9ffffffffbffffffffbg44/bg139/efffffebffffecfdg14/dfffbg16/bbfdfbg11/b9g20/efffeg140",
  "/bbg33/eg20/bg15/bfbag16/dfffffffffafbfffdffefffffffdbg19/bbg13/dg61/bg393/efbbbg13/ef",
  "fffffbbg10/9ffbg28/bbfdfbg144/bag23/effffbg18/bg16/bffffffbg10/bg41/dfffbffaffff9g14/d",
  "9ffbg17/bfffffbfffffffdffdg51/eg171/"]

/-- Packed bitset 26 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask26 : Nat := sunMask% [
  "g14/bffffeg11/dfffffefffffe9g16/edg10/dg11/dg11/cbg25/bafffffeg20/efbg29/dffffffffdg20",
  "/bbg16/bg17/dffffbg11/bdg10/bg17/bbffffbg11/bbfffffbg15/bffbg13/ddfdffffffbffdg28/dg23",
  "/ddg22/efbffffdg16/efffbff9ffffffbfbfffffffeag10/eg12/dg10/e9bfffffffbg81/bg57/efffffe",
  "bffffe8b9g14/efffbg16/bbfddbg10/9b9g20/efffeg43/eeg65/eg11/eg17/bbg54/bg15/bfbag14/cfd",
  "fffffffffabbffffffeffffffffabg17/bbbg14/dg60/bfbg393/bbbfeeffefffffffeefffffbbg21/eg20",
  "/bbfdfbg40/cffeffffffffcffffffffeffcg53/dg25/beg23/effffbfffffdg23/dfffffbg17/bfffffbg",
  "20/cffdfffffffffcg13/9g14/d9ffbg16/bbfdg11/cffdg39/eg11/eg17/eg153/"]

/-- Packed bitset 27 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask27 : Nat := sunMask% [
  "g20/bffbg20/9g17/dg35/bg25/bffffffefffffffdffdffffffeffeg28/dffdffffffffdg20/bbfffbg12",
  "/bffffbg17/bg11/bg11/bg17/bbffffbg11/bbfffffbg15/bg16/dffdfffffffffdg28/dffdg20/ddg24/",
  "bffff9bg16/bffbff9ffffffbfbffffffffabg25/bffffffff9bfffffffbfaebg15/bfffbg17/effeg28/e",
  "fffffbfbfbg43/bbbfffffffffeffffffbffffe8bdg14/efffbg19/8fbg10/9b9ffffffffeg11/efffaf9f",
  "bg31/bg73/bfbg28/bbfag52/bbffag11/bfbafffffbffffffffcg11/abfffffffeffffffffbbg17/bbbg1",
  "4/9bffffffbg20/bfbg29/bfbg379/ecg10/bfbbbf88bfffffffffeefffffbbg10/bbfbfffffffcg17/bff",
  "bbfcfbg22/eg17/cffeffffffffcg11/cg53/dg26/eg23/eg79/effbbfefffbffffffffcfffffbffbffffd",
  "g14/d9ffbg19/dfffbfffffffcbfdfffffffffabg17/bfbffffffffeg11/eg17/effbg32/bbg116/"]

/-- Packed bitset 28 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask28 : Nat := sunMask% [
  "g14/bffffeeg10/ddffffefffffc8g16/ecg10/ddg10/dg11/cag24/bbafffffeg13/efffeffeb9g27/efd",
  "ffffffffdg20/bbg15/bfefffefefffffffffefffffafeffffffffdbg10/cag10/effffffbbfffdbg12/bf",
  "ffffbg17/bbg13/ccffffebffbfccfffff9ffbg25/dffbbfdg11/dcg182/bg15/bbg56/efffffebffefccb",
  "9g14/cfbfbg16/bbfdfbg10/9fbg20/ebafeg43/eaag23/bg10/eeg28/efdfffffffffcfdfffbbfffffb9f",
  "ff9bdg21/cfdfffffffffdg35/bfbafdffdfffffffffcfdffffffefd8b9fffdfdeffffffffabfffffffffd",
  "cfdefdfbbbfdg11/d8g52/dg62/bg33/dg29/9g23/dg11/bg136/eeg40/eeg10/eeg23/eeg21/ebabbfeef",
  "fefffffffeeeffffbbg21/cg20/bbfdfbg143/ebafdffdg10/efffffefeffbfbfffffdfffffffffbafbg10",
  "/dffffbbffdfbfffffffffdffbg147/eeffffbaffffeabg15/effbg32/aebg20/eg17/dg11/cfffffffbff",
  "fffffffcfbg15/dg17/dg10/"]

/-- Packed bitset 29 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask29 : Nat := sunMask% [
  "g14/bg16/dfffffefffffe9g17/dg10/dg11/dg38/bag23/effefbg29/dffffffffdg21/bg39/bg10/dbg1",
  "0/dbg18/bg17/bg23/bbg13/dg53/dg11/ddg256/efffffebffffecg16/dfbfbg17/bfdfbg10/dg22/efff",
  "eg124/dfffbbfffffb9fff9bdg23/dfffffffffdg35/bfbag16/dfffffffff8f9fffdfdeffffffffbg19/b",
  "bg13/d9g406/eg47/efbbbg13/effffffbbg42/bbfdfbg144/bag23/effffbfffffdg12/bg10/dfffffbg1",
  "7/bg159/eg76/eg17/dg11/efffffffbfffffffffdfbg44/"]

/-- Packed bitset 30 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask30 : Nat := sunMask% [
  "g31/dg12/9g28/ddg77/ebdg29/dg30/bg17/eg23/efffffffffbg30/bg56/cg47/dg18/eg256/effffffb",
  "ffefeeg18/bfbg17/bfffbg37/eg124/dfffbbfffffb9fff9bdg21/dfdg48/eg16/dffffffeff8fdfffdfd",
  "fffffffffbg10/ddfdffdg18/8g431/eg22/eg17/effffffbbg47/bg145/eg23/effbg18/bfbg21/bg172/",
  "eg53/eg22/eg17/dg11/efffffffbfffffffffdfbg44/"]

/-- Packed bitset 31 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask31 : Nat := sunMask% [
  "g31/dg12/8g16/eeg35/eg53/ebdg29/dg30/bg17/eg15/efffffffeg97/dg11/ddg34/dg275/effffffbf",
  "fefeebg15/efbfbg21/bg37/eg44/eag23/bg11/eg42/dfffbbfffffb9g27/dfdg48/eg16/dffffffeff8b",
  "dg15/abfffffffffddfdffdg18/8g52/dg62/bg278/eeg35/eeg21/efeg15/effffffbbg21/cg25/bg143/",
  "efeg21/efeffbg20/bg183/effffbbfffffag16/eg35/ag22/eg17/dg11/eg17/cfbg44/"]

/-- Packed bitset 32 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask32 : Nat := sunMask% [
  "g14/bg16/dg11/e8g16/ecg10/dg11/dg38/bag26/ef9g29/dffffffffdg20/bbg17/eg21/bfefffffffff",
  "bg11/bg42/bg18/bg13/ddg11/dfffffbffbg44/dg256/effffffbffffeeb9g14/efbfbg16/bbfffbg37/e",
  "g44/eg24/bg52/efffffbbfffffbbfffbbg70/bfbag14/cfdffffffeffabbfffffdeffffffffabffffffff",
  "fdffdfffffbbg14/dg394/eeg58/ebbbbg13/effffffbbg21/cg20/bbfdfbg144/bag23/effbfbg18/bg10",
  "/dfffffbffdg174/eg17/eg58/eg17/dg11/efffffffbfffffffffdfbg44/"]

/-- Packed bitset 33 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask33 : Nat := sunMask% [
  "ffaffffffffbffbffbffcg10/dffffffeffffc8g16/ecg16/cfbfffdfbg10/eg20/bffffbeg24/dfaf9g29",
  "/dfdcffbeddg18/bfbabffag11/bfefffeg11/efffffefeg18/dffafeg21/bg11/effbfffffffffbg12/bg",
  "13/ddfffffbfbbdd9g28/dffffddffbfffbg27/bdfffffefeffeccedfffffffeffedfafffffbeeag15/c8f",
  "ffffffffdddfffcefeff9dg12/deg11/bbg35/bbg72/dfffffffbbbbeeeg10/effdfefafbafeab9g13/cef",
  "bfag15/bbfdffbffffffffeg13/aaffbffffbffbafag18/effefeg20/eag20/bffbffffffffefeeffbffff",
  "fffefffbg11/eg11/eeefffbfbbbbfffbg69/dffffffbfbafdg12/ceffffbafaff8a9g15/aafafffffffdd",
  "fdffdfbbffdg12/ceg10/bbbffdfffbg30/dddg27/dddfffffffbg19/bfbfbg237/eg17/eeg21/eeffeg13",
  "/efefeg14/eeg11/effffffffbebebbfeg11/efeffbfbbbg19/dcfefeg12/9fffbfbddbg128/bfffffbdff",
  "ffbffefafdg10/efffffeffefebfbg15/cffffag12/8ffeffbdg10/dg11/bfafbg16/effffffffeeg10/bd",
  "9fbg13/ed9ffaffffffffdffffefebebd9bffffffffefeffffffffeffaag29/effbfbfffbfeag14/efaffa",
  "g12/afffffbfbfffffffffefeeg20/befffffcg10/eddfffafefffbecbg14/ccfbg14/ccg18/efffafffff"]

/-- Packed bitset 34 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask34 : Nat := sunMask% [
  "g11/bffbfffffeg10/dg11/c8g16/ecg16/efffffdg12/eg20/bffffbeg24/dfaf9g29/dfffffffddg20/b",
  "ag15/bfefffeg11/efffffefeg18/dffag23/bg11/effbg22/bg13/ddg10/d9g28/dffffffffbg255/bbbb",
  "g13/effdfffbffefeeb9g14/efbfbg16/bffffbg31/bffbafag44/eag20/bffbffffffffefeeffbg23/eg1",
  "3/efffbfbbfbfffbg76/bffefdg12/cefffffefeffaag16/abfffffffffddfdffdfbfffdg12/eeg80/ddg2",
  "8/bfffbg237/eg40/eeg16/efefeg14/eeg20/bebefffeg11/efeffbfbbg21/cg22/bddbg143/efag21/ef",
  "effbg20/bg15/efffdg163/effbfbfffbfeag14/efeffbg12/afffffbg11/efeeg20/beg16/eddfffaffff",
  "fbecbg14/ecfbg14/ccg18/efffafffff"]

/-- Packed bitset 35 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask35 : Nat := sunMask% [
  "g20/cg10/dg12/cg16/eeg16/efffffdg12/eg51/dfeg39/ddg43/eg11/eg26/dg78/ddg10/ddg34/dg262",
  "/eeeg10/effffffbffffeebg14/cefbg20/dffbffffffffeg73/eag23/bffffffffeffeg26/eg19/bbffff",
  "fbg81/dg12/ceffffbbffff8ag16/abfffffffffddffffdfffffdg12/ceg51/dg300/eg40/eeg16/eg18/e",
  "eg21/efefffeg11/efeffffbbg21/cg23/dfbg147/dg24/bg40/dg163/effffbffffffag16/eg35/eeg21/",
  "eg16/eddfffeffffffecbg14/ccfbg34/efffefffff"]

/-- Packed bitset 36 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask36 : Nat := sunMask% [
  "ffag17/cg10/dg12/cg17/dg16/eg70/dfbg39/dg19/bg143/dfffffbfffff9g41/bg51/efffffafffffff",
  "eg16/c8fffffffffdddfffceffff9g150/eg11/eg13/bg15/efbg23/bg22/aaffbg29/eg25/eag20/bffbg",
  "22/efffbg11/eg17/bfbbfffffbg69/dg11/dg12/cg11/8ag16/aag46/bg39/dg61/bg257/eg22/eeg16/e",
  "g31/efffffffffefeg15/eg29/cg25/bg135/dg11/dg24/bg173/abg32/bfbfffbffag16/eg23/bg40/dg1",
  "0/eddfffafefffbfcbg14/ccfbg14/ccg28/"]

/-- Packed bitset 37 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask37 : Nat := sunMask% [
  "g20/cg10/dg12/cg16/ecg16/cfbfffdg64/dfbg33/dcffffddg162/dfffffbfffff9g41/bg27/bffffffe",
  "feg20/afffffbeeag15/c8g10/ddfffeefffffdg145/bfffeg11/eg11/efbg15/efbg23/bg22/eeffbffff",
  "fffbag20/eg25/eag20/bffbg22/eg15/eg17/bfbbfffffbg94/ceg10/aag16/abg46/bbg38/dg29/dg29/",
  "bg241/eg40/eeg16/efeg38/bebeg15/efeg26/dcfeg20/bdfbg134/bfffffbffeg14/eg11/bfbg15/eg17",
  "/affeffbdg24/ag18/effffffffeeg11/d9g15/edbg11/dffffefeffff9g23/ag30/effbfbfffbfebg16/e",
  "g21/bfbg40/dg10/eddfffafefffbecbg14/ccfbg14/ccg22/efffff"]

/-- Packed bitset 38 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask38 : Nat := sunMask% [
  "g19/a8afffffffffdffffeceefff88ag14/eecfffffffffecfefff8fafbfcfbfbffdffbfaaafbeg13/bfbf",
  "fbafbff8eg10/dffdfffffffdfaf9g13/dcaffefffffffdffdfd8ffbeddffffdfaf9eg10/bebffaffffffd",
  "ffffabefffadg10/edf9ffafedffag14/9ffag11/eg11/bffdfff9fbffabfbfffbfff9g11/bffbg13/ddfd",
  "ffdbffbfd9fbg26/dffffffffbbffbfffffbfbbg18/bfdfdbbafag17/eff9caffbf88adg13/bc8afffffff",
  "fdcfeffdeffffdccg10/aaafffafffbfaaaffffeg10/bfbg15/aaffafaaag15/eeffefffffffefefefffff",
  "fffbfffffaffaffbffbffffffbaffffdfcfdfbbbbbba88bdfffffffeeffdfaeaffa988b9g13/8ebffag18/",
  "8ccbfbef9ffaafbbbffffffffeceff9fcffbfefafab99bg40/9bfbffffffeefefeffffff888bffcfffffef",
  "eeffbafffffeeg15/aafbffffffffeeeg10/eeg27/eg19/affafffffffbffbbfe8affffaf9ffeafbafdbg1",
  "1/cedffffffffeaabg15/aafafffffffefefefdfbbbfdeg11/eefffffffffbbbffff9fbbfffffff99bg15/",
  "dffff9f9bbg25/ddg28/bbffbg219/dfffdfffdfffffffeccedg13/cffefeg18/eeeefeffffffeeffffccf",
  "efecfffffcfcfdeeeeefffffffffeefffffffffbaaebbb8abdffffffffceedfffabg20/dcfefeg12/99ffb",
  "bb8abffdfffdfffffffbffffbfeeeffbfeffbbbffbffa8afffffffffecedfbafafa9f8b9g13/9ffafbg12/",
  "bfffbbdb8fffdfcf9abbbbffbbfffabbfeff9fff9fbefebfbbg10/efffff8cfeffbfffbg13/8ffefffffff",
  "fcffedfaafebf88ffffefffbfaafebfaeffbffa8g15/a8faffffffffeeceffffffffb9dg15/ed9ffbfffff",
  "ffefefffafabba88bfbffffffaaaafbffffffbfabg17/ag10/eeffbfbfffbfeg15/afeffafffffffffeffa",
  "fffffafafffffffffbfbbg116/"]

/-- Packed bitset 39 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask39 : Nat := sunMask% [
  "g20/bg18/effff9g17/dg12/eg13/bffffffffbeg22/bfbg14/dffdfffffffffbfdg26/dffdff9ffbffdff",
  "ffffbfbg11/bffffbffffffdg10/bdg11/dffffbg23/bg23/bffffffbffffbffffffbg15/bffbg14/dfdff",
  "fffffffdg76/afbg17/effffbffbffbg16/eaag11/efffffffffeg11/eeafffffffbfaeag15/bg21/efeee",
  "g29/efeg14/effag20/dfdffbbbbbfbbbfffffffffeffffffbffbfe8bdg14/efffbg19/cfbfbffbffaffbb",
  "fffffffffeeg10/efbfafbbbg40/bbg13/eg20/eg28/afbg10/eg11/eg61/bbff8ag12/baffbg11/cedfff",
  "ffffffaag16/bbfbg15/bbbg14/eefffffffffbfbg15/9fbg15/dg395/eeg10/bfebbf8abfffffffffceeg",
  "27/cfeg15/9ffbbfcfbg19/bffeeg16/8ag10/ceg10/8bg17/ag19/bffffffffeffaffbbfffffffefffeff",
  "ffffdffffebg22/eg23/eg12/dfffffbg16/effffffbffe8g16/efeg10/cg28/d9ffbg16/bbfcfffbfffff",
  "ffeaeg10/abg17/bg10/eg11/eg17/effbg32/bbg116/"]

/-- Packed bitset 40 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask40 : Nat := sunMask% [
  "g19/eeg10/dg11/c8g16/ecg10/dg11/dg11/eeg25/bg27/af9g29/dffdfffffdg20/befffag11/bbefffe",
  "g11/edffffefefffeg17/ag23/bg11/effffffbg15/bffbg13/ddfdfffbffbfddg28/dg47/eg19/effffbf",
  "fffffbg15/e8g10/eg12/dg10/eeeg11/bg118/bbbbg13/effffffbffbfc8b9g14/efffbg19/dfbg22/eg1",
  "2/bfag45/bg23/bg10/eg11/eg29/eg73/bbg14/bfbag14/cedfffffffffaabg15/abfbg13/dfbbbg14/ee",
  "g11/bg69/dg371/efebbfeg11/efeffffbbg21/cfeg18/bbfdfbg22/eeg16/ceg10/eefffffeffffcg41/d",
  "g20/efffeg11/ebg22/effffffbg16/eg12/dfffffbg16/effffffbfffag18/eg39/d9ffbg16/bbfdg11/e",
  "eg11/abg28/eeffffbfffffeg17/effbg150/"]

/-- Packed bitset 41 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask41 : Nat := sunMask% [
  "g19/ecg10/dg11/ecg15/eecfffffffffeffffffefbfffdg16/eg47/dfbg33/dfffffddffffdg127/bg29/",
  "dfffffbfffff9g41/bg27/bfffffbeg22/bfbffffeeg16/eag16/eg30/bg35/bfffffbbg40/bfffffbg30/",
  "bfffeg11/eg11/efbg15/eg25/bg130/eg15/eeg10/efeg39/eg19/ag18/ag28/ceg10/aag16/abg46/bbg",
  "38/dg29/ddg28/bg342/efefffeg11/cfeg26/dcfeg21/dg133/effbfffffbffeg14/efffffafffffbg17/",
  "8ffeffffffffcfffffaffeffbdffffeg11/afffffffag16/cfeffffffffeeg11/ddg15/ed9g16/efeffbf9",
  "g23/ag18/eg11/effbfbfffbfeg15/afeg21/bfbg129/"]

/-- Packed bitset 42 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask42 : Nat := sunMask% [
  "g20/ebg14/efefffffceg16/cfffffffffeffefffffag20/eg15/bfffffbffdg22/dg17/ddg16/dfffbfdd",
  "ffffdfff9g123/dg29/dfdffffffbffdg69/bfffffbag22/bfeffffaeg64/bg17/bg17/bfffbfbfbg49/bg",
  "246/aafbffffffffefeg10/eeg47/effag10/bbfffag12/bg15/cedfffffffffeag17/bfbg43/bfbffffff",
  "fbfffffffbdbg50/ddg28/bg344/efffceg10/cfedg25/dcfeg14/ddfffffdffffdfffdg33/ceg10/cefff",
  "fffffdfcg39/dfffffdffffeg11/efffeffdfffdfbefebfbbg10/effffffdffffbg17/8ffeffffffffcffe",
  "dfaefebfb9ffffefffbg11/bffbdg15/a8faffffffffeg12/9dg16/ddffbg13/efabbb9fffbg18/bg20/ag",
  "10/efffbfffffffeg15/afeffbfffffffffeffag137/"]

/-- Packed bitset 43 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask43 : Nat := sunMask% [
  "ffffffbbg11/c64fff988ffb8f0ffffffffee44g14/ac01ffbff0ffabaaffac02ffb911ffa871ffffffffe",
  "fefffffffffb93fff989cffcc5cg20/8814g14/8c9fffaff6ffff76ff8c9cff9915ff88g11/bbg111/eb26",
  "ffdf7ffffa00ffce44ffcb02fffb40ffca09fffa00g14/ef01ffcff4ffffffffdf11fffb99ffcea1ffffff",
  "ffebafffebaaffbfbfffb898ffffffffa988ffa8f8ffa88dffa88affffffffab88ffac8bffaffaffa988ff",
  "ecf8ffbdffffa8abffffffffabafffebf6ffdd7fffd810ffee77ffcf10fff810fffa3bffc810ffffffffca",
  "fcfffc11ffffffffc910ffdd13ffdf11g14/eb7ffffbf2fffdfffff9f1fffcf4fff9f4fffcf5fff8f9fffc",
  "f1fffffffffafffffcf1fffff2fff9fcfffffffff9f1fffbf7g14/eb26ff993ffff914ffdd44ff899cffa9",
  "0fff891dfff9ccffffffff8b0cfffdcdffaff6ffaba6ffffffff99fdffaba7g14/abaaffbbbfffbaa2ffff",
  "ffffaba2ffffffffaaabffaaa2ffffffffaaafffaeb3ffaff2ffaba2ffeee6ffffffffbaa3ffffffffbbbf",
  "fffbf2fff93ffff801fffc44fff910fffc46fffc4dffff00fffffffffa18fffc01fffff1fffb2affffffff",
  "f911fff82g16/b33ff993fffffffffdf55ff9b11ffbb11ffbb3bff99f1ffffffffdf5dff9d11ff9fffff99",
  "11ff9d1fff9911ffbb33g10/7fffff3bfffb3fffffffffddfdff9919fffd5dff9999ff99f9ffffffffdb19",
  "ff9d39ff9ff9ff9d99ff9f19ff9919ff9939ffffffffbb3fffaf2fff993fff982fffce6fffa96fffacafff",
  "fcafff882g15/8c2fff8fffff8f2fff8f2fffdd7fff99g10/ab2ffffb33fffbbfffda00ffce47ffcf44ffe",
  "f88ffca09g14/ca08ffce01ffcff8ffcb00ffce10ffdb11ffca21fffffffffb2fffffeefffffffffeeeffd",
  "cecffddecfffcfcffffffffdcg10/deecffdcfdfffffcffddecffdcecfffdfdffddfdg14/ab22ff993fffd",
  "d5fffcc44ffffffffaf00ffa809ff8f80ffffffffaa2aff9df3ff8ff2ff9901ff9d11ff9911ff8821fffff",
  "fffab2fffab66ff9d3fffb804ffcc44ff8904ffaf26ff88fdff9f04ffffffffae3fff8cf5ff9ff5fffd44f",
  "fae26ffb915ffa8adffffffffaf2fffebaaffd9bfffffffffdcccffc988ffe888ffffffffc89eg10/88ffc",
  "ca9ffcfffffdb8fffee88ffd99bffcfadg14/af2fffdf3fffdf44ffcff4ffcf44ffaf40ff8f0fffff00fff",
  "fffffcfccff8f41ffcff4ff8f08ffffffffbf13ffff31g14/ef6fffdf7fffffffffcc44ffcd44ffec4cffc",
  "c4dffcdccffffffffce4cffcc4dffeff4ffcff4ffcc44ffdddfffcc65ffffffffefffff"]

/-- Packed bitset 44 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask44 : Nat := sunMask% [
  "fffffffbg11/ee7fff9cafff8fafffffffffe4eg14/ec4fffffffffeffafffe62fffdd7ffee73ffffffffe",
  "g12/bfffff9dffffddg22/d5g16/ddg17/dffffd57fffbg11/bg138/7fffffdg11/5g17/5g15/dfdg28/bf",
  "fffbfffffb8dfffffffffb9g10/bbeffff8cg15/bfcg10/9fffffcfffffdfffffag11/bg19/7fffff7ffff",
  "fffffb73fffb7bfffb7bg16/73fffffffffbfbg10/77g15/b7ffffbfbfffdfffff9fbfffcg11/cfffffbff",
  "fffcfbfffffffffafffffefbfffffffffdg11/dg133/efffffffffafaffffffffabeaffffffffabebfffee",
  "eg14/bffbffffffffeg19/ebfffffffffbfffffffag10/eg11/daffffceg10/eag10/dfffffebg11/ag10/",
  "dfffffeg16/bfbffd97g11/d7ff9fdbfffb53fffffffffbfbffffffffdfdfff9ddfffffffffd9f7ff9f5ff",
  "f9d57ffbb73g10/7ffffffbfffbg16/99dbffffffffbbfbfffbfbfffffffffbfbfffdfbg11/bff9fdfff9d",
  "dfffbbfbffffffffbbg10/99ffff98g10/abffffecg11/9g16/8cg16/8fffffddffffbbg10/bffffffbfbf",
  "ffbffffdbd3fffec7g14/eg17/eaceffdf57ffffffffcfffffce56ffdff7ffea73fffffffffbeg16/eeeff",
  "fdfffffdeefffcfefffffffffcg11/eeeffdcg17/deffffdg22/bbfaffbb7fffdfdfffeec6g10/42ffabfb",
  "ffffcbffffffffaafaff9ff3ffffffffdbf3ffbf77ff9f57ffee67ffffffffab6ffffffefffdffffbcfeff",
  "fdf7ff89f6ffeff7ffabg16/beffff8df7fffffffffdf6ffaef6ffbdf7ffaag10/affffffbfaffdbg11/cf",
  "effcfdaffe8fafffffffff9dg15/ccg10/dbffffeefaffdfdfffeg17/bg14/6ffeff6ffef76ffff62ffaf6",
  "fffff6bg14/af63g11/affffffffbf77ffff73g122/"]

/-- Packed bitset 45 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask45 : Nat := sunMask% [
  "g20/eg12/bg10/ceg14/efcfffffffffeffafffffag20/eg12/bg11/dg41/dg23/dg162/dg11/dg75/bag2",
  "2/bbeffffaeg15/bg12/bfffffeg59/bfbfffbfffffbfbg27/bfbg27/bg223/efffffffffafag27/eeg15/",
  "bffbg28/eg10/bfffffffag28/ceg10/eag10/dfffffebg98/dfdg15/ddg149/bg35/bg16/ag41/bg126/e",
  "fefffdg11/cg28/dcg17/dfffffdg34/dfdffffeeeg10/eag10/cfffffffffbafeffbffbffffffffdbfbff",
  "bfffff9g17/bffffffffeffffffffbcfeg14/eg24/effff8g12/dfeffaefeffbdffffeg18/bfafffbg11/c",
  "fefffffffff8fafffffffff9dg16/dg10/dbffffeefaffdg23/bg20/eg10/ebffbfffffffeg15/afeg12/a",
  "g140/"]

/-- Packed bitset 46 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask46 : Nat := sunMask% [
  "g19/ef7fffffffffdg11/ecg16/ecg16/ef3g39/dg30/7g16/dg24/7g161/dg11/5g33/dg35/bg29/bffff",
  "ffeeg17/cg10/dfffffeg43/7fffff7g10/77ffff7fffff7bg40/7g36/bfffeg23/efbfffffffffefffffe",
  "fbg165/efbg27/eg19/bg28/eg18/ag10/eg17/ceg10/eag16/ebg47/bffff7g11/dg11/77g20/dfdg15/d",
  "dg18/7g11/7g234/7ffffeg42/7g15/ef6fffff7g33/efeg15/cfeg27/cg157/effffffffbcfefffff7g11",
  "/7g21/efffffff7fffffffffdffffaff6ffbfffffeg11/effffffffaffdg12/cfefffffffffcg11/ddg16/",
  "dg10/dfffffeefeffdfdg42/6g11/6ffbfffffff6bg16/eg21/bf77g128/"]

/-- Packed bitset 47 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask47 : Nat := sunMask% [
  "g19/cf6fffffbfffcg11/eceg15/dd7g10/bffffceag10/7g11/eg10/dfffffefeg28/56g28/7fffdcdeff",
  "df57ffdg131/df7g11/7fffdf3fffffdfffff3fffff1g21/dg11/dfdfffffbfffdfbg11/bfffefbaffffbg",
  "15/bg11/afbffffeeg16/c8bfffffbfffd9fffeefaffbg38/3ffff77ffff33g10/3bg22/bg23/bg17/7g18",
  "/bfffeg23/efbg15/efbfffffbg17/bg128/efeeffbfbffffef2ffffffffbfb3ffffffffafbbfffeaaffff",
  "ffffbeafffffffffeffeffffbg15/bfag18/efffdbffffdeffffdeeffffbbfffdcfffffefffff8ag10/bff",
  "fffabfffffbffffbg11/dfffffag17/bbfffd3g11/5g11/77ffff7ffffdg10/dfdffffdd7ffdfffffdd3ff",
  "fffdfff9f13ffbfbg11/7fffffbbg20/bf7bffffffffbfbffffdg12/bbfffdbbfffffbffff9fffbf7bffbf",
  "9fffbf7g126/bffffbffffff3g22/6g17/bffffeabg10/3ffffe7efffff3g16/7ffffffefffffffffefeg1",
  "5/cg29/cg11/dg142/effeffbd3fffbefeffcd56ff9f37ffef77g10/3fffffffffeebffffcf7ffdffffffd",
  "dfffaffeffbfffffafbg11/7fffefaaffdg11/dcfeffdfbbffedg11/d9g11/aafffcafffdfffffdf9fffee",
  "eeffdf9fffcfag17/ag12/6fffffeffff7ffffff7ffbfafffff22g16/e3fffffeffff3fffffffffbf33g20",
  "/efeg15/ccf6fffff7ffec5fffef6fffffcfffffffffcecefffccg15/cc4effffffffef6fffffffffeffff",
  "f"]

/-- Packed bitset 48 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask48 : Nat := sunMask% [
  "g21/7fffffffffdg11/ecg17/dg11/bffffcebg10/7g59/7g29/7fffdfffffdf7fffdg131/df7g23/dffff",
  "f3fffff1g33/dfdfffffbg57/afbffffeeg16/c8bfffffffffd9fffeefeg47/7g16/3g23/bg23/bg36/bff",
  "feg23/efbg15/efbg154/efffbfbg27/bfbbfffffbg46/ag18/effffbg23/cg11/aag10/bfffffabg10/bg",
  "11/dg23/bbffff3g11/dg11/7fffff7g15/dfdg16/d3fffffdg304/eeg11/7ffffefefffff7g16/7g16/ef",
  "eg15/cg29/cg157/effbfffffbffefffdf7g41/7g14/affeffbfffffag19/aeffdg12/cfeg22/9g11/aaff",
  "fdbfffffffffdf9fffeeeeffdf9fffcg19/ag12/efffffeg14/bfbfffff6bg16/eg11/3fffffffffbf3g40",
  "/dg11/d5fffff6fffffcg16/cg16/df4g11/6g15/"]

/-- Packed bitset 49 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask49 : Nat := sunMask% [
  "g31/eg12/cg17/dg11/bffffcg24/eg47/dg33/dcffffdg137/dg25/dfffffbfffff9g21/dg11/dfffffff",
  "bg57/afffffffeg16/c8ffffffbffff9fffefffffbg61/bg23/bg23/bg36/bfffeg25/bg15/efbg23/bg24",
  "3/dg11/dg12/cg11/8ag16/abfffffbffffbg35/bbg50/dfdfffffdfffdfffffffbg287/eg22/eeg16/eg3",
  "1/efffffffffefeg15/eg29/cg11/dg149/dg11/dfeg22/bg173/ag12/eg20/bfbfffffeeg16/eg23/bbg2",
  "2/eg15/dcg12/dg11/cg16/cg16/dcg28/"]

/-- Packed bitset 50 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask50 : Nat := sunMask% [
  "377bff004b0f004f5f2863fff8ca8f614f5f0842ff226ag14/044b0fffffffafffaff0f22f10468f0042ff",
  "2a627fafffaf627a26205a04204f45397bf52ae6a6f0426428c2f4204af4g12/244304ffffff20f204a8f2",
  "0620468f3142042f626622effeg108/337b37ffffff115ff13973fd33f3f7715b5599db99515bf1ffffff9",
  "15f113f7337ffffff15f3dfffffff337f37ffffff33777f777f77327f26124f001a4fc1ffffff12cf82fff",
  "fff1a4ff0124ff0ffffff326f263f5f00ffffff12ff0892ff80924f28326f22326ff23f6f22a27a2f244a0",
  "60f6f472862f6ffffff6042462a6226f04af6ffffff00f606266326ffffff20f286ffffff935717ffffff2",
  "2626e236f26g216/aafaaeffffff8acfcbffffff8eca8aeacafa8eca8acecffeg12/9fdb9bffffff9bfbfb",
  "8aff8fcacefafacaefaaeaeaaaefab327a27135f11024f412a62ff13c2f2664240ffffff226af2ffffff02",
  "4600064300g12/83f320ffffff024f102f6266f66f6666fe6654ce44ffffff6ce6f44ffec664c644ffffff",
  "d5dff5ffffff44c64444ef44ffffffc4ff44c4f6444cc6444cd64466e66666ef66aafafffacaf8cfcffda8",
  "eafcaeeafae8cafaaaeffb8acaf8fffffff8eff8cccffcfffffff8faf888faff8acef888cafcabeafaaaef",
  "fa2efa26f2fa2254ff47g12/61fa5208f202f0fbf2ffffff00f60254f322fffffff5f64682f20f88fe8a00",
  "f202aafaea27ff2f327fff98cfff804ffffa7g15/08ffff004fffffffff004fff155fffffffff02ffff84f",
  "fff484fff005fff2a6fff67efff767aa6ffffff146fc13c62f434f2b27463c0ffffff54faf0ffffff14668",
  "014738fffffff14f288f5f28834668f146380fffffff67fa2fffffff74ef4f64ff5ff7bf5f6cfdg15/4ef4",
  "fffffffafe10f75b5ffffffff2fa90f2fe11f26e72fffffff2ff72f3fff3g109/afaeec8da8ac8dfc9e8fa",
  "fec9da8ae8daccc8da88d8daf8g13/cdb88ffffffd9fbf9c8fa88d8def8f8da88fefafbffffee2f7f2e0ff",
  "a01ffffff6f62f64fc6c6ef43400f4600ff4bf1ffffff4f46440f4f00ffffff0ff20f8ff2000f46002f420",
  "8ffffffff6f22g108/"]

/-- Packed bitset 51 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask51 : Nat := sunMask% [
  "g10/7fcfffdg10/eeg31/5f5f4g16/66ffff7ffeff6ffff7e7fffffeff77f77fdffdff7ff777d7fff7ff7f",
  "ffffffffdd7f5g18/7f5fddg15/757f5f7df75f75g139/7f7fff77f7fff7ff77g24/7f7f7g23/77fffffff",
  "7777fffffff7f7ff6ff7f7f7fffe7fffffffeffeeffffff7f7ffffffffeg10/ee7f7f6g14/7ffe6f7ff6ff",
  "fffff7f7ff6ffffeefffeeffcdeefcfffdfeeg12/defefffffffffeg18/eg23/dfffffffeffeeeg234/eef",
  "feg13/effefefffeeeg36/efffeg13/effeefffffef7fffffffff5fdfffcffff6ff5ff7fffffe7g10/efff",
  "fffffdffeef7fff5g13/dff76fffffffdfffdf7ff66fffff6ffeffeefcde4ffffffffcf7ff7ffec6g24/dd",
  "fffd6fff6g20/dfecd6ef66677f7ffeefffefffffffedeffffdffdeffefffefffeg14/defcfffffffdfffe",
  "cfdffcg13/efefffffeffdffefceffffeeffffeg144/7g23/7g18/7g10/77g10/77ffff7e7fe6ffffff5ff",
  "fc5ffffff7cf6f6ff77e7fffffffffefcffffffddfffd5f7fcg16/6fcfdf6cffcffc6ffffffff7fe6fffff",
  "fff5ffff6dff5ff7fffffdg32/cff5f7g14/6fff5f7ff77g10/7g127/cedffdfffffffddfdfeddeecfddfd",
  "dffdffdg14/dffdg12/cefeccfdfefdfffffffffefffffffe7f7f6g19/5fffc7ef7ff57f7f45fffffdffff",
  "ffcfffef6f7f6g13/cfffc5ffffcdg16/eg109/"]

/-- Packed bitset 52 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask52 : Nat := sunMask% [
  "g12/dfffdg43/dfdfcg17/effff7fffff6ffff7eg46/dffdg20/dfddg16/dffffffffdffdg141/7g41/7f7",
  "g23/7fffffffff77ffffffff7ffff7g32/7g21/7f7f7g18/7f7ff7fffffff7f7g12/efffefeffdg32/eg53",
  "/eeeg261/eeeg40/eg16/eg20/dfffcffff6g23/effffffffdffeefffffdg16/76g11/df7ff66ffffffffe",
  "fffefeffeffffffffef7g68/7ef7e677f7g17/effffdg29/defcg11/edfdffcg15/efffffeffdffefcffff",
  "feg222/7efff6ffffff5fffc7g27/efeg12/5f7fcg18/efdffcffcffceg25/efffdff7g38/dff5f7g18/df",
  "7ff7g11/7g128/edffdg20/dfddffdffdg14/dg16/efeccfdfefdfffffffffeffffffff7g37/7f4dfffffd",
  "ffffffdfffef7f7f6g17/e7ffffcdg126/"]

/-- Packed bitset 53 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask53 : Nat := sunMask% [
  "g10/7feg14/eeg31/7f5f6g17/6ffff7fffff7fffffeffffffeff7g14/7f7dg17/dd7f5g18/7f5ffdg15/7",
  "77f7f7ff77ff7g145/7ff7g32/7f7f7g23/77ffffffff777g15/7f7f7fffe7fffffffeffefffffff7f7g19",
  "/ef7f7f6g14/7ffe7f7ff6fffffff7f7fffffffeffffefffcdfefcfffdg28/eg53/eeeg235/effeg22/efe",
  "g36/eg17/effeffffffef7g11/dfffcffff7fffff7g17/effffffffdffeefffff5g13/dff76g13/7ff66ff",
  "fff6ffefffefcdfeffffffffcf7fffffee6g29/dg31/ef7e677f7ffeeg11/edfffffdffdeffefffefffeg1",
  "4/defffffffffdfffecfdffeg13/efefffffeffffffffeffffeeffffeg216/7efff6ffffff5fffc7ffffff",
  "7efef6g15/efeffffffddffff5f7fcg18/efdfecffeffeeg10/e6ffffffff5ffff6dff5g41/eff5f7g14/7",
  "fff5f7ff77g10/7g127/eedffdg19/ddffdffdffdg14/dg15/eefeedfdfefdfffffffffeffffffff7g23/7",
  "fffe7ffffff7f7ffdg12/efffef6f7f6g13/efffe7ffffcg127/"]

/-- Packed bitset 54 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask54 : Nat := sunMask% [
  "g27/eeg33/dfeg17/efffffffeffffffffeg27/dg17/ddffdg20/dfddg369/eeffcdeefcfffffeeg44/eg2",
  "71/eeffeg61/eg17/effeg18/dfdfffcg47/dg13/dfffeg16/eeffffffffeffeefcdfcffffffffcg34/dff",
  "ffdefffeg22/eefeeffeeg19/edeffffffffeffefffefffeg29/ecfdffcg13/efefffffefffffffeeg228/",
  "effeeffffffdfffcffffffffefefeg30/dfffcg18/cfffeeffeffeeg20/dffffedg44/dffdg20/dg144/cf",
  "dg22/ddffdg20/dffdg12/dffffdfffeg11/eg12/eg23/eg12/dg12/cfffefefffeg13/cfffedffffeg127",
  "/"]

/-- Packed bitset 55 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask55 : Nat := sunMask% [
  "g64/dg22/7fffff7ffff7g47/dffdg20/dfddg16/dg153/7g41/7f7g33/777fffffff7ffff7g32/7g21/7f",
  "7f7g23/7fffffff7f7g21/dg431/dffffffff7g42/dg64/7g38/7g29/7ff7f7g72/dfdffdg258/7ffff7ff",
  "ffff5ffff7g42/5f7fdg22/7g34/dff5g44/df7g18/df7ff7g11/7g127/dfdffdg19/ddffdg20/dffdg12/",
  "dffffdg24/7fff7g33/7f77g18/7f7f7g151/"]

/-- Packed bitset 56 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask56 : Nat := sunMask% [
  "g10/7fffffff2fe3ffffcaff7fff7f2f4bffef6eg14/6f4fffffffffaffffffff67f3fe6ffff73ffbfeaff",
  "effffffbffbffbffffb9dfdf39g11/9dffdf9dff5315g15/355ff5g15/77731779f7bffbfffffffbg125/5",
  "fdfff7ff7ff7ff7f7ffdfddfffffbff5ff9ffffffdfdf997f77f7fffffffff7dfffffff7fff37ffffffff7",
  "77fffffff7ffff6ff7f733eefffffffff36g10/3f6ff2b66ff2ffffffbfeffe3f7fffffffff77fffafefff",
  "6f66f7b7e6ff23f6ff2ffeffabafebffcebdf8fefdfa8eg10/8cadfabebfef8cafeffffff89fe9efeebfef",
  "fffffabfabeffffff9fff9fffffffbffbffabefbg218/efefefffffffaffdg13/efcefaafcffafecffeg12",
  "/bfdfffffffffdfffffceg12/efffabeefafaefbb7ffe77ffff55dfffdffffbff5ff3f37fee54ffffff7fe",
  "af2ffffffdfee987ff3f1g26/efba7fe676ffef7676fe76fcef55fffffffcf6ff4ffef6g13/7fff7ffffff",
  "cdcefe6fefffffffffc5ff5fffffffcceeddeef7f66fe6ff6eef7ffffffffeeffdffffffefeeffeeeefeff",
  "ffffefefffcecefffffffffdeffccccffefffffffffefceefefffeeefdffffffefeffefeeffeffffbffaff",
  "ffd4g16/e5g11/1g10/8fff9ff4g11/5ff5fceff7fccffdf6affbfabffff27ff7ffafffff8ffffc0cffffa",
  "g16/6dg16/c9cfff555fffffffff4fffffccffff6f6fff6a7fffff6fff77effffefffeffffffdcffdffcee",
  "fffcfefefcefdfffffffdcfefcffffffddfffddcg17/dfffcfceedffeeffeg20/6ff5f6dffffffbffffefd",
  "g15/cff4fffffffbfe98f75bfffffffff3fa90ffff75f26e73fffffff3ff76fffff3g109/afafff8fffbcc",
  "dfffeafaffd9dbffe8fafdf9dbf9d8def9g13/cdbf9ffffffd9fff9ccfeffd8fff9fffffffffafbffffff3",
  "fff7effffd1ffffff6ff2ff4fd6d6ef43f06f4ffcff4fffffffffefeefe2f6ff2ffffff1ffa5fcff6f4ffe",
  "edffff3g122/"]

/-- Packed bitset 57 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask57 : Nat := sunMask% [
  "g26/deg34/dfffffffffeffffffffeg17/eg27/dg11/ddffffdfffdg20/dffdg19/dffdg141/dg17/dfddf",
  "fffffffdffdg28/dg44/eg11/eg21/eg11/eg23/efeg15/efffffefffefffcffdfcfffdg15/deg11/effff",
  "ffffddfffeg12/eg11/dfffdg248/eg16/effeg13/eg48/effeg11/effffffdfdfffdfffffffdffffffffe",
  "dg10/effffffffdffeg41/efffffffffefffefcffdffffffffcfefffffefeg42/cfffdg13/eefffeffffff",
  "eeg329/efffeg19/efefefdffdg10/efeffffffddffffdg22/efcfedffefffeg25/edg13/dg30/effdg20/",
  "dfeg142/eeffffeefefffddfffedfefdfdfffdffdffdg14/dg15/eefefffcfffdfffffffffeg26/effeffd",
  "fdedfffdffdg18/effeffeg11/dfffdfcffefdfffedg127/"]

/-- Packed bitset 58 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask58 : Nat := sunMask% [
  "g21/bffffdag17/eg14/efdfffffffffeffffffffeg11/bffffffffeg12/bffffbfdfffb9g11/9dg11/dg1",
  "5/bddg21/b9g16/bg127/dg17/dg11/dg75/beg10/bg11/bfeffffeeg15/bg24/eg18/effffbfefffeefff",
  "efeffffbg11/aeaffebebfffaeag11/eg14/ebfag27/bg223/efffffffffag16/efeefffffffffeeg15/bg",
  "31/eg10/bfffffffeg23/bffffeeg10/eag17/bg28/eg22/dg16/dg47/ddg149/afffffeg16/eg12/bg10/",
  "affffffeg22/eeffffeag143/ceffffefefffcg11/cfeffffffffddffffdcg17/dfffffcg30/effffedfff",
  "fffbg22/cg10/bffffffdbfffffffffbfbfffffffffbg131/bfaffffffffeeffffeafafff9dbffe8faffff",
  "fffff9dg16/ddfffffffffdbffffeefeffd8g22/bg17/effaffdffeffffcbffefefffffefffffffffefeef",
  "fafefffffffffdffag17/bg122/"]

/-- Packed bitset 59 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask59 : Nat := sunMask% [
  "g26/dag10/dffffffeg14/efdg18/effbffffffffbg27/ddffffdg23/ddg16/ddg22/dg162/dg11/dg75/b",
  "eg11/eg10/bffffffeg16/bg18/eg11/eg353/ag29/eg16/bg50/eg23/bfffffeg11/eg17/bg267/bfffff",
  "cg16/edg11/dg17/cg16/ceffffddffffeag17/bfffffbffffcadffffag34/ebffffdfdfffffffffdfffff",
  "dg11/eag29/eg11/cfefffdg11/dg10/dfffffdcg17/dfffffdg36/dg47/dg10/bfbfffffffffbg131/bfa",
  "fff9ffffeeffffeafeffd9dbfff9fafffffffffddg16/dg10/dbffffeffeg26/bg17/effeffcffeffffdbf",
  "fffdfffffdg15/ag32/bg122/"]

/-- Packed bitset 60 in the quad geo1r06neg y certificate. -/
noncomputable def certificateQuadGeo1R06NegYMask60 : Nat := sunMask% [
  "g26/deg14/effeg14/efdg18/effbffffffffbffbffag27/dg17/ddffdffdg17/dffdg162/dfdg17/dffdf",
  "ffffbffdffdffffffdfff99g59/bg24/bg17/bfffffbg28/bffffffbffffbffffffbffefffcffdf8fffdfa",
  "cg12/dag11/effffffff8fffdffffbg20/bg11/bffbg237/effdg21/dfffffdg15/bg17/ceg16/affefbff",
  "fffffffeffffffdfdfffdfffffffdffbfffffedg10/effffffffdffe9ffffbg30/bg18/efcffdffffffffd",
  "g34/dfffffeg23/effeffeefffeg56/dg15/dfdg52/efffffeg16/edg22/9fff9g19/ceffffefffffeeffb",
  "fag23/deg40/dfffffdfdg15/dg12/eg28/dfffdffffffffcfefefdffdfffffffdffffcg12/dg22/cfffef",
  "ffefffeg23/dfedg43/99ffdg20/dfffffbg129/efffdfffbcedfffeefefffddbffedfafdfddbf9dfdefdg",
  "14/dbfdg12/effeg17/afbg17/9g12/dfffdfefdffdffdg15/efffffag17/cffffdg132/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R06NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R06NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R06NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R06NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R06NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R06NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R06NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R06NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R06NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo1R06NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo1R06NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo1R06NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo1R06NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo1R06NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo1R06NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo1R06NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo1R06NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo1R06NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo1R06NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo1R06NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo1R06NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo1R06NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo1R06NegYMask22
private noncomputable def m23 : Nat := certificateQuadGeo1R06NegYMask23
private noncomputable def m24 : Nat := certificateQuadGeo1R06NegYMask24
private noncomputable def m25 : Nat := certificateQuadGeo1R06NegYMask25
private noncomputable def m26 : Nat := certificateQuadGeo1R06NegYMask26
private noncomputable def m27 : Nat := certificateQuadGeo1R06NegYMask27
private noncomputable def m28 : Nat := certificateQuadGeo1R06NegYMask28
private noncomputable def m29 : Nat := certificateQuadGeo1R06NegYMask29
private noncomputable def m30 : Nat := certificateQuadGeo1R06NegYMask30
private noncomputable def m31 : Nat := certificateQuadGeo1R06NegYMask31
private noncomputable def m32 : Nat := certificateQuadGeo1R06NegYMask32
private noncomputable def m33 : Nat := certificateQuadGeo1R06NegYMask33
private noncomputable def m34 : Nat := certificateQuadGeo1R06NegYMask34
private noncomputable def m35 : Nat := certificateQuadGeo1R06NegYMask35
private noncomputable def m36 : Nat := certificateQuadGeo1R06NegYMask36
private noncomputable def m37 : Nat := certificateQuadGeo1R06NegYMask37
private noncomputable def m38 : Nat := certificateQuadGeo1R06NegYMask38
private noncomputable def m39 : Nat := certificateQuadGeo1R06NegYMask39
private noncomputable def m40 : Nat := certificateQuadGeo1R06NegYMask40
private noncomputable def m41 : Nat := certificateQuadGeo1R06NegYMask41
private noncomputable def m42 : Nat := certificateQuadGeo1R06NegYMask42
private noncomputable def m43 : Nat := certificateQuadGeo1R06NegYMask43
private noncomputable def m44 : Nat := certificateQuadGeo1R06NegYMask44
private noncomputable def m45 : Nat := certificateQuadGeo1R06NegYMask45
private noncomputable def m46 : Nat := certificateQuadGeo1R06NegYMask46
private noncomputable def m47 : Nat := (sunMask% ["g2160/"])
private noncomputable def m48 : Nat := (sunMask% ["g2160/"])
private noncomputable def m49 : Nat := certificateQuadGeo1R06NegYMask47
private noncomputable def m50 : Nat := certificateQuadGeo1R06NegYMask48
private noncomputable def m51 : Nat := certificateQuadGeo1R06NegYMask49
private noncomputable def m52 : Nat := (sunMask% ["g2160/"])
private noncomputable def m53 : Nat := (sunMask% ["g2160/"])
private noncomputable def m54 : Nat := (sunMask% ["g2160/"])
private noncomputable def m55 : Nat := (sunMask% ["g2160/"])
private noncomputable def m56 : Nat := certificateQuadGeo1R06NegYMask50
private noncomputable def m57 : Nat := certificateQuadGeo1R06NegYMask51
private noncomputable def m58 : Nat := certificateQuadGeo1R06NegYMask52
private noncomputable def m59 : Nat := certificateQuadGeo1R06NegYMask53
private noncomputable def m60 : Nat := certificateQuadGeo1R06NegYMask54
private noncomputable def m61 : Nat := certificateQuadGeo1R06NegYMask55
private noncomputable def m62 : Nat := certificateQuadGeo1R06NegYMask56
private noncomputable def m63 : Nat := certificateQuadGeo1R06NegYMask57
private noncomputable def m64 : Nat := certificateQuadGeo1R06NegYMask58
private noncomputable def m65 : Nat := certificateQuadGeo1R06NegYMask59
private noncomputable def m66 : Nat := certificateQuadGeo1R06NegYMask60
private noncomputable def m67 : Nat := (sunMask% ["g2160/"])
private noncomputable def m68 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [5547, 17149, 25144, 31496, 50301, 25449, 55689, 13695, 5624, 25198, 46224, 29722, 50349, 25521,
    25549, 60859, 23739, 136064, 121758, 60702, 21539, 13823, 90057, 19515, 31905, 34378, 981,
    97589, 817, 22439, 62898, 1129, 150076, 97645, 59673, 46741, 61302, 81192, 14128, 61322,
    49481, 29922, 70826, 94673, 170705, 63005, 39633, 110290, 61328, 134264, 186157, 72231, 26055,
    22020, 39103, 24345, 34720, 136004, 700, 145749, 55440, 25694, 110206, 119476, 6658, 96711,
    23814, 39327, 55949, 90807, 14446, 34670, 95486, 103313, 111444, 80500, 49354, 24268, 24231,
    90911, 155334, 173979, 177194, 127396, 39270, 125462, 514, 500, 118985, 150272, 22811, 61103,
    91274, 125308, 49450, 25747, 111413, 86510, 39674, 39526, 61375, 113819, 70930, 56983, 20517,
    67826, 153783, 46822, 102055, 76800, 125849, 94763, 121839, 153274, 86005, 40668, 17665,
    111768, 125792, 124716, 60607, 1664, 7543, 2394, 56563, 68871, 15592, 150430, 165360, 130417,
    26314, 2447, 34856, 1775, 127753, 79324, 40208, 86161, 78972, 62004, 175460, 115525, 102178,
    72600, 119599, 72825, 171989, 49516, 149526, 187418, 92530, 91685, 39929, 1387, 121260,
    155514, 177282, 175748, 120032, 41016, 150524, 26451, 124476, 19106, 15709, 7888, 111955,
    63856, 176114, 127728, 3045, 15811, 162260, 93084, 96562, 140814, 158192, 69005, 78018,
    101849, 115895, 98315, 3233, 115713, 158773, 154625, 17689, 162777, 90654, 26171, 18961,
    141218, 72409, 125976, 41040, 7913, 35354, 59967, 109203, 119425, 182987, 82087, 27093, 3071,
    27389, 67276, 154701, 69214, 20814, 162611, 105982, 66418, 41266, 158211, 141179, 163073,
    172011, 40807, 20893, 103548, 153309, 18284, 171179, 111868, 61814, 73597, 51242, 2921, 80733,
    15487, 61558, 48094, 115840, 176094, 30446, 72868, 105649, 63389, 135351, 111810, 73274,
    47065, 9120, 2533, 67078, 41775, 82281, 56835, 140357, 63994, 53502, 41225, 63576, 63621,
    92880, 92910, 99072, 2870, 64145, 47551, 155618, 118252, 49897, 8779, 102340, 101930, 98844,
    69061, 14898, 102473, 35627, 118219, 104725, 104739, 80377, 3284, 68173, 131256, 47843, 85949,
    137312, 149914, 47954, 114254, 111902, 111393, 95385, 203870, 198780, 200963, 142120, 69506,
    71859, 42400, 163246, 132023, 3438, 96480, 120188, 149725, 50649, 71118, 165841, 82903,
    220809, 99232, 213835, 166779, 156060, 159907, 161925, 198830, 130615, 91829, 18372, 181421,
    136654, 93344, 219689, 163362, 102641, 178651, 69983, 18407, 198925, 219708, 64820, 83015,
    210253, 210636, 42899, 215169, 42954, 204548, 99505, 43002, 27901, 109536, 106477, 115256,
    10246, 138115, 33014, 183742, 216984, 205267, 93503, 172292, 83122, 183574, 189048, 193646,
    196021, 71488, 112522, 184031, 218524, 106713, 78499, 16255, 187722, 135421, 139446, 57949,
    156243, 222330, 186805, 10583, 109578, 219675, 207843, 91039, 193690, 3935, 93638, 36855,
    53875, 169581, 203197, 58040, 206374, 195518, 214773, 36982, 163674, 160132, 33055, 163725,
    43680, 161700, 74260, 192330, 190584, 161313, 172457, 220084, 178820, 91954, 107085, 194610,
    132906, 198622, 28486, 214925, 219123, 91416, 4656, 129741, 209312, 112927, 90365, 207902,
    112941, 160451, 91178, 83754, 74947, 58394, 196098, 221817, 155137, 48666, 44203, 44215,
    94216, 122422, 138626, 75083, 156628, 133113, 175885, 190199, 205090, 107459, 194199, 160610,
    11855, 141129, 217398, 149988, 172720, 92024, 218754, 133235, 174737, 121107, 32368, 100243,
    84094, 208157]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [24881, 173740, 118528, 44660, 18486, 89292, 160724, 5241, 24924, 28971, 196587, 180733, 44793,
    44808, 44817, 75495, 100418, 129176, 187084, 124492, 171904, 208160, 84245, 212127, 133663,
    144041, 105088, 182683, 84279, 12357, 81093, 5464, 201753, 195716, 84409, 203619, 148923,
    114590, 84489, 126708, 135559, 199780, 25041, 157044, 45349, 196360, 65351, 216356, 65361,
    67380, 121683, 220733, 129385, 70437, 179259, 111173, 139095, 79919, 195111, 170483, 113602,
    183726, 199574, 214166, 221351, 113662, 113692, 76327, 198673, 108681, 219284, 89943, 79971,
    13418, 192084, 70670, 45954]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [134831, 158133, 55, 54022, 18707, 30713, 5509, 76417, 164, 71985, 84960, 52464, 31590, 32598,
    38803, 55669, 76461, 5605, 19520, 81620, 19614, 370, 153199, 33688, 50867, 32513, 13654,
    38738, 19577, 46129, 55774, 29708, 31522, 17453, 25509, 59569, 67004, 24512, 19491, 1231,
    54051, 110453, 32805, 96546, 19962, 25471, 33814, 14938, 35021, 33596, 147803, 52486, 19538,
    81813, 22743, 111468, 113742, 46584, 119555, 135956, 34161, 130985, 76832, 62943, 148472,
    18059, 33918, 34695, 891, 80188, 24277, 130714, 110345, 76593, 78266, 145728, 17989, 6877,
    25863, 81660, 68634, 594, 80662, 19044, 99061, 119970, 103760, 34769, 110475, 392, 19867,
    72259, 193423, 39735, 187392, 92613, 21723, 56203, 171956, 56450, 104772, 196648, 20246,
    49604, 2674, 85140, 131443, 92937, 41441, 67919, 62630, 97553, 70772, 81718, 72248, 14974,
    26245, 92797, 197131, 122860, 128323, 49780, 40088, 35102, 87365, 147991, 193398, 47331,
    26340, 7433, 77240, 76732, 66256, 72763, 15154, 27078, 77298, 73187, 85914, 70973, 127018,
    8494, 126001, 150764, 165434, 27230, 8077, 98284, 95351, 92914, 192417, 188304, 87030, 102354,
    30895, 135070, 149515, 104567, 59704, 96789, 204208, 78272, 129922, 95685, 51593, 79269,
    80764, 135293, 55562, 20206, 121854, 215537, 7865, 153946, 77959, 137585, 15221, 85219,
    141844, 111786, 63411, 158408, 68951, 122934, 60067, 121878, 148726, 36573, 54939, 186677,
    3165, 98292, 150873, 71026, 85898, 114229, 8805, 8866, 64348, 137657, 145122, 97107, 204857,
    82861, 218818, 106193, 22226, 175806, 87993, 191381, 222340, 172055, 146327, 151148, 211026,
    158810, 21883, 194444, 222359, 198260, 176204, 185136, 143901, 176994, 116930, 127193, 114434,
    220048, 128982, 37291, 219262, 142893, 109791, 209355, 183025, 204015, 83951, 205855, 121934,
    133272, 44717, 184837, 172900, 208904, 22281, 117474, 123943, 59042, 216945, 147412, 201779,
    180873, 66932, 208213, 201846, 214853]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [54008, 19369, 38717, 17083, 17117, 153142, 50357, 46046, 84990, 30721, 78896, 49257, 229, 5709,
    51054, 67680, 1420, 134220, 33837, 33900, 31358, 7059, 94868, 33935, 46528, 127224, 6280,
    51151, 171078, 181349, 46811, 91253, 7305, 18987, 51353, 66311, 154411, 188956, 191403,
    102571, 42535, 16091, 43011, 65265]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [54008, 8, 153142, 38717, 17083, 49288, 30721, 84990, 21942, 33900, 1420, 33935, 5709, 267,
    34612, 8999, 25582, 46528, 187377, 22139, 51151, 181349, 46811, 91253, 7305, 166524, 110840,
    94868, 27189, 2818, 149592, 93148, 191403, 42535, 43011, 189081]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [54008, 8, 153142, 46046, 38717, 50357, 17083, 84990, 21942, 229, 49257, 67680, 134220, 33935,
    111707, 8999, 86611, 267, 25582, 31337, 46528, 17592, 51151, 101995, 181349, 91253, 7305,
    86812, 78368, 41079, 63459, 94868, 166593, 191403, 102571, 42535, 106263, 43011, 116744,
    222040, 189081]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [54008, 38717, 46046, 50357, 53191, 55696, 134220, 33837, 22575, 229, 49257, 33900, 5921, 964,
    31358, 70757, 1420, 267, 127224, 67680, 91641, 111707, 31336, 34477, 17592, 6280, 171078,
    87307, 101995, 91259, 7305, 61444, 34926, 18987, 51353, 144495, 86812, 41079, 20318, 52680,
    27189, 60760, 188956, 22213, 129621, 102571, 106263, 53747, 16091, 43011, 116744, 170410,
    65265]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [8, 134831, 54022, 153150, 5509, 52468, 76461, 81774, 81620, 55669, 50334, 19520, 5709, 33688,
    17360, 71946, 17453, 21942, 33935, 31590, 267, 59593, 25511, 110453, 25582, 84990, 32513,
    54051, 14402, 19538, 144927, 31654, 34161, 130977, 78266, 31337, 24512, 22149, 19577, 13978,
    31600, 113742, 135956, 150201, 76670, 21977, 6877, 25859, 6971, 33850, 19491, 6824, 150060,
    23543, 62943, 70728, 145772, 24277, 51151, 145728, 46528, 81718, 96051, 34612, 87115, 901,
    46302, 62630, 47707, 70772, 891, 96546, 964, 60484, 30895, 72248, 72259, 92588, 8999, 171956,
    96816, 7433, 56019, 46407, 80188, 92613, 47712, 21723, 59738, 29959, 95687, 196648, 90958,
    122667, 3214, 76832, 97561, 72104, 72205, 19638, 14974, 92797, 197131, 114039, 128323, 68747,
    181349, 54836, 26566, 135293, 193398, 55562, 56671, 194025, 15629, 20206, 102150, 77240,
    114136, 77298, 20246, 41063, 141969, 155534, 110840, 94868, 150797, 98284, 98292, 150873,
    118116, 192417, 188305, 90205, 102354, 87823, 59831, 8842, 93148, 56946, 66087, 87307, 164821,
    135218, 92811, 77189, 78272, 140737, 98603, 40149, 87365, 79269, 86812, 137599, 15221, 141844,
    111786, 63411, 8420, 115925, 18162, 150591, 145403, 105881, 127012, 95732, 114870, 27402,
    8494, 126001, 36018, 54403, 2674, 85140, 184883, 134450, 165434, 9258, 27230, 8077, 150844,
    3187, 92937, 14858, 87030, 114229, 8805, 134488, 166593, 8866, 63767, 210239, 87890, 188218,
    102539, 87993, 191403, 116241, 122326, 151138, 158810, 215313, 116370, 222359, 119377, 191544,
    88594, 143901, 198298, 222040, 189081, 176994, 28370, 139540, 127193, 148390, 220048, 128978,
    156563, 37291, 219262, 21310, 83795, 167347, 188674, 159168, 156654, 188190, 107432, 222063,
    205855, 111013, 216266, 133272, 120520, 177853, 120534, 53957, 156789, 205345, 171393, 118569,
    187060, 147342, 18512, 170222, 125737, 29132]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [158133, 71985, 31458, 30721, 17083, 19614, 13553, 103678, 34676, 13654, 153199, 55774, 97631,
    164, 17704, 46767, 17989, 147803, 49288, 33837, 34431, 542, 19962, 19867, 22307, 46129, 32805,
    187377, 155471, 119970, 39416, 25951, 17607, 81891, 110345, 54705, 49780, 51593, 147991,
    166524, 104772, 149592, 134995, 79175, 207636, 135070, 119555, 130868, 193423, 39735, 149515,
    204222, 26559, 80764, 90943, 139378, 187431, 15274, 131443, 27189, 148726, 85898, 184737,
    197227, 177470, 88127, 211026, 194444, 43011, 146471, 198260, 83432, 44188, 209355, 183029,
    177086, 83974, 100283, 143109, 133450, 172900]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [13611, 158133, 17172, 25160, 13844, 17349, 13553, 31565, 82, 13654, 34676, 153185, 17704,
    17989, 34431, 187377, 46129, 134995, 130927, 119647, 53451, 96370, 49288, 134784, 49667,
    54040, 39408, 193423, 54705, 66007, 61408, 104773, 164847, 90074, 164756, 166670, 34695,
    79175, 207636, 17607, 204222, 22926, 51593, 26559, 201376, 176667, 80764, 1521, 7920, 139378,
    25342, 131443, 126170, 85892, 97811, 142111, 189972, 43011, 146471, 48264, 205725, 44188,
    168691, 177086, 83974, 92044, 220380, 187022, 133450, 180707, 188560, 172900]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [23509, 25160, 31458, 5648, 13707, 5751, 13553, 49257, 103678, 22732, 17704, 17989, 187377,
    191963, 6934, 62944, 17592, 54602, 101296, 54705, 104773, 39408, 17607, 122247, 126938, 81475,
    164847, 53451, 164756, 109216, 68089, 134468, 54356, 207636, 14065, 101995, 60910, 86611,
    91253, 191303, 26559, 201376, 176667, 72709, 174410, 119662, 90074, 137457, 139378, 22855,
    25342, 69219, 15274, 131443, 96370, 64203, 97811, 184737, 218833, 174619, 189972, 134574,
    146471, 204638, 44188, 115381, 166255, 83974, 92044, 187022, 172900, 216286]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [23509, 158133, 55, 30713, 71985, 17083, 13553, 103678, 134220, 49257, 5605, 97631, 153199,
    17989, 22732, 38738, 13654, 22743, 52486, 32805, 6934, 164, 46129, 187377, 19867, 14938,
    17592, 119555, 101296, 110345, 39735, 49780, 111707, 86611, 80764, 164756, 92914, 370, 33918,
    103760, 135070, 147803, 149515, 101995, 104567, 204208, 91253, 176667, 137457, 41079, 63459,
    187431, 150764, 15274, 131443, 148726, 96370, 68089, 119970, 24706, 41441, 209829, 69492,
    211026, 195957, 194444, 134574, 43011, 198260, 114434, 44188, 209355, 183025, 100283, 172900]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [8, 55, 54022, 153150, 25160, 23509, 30713, 52468, 5648, 49638, 134220, 5751, 50310, 71946,
    49257, 145728, 38746, 370, 13707, 21942, 33850, 267, 25582, 17453, 26002, 61881, 25991, 97631,
    32513, 1176, 59631, 92192, 46129, 24512, 171078, 6971, 29878, 22732, 438, 683, 19577, 35021,
    34477, 70728, 97395, 6934, 56019, 30096, 29888, 96546, 71537, 113742, 6860, 101296, 87115,
    110453, 33596, 148341, 31600, 50391, 17647, 1660, 97561, 38897, 50926, 891, 1300, 66087,
    17592, 184684, 54529, 392, 114039, 95512, 196646, 55562, 7425, 14938, 31727, 72205, 206486,
    31616, 128410, 51210, 26566, 91526, 190608, 103942, 79344, 102150, 77232, 164756, 134468,
    169090, 46302, 76832, 14974, 87307, 40395, 92811, 68747, 59738, 111707, 87395, 201376, 171956,
    189724, 80310, 20246, 41079, 92836, 119850, 150764, 69227, 131731, 121878, 128153, 9258,
    31128, 131292, 131538, 102354, 114235, 30080, 87740, 50625, 24055, 92225, 86611, 97926, 95685,
    130144, 61438, 144495, 86812, 137457, 78368, 115691, 51686, 105881, 63459, 126025, 187431,
    148726, 78463, 125099, 96370, 87458, 68089, 14858, 61795, 87030, 8805, 118200, 134393, 174110,
    73615, 73912, 102512, 24069, 216568, 123035, 87890, 191783, 162083, 122326, 151148, 195957,
    172160, 137983, 219458, 69966, 198565, 110930, 212613, 120319, 189972, 16073, 134574, 138083,
    204638, 199227, 21154, 104834, 211143, 3878, 126533, 74456, 190122, 205801, 138545, 117139,
    213360, 169842, 44127, 154991, 4878, 11513, 37230, 89041, 115381, 221307, 197894, 207267,
    176357, 196131, 210061, 156654, 188190, 185519, 11882, 92044, 121667, 204503, 177853, 188822,
    159328, 18512, 29046, 170252, 196270, 5351, 133636, 30992, 100703, 170274, 45136, 144816,
    215923]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [134831, 5509, 76461, 31590, 92129, 164, 33688, 5605, 33935, 31522, 59593, 13654, 17360, 55669,
    81620, 71985, 67004, 135956, 111468, 34161, 130977, 19520, 33814, 52486, 31337, 32805, 964,
    136903, 56450, 153199, 19538, 62943, 54051, 17989, 81718, 127226, 147803, 67680, 110345,
    19491, 39735, 197131, 181349, 111692, 21723, 15629, 161206, 92914, 32549, 70772, 5921, 136565,
    30895, 25859, 72248, 149515, 92613, 92797, 96789, 73132, 35102, 87365, 121854, 215537, 77298,
    15221, 85219, 141844, 111786, 8420, 73690, 126001, 36018, 54939, 186677, 8077, 150873, 118116,
    163163, 192417, 24706, 188305, 90205, 98424, 8866, 209829, 102539, 87993, 106263, 21883,
    114434, 128978, 156563, 37291, 219262, 21310, 222063, 133272, 120534, 172900]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [134831, 18712, 5509, 76461, 31590, 96617, 33688, 77906, 33935, 103678, 59593, 55669, 17280,
    81919, 14402, 81876, 34161, 13762, 96051, 135956, 173551, 19520, 19538, 901, 964, 62943,
    54051, 81718, 54602, 25859, 78170, 197131, 96816, 17704, 46528, 62630, 21977, 150060, 145772,
    18895, 97488, 92797, 181349, 73132, 7282, 72709, 71408, 80800, 92914, 93148, 14233, 31337,
    6824, 13952, 62984, 30895, 148435, 72248, 164821, 92613, 191303, 87417, 176667, 104773, 20206,
    77298, 41063, 15221, 141844, 165658, 111786, 126001, 36018, 26724, 56890, 150797, 8077, 66494,
    150873, 192417, 188305, 90205, 87819, 97811, 109348, 86024, 102539, 87993, 187595, 116370,
    220048, 128978, 156563, 21310, 111013, 133272]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [18712, 134776, 96617, 13762, 92129, 17280, 81171, 33688, 33935, 70711, 53240, 666, 50896,
    103676, 964, 78266, 13914, 84960, 62943, 67680, 140714, 39372, 135956, 646, 1604, 249, 13862,
    31337, 81813, 21977, 62984, 39544, 119510, 96762, 92483, 55746, 806, 46528, 134348, 67769,
    148435, 129907, 18895, 155361, 25767, 110345, 197131, 111692, 7282, 114834, 76925, 61522,
    8664, 176801, 80800, 166671, 97680, 6824, 13952, 59637, 136565, 30895, 60544, 54602, 25802,
    111566, 29949, 111918, 191303, 87417, 191880, 49580, 122667, 97222, 162797, 15221, 111786,
    91752, 1979, 26724, 157514, 56890, 30280, 92941, 192416, 97811, 128184, 98455, 115318, 188941,
    26977, 98499, 109348, 106263, 158224, 196471, 21883, 158614, 106560, 21192, 99833, 190139,
    50066, 37291, 118506, 179351, 89394, 19299]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [54008, 134831, 46046, 31590, 33680, 103676, 134172, 84960, 147803, 17360, 31522, 90631, 78170,
    50896, 13654, 50895, 54602, 111468, 135070, 52486, 13914, 6900, 127226, 18895, 155361, 19491,
    55746, 81813, 62630, 66994, 54051, 81718, 200365, 111566, 119719, 49801, 7282, 114834, 32805,
    13952, 5921, 17989, 149515, 111692, 35102, 40149, 87417, 56621, 7335, 202140, 109014, 61522,
    8664, 8077, 95351, 150873, 101629, 114265, 98455, 32549, 109348, 106263, 158224, 83309, 16356]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [54008, 134831, 46046, 25160, 158133, 55, 30713, 76417, 5648, 134220, 31590, 50867, 49638,
    55696, 33680, 81620, 49257, 71985, 19491, 90631, 84960, 19577, 38746, 46129, 50895, 267,
    13654, 147803, 110455, 19614, 94666, 370, 52486, 35021, 17360, 81813, 32805, 96546, 33596,
    67422, 31336, 67004, 31522, 62630, 5921, 54051, 557, 14938, 136565, 111468, 200365, 135070,
    6607, 72248, 171078, 101296, 87326, 162935, 891, 38964, 70728, 1300, 66089, 81718, 17592,
    155361, 97427, 72267, 166428, 104567, 110783, 35102, 76908, 76732, 105210, 92359, 34769,
    80188, 87307, 53313, 119719, 92811, 68747, 49780, 63337, 63290, 86611, 40088, 129922, 87395,
    8276, 102073, 201376, 61444, 15154, 202140, 73187, 86812, 9530, 63874, 78368, 92836, 63459,
    126015, 52680, 8595, 47971, 19926, 31727, 34477, 17989, 92225, 149515, 96777, 164821, 96789,
    111692, 92662, 73132, 125808, 40149, 171962, 135293, 144495, 85914, 137585, 85219, 41079,
    40723, 35380, 32098, 20318, 3075, 66392, 68951, 126025, 60067, 121878, 2678, 137517, 161206,
    8664, 8077, 95351, 92914, 150873, 92937, 188304, 60760, 61795, 9357, 41526, 32549, 22226,
    106263, 151148, 211026, 114920, 36615, 213531, 149468, 187738, 176204, 16356, 114434, 220048,
    113358, 217278, 45174, 217674, 113390, 207348, 68328, 170410, 65235, 65265, 113554, 214585,
    29364, 214414, 13142]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [54022, 38717, 18707, 32598, 33711, 25471, 33837, 53191, 50357, 29700, 29810, 76593, 52464,
    78266, 229, 1231, 81660, 80662, 110158, 22575, 145728, 33900, 25509, 97553, 392, 594, 59569,
    1193, 6877, 127224, 19044, 21723, 105427, 153199, 33918, 103760, 70772, 19620, 144726, 135956,
    26245, 59704, 92613, 1422, 91259, 7305, 68758, 72763, 7865, 27078, 159475, 91678, 70973,
    121865, 8494, 119902, 85140, 165434, 99061, 207768, 114229, 8805, 129621, 16091, 170681]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [54022, 32598, 25471, 55669, 61009, 53191, 29700, 135956, 76593, 78266, 33850, 130714, 594,
    22575, 145728, 153199, 97561, 62821, 127226, 119159, 19044, 18059, 14974, 34930, 32513, 59569,
    76832, 392, 92613, 114039, 21723, 8999, 34695, 1176, 6078, 103760, 50926, 70772, 62943, 6877,
    187392, 59704, 122860, 105427, 91259, 87365, 26566, 81938, 7865, 27078, 20246, 82154, 141844,
    159592, 159475, 70973, 137606, 8420, 127018, 95732, 114870, 85140, 165434, 36573, 207768,
    105749, 118116, 114229, 8866, 137657, 97107, 175806, 197227, 172055, 147412, 121194]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [114672, 50896, 61009, 29700, 29810, 13862, 52468, 17453, 6157, 33850, 148341, 71537, 108961,
    32513, 22575, 97561, 25703, 127226, 392, 119159, 134172, 59569, 30096, 76832, 18895, 103709,
    40395, 49801, 91259, 7303, 167715, 34930, 114235, 13914, 34695, 1176, 67769, 6877, 68634,
    144726, 1660, 136147, 68760, 72763, 20246, 162797, 112188, 144849, 91678, 9066, 35408, 26719,
    119902, 85140, 87553, 118911, 165434, 30280, 98455, 145158, 197227, 158224, 16073, 173269,
    141445, 171558, 205515]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [18707, 5528, 32598, 33711, 53191, 101330, 17278, 29810, 80199, 52468, 71872, 13862, 594, 1231,
    1193, 76593, 5694, 22575, 6877, 14080, 81660, 108961, 134172, 32513, 59569, 33918, 67769,
    19620, 127224, 40395, 91259, 7303, 119902, 153199, 34695, 30096, 1176, 144726, 26245, 59704,
    92612, 54625, 177255, 1422, 136147, 68760, 72763, 101795, 150389, 159475, 91678, 9066, 199810,
    87553, 118911, 165434, 131578, 98455, 145158, 172055, 69874, 16073, 16091, 10262, 173269,
    127639, 170681]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [8, 52468, 18712, 153150, 54022, 25160, 31496, 5624, 76461, 46157, 96617, 110455, 33688, 13762,
    60702, 33935, 17704, 19575, 21950, 50830, 59613, 90057, 25582, 31600, 71537, 14307, 85983,
    23812, 54529, 392, 97361, 25767, 6860, 438, 81919, 148472, 500, 78266, 22139, 113742, 105220,
    22010, 134348, 38897, 50926, 56019, 67915, 6824, 31814, 191963, 25991, 683, 94701, 85767,
    26025, 145749, 26055, 1033, 170705, 54372, 135956, 150203, 53123, 154483, 46528, 24512, 46741,
    147792, 6658, 52924, 59631, 46302, 14233, 97463, 76666, 97561, 161764, 87115, 97635, 14147,
    61322, 817, 31337, 940, 39068, 846, 163052, 34872, 164847, 7425, 153266, 85652, 54040, 56342,
    29949, 55545, 124727, 128410, 114039, 40070, 59738, 121260, 127805, 162490, 177282, 174410,
    96691, 104773, 122667, 77240, 49516, 1333, 39900, 2354, 92811, 20517, 126938, 173551, 150430,
    40487, 54754, 62128, 72709, 101749, 194027, 87307, 101685, 168838, 1686, 60910, 33453, 53115,
    155514, 155572, 129988, 171956, 176667, 109198, 86768, 179543, 80830, 87458, 47551, 8779,
    41490, 69057, 97811, 102505, 42213, 52931, 61558, 104743, 40445, 186400, 90585, 87349, 61438,
    20246, 137599, 105510, 41063, 165658, 111786, 137606, 155534, 110840, 158408, 192403, 114870,
    146070, 22855, 8563, 157514, 66418, 61532, 161193, 163020, 150797, 9258, 163073, 176801,
    207768, 164892, 69233, 20385, 101849, 188296, 69277, 97036, 8142, 32190, 92941, 77441, 20893,
    144512, 141947, 20902, 47562, 61795, 59817, 87030, 26906, 15886, 101930, 134488, 73860, 73897,
    166593, 90841, 68140, 17689, 35627, 32227, 174111, 73100, 23110, 118134, 68163, 71082, 54705,
    112165, 56703, 35375, 82383, 63389, 20651, 20664, 78413, 92717, 105881, 85949, 3053, 36467,
    131429, 66392, 14809, 173580, 96356, 102234, 162278, 102278, 110675, 92910, 106015, 126170,
    131546, 114254, 158057, 60098, 2923, 188931, 169090, 103455, 97043, 9675, 216825, 145088,
    210239, 106106, 171245, 69514, 106142, 102539, 153996, 71167, 218833, 172105, 184972, 162083,
    190627, 181962, 94964, 189912, 82987, 204449, 71213, 137983, 206311, 196471, 3710, 178651,
    69983, 196720, 99490, 217723, 189972, 181998, 115335, 99505, 138083, 99555, 204614, 184488,
    116440, 138136, 106531, 103569, 118826, 3757, 104834, 214471, 169422, 211151, 28031, 21192,
    67517, 120344, 60957, 181469, 119368, 176200, 201547, 74116, 79635, 107019, 191544, 151607,
    88594, 62579, 186870, 196888, 33618, 86745, 195272, 206663, 109647, 187233, 135473, 102803,
    215863, 209937, 167194, 157863, 50066, 218675, 169792, 138545, 123525, 205571, 48581, 164979,
    83607, 144271, 128959, 77632, 213360, 100023, 44127, 88996, 214552, 4878, 160451, 199364,
    83754, 142879, 142893, 215769, 167357, 156654, 83809, 118506, 185519, 205090, 202406, 221283,
    170892, 81034, 175891, 216995, 217894, 133235, 143050, 92044, 182403, 218396, 175189, 105051,
    121667, 191206, 164083, 156755, 185605, 120534, 58773, 161427, 195534, 194888, 205345, 5241,
    200793, 44808, 133516, 111030, 177866, 175929, 208855, 221443, 177887, 109878, 18512, 200208,
    173026, 89394, 129176, 159251, 124482, 89422, 30569, 133636, 205074, 104393, 134699, 16712,
    216669, 222375, 104419, 144816, 38055, 81093, 58977, 221251]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -2, -1) (1, 0, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [134831, 13611, 13553, 5509, 17172, 50301, 5547, 25178, 25144, 55669, 136064, 32513, 130766,
    150024, 25449, 267, 135031, 31590, 46407, 71390, 19538, 81221, 17607, 33850, 25859, 80188,
    39270, 80238, 81774, 17453, 30895, 187377, 72157, 207636, 141518, 193423, 6971, 59593, 21977,
    964, 39408, 189684, 101313, 34161, 130977, 71946, 46205, 39103, 22439, 23543, 49667, 59675,
    700, 14402, 31742, 31905, 97589, 55442, 150060, 34720, 72104, 34773, 79175, 148435, 34097,
    111413, 121839, 981, 17399, 47705, 90911, 56983, 26559, 143702, 7029, 72409, 164756, 150844,
    3214, 901, 13978, 94673, 124716, 60607, 197131, 128323, 165360, 95687, 34856, 80764, 1535,
    55562, 40208, 96816, 90074, 141969, 15221, 59969, 51392, 30051, 66494, 85175, 32192, 98315,
    3233, 153309, 59831, 101660, 63767, 56946, 29932, 66087, 63317, 135218, 39929, 46805, 73132,
    54836, 40151, 76800, 1775, 54852, 86204, 24400, 7402, 72868, 141844, 105649, 213382, 63411,
    139378, 8494, 124268, 27170, 125863, 85142, 94868, 162611, 184883, 41225, 134450, 158211,
    36573, 98799, 164814, 47954, 171006, 8787, 8842, 73851, 93148, 128185, 220784, 178604, 106363,
    202318, 132322, 146421, 146471, 209213, 205725, 43594, 192014, 132840, 184534, 198622, 202163,
    128978, 21310, 83795, 188684, 159168, 187883, 160532, 188190, 92002, 107432, 62609, 111013,
    83974, 32345, 120520, 177853, 208157, 53957, 166256, 133450, 118569, 188560, 24951, 125558,
    187062, 220531, 147342, 177914, 90748, 195480, 18599]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [25549, 13844, 182, 17349, 121758, 5709, 49288, 84990, 21611, 82, 31565, 31654, 25521, 136004,
    145772, 34678, 81718, 134995, 25694, 153185, 34431, 119476, 96711, 94763, 18284, 60863, 25511,
    62630, 62898, 62943, 54356, 91274, 130927, 80216, 2447, 40990, 119647, 109216, 98284, 150873,
    171179, 23739, 24345, 34737, 14953, 72259, 92797, 61408, 150434, 47787, 129553, 193398, 26340,
    90958, 32062, 77298, 41106, 18162, 35982, 36018, 140357, 131443, 8077, 98292, 165451, 98424,
    8866, 203505, 194444, 138115, 186578, 83464, 11690, 58609, 220380, 118528, 180733, 50747,
    29132]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [60417, 136485, 32473, 5709, 121758, 134835, 49288, 13844, 49173, 31565, 17280, 84990, 148997,
    134995, 50833, 34678, 145772, 97620, 60859, 153185, 34431, 95281, 49724, 119647, 130929,
    134856, 13952, 62984, 54356, 61211, 120850, 90531, 18284, 25511, 130927, 22682, 2343, 54703,
    78272, 61408, 150434, 175748, 103958, 59782, 77299, 85220, 94793, 131663, 147946, 56774,
    109251, 35982, 47462, 27230, 98292, 165451, 73022, 163089, 98424, 203505, 194444, 222317,
    83464, 83475, 163820, 151782, 162110, 220380]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [136485, 22084, 21910, 32473, 17280, 13844, 13707, 5648, 34284, 5751, 148997, 31565, 134995,
    52891, 5883, 34678, 145762, 55688, 165804, 49724, 55787, 13952, 23935, 61211, 90531, 122247,
    191303, 129553, 76925, 40990, 80800, 996, 62984, 14065, 119476, 86611, 61408, 150434, 98012,
    161131, 175748, 111959, 77299, 131663, 23832, 27154, 154701, 69219, 66448, 98780, 165451,
    73508, 153234, 138115, 83475, 151782, 83553, 90397, 86041]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [25549, 182, 17280, 13707, 84990, 5751, 5648, 31654, 121758, 25521, 136004, 25511, 34678, 81718,
    25694, 17592, 145772, 127396, 6934, 60859, 153185, 55787, 119476, 130927, 94763, 18284, 23739,
    62630, 13952, 62984, 14065, 79163, 2447, 40990, 86161, 41106, 109216, 80800, 171179, 24345,
    96546, 54356, 91274, 72259, 101995, 149526, 187418, 122247, 86611, 191303, 193398, 175748,
    77298, 20318, 35982, 154701, 36018, 69219, 140357, 125099, 8077, 150873, 14858, 69428, 138115,
    83475, 83553, 118528, 180733]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [134831, 32473, 13553, 5511, 136485, 17172, 49173, 22431, 13544, 22084, 55669, 21910, 31548,
    31565, 17280, 136064, 55688, 46223, 46390, 55787, 33850, 81221, 52493, 19538, 31590, 46407,
    81774, 19483, 25723, 25859, 144835, 134995, 5751, 145762, 165804, 105191, 49724, 267, 34572,
    21977, 150060, 964, 6496, 128367, 38839, 39693, 31905, 49667, 17548, 61211, 193423, 59593,
    46443, 134856, 52891, 34737, 47705, 34678, 189684, 68676, 110290, 50542, 120850, 139918,
    80517, 34161, 806, 17399, 13952, 30125, 39466, 213660, 792, 56983, 26559, 129553, 143702,
    101571, 24400, 103958, 35800, 90074, 150840, 901, 81638, 62984, 187391, 207636, 25633, 94673,
    90531, 63317, 59704, 103525, 91657, 191303, 98780, 3214, 153309, 101660, 5813, 981, 996,
    33289, 134403, 13976, 14953, 29932, 5944, 34773, 46646, 61251, 94741, 164821, 181349, 46805,
    22500, 154676, 76800, 98012, 1775, 1785, 86204, 175748, 32893, 1521, 96816, 62000, 77299,
    94793, 131663, 105649, 213382, 130604, 63411, 61487, 109251, 3130, 180312, 47462, 85142,
    94868, 162611, 27198, 66254, 51788, 30046, 98766, 72968, 121361, 40798, 32192, 73022, 18263,
    103328, 128185, 130286, 146327, 68214, 166813, 166829, 211865, 146471, 146486, 205725, 184534,
    169692, 201243, 11174, 151782, 209576, 188190, 11882, 53957, 81068, 160737, 133448, 125558]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [13611, 60417, 49288, 134835, 32513, 13844, 71390, 39270, 50301, 5648, 38849, 95281, 33839,
    55442, 72104, 80188, 71946, 50833, 17453, 135031, 25511, 130766, 130929, 1134, 72157, 30165,
    195425, 76547, 39103, 33528, 22439, 59675, 690, 103744, 40151, 40967, 41640, 26340, 119647,
    59969, 36573, 98292, 98315, 126120, 83974, 208157]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [13611, 111228, 60417, 49288, 38763, 134835, 55429, 13844, 23965, 39270, 72011, 13747, 38849,
    127396, 33839, 72104, 30812, 149429, 55634, 50833, 1134, 690, 53012, 31851, 30165, 26340,
    19441, 294, 76547, 90624, 130929, 51020, 33528, 22439, 23935, 5963, 97487, 34290, 46674,
    31974, 86182, 51299, 40967, 41640, 119647, 159495, 27472, 32786, 2854, 69359, 187601, 83974]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [111228, 60417, 30705, 38763, 134835, 55429, 52507, 23965, 5648, 72011, 38849, 166022, 50301,
    13747, 127396, 13707, 90624, 1134, 53012, 97487, 6934, 31851, 31974, 72157, 129922, 69359,
    294, 51020, 1176, 23935, 5963, 149429, 783, 62062, 86182, 40967, 41640, 1825, 35484, 126065,
    2854, 148070, 64290, 69803, 194248, 210557, 212397, 178579, 187601, 88893, 194745, 86041]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [13611, 60417, 97281, 25449, 55429, 5648, 23965, 39270, 13844, 71390, 50301, 13747, 13707,
    127396, 80188, 32513, 17453, 90624, 1134, 14065, 53012, 97487, 72157, 95687, 30165, 39103,
    130929, 1176, 130805, 22439, 54681, 23935, 50991, 95500, 86611, 69219, 184883, 36573, 2854,
    134961, 47954, 96459, 92002, 208157, 86041, 24951]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [5511, 32473, 49175, 50301, 17172, 30705, 22084, 55429, 21910, 19520, 97281, 5648, 17280,
    134172, 55688, 31565, 267, 286, 23965, 81774, 33858, 76529, 13707, 46223, 25449, 17453,
    127396, 108878, 249, 166022, 95247, 14022, 5883, 165804, 50896, 153732, 72011, 21981, 207644,
    21610, 145762, 19909, 49257, 55787, 31590, 150060, 60667, 6496, 97487, 6934, 72157, 193423,
    29878, 90624, 5751, 39693, 46443, 31907, 81638, 148997, 34773, 49705, 19670, 111566, 53012,
    97533, 159351, 806, 97680, 996, 130805, 23935, 61211, 67769, 68676, 39466, 50991, 666, 51598,
    1785, 1535, 174814, 51316, 55715, 13952, 17548, 54067, 39078, 148435, 50542, 49724, 134266,
    26559, 129553, 103958, 19441, 901, 14128, 1176, 62984, 80540, 94741, 39929, 47301, 86182,
    129922, 191303, 2421, 98012, 8316, 86204, 7029, 175748, 90949, 105326, 119805, 66448, 8023,
    98766, 80349, 150840, 165451, 137213, 85175, 153234, 101638, 181727, 60116, 24345, 39116,
    14945, 14974, 51555, 103525, 179469, 86611, 97926, 154672, 143702, 97724, 1825, 62000, 111959,
    195833, 20691, 23832, 180312, 36021, 69219, 85142, 94868, 154285, 66254, 64085, 36214, 30046,
    71408, 82301, 8674, 169067, 85063, 72968, 2854, 98780, 134961, 192416, 73022, 69046, 82561,
    103328, 101895, 64290, 130286, 18331, 73628, 86272, 21686, 165464, 93239, 99180, 69803,
    212397, 146327, 68214, 27807, 64765, 187676, 146471, 163468, 163487, 43265, 116587, 148529,
    97175, 132790, 136895, 123465, 4616, 88893, 191594, 178929, 80064, 151868, 117139, 169910,
    219902, 194684, 209347, 91144, 44546, 178291, 32564, 175201, 178968, 19280, 170046, 86041,
    5249, 125558, 79765, 216868, 48939, 5464, 216089]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [13544, 22431, 136485, 76515, 154941, 46407, 33850, 134856, 25859, 145728, 39044, 964, 46674,
    31851, 136064, 141652, 1134, 30125, 81221, 14385, 34161, 56983, 95687, 35800, 38746, 981,
    72205, 6343, 120850, 167923, 1732, 1775, 96816, 15790, 126039, 162611, 27198, 14898, 128185,
    183512, 82127, 146265, 116230, 208566, 11174, 44111, 209576, 188190, 53957, 81068]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [31, 13544, 13523, 31244, 22431, 136485, 111228, 76515, 13747, 129905, 51020, 25859, 145728,
    134856, 33289, 38978, 23635, 52507, 136064, 141652, 30125, 81221, 6343, 69359, 34572, 964,
    1134, 77875, 6211, 149429, 14385, 34161, 63317, 62062, 27198, 148070, 183512, 60148, 146265,
    207448, 178579, 187601, 11174, 53957, 81068, 160737, 133448, 12111]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [31, 13523, 22431, 49191, 158132, 76515, 111228, 22574, 13747, 121239, 154941, 1300, 141665,
    187375, 129905, 129881, 134856, 35021, 38978, 97488, 55730, 141652, 5813, 39044, 60685, 82025,
    35802, 136041, 34324, 33598, 54052, 1049, 6211, 39212, 23635, 6343, 80517, 6806, 195449,
    130014, 27198, 148070, 105538, 136842, 15480, 110794, 87498, 207448, 178579, 146350, 197768,
    130452, 220872, 176760, 11174, 188717, 212741, 53957, 138884]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [31, 13523, 49191, 158132, 141665, 154941, 1300, 101411, 129907, 97488, 55730, 35021, 38978,
    6365, 39372, 136064, 5813, 39044, 1049, 60544, 97379, 14385, 35802, 164756, 8664, 69359,
    14491, 34324, 53088, 33598, 54052, 59637, 72205, 39212, 23635, 101296, 15062, 167923, 40103,
    95687, 1732, 195449, 180196, 121351, 130014, 96562, 120991, 186750, 73912, 57428, 154704,
    146265, 218046, 205685, 151148, 130452, 43803, 104227, 212741, 53957, 189278, 37916, 84245]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [5509, 50301, 30705, 5547, 5648, 145728, 38746, 17280, 13707, 13794, 76529, 136064, 25449, 267,
    49257, 32513, 5751, 23739, 13930, 17453, 135027, 31655, 31586, 5883, 964, 249, 1300, 50896,
    21977, 67769, 80238, 33850, 23935, 70826, 17592, 1176, 134266, 61881, 19909, 55787, 996,
    13952, 150076, 177194, 91274, 72157, 53088, 59673, 148997, 34773, 206486, 79163, 171078,
    90907, 666, 29878, 806, 61302, 130805, 62984, 59637, 60544, 68676, 101296, 92192, 121839,
    97680, 901, 24345, 66087, 148435, 119476, 111566, 174074, 7029, 51316, 164756, 981, 72205,
    6934, 70853, 190513, 40395, 187418, 47301, 161514, 95687, 76925, 79324, 55562, 90972, 80800,
    8764, 34378, 14128, 29932, 14974, 92483, 1604, 60607, 39929, 128323, 165205, 95512, 8999,
    15062, 167923, 40103, 22709, 191303, 1732, 91526, 76937, 1825, 175748, 150524, 158211, 8023,
    85175, 188305, 153309, 82449, 171179, 137379, 14898, 73851, 153312, 153234, 115840, 137583,
    22020, 50429, 101995, 86611, 97926, 41016, 111955, 86812, 72868, 137457, 85220, 15744, 109216,
    162074, 95733, 27389, 119850, 23832, 20814, 69219, 131731, 85142, 94868, 96562, 23075, 41225,
    63576, 140829, 71408, 41326, 120991, 47954, 192416, 69046, 155655, 73508, 8805, 51242, 81534,
    18331, 73912, 176094, 24055, 21686, 24069, 109348, 69428, 110888, 135601, 174619, 212397,
    146350, 151148, 128580, 93344, 204362, 83015, 134903, 146414, 27903, 146421, 216984, 205267,
    10335, 193646, 60976, 127540, 97175, 199830, 160305, 99833, 190139, 202163, 83553, 117139,
    199318, 91178, 11515, 89041, 115119, 115381, 107432, 122181, 80999, 111013, 177853, 178968,
    44660, 133380, 193815, 170046, 53957, 12051, 28971, 118569, 44778, 196587, 24951, 44793,
    44817, 84152, 216286, 12235, 177914, 90748, 179095, 18599, 84245, 125602, 5464]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [134831, 25144, 121758, 25549, 130766, 49638, 77906, 134220, 150026, 39633, 103678, 25521,
    25694, 55689, 19538, 6971, 55669, 19520, 46205, 46407, 25859, 34161, 193423, 55746, 81192,
    96546, 18895, 39408, 63005, 700, 14402, 59593, 30096, 127396, 31616, 17607, 197131, 143702,
    71946, 97589, 55440, 22439, 150060, 136004, 79175, 30895, 207636, 39270, 149526, 56983,
    119662, 96816, 114122, 98315, 131292, 18284, 101660, 111413, 86510, 164821, 124716, 206241,
    181349, 73132, 76800, 2447, 1775, 90943, 1535, 7402, 72409, 40208, 86161, 105649, 78368,
    126001, 51392, 187140, 68051, 162141, 64085, 125099, 150844, 66494, 93148, 128185, 111868,
    159907, 198828, 122326, 146471, 138115, 156563, 21310, 50721, 11882, 83974, 120520, 208157,
    180179, 147342]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [134831, 32473, 17172, 25144, 97281, 22084, 31565, 21910, 25176, 286, 55669, 33858, 52493,
    108878, 55688, 130766, 81221, 150060, 49705, 50991, 101313, 19538, 46407, 127396, 6496, 81774,
    77906, 25859, 165804, 63005, 49724, 67680, 34161, 193423, 197131, 143702, 134172, 55715,
    46205, 150024, 97589, 61211, 145762, 86510, 14402, 56983, 51598, 26559, 129553, 72409, 66448,
    137213, 101638, 101660, 46443, 39103, 55442, 17399, 14945, 30895, 207644, 124716, 91641,
    206241, 181349, 76800, 98012, 34856, 1775, 40990, 1535, 40208, 96816, 90949, 105649, 195833,
    64085, 72968, 150844, 66494, 98780, 32192, 98315, 103328, 93148, 128185, 130286, 82720, 99180,
    146265, 122326, 68214, 132322, 146471, 192014, 132840, 188143, 11174, 151782, 11236, 214346,
    86041, 5249, 125558]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [31, 13523, 49191, 49175, 46013, 32473, 25144, 158132, 22084, 21910, 154941, 31565, 141665,
    134220, 134776, 49638, 84960, 25521, 81774, 52493, 286, 50991, 33598, 108878, 50542, 134172,
    55746, 150060, 18895, 14002, 6496, 97487, 1535, 5813, 39044, 127396, 14385, 195449, 137213,
    79502, 150089, 30096, 34324, 61211, 129907, 145762, 207644, 33583, 15592, 7282, 129922,
    129553, 180196, 121351, 130014, 64085, 8664, 186010, 98780, 134961, 30080, 128184, 101660,
    60116, 146265, 196719, 146471, 116587, 163821, 134648, 219069, 151868, 219902, 32564, 212741,
    5249, 170274, 48939]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [55, 23509, 49191, 46013, 25144, 158132, 25176, 31565, 134776, 25549, 134220, 21910, 49638,
    84960, 46129, 25521, 22732, 150026, 55746, 70711, 55715, 13862, 34324, 129907, 108878, 39408,
    101271, 149526, 57434, 19520, 46195, 30096, 97589, 55440, 61211, 145762, 207644, 18895,
    127396, 33583, 6212, 97405, 86510, 7282, 87395, 1535, 24423, 180196, 187140, 137213, 166703,
    370, 96546, 35021, 136565, 51088, 94687, 124716, 70930, 91641, 54722, 1775, 195449, 20204,
    41077, 91752, 64085, 125099, 8664, 104002, 79502, 30080, 118200, 87740, 93148, 128184, 111868,
    15487, 104725, 26977, 159907, 198828, 195957, 219689, 43002, 138115, 172292, 219069, 151868,
    212741, 45051, 170274]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [31, 13523, 49202, 161534, 49191, 30705, 158132, 21910, 19520, 110453, 134172, 22084, 13815,
    31517, 134776, 135015, 31544, 96617, 25449, 141665, 19515, 249, 50896, 76529, 154941, 31586,
    29708, 33583, 51088, 159055, 127898, 103730, 54594, 25703, 129907, 207644, 18895, 49377,
    108878, 25767, 101271, 79163, 60667, 39372, 150139, 666, 29878, 131134, 39522, 87246, 996,
    846, 61211, 22642, 49361, 59637, 161104, 134266, 6365, 72157, 34572, 31719, 34670, 23935,
    33598, 1139, 140060, 87225, 137081, 5813, 29888, 101310, 25829, 162876, 97488, 32805, 34324,
    5883, 148997, 34773, 59631, 38978, 1049, 5944, 148435, 60544, 39212, 67680, 193249, 1300,
    14491, 53088, 31929, 806, 24345, 35021, 6003, 22020, 97680, 40395, 105819, 15062, 22709, 7282,
    126139, 92439, 26321, 103942, 195449, 47815, 22472, 2854, 80800, 141270, 47954, 87424, 87326,
    174074, 47301, 95512, 14625, 40103, 129922, 53115, 167936, 154672, 189724, 193393, 86204,
    119735, 96691, 155596, 49580, 35802, 120032, 155044, 15644, 62000, 162260, 154285, 18193,
    71845, 36112, 26796, 78463, 8664, 85063, 196816, 135597, 190693, 63688, 80830, 105538, 85175,
    92941, 79502, 137328, 158057, 137379, 64290, 166671, 40902, 36270, 104743, 69099, 26977,
    73615, 104040, 67769, 14974, 1604, 49520, 91641, 126938, 143639, 105616, 111733, 7700, 72468,
    124231, 202468, 30922, 31764, 32909, 56675, 20217, 20611, 191284, 63227, 47014, 201364, 15677,
    72686, 32659, 102234, 137312, 98749, 8023, 140829, 106007, 51445, 77441, 8764, 24706, 171179,
    24041, 120142, 118793, 153312, 60098, 139435, 136842, 8906, 22186, 62183, 73910, 77519, 68173,
    98965, 61268, 130144, 153266, 166534, 167715, 68760, 7780, 18986, 148006, 23940, 68844, 63348,
    35253, 119905, 42147, 104002, 56523, 64247, 90236, 134808, 27302, 18331, 86255, 158095, 53641,
    35695, 36328, 88022, 55130, 42636, 69850, 52000, 123126, 213479, 53775, 128212, 214192,
    116313, 10114, 106334, 204874, 159119, 222124, 206311, 42813, 64765, 198925, 99395, 204362,
    158614, 207665, 10190, 71308, 199202, 217118, 70108, 53831, 10335, 151315, 93503, 68255,
    57913, 145535, 116587, 121042, 207873, 90310, 182192, 198296, 176246, 185199, 192017, 93719,
    209800, 215845, 135444, 132719, 129709, 192330, 116866, 43803, 213959, 104884, 58181, 169702,
    167194, 192681, 50066, 134648, 168115, 16403, 146938, 219069, 175125, 99955, 4698, 151868,
    117139, 77632, 112864, 112882, 209312, 88928, 11434, 160443, 115067, 154991, 194684, 197754,
    166255, 104287, 5084, 121945, 121667, 12008, 143108, 212741, 94409, 218860, 81403, 136342,
    133380, 171391, 53957, 86041, 24916, 184268, 220069, 148891, 94434, 79765, 117445, 94462,
    221443, 180118, 191129, 117464, 201337, 188748, 206629, 177929, 12315, 5380, 104393, 199436,
    5464, 216089, 188796, 120675, 203429, 182834, 199490, 100884, 29364, 221334, 12935, 188253,
    52782, 65582, 65584, 147661, 191671, 139119]
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -2, -1) (1, 0, 1) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [23509, 25160, 5547, 46013, 52468, 32513, 5648, 33944, 135027, 25521, 17280, 31565, 29826,
    78896, 81774, 84960, 55787, 103676, 49638, 13762, 50815, 6860, 97405, 17572, 61881, 140700,
    76615, 96762, 110764, 55746, 26079, 127396, 25802, 32652, 171078, 61009, 54529, 19909, 38897,
    50425, 22732, 103709, 6607, 24231, 26055, 14128, 50926, 5921, 191963, 140714, 1176, 97561,
    52837, 49485, 34477, 70728, 39796, 21705, 40070, 97214, 127805, 2464, 51316, 23075, 34584,
    72205, 150066, 1660, 39929, 92553, 59738, 15592, 201376, 50572, 55562, 180196, 25314, 73172,
    63576, 26772, 20385, 97036, 120991, 68089, 41975, 118200, 8848, 41546, 183496, 191973, 93042,
    29859, 59673, 147787, 60586, 101685, 26121, 86611, 97926, 191303, 153783, 92371, 95685, 62121,
    54754, 91526, 40597, 98221, 177219, 171989, 70888, 93084, 61522, 63561, 71408, 86768, 31128,
    137213, 47551, 20893, 8742, 73022, 41470, 30080, 171190, 9388, 73860, 69365, 98455, 32546,
    51242, 90841, 81534, 68140, 115318, 188941, 145077, 40922, 169090, 41614, 8211, 168944,
    130433, 218046, 218833, 212397, 198828, 151148, 220165, 210953, 172154, 18407, 16073, 217855,
    205267, 192546, 189050, 116930, 4553, 215863, 217739, 197776, 163821, 118389, 148410, 177700,
    48581, 191594, 213360, 4801, 172681, 92044, 11931, 136307, 77664, 149059, 180079, 194825,
    191206, 84094, 218930, 175933, 185668, 89394, 114501, 179095, 84245, 215923, 67380, 141052,
    220967, 205438, 194132, 70480, 200651]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [8, 18712, 25144, 50301, 55, 92129, 5666, 25549, 134220, 13794, 6212, 267, 19435, 25991, 136565,
    135956, 50830, 817, 134348, 96546, 113796, 121839, 97635, 55440, 1033, 135070, 97379, 500,
    114039, 101764, 111868, 166703, 15951, 104725, 57434, 61302, 81813, 46528, 981, 97589, 22439,
    6824, 29932, 66087, 46741, 95247, 124702, 87307, 70930, 92811, 54722, 114834, 1732, 196646,
    97222, 66428, 158211, 98315, 131292, 115713, 49897, 61795, 41490, 97811, 15487, 155866, 62450,
    106263, 159907, 158224, 219689, 196471, 138083, 211151, 21192, 164083, 12235, 89540]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [32473, 49175, 18712, 31496, 50301, 49299, 52493, 46223, 50830, 267, 121239, 97487, 76461,
    97635, 46770, 19670, 135956, 13794, 60685, 159351, 134348, 68676, 6496, 112128, 46157, 134182,
    817, 1033, 66087, 97379, 500, 114047, 51598, 121839, 66418, 161193, 134961, 32227, 57428,
    55429, 17453, 31337, 61302, 47162, 46528, 39044, 6824, 54052, 54067, 95247, 50991, 92811,
    2421, 1732, 207598, 1535, 24442, 72747, 40003, 94868, 130014, 179543, 98780, 41431, 82561,
    41490, 97811, 71082, 24840, 215283, 196471, 196719, 138083, 60262, 163468, 211151, 21192,
    199830, 197736, 157863, 218675, 32564, 164083, 58773, 89540, 33553, 179259, 68446, 108447]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat := [5497]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [5497]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [25160, 32473, 49175, 31496, 46013, 94615, 55429, 5648, 49299, 17280, 78896, 46223, 33944,
    55787, 81774, 76461, 31565, 52493, 13794, 13762, 50830, 13778, 121239, 17367, 159351, 129881,
    127885, 110764, 148472, 46770, 39466, 52924, 50926, 54067, 60685, 127396, 24231, 19670, 97487,
    137011, 14002, 52544, 119494, 23635, 6343, 76615, 6128, 39796, 6607, 50991, 49724, 14128,
    21981, 14945, 103709, 47162, 39044, 150060, 54052, 191963, 54372, 112128, 127805, 126965,
    164847, 51316, 169067, 179543, 32190, 31337, 81638, 1176, 18825, 25600, 39130, 1077, 6824,
    52837, 134348, 1033, 62936, 39078, 96872, 82025, 39929, 191303, 51598, 98020, 207598, 42107,
    1785, 26221, 175748, 18992, 34984, 40003, 130014, 161193, 26772, 51788, 186721, 136041, 8674,
    86768, 20385, 134965, 137213, 137231, 47551, 41431, 51884, 97811, 153234, 90841, 68140, 32227,
    57428, 71082, 68703, 147787, 56342, 2354, 86611, 97926, 155572, 2421, 165154, 7727, 122667,
    119805, 180196, 149978, 72747, 14769, 135316, 72795, 98221, 139318, 177219, 171989, 121351,
    63977, 173580, 94868, 61532, 87580, 71408, 102291, 118187, 68089, 163162, 20893, 73022, 91380,
    82561, 26906, 9388, 183790, 154704, 15973, 8215, 87498, 24840, 175813, 136222, 132174, 187653,
    196719, 187676, 197768, 222389, 211768, 205704, 60262, 88329, 163468, 151293, 181034, 142353,
    136715, 206663, 220872, 211721, 4553, 197736, 215863, 217739, 197776, 157863, 88893, 212012,
    191594, 144271, 112941, 219902, 32564, 11931, 180079, 81046, 194825, 191206, 187022, 58773,
    5177, 135943, 206817, 5249, 136796, 170101, 222094, 216868, 89540, 208369, 143461, 211558,
    141052, 192940, 33553, 220967, 181558, 111157, 70480, 129411, 68446, 108447]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [18712, 50301, 135027, 52468, 46157, 95262, 97635, 49638, 31084, 14446, 25521, 38897, 24520,
    46741, 817, 54529, 97379, 6860, 32652, 6496, 50542, 135956, 134182, 17453, 46528, 30096,
    62944, 39265, 97405, 55861, 31814, 68676, 40070, 59738, 72709, 80349, 98780, 120991, 64173,
    46302, 39116, 97561, 59673, 22040, 95247, 145762, 114047, 92811, 95687, 62128, 7029, 50572,
    24442, 141538, 66418, 63576, 109124, 30080, 41490, 81534, 110794, 218046, 151148, 16019,
    137983, 196471, 138083, 146471, 184488, 130452, 163487, 192546, 218675, 123525, 48581, 164083,
    96507, 205345, 133516, 84245, 171447, 206597]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [8, 22431, 18688, 50301, 76515, 17172, 18712, 46157, 13747, 95262, 267, 97635, 31084, 286,
    22574, 46741, 72039, 55730, 50542, 17453, 39116, 6211, 6496, 59742, 98083, 80349, 33688,
    46302, 34445, 50370, 1250, 62944, 49705, 145762, 31814, 85767, 179469, 98012, 34894, 66418,
    66448, 36214, 157537, 165451, 131579, 41490, 15480, 110794, 207448, 88194, 196471, 3710,
    184488, 163487, 116440, 50080, 218675, 48581, 178929, 164083]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [5497]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [5497]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [5497]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 20 m54 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [5497]
private theorem eq55 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, -4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [52468, 30705, 5547, 17141, 46013, 55, 158132, 25160, 23509, 5648, 13695, 50815, 61009, 92129,
    110455, 38738, 134172, 141056, 13862, 72190, 31586, 81171, 46129, 370, 71970, 84960, 29824,
    19487, 267, 32513, 50896, 13914, 32805, 39103, 31727, 35021, 59675, 70728, 67769, 1176, 55440,
    34477, 25913, 81813, 34670, 96546, 76737, 31905, 5921, 30096, 49485, 38897, 72205, 150066,
    15519, 1300, 66087, 34769, 92192, 39372, 14938, 97589, 136565, 61881, 6003, 25767, 79163,
    96762, 134264, 22326, 25703, 135070, 24210, 166428, 26079, 22732, 14183, 6860, 119510, 97405,
    25802, 56124, 101318, 61375, 6900, 31616, 50391, 140700, 94666, 108961, 171078, 101411, 97459,
    140714, 50425, 39327, 103709, 6434, 6298, 6319, 155432, 124702, 19771, 68654, 101296, 19962,
    136444, 97427, 115290, 92662, 124716, 70930, 1660, 7543, 21730, 86611, 46822, 101732, 7775,
    166575, 73152, 111692, 15583, 178459, 80750, 168919, 149886, 92439, 201376, 190608, 91627,
    55562, 155044, 137277, 97222, 68760, 56675, 137585, 63389, 78368, 41077, 35408, 91368, 66392,
    73315, 98455, 26977, 174914, 57295, 77519, 78470, 92225, 21705, 204208, 129922, 95687, 162962,
    25283, 7335, 162494, 97748, 49580, 196646, 101764, 103849, 63348, 171725, 112188, 79410,
    153807, 144849, 56765, 91752, 2533, 9139, 187429, 162260, 53564, 31128, 63688, 120991, 131538,
    49897, 73508, 102340, 69361, 155697, 81530, 188941, 183496, 145073, 40922, 41614, 98967,
    91641, 72394, 87099, 22472, 15667, 162797, 9507, 82383, 92836, 63459, 162074, 127728, 20318,
    114190, 82281, 150764, 69227, 131731, 112287, 26724, 162278, 154303, 30223, 66428, 87580,
    8664, 30280, 96370, 101629, 59816, 8823, 118200, 137379, 149609, 24768, 40882, 64331, 115318,
    104725, 50625, 87553, 63561, 41260, 20353, 68995, 64145, 56503, 24065, 9651, 169116, 202292,
    53683, 145474, 126246, 123076, 71869, 168872, 145158, 42400, 112371, 106193, 96480, 71118,
    174459, 213839, 218038, 198171, 106263, 159907, 158224, 198828, 69874, 128212, 210953, 172154,
    91829, 106334, 219689, 197763, 134903, 102669, 217349, 181242, 99490, 204544, 16073, 165862,
    217830, 122369, 171544, 205148, 138097, 114920, 103569, 123236, 10305, 106560, 216984, 33340,
    119327, 169472, 22532, 99722, 3892, 3917, 204806, 149468, 222404, 62253, 138293, 74047,
    151528, 83277, 93638, 146647, 160021, 194578, 128312, 194628, 4553, 74423, 190966, 107112,
    169702, 169737, 148410, 167237, 175125, 123571, 117139, 125699, 199318, 172681, 4878, 37230,
    217554, 115381, 213584, 122422, 197894, 58474, 113038, 122181, 197503, 146991, 147006, 222063,
    222171, 163971, 92044, 182434, 194847, 218930, 123859, 217258, 182490, 212572, 152382, 171641,
    139747, 19299, 12315, 94526, 86464, 86670, 48901, 218183, 208936, 16731, 144816, 129283,
    219914, 220672, 123943, 38138, 164278, 156902, 204703, 193881, 177999, 203619, 179125, 191616,
    84489, 133818, 121137, 65265, 113554, 189463, 68423, 185822, 157151, 154166, 29364, 218798,
    205438, 54160, 195107, 104491, 174365, 13142, 103618, 16903, 214166, 100962, 201878, 149417,
    205515, 120771, 84884, 105149, 196451, 168334, 171849, 108811, 204799, 65866]
private theorem eq56 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -2, 1) (1, 0, 1) c56 =
  m56 := by decide +kernel
private noncomputable def c57 : List Nat :=
  [54008, 31496, 46046, 21529, 55696, 49638, 46224, 25549, 50895, 134220, 46222, 101330, 25449,
    22575, 187357, 13654, 31522, 49257, 33814, 33942, 121758, 19439, 80199, 25521, 29922, 981,
    29810, 94687, 6628, 1193, 61211, 186157, 155334, 61302, 34382, 33596, 166482, 141687, 31291,
    6607, 19672, 31336, 34584, 34602, 54051, 70826, 17592, 127226, 144726, 71985, 67919, 66994,
    95486, 136000, 30895, 103313, 155361, 34084, 24264, 1387, 76732, 5694, 72497, 81718, 111468,
    184685, 54529, 80188, 167909, 149515, 119719, 95512, 126962, 61444, 115525, 15709, 81192,
    127396, 185981, 72248, 125792, 92530, 2394, 49780, 35102, 77212, 136147, 23652, 105379,
    162935, 7879, 85125, 34695, 60544, 125462, 25747, 96777, 92612, 39929, 63290, 1686, 7303,
    87395, 40149, 92396, 131256, 26451, 125976, 72825, 202140, 63856, 32098, 68951, 60067, 27170,
    54774, 91380, 8764, 92946, 139936, 79536, 63787, 2921, 9423, 22380, 24055, 30448, 24345,
    22047, 200365, 149526, 54625, 137125, 96789, 68747, 1422, 35065, 195604, 2447, 26330, 66203,
    67071, 119429, 91678, 155767, 21783, 145039, 174850, 73705, 126025, 119902, 125099, 165434,
    8077, 148976, 95351, 92937, 131849, 71053, 188304, 73792, 60760, 61795, 114265, 32549, 51242,
    136106, 8173, 36581, 22186, 176867, 30446, 111902, 3284, 42065, 169138, 200963, 116017,
    114299, 159776, 22226, 82903, 184926, 158532, 10022, 151148, 211026, 132316, 43002, 138115,
    10262, 169422, 214331, 172292, 16202, 151416, 36675, 208732, 180563, 206374, 114434, 205836,
    185499, 156864, 127639, 211897, 170410, 65235, 199780, 65351, 65361, 183212, 120705, 89867,
    171558, 170483, 113602, 85538, 76341, 70670, 212200, 184430, 207439]
private theorem eq57 : m56 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -4, 3) (1, 0, 1) c57
  = m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [18707, 5528, 32600, 144118, 17099, 81620, 145, 50867, 25144, 23739, 97645, 72231, 19614, 38839,
    817, 40088, 101795, 59569, 134196, 134343, 81660, 87181, 72267, 6658, 110783, 91259, 72763,
    81269, 15154, 103969, 52680, 93084, 8595, 55746, 22439, 17989, 118985, 183057, 40389, 47746,
    59772, 85914, 150389, 9120, 95458, 199810, 71026, 131578, 137400, 187465, 57949, 116640, 4083,
    220048, 90349, 112927, 217674, 173269, 199851, 170681, 108153, 23474]
private theorem eq58 : m57 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -8, 7) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [5528, 114672, 103676, 25144, 147803, 23739, 33850, 97645, 19614, 817, 72231, 54602, 71537,
    113742, 78170, 32652, 55746, 17989, 46741, 175507, 119476, 78856, 6658, 59631, 108857, 91259,
    40088, 34930, 29907, 63891, 93084, 8595, 136064, 806, 22439, 55533, 40395, 59738, 102055,
    91526, 111955, 85914, 72868, 182987, 109216, 9120, 95458, 27134, 26719, 32659, 101930, 111868,
    61558, 8211, 83024, 57949, 159150, 222330, 112927, 217674, 173269, 207348, 196360, 179450,
    212167, 198673, 38666, 212302, 23474]
private theorem eq59 : m57 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -8, 5) (1, 0, 1) c59
  = m59 := by decide +kernel
private theorem sp59 : fastSparse 18 20 m59 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat :=
  [6, 5528, 145, 17099, 19388, 38752, 114672, 103676, 15006, 18777, 70711, 92483, 134343, 1250,
    137019, 59637, 54602, 113742, 33850, 159055, 91526, 183057, 78856, 59631, 40395, 59738, 47404,
    9120, 27134, 93084, 8595, 131534, 197293, 125130, 4083]
private theorem eq60 : m57 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, -8, 5) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [24156, 32600, 18707, 5528, 38752, 17409, 110158, 81620, 103676, 19388, 25144, 50867, 13769,
    130558, 17099, 19614, 78121, 35194, 101795, 154597, 136982, 72231, 111566, 59631, 108857,
    39219, 81269, 103969, 55738, 55746, 101292, 31763, 59772, 85914, 120110, 131534, 8786, 187465,
    43829, 138567, 220048, 90339, 217666, 170681, 23474]
private theorem eq61 : m57 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, -8, 7) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [153150, 55696, 49638, 29708, 55634, 25549, 103676, 22544, 46224, 134776, 134220, 14057, 21950,
    25521, 55746, 19435, 135015, 70711, 49257, 29922, 33850, 981, 29859, 95486, 838, 119476,
    90807, 29878, 39674, 24345, 59637, 51088, 186157, 193249, 55519, 127226, 103313, 6212, 39775,
    96711, 150133, 806, 97561, 196800, 34584, 113742, 87115, 110345, 67915, 61302, 34324, 49361,
    71537, 18895, 127396, 54529, 25747, 118985, 32652, 24231, 17592, 177194, 54602, 129907, 500,
    6607, 167909, 126888, 26451, 77060, 5944, 30895, 122151, 105183, 111566, 78856, 6934, 39571,
    92483, 55533, 102055, 87395, 115525, 76732, 34930, 23652, 98221, 40320, 60544, 103730, 92530,
    68747, 35102, 91526, 119735, 50572, 51316, 72686, 70888, 63874, 66203, 119429, 182987, 82087,
    47954, 82449, 98338, 15487, 8211, 59631, 87307, 40395, 149526, 2394, 59738, 1686, 195604,
    165360, 57031, 175748, 195449, 86161, 120032, 167715, 131256, 125976, 7879, 111955, 144495,
    59930, 72876, 63899, 176114, 135351, 68951, 114197, 137494, 125099, 2171, 8742, 8764, 115713,
    41975, 171190, 118793, 128184, 139936, 79536, 63779, 51242, 8173, 40902, 20041, 174110,
    159578, 22186, 41598, 73912, 35657, 24055, 168944, 161583, 26121, 1387, 92811, 2447, 86204,
    26198, 76925, 41016, 63856, 145039, 36475, 41775, 66351, 154963, 54774, 98726, 32659, 93084,
    42147, 158211, 54940, 125045, 68089, 92941, 141906, 98315, 131292, 61795, 80356, 8779, 171179,
    30080, 9388, 136842, 134808, 30446, 109348, 9675, 197196, 172055, 218833, 151148, 18407,
    198565, 128627, 83015, 212613, 70108, 118826, 168355, 205267, 151399, 159150, 187757, 83334,
    197917, 156412, 221884, 115055, 205836, 100023, 11513, 155137, 210061, 118506, 219933, 78605,
    120474, 121667, 118528, 212741, 188637, 206629, 124492, 196270, 84245, 45006, 188796, 23903,
    173269, 170410, 45349, 147556, 120675, 183212, 191649, 52782, 161019, 194132, 191671, 185893,
    170483, 167674, 198673, 76341, 181303, 195167, 120799, 90007, 185958]
private theorem eq62 : m56 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -4, 1) (1, 0, 1) c62
  = m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [8, 54008, 46046, 50301, 25144, 31496, 50895, 22575, 25449, 97645, 94687, 13654, 6658, 46184,
    29888, 185981, 392, 33814, 52486, 54051, 136004, 111468, 155361, 125462, 72231, 119719, 33942,
    71985, 34382, 14128, 70826, 81718, 184685, 80188, 14080, 149515, 20517, 7303, 189724, 126962,
    817, 22439, 891, 66994, 72497, 46741, 148341, 200365, 14974, 125792, 96777, 39929, 114039,
    96789, 40149, 26314, 24549, 26330, 161731, 202140, 91678, 137606, 40723, 3075, 126025, 85125,
    137517, 8077, 95351, 101930, 114265, 32549, 136106, 169090, 169146, 200963, 43002, 138115,
    172292, 204882, 57949, 222330, 132906, 112927, 154991]
private theorem eq63 : m62 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -8, 3) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [8, 31, 13523, 25144, 50301, 96617, 49191, 5666, 17280, 666, 25449, 700, 33944, 121758, 5883,
    33596, 31600, 108878, 76529, 5813, 22439, 23935, 70826, 26055, 20517, 161731, 34378, 97645,
    14128, 50926, 29888, 26002, 14974, 125792, 1604, 128410, 39929, 114039, 97926, 189724, 111868,
    77143, 249, 97680, 22642, 148435, 184684, 200365, 392, 76615, 26314, 121839, 61522, 104002,
    114235, 101930, 15951, 169090, 111902, 53641, 162083, 158614, 189972, 10190, 43002, 138083,
    199227, 138115, 204882, 132906, 142712, 50066, 202865, 219069, 112927, 154991, 177853, 89394,
    114501]
private theorem eq64 : m62 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -8, 1) (1, 0, 1) c64
  = m64 := by decide +kernel
private theorem sp64 : fastSparse 18 20 m64 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat :=
  [6, 31, 46046, 13523, 38720, 50301, 18753, 31565, 49191, 13778, 21910, 17280, 25449, 162876,
    17099, 34025, 55429, 18777, 103375, 5883, 108878, 19520, 33944, 76529, 14120, 5813, 6053,
    161731, 69099, 14128, 66069, 29888, 23935, 38978, 61211, 72497, 111468, 92773, 1355, 39929,
    97926, 189724, 97835, 136000, 200365, 159055, 34005, 1604, 92612, 174074, 7303, 121831, 61522,
    66443, 26772, 98749, 15293, 73022, 96094, 24041, 139983, 169090, 155866, 153386, 162083,
    158460, 43807, 142712, 50066, 4801, 154991, 45035, 187320]
private theorem eq65 : m62 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, -8, 1) (1, 0, 1) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 18 20 m65 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [6, 46046, 32478, 21529, 31544, 38752, 17099, 50895, 145, 13654, 22575, 18777, 13778, 80199,
    103375, 108878, 94687, 38978, 166482, 159055, 125462, 19672, 71985, 137019, 33596, 61211,
    54051, 72497, 39544, 111468, 200365, 80188, 78914, 14233, 134343, 66994, 136004, 90028, 34025,
    162876, 119719, 21724, 7303, 126962, 121839, 23739, 1230, 34378, 14120, 22642, 95265, 184685,
    514, 96777, 92773, 54625, 101513, 178432, 125905, 56228, 105321, 215537, 20577, 67071, 91678,
    126025, 85125, 26742, 137517, 98749, 8077, 95351, 96094, 114265, 111902, 22380, 153386,
    169146, 200963, 163467, 138115, 158327, 90995, 10679, 172403, 148529, 132906, 142712, 16369,
    112864, 158897, 203587, 158293, 109817, 173740, 187320]
private theorem eq66 : m62 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, -8, 3) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [5497]
private theorem eq67 : m56 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, -4, 1) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [5497]
private theorem eq68 : m56 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, -4, 3) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R06.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,-8,7) (1,0,1) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,-8,5) (1,0,1) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,-8,5) (1,0,1) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,-8,7) (1,0,1) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,-4,3) (1,0,1) R06.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,-8,3) (1,0,1) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,-8,1) (1,0,1) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,-8,1) (1,0,1) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,-8,3) (1,0,1) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,-4,1) (1,0,1) R06.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,-8,3) (1,0,1) R06.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,-8,1) (1,0,1) R06.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-8,1) (1,0,1) R06.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-8,3) (1,0,1) R06.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-4,1) (1,0,1) R06.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,-8,7) (1,0,1) R06.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,-8,5) (1,0,1) R06.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-8,5) (1,0,1) R06.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-8,7) (1,0,1) R06.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-4,3) (1,0,1) R06.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-2,1) (1,0,1) R06.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,-8,-1) (1,0,1) R06.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,-8,-3) (1,0,1) R06.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,-8,-3) (1,0,1) R06.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,-8,-1) (1,0,1) R06.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,-4,-1) (1,0,1) R06.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,-8,-5) (1,0,1) R06.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,-8,-7) (1,0,1) R06.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,-8,-7) (1,0,1) R06.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,-8,-5) (1,0,1) R06.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,-4,-3) (1,0,1) R06.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,-8,-5) (1,0,1) R06.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,-8,-7) (1,0,1) R06.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-8,-7) (1,0,1) R06.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-8,-5) (1,0,1) R06.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-4,-3) (1,0,1) R06.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,-8,-1) (1,0,1) R06.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,-8,-3) (1,0,1) R06.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-8,-3) (1,0,1) R06.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-8,-1) (1,0,1) R06.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-4,-1) (1,0,1) R06.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-2,-1) (1,0,1) R06.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-8,-1) (1,0,1) R06.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-8,-3) (1,0,1) R06.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,-8,-3) (1,0,1) R06.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,-8,-1) (1,0,1) R06.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-4,-1) (1,0,1) R06.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-8,-5) (1,0,1) R06.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-8,-7) (1,0,1) R06.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,-8,-7) (1,0,1) R06.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,-8,-5) (1,0,1) R06.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-4,-3) (1,0,1) R06.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,-4,-3) (1,0,1) R06.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,-4,-1) (1,0,1) R06.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq55
    sp55
private theorem done43 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-2,-1) (1,0,1) R06.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-8,7) (1,0,1) R06.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq58
    sp58
private theorem done59 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-8,5) (1,0,1) R06.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq59
    sp59
private theorem done60 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,-8,5) (1,0,1) R06.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,-8,7) (1,0,1) R06.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq61
    sp61
private theorem done57 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-4,3) (1,0,1) R06.union m56 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-8,3) (1,0,1) R06.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq63
    sp63
private theorem done64 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-8,1) (1,0,1) R06.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq64
    sp64
private theorem done65 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,-8,1) (1,0,1) R06.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,-8,3) (1,0,1) R06.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq66
    sp66
private theorem done62 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-4,1) (1,0,1) R06.union m56 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,-4,1) (1,0,1) R06.union m56 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,-4,3) (1,0,1) R06.union m56 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq68
    sp68
private theorem done56 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-2,1) (1,0,1) R06.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 17 19 dirs17 dirs19 (3,0,1) (0,-1,0) (1,0,1) R06.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 17 19 dirs17 dirs19 (3,0,1) (0,-1,0) (1,0,1) R06.union 0 :=
  done0

end Sun273568.Quad.Geo1.R06.NegY
