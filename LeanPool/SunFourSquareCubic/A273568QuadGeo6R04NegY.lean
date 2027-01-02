/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R04Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R04.NegY
/-- Packed bitset 0 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask0 : Nat := sunMask% [
  "ffafa9ff8120fffffffff4f4ff89a8ff4464ff0020ff1f31ffc5e4ff00a8g26/8f22g14/44ffff0831ffff",
  "ffff9f99ffffff7ff55dfff5f9ffffff7f555d3f191d3f3f197ffddf3f1119g24/3f111b3f3319ffffffff",
  "55ffbf9999ffffffefffaf6ff76e2ff3222ff633fffaaa6ff6666ff2233fff332ff3a7bffaaag24/3ff222",
  "2ff23affffff6ff7f72ffa63ffffffff4f11ff2f1cffff30ffff32ffcf98ff4f54ff1f90ff5f55ffdf95ff",
  "2fbag26/4f13ff0f10g14/0ff1ffffffef8f9fffffff6fff463fff02af8f8a6f4ffebfdf9b3f1f1f2fdf86",
  "3f0f4ag24/bf8f8a2f0f2g13/2f0f23ffffffff2f232f3322aff32b2ff62fafabaa6f76662f222fffbfbb2",
  "fe7a63f222g25/3f22f26f666fffffff6f66f72f2a23ffffff7f5f577f5f57ffff777fff57ffdfff7f5f57",
  "7f5f577f5f57ffffff7f5f5g27/5f5f7fdf5fffffffffdfff7fff57ffffff6fff012ff1002ff1802ff440e",
  "ffcfc7ff555ffffff3ffff13ff1953ff00g25/3ff44f2ff4f0fffffffff5f7fff801g250/03fff102ffff8",
  "ffff4fafffeaafff446fff82fffff13fff186fff04ag27/002fff002fffffffff4fffff81bffffff6f0f0f",
  "6f6766ffff882ff604ffffff7f55552f0100ff5ff52fc18cbf8888g24/3f00f26f4544ffffff6f44ff2f09",
  "01ffffff6fff012f01602ff1103fff11ef88886f4f442f02007f5f55ffffff7f0408g24/3f0ff22f020fff",
  "ffff6f66f73f0901ffffff6f2ff56f33f42ff1f43ff4f4afa8fc6f64ff2f30f4ffffff2ffff47fb1fdg26/",
  "21f66f28f4ffffff6f66f73f39ffffffff7f9f1f7f8100ffffff7ff722ff8c887fc4647f80047fbf3bffff",
  "ff7fb2aag24/7fc4467f8400ffffff7ff6f7g12/ef6ff7efcffcfffff46ffff4efcffe6f4ff56f4ff47f5f",
  "f56fcff57f4ffcg24/7f6ff66f4ff4g12/6f4ff5ffffff6fcf4faf0141aff3672ff44faf88f96f4445ffff",
  "ff3f9f51ffffff3f1059g30/2f8041ffffff7f4cf76f0961ffffffef0f256f456f2ff324eff464af88ae6f",
  "64e42f10347f5f752fc1a43f003cg24/7f10a62f0034ffffff6ff4f52f1f25ffffff6f6f6f6f456f6ff54f",
  "6ff54fefcdcf6f4dcf6f454f7f7f5f6fc5cf7f67cg25/7fc74f6f4f6fffffff7f4dff6f4d4g11/09aff102",
  "aff102efff00ffffffeff4c4aff020ffffffaff184fff00g25/bff0f2aff000ffffffeff6f5aff841fffff",
  "fff0f01ff8b88fff108fff402ff8899ff4544ffffffff5f11ffd195ff0008g26/0002ff0f00g14/0811fff",
  "fffff8f93ff0514fff511fff511ffccdfff4454ffffffffdf19fff5d4ff4418g26/1513ff0550ffffffff4",
  "4f5ff1d11g132/efcfcd3ff151ffff63af98f96f4f452f0041ffffff2fc1c57f444dg26/0143ff1141ffff",
  "ffef44f7aff8c9g128/0f892ff188fff188aff49fbf99996ff4ccff02a83f5f99fff3bf3f808g25/7f55df",
  "2f0088ffffff6f44fd2f0899ffffff6f4fa9fff1806fff802ff581af8a887f44fcfff0823f1f91ffc5c43f",
  "00fag24/3f02822f8080ffffff6f4ff53f1991ffffffef0f012fff842fff802fff00afff88efcfec3f4f00",
  "3f1f112fcf843f2f2eg24/3f1f066f4f44ffffff6f6fff2f0f09g126/ef1f412f2140fff1426ff442efccc",
  "c6fe6666f6444bf9fd9ffffff7f446cg30/2f0040fffffffff4f52f0841ffffff"]

/-- Packed bitset 1 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask1 : Nat := sunMask% [
  "ffafa9ff0120fffffffff4f4ff89a8ff4464ff0020ff1f31ffc5e4ff0028g26/0f22g14/44ffff0831ffff",
  "ffff9f99ffffff7ff55dfff5f9ffffff7f555d3f111d3f3f197ff5df3f1119g24/3f111b3f3319ffffffff",
  "55ffbf9999ffffffefffaf6ff7662ff3222ff633fffaaa6ff6662ff2233fff332ff3a7bffaaag24/3ff222",
  "2ff232ffffff6ff7f72ffa63ffffffff0f11ff2f14ffff30ffff32ffcf98ff4f54ff1f10ff5f55ffdf95ff",
  "2f3ag26/4f13ff0f10g14/0ff1ffffffef8f9fffffff6fff463fff02af8f8a6f4ff6bfdf9b3f1f1f2fdf86",
  "3f0f4ag24/bf8f8a2f0f2g13/2f0f23ffffffff2f232f33222ff3232ff62fafabaa6f76662f222fbfbfbb2",
  "fe7a63f222g25/3f22f26f666fffffff6f66f72f2a23ffffff7f5f577f5f57ffff777fff57ffdfff7f5f57",
  "7f5f577f5f57ffffff7f5f5g27/5f5f7f5f5fffffffffdfff7fff57ffffff6fff012ff1002ff1002ff440e",
  "ffcfc7ff555ffffff3ffff13ff1953ff00g25/3ff44f2ff4f0fffffffff5f7fff801g250/03fff102ffff0",
  "ffff4f2fffeaafff446fff02fffff13fff186fff04ag27/002fff002fffffffff4f7fff813ffffff6f0f0f",
  "6f6766ffff882ff604ffffff7f55552f0100ff5ff52fc184bf8888g24/3f00f26f4544ffffff6f44ff2f09",
  "01ffffff6fff012f01602ff1103fff11af88886f4f442f02007f5f55ffffff3f0408g24/3f0ff22f020fff",
  "ffff6f66f73f0901ffffff6f2ff52f33f42ff1f43ff4f4afa8fc6f64ff2f30f4ffffff2ffff43f31fdg26/",
  "21f62f20f4ffffff6f66f73f39ffffffff7f9f1f7f8100ffffff7ff722ff8c887fc4647f80047fbf33ffff",
  "ff7fb22ag24/7fc4467f8400ffffff7ff6f7g12/6f6ff7efcffcfffff46ffff4efcffe6f4ff56f4ff47f5f",
  "f56fcff57f4ffcg24/7f6ff66f4ff4g12/6f4ff5ffffff6f0f4f2f01412ff3672ff44faf88f96f4445ffff",
  "ff3f1f51ffffff3f1059g30/2f0041ffffff7f44f72f0961ffffff6f0f256f456f2ff3246ff464af88ae6f",
  "64642f10347f5f752fc1a43f003cg24/3f10262f0034ffffff6ff4f52f1f25ffffff6f6f6f6f456f6ff54f",
  "6ff54fefcdcf6f454f6f454f7f7f5f6fc5cf7f674g25/7f474f6f4f6fffffff7f45ff6f4d4g11/01aff102",
  "aff102afff00ffffffeff444aff020ffffffaff184fff00g25/bff0f2aff000ffffffeff6f5aff841fffff",
  "fff0f01ff8b88fff100fff402ff8899ff4544ffffffff5f11ffd195ff0008g26/0002ff0f00g14/0811fff",
  "fffff0f13ff0514fff511fff511ffccdfff4454ffffffff5f11fff5d4ff4418g26/1513ff0550ffffffff4",
  "4f5ff1d11g132/efcfcd3ff151ffff63af98f96f4f452f0041ffffff2fc1c57f444dg26/0143ff1141ffff",
  "ff6f44f7aff8c9g128/0f892ff188fff1882ff49fbf99996ff4ccff02a83f5f99fff3bf3f008g25/7f55df",
  "2f0088ffffff6f44fd2f0899ffffff6f0fa1fff1802fff802ff581af8a887f44f4fff0823f1f91ffc5c43f",
  "00fag24/3f02822f0080ffffff6f4ff53f1991ffffff6f0f012fff042fff002fff00afff88efcfec3f4f00",
  "3f1f112fcf843f2f2eg24/3f1f066f4f44ffffff6f6fff2f0f01g126/6f1f412f2140fff1422ff442efccc",
  "c6f66666f6444bf9fd9ffffff7f446cg30/2f0040fffffffff4f52f0841ffffff"]

/-- Packed bitset 2 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask2 : Nat := sunMask% [
  "ffbfbbffbg14/7ffffbbg56/bffbg23/bg126/efffafffffffaff3fbfff73ffffbabg12/bfff73effff7g3",
  "4/bbg15/7f7fffbf3g126/efbfbfffffffeffffebfffbbafbfabg12/bfffffeffffeg30/bfbfbbffffeg17",
  "/bbffffffffbf6fbg11/3fff3fffafag25/7g31/bfffffef6fffffffefefffffffeg491/bg23/bg58/bbff",
  "fff6g16/bg10/bfffeg11/bfffeg25/efeffefffffeg32/efeeg24/efffbbafbffbfffffabfffbfefafebg",
  "29/eg30/bfefafffffffffeffffffffbg18/7ff7ff7ffffeg24/7ffffe7g35/7ffffeffffff7feg19/3g16",
  "/7a2ffffabg16/7bg11/eg34/7g149/efffbffffff3g11/bg19/3g56/eff7ffffe3g12/efffff2ff3f7fff",
  "7f7afeg21/7ff7f77g47/6ff7g18/7g21/efeg63/ef6fffffffffefffffff6g29/abg65/bg21/beg11/aff",
  "fbffbfffffeffffeeffabbbg29/eg26/bfbbffeg18/bbbg29/3g35/eg29/bfffff6g11/7g138/eg15/6g25",
  "/6fefff7g39/6fffffffefefffffffeg131/abaffffbfffffabfffbffffbbbg12/bffffbg56/effffffbbb",
  "ffffffefffefffffff6ffff27ffff7ffffabg17/3ffeff67ffffeg24/bfbfbf3feff2ffffff7fffffffffb",
  "bffffffefffebbfffff6fffff7fff77afffabg12/7fff73ffffff7ffffeg24/bfffbf7fff76ffffffeffff",
  "fffff2bg130/67g11/67ffff7ffeg32/eg47/7g12/"]

/-- Packed bitset 3 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask3 : Nat := sunMask% [
  "g252/eg34/7g59/7fffff7g300/7g47/eg665/eg88/eg41/eg72/7ff7g32/7ffffeg36/7g11/7g272/7g31",
  "/7g59/7fffff7g18/7ff7f7g30/7ff7ff7g322/efffffeg155/eg35/7g192/efffff7g47/eg154/eg114/6",
  "ffff6g35/67ffffeg30/7ffff7ffffff7g262/7g11/7g89/7g12/"]

/-- Packed bitset 4 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask4 : Nat := sunMask% [
  "g240/eg11/eg35/eg191/eg11/eg219/eg629/eg25/efeg69/eg103/eg119/eg37/eg321/eg277/eg89/eg",
  "415/eg53/efeg255/eg11/eg37/eg69/eg11/eg89/efffffffffeg247/"]

/-- Packed bitset 5 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask5 : Nat := sunMask% [
  "g252/eg35/eg203/eg35/eg173/efffffffffeg989/eg349/eg89/eg159/eg89/eg29/eg385/eg323/eg11",
  "9/eg99/eg247/"]

/-- Packed bitset 6 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask6 : Nat := sunMask% [
  "g252/eg34/7eg58/7fffff7g138/eg35/eg839/eg203/7ff7g32/7g41/7g11/7g304/7g59/7fffff7g18/e",
  "g11/eg23/7ffff77g47/eg472/7g11/7g180/7fffff7g317/6ffff7g35/7g36/7ffff7ffffff7g29/eg11/",
  "eg232/7g89/7g12/"]

/-- Packed bitset 7 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask7 : Nat := sunMask% [
  "ffbffbffbg14/eg14/bbbbg15/bbag26/affag14/effffffffbg126/efffffefffffaffbfbbg20/bfbbfff",
  "fbefffffbffbfbg24/bffffbg21/bfbg23/bfffffbg14/bfbbg14/affag26/efffffffbbg26/bfffffffff",
  "eg23/bfffbfbg11/bfag27/bfafbbg22/bbffffffffbfffbg29/bfafbg13/bfag29/ag25/bg609/bfffeff",
  "ffeffffffbg17/afabbbffffffefeffebfebbbg42/effffffffbbbffffffeffffbaffffaaffffabffffbg1",
  "4/afbbg14/effeg26/effafffbbfffffffffeg15/efffffeffffeg11/eg12/eg16/eg32/effeg12/efeg38",
  "/ag14/efffffffbbfffffffffbfbg29/eg158/bffffffbg31/bffffffffbbg46/eg27/bffbg20/bffbg10/",
  "efffbfebg32/bffbg199/efffbbg28/bfag21/bg64/ebg28/efbg22/bbg12/bfffffeg44/effeg28/bbg14",
  "/eg141/eg29/eg11/efefffffeg185/bffbeffffafffffag20/afbbfffffbffffffffag37/bg17/bbfffff",
  "feg11/effffbbffffbg18/bffffbffeffebffbfag24/bfbbbbbffbfbffffffefeg15/efbffbfffffeeg10/",
  "eg14/efbbbfffbfefefffbfafbg25/bfbg15/efefffffffbbg131/bffbffafffffefffffag14/efffbffff",
  "bffffffffeffeg51/bfbffffff"]

/-- Packed bitset 8 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask8 : Nat := sunMask% [
  "ffbffbffbg29/bbbbg44/bffbg23/bg126/eg14/bfbbg20/bfbbffffbeg35/bffffbg23/bg23/bfffffbg7",
  "0/bg27/bfffffffffeg23/bfffffbg41/bfbffbg23/bffffffffbfffbg29/bfag17/eg29/bg25/bg609/bg",
  "15/bg17/bfbbbbffffffefefffffeg63/effffbaffffbfffffbbg19/afbbg14/eg37/bfffffffffeg119/e",
  "g38/bg23/bg200/bffffffbg31/bg56/eg27/bffbg20/bffbg10/efffffeg33/bg357/bg23/bg63/eg32/b",
  "g14/eg141/eg41/efffffffeg188/beffffbfffffbg20/efbbfffffbffffffffeg37/bg17/bbffffffeg11",
  "/effffbg29/bffeg33/bfbfbfbffffbg26/bffbg34/bbg42/bfbg25/bbg246/"]

/-- Packed bitset 9 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask9 : Nat := sunMask% [
  "g86/eg153/efffffeffffffffbfbbg20/bfbg12/bffbfbg24/bffffbg47/bg20/bfbbg14/bffbg34/bg27/",
  "bg33/bfffffbg11/bfag27/bfag39/bg29/bfefbg13/bfeg29/eg753/efffffaffffefffffebg19/afbg15",
  "/eg29/effeffffbfffffffffeg68/eg35/eg14/eg53/efffffffbg201/bg47/bbg46/eg27/bffbg20/bffb",
  "g10/efffbfebg32/bffbg199/eg35/eg206/eg32/bg14/eg141/eg41/efffffffeg188/beffffafffffag2",
  "2/bg53/bg42/bg32/effefffbfbg26/bbbbfffbfbg26/bffbfffffeg28/bbffffbfffffffffbfbg27/bg27",
  "3/"]

/-- Packed bitset 10 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask10 : Nat := sunMask% [
  "g246/eg10/bbg22/bbfffffeg35/bg28/bg23/bfffffbg14/bfbbg90/eg29/bg41/bfbg26/bg42/bfefbg8",
  "10/bfffffbfffffbg14/affbg47/bfffbg10/eg21/eg97/eg53/efffffffbg201/bg95/eg27/bffbg20/bf",
  "fbg10/eg39/bffbg235/bg239/bg14/eg141/eg239/effffbfffffbg20/afbbg52/bg17/bbg18/effffbbf",
  "fffbg18/bfffffffeg33/bfbbbbfffbfbffffffefeg27/eg27/bbbfffbfeg35/bfbg25/bbg134/bffbg26/",
  "efffbg70/bffffff"]

/-- Packed bitset 11 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask11 : Nat := sunMask% [
  "ffffffffbg77/bffbg23/bg138/affbfbbg28/beg35/bg26/bg140/eg29/bg41/bfbfbbg22/bbg852/afff",
  "fbbffffbbg37/eg32/bg14/eg119/eg263/bffffffbg31/bg56/eg27/bffbg34/eg278/bg21/bg184/eg32",
  "/bg14/eg141/eg41/efefffffeg189/effffbfffffbg29/bffffffffeg55/bbg18/effffbg29/bffeg44/b",
  "g36/eg71/bg27/bbg168/bg13/eg56/bffffff"]

/-- Packed bitset 12 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask12 : Nat := sunMask% [
  "ffffffffeg12/effffeg78/efffffeg50/bfbfbg37/bfbbbfbffbbg13/bffbbg13/efffffafffbfafffbg1",
  "9/bfffbfeg35/bg23/ag143/eg29/bfbfffeg35/bfbfbg19/bfffbg25/afffbfag23/eg35/bg17/eg745/e",
  "g18/bffffeg53/bffffffbg10/eeg20/efffffbffbffbffeg10/eeg14/eg37/bbfffffbffffffffefeeffb",
  "g19/ag13/bfffffffffeeg214/affffffbfffffefffffafffffeg10/bg48/bg10/eefffffbg14/efefffff",
  "fbffeffeffbfbg21/efeg36/bbfbffbbfffffffeffeffag137/bg77/bffbg23/bg136/afffffffbfffffbf",
  "ffeeffffeeg12/bg41/bg15/eeg140/efeg15/eg23/efeg195/ag11/afffffbfbg15/bfffbg43/bfffbg13",
  "/bfffbg19/efffffefffbfffaaffffeeg10/bfffffeg35/bbbffffbbfffffffefeg27/afffffafffbfeg17",
  "/bfffbfeg35/bg23/afffbg133/bfbffffffbg10/eeffffeeffffffffbfbg63/bffaffffffff"]

/-- Packed bitset 13 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask13 : Nat := sunMask% [
  "g252/afffffbg29/eg35/bg167/eg29/bfbfffeg35/bfbfbg23/bg29/bfag842/bg76/eg119/eg37/bg232",
  "/bg11/bg16/bg59/eg21/effffffffbffffffffbg25/eg36/bg14/eg143/bg104/bg136/bg95/eg141/eg4",
  "1/efeg195/eg105/bg19/eg31/bfffffeg51/efeg27/eg11/eg59/bg27/bg142/bg26/bfbg75/"]

/-- Packed bitset 14 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask14 : Nat := sunMask% [
  "g26/eg135/bfbg45/bfffbg16/bbg25/bg23/bfffffeg35/bg167/eg29/bfbfffeg35/bfbg51/bfffffag8",
  "42/bg58/bffffffbg10/eg21/eg97/eg263/bffffffbg11/bg16/bg59/effffffbg23/bg34/eg36/bffbff",
  "bg257/bg136/bg17/eg61/bg15/eg141/eg43/eg195/eg39/bg47/bg17/bg19/eg37/eg51/efeg27/effff",
  "fbfffffeg17/bfffbfeg35/bg27/bg133/bfbffffffbg10/eg15/bfbg66/bffffffff"]

/-- Packed bitset 15 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask15 : Nat := sunMask% [
  "g162/bg47/bffbg14/bffbbg25/bg23/bfffffeg59/ag173/bfbfffeg59/bg33/bfag842/bg65/bg10/eg3",
  "0/bg16/eeg94/ag23/eg234/eg98/efeffffffbffeg29/efeg39/bffbg14/ag242/bg161/eg212/efeg41/",
  "eg195/ag11/eg23/bfffbg43/bg17/bfffbg151/eg17/bfffbfeg59/afffbg142/bg10/efffffeefffffff",
  "fbg68/effffffff"]

/-- Packed bitset 16 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask16 : Nat := sunMask% [
  "g252/eg35/eg59/eg143/eg35/eg1016/eg35/eg83/eg281/eg98/eg41/eg53/efffffeg857/eg215/eg29",
  "/eg11/eg83/eg242/effffffff"]

/-- Packed bitset 17 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask17 : Nat := sunMask% [
  "g105/7g26/7ff77g27/7fff7g35/7f577fff7f7g15/dg21/efff6g11/eg19/eg38/77feg11/eff7ffefff7",
  "g139/efff6fffffffefffeg13/7f5fff6fdg35/dfffef5f6g13/7f7f7g253/efffefefffefffffffeg87/e",
  "g257/eg17/eg65/6g151/efdfef7ff77fffffffefffeg55/7fffffef7f6fffffff6f77ff7f7g21/7ff7g32",
  "/7g38/7ff7g11/7ff7ff7g21/eg11/efffdfeg13/7g41/7ff7ffffdfeg31/efdg15/eg19/dfff6fdg33/7f",
  "7fff6f7g15/6f5g24/7eg27/dg47/dfefffffffff5fffffffeg13/effffffff7ffffffffeg23/7g38/7g14",
  "/6ff7ff6f7g139/eg11/eg71/6g10/7ffffff6g15/dfeffff77fffffffffdg23/dg35/dfffffdf7g17/7g9",
  "9/7g11/7g145/eg83/eg151/eg19/dg59/dg43/ef6fffefffffffffdfeg15/dfffffdg33/7f77ff6fdffff",
  "fffff6f5fff7f7g19/ef6fffefffffffefffeg13/7fffff7g35/7fff7f6fff6g13/6fff7g142/76fffffff",
  "ffdfeg15/dg60/7ffff5fffffffff"]

/-- Packed bitset 18 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask18 : Nat := sunMask% [
  "g342/eg185/eg1043/7ff7g74/7g11/7ff7g224/7g173/eg77/6ff7g986/7g77/7g11/7g377/"]

/-- Packed bitset 19 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask19 : Nat := sunMask% [
  "g252/eg15/eg19/eg56/7g146/efff7fffffffefffeg13/7f7fffeg45/6g17/7g853/effffffff7g78/eff",
  "fffffeff7g26/7ff7g74/7g11/7ff7g36/efffffeg226/7g78/efffffffff7fffffffeg13/effffffff7ff",
  "ffffffeg77/6ff7g156/eg71/eg17/eg22/77g77/7g17/7g111/7g381/eg125/6g15/eg61/7g11/7f7g27/",
  "eg11/efffeg13/7g47/7fff6g17/7g143/7g11/eg91/"]

/-- Packed bitset 20 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask20 : Nat := sunMask% [
  "g256/7g11/eg73/efffffeg147/7fffffffefffeg15/5g49/eg13/7fff7g853/efdg85/efffffffeg29/7g",
  "89/7g39/eg19/7g85/dg99/7g55/dg49/efffffffff5fffffffeg13/eg17/eg77/6fffff6g153/eg71/6g1",
  "7/6g15/dfffffff7fffffffffdg67/7g17/7g493/eg125/7g89/6g273/7fffffffffdfeg15/dg75/"]

/-- Packed bitset 21 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask21 : Nat := sunMask% [
  "g256/7g11/eg59/7feg17/eg147/7g31/7g41/efff6g13/7fff7g253/eg105/eg341/7g153/dg123/7g35/",
  "7g53/7g185/7g35/7g23/7fdg53/dg47/dg11/dfffffffeg13/eg17/eg23/7g53/6fffff6g153/eg71/6g1",
  "7/6g15/dfefffff7fffffffffdg65/df7g17/7g257/eg83/eg151/eg123/ef7g77/eg17/7g371/"]

/-- Packed bitset 22 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask22 : Nat := sunMask% [
  "eeeffffeeefeffffffeeeeffefeffefeeeffeeeffffeeefeg12/eeeefeeeeffeffffffeeeffeeeeefefefe",
  "feeeeffeg12/eeeffffbbffbffffffbbbbffbbbbbbfffffffbbbbbffffffbbbbfbg12/bbbbbbg24/bbfbbb",
  "g12/bbfbbbbffbbfeaaffbfeeffefaaffabbfffbabaffafeeffeaeaffabaaffaefeffebbbffbafaffag12/",
  "eeefffaafffebafffag12/aefffafbffffebaefbfafeffbbbffbaeaebaefeefefafebafeafbabaaebaeeee",
  "febbbfbbbbbfbbeefffeffffffeeeffebbbfbbffffffefeffeeffffefafebabbbfbffbbfffbeaffafeeffe",
  "eaafffffffffbaaffaaeaffabaaffaeefffebbbffbaaaffaefeffeffffffeeeffeaaaffebafffaeeeffeee",
  "effeaafffbabafffeaaafbbfaffabbbbbbaaaabaabaafbfbbbbbaeafbfbaaabag12/bbbbbbeeeffeffffff",
  "eeeffeaaaababafabfefeffeg12/aaabbfeaffffbafffabaffbeaaffbaabfffabaffbfafffbabaffbeffff",
  "ffbbfffbaaffbaeffffeffffffeefffeaafffebffffbfefffeeeffffbfffbbaaffbg241/effafbbffafaff",
  "fabaafffbabffafabffabbaffbbafffabafffefebffbbbaffabaeffffeffffffeffffeeffefeg12/effffe",
  "bffffbeffabg241/eaebfbbffafabaafbaaaaafabbfbfbbbbbbbaeabbabaaabaeffefeffffffaeaaffeeff",
  "feffffffefeffeeaaabafafabfeeeffeeeeffeffffffaaaabfeaaefbbfaefabaaefaaeaffabbbffffbaefa",
  "feaffabfaffaeeeefebbbffbffaefaeeeffeffffffeeeffebabefabafefaeeeffeefeffebbfffbaaaeffea",
  "ffffbaaffebaafbeaaafbeabaffebeafbfaeafbebbafbeffffffbbbfffbbbfbfefefffffffffefeffeaaff",
  "bebaffbeg13/affbfaaafbg122/aaffbfaaafafaafbefaaabafbaafafababafeabbafaaafafffffffbbbfb",
  "fbaabafeeffefffffffefffefaaabafffabafeeffffeeffefafabafabaffebeafbfeeefefaeabeaaeabag1",
  "2/bffbbbfeeefeeeeefebbfbbbfaefbafeeffeffffffeefffebaeabebafabaeeeffeffeffeaafabbeeeeg1",
  "22/eabbfbffffffbabfbaeabbbffffffffafbbaaebbbafefffeeefffebbbbbbaabbbaeefffeffffffeefff",
  "eaabbfafffbbaeefffeeefffeaafbfaaafbbg122/aaefbfaaffffaaebefaaebafffffffabebaffafbafaae",
  "fafeeefefbfffbfaaebafeeffefffffffeeffeffaebafaffbafefffffeeffeffffbbfaafbfeefafbbaeafb",
  "baaabbaaaabbebebffbaaafbaebbbfbafabbeeeefffbbbbbbfbfbffeefffffffffefefffaffabfbbffbbee",
  "efffeefffffefeffaaaebfeeaafbbaaafaffeefeffffffabaafafeeeffeefffebaaafafeeefeffffffaaaf",
  "faefeffeffffffefefffeaaafafafafaeeeg10/afffabaaaffebffffbbfffabaffbaffffffeffffebeffba",
  "eefffeffffffeeffffbbffbbaaffbaeefffeffffffeeffffaaffbabaffbaeefffeffffffeaffbeaaffbfea",
  "affbbaaffabaafbaeaafbfabaffbbaffbeffafbabaffbaeeeffebbbfffaaaffaefeffeffffffeeeffeffff",
  "ffbaffbefeeffeffffffbaffbeeaafbfeeeeg10/eefeeeeefeefeefefeeefeefeffeffffffeeeefeffffff",
  "efeefeg19/efefefefefefeeffeeeeffeeeg10/eeaefbfaaefebaafbaaafebaebaffabaaebaaeefbabbeeb",
  "aeeeefebbbfbbaafebaeffffeffffffeeeffeaaaefffefefeeeeffeeeeffeaaffbaaaaebffaabfffeaafab",
  "fbabaaaaabffbaafffaeabaafabbabbaabaeffefebbbbbbaaafbaeeeffeffffffeeeffeaaaafebafafaeef",
  "ffeffffffaafabeaaaabfeaaafbbaabfafbaabaaaaabaabaafafbbbbbeeeffebfaabaffffffbbbbbfefaab",
  "ag12/eeeffefffffffafabag12/aafabafbbfbf"]

/-- Packed bitset 23 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask23 : Nat := sunMask% [
  "eeeffffeeefeffffffeeeeffefeffefeeeffeeeffffeeefeg12/eeeefeeeeffeffffffeeeffeeeeefefefe",
  "feeeeffeg12/eeeffffbbffbffffffbbbbffbbbbbbfffffffbbbbbffffffbbbbfbg12/bbbbbbg24/bbfbbb",
  "g12/bbfbbbbffbbfeaaffbfeeffefaaffabbfffbabaffafeeffeaeaffabaaffaefeffebbbffbafaffag12/",
  "eeefffaafffebafffag12/aefffafbffffebaefbfafeffbbbffbaeaebaefeefefafebafeafbabaaebaeeee",
  "febbbfbbbbbfbbeefffeffffffeeeffebbbfbbffffffefeffeeffffefafebabbbfbffbbfffbeaffafeeffe",
  "aaafffffffffbaaffaaeaffabaaffaeefffebbbffbaaaffaefeffeffffffeeeffeaaaffebafffaeeeffeee",
  "effeaafffbabafffeaaafbbfaffabbbbbbaaaabaabaafbfbbbbbaeafbfbaaabag12/bbbbbbeeeffeffffff",
  "eeeffeaaaababafabfefeffeg12/aaabbfeaffffbafffabaffbeaaffbaabfffabaffbfafffbabaffbeffff",
  "ffbbfffbaaffbaeffffeffffffeefffeaafffebffffbfefffeeeffffbfffbbaaffbg241/effafbbffafaff",
  "fabaafffbabffafabffabbaffbbafffabafffefebffbbbaffabaeffffeffffffeffffeeffefeg12/effffe",
  "bffffbeffabg241/eaebfbbffafabaafbaaaaafabbfbfbbbbbbbaeabbabaaabaeffefeffffffaeaaffeeff",
  "feffffffefeffeeaaabafafabfeeeffeeeeffeffffffaaaabfeaaefbbfaefabaaefaaeaffabbbffffbaefa",
  "feaffabfaffaeeeefebbbffbffaefaeeeffeffffffeeeffebabefabafefaeeeffeefeffebbfffbaaaeffea",
  "ffffbaaffebaafbeaaafbeabaffebeafbfaeafbebbafbeffffffbbbfffbbbfbfefefffffffffefeffeaaff",
  "bebaffbeg13/affbfaaafbg122/aaffbfaaafafaafbefaaabafbaafafababafeabbafaaafafffffffbbbfb",
  "fbaabafeeffefffffffefffefaaabafffabafeeffffeeffefafabafabaffebeafbfeeefefaeabeaaeabag1",
  "2/bffbbbfeeefeeeeefebbfbbbfaefbafeeffeffffffeefffebaeabebafabaeeeffeffeffeaafabbeeeeg1",
  "22/eabbfbffffffbabfbaeabbbffffffffafbbaaebbbafefffeeefffebbbbbbaabbbaeefffeffffffeefff",
  "eaabbfafffbbaeefffeeefffeaafbfaaafbbg122/aaefbfaaffffaaebefaaebafffffffabebaffafbafaae",
  "fafeeefefbfffbfaaebafeeffefffffffeeffeffaebafaffbafefffffeeffeffffbbfaafbfeefafbbaeafb",
  "baaabbaaaabbebebffbaaafbaebbbfbafabbeeeefffbbbbbbfbfbffeefffffffffefefffaffabfbbffbbee",
  "efffeefffffefeffaaaebfeeaafbbaaafaffeefeffffffabaafafeeeffeefffebaaafafeeefeffffffaaaf",
  "faefeffeffffffefefffeaaafafafafaeeeg10/afffabaaaffebffffbbfffabaffbaffffffeffffebeffba",
  "eefffeffffffeeffffbbffbbaaffbaeefffeffffffeeffffaaffbabaffbaeefffeffffffeaffbeaaffbfea",
  "affbbaaffabaafbaeaafbfabaffbbaffbeffafbabaffbaeeeffebbbfffaaaffaefeffeffffffeeeffeffff",
  "ffbaffbefeeffeffffffbaffbeeaafbfeeeeg10/eefeeeeefeefeefefeeefeefeffeffffffeeeefeffffff",
  "efeefeg19/efefefefefefeeffeeeeffeeeg10/eeaefbfaaefebaafbaaafebaebaffabaaebaaeefbabbeeb",
  "aeeeefebbbfbbaafebaeffffeffffffeeeffeaaaefffefefeeeeffeeeeffeaaffbaaaaebffaabfffeaafab",
  "fbabaaaaabffbaafffaeabaafabbabbaabaeffefebbbbbbaaafbaeeeffeffffffeeeffeaaaafebafafaeef",
  "ffeffffffaafabeaaaabfeaaafbbaabfafbaabaaaaabaabaafafbbbbbeeeffebfaabaffffffbbbbbfefaab",
  "ag12/eeeffefffffffafabag12/aafabafbbfbf"]

/-- Packed bitset 24 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask24 : Nat := sunMask% [
  "g86/eg153/eg10/efffffag17/efffffbbg11/bg29/bffffeg23/bg23/bfffffbg10/bbffbfbbg70/bbfff",
  "fffffbfffbfbg27/bfffffbfbfffffffffbfbg27/bfafffffffffefffffefefffbffffbffffffffbfffbff",
  "ffafffffbfffffbg10/bbafafbfffbg41/efbfffffffeffffeg383/bfffffeg11/bffffffbffbfbg11/eff",
  "ffffbg34/eg17/ebffffbg257/effffbeg14/bfbfffafbg45/effefffbfffffffeffeffeg12/eg10/eg20/",
  "effeffeg11/effeg35/effffffeffffeffeg32/eg29/eg41/eg152/bfffffbfffffffbffffbg10/bbg10/b",
  "g11/bbg46/efffffffbg22/bfffffbg14/bffbg14/bffbg46/eg170/eg11/efffffeg47/eg143/bg17/bg1",
  "0/bbfffffbg17/bg28/bbg14/eg15/eg11/bffbg14/bfbbffafbbg16/bbg26/affbffbg40/efffffeg14/e",
  "fffeg16/eg30/effffeg155/bfffffaffffbag17/effffbg71/bfffffffeg31/effeg14/effeg35/eg12/e",
  "feffeg14/bffbfffffeffffbg15/afbaffffbbffffbeffefffffbfbbg26/ag14/effefffffffbbg126/efb",
  "ffbffbffafffffffffbfbffffffffbffbefefffbfbffeffffffbfbbg37/bg12/bffffbffffff"]

/-- Packed bitset 25 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask25 : Nat := sunMask% [
  "g86/eg153/eg16/bg23/bg95/bg20/bffbg80/bg33/bfffffbg11/bfbg27/bfafffffffffeg34/bg26/eg4",
  "7/eg764/efffffeg20/ag47/effeg14/eg15/eg49/effeg50/eg263/bg47/bbg77/bg20/bffbg14/bffbg4",
  "6/eg188/eg275/bg14/eg51/eg19/bbg26/bffbffbg274/bfffffafffffag152/effeg35/eg14/eg17/bff",
  "bfffffeg29/bg14/bfbg27/bg14/eg143/bffbffbg30/bg77/"]

/-- Packed bitset 26 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask26 : Nat := sunMask% [
  "g86/eg153/eg136/bg16/bbg86/bg51/bfbg27/bfafffffffffefffffefeg17/bg14/bg16/bbffeg47/eg7",
  "69/beg16/bfffeg50/efffbg10/effeg23/eg38/eg53/eg32/eg29/eg41/eg152/bfffffbfffffffbg39/b",
  "g78/bfffffbg271/eg220/bbg53/bg14/eg15/eg14/bg14/bffbffeg19/bg30/bffbg40/efffffeg35/eg3",
  "5/eg320/effeg35/eg14/eg17/bffffffffeffffbg15/bfbbg11/effefffffbffbg26/bg158/bfffffbfff",
  "ffffffbg13/bg18/bg65/"]

/-- Packed bitset 27 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask27 : Nat := sunMask% [
  "g86/eg207/bg29/bg69/bg129/bfffffffffbfbg27/bfafffffffffefffffefeg49/bfffeg47/eg423/bff",
  "bg20/bg321/bg15/bfbfffag54/bg10/eg65/eg53/eg263/bg23/bg11/bg11/bg78/bg41/bg572/bffbffe",
  "g19/bbg32/bg113/eg325/eg53/eg31/bg15/bfbg15/efffffffbg27/ag207/bffbg62/"]

/-- Packed bitset 28 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask28 : Nat := sunMask% [
  "g86/eg195/bg11/bg29/bg75/bg121/bg11/bfbg27/bfag39/bg29/bfefbg45/eg769/bg21/afbg45/efff",
  "fffbg10/eg65/eg53/eg263/bg47/bbg77/bg20/bffbg14/bffbg526/eg51/afbbg16/bbg32/bg285/bg23",
  "/bg71/bg57/eg51/efeg55/bfffffbfffefffffbfbg27/bg17/efffffffbg169/bg77/"]

/-- Packed bitset 29 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask29 : Nat := sunMask% [
  "g20/eg17/efffffeeg32/efefffffefffffffffefeg17/eg125/effffffffeffeffeg20/eg15/bg23/efef",
  "ffbffffeg47/bfffffbg10/bbg76/bbffbg17/efffffeg17/efffffeg23/eg11/efffffag26/bffbfffffe",
  "fffffbfffffffbbffeffbg10/bbffefffffeffeg23/effffffffeffeg14/effeg14/efffefffffbffffaff",
  "ffbffffffbffffffbfffffeg10/effffffbffffbfffffeeffffeffffffeffffeeffffeg11/eg10/bbg261/",
  "efbfffffbffffffbffbfbg18/bffffffffefeg17/eg29/bg248/eg11/efbeg14/bfbfffeg14/eg17/eg17/",
  "eg11/effeg11/afffffeefffffffaffeefafffffbffffffffbffbffffffffeffeffeffeffbffbfffffefff",
  "ffeffffffffeffeffbg11/efffffeg11/ag20/eg29/eg35/efffffeg152/efffffbfffffffbeffeg11/bfb",
  "fffffffffeefeffffffffbffffffeffffeffeg11/effafbeg21/ebfffffffffeeg10/eafffffffbg20/eeg",
  "11/bg26/bfeg24/afbffeg365/eeffffbfffffeebfffeffbg39/effffeg11/efffffbefbg14/eg11/afffe",
  "ffeg19/bfffffffffbfbeg19/bbfbg18/eg32/effffffffefeffffffffefffffeg26/effffffffeg11/eef",
  "effeffffffffefffeffffeg41/efffffeg36/bg29/bffffeg152/eg11/eeffffeg17/eg48/efeg14/eg17/",
  "efffffbfffffffbg15/bfbfffffffffeeffffeg12/eg22/bg11/eg13/bfffag11/bfffffffbg17/bg13/eg",
  "11/eg23/eg27/bfffbfffefeeffbffffafffebfffeffbg10/bbeg17/bffbbfeffffeg12/eg41/"]

/-- Packed bitset 30 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask30 : Nat := sunMask% [
  "g38/eg41/efffffeg164/effeffeg20/eg39/efeg56/bfffffbg11/bg80/bg41/eg47/ag29/bg19/bbg16/",
  "bbg467/bffffffbffbfbg18/bg28/eg290/efbeg16/bfffeg14/eg47/effeg11/ag14/eg35/eg35/eg53/e",
  "g29/eg35/efffffeg158/bfffffffbg15/bfbg21/bg77/ebg100/eg386/bg65/bg30/eg32/bffeg19/bg21",
  "/eg41/eg10/efffffeg35/eg26/efffeffffeg284/eg23/eg50/eg14/eg31/bg15/bfbg51/bg29/bg123/e",
  "g10/ag11/bg11/beg17/bg65/"]

/-- Packed bitset 31 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask31 : Nat := sunMask% [
  "g20/eg17/eg41/efffffeg11/eg17/eg137/eg23/eg39/efeg179/eg47/eg11/efffffbg29/bg11/bfffff",
  "ffbg496/bg20/bg319/efbg17/bfffeg77/ag379/bg17/bg53/bg45/ebg70/eg29/eg483/eg32/bffeg41/",
  "eg41/eg65/efeg11/efffeg89/bg199/eg23/eg89/bfffffffbg15/bfbg51/bg11/eg17/bg11/bg25/bg13",
  "/eg35/eg35/eg15/bfffeg13/bfeg17/bg23/eg41/"]

/-- Packed bitset 32 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask32 : Nat := sunMask% [
  "g20/eg17/efffffeeg34/efffffeg11/eg17/eg161/eg39/efeg155/bg23/eg23/eg35/efffffbg29/bg11",
  "/bg117/bg29/eg41/eg296/eg14/bffbg29/eg298/eg29/bfbfffeg65/eg11/affffffeg11/eg378/bg10/",
  "eg17/eg24/bg22/eg10/eeg11/eg28/eg12/bg28/eg24/affffeg366/eg11/eg47/eg23/eg35/eg29/bffe",
  "g20/bg20/eg32/eg52/eg35/eg407/bg23/bfbfffffffffeeg17/eg22/bg11/eg17/ag11/bg25/bg25/eg5",
  "5/bfffffeeffbffffffffeffffeg13/bfeg20/bffeg17/eg41/"]

/-- Packed bitset 33 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask33 : Nat := sunMask% [
  "g38/eg41/efffffeg11/eg179/eg39/efefffbg193/eg41/efffffag29/bg37/bg475/bffbg342/bg15/bf",
  "bfffeg65/eg11/ag35/bg23/bg23/efffffbg11/efffffeg263/bfffffffbg15/bfbg21/bg78/bg41/bg58",
  "/eg516/bffeg20/bg20/eg121/efffeg313/eg65/eg23/bfffffffbg15/bfbg15/eg35/bg11/eg17/ag11/",
  "bfffffffbg17/bg49/eg31/bg19/bg17/bfeg20/bbg19/eg41/"]

/-- Packed bitset 34 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask34 : Nat := sunMask% [
  "fffffffeg10/eeefffefefffffffffeeeg39/eeefffeeeeffffffffefeg17/eg18/bg17/bg26/bbbbbg43/",
  "bffbbg25/bfffffbfbg11/afffffffffeg13/bg15/efefffbbg22/bffffffbg22/efefffefeeg20/eeefff",
  "fbffffbbffbg13/eeeg15/efeg12/ebg27/eg17/ag17/bfffffag17/efffffbg11/efffffeg11/bg22/eff",
  "fffbbfffffffbffeg23/bbfbg14/eg36/bfffffffffbeffffffffbfaeffffag11/eg23/aeg16/eefffffeg",
  "16/eeffffbg266/bbfbffffffffbffbffbbg23/bffffbbg52/bg258/bfffeg11/bfbffeag22/eag17/efff",
  "fafabfffffffffeffffeeg10/aag11/affffffefffeefffffbfffffbffffebg10/effffffbfffffbeg15/e",
  "efffffbg11/efffffeg10/eaefffffffffeg10/eeeg15/eeeg39/efeg34/eg132/eg10/eefffffeeffffff",
  "fffeg25/eg21/eeg24/eg15/eeffffffabfbeg35/bfbfffag17/efffffaeabg19/bffabfffeeg369/effff",
  "fffefffeg29/eg11/efeg15/efffffffebg37/bbg10/afffffebfbfffbbbffeeg11/efffffbbbg20/eg17/",
  "efffffeffffffffefffafeffffffffbfag15/abag22/eefffffffffbaag17/efffeg11/eg18/eabg257/ef",
  "fffefffffeeg10/eg65/eg22/eafffffffbffeffffffbfffffbfbg14/eefffffffbffefebg20/eaeg10/ef",
  "fffeefffffffbffeaefffffffffeaffffffbbfeeeg10/bffbfefeg21/aaafbg19/eeeeg20/affebffaaaff",
  "ffffffbaeffffffabfaeefffabebfffbfbbfeeg19/bbfefefbg13/eg41/"]

/-- Packed bitset 35 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask35 : Nat := sunMask% [
  "g20/eg17/eg39/efefffffeg11/eg179/efffffffffeg29/efefffbg23/bg123/bg27/eg17/eg17/bg23/e",
  "fffffbg17/eg11/bg37/bg475/bffbg342/bg15/bfbfffeg23/eg17/effffffag16/eg11/ag35/bg23/bg2",
  "3/efffffbg11/efffffeg11/ag251/eg11/eg42/eg22/eg24/eg16/effffffag41/bg28/eag20/bffag383",
  "/eg47/eg23/ebg37/bg26/bg23/bg20/eg32/eg16/eg53/eg17/efffeg290/eg22/eg65/eg23/afffffffb",
  "g15/bfbg15/eg12/eg22/bg11/efffffefffffffbfffag11/affffffbbg17/bfffeg21/efeg21/efeg21/a",
  "fffbfffafffffffffbfeffffffabfffeg12/bbg22/bffefeg15/eg41/"]

/-- Packed bitset 36 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask36 : Nat := sunMask% [
  "g20/eg16/eg40/efeffffeefffffffffefeg17/eg171/eg29/efeg179/eg59/efffffbg17/eg11/bg37/bg",
  "91/beg11/eg16/eg41/effffffeg22/bg281/bffbg358/bfbg26/eeg22/ag17/eeg10/aag18/efffeg12/b",
  "ffffeg11/eg29/effffffbg40/eg11/eg95/eg187/eg47/eg15/eeffffffefffeg37/bg28/eag23/affffe",
  "g370/efffffffefffeg41/efeg15/efffffffebg37/bg26/bffeg20/bg20/eg32/eg16/eg71/eg15/eg390",
  "/eag10/eg12/bfbg14/eg13/eg22/bg11/effffeg11/eag10/ebg22/bffbfeg23/eeg46/affffffabfffff",
  "ffffbag11/eeg10/bfbbfeeg22/efeg15/eg41/"]

/-- Packed bitset 37 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask37 : Nat := sunMask% [
  "g20/efffefeg53/efffffefffffffffefeg221/eg59/efffefeeg20/eeefffffffffbfffbg14/eeg15/efe",
  "g12/eg28/eg41/eg17/efffffbg11/efffffeg11/bg22/effffffbg10/eg41/eg36/bg27/ag83/bg278/bf",
  "ffffbbg28/bg316/eg11/bfbg27/eg22/affbfffffffffeffffeeg11/ag11/bg10/effffffbfffffbffffe",
  "g11/eg29/effffffbg40/eg11/eg17/eg42/eg34/eg151/eg35/eg47/eg15/eeg10/eg37/bg429/eg11/eg",
  "29/eg13/eg15/efffffffebg37/bg17/effbg83/eg14/bfag15/abag22/eefffffffffbg19/eg15/eg18/e",
  "bg382/effffffbfffffbfbg14/eeg12/eg22/bg11/effffeeg11/ag10/eg12/eg10/bffbg50/eeeg20/aff",
  "efffeafffffffffbbg11/eefffabfffffbfbbffeg22/efefbg55/"]

/-- Packed bitset 38 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask38 : Nat := sunMask% [
  "g18/efefffffeg53/eg17/eg159/bfffffbfbg21/eg13/bg17/eg27/bg66/bffffbfffbg47/bg27/eg41/b",
  "g17/eg17/efffffeg11/bg22/eg14/bffeg41/eg47/eg10/aeffffag77/eeffffbg278/bfffffbbg23/bff",
  "ffbbg52/bg262/eg11/bfbg27/bg17/eg17/effffeeg10/bag22/eefffffbfffffbffffeg11/effffffbff",
  "fffbg16/eeg17/efffffeg10/eag10/eg10/eeg17/eg42/eg34/eg151/eg83/eg16/efffffffffbg38/bg5",
  "0/bffabg374/eg11/eg29/eg29/eg46/bbg10/afffffeffbfffbbffffeg11/efffffbbbg44/effffffffef",
  "ffag10/bfag15/abag23/efffffffffbg19/eg35/bg382/eg12/bfbg14/eefffffffbfffffbg33/effffee",
  "fffffffbfffag10/eg10/efeg10/bffbg73/affefffeabffffffffbbg10/aeefffabfffffbfbbffeg20/bf",
  "ffffbg55/"]

/-- Packed bitset 39 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask39 : Nat := sunMask% [
  "fffffffeefffffffffeeffffefeg51/eeeg10/effffffeg41/bg10/bbbffffffffbbbg15/bbbbbg25/bbfb",
  "bg13/bffbbg14/eg10/bg18/eafffbbbfffefefffffffffafag15/eeefffbbfffffag16/ag18/bg12/bfbf",
  "ffeffffbffbfffefbfffffffffefffffbfbffbbfbg33/eg13/bg37/bfffffffbfffbfbfffefffffffbfffa",
  "fag15/efefffbfbfffbfffffffefffefefffbg29/aeffbfafffffffffbfaeffbffbg16/bfffbg13/eeffff",
  "bbfffffeg764/bfffbffffbfbffffbfbffeafbg20/eaag16/effffbbfbffafabfffeffffeeg34/ebffffbb",
  "ffffbaefffebg10/effffffbfffffbeg15/eefffffbffffefeffffefffffeg22/aafffffffbffebfbfffff",
  "fffeaffffeafbffbbfbfffffffffbffffbbfbg15/eg10/ag20/bg135/eg10/effffffeefffefeg28/eeg29",
  "/effffeg12/eg16/effffffaffag17/bg11/efeffffffbg20/effffffffbbfbffabfffffffffefffaffabg",
  "145/eebg10/afbbfaeffbfffffffeeffffffbbbfafbfbg13/eeffffbbbbffffffbfffffffefffffaffbg13",
  "5/aaffffffebfffbfbffffffffabebfffaffffbbffffeg12/eeg22/bfbffaffbg31/bbg10/afbfbfebfbff",
  "babaffaebfbfbbfbbffeffffffbbffbfbfbg13/eg11/bbffbfffffffeffffffffeg16/effffffeffffffff",
  "efeeffffeeg16/efffffffffefeg17/eg165/bfffffffffbfefffbg11/bfffffbfbfffbg13/ag17/eg11/b",
  "fffbg13/bfffbg33/eeffffeeffffeg11/efffffffffefeeg29/effffefffefeg22/eafffffffbfafffbfe",
  "fffffbeaebfeeefffbfffbfeeefffffbfbfaefebg13/eeffffbfbffffefeffffeffffeefffafffbg14/eaf",
  "fffffabfeebfbffffffffafbbfafefbfbbbbbg13/aaafbg19/bfbfffbbfag14/affabg13/bbfffffffabfa",
  "effbfabeafffbfbbfeeffffbffbbg10/bbfefeabg13/eeeg10/ag16/effeffffffff"]

/-- Packed bitset 40 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask40 : Nat := sunMask% [
  "g26/eg135/bfbg45/bg17/bffbbg25/bg23/bfffffeg35/bg23/ag37/efffffffbfffffbg15/bfbg99/bff",
  "fbfbfffefffffffbg27/bfbg21/bg29/bfffffafffffffffbfafffbg43/bg771/bg15/bfbfffafbg52/bg1",
  "0/eg41/bfffffaeffffbg17/bg29/bg17/eg47/efffffefbg71/bg154/efffffeg101/bg20/bg20/bg29/b",
  "bg19/bfffbg375/bg23/bfbg53/bg61/bfbeffafbfffbg13/bg33/bg20/eg32/efffffffeg17/eg336/eff",
  "ffeeg16/eg51/efeg47/aebg11/bfffefffffbfbg27/bg17/efffffffbg133/bffffffffbffffffffefeef",
  "ffffbffefffffbg14/bg62/"]

/-- Packed bitset 41 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask41 : Nat := sunMask% [
  "g26/eg261/eg59/bg123/bg45/bfffffbfffefffffffbg45/efefffbg45/bg821/bg15/bfbfffag65/eg41",
  "/bfffffbfffffbg17/bg47/eg263/eg17/eeg83/eg16/effffffag41/bg50/bfffbg382/ebg109/bg17/ef",
  "ffffbg25/bg54/eg16/eg15/efeg23/eg336/eg76/eg23/afffffffbg15/bfbg15/efffffffbg45/efffff",
  "ffbg15/affffffbbg17/bfffefffffbfbg61/affabg22/affffffffafebfffffbg23/bg62/"]

/-- Packed bitset 42 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask42 : Nat := sunMask% [
  "g18/efffffffeg71/eg81/bbbbbg62/eg10/bg18/eg10/eg59/bg18/bg32/bg17/bffbffbg47/bg55/efff",
  "ffffbfffefag35/efffefefffbg29/afffffbfffffffffbffeg834/bfbfffffbg20/eag35/effffeeg41/b",
  "fffffbffffeg11/effffffbfffffbeg34/efffffeg22/eg29/eg210/eg18/eg35/eg64/efffffffffbg38/",
  "bg50/bffag375/eg41/eg13/eg62/bbg10/bfffffeffbffbbbbfffeg18/bbg44/effffffffeg16/eg15/ef",
  "eg23/efffffffffefeg449/bfbg14/eefffffffbffefebg33/effffeefffffffbg14/eg10/eg12/bfbbfff",
  "ffbg19/aaafbg43/affebg13/bbg10/afffffabeffffbfbbffeg19/bbfefefbg55/"]

/-- Packed bitset 43 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask43 : Nat := sunMask% [
  "ffffffffeg17/eg64/eg88/bbg46/bffbbg55/eg11/ag30/eg16/ag161/bg17/eg11/afeg45/bg33/bfaff",
  "fffffffbg25/bg30/eg775/bffffbfbg27/eag29/eg10/eg46/bbg16/eg13/eg27/eg35/bg14/bffffffff",
  "fbg28/bg29/eg156/eg18/eg34/eeg29/eg34/efffffffffeg29/efeg57/ag162/bfbbg25/bg50/bg135/b",
  "g23/bffbg14/eg13/eg27/eg156/eg15/eg25/efffffffffefeg195/eg15/bg77/bg135/ag15/efffffbfb",
  "fbg14/eefffffffffaefeg27/efefffffffffeefffafffbg133/bbg16/efeffffbfbg26/efeag44/effeff",
  "ffffff"]

/-- Packed bitset 44 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask44 : Nat := sunMask% [
  "fffffffa6f3effffffeae236ebe23aef66ffffff33fbfbbbfae23afafa32eaeabafff777eaef76eaeabfff",
  "ffffea6632ea6676ffe232fffbbbg12/bb3f3fffffffbb3b7ffbbb7bfffffffbff3fbb3b33ffff7ffb3b33",
  "bb3b33ffffffbbbf33fb3b33ffffffbb3f33bb3f77ffbb33bffbbbff7fffffffffea373effffffbb3337ab",
  "af3afa23fafaf732bbb333efe776fa2b32ae2332ff7777faaff2eaa332ffffffaa3732aa2776eea336affb",
  "bag12/aa663effffffaf6236abe63afffffffbf733bbfbbbaae2f3fa6232aa7232fff7f7aaef32ea623aff",
  "fffffa6f32ef6676ffffffeffabaff67ffffffffaa263effffffee677fffffffaa2632fbf632bb373faafe",
  "baff2f36aa2e32ff7777aeafbaee2632ffffffaa2632afaffeeea632affebafe76ffffffffef767fffffff",
  "ee777fefff7ffe7676fef67eff7f77eef676fe7f7fee7e76ff7777eeff76eefefeffffffeef6f6ee76f6ee",
  "fe76fffffffef6ffffffffef667g13/aba23bfffffffbff33ff3333ffaf33fba2f3ab2233fff777bbaf3be",
  "ba63fffffffef6f77ab2effeff233affabbff66ffffffffee667effffffbf3377afa2beae2632fff7f3bf3",
  "333afa232fe223faeb23efffffffeaf32ee2232ffffffbfbffbae2676eee232affabafeg10/ea663efffff",
  "fee7f7efbf33bfa223ffaf63efb333bfbb33bfa223aee223aff77fffaaf3afa223fffffffee263aeaa67ee",
  "eaf3aeffefefeeeg21/b3337fff33bfb7333fbf737fb3b73fbb333fb3333fb3333fffffffbbf33g13/b373",
  "3ff37f7fff333ffffbbg13/a26bffffffffa66f6fbf2baff26b2faf6b6fb3fb3faa2b2fa22b2faaabaff77",
  "f7faffb2fe22b2fffffffa36b2fa2ef6ffe2fafffabafff6g129/afe3efffffffa2a36fbab3afe2a32fbff",
  "33ff3f33faae32fa2a32fa2a32ff7ff7faaf3afa6a32fffffffa2e3ffe2e76feaa33fffabaff6g11/263ef",
  "ffffffa2236fba23efa2a36faf636fb3337faf236fa2336fe323eff777ffaaff6g14/2636fa277efea236f",
  "fffbffe66ffffffffeaffbeffffffeabfbefbffbbfaabbafaffbffbbbfbeaefbafaabbaeaabbaffffffeaa",
  "ffaeaafbaffffffeaaffaeaaffeeeabbaeffbbefeg132/e67efffffffee6f6ffee7efee67efff777fff7f7",
  "fff777feef76fee67ffff777feeff6g13/ee676fef7f6fee676fffefefee6ffffffffbbbfffffffffbb73f",
  "7ffffffbb33f3fbf733fff777bbb333fb33f3bb3bf3ff777fbfff33fbbbbbffffffbbffbbbbf777ffb373b",
  "ffbbbg12/ea2f3fffffffaa2f3fbbafbfaabfbffaff3fff7f7fabfffffa2f3fba2f3fff7f7faaff3fee2f3",
  "fffffffaa2f3faa2fffffffffefffbffe6fffffffffbbf73fffffffbbbbbfbbb33bbb333ffbf733bb3333b",
  "bb33ffb3333bb7333ff777fffff77fbf333ffffffbb37b3bf3777fffffffffbbbff77fffffffffeeefffff",
  "ffffe667fffe6fffef67ffef67fff7f7ffef67ffe677fff667fff777ffeef7ffe667ffffffffeef7ffe667",
  "ffee67ffffefffe66ffffffffaafebfffffffaafebeabffbabbffbffafebabbffbbaafebafafebfaafefag",
  "12/eafebaffffffaafefaeafefefefebaaffebafefeffffffffabf6feffffffafa2feafa3faaaa2fafef6f",
  "abbb3ffaea2fffaa2fabbb3fbfff7ffaafffaeaa2faffffffabe6feafb6feefa2fefffefefef6ffffffffe",
  "eafbeffffffea2337eba7feea2332faf7f2fb3333eaa3b2fa2332ea23b2ff7777eaaf3aea2ff2ffffffea2",
  "f32eaf776eeaf3ffffffffe67g128/ea263fffffffaa2636bff73bfa3632faf636bbbfbbaaa6b2faaefaaa",
  "2632ff7777afaf3fea2e32ffffffbf3f33fffffffea63faffebafe66ffffffffeff6beffffffeffabeefff",
  "baeff2b2fff7f3fffbb3eff2b2fffab2eff2b2fff7f7efffb2eff2b2ffffffeff6baeff6f6eff2b2g30/ae",
  "223fafa23fae223ffef63fbf333fbeaabffe323ffe223fff777faeef3g13/ae263fbe36fffea63fafffbff",
  "f7fffffffffbaf63effffffaa2236ffffffaa22f2faf632bb3333aaaafafa2236aa2f32ff7777aaaf32ea2",
  "236ffffffaf263faaf676ffffffaffafafe6effffffffbb773fffffffaa6236abef3aaa6232faf63ebb73b",
  "bfffffffb6232ea6232ff7777ffffffef7232ffffffaa6632aaf676fff777effefeff77ff"]

/-- Packed bitset 45 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask45 : Nat := sunMask% [
  "fffffffa6f3effffffea6236ebe23aef667fffff33fbfbbbfae232faf232eaeabaff7777eaef76eaeabfff",
  "ffffea6632ea6676ffe232fffbbbg12/bb3f3fffffffbb3b7fbbbb7bfffffffbff3fbb3b33ffff7ffb3b33",
  "bb3b33ffffffbbbf33fb3b33ffffffbb3f33bb3f77ffbb33bffbbbff7fffffffffaa373effffffbb3337ab",
  "af3afa23f2faf732bb3333efe776fa2332aa2332ff7777faaff2ea2332ffffffaa3732aa2776eea336affb",
  "bag12/aa663effffffaf6236abe63afffffffbf733bbfbbbaae2f3fa6232aa7232fff7f7aaef32ea6232ff",
  "fffffa6f32ef6676ffffffaffabaff67ffffffffaa263effffffee677fffffffaa2632fbf632bb373faafe",
  "baff2f36aa2632ff7777aaafbaea2632ffffffaa2632afaffeeea632affebafe76ffffffffef767fffffff",
  "ee777fefff7ffe7676fef676ff7777eef676fe7f7fee7676ff7777eeff76eefefeffffffee76f6ee7676ee",
  "f676fffffffe76ffffffffef667g13/aba23bfffffffbff33fb3333ffaf33fb22f3ab2233fff777bbaf33e",
  "b263fffffffef6f77ab2677eff233affabbff66ffffffffee667effffffbf3377afa23eae2632fff7f3bf3",
  "333afa232fe223fae3236fffffffeaf32ee2232ffffffbfbffbae2676eee232affabafeg10/ea263efffff",
  "fee7f7efbf33bfa223ffaf63efb333bfbb33bfa223aea223aff777ffaaf3afa223fffffffea263aea267ee",
  "eaf3aeffefefeeeg21/b3337ffb33bfb3333fbf737fb3373fbb333fb3333fb3333fffffffbbf33g13/b373",
  "3fb3777fff333ffffbbg13/a26bffffffffa26f6fbf2baff26b2faf6b6fb3fb3faa2b2fa22b2faaabaff77",
  "f7faffb2fa22b2fffffffa36b2fa26f6ffe2f2fffabafff6g129/afe3efffffffa2a36fbab3afa2a32fbff",
  "33fb3f33faae32fa2a32fa2a32ff7ff7faaf32fa6a32fffffffa2e3ffa2e76feaa33fffabaff6g11/263ef",
  "ffffffa2236fba23efa2236faf636fb3337faf236fa2336fa3236ff7777faaff6g14/2636fa2776fea236f",
  "fffbffe66ffffffffeaffbeffffffeabfbefbffbbfaabbafaffbffbbbfbeaefbafaabbaeaabbaffffffeaa",
  "ffaeaafbaffffffeaaffaeaaffeeeabbaeffbbefeg132/e67efffffffee6f6ffe67efee676fff777fff7f7",
  "fff777feef76fee67ffff777feeff6g13/ee676fef776fee676fffefefee6ffffffffbbbfffffffffbb33f",
  "7ffffffbb33f3fbf733fff777bbb333fb33f3bb33f3ff777fbfff33fbbbbbffffffbbffbbbbf777ffb373b",
  "ffbbbg12/aa2f3fffffffaa2f3fbbafbfaabfbffaff3fff7f7fabfffffa2f3fba2f3fff7f7faaff3fea2f3",
  "fffffffaa2f3faa2f7fffffffafffbffe6fffffffffbbf73fffffffbbbbbfbbb33bbb333ffbf733bb3333b",
  "bb33ffb3333bb7333ff777fffff77fbf333ffffffbb3733bb3777fffffffffbbbff77fffffffffeeefffff",
  "ffffe667fffe67ffef67ffef67fff7f7ffef67ffe677fff667fff777ffeef7ffe667ffffffffe6f7ffe667",
  "ffee67ffffefffe66ffffffffaafebfffffffaafebeabffbabbffbffafebabbffbbaafebafafebfaafefag",
  "12/eafebaffffffaafefaaafefefefebaaffebafefeffffffffabf6feffffffafa2feafa3faaaa2fafaf6f",
  "abbb3ffaaa2fffaa2fabbb3fbfff7ffaafffaeaa2faffffffabe6feafb6feefa2fefffefefef6ffffffffe",
  "aafbeffffffea2337eba7feea2332faf7f2fb3333eaa332fa2332ea2332ff7777eaaf32ea27f2ffffffea2",
  "f32eaf776eeaf3ffffffffe67g128/aa263fffffffaa2636bbf73bfa3632faf636bbbfbbaaa632faaefaaa",
  "2632ff7777afaf3fea2632ffffffbb3733fffffffea63faffebafe66ffffffffeff6beffffffeffabeefff",
  "baeff2b2fff7f3fff3b3eff2b2fff2b2eff2b2fff7f7efffb2eff2b2ffffffeff6b2eff6f6eff2b2g30/ae",
  "223fafa23fae223ffef63fbf333fbeaabffe323ffe223fff777faeef3g13/ae263fbe367ffea63fafffbff",
  "f77ffffffffbaf63effffffaa2236ffffffaa22f2faf632bb3333aaaafafa2236aa2f32ff7777aaaf32ea2",
  "236ffffffaf263faaf676ffffffaffafafe66ffffffffbb773fffffffaa6236abef3aaa6232faf636bb733",
  "3fffffffb6232aa6232ff7777ffffffef7232ffffffaa6632aaf676fff777effefeff77ff"]

/-- Packed bitset 46 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask46 : Nat := sunMask% [
  "ffffffff6f7fffffffefef7fffeg13/7g29/7fefff7fffeeffffffffeff7ffff7f7fffff7g23/7ffffffff",
  "f3g16/bff3g19/bb3b3ffffffffbffbfffbbbfffffffbbfffffb3f7fffbf3g20/b3f7fffffffff7f3fbfbf",
  "7ffffffffeg10/efefffffffffaf2f3ffffffffafffffaefbffffffffag10/eeaf3fafffbg135/7f7fffff",
  "ffff6f7fffffffbf3f3fffffbfffffffeg11/af2fffff7f7fafffbfff2fffffffffafffffffafffefafffa",
  "fffbg29/7feffffffff77ffeff7fffffffeg11/effe7ffff77feffffffefefffffffffef6fffefffffeg56",
  "/7g28/77g10/77g15/7fffffff7g19/eg17/ag35/ag29/bg36/bf63fffffffff7f7ffbfb7fff333ffbff3g",
  "21/323fff77fffaff3ffb37bffffffffef6ffffbf7ffebf3ffffeg375/bfe3fffffffffaf3ffbfbfffffff",
  "ffbff3ffffffffeg11/eaa7ffffffffaffffffea3ffffffffafefffeaf7ffeaf3g22/6g10/2ffffbaafffb",
  "3bfffag11/eg12/3affff77fffag23/e6fffffag21/ebffbfffffffefffbffffffffbbffffaffbg19/eaaf",
  "bffffffffafffffeafbfffffffeafffffaag149/e67fffffffffeffffffe7ffff77g27/e67ffff77ffeg19",
  "/6fffeg42/7fffffffffbf33fffbff7g19/bf3bfffff7ffbfff7ffbfbbfffffffbbg14/7fbfffbg134/bf7",
  "3fffffffffbfffffbbfffb333ffbff3g19/bf7f7g14/bf33fffffffbbf7ffffbg12/bbg134/bfebg13/aff",
  "fffbbffbffag11/eg10/effeg15/afebffffffffafffffaffffffffbfag17/abf6ffffffffefbfffefefff",
  "bbb3fffeg12/efffffffffbfb7fffff7ffaeffffffe2ffffffffabf6ffffbfffefaffffffeg14/efag16/b",
  "afffff77g15/eg10/efabfffffffffafffffa2g10/bfffffag148/ef2f3fffffffefag11/3f3fffff3ffff",
  "fffefefffffffffef2fffffff7fefff3fff2f3g21/af3fefffbg151/efbaffbffb3ffeff7ffffffffeeg10",
  "/ebebfffff7ffeff7g13/eefefffebffffeaf3fafffbg13/bff63fffffffffafbfffffffbb33fffaff7fff",
  "ffffffefffffffffbaafbfff777fbefffffb333fffffffbff6fffeff7g10/eg14/bb773g13/abff7ffb733",
  "ffaff3g19/ef723g15/723g25/effeffffffff"]

/-- Packed bitset 47 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask47 : Nat := sunMask% [
  "ffffffffefffffffffefffffffeg113/bg52/bffbg13/bbg35/bg52/eg12/bg17/ag16/ag161/bfbg27/ef",
  "eg27/bfffffffefffffffffbg35/eg66/efeg753/bg12/bffffbfbg33/eeg10/bg17/afeffffeffffeeg35",
  "/bg10/bbbg15/eg23/bg24/eg28/bg10/eg12/bbg27/eeg11/bg17/ag156/eg18/eg34/eg30/eg116/bg15",
  "6/bg12/bg10/bfbbg76/bbg158/bffbg14/eg41/ag156/ag17/bg33/efeg10/bg17/bg156/efffffffffeg",
  "15/bg25/efeg49/bg151/efffffbfffbg14/eeg10/eg29/efeg10/efffafffbg27/bfbffffffffbbbg56/b",
  "g35/bg17/effffffffbg26/eg47/effeffffffff"]

/-- Packed bitset 48 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask48 : Nat := sunMask% [
  "g18/efffffffeg53/eg17/7g41/3g39/bbbb3g41/7g21/7g11/7fffffbg10/eg10/eg13/bg16/eeg27/ag1",
  "39/7g11/7fffffffffbf3g15/eg11/bfbg17/6g17/efffefefffbg48/eg41/eg307/b7fffff3fffffbg22/",
  "bbg435/bg19/bffffffffeg12/bb7g15/eg17/ef7ffeef7g33/3ffffbbffffbfffffeg11/eg12/bg35/eg3",
  "9/efffbfffffffffbffffeffbg20/bffbg15/eg167/eg18/effffff7g28/77g161/7g153/bg10/b7g27/bg",
  "20/7g29/bg162/bffeg11/eg29/eg58/efbfffefffffbbbffffeg12/eg12/7g16/e7g20/effffffffeg16/",
  "eg16/bafffff7g16/eg12/bbg16/eg167/eg11/bg13/bfffffbfffffffffeg29/eg31/bg153/bfffffffbf",
  "feg11/eeg13/bg38/eefffffffbg27/bfbg88/eg32/abfffffbffbffeg25/bbg55/"]

/-- Packed bitset 49 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask49 : Nat := sunMask% [
  "ffffffff7g11/eg59/eeg58/3g55/bfffbfbg14/bbfffffff3g21/7g11/7fffbfbg53/efbg25/afffbg135",
  "/7g11/6fffffffffbf3f3g33/7f7fafffbfff2g17/afffefafffbg80/7g119/77g10/77g61/ag104/6g15/",
  "bfbg41/7ffffff3ffff7bg20/eff7ffffeg388/ag77/afffffafbg22/6g10/2ffffbaffffbg17/eg18/77g",
  "28/efffffbg47/bg47/afbg14/bag150/6g10/effffffeg41/7g126/7fffffbg23/7g153/bg60/7g29/bg1",
  "62/bg14/eg31/ebg25/ag35/efffffbbbg17/eg21/afffffffeeg16/bfffefaffffffeg33/bafffff7g47/",
  "2g16/bg162/eg11/bf3g15/eg19/7fffffffffaf3g21/bf3fffffbg153/bbg21/eeg53/eg35/bg59/bfbg6",
  "1/afffffffffbg47/bg37/"]

/-- Packed bitset 50 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask50 : Nat := sunMask% [
  "ffffffff7g63/eg17/eg39/7fffffffffbg52/bffbfffbbg15/b3f7fffbg25/7g11/3g68/ag10/efffffag",
  "151/7f7fffffffbf3f3g45/2fffffffffafffffffbfffffbfffbfffbg271/bg65/bg39/7g11/7ffbfbg45/",
  "bff3g23/7g388/eg10/bfbffbg47/ag17/afefffebffffeag24/eg10/3ffffbaafffbg17/eg23/ag23/e7g",
  "53/bg40/ag16/eafffffag215/eg23/eg52/bfbbg38/bfff7ffffbffffffffbbg168/bffffffbfffffbg47",
  "/bg29/bg152/afffffbbffbg14/eg31/efffffffffag16/ag35/efefffbbbg17/eg21/aeffffffefffffff",
  "ffabffffffbfffefag41/bg53/bg167/7f7g21/3f3g15/eg29/2g31/bg153/bbffbffbbg14/eeg22/eg23/",
  "effffffafffbfffbg17/7fffffffffbfbg57/3bg18/7g52/bg74/eg11/"]

/-- Packed bitset 51 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask51 : Nat := sunMask% [
  "g20/efffefeg23/eg29/eg15/eg43/3ffffbbb7g26/b3bbfbbbb3g15/bfbg13/bbbfffffff3g21/7ffffff",
  "fffbf3fffbfbf7g26/b7fffffbf3g14/bef3g23/7fbfffbg25/bfffffffff7g10/7g11/7fffbffbfbbf33g",
  "17/7g28/bbg15/76g10/6fffffffffbf3f3fffff7fffffffeg11/bfbfbfff7f7fffffffff2f3g13/afafff",
  "efafffbffeffff76g21/e7g11/7ffffef7ffffffffeff7ffff7g12/7fffffffffeg16/efffffeeg13/7g26",
  "/affe3g34/77ffff77g11/3g13/bfffffefffbfbffffffff7g11/effffffffbfbfffafaabg27/bfbfffbg3",
  "9/efeffffffabg14/eg11/efffffbfb3fffff7ffff77g10/7fffbf7bffff33ffff7fffffffffaff3g20/ef",
  "f7ffffefffefeg22/3ffffffb3ffb7fbg16/7fffb73bfffb3g34/bfffffff7g47/bffff7g11/7fffff3bg5",
  "8/7g142/2g11/3f3g14/efffffb7fbfffbf7g15/efbg15/affffeafbfffffffff6g11/76fffffffffe2fff",
  "fbaffffbfffffeg11/efffffbbfffffbfffff77g28/afffffag10/eeefffffffffeg11/eg17/eg41/eeg34",
  "/eg133/eg17/eg11/77g10/7g11/77ffff77g35/7ffffefffff6g20/bg20/77g10/7fffbf3fffbbfffffff",
  "7ffffffffbffbg21/bf7g21/7g11/bffffbbfbg26/bffbffbbf3g15/7f7g14/bbg13/bg25/bfbg10/b3fff",
  "fff7g11/7fffb33ffbffffffff7fffffffffbg16/bfbg18/7g11/eg10/eg13/7fffff7g15/77fffff77fff",
  "777fffffffff6f7g15/eg17/67fffffffffefeffffffffbeg14/bffeg10/eeffffffffbg20/effbg13/eg1",
  "1/affeg17/6ffffffffbfafffeffbfffbbffffef7fffffffffeg13/7fffff7g10/ag15/afffffefbffffff",
  "efffef6g21/e2ffffbafffff7f7g14/eeg10/bfbg16/2g15/ebffffeeaf7g142/6g10/eg13/7g15/e7g17/",
  "77fffffffffef7g21/ef7ffffefffff7g11/eg129/effffffbb3fffff3g14/eeffffffbbfffb33g38/eefb",
  "fffffbg16/eg10/ag29/eg45/eg11/affeffffeeg20/beefffabffbfbbffbffeg20/bfffffbg17/bg37/"]

/-- Packed bitset 52 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask52 : Nat := sunMask% [
  "g20/efffffeg53/eg15/eg43/3fffffff7g27/7fffbfbb3g41/7g21/7fffffffffbf7fffbfbg35/bfbg15/",
  "eg27/bfffbg46/7g20/bff33g17/7g28/bbg15/7g11/6g41/bg17/6g17/efffffeg11/7g40/ef7g39/eg16",
  "/eg47/afff7g35/7g17/7g19/efffffbg138/eg19/b7fffff7g23/bffffbbg14/eg23/eff7ffffffffeg24",
  "/bffffffb7fff7fbg22/7bfffb3g42/7g273/ag28/eg12/bf7g15/eg17/effffeeg11/eg23/2ffffbbffff",
  "bfffffeg11/effffffbfffffbg35/efffffeg10/eeg10/eg29/eg42/eg34/eg151/eg35/77g73/bg20/7g1",
  "7/3g200/bfbg10/b7ffffff7g16/33ffbg186/eg41/eg29/eg58/bfffffeffbfffbfffffef7fffffffffeg",
  "13/7g32/efffffeffffffffeg33/bafffff7g30/bg16/6g15/eg409/bfffffffbg14/eefffffffbfffffbg",
  "38/eefffffffbg27/ag87/bffeffffeg21/bfefffabfffffbffbffeg20/bfffffbg55/"]

/-- Packed bitset 53 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask53 : Nat := sunMask% [
  "g20/eg29/eg29/eg15/eg86/bbg73/bfffffbfbg53/eg27/bg71/bffbbg46/bg28/eg59/eg17/efffffeg1",
  "59/ag83/bg138/eg11/eg59/eg35/efeg29/bg35/bg316/eg11/bfbg14/eg48/effffeeg11/eg22/efffff",
  "fbffffbfffffeg11/effffffbg70/eg11/eg17/eg42/eg34/eg151/eg83/eg154/bg37/bg73/bg12/bg25/",
  "bffbg79/eg106/eg11/eg29/eg29/eg58/bfffffeffbfffbfffffeg11/eg46/eg14/efffefeg22/effffba",
  "g23/eg12/bg16/eg15/eg402/effffffbbg21/efffffffbfffffbg39/eeg35/eg90/effffeeg20/beefffa",
  "bfffffbffbffeg82/"]

/-- Packed bitset 54 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask54 : Nat := sunMask% [
  "g20/eg29/eg29/eg59/bg35/bbbg79/bfffffbfbg53/eg168/eg10/eg59/eg17/efffffaffffffeg152/ag",
  "83/bg138/eg11/eg38/bg20/eg31/efffeg24/bffffffbg29/bg322/ag28/eg48/efffffag11/eg22/eaff",
  "ffbaffffbfffffeg11/effffffbg47/bg10/eeg10/eg11/eg17/eg42/eg34/eg133/eg255/bbg111/bg38/",
  "bg189/efeg24/bffeg11/effffffffbg20/eg16/eg41/bfffffeffbfffbfffffeg11/eg46/eg20/eg22/af",
  "fffbag53/eg15/effffffeag394/effffffbbg21/efffffffbg46/eg24/eg10/eg29/eg60/effffeeg20/b",
  "eefffabffffbbffbffeg20/bg61/"]

/-- Packed bitset 55 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask55 : Nat := sunMask% [
  "g20/eg59/eg59/3g35/3bbg21/bfbg13/bbbfffffff3g21/7g11/7fffbfbg52/befbg165/76g10/6ffffff",
  "fffbf3g35/7g11/2g15/afafffefafffbffeffff77g41/7g29/7g47/7g26/effeg41/77g11/7g19/eg14/7",
  "g26/ag77/eg44/bffffff7ffff77g16/7bg10/7fffffffffbffbg20/eff7ffffefffeg384/ag28/eg48/af",
  "ffffafbfffffffffeg11/77g10/affffbaffffbfffffeg11/effffffbg11/77g28/efffffbg10/eeg40/eg",
  "41/eeg34/eg133/eg59/7g47/7g41/77g16/7g238/3bg38/bg20/7g131/eg24/bffeg11/eg29/effbg13/e",
  "g11/eg35/effbfffbfffffeg11/eg46/afffffeffffffffeg28/2ffffbafffff7g47/2g15/ebffffeeaf7g",
  "142/6g10/eg13/7g15/eg18/7g10/ef7g21/ef7g10/7g148/bbg21/eeffffffbg46/eg24/eg10/ag29/eg6",
  "0/effffeg23/efffabffffbbffbffeg20/bg23/bg37/"]

/-- Packed bitset 56 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask56 : Nat := sunMask% [
  "ffffffff7g11/eeg10/7g17/eeg20/efefffffeeg48/7fffffffff3bfffbbg28/b3bbg15/bffffbbbbg13/",
  "bbbfffffff3g21/7f7fffffffff7bffbfbg13/7fffffffffeffffbffbg20/beb3g14/bafffffeg143/7f7f",
  "ffffffff6fffffffffbf3f3ffffe7g10/eg16/7f7fefafbfff2eg22/afbfbffeg28/7g35/7g87/abeag27/",
  "beg13/7fffefbffffe7g13/efefffffff7fbffbg28/bfffafeg29/afbg15/afbg27/efffag19/7f7ffffff",
  "fff7ffffbfbffff7f7fffff7g10/bbffbfbbfffffffff7ffffeef3ffbfbg21/eef7ffffeg28/3bfffffbg2",
  "7/b7bg16/bf7g21/bfffffff7g47/bffeg11/effbfffffbg14/effbffeg180/aag27/affbg20/eg24/afff",
  "ffafbg21/7f7fffffffffaffffbaffffbff3ffeg11/afbbffbabbfffffffff7ffffeeg23/affffeff3g33/",
  "bg13/bffeg17/babg15/eaffffeafbg13/ebaffffeafbg142/eg11/eg89/eg48/7g29/7g35/7g21/7g15/b",
  "bbg21/bg30/e2g15/abafffffffffeg32/bffbfbbffbfbg15/bfbfffff3bg23/bg14/bg14/bg137/eg14/a",
  "fffffffffbffefefffffffffeffffffffbg22/ebg13/effffffeffffeg31/aeffafbbfffbbffffefefffff",
  "ffffefag21/efffffbbbg14/afffffffag40/baffffb3g39/eeef7ffa2g15/ebfffffeaf7g143/7fffffff",
  "ffeg13/7fffff7fffffffffefffffeg17/efffffef7g21/ef7g64/bg88/abffffbbg11/efffffffffeaaff",
  "ffbbg14/eeg30/eg24/eg10/2ag18/7fffffffffaeffff2fbg15/afffff6e7g28/eg28/eaffabffffbbffb",
  "ffeg17/bffbg61/"]

/-- Packed bitset 57 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask57 : Nat := sunMask% [
  "g20/eg51/efefffffeeg58/3ffffbbg53/bfbg13/bbbfffffffbg21/7f7fffffffff7fffbfbg52/bef3g16",
  "5/7f7fffffffff6fffffffffbf3f3g33/7f7fffffffff2eg22/afffbffeg152/efeeg46/effffffe7g15/e",
  "fffffff7g37/ag83/ag21/7g14/bfbffffff7g38/eff3ffbg23/eff7ffffeg28/7g55/7g29/7g273/ag52/",
  "eg24/afffffafbg21/7g11/affffbaffffbg36/7ffffeeg23/effffeg50/bg38/eaffffeafbg13/ebaffff",
  "eg145/eg377/bffffbg63/bg14/bg152/bfffffffffbg46/ebg13/eg11/eg31/afffeffffffbbg47/bg15/",
  "afffffffag40/baffffb3g39/eeef7ffa2g15/ebfffffeaf7g153/eg13/7g45/ef7g23/7g159/bbg45/eg3",
  "0/eg24/eg10/2g53/afffff6e7g157/"]

/-- Packed bitset 58 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask58 : Nat := sunMask% [
  "g20/eg29/eg29/eg59/bffffbbg52/bbfbg13/bbbfffffffbg37/bfbg52/befbg15/ag161/eg11/bfbg45/",
  "ag23/affffffeg152/affag28/eg51/bg31/bfffafeg77/efffag36/bfbg23/bbg26/bg31/eg28/bffffff",
  "bg70/bg281/ag28/affbg45/afffffafbg33/affffbaffffbfffffeg11/affffffeg41/affffeg53/eg18/",
  "eg22/eeg22/eg247/eg153/bbg70/bbg45/bffbffffbg15/bfbg213/bfffffffffbffeg11/eg32/bg25/eg",
  "35/effbfffbfffffefefffffffffeg46/ag48/baffffbbg46/aag15/ebfffffeag155/eg29/eg29/eg23/e",
  "g161/bbg11/efffffffffeabg52/eg35/eg29/eg29/eg30/eg28/efffabg11/eg82/"]

/-- Packed bitset 59 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask59 : Nat := sunMask% [
  "g21/eg50/effffffffeg58/7bffffbg47/bfffffbbg14/bg31/7g11/7fffffbg52/bg17/bbg149/7g11/7f",
  "ffffffffbfbg35/7g11/3g23/bffffffeg152/ebfag53/eg14/eg14/bg32/eg83/ag38/bg53/bg29/eg441",
  "/eg30/bg23/7g16/bbffffbg36/7ffffeg29/eg89/ebffffebg15/ebbffffeg523/bffbg50/bg14/bg14/b",
  "g152/eg71/eg11/eg32/efffffffffbbg46/bbbg14/afffffffbg40/bbffffbbg39/eefffffabg15/ebfff",
  "ffebg448/eg66/7g53/bfffff7g159/"]

/-- Packed bitset 60 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask60 : Nat := sunMask% [
  "ffffffffeg21/ef6g24/eg14/efef7g13/efffffefffffffff7g21/7g11/bbffffbffbg42/bbbfbbffbbb7",
  "ffffffbbbffbbb3ffffffbb7g20/7f7fffffffff7f3fbbaffbfb2ffbg20/7g23/ef3ffffffffaffffea2f7",
  "fefafbfeg139/7f7fffffffff6f7fffffffaf3f33g32/7f77ffffffff2ef7ffffffafaeffafafffefaf33b",
  "ffebbg41/7g35/7g72/bbfbg27/bfbg12/7fbbff3bffff7g23/77fffbbbg14/7f7fffffffff3f7fag31/7g",
  "16/ebf77g12/bfbffbaebffffffff7affffbg15/e7g11/7ffbfbfbg25/bfafbg13/aff3g14/efefbffffff",
  "feff3ffffeg64/7g19/77g20/7fffffff77g261/eg10/afbffbag46/afffbg13/aaefffeafffffabbbfffe",
  "g16/7eg10/aafffbaafffbg23/b6bg10/7ffffabg17/affffafffffefbg46/afbbg19/beffbg13/aafffff",
  "ffbfffffffeaffffeaafffeefbffeffbbg147/eg11/eg23/eg14/7feeff7g13/eeffffeg52/bbbffbg19/b",
  "fbfbg12/bfff7fffbbbfffffffbbfffbfffffffffb73g159/bfbbg25/7bg10/7g12/bf7ffffffbfbfffbg1",
  "4/bfbg150/affffbbbffbg20/bg26/bffffffffbfffbebg10/affffbg30/efefffabaffbg37/efffbg13/b",
  "efffafbfffefag23/eg16/bafffebaffbg37/effffffbg15/eaffffeeafbg143/7fffffffffafbffffffff",
  "fbf33g20/effbg10/77ffffffffaf37ffffffffbffbffffffffbf3fffffbbg152/bbffbg26/ag14/eeeg15",
  "/bfbfffbeffffffafffag21/7fffffffffbbbg33/7bg10/7f7fffbffbff3b3fffffffffbfffffff7g40/ab",
  "7bfffffafffb7g21/bg38/ag11/eg11/"]

/-- Packed bitset 61 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask61 : Nat := sunMask% [
  "g90/eg37/7g11/bbg50/bbffbfffbbg15/b3ffffffbg22/7f7g11/3fffbg64/affffff3f7fffbg155/7f7g",
  "11/7g33/7g11/3effffffffafbeg10/bfffbffebg197/7g73/bg65/bg17/ag20/e7g11/7ffbfbg45/bffbg",
  "14/efefffffffffefffffffeg106/7g270/eg10/bfbffbbg46/bg17/abeg10/bbfffffeg17/eg10/bafffb",
  "bag40/7ffffbg18/bffffbfffffefbg87/bg16/eafffffbbfffeefbg225/eg100/bfffffffbbffffffffbb",
  "g175/bg53/bffffffffbfbg18/bg152/ag66/bfffffbg10/ag35/eg66/bffffffbfffefbg41/bg53/bg169",
  "/7g23/7g35/7fffffffffbg11/bg19/bg231/bfffag21/7fffffffffbbbg45/7f7fffffffff3bg10/bffff",
  "fff7g127/eg11/"]

/-- Packed bitset 62 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask62 : Nat := sunMask% [
  "g32/7g39/efeg15/eg49/bfffffbg45/bfbfffffbfbfffffffbbbfffbbbfffffffbg21/7f7fffffffff7ff",
  "fbfbg53/efbffffffffag10/efefffeg139/7f7fffffffff6fffffffffbf3f3g33/7f7fffffffff2efffff",
  "fffafaeffffffffefafffbffeg198/7g11/7g23/7g37/ag83/ag20/e7g14/bfbg45/eff3g26/eff7ffffeg",
  "84/7g303/ag52/eg17/aaeffffefffffafbg22/eg10/affffbaffffbg36/7ffffebg17/ag10/eg50/bg38/",
  "eafffffffbfffffffeaffffebafffeeg288/bg43/7fffbfbfffffffbbg14/7g160/bffbg59/bfbfffbg14/",
  "bg152/afffffffffbg47/bg25/eg35/efffffbbbg40/eg17/befffafbfffefag40/baffffbbg40/effffff",
  "bg15/ebffffeeag145/7fffffffffeg11/bf3g35/7fffffffffaf3fffffffffbg11/bf3g159/bbg45/eg18",
  "/bg11/eg35/bg47/7f7fffbfffff3f3fffffffffbg147/"]

/-- Packed bitset 63 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask63 : Nat := sunMask% [
  "g57/eg32/eg50/bffffbffbg44/bfffffbbfffffffffbbffbbbg30/7g17/bg64/afffffbbfffffbg143/7g",
  "11/7g14/7g32/7ff7ffffffff3fffffffffefbeg10/bffbfffeg43/7g35/7g72/bbg29/bg88/bg70/bg12/",
  "ag38/bfbg27/bfbg33/efbg15/eg85/7g359/bg13/abeg10/bffbg20/7eg15/bbg28/bfbg10/7fffffbg17",
  "/bg10/eg71/bfffbg14/bg15/eafffffbbffffeg207/7g103/bfbfbg31/bfffbg11/bg159/bfbg27/bg23/",
  "bg10/bfffbg14/bg152/ag70/bg12/eg88/bg13/bffffbfbfffffbg41/bg53/bg194/7g23/bg11/7ffffff",
  "ffbg11/bffbg201/eg136/bfffff3bg10/bg147/"]

/-- Packed bitset 64 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask64 : Nat := sunMask% [
  "g30/eg59/eg49/bbg50/bfbfffffbbbg14/bfffffffbg22/7f7g14/bbg55/3g15/3fffffbg155/7fffffff",
  "ffefff7g33/7g11/3fffffffffafbeg10/bfffffffbg199/bfffbg35/bg31/bg65/bg17/bg20/e7g16/bg4",
  "8/bg16/eg124/7g281/bffffbbg65/beg10/bbg23/eg10/bafffbbag40/7fffffbg17/bg10/efbg96/bfff",
  "ffffeffffffbbffffeffffffffbg319/bg17/bg176/bg53/bffffffffbfbg171/ag57/bg14/bg10/bg109/",
  "bfffffbg41/bg53/bg169/7g59/7fffffffffbf3fffffffffbg277/7fffffffffbg49/7fffffffff3b3fff",
  "ffffffbg147/"]

/-- Packed bitset 65 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask65 : Nat := sunMask% [
  "8ff0ff0fb0fffffff01fbffffffff81fb0g13/dfffcfffffff44ff4ff5fb0f44ff4ffffffff4ff0f8ffb0f",
  "f9fb1f80fbff0ffb0fffffff915f1f115b1fffffff5fdb1fffffff115b1g13/dddfdfffffff5f5f5ff77b1",
  "f19fb1f1fdfff157f1f915b1ff95b1f115bff1f5b1fffffff280f2f601a2fffffff315b3ff88eaf654e6g1",
  "3/bf8aafffffff644f7ff40aaf20fa2f2f0fff342a3fa00afff91b3f208aff2ffag130/1f1g13/0f0a4fff",
  "ffff0f1f0g13/9f9a8fffffff4f4effff0f0f0ffa0f2f0fffffffff8f2a0fff0a0f1f3bff0f0a0g127/088",
  "f0f000a0g13/888a8g19/98fa8fffffffcceecff62a2f00fa0f4f4fff9caa8f840a0ffa0b2f000eff0f0b0",
  "fffffff04ff0f0c0a0fffffff1f0aff888aaf010a0g13/9c8a8fffffffccfeeff48a0f00fe0fcfcfff142a",
  "0f802a8ff80a8f111fff0f0b8fffffff200f0f004a0fffffff834a1f999b9g19/988a9fffffff644e4ff40",
  "a0ff0fa0f1f1fffff2a0fa22afff88a0ff00aff4f4e5fffffff180f0f636a2ffffffff98a8ff88a8f898a8",
  "g13/b88a8fffffff6f6e6ffe2aff20fe0f4f4fff1f2a0fc02a0ffc0a0fffffff2f2affffffff115f1f159b",
  "1fffffff111f1ff99b9f111b1g15/9b9fffffffd5df5ff73b7f11fb1f1f3fff55ff5f911b9ff99bff111bg",
  "14/1f1f1f0f8f0fffffff4f4f4fffffff0f2f0g13/df8f8fffffff4f4f4fff0f0f2fff2f8f8fffff2f0faf",
  "0f0fff8f8f4f4fffff4fffffffff8f8f8f8ffa8fffffffafaeaf8faaafcf8a8g13/9f9b9fffffffcfcecff",
  "f9bff8ffaff8fcfff9faa8f8f8e8fff8a8fafaaff8f8acfffffff100f0f90fa0fffffff910affb88a8f190",
  "a2g13/988a8fffffff544e5ffc1a0f10fa1f5f4ffff42a0fd20f0ff80a0f32faff1f1b9fffffff111f9f80",
  "aa8fffffff0f4acf888a8f010ag14/bf8a8fffffff44cecffd9bff00fa8f1f0fff142e8f800a8ffa2aaf22",
  "faff0f0aafffffff100f0f100a0fffffff112a0f9a8a8f1f0a0g13/bb9b9fffffffd44e4ff44efff0faff9",
  "f8fff566e6f900a0ff91b1f100fff1f0f0ffffffff0ff8ff0fa8ffffffff32aaff8fa8g20/88a8ffffffff",
  "44ecff40aaff0fa9ffffffff42a8ff00a8ffefeeff00fffff0f8ffffffff16f1f056a0fffffff216a0f89a",
  "e8f012ag14/99aa8fffffff676e6ff52a0f01fa0f8fafffffffff81aa9ffb2a0f012eff4f6e4g127/20ff3",
  "f50fa2fffffff010f2ffffaaf010a2g13/baaaafffffff6f4e7ff44e6f20faff0f0fff14aaff800a2ff8ca",
  "af021affff0a2g13/4e4e4ffffffff54e4ffccecf454e4g13/dccecfffffffcccecff44e4f45fe4f5fffff",
  "546e4fc5cf5ffc4e4f444effff4e4fffffff888f8f888b8g13/8fcaafb9ae8g13/98aa8fffffffcccecfff",
  "ffff99fbbf8fbfff9faa8ff89acfffffff988fff8f9b8ffffffffd9f9faa8fafffffffa9ffaf8f8f8fabaf",
  "ag13/bfafbfffffffcdcfdffc8f9f8cff8f9f8fffffffff888f8ffc8faf8f8fffcfcfcg13/920a0g15/9a8",
  "f772a2g13/dececfffffffdeeecfff0afff6fe4f1f9fff162b1f920f8ffa0a0fffffff5f5effffffff3fff",
  "1f1fff1fffffff1fffff9fffbf9g17/dfffdfffffff5fff5fffff1f1fff1f1fffff3fff1fbfff1fffff1f1",
  "fffff1fff3fffffffa32f2f333f3fffffff236f2fabafaf232f2g14/bafafffffff676f6ff72f2fffffff2",
  "f2fff373fafb73f3ffb2f2fffffff2fff2fffffffc8afcf40ba4fffffffc3aa5fc8eacf412a6g14/8aacg1",
  "4/c2a4f40fa4f4fffff762a6fc02afff8fa4f402aff4f2a4fffffff20ff0ff00a0g13/8aaa8f090a0g13/9",
  "88a8fffffffcefecff41f0f20faff0f0fff342a0fa00a0ff84a0f022aff0f0a1fffffff5d1f1f59fb1ffff",
  "fffd99b9fffffff511bg15/99b9fffffff5f7f5ff51b1f55ff5f5f1fffd53b1fdf1b9fff1b1f5f1bff5f5f",
  "5fffffff8f0f2f1f0a0fffffff4f4ecfcfcfcf2f2ag14/9f8affffffff4f4e4fffffff0ffa0f0f0fff1f2e",
  "8g10/a0f1f5bff0f0e4fffffff"]

/-- Packed bitset 66 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask66 : Nat := sunMask% [
  "ff0ff0fb0fffffff01fbffffffff01fb0g13/dfffcfffffff44ff4ff5fb0f44ff4ffffffff4ff0f8ffb0ff",
  "9fb1f00fbff0ffb0fffffff115f1f115b1fffffff1f5b1fffffff115b1g13/dddfdfffffff5f5f5ff77b1f",
  "11fb1f1f5fff157b1f915b1ff95b1f115bff1f5b1fffffff200f2f201a2fffffff311b3ff88aaf654e6g13",
  "/bf8aafffffff644f7ff40a2f20fa2f2f0fff342a3fa00afff91b3f200aff2ffag130/1f1g13/0f0a4ffff",
  "fff0f1f0g13/9f9a8fffffff4f4effff0f0f0ffa0f2f0fffffffff8f2a0fff0a0f1f3bff0f0a0g127/000f",
  "0f000a0g13/888a8g19/98fa8fffffffcceecff62a2f00fa0f4f4fff9caa8f800a0ffa0b2f000aff0f0b0f",
  "ffffff00ff0f000a0fffffff1f0aff888aaf010a0g13/988a8fffffffccfeeff40a0f00fa0fcfcfff142a0",
  "f802a0ff80a0f111bff0f0b0fffffff200f0f000a0fffffff030a1f999b9g19/988a9fffffff644e4ff40a",
  "0ff0fa0f1f1fffff2a0fa22afff80a0ff00aff4f4e5fffffff100f0f232a2ffffffff98a8ff88a8f898a8g",
  "13/b88a8fffffff6f6e6ff62aff20fa0f4f4fff1f2a0f802a0ff80a0fffffff2f2affffffff111f1f111b1",
  "fffffff111b1ff99b9f111b1g15/9b9fffffff555f5ff73b7f11fb1f1f3fff55ff5f911b1ff99bff111bg1",
  "4/1f1f1f0f0f0fffffff4f4f4fffffff0f2f0g13/9f8f8fffffff4f4f4fff0f0f2fff2f8f8fffff2f0faf0",
  "f0fff8f8f4f4fffff4fffffffff8f8f8f8ffa8fffffffafaaaf8faaaf8f8a8g13/9f9b9fffffffcfcecfff",
  "9bff8ffaff8f8fff9faa8f8f8a8fff8a8fafaaff8f8acfffffff100f0f10fa0fffffff110affb88a8f110a",
  "2g13/988a8fffffff544e5ff41a0f10fa1f5f4ffff42a0f920f0ff80a0f32faff1f1b1fffffff111f9f002",
  "a8fffffff0f0acf888a8f010ag14/bf8a8fffffff444ecffd9bff00fa8f1f0fff142a8f800a8ffa2aaf22f",
  "aff0f0aafffffff100f0f100a0fffffff112a0f9a8a8f1f0a0g13/bb9b9fffffff544e4ff44efff0faff9f",
  "8fff566e6f900a0ff91b1f100fff1f0f0ffffffff0ff8ff0fa8ffffffff32aaff8fa8g20/88a8ffffffff4",
  "4ecff40aaff0fa9ffffffff42a8ff00a8ffefeeff00fffff0f8ffffffff12f1f012a0fffffff212a0f89aa",
  "8f012ag14/99aa8fffffff676e6ff52a0f01fa0f0f2fffffffff812a1ffb2a0f012eff4f6e4g127/20ff3f",
  "10fa2fffffff010f2ffffaaf010a2g13/baaaafffffff6f4e7ff44e6f20faff0f0fff142aff800a2ff88aa",
  "f021affff0a2g13/464e4ffffffff54e4ffccecf454e4g13/dccecfffffffcccecff44e4f45fe4f5fffff5",
  "46e4fc54f5ffc4e4f444effff4e4fffffff888f8f888b8g13/8f8aafb9aa8g13/98aa8fffffffcccecffff",
  "fff99fbbf8fbfff9faa8ff89acfffffff988fff8f9b8ffffffff99f9faa8fafffffffa9ffaf8f8f8fabafa",
  "g13/bfafbfffffffcdcfdffc8f9f88ff8f9f8fffffffff888f8ff88faf8f8fffcfcfcg13/120a0g15/9a8f",
  "332a2g13/dececfffffffdeeecfff0afff6fe4f1f1fff162b1f920f0ffa0a0fffffff5f5effffffff3fff1",
  "f1fff1fffffff1fffff9fffbf9g17/dfffdfffffff5fff5fffff1f1fff1f1fffff3fff1fbfff1fffff1f1f",
  "ffff1fff3fffffff232f2f333f3fffffff232f2fabafaf232f2g13/bbafafffffff676f6ff72f2fffffff2",
  "f2fff373f2fb33f3ffb2f2fffffff2fff2fffffffc8afcf403a4fffffff432a5fc8aacf412a6g14/8aacg1",
  "4/42a4f40fa4f4fffff762a6fc02afff8fa4f402aff4f2a4fffffff20ff0ff00a0g13/8aaa8f010a0g13/9",
  "88a8fffffffcefecff41f0f20faff0f0fff342a0fa00a0ff80a0f022aff0f0a1fffffff511f1f51fb1ffff",
  "fffd99b9fffffff511bg15/99b9fffffff5f7f5ff51b1f55ff5f5f1fff553b1fdf1b1fff1b1f5f1bff5f5f",
  "5fffffff0f0f2f1f0a0fffffff4f4e4fcfcfcf2f2ag14/9f8affffffff4f4e4fffffff0ffa0f0f0fff1f2a",
  "0g10/a0f1f1bff0f0e4fffffff"]

/-- Packed bitset 67 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask67 : Nat := sunMask% [
  "g31/7ffeg25/7fffeg38/effffffffeg14/ddg22/5ff7g14/dg17/77fffffffff7fffff7f7ffff5ff7ffff",
  "fffffdg21/eefeeg16/eeg23/efffffffe6fffff6ffeg14/7ffffe6g11/effffeg165/eg25/6fdfffff5f6",
  "fffffffff7fffffffffef7f6g13/7f7f7g253/eg24/7g52/77fffff6g36/dfeg14/ddg22/cg10/e4dffff4",
  "df6g17/7fe67g11/dfff6f5f7g134/ddg16/ddffff7g29/5dfffff7g15/75fffff55g11/dg141/efffeg13",
  "/effeeg33/dfffffdg21/efffeg17/eg14/cfeg23/eg33/cfeffffffff7ffffff5fffff6g13/eff7g17/ee",
  "feeg10/eeffffffffdfeg18/efffffffeeg23/dfffffcdfeg13/efffeg14/cdeeg11/effefeg33/45feff4",
  "5eg14/777f7ff45feg15/5g16/dfeg11/eeffdfeg21/dffeffffffff55ffff55feg21/dg11/dfffffffeg1",
  "4/dg17/dg34/777ffff57f7g20/5g16/7f7f7g134/cfeeg11/eg37/7ffffffcg10/7fffff75fffff4ff6ff",
  "ffffffefeffffffeg14/edeeg14/cdefff7ff6g26/cdffffcdeeg13/777f7ff5df7ffffffffddeffffff6g",
  "254/efeeg38/effeg11/effffeg21/effeg169/efffefffff6g17/efffffff7f7fffffffefffffff7fffff",
  "7f7fffff7f7g13/7fff7g16/eeg41/eg17/6fffffff7fffff7fff7feg17/7fff7g255/dg17/dffffffeg28",
  "/dg15/7g31/dfffffffff"]

/-- Packed bitset 68 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask68 : Nat := sunMask% [
  "g169/dg18/7g17/7ffff5ff7fffffffffdg22/eg44/eg255/dg23/7f6g15/7f7g338/eg275/dg18/dg41/7",
  "g16/dfffff55g11/dg203/dg58/cg77/dfffff6g13/eg141/cdg59/5g17/7ffff4g18/5g16/dg17/dg23/d",
  "g18/5g23/dg11/dfffffffeg32/dg42/7g178/cg77/dfffff4ff6ffffffffefeffffffeg14/edfeg14/ddg",
  "41/dg17/7f7ff5df7g10/effffff7g254/effeg38/effeg38/effeg275/eg41/eg427/"]

/-- Packed bitset 69 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask69 : Nat := sunMask% [
  "g188/7g15/7f7g61/eg23/eg14/effeg20/eg11/effffeg201/6g37/7f7f7g253/eg77/7ffffffeg514/ef",
  "ffeg176/eg23/eg13/eg20/efffeg11/eg29/eg38/eg16/efffeg32/eg41/e7g15/7f7ffffeg18/7g36/eg",
  "40/7feg41/eg75/7g39/7g141/eg11/eg44/eg23/eg11/efeffffffeg416/eg41/eg218/eg13/7f7g21/7g",
  "21/eg41/eg31/7g395/"]

/-- Packed bitset 70 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask70 : Nat := sunMask% [
  "g34/eg77/eg74/77g17/7g43/eg41/effffffff6g23/7g17/eg204/7g11/7g364/7g101/7ff7g41/7g377/",
  "eg101/eg16/eg23/eg33/efeg15/7g19/eg23/eeg10/eeg10/eg18/effffffffeg50/eg68/67ffff67g16/",
  "77g23/7g31/eg39/7ffff77g43/eg68/77ffff77g180/eg57/eg17/7g26/eg641/6g17/eg33/7g25/7g77/",
  "7g17/7g391/"]

/-- Packed bitset 71 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask71 : Nat := sunMask% [
  "g127/ddg58/7g18/7g17/dg22/eg44/eg14/eg17/7g17/eg228/7g352/7g44/eg56/4g44/7g377/eg116/c",
  "feg57/cfeg15/5g19/eg21/efeeg10/eeg29/eg39/dg19/eg14/cdeeg11/eg44/4feg15/77g23/5g31/eg4",
  "4/7g44/eg74/5g179/cfeg57/eg17/5g17/efeffffffeg14/efeeg56/efeg15/77g18/effffff6g256/eeg",
  "41/eg16/eg282/7g17/eg41/eg427/"]

/-- Packed bitset 72 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask72 : Nat := sunMask% [
  "fffffff3ff3fffffff7g11/effb7g25/eefffff7ff7f76ff7g16/bffffff7feffbff6ffb3g13/7f7f7ffff",
  "fff7g41/7f7f7fffffffbbffbfbfffff7f7f7fb3fbffff7f7ffffbff3ffbbg14/3ff7fffffff3fff3g37/6",
  "eg16/afffff77fffff6ffffffff7feeffff2g149/7f6f7fffffff2f3f3g25/6f6fffff6f7f3fffffaf2fff",
  "ffffffbfffffffef7fffffff3f7f3g253/2g11/3fffffbg24/eg10/eefffff6fffff2ffffefffff77ffffb",
  "ag16/6g21/3fffffffbf7f3fbffbg36/7ff77f7ff3ff3fff3fffffff7fbffbffffff7fffbbff7fff7g376/",
  "eg16/aaffffag29/eg17/eg12/effffeeffffaaffffebg14/b3feffffffffbf2eg10/2ag15/eg10/7f7fff",
  "ff7eff32ffffff7ffff77ffff2fffffe6ffffffaff3f7g15/e3afbfffffff6feg10/babg26/6eeg17/bfff",
  "77fffff2fbfffeg10/6febbg13/bbbfffffffff3f3fffbfbfff3g30/e6ffff66ffff2ffffbfafff777fffb",
  "2ffffff7ffffeafff3f6g16/7feg10/6efffffeg34/6ffff66efff6g19/efffefeg10/6g15/37g10/3f7f3",
  "fffbfffbbfbg33/77fff33ff3fbfbfffffffffbbfbg14/7f7f7g133/73fe3fffffff3faf7ffffeff3bfa3g",
  "14/eefffffffff7f6f7ffeefffffffffbfffff77fffff3fafffeeefffebaffff6abg134/bffbg13/affaff",
  "bbfebg14/eg10/eeg16/ag12/afag14/afffbg135/ag17/bfffffeg16/eg12/efffffeffffeffffffbg10/",
  "afffffeg28/7g53/7g11/7g53/337fbfffffffafefffffffff2bffbg15/efffffffff6f6g15/af2fff777f",
  "ffb7ffffff6fffffffff3fffbg37/7f7g35/7fff7g54/3ff3g13/efffff2bg17/eg10/eefffffeff7f76ff",
  "ffafffff77ff7ff6ffffffff7fffffff2fff3g17/3fffffffffbfbfffffff7b3bg26/7ffffff77f7f77ff7",
  "fff3ffff77f7ffffbffff7f7fffffffff7g15/7g17/efffff2fbag26/eg17/afbg27/2ffeffffffff"]

/-- Packed bitset 73 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask73 : Nat := sunMask% [
  "g300/eeg29/eg11/effffeg161/eg29/eg305/eg84/eg613/eg35/eg11/eg57/eg13/eg20/eg53/eeg29/e",
  "g16/eg72/eg29/eg49/efffffeg359/eg75/efefffffeg417/eg41/eg412/efffffeg29/eeg46/eg164/eg",
  "77/effffffff"]

/-- Packed bitset 74 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask74 : Nat := sunMask% [
  "g193/bffbg13/bbfbg33/bg52/eeg29/eg10/eeffffag161/eg29/efeg27/bfffffffefffffffffbg257/a",
  "g66/ag16/bbg535/bg70/eeffffeeg21/bg24/eeg15/eg23/ag17/afffffeeffffffeg20/ebg10/eg13/eg",
  "27/eeeg28/afbfffeg169/eg34/eg10/eg23/eg12/eg85/bg13/bffbg153/bg83/bfbg17/bbg134/bg19/e",
  "fffffeg15/eg41/ag156/ag17/bg35/eg10/eg17/bfffffeg148/bbg10/eg71/bg17/bfffbg151/efffffe",
  "g18/eg11/eg11/eg17/eg16/afffbg151/effffffffeg26/eg47/effeffffffff"]

/-- Packed bitset 75 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask75 : Nat := sunMask% [
  "g10/7g23/7g65/7g25/7f7f7g49/7f7f7ffffffffbffbg21/7f7ffffbffffffbg17/7g49/eeg29/effffff",
  "ff7fefffffag151/7f7fffffff7fff7g25/ef7g17/3fffffffffbg17/bfffbg253/6g17/bg36/eg11/bg16",
  "/bg39/7g11/7fbffbg36/7g11/bg13/bfffffffff7g388/eg83/eg10/bag23/eg10/3g28/eg23/bg17/ag1",
  "3/ag20/eg53/eeg29/ag16/effbbg323/bg13/bbg158/7g19/7fff7g25/7f7f7g46/bg152/ag24/eg10/eg",
  "30/ag16/ag157/bg53/bg165/7g55/7g17/3fffffffffbg21/bg37/7g113/eg24/eg11/eg46/afffbg17/7",
  "fffffffffbfbfffffff7g29/7g19/7g19/7g79/eg47/eg11/"]

/-- Packed bitset 76 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask76 : Nat := sunMask% [
  "g33/bg94/7f7g65/bg53/7g50/eg29/eg168/7g13/7g33/7g11/7g409/7g11/7ffffbg39/7ff7ff7ffbg42",
  "9/bg102/eg58/7ffff7g17/eg13/eg75/eg29/eg48/7fffffbg34/e7ffff77g11/bg59/7g41/7ffff77fff",
  "f7g68/7fffbffffffbg33/7ffffffffbfffbg168/e7g11/7g89/bg176/eg11/eg29/eg20/bg429/7g17/7g",
  "31/bg257/7fffffffffbfbg10/bg33/77f7g82/ag86/"]

/-- Packed bitset 77 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask77 : Nat := sunMask% [
  "7fff7fffff7g19/efff7g25/eg11/7g17/eg17/eg11/bfffff7f7f7g10/b3g37/7f7f7fff7f7fbbfbbg21/",
  "7b3ffffbffffffbg11/3ff77f7g14/bffffefff7g25/e67g17/7fffffffffafffffff7f3fffffffag133/3",
  "fbg15/3f7fffffff6fff7g25/ef7fffff7g11/3fffffffffafbeffffbbbfffbbffaffabg127/3fff3g62/7",
  "ff7f33ffbg13/bfbffffb3f3g11/bfffffff7fff7f6f7g11/3fffbfbg33/eeg11/bg16/bfbffffbbffffff",
  "fffag15/3f6ffe7g11/7fbbfbg32/6fff7ff7ff7ff7fbbg13/affeffffff3ffeffffeffeffffffff7f7f7f",
  "777f7g49/7f7f7fffffff7fffffff7g17/7g265/bffffeg16/bg48/bg16/beffffbbbfffbafffffeg15/7f",
  "eg10/3afffbfag40/7ffff3fbg16/bffffbfbfffefag20/eg14/bg38/eeg30/bffffbbfffeefbffeffbg10",
  "/7fff777g11/7g40/67ffff77g29/7ffffeg36/7g46/77ffff7g52/7fff7g11/3ffbbfff77g29/7fffff7f",
  "fff37fbbfffbfffffffffbfbg147/bfff3fffff7g16/bg34/7f7g34/bbg10/bbg127/bfffbg19/ag35/eeg",
  "46/afffbg11/bg17/bfeg55/bg11/bfffffbfbfefbfffeg37/bg53/bg11/bffffffbbg145/7fff7g20/7ff",
  "7g27/7f7ff77f7fffffffff3fffffffffbfbg19/bg14/7ff7g19/7fff7g35/7g29/7g139/7f3f3f7fff7ff",
  "fffffffbbbfffffff77g28/7f7f7ff77f7fffffffff7g11/bfffff3b7g40/effffffffeffeg26/eg47/eg1",
  "1/"]

/-- Packed bitset 78 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask78 : Nat := sunMask% [
  "g130/7g116/7ff7g50/6g38/7g159/7f7g11/7g33/7g11/7g408/e7g11/7g44/7ff7ff7g19/effffff7ffe",
  "g385/eg119/eg58/7ffff7g31/eg75/eg65/77g11/7g40/67ffff77g34/eg36/7g46/77ffff7g56/7g11/7",
  "g38/7fffff7fffff7g228/7g238/eg428/7g20/7ff7g27/7g17/7g289/7g20/7g30/7ffff77g29/7f7g52/",
  "eg86/"]

/-- Packed bitset 79 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask79 : Nat := sunMask% [
  "g34/7g95/7g89/7g27/7f7g87/7f7g159/7f7g11/7g33/7g11/7g12/eg395/e7g11/7g70/effffff7ffeff",
  "fffffeg377/eg83/eg11/efffffeg17/eg10/7eg46/7g36/eg117/eg1226/7g59/7g299/7g57/7f7ffffff",
  "fff7g19/7g139/"]

/-- Packed bitset 80 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask80 : Nat := sunMask% [
  "7fff7g25/efff7g37/7g17/eg35/7g120/77f7g69/7g19/7g141/7g17/7f7fffffffefff7g33/7g11/7fff",
  "ffffffeffeg266/7fff7f7f7g11/7g103/7f6ffe7g11/7g70/effffff7g25/777f7g61/7g25/7g270/eg11",
  "9/eg58/7g34/efeg20/eg95/eeg209/7g76/77g35/7fffff7g628/eg263/7fff7g59/7g289/7f7f7fffff7",
  "g56/7ff7fffffffff7g19/7g40/effffffffeg89/"]

/-- Packed bitset 81 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask81 : Nat := sunMask% [
  "g320/7g19/7g173/7g33/7g11/7g12/eg456/7g22/effffff7g567/7g34/efeg117/eg83/77g34/eg89/7g",
  "77/7g35/7fffff7g956/7g119/7g236/7g85/eg86/"]

/-- Packed bitset 82 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask82 : Nat := sunMask% [
  "g31/7ffeg26/efffff7fffff7g38/eg38/7ff7g35/7g14/77g11/7g31/eg20/7g29/67ffffeg12/7ffff67",
  "g11/7f7ffeg216/7g340/effeg20/6ffeg21/7feg16/eeg10/eg39/6fffff6fe7ff7g19/effffff7ffefef",
  "fffff7g376/eeg53/eg22/eeg23/eg16/eeg56/efe7ff7g11/77g13/7ffefeg23/eeg10/eeg10/eg27/eg2",
  "3/efeeffffeg18/eg16/eg51/67ffff6feg15/67eg12/7fffffffff7g31/eg50/7g38/eg38/7g29/7fffff",
  "7fffff7g38/7g136/eg52/7ffffefffff7g11/6g26/eg16/eeg23/eg32/efeg15/efeg15/efeffffffeg25",
  "6/eg54/effffeg204/6g45/7fffffffefffffffff7f7g11/7g77/7ff7g11/7g26/7g158/7g35/7g172/"]

/-- Packed bitset 83 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask83 : Nat := sunMask% [
  "g67/7g44/eg41/7g51/7g94/6fffffeg17/7g17/eg557/effeg20/7g24/7g70/6fffff6ff7g473/eg47/eg",
  "74/eg17/7g19/eg35/eeg38/eg50/eg68/67ffff6g17/77g23/7g31/eg89/eg68/7fffff7g44/7g194/eg1",
  "7/7g26/eg112/effffffeg311/eg209/7g77/7g77/7g14/7g26/7g194/7g172/"]

/-- Packed bitset 84 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask84 : Nat := sunMask% [
  "g34/eg77/eg92/7g44/eg50/6fffffeg17/7g17/eg216/7g340/eg23/7g43/eeg10/eg45/6ff7ff7g38/7g",
  "377/eg53/eg47/eg16/eg57/efffff7g11/7g19/eg24/eg50/eg50/eg68/67ffff6g17/77g23/7g31/eg50",
  "/7g38/eg68/7fffff7fffff7g38/7g136/eg57/eg17/7g26/eg431/eg209/6g45/7g31/7g77/7g14/7g185",
  "/7g35/7g172/"]

/-- Packed bitset 85 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask85 : Nat := sunMask% [
  "g34/eg155/7g14/7g95/67ffffeg17/e7g13/7g219/7g340/effeg20/6ffeg21/7g30/eg48/7ff7g19/eff",
  "ffff7ffefeffffff7g431/eg23/eg117/7g18/eg75/eg23/effeg92/67ffff6g17/67g23/7g31/eg50/7g7",
  "7/7g35/7fffff7g228/7g481/eg209/6g77/7g77/7g200/7g35/7g172/"]

/-- Packed bitset 86 in the quad geo6r04neg y certificate. -/
noncomputable def certificateQuadGeo6R04NegYMask86 : Nat := sunMask% [
  "g31/7g35/7g86/7g116/7g29/6fffffeg17/eg17/eg216/7g340/effeg20/effeg21/7g30/eg39/6ffffff",
  "ff7g473/eg141/7g18/eg35/eg39/eg23/efeeg92/67ffff6g17/e7eg22/7g31/eg164/7fffff7g38/7g19",
  "4/efffff7g11/eg121/eg336/eg209/7g77/7g77/7g41/7g194/7g172/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R04NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R04NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R04NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R04NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R04NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R04NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R04NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R04NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R04NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R04NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R04NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R04NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R04NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R04NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R04NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R04NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R04NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R04NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R04NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R04NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R04NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R04NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R04NegYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R04NegYMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R04NegYMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R04NegYMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R04NegYMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R04NegYMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R04NegYMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R04NegYMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R04NegYMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R04NegYMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R04NegYMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R04NegYMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R04NegYMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R04NegYMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R04NegYMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R04NegYMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R04NegYMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R04NegYMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R04NegYMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R04NegYMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R04NegYMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R04NegYMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R04NegYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R04NegYMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R04NegYMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R04NegYMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R04NegYMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R04NegYMask49
private noncomputable def m48 : Nat := certificateQuadGeo6R04NegYMask50
private noncomputable def m49 : Nat := certificateQuadGeo6R04NegYMask51
private noncomputable def m50 : Nat := certificateQuadGeo6R04NegYMask52
private noncomputable def m51 : Nat := certificateQuadGeo6R04NegYMask53
private noncomputable def m52 : Nat := certificateQuadGeo6R04NegYMask54
private noncomputable def m53 : Nat := certificateQuadGeo6R04NegYMask55
private noncomputable def m54 : Nat := certificateQuadGeo6R04NegYMask56
private noncomputable def m55 : Nat := certificateQuadGeo6R04NegYMask57
private noncomputable def m56 : Nat := certificateQuadGeo6R04NegYMask58
private noncomputable def m57 : Nat := (sunMask% ["g3600/"])
private noncomputable def m58 : Nat := certificateQuadGeo6R04NegYMask59
private noncomputable def m59 : Nat := certificateQuadGeo6R04NegYMask60
private noncomputable def m60 : Nat := certificateQuadGeo6R04NegYMask61
private noncomputable def m61 : Nat := certificateQuadGeo6R04NegYMask62
private noncomputable def m62 : Nat := certificateQuadGeo6R04NegYMask63
private noncomputable def m63 : Nat := certificateQuadGeo6R04NegYMask64
private noncomputable def m64 : Nat := certificateQuadGeo6R04NegYMask65
private noncomputable def m64c0 : Nat := certificateQuadGeo6R04NegYMask66
private noncomputable def m65 : Nat := certificateQuadGeo6R04NegYMask67
private noncomputable def m66 : Nat := certificateQuadGeo6R04NegYMask68
private noncomputable def m67 : Nat := certificateQuadGeo6R04NegYMask69
private noncomputable def m68 : Nat := certificateQuadGeo6R04NegYMask70
private noncomputable def m69 : Nat := certificateQuadGeo6R04NegYMask71
private noncomputable def m70 : Nat := certificateQuadGeo6R04NegYMask72
private noncomputable def m71 : Nat := certificateQuadGeo6R04NegYMask73
private noncomputable def m72 : Nat := certificateQuadGeo6R04NegYMask74
private noncomputable def m73 : Nat := certificateQuadGeo6R04NegYMask75
private noncomputable def m74 : Nat := certificateQuadGeo6R04NegYMask76
private noncomputable def m75 : Nat := certificateQuadGeo6R04NegYMask77
private noncomputable def m76 : Nat := certificateQuadGeo6R04NegYMask78
private noncomputable def m77 : Nat := certificateQuadGeo6R04NegYMask79
private noncomputable def m78 : Nat := certificateQuadGeo6R04NegYMask80
private noncomputable def m79 : Nat := certificateQuadGeo6R04NegYMask81
private noncomputable def m80 : Nat := certificateQuadGeo6R04NegYMask82
private noncomputable def m81 : Nat := certificateQuadGeo6R04NegYMask83
private noncomputable def m82 : Nat := certificateQuadGeo6R04NegYMask84
private noncomputable def m83 : Nat := certificateQuadGeo6R04NegYMask85
private noncomputable def m84 : Nat := certificateQuadGeo6R04NegYMask86

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [41, 9083, 27469, 40264, 50680, 82045, 63103, 52911, 9126, 37829, 37277, 22397, 87, 9164, 128,
    29875, 63139, 119877, 9311, 22495, 129397, 100720, 22781, 22820, 281, 38277, 54915, 234, 9386,
    75784, 127295, 242816, 119960, 48279, 27632, 27673, 75700, 55336, 53937, 50233, 113812, 27624,
    252539, 91515, 89233, 184802, 34227, 188619, 158897, 197572, 274753, 120151, 262240, 63714,
    22878, 114076, 63425, 183234, 163287, 243008, 219496, 302061, 27968, 41015, 243086, 56209,
    104946, 63945, 56675, 81050, 242223, 120551, 1221, 55991, 41190, 127990, 235668, 221484,
    226033, 91733, 185162, 34329, 120456, 41143, 91689, 120299, 76494, 231380, 262668, 10447,
    257057, 64381, 85390, 197643, 86924, 98489, 223548, 81056, 250446, 231718, 120510, 82363,
    250423, 215204, 316177, 226144, 23517, 241157, 33702, 1551, 64627, 76561, 1649, 1440, 225843,
    260796, 51421, 219782, 231448, 66572, 173446, 102667, 247060, 3243, 2205, 210616, 294859,
    117908, 104651, 82597, 25158, 196277, 137687, 271300, 202560, 2664, 164994, 121027, 41684,
    65950, 102901, 215727, 54098, 92208, 252325, 31909, 57048, 81306, 121126, 202507, 191634,
    112179, 112200, 57934, 102680, 12040, 34981, 4436, 226897, 230924, 115215, 51997, 138602,
    278692, 306013, 278720, 144572, 12771, 110273, 278600, 34933, 23753, 224073, 251131, 237949,
    89987, 242012, 128045, 98564, 183060, 36170, 251151, 190109, 284560, 56888, 147140, 200828,
    152015, 201623, 30463, 188705, 121155, 137569, 112300, 48714, 104763, 25478, 185645, 111188,
    222391, 110008, 114465, 112589, 147563, 122141, 77520, 121648, 86337, 12633, 185993, 300131,
    163529, 33968, 200780, 186241, 101287, 13455, 92394, 57357, 57430, 43841, 206461, 159556,
    215894, 53183, 43581, 111687, 134296, 128508, 129649, 302635, 42786, 162552, 284615, 81628,
    66433, 115631, 4334, 66462, 58675, 215603, 28797, 155653, 102822, 53067, 25133, 210111,
    137463, 2496, 1997, 120804, 166160, 12533, 305014, 207403, 15205, 106028, 138075, 163515,
    176620, 202666, 14601, 243612, 101298, 183324, 267507, 106316, 225138, 210002, 211990, 59068,
    106814, 67413, 12917, 297521, 210249, 93466, 135382, 14139, 112500, 82485, 247320, 25203,
    2717, 198181, 340903, 163151, 207419, 294979, 13360, 25726, 287272, 68356, 68379, 226971,
    77827, 251180, 37475, 68901, 159771, 303942, 115738, 252396, 356588, 258208, 177709, 356600,
    26043, 227165, 87722, 296942, 321670, 328578, 139273, 249620, 211633, 139305, 266146, 356616,
    296513, 189276, 178012, 69565, 190489, 263110, 331908, 69605, 345796, 216479, 167036, 263663,
    167068, 84465, 244276, 5250, 270395, 257150, 356625, 116322, 107327, 334403, 202811, 276651,
    233352, 356655, 349128, 352472, 349422, 84533, 304144, 139729, 319397, 195656, 329905, 227498,
    300825, 272628, 312162, 167719, 300388, 116995, 268078, 272403, 247858, 123371, 95028, 356671,
    264154, 86733, 333980, 289374, 289378, 291662, 254217, 103173, 313979, 59458, 59494, 123466,
    71157, 356677, 99283, 132729, 274633, 209877, 190739, 351915, 261578, 240636, 268320, 322309,
    88633, 157472, 26344, 335695, 157490, 45314, 310780, 276860, 322340, 317062, 268421, 29522,
    264266, 341944, 196431, 7116, 239096, 7205, 356695, 344520, 259609, 254443, 7275, 168003,
    189589, 335757, 319613, 60489, 153063, 337232, 204835, 249919, 205792, 271958, 60654, 158359,
    337306, 351768, 324731, 356709, 7959, 252093, 345634, 228927, 8229, 280778, 242546, 163265,
    234233, 330042, 280842, 168857, 168936, 257521, 130779, 73179, 266355, 292347, 196510]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [283973, 282301, 298930, 61574, 61646, 184103, 338412, 284782, 284157, 141820, 278961, 194477,
    296080, 214755, 311489, 180182, 299057, 274252, 141896, 195987, 126181, 241924, 269540, 33319,
    108001, 180353, 117248, 201117, 126242, 113362, 189823, 345712, 314971, 264788, 252236,
    356727, 142203, 292790, 20807, 348945, 348500, 329854, 108413, 208817, 323284, 308457, 117369,
    225558, 344946, 242762, 239976, 200702, 49342, 47647, 356742, 219076, 335148, 274423, 130943,
    304857, 108917, 321338, 74773, 321380, 352048, 21926, 48137, 346652, 49433, 172697, 229946,
    221408, 54544, 337501, 219389]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [37173, 55, 54796, 29814, 22329, 29843, 91379, 52716, 48148, 54814, 100783, 33579, 27910, 27597,
    22355, 235478, 129939, 33567, 119921, 235651, 22576, 23213, 75658, 201521, 34758, 75469,
    22649, 75680, 83163, 34748, 50754, 214809, 169988, 88420, 27929, 63258, 127201, 35527, 626,
    41079, 9746, 54894, 27581, 63523, 240171, 297197, 170149, 127094, 119969, 38291, 40855, 304,
    55014, 170987, 1558, 154154, 99603, 240204, 103384, 261604, 295, 80335, 77941, 159335, 28382,
    10877, 251586, 22912, 28712, 103917, 160527, 234851, 109580, 248896, 202546, 54582, 27903,
    111996, 223608, 164591, 10812, 183851, 202436, 152904, 65455, 147799, 36261, 234876, 2142,
    105083, 63920, 131121, 104475, 10286, 28440, 145523, 181362, 34902, 161558, 134902, 176444,
    42026, 349950, 42035, 3298, 241673, 28945, 56436, 53365, 165546, 147535, 232639, 226864,
    33962, 186014, 51910, 43805, 252914, 260768, 176947, 87277, 211928, 137889, 153981, 58639,
    315146, 67526, 25994, 219909, 64027, 99705, 51176, 85899, 1196, 1292, 89708, 28811, 155863,
    2301, 80855, 262261, 287114, 222505, 28939, 130468, 276372, 197413, 38986, 240365, 54518,
    162754, 163567, 92899, 222319, 293894, 290873, 152075, 58144, 13382, 12668, 201685, 222470,
    84235, 262549, 162425, 320564, 303806, 300248, 110336, 122828, 210134, 25052, 57623, 68989,
    115880, 267732, 244072, 356756, 100454, 285499, 216416, 139559, 116416, 157176, 256552,
    254077, 82863, 296575, 252033, 309497, 275146, 356774, 228823, 60591, 295898, 96485, 8088,
    282091, 18996, 163951, 19268, 279533, 86225, 324636, 294555, 304600, 174999, 305153, 303710,
    8950, 292652, 230785, 141866, 205295, 329634, 97479, 79937, 108051, 62326, 325799, 200669,
    251477, 142211, 314376, 21097, 272193, 21286, 33452, 322912]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [88360, 22266, 75422, 98406, 34187, 214703, 100651, 88851, 106, 226019, 738, 164313, 23502,
    23713, 235741, 181506, 22282, 136707, 173258, 111653, 76740, 190258, 121891, 192532, 326913,
    274467]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [88360, 8, 22282, 82022, 34170, 106, 40910, 102515, 88851, 160922, 55711, 76415, 738, 347412,
    352848, 5516, 293734]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [88360, 8, 22282, 27434, 82022, 75422, 34170, 37302, 106, 88851, 10009, 1378, 23888, 114525,
    306236]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [88360, 22266, 82022, 75422, 98406, 27434, 100651, 88851, 166772, 22382, 221459, 235741, 181506,
    198, 28721, 219642, 104638, 165250, 184207, 173258, 326913, 274467]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [8, 37173, 246894, 22282, 22329, 106, 54796, 29843, 27597, 52746, 235651, 129939, 100783, 22355,
    22649, 63258, 40910, 235962, 626, 127274, 34170, 63484, 34432, 75807, 63523, 33567, 27581,
    75658, 88420, 297197, 40855, 103917, 738, 83163, 31076, 38291, 10877, 160527, 345738, 201540,
    190017, 31442, 34902, 260746, 164591, 243107, 56362, 42223, 48354, 31797, 170987, 154154,
    27903, 111996, 134096, 226372, 183586, 234876, 160922, 1378, 55711, 28382, 248896, 99705,
    202546, 28440, 1196, 1292, 109978, 80855, 222505, 28945, 293839, 65439, 295150, 152904,
    276372, 307536, 152075, 67035, 165954, 123315, 63920, 28811, 191656, 184674, 232679, 261834,
    241675, 130468, 236677, 131108, 53371, 130483, 162754, 185963, 222319, 147535, 128246, 293894,
    25617, 232639, 36261, 58144, 144924, 252914, 13382, 250469, 143364, 80725, 43435, 251622,
    112478, 12668, 201685, 84235, 211867, 200300, 25734, 106359, 4039, 34014, 53236, 58577, 59126,
    303896, 216217, 317451, 139090, 139112, 275897, 349334, 70140, 261010, 148975, 157176, 17070,
    293734, 333569, 254077, 82863, 145672, 353122, 196471, 296575, 194086, 252033, 302941, 150487,
    228823, 308106, 254759, 249957, 245572, 96449, 46378, 163951, 61251, 264497, 351968, 301241,
    280900, 324636, 304600, 174999, 305153, 297107, 180157, 297134, 352367]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [91379, 82022, 75442, 27910, 309312, 33861, 117812, 99603, 119921, 75757, 241172, 9746, 28712,
    134902, 176444, 302176, 51230, 65455, 247677, 27706, 27929, 119969, 261604, 80335, 105083,
    219582, 89708, 145523, 89430, 161558, 104608, 163567, 92899, 58639, 5516, 297233, 194052,
    275146, 198963, 303710, 20257]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [37300, 22436, 75442, 231397, 246913, 82058, 172730, 22667, 152857, 206082, 9138, 9290, 33861,
    99603, 38432, 27706, 158949, 63325, 75757, 137255, 176318, 119969, 225988, 91042, 145523,
    176444, 1710, 104980, 119112, 104608, 40380, 114456, 3948, 247677, 297804, 238508, 5365, 5516,
    194052, 135654, 20257]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [91379, 82022, 27434, 37300, 164240, 231397, 27910, 113772, 34771, 309312, 75757, 33861, 9138,
    48271, 31369, 38432, 247677, 63325, 119969, 104392, 117864, 237113, 117989, 1710, 222470,
    3948, 306236, 82725, 136662, 5516, 329034, 331886, 194052, 135654, 268842, 150556, 218486]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [55, 91379, 82022, 27434, 37302, 27910, 54814, 3427, 9138, 295, 119921, 63325, 75999, 9746,
    188703, 99603, 176444, 65455, 27929, 119969, 1558, 38510, 237113, 117989, 89708, 161558,
    31369, 287114, 257368, 222470, 66993, 306236, 58639, 25020, 297233, 150362, 268842, 350208,
    275146, 19023, 218486, 303710]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [8, 37173, 21, 246894, 9088, 55, 27434, 129939, 75807, 235651, 9138, 37302, 29843, 52746, 27910,
    41079, 603, 231397, 34170, 75656, 41042, 54814, 22649, 34771, 22355, 27581, 48271, 146443,
    104151, 38291, 33567, 75999, 85899, 111996, 305902, 295, 27903, 31369, 104394, 1378, 56023,
    10877, 48475, 265358, 48354, 10009, 160922, 170987, 1604, 10216, 117989, 104638, 28945,
    200307, 152096, 225104, 30250, 137889, 24215, 123315, 31797, 1370, 2128, 99705, 28751, 237113,
    183172, 297403, 51719, 28811, 80855, 184674, 235971, 14374, 15345, 210753, 43435, 251622,
    112478, 88527, 235543, 30470, 148111, 253303, 266126, 12740, 86382, 29330, 306236, 106776,
    315146, 171825, 26083, 334435, 17119, 88047, 356785, 254759, 96470, 321059, 252099, 283785,
    346748, 19055, 19268, 179795, 351544, 180125, 297134]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [22329, 27597, 100783, 63523, 54796, 63258, 297197, 190017, 151911, 119921, 225895, 119969,
    99603, 272814, 83163, 31076, 188703, 3427, 152904, 55711, 1558, 248896, 51176, 1292, 89708,
    134902, 164591, 257368, 276372, 12668, 222470, 91107, 303806, 211928, 131220, 25020, 118464,
    94765, 356811, 19023, 304600, 305153, 303710]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [22329, 100783, 85316, 63523, 54796, 63258, 297197, 127274, 190017, 1151, 738, 83163, 75749,
    31076, 102536, 247677, 55711, 28382, 248896, 232150, 51176, 31442, 1292, 276372, 131108,
    222470, 211928, 90370, 173314, 331886, 17070, 46378, 60979, 356827, 304600, 305153]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [221448, 40928, 54905, 82106, 85316, 22506, 315, 354, 91467, 75599, 31076, 55856, 127188,
    232150, 102536, 767, 91964, 118464, 75749, 54534, 55711, 248896, 129467, 1505, 83445, 256879,
    87133, 161246, 173374, 131108, 165425, 240425, 93976, 15467, 161777, 131220, 34014, 15142,
    25053, 173314, 161155, 331886, 46378, 60979, 79653, 97421]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [88360, 54796, 75422, 22382, 27929, 297197, 104475, 89708, 83435, 221459, 99601, 65697, 106176,
    93976, 91107, 15467, 312067, 94765]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [21, 88360, 9107, 40280, 75422, 54796, 9088, 55, 27434, 22329, 52716, 98406, 34162, 37302,
    22382, 75461, 127094, 54814, 119921, 151911, 49513, 27910, 83141, 295, 127188, 75656, 54890,
    297197, 198, 83163, 127379, 699, 251586, 54337, 170987, 111996, 99603, 221459, 119969, 9444,
    22912, 55713, 1558, 159335, 10448, 27903, 234851, 196763, 27929, 28721, 160922, 2128, 131121,
    89708, 99923, 185187, 183851, 51719, 112397, 260868, 33962, 186014, 211898, 159583, 303806,
    130126, 24215, 10009, 234876, 237113, 23888, 41208, 104475, 23686, 76138, 188703, 297403,
    42026, 42035, 155863, 78010, 215628, 38794, 31541, 236081, 84125, 155754, 144168, 57771,
    51910, 260770, 106066, 105397, 88527, 251793, 222470, 15485, 237979, 253303, 166427, 137889,
    12740, 131220, 224385, 221510, 106794, 58639, 315146, 267687, 15727, 244072, 139445, 207819,
    94765, 297233, 256552, 217366, 300551, 189852, 341791, 332530, 316310, 113685, 282794, 335187,
    281645, 75326, 343715]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [22266, 37173, 29814, 48148, 100783, 63117, 41079, 88851, 246972, 102339, 22577, 27597, 75622,
    22714, 10813, 29843, 75680, 214809, 55014, 219642, 235741, 202436, 176444, 165250, 166772,
    121891, 198131]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [37173, 48148, 100783, 33567, 22355, 27597, 520, 235651, 41079, 29843, 100609, 52746, 75807,
    214809, 181402, 10812, 175418, 104638, 131700, 55014, 202436, 112014, 176444, 28811, 133682,
    43805, 15345, 226592]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [219397, 63117, 27597, 102339, 75807, 33567, 235651, 48148, 22577, 85360, 41079, 100609, 191293,
    52746, 29843, 170030, 35288, 281732, 158933, 56023, 104638, 27482, 131700, 48354, 200210,
    1871, 296724, 43805, 15345, 195512, 93398, 118841]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [219397, 29814, 63117, 102339, 127017, 27597, 22714, 22577, 75449, 85360, 191293, 82085, 170030,
    35288, 281732, 158933, 165250, 68337, 200210, 1871, 30438, 43801, 4419, 222577, 257891,
    195512, 53216, 206409, 198131, 113308, 129794, 172034, 353287]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [37173, 8, 246894, 50680, 9138, 34170, 22365, 37300, 52746, 87, 29843, 128, 156, 75549, 91370,
    129939, 164240, 22822, 85316, 231397, 98429, 235651, 75807, 104151, 83327, 34227, 48271,
    38347, 55336, 75656, 117779, 9511, 37263, 274753, 33567, 40910, 270121, 146443, 41079, 214982,
    603, 158957, 88852, 275221, 41015, 54905, 22528, 186, 111632, 282395, 104321, 236071, 38535,
    241157, 146801, 195272, 35640, 54604, 48475, 83445, 146784, 257549, 164591, 131700, 75786,
    75749, 31076, 56209, 23888, 31797, 104392, 1604, 102536, 24272, 257057, 55770, 103949, 31442,
    38924, 1151, 183522, 230884, 219923, 226372, 231729, 183572, 51070, 1221, 248896, 226033,
    160948, 165223, 112326, 207030, 153156, 66572, 147140, 65950, 78168, 215704, 165408, 197968,
    1370, 100813, 160922, 1378, 2142, 55711, 103440, 10419, 38591, 23238, 55790, 155289, 55991,
    41190, 81056, 1196, 49977, 77221, 213728, 34935, 87133, 28811, 1710, 2205, 90975, 154218,
    93547, 65182, 287261, 43118, 161246, 159091, 226178, 104638, 173370, 184674, 232679, 221564,
    271302, 163472, 159105, 287089, 145848, 201623, 252325, 31909, 31288, 247060, 275321, 215603,
    86990, 111254, 261834, 103566, 323044, 76865, 251041, 34981, 15205, 289243, 112443, 112581,
    115133, 198209, 98896, 122141, 307536, 25617, 276495, 192149, 144532, 43510, 112745, 223617,
    29164, 200371, 3948, 148111, 105535, 211876, 106380, 4039, 106413, 105541, 166427, 127903,
    302635, 200797, 128577, 34014, 52121, 4748, 173890, 173930, 176656, 192039, 123108, 317283,
    38142, 230130, 181610, 35014, 165075, 225185, 35033, 106726, 237695, 202262, 30541, 92507,
    332858, 82725, 77871, 200323, 147501, 238073, 128214, 185627, 15269, 36227, 111188, 188725,
    34997, 189074, 163592, 130523, 112647, 159471, 210699, 101742, 51975, 143354, 58295, 93752,
    13426, 14645, 106168, 138216, 258679, 67829, 252941, 36412, 57488, 176987, 14750, 226943,
    3006, 42649, 4693, 153366, 289212, 314586, 230114, 43615, 67044, 118363, 166921, 266126,
    297716, 36433, 25779, 32508, 85491, 192028, 42883, 339822, 51631, 138745, 165829, 13862,
    173948, 238248, 270139, 67335, 112492, 35041, 58571, 15031, 4244, 284615, 106776, 58577, 4759,
    284580, 160693, 201503, 160968, 30289, 4334, 24215, 181893, 247677, 324887, 123315, 25070,
    101849, 148354, 249539, 285273, 333552, 348556, 340782, 156837, 115783, 183373, 291154,
    119631, 353927, 341627, 356841, 84463, 279961, 198503, 210310, 257150, 69957, 44213, 306395,
    116399, 318986, 160804, 70140, 5365, 291249, 35086, 148975, 253873, 297975, 26083, 195629,
    198665, 356851, 353981, 356871, 227682, 263928, 251948, 356884, 251958, 116784, 276703, 94649,
    331464, 113230, 330517, 294133, 336226, 149249, 263965, 208203, 328596, 94720, 300880, 352487,
    272611, 161155, 345969, 86506, 54217, 227904, 171943, 331886, 291457, 162600, 356903, 321558,
    251995, 190887, 60316, 196471, 268821, 18499, 245381, 135654, 268842, 228764, 190912, 235325,
    320418, 294807, 356918, 284319, 292215, 337232, 293422, 158260, 204835, 124896, 271958,
    239301, 335337, 223084, 254757, 198908, 343365, 321055, 249957, 350896, 46378, 60979, 18961,
    274077, 330695, 168555, 96651, 61462, 96882, 168936, 245755, 266355, 141386, 292364, 280935,
    150834, 125551, 26852, 213136, 141478, 310293, 19886, 245835, 330878, 125813, 276188, 356938,
    340854, 162330, 356956, 229211, 241480, 352818, 125895, 234242, 356974, 61561, 356986, 174999,
    206657, 47265, 218580, 294947, 158826, 27024, 134789, 180125, 169324, 97421, 296080]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat := [180157]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [41, 22331, 63103, 9083, 22282, 9126, 40264, 82045, 75469, 9290, 37829, 63258, 27599, 22495,
    232484, 9311, 161547, 27706, 22649, 172730, 296672, 63484, 63523, 137178, 626, 222151, 152857,
    34771, 307412, 127274, 247036, 75597, 345738, 38291, 89247, 158897, 160527, 111996, 120208,
    206086, 190017, 22667, 137255, 76561, 85390, 134096, 27581, 75911, 83163, 98438, 556, 55153,
    231718, 113812, 27624, 104946, 76432, 176318, 738, 309312, 87370, 86879, 10448, 23517, 224957,
    65955, 260763, 234876, 159340, 154154, 98601, 1059, 144453, 219688, 119112, 294859, 28945,
    200830, 56968, 272990, 130483, 81384, 37405, 36261, 200994, 68440, 59126, 64276, 28382, 63920,
    127990, 120428, 231692, 1440, 10216, 10877, 91733, 92022, 51719, 159039, 42017, 207071,
    112359, 92634, 191656, 80855, 231448, 152904, 131108, 247421, 198181, 32278, 57998, 156106,
    15194, 138463, 240839, 147535, 114456, 128246, 232639, 156168, 13360, 230924, 251622, 235543,
    166307, 84235, 278692, 110202, 211867, 215894, 152197, 200300, 106359, 114714, 278720, 106456,
    196851, 144572, 221643, 12917, 81628, 112500, 82485, 223785, 349334, 344014, 161912, 280043,
    276651, 5516, 301971, 32780, 329034, 208218, 118663, 198761, 318786, 17070, 293734, 198874,
    153708, 302968, 319661, 296876, 218059, 353526, 351968, 265625, 292347, 19594, 324636, 218438,
    184103, 284157, 297134, 352367]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [54796, 22436, 22397, 63183, 164313, 246913, 33579, 40855, 103384, 445, 113772, 163287, 34902,
    33861, 164526, 2664, 286860, 63325, 82058, 197572, 219496, 1649, 185206, 109733, 120551,
    250785, 38432, 225988, 112238, 170981, 56675, 64847, 92045, 48490, 104608, 65244, 65439,
    34972, 15304, 200780, 53236, 238508, 84533, 335757, 286088, 79628, 282301]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [80239, 22436, 22397, 50717, 27503, 164313, 767, 246913, 83105, 40855, 100687, 445, 34902,
    82058, 354, 219496, 250785, 38192, 164526, 170729, 82106, 112238, 170981, 76810, 303379,
    64821, 64847, 92045, 3269, 48490, 104608, 34972, 131522, 284206, 177254, 191700, 77008,
    200932, 118214, 127879, 303797, 135346, 110378, 303961, 84529, 349617, 286088, 79628, 202201,
    315892, 266293, 187792]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [21, 27434, 22436, 63183, 50717, 445, 767, 91467, 100687, 136209, 286860, 164313, 88921, 109739,
    38192, 38432, 170729, 27503, 82058, 354, 38767, 215204, 64821, 64847, 104608, 34972, 200780,
    127879, 165714, 303797, 135346, 136662, 84533, 79628, 240698, 125501, 315894]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [21, 54796, 27434, 40855, 91467, 100783, 127036, 136209, 2664, 164313, 1649, 109733, 120551,
    215204, 22397, 219496, 117864, 767, 38432, 64847, 276372, 33968, 200780, 129649, 136662,
    202811, 84533, 333569, 79618, 125501]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [41, 22280, 80199, 155146, 246911, 80239, 27503, 169962, 50717, 232484, 232080, 27706, 9290,
    27681, 91467, 100769, 161547, 23098, 48169, 54988, 27599, 63523, 172730, 63484, 30994, 400,
    34771, 34794, 127274, 307412, 230670, 616, 354, 206922, 160527, 345738, 198, 22649, 445,
    183234, 137255, 224206, 28461, 101422, 176318, 144453, 219688, 224959, 225988, 247036, 82106,
    82058, 158897, 136209, 153566, 206086, 983, 38192, 83163, 38291, 34448, 87370, 86879, 109739,
    76830, 183174, 738, 303379, 767, 98438, 75902, 175458, 38767, 119112, 247421, 27659, 234876,
    101401, 27847, 49574, 230685, 10448, 1470, 64847, 3269, 48490, 2241, 225062, 197719, 226271,
    188879, 76896, 78134, 41676, 260763, 170729, 37405, 200932, 84235, 303797, 75910, 48434,
    101072, 120581, 76810, 63920, 120428, 231692, 119740, 1316, 65035, 64821, 181477, 238009,
    171034, 154105, 183028, 42017, 112266, 104608, 92634, 88979, 104651, 215413, 11675, 279745,
    161573, 12533, 284206, 57998, 156104, 191700, 283031, 25553, 135029, 134015, 138463, 66720,
    230924, 118214, 170780, 306012, 154326, 14729, 115319, 48599, 284438, 4014, 171415, 127879,
    112821, 106359, 210234, 13658, 38911, 14808, 106456, 340113, 294872, 32055, 86382, 221643,
    165088, 43000, 135346, 247660, 59126, 59140, 284822, 343055, 233018, 78851, 223785, 349334,
    344014, 161912, 303961, 356995, 29428, 320293, 195604, 302255, 350985, 280043, 263759, 5516,
    280143, 84529, 5611, 167355, 227461, 190515, 208218, 312184, 198761, 214175, 197323, 160051,
    117059, 79628, 18926, 308202, 218059, 349235, 96827, 8448, 240698, 350534, 315894, 19594]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [22331, 75469, 9443, 9328, 82045, 22436, 626, 9126, 40855, 9311, 63103, 37829, 63258, 83523,
    104946, 83105, 76565, 120208, 231718, 134096, 222151, 27624, 164526, 99640, 85390, 219956,
    81100, 80855, 236677, 131108, 56968, 77008, 28329, 144572, 115669, 211520, 207933, 276651,
    237655, 5735, 266293, 324636, 184103, 352367]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [21, 22331, 9443, 75461, 315, 326, 626, 40851, 22436, 9328, 83105, 63103, 127144, 27624, 163395,
    99640, 22606, 50827, 234846, 63831, 155863, 131108, 171406, 28329, 297650, 106831, 211520,
    192850, 237663, 352392, 257818, 266293, 299019, 352367]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [21, 9443, 315, 85307, 326, 40930, 9328, 80284, 131578, 127121, 82045, 22491, 258487, 27622,
    99640, 22606, 50827, 104535, 219656, 1521, 28329, 297650, 43762, 183966, 192850, 16565,
    352392]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [21, 22331, 27434, 75461, 315, 137178, 9311, 22495, 22436, 82045, 127121, 237898, 104946, 63103,
    27624, 224969, 37829, 136195, 1099, 131108, 235543, 42750, 87576, 106831, 43762, 207933,
    276651, 324636, 352367]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [21, 27434, 80199, 246911, 27503, 37829, 9164, 22506, 9290, 161547, 82045, 50717, 22491, 9239,
    232080, 50786, 91467, 27681, 172722, 27581, 315, 34794, 9492, 34781, 445, 9321, 354, 82192,
    249172, 127274, 153259, 63183, 198, 206922, 237898, 127121, 82058, 144453, 170201, 131617,
    164477, 101422, 767, 82106, 134841, 34450, 136209, 55845, 738, 170225, 161040, 76660, 23056,
    75720, 75902, 183174, 64224, 155644, 78134, 75910, 87370, 171034, 48434, 28393, 101428, 49574,
    119740, 117868, 104535, 1099, 56021, 163081, 109739, 109978, 64847, 48490, 225062, 42017,
    112129, 144952, 267592, 166842, 132458, 106359, 303797, 77661, 132515, 177655, 136195, 1015,
    234876, 11053, 225843, 101072, 55905, 81029, 38767, 76816, 117989, 209818, 265337, 65035,
    165141, 64821, 105010, 249073, 11667, 286860, 235052, 260763, 170729, 106109, 163600, 266107,
    235543, 170780, 215894, 166855, 171423, 48623, 112821, 78427, 210228, 115363, 87576, 222329,
    106456, 48846, 340113, 33789, 36429, 166465, 123059, 177084, 190325, 215951, 287200, 13943,
    78716, 114889, 252373, 106831, 58622, 43762, 247660, 59126, 284822, 77881, 93467, 320405,
    320293, 192850, 329377, 16396, 349116, 280143, 84533, 198633, 119412, 227482, 223919, 149041,
    192977, 208119, 331021, 238763, 190515, 211593, 198761, 214175, 197323, 149495, 270987,
    304526, 274018, 245578, 270842, 353518, 346609, 308202, 199175, 240698, 350534, 294450, 19594,
    194306, 347565, 322637, 299004, 126034, 350365]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [41, 22280, 155146, 232484, 48169, 27706, 75461, 27599, 251517, 80239, 22649, 83163, 98438,
    270195, 219688, 50827, 3269, 86382, 27659, 131716, 247042, 23517, 147204, 155863, 104651,
    80855, 230924, 102251, 220189, 306013, 154326, 42750, 294872, 165096, 235230, 207933, 302255,
    350985, 5516, 96827, 8448, 315894]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [22280, 155146, 232484, 85307, 232515, 27706, 48169, 31414, 203580, 131578, 224206, 80284,
    27599, 40930, 9328, 22649, 127144, 326, 50827, 296419, 263227, 3269, 27659, 225988, 22606,
    224968, 109673, 219688, 80590, 88979, 83163, 98438, 27847, 111560, 1433, 86879, 63920, 173184,
    147204, 104651, 184905, 230924, 306012, 154326, 127877, 293870, 68138, 28329, 67147, 86382,
    311096, 105664, 28671, 24896, 43887, 43000, 166663, 59140, 235231, 302255, 350985, 5516,
    267966, 214139, 70372, 320788, 116750, 354134, 174298, 208218, 199122, 8448]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [257012, 91426, 232484, 232513, 27599, 48169, 31414, 50906, 127144, 251517, 35552, 55945,
    203580, 243051, 203608, 131578, 40930, 326, 101115, 80284, 50827, 1329, 10046, 263227, 3269,
    85824, 225988, 22606, 103812, 134069, 224968, 235971, 87586, 166663, 131716, 27847, 91896,
    1433, 173184, 49881, 82243, 258535, 137802, 92375, 306012, 93976, 293870, 232931, 235231,
    207923, 244417, 182101, 267925, 70372, 354134, 208218, 357018, 335038, 199122, 289945, 338917,
    150874, 150886]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [30934, 163207, 257012, 27700, 232513, 27599, 50906, 251517, 91426, 50866, 40928, 111942,
    203608, 326, 75999, 270195, 101115, 10046, 296419, 263227, 258535, 235971, 87586, 86382,
    131716, 134924, 1433, 82243, 146872, 137802, 77557, 3764, 93976, 293870, 42796, 122597,
    106671, 166663, 99071, 207923, 318777, 244417, 267925, 320788, 330529, 354134, 354506, 199122,
    289945, 150874]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [21, 9083, 27434, 27910, 75461, 9164, 37829, 22506, 82045, 22397, 22495, 50786, 9239, 91467,
    22649, 9492, 9472, 34771, 197609, 27581, 354, 22667, 75999, 111942, 113812, 82192, 153259,
    33702, 198, 134078, 38291, 270195, 127121, 82106, 767, 144453, 296419, 287244, 170201, 75720,
    134841, 55847, 230684, 10448, 56023, 119960, 136209, 63999, 10216, 109739, 23517, 171034,
    91964, 231448, 293839, 130438, 2682, 200830, 130275, 111560, 243008, 23479, 232150, 64847,
    294859, 235971, 202560, 120878, 170729, 166307, 196851, 42796, 86382, 24841, 59126, 210249,
    48354, 101072, 81029, 98601, 117864, 117989, 51719, 114183, 155863, 102822, 104651, 80855,
    49926, 30250, 54098, 14374, 192163, 15345, 106116, 251622, 333736, 266107, 37725, 92386,
    235543, 30470, 220189, 278692, 105480, 165639, 215894, 43571, 165714, 112823, 13659, 211990,
    87576, 303410, 224189, 123069, 177084, 311096, 68283, 170909, 177145, 215951, 13943, 15503,
    78716, 252373, 306236, 186103, 43762, 12917, 136662, 4776, 315146, 184313, 227351, 174144,
    349116, 280143, 84533, 107451, 119414, 227482, 16652, 216786, 238763, 214175, 318786, 331503,
    272403, 202201, 7924, 302968, 315788, 321059, 331373, 346748, 350534, 294450, 125501, 229113,
    301299, 322637, 141674, 184103, 284157, 126044, 126059]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [41, 63103, 9126, 40264, 9290, 27503, 172722, 222151, 127274, 9311, 63523, 41040, 297197, 75597,
    243107, 89233, 63425, 111996, 231718, 222197, 75911, 1649, 159340, 35576, 183172, 738, 92018,
    102901, 57430, 27624, 556, 153572, 42017, 155653, 89500, 92634, 28945, 152096, 42192, 260763,
    181500, 166160, 131108, 155899, 247421, 33968, 230924, 152169, 129649, 114714, 211928, 137889,
    144572, 263110, 304144, 319397, 32780, 347739, 252099, 356827, 179795, 351968, 130779, 194477]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [41, 63103, 30934, 40264, 40296, 232484, 50717, 251517, 161547, 27503, 9290, 27599, 222151,
    127274, 315, 41040, 100687, 63183, 9311, 172730, 89233, 231718, 222197, 27681, 27706, 445,
    556, 34448, 86879, 183174, 219688, 738, 57430, 75910, 82058, 27624, 119740, 38767, 1099,
    163081, 165141, 64821, 42017, 105010, 34972, 286860, 260763, 115363, 278720, 211928, 36429,
    320405, 32780, 199175, 240698, 315894, 352367]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [80199, 75405, 40264, 30934, 50717, 257012, 232513, 9290, 161547, 251517, 27503, 40928, 172722,
    91442, 127274, 27681, 206922, 315, 27700, 89233, 82328, 35576, 10046, 738, 144952, 34450,
    38767, 1099, 163081, 161040, 23056, 166842, 132458, 93976, 87586, 75910, 119740, 183172,
    203608, 76660, 64821, 225062, 42017, 117943, 235052, 260763, 78427, 137889, 33789, 36429,
    325582, 128629, 99071, 263110, 16396, 330529, 291454, 212353, 88047, 354506, 353518, 240698,
    245929, 317916, 333157]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [55, 9126, 37277, 40264, 75405, 30934, 40296, 50717, 54814, 257012, 9088, 40928, 91442, 35563,
    222151, 9311, 27681, 145374, 173113, 48300, 315, 118884, 35576, 190019, 102901, 89233, 27624,
    1649, 85899, 237113, 55856, 57430, 33789, 170987, 159340, 1505, 183172, 231718, 261622, 12668,
    240425, 184266, 93976, 129649, 137889, 29340, 118464, 323458, 319397, 94765, 88047, 356368,
    96470]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [37173, 246894, 80210, 261390, 30934, 257012, 27434, 37829, 22365, 37300, 50733, 91370, 50696,
    9164, 75606, 103768, 22506, 242811, 222119, 232513, 27681, 99545, 9321, 22820, 54954, 109529,
    98429, 235651, 50786, 127121, 251517, 23098, 75700, 109576, 85360, 75910, 235962, 75720, 315,
    354, 34781, 50233, 249172, 111102, 215075, 63714, 146702, 9734, 120093, 27724, 134841, 313281,
    9987, 270121, 55254, 103785, 155204, 146681, 31231, 63642, 242875, 160470, 104535, 1099,
    98489, 31531, 55530, 231047, 1221, 117884, 183172, 83445, 91065, 215169, 237898, 86305,
    170201, 144129, 111920, 64603, 53937, 75658, 100813, 225843, 64276, 55845, 55770, 11086, 767,
    243051, 197643, 161040, 305902, 10974, 33702, 258535, 183514, 10797, 146768, 76673, 101428,
    197353, 10046, 201540, 241159, 101096, 35576, 35640, 102536, 260705, 81029, 24298, 48364,
    127542, 76816, 203675, 56888, 147140, 252676, 10009, 51328, 219942, 77972, 154218, 65162,
    65211, 235971, 164947, 92182, 134924, 76214, 28467, 11530, 51417, 247288, 173370, 91964,
    56411, 152116, 30250, 137802, 25335, 129984, 121488, 130366, 105029, 35954, 76977, 129620,
    56609, 137839, 220131, 38864, 275352, 104394, 76784, 49977, 154083, 87133, 65660, 238185,
    87389, 112131, 165985, 153156, 236583, 261716, 56977, 101609, 85962, 243157, 102667, 102680,
    57182, 13148, 215732, 147509, 34983, 100037, 110008, 189074, 258694, 112745, 58974, 93976,
    91105, 153366, 112823, 87586, 34014, 131716, 34933, 89492, 121351, 220110, 56540, 31774,
    143154, 200861, 341800, 122102, 240373, 252999, 135029, 215748, 106024, 161296, 286876,
    138079, 57265, 98869, 105216, 128285, 121650, 25631, 43349, 242131, 191374, 163600, 106116,
    58295, 138161, 32020, 357027, 133752, 93121, 36018, 138557, 14601, 37725, 224891, 243877,
    106168, 223437, 138602, 52614, 197898, 106271, 57480, 260909, 106281, 171380, 210861, 235829,
    13576, 243820, 87331, 2977, 177617, 29197, 289288, 38890, 219840, 148144, 222485, 32449,
    67035, 43629, 87576, 166921, 220285, 257662, 230009, 24125, 33789, 175628, 67203, 173281,
    25813, 203361, 156416, 316399, 122729, 320260, 156494, 78716, 114889, 225185, 67395, 185809,
    174014, 34427, 24181, 4776, 118449, 101058, 15292, 57243, 297705, 25607, 242339, 276491,
    230055, 15345, 4444, 58204, 31787, 14503, 203419, 106109, 250525, 93744, 110109, 4581, 51997,
    113884, 267592, 67813, 258679, 184245, 67986, 220205, 15461, 68623, 154364, 171423, 78427,
    28596, 206479, 128537, 43615, 13705, 52071, 4175, 67089, 192217, 123069, 13784, 89835, 192028,
    177434, 143410, 270139, 106671, 78698, 252373, 106726, 35041, 29340, 306236, 300240, 171727,
    284632, 14115, 30566, 114977, 160970, 343055, 328682, 115779, 353927, 311941, 274518, 241739,
    223866, 253653, 267861, 113139, 214116, 210772, 210310, 212141, 357054, 279361, 202788,
    309776, 207938, 161003, 331832, 273107, 148883, 349116, 162860, 171880, 183979, 163750,
    148988, 216675, 244425, 244432, 223919, 267925, 291318, 353981, 208170, 100487, 202842,
    209541, 268001, 238763, 280228, 139832, 210812, 149391, 32787, 94765, 94808, 100176, 311161,
    333507, 271844, 79517, 283624, 182515, 158205, 124767, 351418, 179308, 198875, 228770, 198893,
    279186, 233998, 292169, 135709, 163912, 189656, 248265, 179469, 337274, 158359, 249930,
    323827, 7940, 143734, 357066, 230307, 357078, 252089, 325546, 19091, 288269, 299956, 46487,
    286228, 282632, 302023, 160373, 150662, 158508, 141255, 19340, 26750, 168807, 262088, 335358,
    357103, 158615, 205033, 223156]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [261145, 224709, 314244, 320365, 288305, 125669, 245789, 174876, 272023, 19762, 97017, 37532,
    264634, 282489, 347121, 179929, 305696, 245895, 357105, 258372, 332778, 158742, 248854,
    172445, 354047, 97134, 354051, 206657, 197146, 9010, 357121, 282728, 274252, 223970, 330078,
    319104, 208692, 20335, 300186, 246153, 223227, 318000, 250637, 74014, 20364, 135861, 335974,
    320150, 20387, 191529, 260379, 239802, 20586, 288508, 40008, 348943, 323018, 205975, 142138,
    321273, 35221, 143912, 208799, 108338, 85823, 266887, 272167, 151282, 357150, 288711, 242580,
    301865, 208864, 151352, 49295, 142317, 239957, 266614, 50541, 151370, 262931, 312877, 21268,
    133385, 126532, 341791, 357167, 354832, 223352, 352448, 339645, 196922, 27245, 234749]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [21, 9088, 75405, 54814, 52746, 34170, 129939, 9138, 50717, 9083, 22397, 75807, 91467, 54905,
    75599, 22528, 91442, 136880, 48242, 100609, 127036, 54915, 231397, 22781, 75786, 27673,
    214901, 22750, 40928, 50906, 131700, 9492, 85316, 242816, 9472, 48300, 104151, 48271, 173113,
    146443, 114076, 226059, 75999, 37323, 111537, 38591, 170987, 55856, 109756, 111588, 112014,
    63367, 2142, 237113, 85538, 190019, 1378, 23470, 82363, 23888, 117989, 23434, 211756, 188991,
    243084, 31797, 82328, 54534, 103440, 23238, 41190, 23479, 23293, 171034, 155644, 215704,
    162641, 252325, 170729, 317101, 114244, 86382, 101072, 243056, 155289, 117864, 10216, 1505,
    184621, 146801, 114183, 261818, 272838, 120980, 130438, 155761, 11244, 42295, 131968, 173831,
    240879, 281795, 143214, 31987, 101742, 58272, 240425, 105480, 266126, 68268, 339822, 51631,
    317293, 191761, 162552, 39657, 186103, 82303, 1370, 171001, 38728, 99705, 243008, 232152,
    56023, 28787, 1710, 242228, 146463, 271302, 120878, 137539, 38804, 35785, 121533, 240340,
    38001, 121977, 112179, 197872, 14374, 186220, 333736, 3681, 102479, 92386, 12668, 67829,
    267621, 320564, 129649, 314586, 91121, 38911, 118363, 24706, 24722, 177084, 25779, 176656,
    123186, 170909, 24841, 38128, 173955, 177145, 230130, 325582, 77722, 36102, 42975, 13943,
    253384, 148238, 94092, 160693, 15142, 4827, 99071, 118464, 25053, 173314, 301705, 184313,
    253819, 201802, 5511, 198633, 149014, 119414, 70244, 227482, 356884, 251958, 357176, 254011,
    49137, 331886, 318786, 94778, 149495, 272403, 228026, 308095, 357195, 60877, 321055, 269125,
    302968, 315788, 96470, 321059, 331075, 264355, 200603, 61419, 96651, 265965, 229022, 29596,
    274113, 150838, 286306, 310313, 172389, 282873, 47023, 19886, 34703, 245835, 286389, 194373,
    340854, 27024, 180125, 327252, 210977, 194606, 108265, 97745, 310397, 311797, 27123, 321887,
    240794]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [8, 40264, 155137, 55, 37277, 87, 128, 156, 50742, 82192, 33567, 219413, 214863, 188628, 55336,
    197609, 29843, 89233, 85899, 27581, 41079, 158933, 75749, 22689, 88852, 1604, 31076, 1649,
    257057, 38535, 28811, 76716, 111942, 160922, 10419, 103999, 127990, 231718, 297403, 51719,
    185452, 165221, 210616, 102901, 14645, 302635, 128562, 42786, 173930, 123202, 271230, 106776,
    284580, 210249, 324887, 198503, 323458, 348641, 319397, 339260, 79653, 344878, 223170, 277502]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [80199, 50680, 75549, 163207, 22450, 82045, 9210, 128, 27581, 156, 91495, 111894, 33567, 275221,
    82192, 267254, 31076, 197609, 31322, 111632, 206199, 75749, 35517, 55336, 88852, 75461,
    172722, 63609, 101115, 29843, 86261, 111560, 111123, 1604, 223548, 80526, 28811, 85824, 37655,
    34450, 1329, 36126, 56129, 257057, 163081, 195272, 41129, 226178, 144952, 3060, 36425, 160922,
    55711, 10419, 77171, 248896, 86843, 38535, 76660, 40422, 51719, 92655, 65950, 25327, 37997,
    11366, 112200, 236186, 14645, 105541, 293981, 67044, 222329, 302635, 42883, 58622, 210249,
    349376, 160804, 323458, 157096, 356871, 331464, 212353, 46871, 292364, 125813, 288463, 308399,
    237603]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [63092, 80199, 55, 22450, 9210, 100703, 33567, 127274, 188628, 206199, 82192, 91495, 35517,
    55065, 241990, 146382, 9328, 31322, 86261, 119947, 50742, 63528, 88852, 301651, 27847, 63137,
    232483, 31572, 37655, 111123, 1604, 80526, 28811, 85824, 22689, 158933, 34450, 1329, 103991,
    266027, 219923, 257057, 163081, 117812, 76660, 206026, 234851, 155875, 210876, 128562, 3060,
    22577, 63411, 226167, 202457, 31442, 133979, 40422, 34349, 176374, 92655, 24351, 33907, 81275,
    38966, 188705, 134956, 15313, 52858, 129528, 4023, 222329, 112882, 309715, 177103, 216528,
    16307, 323468, 157096, 167510, 341146, 235366, 172281, 344878, 125813, 151064, 62668]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [63092, 55, 219397, 22450, 119998, 129397, 82045, 100703, 22382, 50742, 35516, 89233, 206055,
    219460, 127322, 197609, 86261, 111123, 63137, 31322, 63519, 63528, 88852, 185192, 232483,
    22577, 258511, 27847, 127435, 266027, 811, 117812, 100651, 49513, 22689, 63411, 158933, 1329,
    160922, 57642, 1588, 98519, 34268, 103999, 55604, 120551, 133979, 55404, 234851, 40422, 89614,
    156550, 161777, 66190, 128562, 3060, 75461, 202457, 51719, 176374, 92655, 102901, 121475,
    43801, 240413, 118292, 93937, 243903, 129528, 253253, 42814, 112882, 309715, 215596, 106776,
    210249, 216528, 300798, 319397, 17103, 113308, 79653, 81922, 344878, 125813, 199888]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [21, 80199, 75405, 50680, 129939, 163207, 50717, 22450, 164240, 91467, 54905, 119913, 80239,
    127274, 22528, 9210, 161547, 91495, 27700, 127161, 83141, 158893, 82085, 206199, 35517,
    231397, 31322, 75786, 267254, 82192, 50906, 37263, 137231, 114076, 297194, 153259, 226059,
    301651, 33567, 88852, 27632, 282395, 188619, 119947, 85316, 48271, 9492, 63528, 9472, 203544,
    172722, 85824, 51056, 163081, 64300, 76660, 80526, 38591, 131617, 129503, 111588, 211756,
    64722, 37655, 326, 63367, 37323, 82058, 56194, 101115, 91896, 1604, 257057, 64224, 265285,
    144952, 2682, 111545, 1329, 31797, 82328, 2142, 103440, 39146, 243056, 249216, 1433, 41190,
    111123, 1480, 23479, 219923, 143113, 117989, 263227, 120510, 195272, 40422, 221822, 137539,
    145848, 86261, 34450, 80305, 226144, 10419, 120436, 48460, 155289, 38728, 117868, 23293,
    41420, 146872, 111254, 28811, 92655, 98651, 33907, 155875, 146463, 121406, 28995, 215704,
    220073, 226731, 85601, 37997, 43224, 348187, 210035, 241236, 92375, 105480, 243616, 87317,
    78541, 3060, 128577, 42883, 339822, 51631, 162552, 136195, 80549, 243084, 11053, 77171, 23664,
    23373, 173184, 86843, 10216, 232150, 31442, 209818, 265337, 1710, 171034, 102888, 81275,
    170695, 23786, 336659, 188705, 38804, 92820, 131968, 121540, 215352, 175696, 130035, 43249,
    129632, 296889, 236186, 12012, 65595, 14374, 15313, 101742, 235102, 222463, 67792, 36375,
    267617, 166842, 29164, 162425, 87553, 206457, 68020, 267643, 210876, 320564, 226943, 42649,
    52858, 129520, 68745, 314586, 84302, 14800, 118363, 222329, 24706, 232931, 24722, 36425,
    166465, 77661, 177084, 25779, 177107, 249132, 317283, 24841, 106603, 89085, 77722, 13943,
    177655, 92507, 94118, 166663, 58622, 43762, 247660, 160693, 93467, 318266, 160804, 253819,
    335237, 157096, 119412, 107565, 281507, 331021, 341146, 291454, 345969, 331886, 357018,
    167799, 212353, 149495, 270987, 235366, 308095, 321055, 304526, 72996, 353518, 50508, 194149,
    199122, 242546, 357214, 347015, 172281, 29596, 320369, 240698, 152634, 301260, 323925, 350534,
    280935, 286306, 172389, 245835, 320345, 277548, 234316, 221209, 151064, 169324, 126034,
    308399, 62371, 210977, 142203, 108265, 108318, 62668, 21209, 333209, 27123, 210561, 356230,
    316044, 151549, 321887, 288887]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [82045, 29843, 75549, 34170, 9138, 156, 27503, 128, 27581, 40865, 198, 91442, 215052, 34794,
    50866, 52746, 75749, 55336, 146443, 22606, 170032, 1378, 23470, 35598, 75999, 111894, 23888,
    38535, 41129, 112014, 231729, 165416, 34227, 55711, 109756, 131700, 242816, 38347, 234876,
    54534, 248896, 99705, 243008, 38767, 164591, 23434, 226178, 226372, 260763, 121155, 112200,
    173808, 121576, 51975, 3681, 12668, 105541, 67044, 86382, 266742, 67335, 99071, 349376, 5511,
    356871, 167510, 245578, 308202, 292364, 150834, 288463, 27024, 350365, 74192, 327252, 348433,
    235608, 108881, 231660]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [8, 29843, 75549, 156, 128, 50827, 206922, 134069, 27581, 31001, 9328, 34794, 146443, 27503,
    91426, 55336, 203580, 131578, 22606, 164293, 103812, 165416, 119832, 129886, 55065, 75749,
    224968, 1378, 146784, 89651, 231729, 163547, 130026, 31084, 34227, 38347, 48434, 234876,
    56105, 27847, 38767, 146846, 23543, 80594, 260763, 211912, 78514, 67044, 188741, 67335,
    238270, 349376, 167274, 356871, 167510, 60817, 168652, 308202, 292364, 245945, 8903, 27024,
    350365]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [8, 63092, 29843, 75549, 156, 134069, 9328, 27503, 146443, 9138, 22606, 34794, 131578, 129394,
    119832, 129886, 63275, 164293, 103812, 234876, 41308, 165416, 55065, 23470, 1505, 49881,
    146846, 89651, 260763, 163547, 63411, 158933, 48434, 27847, 64186, 76368, 794, 109690, 10942,
    86957, 302543, 24351, 155188, 226372, 154193, 12668, 266742, 309715, 177103, 188741, 238270,
    261939, 297840, 287450, 323468, 257408, 167274, 5511, 356871, 167510, 150838]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [63092, 9138, 22397, 34170, 54814, 91442, 52746, 40865, 232483, 55065, 100609, 9328, 54915,
    75749, 22606, 50866, 22750, 27673, 63137, 119832, 31574, 23470, 214901, 75999, 164293, 173113,
    234851, 112014, 165416, 63411, 158933, 146443, 27847, 89651, 155188, 40928, 99705, 84072,
    243008, 64186, 49881, 261818, 24351, 65403, 226372, 134956, 35785, 317103, 25384, 51975,
    14589, 2868, 12668, 4023, 115357, 153200, 266742, 309715, 177103, 261939, 301705, 323468,
    5511, 167510, 265965, 292364, 150838, 288463, 74192, 327252, 321256, 194606, 169526, 130944]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [21, 219397, 63092, 80199, 75405, 54814, 50717, 22450, 9083, 9138, 80239, 127274, 119832, 54905,
    232483, 127161, 9328, 231397, 27632, 137231, 80360, 22577, 31322, 82192, 197620, 50906, 91495,
    31106, 146443, 131570, 9210, 83141, 22750, 173113, 146382, 153259, 29907, 63137, 40928, 55065,
    176291, 63528, 158933, 188619, 301651, 52557, 9678, 119951, 164293, 103818, 86045, 85824,
    9492, 37575, 27847, 51056, 52799, 272814, 197387, 76660, 326, 63411, 164676, 49881, 146846,
    206026, 102405, 234851, 185192, 80526, 9472, 56204, 76594, 39147, 91900, 1433, 41190, 38728,
    1480, 163081, 23889, 64224, 211756, 40422, 57800, 37323, 103440, 77171, 98519, 127683, 120428,
    160504, 1272, 23479, 202457, 76368, 23293, 251117, 261818, 92655, 221822, 78541, 115357,
    63367, 86261, 34450, 243084, 31797, 82328, 55604, 243056, 247060, 111123, 23470, 10942,
    111254, 242228, 155188, 155875, 266307, 11204, 56876, 3527, 220073, 252748, 198230, 281795,
    143214, 35813, 14589, 161791, 115339, 67014, 118363, 3060, 138320, 111545, 54534, 236697,
    23817, 48460, 117868, 86843, 64186, 56021, 143113, 1505, 117989, 1710, 221545, 147222, 24351,
    33907, 215307, 65403, 81275, 170695, 48524, 11653, 2604, 23786, 186142, 195303, 38806, 134956,
    121533, 43224, 241236, 129632, 25384, 237197, 31987, 4500, 39489, 41795, 42535, 41824, 215850,
    243647, 210221, 243657, 210876, 202529, 257908, 36404, 87317, 52858, 129528, 68745, 4023,
    78452, 66194, 191996, 134316, 84302, 14800, 14826, 24706, 106554, 232931, 153200, 24722,
    309715, 177103, 170829, 170915, 89081, 166540, 336175, 13943, 52143, 261939, 57536, 148238,
    247660, 15142, 287450, 301697, 249648, 271431, 5511, 335237, 157096, 119412, 167510, 107565,
    341146, 291454, 149495, 310170, 235366, 350896, 353518, 199122, 314210, 8407, 172281, 29596,
    323925, 329586, 294470, 261152, 150838, 286306, 310313, 241140, 145300, 125813, 47293, 221213,
    151064, 210977, 321256, 310360, 357231, 74357, 321887, 130944]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [9088, 29828, 55, 34170, 91467, 75449, 54915, 35517, 75786, 27673, 241990, 52746, 40321, 127435,
    38591, 162641, 102215, 287274, 128577, 75999, 172722, 10216, 326482, 170529, 28811, 171065,
    121254, 291019, 12668, 36425, 177084, 339822, 171586, 160693, 4827, 216528, 16307, 343923,
    345969, 271004, 308095, 265965, 301231, 300529, 274113, 172389, 74192, 194606]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-5, -8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [8, 50680, 91384, 91467, 119913, 161547, 22606, 158893, 114076, 82085, 75786, 183241, 30188,
    129503, 129886, 34794, 86957, 207055, 128577, 85316, 35517, 129453, 195272, 131617, 28811,
    156061, 155827, 171065, 121406, 57809, 36375, 66941, 267643, 287274, 68778, 122466, 222329,
    42805, 177084, 188741, 13820, 339822, 119286, 160693, 167335, 298072, 308095, 8162, 169324]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-5, -8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [9069]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-7, -8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [22267, 75414, 29828, 91384, 34162, 55, 206925, 75449, 215026, 63707, 50742, 40321, 35516,
    52532, 200152, 242681, 9651, 100872, 811, 52746, 22914, 48271, 127435, 106316, 49515, 27673,
    75999, 112233, 11105, 117812, 35796, 262701, 287274, 130372, 12711, 128562, 67123, 177084,
    13953, 57523, 339288, 46644, 300529]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-7, -8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [63092, 219397, 82022, 29828, 75405, 55, 54814, 52746, 34162, 9083, 22450, 75579, 9138, 235478,
    40321, 50742, 9210, 100703, 91442, 232483, 231399, 22781, 22577, 35516, 9328, 85316, 49515,
    40928, 241973, 63137, 75599, 127322, 22750, 80360, 23020, 226094, 184812, 22806, 146443,
    258511, 50906, 55065, 31322, 75786, 173113, 29907, 1272, 22914, 22689, 50986, 127435, 86889,
    55404, 85824, 75999, 86261, 55604, 111123, 102215, 232497, 104151, 48271, 9678, 39147, 164676,
    55856, 811, 80526, 27746, 63411, 9492, 111545, 1329, 54534, 170987, 98519, 27847, 103991,
    51056, 50947, 23470, 23889, 197387, 133979, 109659, 146863, 40422, 156550, 67627, 56876, 9472,
    37323, 101072, 77171, 91900, 266027, 202457, 10320, 326492, 64642, 234851, 114183, 92655,
    224868, 155188, 48524, 171217, 162641, 278020, 173831, 121576, 130372, 24706, 3060, 34268,
    155289, 1435, 56021, 11105, 23293, 28787, 114224, 215307, 272838, 232620, 121475, 122873,
    240879, 35796, 57214, 198230, 281795, 106316, 287274, 161777, 129528, 176627, 66190, 115339,
    128562, 112882, 175865, 39659, 186103, 57536, 1370, 171001, 232152, 1505, 1710, 251117,
    261818, 221545, 258596, 170695, 11204, 120980, 134956, 11244, 121457, 240340, 38001, 202580,
    215352, 25384, 200342, 147798, 25478, 267541, 122068, 138437, 247498, 222391, 240838, 77038,
    77520, 121632, 4395, 143214, 31995, 14589, 57357, 118292, 240425, 66913, 243901, 202529,
    129649, 52858, 78452, 144764, 131220, 309715, 177084, 177103, 215596, 12792, 68289, 190169,
    148236, 15142, 4827, 184313, 16307, 347230, 300798, 273152, 5416, 327651, 334445, 149014,
    195656, 94551, 307779, 341146, 49137, 107735, 17103, 149495, 283597, 233873, 200507, 245372,
    319545, 182547, 293394, 150472, 349647, 235366, 271004, 357195, 79653, 200603, 295979, 81922,
    339516, 229022, 29596, 300529, 261152, 274113, 150838, 47023, 347564, 125813, 8820, 354609,
    353584, 180125, 182720, 187997, 202377, 335988, 194606, 97660, 321887, 199888]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [21, 75422, 29873, 9088, 22525, 129397, 158848, 119998, 54915, 127036, 27673, 100767, 50717,
    48242, 206055, 382, 9659, 243084, 1588, 237113, 214901, 1378, 170502, 120551, 271302, 160922,
    82363, 89610, 11647, 302548, 102901, 317101, 128312, 86382, 13815, 13943, 113308, 96478,
    289910, 344878, 260644]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-5, -8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [21, 9088, 50717, 75449, 127274, 54915, 82192, 27673, 38591, 54905, 146382, 91467, 241990,
    76594, 206026, 326, 243084, 23479, 163081, 76660, 214901, 63528, 301651, 56204, 117812,
    185192, 249288, 155875, 210876, 119951, 131700, 63367, 31797, 80481, 23817, 2181, 33907,
    65403, 81275, 11647, 38966, 38806, 35785, 121533, 317101, 15313, 35813, 134316, 86382, 24722,
    176656, 13943, 261939, 289225, 157096, 119414, 85796, 308095, 172281, 294470, 344878, 286306,
    286389, 255138, 151064, 74357]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-5, -8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [22267, 75414, 29873, 22525, 158848, 75449, 200152, 27673, 22429, 236165, 146382, 54905, 103818,
    206925, 9930, 63707, 50717, 52532, 9621, 206055, 37575, 301651, 9659, 265291, 76660, 382,
    243084, 76594, 27739, 163081, 210876, 36404, 23003, 111643, 160922, 1378, 56204, 23817,
    100872, 275100, 303379, 197269, 104790, 247262, 33907, 65403, 11647, 2682, 14272, 163504,
    87317, 12711, 84302, 176656, 13943, 52143, 57523, 113308, 334522, 46644, 286306, 111443,
    260644]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-7, -8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [21, 75422, 29873, 9088, 22525, 129397, 242793, 158848, 75493, 127274, 127036, 200152, 27673,
    146382, 100767, 103818, 75449, 134117, 206055, 9659, 27739, 104552, 119951, 52532, 1588,
    120551, 197269, 214901, 382, 111643, 160922, 1378, 76594, 203226, 251610, 2144, 100872, 82363,
    221459, 146803, 33907, 56863, 11647, 317101, 51951, 35813, 291019, 128312, 12711, 86382,
    13815, 57523, 113308, 85796, 289910, 46644, 344878, 20784, 111443, 260644]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-7, -8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [21, 9083, 9088, 75405, 55, 257012, 40280, 219397, 34162, 22382, 54814, 155137, 100609, 63139,
    129397, 119998, 48242, 50786, 100703, 127036, 104163, 50742, 242782, 82085, 22820, 103768,
    54930, 127188, 119906, 119877, 22689, 118884, 27765, 9492, 75656, 31572, 54954, 117779, 9543,
    22577, 104151, 127322, 52926, 170030, 281732, 219496, 158933, 38386, 170172, 100937, 23020,
    197620, 266027, 104535, 55856, 23888, 117884, 91733, 55937, 1378, 80481, 120551, 170987,
    49574, 129467, 1505, 164616, 163435, 162688, 699, 232572, 256879, 83327, 160942, 52967, 64118,
    272814, 133979, 305902, 57642, 55770, 50972, 191293, 99603, 99923, 80305, 23238, 51125,
    202457, 111507, 23179, 234851, 136209, 160922, 103999, 55845, 82363, 221459, 247290, 57800,
    287089, 34268, 28787, 165190, 243222, 297331, 89733, 114357, 173374, 65244, 78026, 144866,
    56759, 153307, 92741, 65385, 2047, 76716, 236583, 303294, 266719, 57791, 56878, 320085, 56888,
    32248, 102901, 260803, 165461, 121977, 131972, 127799, 39312, 114252, 278020, 173831, 121576,
    307473, 43310, 210699, 37632, 267399, 36346, 186044, 243580, 240413, 36018, 256333, 247589,
    57357, 171448, 287272, 161777, 289286, 131446, 24117, 131220, 86382, 48855, 4193, 290965,
    78600, 307515, 29330, 106766, 13987, 284632, 123315, 272970, 57621, 14191, 34935, 51328,
    89614, 219942, 176374, 258596, 188761, 247075, 166056, 236081, 65329, 258417, 147240, 24388,
    261487, 56336, 203632, 272838, 153156, 2630, 185925, 56929, 230067, 43801, 223655, 260770,
    227022, 106066, 226897, 58243, 31995, 14503, 58272, 237958, 93121, 190298, 333736, 58784,
    186262, 237979, 68734, 166910, 211907, 90288, 42814, 137889, 12734, 112882, 87586, 34014,
    175611, 123059, 173281, 243400, 84331, 24833, 201596, 270139, 221622, 106671, 68289, 42975,
    106673, 172901, 253137, 270238, 39657, 67415, 276359, 83998, 165088, 41998, 4827, 58642,
    77881, 340023, 186125, 307456, 261818, 261834, 155232, 89987, 210111, 242012, 327382, 211804,
    196277, 286883, 51244, 238061, 243443, 11204, 261893, 65928, 11244, 252351, 114321, 185325,
    101598, 147762, 213794, 12668, 114569, 106176, 238117, 184245, 240425, 106254, 132445, 148065,
    53183, 78427, 105541, 249312, 92431, 123108, 13862, 247616, 106603, 12818, 325582, 89859,
    67309, 271230, 38210, 77850, 15150, 192230, 164090, 210249, 145600, 56834, 101171, 13099,
    306013, 93976, 257636, 43762, 12919, 267687, 198362, 244072, 139277, 107069, 244110, 339146,
    241779, 282555, 148540, 263548, 206127, 15844, 177919, 307632, 285510, 354963, 237768, 163739,
    301697, 5134, 69625, 312067, 259071, 279968, 167068, 148703, 5217, 216528, 238638, 167198,
    16325, 315314, 238654, 300798, 320190, 35072, 263759, 148931, 352472, 334435, 319397, 110631,
    223919, 273274, 298031, 347701, 36608, 238776, 280228, 174336, 347424, 79103, 312192, 247841,
    99868, 227952, 87920, 274597, 268148, 244818, 6221, 357234, 186952, 44939, 354336, 189495,
    228128, 209625, 154772, 146183, 311173, 291862, 240910, 242447, 280402, 228357, 351051,
    134700, 129794, 217417, 354929, 299892, 322414, 167923, 160211, 301087, 17907, 259623, 140503,
    212638, 326117, 71997, 225819, 18031, 95645, 179025, 18057, 191323, 272732, 162188, 145163,
    353483, 341326, 18137, 283505, 339930, 264282, 248054, 39844, 346043, 214071, 262822, 187249,
    268650, 245193, 332885, 95888, 259787, 39856, 7679, 298537, 153508, 314142, 357251, 145243,
    18418, 158151, 301199, 336588, 316531, 60627, 248279, 158359, 343384, 79653, 240665, 19023,
    288222, 289910]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [220970, 315062, 298671, 354538, 46470, 199063, 357275, 168605, 332188, 19268, 203020, 353526,
    19340, 318363, 290031, 81922, 357101, 302313, 73241, 344878, 314244, 274113, 168946, 150838,
    73311, 282285, 288305, 179866, 302333, 79764, 174876, 272023, 310289, 47023, 280952, 158706,
    255135, 35484, 194387, 141688, 241480, 303111, 61646, 169197, 355348, 79896, 321202, 355214,
    126059, 290148, 187896, 282728, 229470, 20546, 262886, 143860, 242573, 274319, 194556, 113406,
    40032, 237560, 202020, 251477, 231027, 126532, 341791, 129839, 137112, 237603, 320164, 321887,
    264950, 21503, 21514, 246617, 199888, 194879, 21711, 194914, 357287, 357308, 21815, 265112,
    255854, 98017, 319903, 319904, 102331, 240114, 293054, 113648, 98131, 310490, 357315, 175248,
    352092, 126777, 133528, 221355, 133537, 335208, 22158, 22175, 246869, 29805, 324239, 311523,
    221410, 231998, 314480]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [88360, 9107, 75422, 52911, 50680, 27434, 27469, 63117, 52716, 75461, 98406, 22397, 22429,
    27910, 37302, 27482, 9122, 37277, 224838, 145402, 99537, 170066, 9386, 75720, 9444, 219413,
    198, 49513, 109529, 35288, 181283, 214901, 48277, 134119, 119921, 75784, 75518, 232483,
    263238, 37825, 27673, 31240, 263228, 257560, 235923, 56021, 22750, 89233, 9479, 91848, 213687,
    185187, 49584, 85360, 82326, 23479, 88457, 197667, 129957, 251586, 55074, 1551, 2128, 104946,
    100828, 85899, 27903, 111996, 200210, 197450, 38142, 63873, 120581, 28409, 41245, 28751, 1604,
    51176, 257057, 41208, 30055, 3243, 297403, 51719, 261622, 154169, 24328, 138014, 161247, 1815,
    154269, 121936, 65508, 43207, 317101, 248964, 203778, 211898, 159583, 132111, 188740, 12808,
    34402, 67283, 272492, 181837, 162552, 242816, 63945, 56209, 22894, 63760, 237113, 55878,
    225722, 154239, 207030, 155863, 235971, 101003, 215628, 31541, 53096, 127637, 155754, 57771,
    109798, 33947, 36211, 210767, 58212, 4476, 198251, 147609, 155965, 215796, 202670, 243612,
    247574, 105397, 251793, 43841, 110189, 24615, 313351, 42592, 128504, 78489, 67194, 173216,
    25779, 13784, 66303, 176656, 191761, 143405, 287362, 105712, 263498, 224385, 39633, 68337,
    206409, 221510, 106794, 82696, 130571, 58683, 67584, 227233, 189200, 356616, 296513, 345796,
    84495, 259118, 350055, 69993, 78994, 209547, 167630, 272628, 113308, 300551, 288145, 341985,
    117280, 202423, 292861, 266652, 339085, 293209, 234710, 208960, 47855, 30909, 62917]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [221770, 63103, 87, 54796, 63191, 127017, 113, 31035, 183234, 252290, 186, 127094, 252539,
    75449, 22714, 27929, 159335, 104475, 226035, 98489, 130310, 278032, 29272, 40264, 83141,
    83163, 210616, 28466, 209194, 122302, 222577, 105441, 215595, 296942, 298364, 245027, 21334,
    50140]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [37173, 80214, 63103, 9138, 87, 75599, 54796, 183234, 40264, 173113, 75807, 41079, 186, 252539,
    98489, 104638, 52746, 27929, 131700, 83163, 232152, 104475, 91515, 48271, 48354, 223548,
    41143, 104790, 210616, 28467, 78324, 93398, 173314, 116092, 116322, 21334, 50140]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [37173, 221770, 9138, 242793, 75599, 113, 158981, 173113, 52746, 75807, 219460, 252539, 40928,
    131700, 83163, 91513, 89909, 260705, 155289, 35576, 183172, 811, 75449, 48271, 35516, 206055,
    48364, 222024, 222221, 1272, 909, 28467, 176501, 128312, 122302, 222577, 89835, 173955,
    241803, 21334, 142684]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [221770, 63103, 242793, 54796, 249184, 75599, 113, 52746, 75670, 158981, 82149, 35516, 100835,
    75449, 40821, 83163, 206055, 89909, 104519, 811, 98489, 40264, 48271, 1556, 10227, 203615,
    28466, 65162, 84125, 209194, 121515, 57132, 186014, 252914, 128312, 122302, 222577, 105441,
    319967, 110319, 357333, 132865, 323009, 21334]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [37173, 246894, 27434, 22397, 75461, 129939, 9138, 156, 52746, 37302, 221448, 37277, 75807,
    91370, 22429, 27910, 40928, 99545, 219460, 222119, 75599, 91442, 295, 27673, 49513, 89233,
    85316, 34771, 22506, 313281, 127291, 22750, 146443, 63642, 50259, 48271, 9987, 9254, 252537,
    75784, 91513, 315, 173113, 242816, 278683, 83445, 214901, 153127, 27839, 91526, 183172,
    184621, 33702, 98489, 235923, 270121, 41079, 163287, 215013, 55604, 35576, 223548, 98612,
    129957, 219413, 316177, 198, 171001, 251610, 85899, 111996, 75720, 1272, 232152, 56021, 30055,
    10787, 2128, 24298, 76784, 111560, 23479, 237113, 10974, 215704, 188991, 317101, 137573,
    219840, 302635, 128562, 41889, 48354, 100803, 54534, 101072, 104946, 22894, 197353, 155289,
    31369, 51719, 28467, 271300, 200307, 120980, 30250, 165425, 54457, 38001, 129620, 276331,
    240879, 216156, 215823, 92386, 113884, 215894, 176656, 181837, 185809, 30566, 201503, 82303,
    67584, 173314, 131700, 1370, 1649, 56209, 234846, 297403, 92537, 77259, 114224, 235971, 87142,
    65975, 340989, 129984, 121488, 12491, 210753, 105337, 2886, 67813, 234957, 110189, 68096,
    129649, 112823, 253253, 177032, 67089, 177084, 25779, 89835, 12808, 201579, 191761, 38128,
    287362, 156494, 177655, 306236, 82696, 176734, 331908, 267861, 263713, 175932, 349116, 5511,
    349128, 113194, 116590, 339260, 119001, 44390, 356884, 113308, 272403, 230307, 96470, 321059,
    331075, 158508, 278317, 223170, 19762, 340854, 169150, 303348, 180125, 74158, 341985, 202402,
    194606, 272122, 50553, 129180, 292861, 255608, 357350, 293209, 117536, 151761, 240794, 276115,
    225647, 199985, 175233, 88315, 200101, 62917, 118877, 210593]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [8, 88360, 75422, 27482, 27469, 50680, 82045, 40264, 27581, 27903, 197671, 119921, 232483,
    24328, 1551, 240881, 230684, 41245, 261622, 147054, 104638, 93299, 272492, 162552, 206409,
    4777, 209547]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [8, 29875, 40264, 22365, 27681, 87, 82045, 9311, 128, 33567, 48300, 55336, 214863, 231397,
    243086, 27581, 41042, 82326, 9122, 91467, 111942, 37323, 354, 31797, 241157, 261622, 24328,
    104638, 33789, 75749, 31076, 64276, 230684, 28751, 10216, 102536, 10046, 87133, 1710, 114183,
    77972, 154169, 210616, 161246, 91964, 166160, 252325, 14374, 266126, 170909, 123202, 162552,
    34427, 4776, 207351, 253653, 209541, 350132]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [75422, 80210, 29873, 22365, 75606, 22450, 82045, 232483, 50906, 30934, 214863, 27681, 50717,
    27724, 22525, 158848, 35516, 100767, 9659, 811, 231397, 100651, 22914, 206055, 37829, 358,
    260705, 1588, 230684, 11105, 76673, 55373, 37725, 287321, 91467, 109529, 258511, 63411, 64276,
    215169, 102536, 76476, 203617, 40422, 251586, 87133, 1710, 156546, 77972, 91964, 224868,
    221813, 152116, 33947, 57182, 14374, 66910, 258694, 153366, 130372, 314586, 66190, 266126,
    110273, 215596, 177434, 170909, 162552, 34427, 94118, 4776, 25053, 244173, 212141, 209541,
    17103, 19299, 150929, 36870, 335956, 284040, 288525, 49852, 246843]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [221770, 75422, 52526, 27469, 30934, 63117, 119921, 75606, 128, 22450, 145402, 50890, 75579,
    134119, 158848, 50696, 113, 35516, 131346, 100767, 37323, 181283, 91848, 55878, 185187, 30965,
    22914, 48277, 206055, 260705, 77199, 811, 40420, 287321, 93937, 258511, 85360, 82326, 1551,
    63873, 104519, 28151, 215169, 203226, 10241, 28401, 100828, 41245, 51176, 10728, 134902,
    77972, 24328, 172867, 166160, 76975, 152116, 33947, 128312, 105397, 66190, 110273, 215596,
    177434, 272492, 69993, 209541, 96788, 19303, 234710, 208946]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [37173, 75422, 246894, 30934, 29828, 63117, 22454, 29873, 52746, 75606, 91370, 9138, 158848,
    242793, 50906, 22429, 232483, 40885, 37300, 38279, 75599, 22525, 50696, 91442, 37825, 40321,
    40928, 75579, 22781, 85316, 22506, 99545, 91494, 27681, 231399, 34781, 9321, 109529, 146443,
    100767, 48271, 35516, 63642, 9659, 22750, 173113, 49513, 75786, 146716, 9987, 27724, 215013,
    358, 37323, 226019, 56021, 252537, 22914, 63411, 101072, 83445, 53966, 91513, 270121, 64276,
    55604, 23397, 40420, 41142, 315, 251610, 127435, 1272, 232152, 104552, 11105, 23293, 183172,
    811, 326492, 251586, 235923, 35576, 30055, 1316, 76476, 265291, 267521, 258511, 206055,
    100813, 260705, 197353, 203226, 155467, 100856, 171001, 28401, 155289, 263228, 10728, 33702,
    56363, 162641, 152116, 25334, 317101, 315191, 33947, 129620, 240879, 325561, 48714, 216176,
    258694, 243901, 258842, 130372, 219840, 173955, 175865, 185809, 209388, 85360, 1370, 10176,
    1588, 215169, 10241, 76214, 2144, 91848, 23470, 56078, 10974, 1710, 77972, 154218, 165274,
    91964, 224868, 221813, 224420, 24449, 232620, 38001, 341800, 128312, 198251, 163600, 105329,
    287321, 257891, 67813, 66910, 234957, 83905, 93937, 243820, 129649, 135300, 112821, 66190,
    128537, 68173, 110273, 278598, 122559, 177084, 215596, 68268, 13815, 225927, 156436, 38128,
    138753, 105712, 99011, 252373, 181837, 90363, 66398, 206409, 221510, 92506, 4776, 30566,
    176734, 58683, 173314, 244173, 69957, 17103, 113308, 17152, 146281, 96478, 283796, 168575,
    158508, 295979, 73079, 288334, 174880, 30777, 36870, 8820, 73806, 20586, 194604, 288654,
    354832, 219144, 109046, 208946, 208984, 221283, 219281, 175233, 49852, 246843, 22107, 219389]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [88362, 221770, 27434, 22397, 75461, 181283, 89233, 98489, 197269, 134119, 43207, 27673, 55878,
    185187, 113, 242816, 75720, 2128, 63873, 77199, 76784, 23479, 237113, 270154, 24328, 276331,
    115189, 191391, 92386, 222577, 25779, 197200, 234710, 269810]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-5, -8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [88362, 221770, 80210, 63092, 27434, 22365, 22397, 98489, 75461, 197269, 27673, 80526, 76673,
    31322, 117801, 164437, 76784, 23479, 237113, 51719, 35785, 57182, 35796, 37725, 92386, 153366,
    25779, 323018, 20784]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-5, -8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [88362, 63092, 75493, 22365, 75461, 98489, 102215, 52532, 197269, 175721, 31322, 382, 111123,
    55878, 80526, 76673, 41169, 104313, 57182, 9210, 164437, 101096, 100872, 87110, 11442, 270154,
    243142, 78229, 35796, 138557, 37725, 211084, 153366, 198090, 324880, 323487, 323018, 20784,
    354255, 111443, 99519, 357371, 347960]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-7, -8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [88362, 221770, 230812, 63092, 27434, 98406, 75461, 75493, 52532, 41167, 22396, 9479, 91832,
    102215, 80526, 197269, 78229, 113, 63873, 111123, 237113, 55878, 185187, 104313, 270154,
    186025, 138556, 324099, 20784, 197200, 354255]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-7, -8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [88362, 37173, 221770, 75422, 27434, 63117, 52716, 75579, 158848, 22525, 30955, 113, 98406,
    75461, 22429, 22396, 75449, 40928, 37300, 249184, 145402, 27482, 100767, 99545, 100835,
    173113, 181283, 75599, 219413, 75687, 242793, 158981, 52746, 134119, 49513, 109529, 22750,
    48271, 844, 37277, 104946, 41167, 35516, 9479, 91848, 811, 185187, 37825, 158920, 89909,
    22894, 28401, 1272, 263228, 40420, 48491, 242816, 85360, 206055, 82326, 260705, 2128, 222024,
    222221, 28751, 41208, 30055, 909, 161247, 25334, 317101, 315191, 33947, 42502, 138556, 1551,
    63873, 104519, 215169, 203226, 10241, 55604, 100828, 11105, 55878, 297403, 270154, 154239,
    1791, 3337, 1815, 232018, 232620, 83831, 121515, 43207, 78229, 57132, 129620, 36211, 248964,
    186025, 115189, 250328, 39487, 128312, 147609, 155965, 215798, 202670, 222577, 257891, 313351,
    216053, 93937, 42600, 171436, 159583, 201699, 130372, 88552, 89835, 156442, 38128, 241803,
    325966, 181971, 285596, 259090, 208170, 341985, 318064, 197200, 21463, 234710, 208946, 47871]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [230814, 27910, 27469, 50680, 170014, 40264, 49584, 196956, 89233, 203551, 342881, 119925,
    75784, 48277, 9444, 1604, 203615, 190079, 176501, 122938, 237321, 25779, 110300, 314665,
    202423, 117599]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-5, -8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [27910, 27469, 9138, 37323, 170014, 83445, 89233, 75784, 214901, 35576, 173955, 119921, 91513,
    225999, 48277, 9444, 27673, 48364, 155467, 171001, 1604, 23479, 183172, 197269, 258696, 25779,
    188740, 261544, 202423]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-5, -8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [230812, 9138, 75493, 63411, 229977, 37323, 170014, 83445, 75784, 64276, 35576, 197269, 175482,
    173955, 252537, 91513, 225999, 48364, 1329, 155467, 80526, 223733, 215596, 329366, 261544,
    354255, 322797, 246664, 246696, 221283]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-7, -8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [230812, 27469, 75493, 252291, 170014, 89233, 203551, 229977, 196956, 119925, 190079, 175482,
    225999, 48277, 226151, 155467, 226160, 1604, 203615, 80526, 197269, 342881, 206382, 122938,
    230924, 122214, 329366, 261544, 314665, 202423, 194997, 246696, 117599]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-7, -8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,-8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,-8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,-8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,-8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,-8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,-8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,-8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,-8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,-8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,-8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,-8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,-8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,-8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,-8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,-8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,-8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-4,-1) (1,0,1) R04.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-4,-3) (1,0,1) R04.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (2,1,4) (-5,-8,-5) (1,0,1) R04.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (2,1,4) (-5,-8,-7) (1,0,1) R04.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (2,1,4) (-7,-8,-7) (1,0,1) R04.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (2,1,4) (-7,-8,-5) (1,0,1) R04.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-4,-3) (1,0,1) R04.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (2,1,4) (-5,-8,-1) (1,0,1) R04.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (2,1,4) (-5,-8,-3) (1,0,1) R04.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (2,1,4) (-7,-8,-3) (1,0,1) R04.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (2,1,4) (-7,-8,-1) (1,0,1) R04.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-4,-1) (1,0,1) R04.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-8,7) (1,0,1) R04.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-8,5) (1,0,1) R04.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-8,5) (1,0,1) R04.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-8,7) (1,0,1) R04.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-4,3) (1,0,1) R04.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-8,3) (1,0,1) R04.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-8,1) (1,0,1) R04.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-8,1) (1,0,1) R04.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-8,3) (1,0,1) R04.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-4,1) (1,0,1) R04.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (2,1,4) (-5,-8,3) (1,0,1) R04.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (2,1,4) (-5,-8,1) (1,0,1) R04.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (2,1,4) (-7,-8,1) (1,0,1) R04.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (2,1,4) (-7,-8,3) (1,0,1) R04.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-4,1) (1,0,1) R04.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (2,1,4) (-5,-8,7) (1,0,1) R04.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (2,1,4) (-5,-8,5) (1,0,1) R04.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (2,1,4) (-7,-8,5) (1,0,1) R04.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (2,1,4) (-7,-8,7) (1,0,1) R04.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-4,3) (1,0,1) R04.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (2,1,4) (0,-1,0) (1,0,1) R04.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (2,1,4) (0,-1,0) (1,0,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo6.R04.NegY
