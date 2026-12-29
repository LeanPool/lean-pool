/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R10Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R10.NegZ
/-- Packed bitset 0 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask0 : Nat := sunMask% [
  "fccfcff98baafffffffaeaaafffffff88acafaaafaf88a8bfcfe9bfeafaafccefff8ff8ff88b8affbbbbg1",
  "3/98e8bf8da8afffffff88eaad447d554f6f5f446d7ffffff544fdd5466d5d4f6f5f5c6fdfccedf7666ff7",
  "66fff5d5fdf5546d5dcdedd5446d55f77df74c6d55456d5g12/df47c49f8aa85f46f61f42f07f66ef1f02e",
  "01f22f0ff82891f06813f22afdf4edf1f8fff1f02805ff6c45f56c59ff39f9f8681bfda88ffffff5f868ff",
  "447c4f402a2f80ac2f353ffff46c4f002c0f88afff48288fffffff632a2fc4efffffffff0f680f09680fcd",
  "afcff579fff97d1f05280fffffff0a6c0d567cf50f2af3a22f21362825666c4106fc05133f1f5e6cffffff",
  "f363fa2546fff58af9fbaaafa1432801fe2801f339f55e6c4117280ffffff1fa681g241/ee7e6b226a2ff2",
  "2b2ba66a2f66fe6b222e2b2f2fff2a2fafffffff622a2f6feffba2faff222eab232a2f262aabf33ffb3b7b",
  "3f676e6ffffffb2afa2d6c7c4bfaaaa10c2c212ca8054cfc410a6f0988af8f0828a1c8f853fe2a2ffffff1",
  "a8f8f9f8280ffffff11c3881f939f1086fc32f2a2ffffff998f88fdcfecfaaaaafffffffacaa8fcdeeffa8",
  "ee8ff8af8f88aa8fc9ea9feaaaaffcefffc8ffff8aaa8ff9aa8faeafaffdffff88ea8fcfeecfffffff88ea",
  "cg121/dffccffffff11f38253f38055f7cf11f3d155f7f4f9ff88fffffff7f3a255ffdffffffffdfb8833f",
  "3a211f7801ff39fbfffaa91f380ffffff11f7a0feffeebafafabefaaabafeaafffeeebbfffbfafffbfefaa",
  "afffffffefeeeg12/bafbeabafaaabffaafbffbbfbafeaag12/bafefaf667ef110fa0102f821253805c47c",
  "4b0f7c4988bfaf1f7991c0799362ba2ffffff18ff8f1ff3801013805557df1f139f32a7a2505bf0ffffff1",
  "08798ffd7c4ff12e0ff92c2ffdac8ff56e4ff9ac8ff12f0ff92c8ff16c1ff32e2ff5edfff1fcfff32cfff9",
  "ac8ffdac8ff13ffffb6e0ff52c0ffffffff96c0fccfdcfffffff00293decfdf7676f65006d0f00af0fff29",
  "85c079f7632b35f5fff580f9f5002905012907a6ff25f139f50a690d8da98ffffff72a6b6f57fdf103aafb",
  "f2aaf126acff46fcf116acf126afff0aa8f1ceecf362aff546edf5c6fcf502a9f98fa8f106a8f1f3b9f14a",
  "e8f127b8fffffff54fecfdf47d4ff02a09f02839f53f1ff46c49f02c09f8af8ff8a889f0691bfaafafffff",
  "f9f8f8f9f03829f12c29f4280bf139fdf86809f5280ffffff9fa6f0fec7ec5e46ff5cdece5e46dc5c46dc5",
  "c46cc5e46fdfee7ef5f46cd7e66ee5c4fdfffffff5e46df5d57dd5cc7cc5f5fdfdfcfcc5d5fecffffff5cc",
  "eccf447ef7042af31028fbaca8fffffffff02cf7447fff1939f3c0e8fb622af744edf391f9f7447cf3f128",
  "fb8ca8f3fdf9f39979f30539g133/df4fc45f46ecffffff32efa25446c4ffffff1002f0f082c81c168ffff",
  "ffff44fdf388f8f1002805457cf1ff2801f139f148f82f35397ffffff108e80ffffff10f2af1082f2f2ff8",
  "0dccecc1083cfb88ef8f08688fcf6c53622a2544edf988f8f100280901390f042a03f139f32a6f2g12/108",
  "680fe67e6f802a0faf2a25e46f4fc4fc41f02c05f46f4f8f2bc1c8689beaaaafffffff9ff8f1802801913d",
  "11947801f139f588680985288g12/"]

/-- Packed bitset 1 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask1 : Nat := sunMask% [
  "fccfcff98baafffffffaeaaafffffff88acafaaafaf88a8bfcfe9bfeafaafccefff8ff8ff88b8afbbbbbg1",
  "3/98e8bf8da8afffffff88e8ad447d554f6f5f446d7ffffff5447d55446d554f6f5f5c6fdfccedf7666ff7",
  "66fff5d5fdf5546d5dcdedd5446d55f57df54c6d55456d5g12/df47c49f8aa85f46d61f42f07f66ef1f02c",
  "01f02f0ff82891f06813f22af5f4edf1f0fff1f02805ff6c45f56c51ff39f1f86819fda88ffffff1f868ff",
  "447c4f002a0f00282f353ffff46c4f002c0f88afff08288fffffff632a2f44efffffffff0f280f01280f8d",
  "af8ff139fff9791f05280fffffff08680d567cf10f2af3222f21362805466c4102fc01133f1f5e6cffffff",
  "f363fa2546fff182f9fbaaafa1032801f62801f339f55e6c4117280ffffff1fa681g241/667e6b222a2ff2",
  "2b2b262a2f66fe6b222e2b2f2fff2a2fafffffff622a2f6feffba2faff222a2b232a2f262a2bf33bfb3b7b",
  "3f676e6ffffffb2afa2d4c7c4bfaaaa10828212c28054cfc41082f0988af8f082881c8f813fa2a2ffffff1",
  "88f8f1f8280ffffff11c3801f939f1086f032f2a2ffffff998f88fdcfecfaaaaafffffffacaa8fcdeeff88",
  "ae8ff8af8f88aa8fc9ea9feaaaaffcefff88ffff88aa8ff9aa8faeafaffdffff88ea8fcfeecfffffff88ea",
  "8g121/dffccffffff11f38213f38055f7cf11f3d155f7f4f9ff88ffffff37f3a255ffdffffffff9fb8833f",
  "3a211f3801ff39fbfffaa11f380ffffff11f780feffeebafafabafaaabafaaafffeeebbfffbbafffbfafaa",
  "afffffffefeeeg12/bafbaabafaaabbfaafbffbbfbafeaag12/bafefaf667ef110fa0100f821253805447c",
  "410f3c0988bf8f1f3991c07913623a2ffffff18ff8f1ff3801013805557df1f139f32a7a21053f0ffffff1",
  "08790ff57c4ff12e0ff12c2ffdac8ff56c4ff9ac8ff12f0ff92c8ff16c1ff32e2ff5edfff1fcfff12cfff9",
  "ac8ffdac8ff13ffff96c0ff52c0ffffffff96c0fccfdcfffffff00293decfdf7676f65002d0f002f0fff29",
  "85c079f7632b35f5fdf580f9f500290501290726fb25f139f508690d8da98ffffff72a6b2f57fdf103aaf3",
  "f2aaf126a8ff46fcf112acf102afff0aa8f1c2e8f362aff546edf5c6fcf102a9f98fa8f106a8f1f3b9f10a",
  "e8f107b8fffffff54fecfdf47d4ff02a09f02839f53f1df46c49f02c09f8af8ff8a889f0691bfaabafffff",
  "f9f0f8f9f03809f12829f42809f139f9f86809f5280ffffff9f86f0fc47cc5c46ff5c56ce5e46dc5c46dc5",
  "c46cc5c46fdfee7ef5f46cd7e66ee5c4fdfffffff5c46df5d57dd5c47cc5f5fdfdfcfcc5d5fccffffff5cc",
  "6ccf447cf3002af31028fbaca8fffffffff02cf7447fff1939f3c068f3622af744edf391f9f7447cf3f128",
  "fb8ca8f3f139f31979f30539g133/df47c45f46e4ffffff326fa25446c4ffffff1002f0f082881c168ffff",
  "ffff44fdf180f8f1002805457cf1ff2801f139f108782f15393ffffff108680ffffff10f2af1002f2f2ff8",
  "0dccecc1003cf988af8f08288fcf6c53622a2544edf988f8f100280101390f042801f139f32a6f2g12/108",
  "680fe67e6f802a0faf2a25e46f4fc4fc41f02c05f46f4f8f2981c0681beaaaafffffff9ff8f18028019139",
  "11943801f139f188680185280g12/"]

/-- Packed bitset 2 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask2 : Nat := sunMask% [
  "ffeg29/efeg11/bg11/eag14/efefffffbg24/ag18/77fffff7g48/7fff7f7fff777g10/7g10/77fffff77",
  "g140/effffbbg22/eg11/eg26/7fffeffffbffffffeg11/bfbfffag377/effbfabffffffbfffbeg10/efff",
  "fffffbfffeffffffffbffbffffffbbg11/bffffffffeeffffffbbbffbg24/bfffbb77ffff3fffbbg12/bg1",
  "7/3g29/77g17/bffbg23/eg27/bg20/eg16/eeffbffffffffeffffffffbffffffffeg144/77g22/7ffffff",
  "bg15/bg24/77fffbg11/bfffffbg24/bfffffffffeg23/eg11/eg17/effbg16/bbfffbg20/6fffff6feg11",
  "/eg11/efffeg17/7feg17/eg27/7g148/7g32/bfffffff7f3fffffffff7b3ffff7g10/7g12/7fffffbg18/",
  "7fffff3fffffffff3g13/efff3ffffffbg10/3fag11/effff76ffffbffff77efffffffff37afffff7g17/7",
  "ffeff3fabbfbfag18/eg18/bfbffaffffffbfbfffff7ffeffbffffffffeg16/bbg14/eg13/eg17/eeffeff",
  "fffffefffffffffeg17/eg11/efeg18/eg270/7ffffbg19/bg28/7g11/7fffbbffffff7ffffffbffbg25/3",
  "7ag17/efeffffffffbffbfffffffff3ffbffffffbbag10/3bfbff7ffeaffffff33affag20/6ffefb7fffff",
  "ffeg26/bfffeffffffbfefeeg12/7f7g11/efaffffffffbeffeg18/"]

/-- Packed bitset 3 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask3 : Nat := sunMask% [
  "g34/eg23/eg23/bg24/bg18/77g58/7ffffff7g11/7g17/7g626/bbffffffbfffbeg43/bg28/bffffbg36/",
  "3fffbg31/3g48/bffbg23/eg65/eeg247/7g46/bfffffffffeg35/eg17/eg19/bg317/7g11/7bfffff7g29",
  "/bg34/3g35/3g18/7g81/eg18/bg11/bg39/bg47/eg53/eg289/7ffffbg48/7g23/7fffffffffbg80/bg14",
  "/bffffffeg11/ag106/eg31/"]

/-- Packed bitset 4 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask4 : Nat := sunMask% [
  "g58/eg23/bg24/ag18/77fffff7g48/7fff7f7ffff77g10/7g17/77g625/ebffffffbfffbeg10/eg32/bg2",
  "8/bffffbg24/bffffb77ffff3fffbg31/3g48/bffbg23/eg65/eeg29/eg144/77g22/7g48/7g15/bfffffb",
  "g34/eg35/eg314/7g53/bfffff7g29/bg34/3g17/7g17/3g18/7g54/7g26/eg30/bfffffff7ffeg11/eg16",
  "/bg47/eeg52/eg294/bg79/bffbg80/bg14/bffffffeg11/ag138/"]

/-- Packed bitset 5 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask5 : Nat := sunMask% [
  "g58/eg17/eg30/ag743/bffffffbg24/bfffeg18/bbg28/bffffbg36/3ffffbg30/3g29/77g17/bg299/bg",
  "40/77g15/bg30/bg66/bg16/bg317/7g11/7bfffff7g29/bg34/3g35/3g18/7g10/7g11/3g33/eg43/bg11",
  "/bg99/eg41/eg289/7ffffbg19/bg40/7g11/7g35/7g53/bbg11/3fffff7g81/effffffbfffeg29/eg31/"]

/-- Packed bitset 6 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask6 : Nat := sunMask% [
  "g59/bg14/efeg30/ag18/77g54/7fff7fffff777g10/7g10/7ffffff77g238/bg387/bffffffbffffeg42/",
  "bbg21/effffffbffffbg36/3g35/3g30/7g17/bg268/7g46/bg25/7g15/bfffffbg24/bfffffffffeg53/e",
  "ffbg16/bg25/7fffff7feg23/efffeg17/7g19/eg27/7g191/bg10/bbffff7g29/bg24/3fffffffff3g13/",
  "eg21/3fbg11/effff76g10/7eg17/7g17/7fffffbfefffffeg18/eg18/bfbg17/7g14/eg46/eg17/eeg52/",
  "eg367/7ffffffbg28/bfeg17/eg23/bg10/bg11/bg160/"]

/-- Packed bitset 7 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask7 : Nat := sunMask% [
  "ffffdfffdg29/eg13/bbffbffbfdffffffff8ffbafefffffbbg13/98ffbf9dfdafffffff99fbbddffdf75f",
  "fffffffdg19/dg17/7f7fff777fff5f5fdff77g10/77ff7ffffff75fff7f55fdg138/7f7fffbffcfeg14/d",
  "dfeg21/7ffffd4g19/b3fffffeffffffffdff3f9dffafffffff1fff7g366/b73ffbffffffff7ffeg11/eg2",
  "0/7ff7f7ffffbb7fbffffffffbfffff77faaffffffbbbffbff7fffffffffbfffafd7ffd5bfbffb5fdfdf1g",
  "11/ddfffcdfcg13/cf3ffff3g16/cffffffff7g16/b3ffbfffffff998f89g23/9ffffffffdffdg20/bffbf",
  "fdfffff9ffffdffffffffb9fffffbg13/dfffdfffffffddffdg121/dfffdffffff7g10/dg12/7g22/bg13/",
  "dg11/7fff3g11/bfffff9ffffff73g10/bfffffbg10/bg55/bffbbffffbfffffffbbg146/d7fffff9ffffc",
  "ffffff9g10/ccg23/7ffffdfffffdg11/e9ffffeag11/0g16/d9fdffddffffffffcfdg14/dcfdeffcfffff",
  "ffff7fdfdfffffff7fdffffb8fdff3ffdfffffffffeff2ffffff51bff1d9dfd8g13/dffffff3fffffffff3",
  "g13/efff7f6fffffffffbfffff3fbffffdefff7feffff52ffffdfffff76g10/5efff377g15/dfffd5ff1ff",
  "9df4f8g13/dfdfcedfcfffffffffdfbff1ffbffbg10/afff1fdfffffcbff6faaffffffffeff6df5fbag18/",
  "5f5fff5fffcf5f5ffcg10/ee5g11/5fdfcdff7g17/7fffffffddffffeg15/7ffdg252/dfffdd7g41/5fff9",
  "ffffffffdffdfffffdff9fffffdffdfffffbbffffff5dfffbfbff9ffffffff9ff99g12/bfcg17/cfcg19/b",
  "fbffbffeffffbff8ffdffcff9ff9bffffaaffffffbfaffag12/b99f9bfffffff9dff9g20/dffdg12/bfdf9",
  "9g13/bff9fb9dffffbffd9g18/bfffd9g12/"]

/-- Packed bitset 8 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask8 : Nat := sunMask% [
  "g38/eg17/bg13/eg11/bg15/affbfffffbg18/7g55/7fff7f7fffff7g21/7fffffff7g623/bffbg76/eeff",
  "ffffbfbffbg24/bffffbffffff3g35/3g47/bfffbg69/bg11/bg207/7g22/bg29/bg11/bfffffbg510/3g1",
  "7/7g17/3g11/7g61/3fffffefeg18/eg23/bg10/efff7g11/efeeffffffffefffff7fbbg28/eg17/eg413/",
  "bg12/bffffbg27/eg17/efeg21/bffbffefffffffeg17/eaffffffffaffag120/bg17/"]

/-- Packed bitset 9 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask9 : Nat := sunMask% [
  "ffffdg51/bg13/eg27/ag75/7fffff7f7g11/7g11/7fffffffff7fffffff7g146/bffefeg17/eg66/bffff",
  "fbg378/bfbffbg44/7fffffffffbg21/abg30/dfffdfffbffbffffdf1g11/dg23/3ffffbg42/bfffbg48/d",
  "g20/bffbg23/9fffffbg29/dg125/dg17/dg35/bg29/bg11/bfffffbg100/bg155/dffffff9ffffcffffff",
  "9g10/ddg28/dg18/9ffffebg11/9g17/dg138/3g35/3g11/7g35/bg21/ddffbffdffefcg17/eg24/bg10/e",
  "fff7fdffffffbffefefffffffffefffff7fbbg18/5fffffffffcg17/eg21/7g17/7ffffffffdg20/7g255/",
  "dfffddg58/dg23/bbffffffdffffbffffbg11/ddg14/eg17/efcg24/bffefffffffeg17/abffffffffaffb",
  "g16/dg12/9g23/dg47/9g18/bffffbg12/"]

/-- Packed bitset 10 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask10 : Nat := sunMask% [
  "g38/eg14/bffbffbg10/effbafeg20/baffbfbfffbg18/77g48/7fffff7fff7f7ffff77g10/7g10/77ffff",
  "f77g169/eg54/eg17/eg378/bffffbg11/eg42/bbg20/eeffffffbbbffbg24/bffffbffffff3g35/3g30/7",
  "g16/b3g72/bg195/7g23/7g22/bg25/7g15/bfffffbg24/bg66/bg16/bbg310/7g18/bbffff3g23/7fffff",
  "bg24/3fffffffff3g13/efff7g17/3fbfffffffff7feffff72g10/7eg10/7efffff7g23/bfffffefeg18/e",
  "g14/bffbffbffbg10/efff3g11/effeffffffffefffff7ffbg28/eg17/eeg52/eg319/7g47/7ffffffbg28",
  "/bfeg17/efeg21/bg10/bffeffffffffbffffffffefffffffbfag28/bg40/bg24/bg28/bg17/"]

/-- Packed bitset 11 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask11 : Nat := sunMask% [
  "g56/bg13/afffafefffffbg15/ag17/bfffffffff7g47/7f7fffff7g11/7g21/7g157/efeg17/eg21/7fff",
  "ffeg19/bffffffeg396/bffffbg11/eg42/bfffbg17/aaffffffbfbffbg12/bfffbfffffffbfbfffffffff",
  "3g35/3g121/bffbffffffffbg13/bbfffffbg209/bg29/bg11/bg41/bg350/eg20/eg12/7g19/ag17/effa",
  "ffffff7fbffbg26/bfffffffff3g13/eg21/3fbfffffefffffefffff6g11/eg11/eg35/6feg33/bffbffbf",
  "fbg10/afff3fffffffebffefaaffffffffeffeg24/7fffffffffeg17/eeg12/7fffefff7g17/7g333/7fff",
  "bg35/bbg28/bg15/eg17/efeg19/bfbfffffefffffffag11/bfffffafffffffbfaffeg14/bfbg49/bg21/b",
  "g49/"]

/-- Packed bitset 12 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask12 : Nat := sunMask% [
  "g11/eg11/bg29/bffffeag16/eg30/ag18/77g17/7g11/7fffff7g11/7fffff7ffff7g18/7g10/77g143/7",
  "ffffffffefffffeg26/7ffeffffffff7ffeg14/bg411/ebbfffaffffffbffffafffffeffffffbffffffbff",
  "feg11/bffffffbbg21/effffffbbfffbfffffeg13/7g16/3ffffbg12/bg11/3fffff3g11/3bfffffffffbf",
  "fffff77g17/bg268/7g23/77fffffbg15/bf7g16/73ffff77g15/bf7fffbg17/efffffebg10/effffeeg16",
  "/eeg11/eg12/bbffefbbg16/bbg32/ea3fffef3ffffa7fffeeffffffbg16/b3fffeag12/3fffeabfffff7g",
  "22/ag137/eg23/eg17/eg11/bg13/bfffeg11/eg11/afbfffeg18/33g10/3ffffff7g10/37g16/37g10/7f",
  "ffff73g10/77g10/37g27/effffeaffffefbffffbffffeeg23/bbffffeg12/bfffffbg10/eg17/bg17/eg1",
  "0/eg12/eg16/eg12/eg28/eg38/7g35/3g23/bg29/bg166/77g10/77g10/7g12/7fffffbg10/77ffff7g18",
  "/3g22/b3ffff3g15/efffffffbffffff7g11/7g10/bbffff33ffefb3fffff7ffefffffff73g27/eg41/ebf",
  "ffffbfffeeg13/bg29/bg16/"]

/-- Packed bitset 13 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask13 : Nat := sunMask% [
  "g58/eag16/eg30/ag262/eg35/eg438/efffffaffffffbg28/eg11/bffffffbbg28/bbfffbg19/7g16/3ff",
  "ffbg30/3g29/77g17/bg299/bg15/bg24/77g15/bg30/bg65/bbg16/bbg400/3g35/37g17/7g10/77g10/3",
  "g28/effffeeffffeg37/bg111/eg41/eg338/bg10/7fffff7g47/7g42/7g11/bffff7ffffff3fffff7g10/",
  "73g27/eg41/effffffbfffeeg60/"]

/-- Packed bitset 14 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask14 : Nat := sunMask% [
  "g53/bfffffbg16/eg30/bg18/77g58/7g18/7g10/77g143/7ffffffffefffffeg29/effffffff7g17/bg41",
  "2/bffffaffffffbffffeg19/bfffeg18/bbg21/effffffbbfffbg36/3ffffbg12/bg17/3g22/bffffff77g",
  "17/bg268/7g23/7ffffffbg40/77g15/bfffffbg24/bg33/eg26/bffeffbg16/bbg32/ef7fffef7g35/7g2",
  "1/efffffff7g228/bg29/bg34/3g17/7g17/37g10/7fffff77g10/77g11/7g32/eaffffeg36/bbg34/eg17",
  "/bg28/eg29/eg41/eg319/7g35/7g18/bg28/3g42/7g11/bffff3ffffff3fffff7ffefffffff73g69/ebff",
  "fffbg18/bg46/"]

/-- Packed bitset 15 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask15 : Nat := sunMask% [
  "g11/eg41/bffffeag16/eg293/efffffeg29/eg11/eg426/ebbfffag24/bg10/eg11/bg36/bbfffbfffffe",
  "g30/3g35/3g22/bffffff77g310/77g40/7fffff77g15/bf7g28/bg59/bbg22/bbg388/bg11/3g18/7g16/",
  "3g17/77g10/77g10/bg28/effffeaffffefbg10/eg23/bbg70/eg23/eg16/eg41/eg338/bg59/3ffff7g30",
  "/7g11/7g11/bfffffbg11/7g10/73g69/eg10/eeg13/bg29/bg16/"]

/-- Packed bitset 16 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask16 : Nat := sunMask% [
  "g53/bfffffbg16/eg30/bg18/7g30/7g17/7fffff7g34/77g152/efffffeg29/eg439/bbfffag24/bg10/e",
  "g18/bbg21/effffffbbfffbfffffeg30/3g17/bg17/3g11/bbfffffffffbffffff77g286/7g23/77fffffb",
  "g40/77g15/bf7fffbg23/ebg15/eeg16/eeg25/bffffbg18/bg32/ea7fffff7fffff7ffffeffffffbg16/b",
  "3ffffbg12/bg11/7g22/ag258/bbg10/3g35/3g17/7bg10/7g45/eaffffeg12/eg23/bg35/eg17/bg28/eg",
  "12/eg16/eg41/eg338/bg35/bg23/3ffff7g15/eg14/7g11/7g11/bffff77ffeff3fffff7ffefffffff73g",
  "69/eg25/bg29/bg16/"]

/-- Packed bitset 17 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask17 : Nat := sunMask% [
  "g37/eaefffeaeebfffeffffbffbfeeefffaffeffeafeefffffbg13/baeebfbfffbfffffffbbfffffffff76",
  "f6fffff7fffffffffeeg10/6f6ffffeeffffffff7777fff66fff7f7ffff766fffefeff766fffff77ff77e6",
  "ff7676g34/62g10/aefaff2fffffaefbff2efbff33ffff6effffbfffffa6fafff6ffff76fffffbffffaefb",
  "fffafaffffffffb7g10/66feffeaeg14/bfffffeeefffeeffefffffff773fffeeeg15/af6eefefffeff77f",
  "ffffffffefafefffffff3f7fffffffffbg10/bbfbfbffffffbbg22/bfbffbfffffffbbfffbbbbfbbffffbg",
  "18/bbfbfbffffffbfbffbg243/7ffb6ffeafffffffff7fef6ffefbbbffbf6f6fffabffafffffffff7fff6f",
  "effbabffff2f2eefffffff6f6eeffffffbbbffbfef6fefffffff3bffbffffffbfaeebffeaef33faeb77efe",
  "fbbbffbbfafffffaeebffffff3ffbffffffff3bbfeg13/77fffffffbff33ffff33g10/bbbffbg252/7ff7f",
  "f73f3fff7f7fffbfffb77fffffbfffbg11/bg24/77fffffff3fffffffbfff3fbg21/efefffaeffafeeafff",
  "eeefbg11/effeag25/bfbfffafeeafffefffffffffbfeeg18/bffffffff2fee7fffff3ffffa7feffebfffe",
  "ebfafffffffff3f2ffb3f3ffbg12/bfffefbfffea7f7fffff3fffffffff7f7ffeffffff3fbffbg134/e6ff",
  "ffffff76f6fefeeefef6aefffffeff7fefffffbbfbfffffffabfff72e6faffffff7eeffeffbbff77bffbfa",
  "fafeg18/3f3effbfeaff377bfff6efffbfeeff76feffffaeffffeeff373bfff66eff7e7fff762affffffff",
  "766fffffbbfff7aeff7f7bg17/7ffffa6eaffefefff73fbffe6efffbffbffffffffaeeaffaefbffbffbg10",
  "/efff23fafffeeaff66eeffbfffffe6effffafbffffffffb7fbfff7ffffffff7fffef7e76fe7ff6fefeffe",
  "e7ef6fffeffef7f7fef7f7ffffeg10/7e7ffffff7ff7ef7eeff7fffffffeefffffeffffff7g269/76f7eef",
  "ffffff627fffeefee3f3feffffffff66fff7effef3f23eafef7ef7fffeeff73ffbfafeff373ffffffff37b",
  "fffffffff3bffff3feffffbfffffeffeebfafeffffffffbbfffffffefff3fffff6ffffaffff3e2feebbfff",
  "efe6fefff3fff7baffeg13/bbg10/aeeeefffffffeeefefeefeebfffefffeefffafefebfeeefbffbg12/ef",
  "fafaeeg15/bffffeeeebffbg14/"]

/-- Packed bitset 18 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask18 : Nat := sunMask% [
  "g38/bfffffbg14/bg10/efffafeg20/baffbfbfffbg18/77g48/7ffff77fff7f7ffff77g10/7g10/77ffff",
  "f77g146/effffeg72/eg17/eg378/bffffag11/eg19/bbffeg18/bbg21/effffffbbbffbg36/3g17/bfbg1",
  "5/3g11/3bbg16/7g16/bbg268/7g23/7ffffffbg41/7g15/bfffffbg34/eg23/eg32/bg17/bg30/2fff7ff",
  "fffbffffbg10/efbfafffffffffbfbffb7f7g25/eg21/7g149/eg17/effeffag17/bffbfffffffbbffffbf",
  "ffeg11/effffffffbffbfbfffeg18/3f3fffffffff3g17/7fffffffafffffffff3fbfffffffff7ffffff72",
  "g10/7eg10/7afffff7g26/effffeg33/bffbffbffbg10/efff3g14/eg17/bg28/eg17/eeg10/eg41/eg319",
  "/7g17/7g36/bg28/bfeg17/efeg21/bg10/bg11/bffffffffefffffffffag64/bfffebg21/effbg24/effe",
  "bg17/"]

/-- Packed bitset 19 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask19 : Nat := sunMask% [
  "g44/efefffffffffbg13/efffafeffffffbg13/baffbfbfffbfffffffbbfffffffff77g46/7f7ffff77fff",
  "7f7ffff77g21/77fffff7g144/6fffffefeg30/effffffff7fffffeg16/bg27/efffffff3g370/b7fffbg1",
  "1/eg23/eg13/7ffffbbg28/bbbffbg24/bfafffffffff3g11/bbbg21/3g47/b3g10/bbg256/7fffff7g12/",
  "bg27/bg41/bfffffbg43/bg14/eg36/bg44/2fffffffffbg11/bfffeg13/bfbffbbf3ffbg23/bffffffff3",
  "g21/bfbffbg134/eg33/7g18/bbffff3g18/bfff7fbffbfbfffeg18/3f3fffbfffff3g11/bfeg21/3fbfff",
  "ffeg11/6g23/afff7g25/efffffefeg15/bg11/efeeffbffbffbffbg10/efff2fffffffebffffffffbffff",
  "feffffffffbg28/ef7f7ffeg10/eg11/efffffffff7g17/7g26/eg306/3fbg41/7fffbfbffffbg10/3fbg1",
  "5/bfeg15/bfefeg21/bfffffeffffbffffffffeffbg18/affeg13/bbg10/beg21/bg16/ebfffeg17/effbf",
  "feg25/bg17/"]

/-- Packed bitset 20 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask20 : Nat := sunMask% [
  "g38/bfffffbfeg12/bg10/efffbfeeg20/bffbfffffbffffffffbfffffffff7g30/7g17/77ffff77fffff7",
  "g27/77fffff77g35/eg17/2g11/affbffffffff7fffffbfffffbffag20/affbfffffag28/eg470/7fffeg1",
  "1/eg13/7fffffbbffeg18/bbg28/bbbffbfffffeg30/3g17/bfbfffffbfffffffff3g11/bbbg45/bfbffbg",
  "252/7g23/77fffffbg57/bfffffbg23/eg11/effffeeg16/eeg49/bg30/7fee7fffff3ffffeffeffefffff",
  "fbfafffffffffbfbffb3f3ffbg12/bg31/7ffeffffff7fbffbg158/bg17/bffbg13/bg24/bffffbg22/7f7",
  "fffffffff3f7fffffeg23/efff3fbg11/7fff7f2g23/afffff7g25/eeffffefff7g49/efff7g61/eg12/eg",
  "16/eg341/eg17/efbg21/eg25/bffffffbg10/bg17/7g15/eg38/bffff7fffeffbg16/7bg30/effeg14/ef",
  "eeffffffffeffffbfffebfeg19/effbffeeg23/eg18/"]

/-- Packed bitset 21 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask21 : Nat := sunMask% [
  "g43/ebffbffffffffbffbfefffffeffffffbffffffffbg13/bbffbfbfffbffffffffbfffffffff77g47/77",
  "ffff77fff7f7g23/7fff77ffff77g36/6g26/bffbffbff3fffff6fffffbfffffag23/bffbfffffag20/6ff",
  "eg32/effeffffffff7fffffeg19/eeffffffff7g14/eg379/6fffeg11/ef7g17/abffag13/6ffffbafffff",
  "3g22/bbbffbfefffeg30/3g11/bbbg21/3g11/3bbg45/bg270/7fffffbfffbfffffffbfffbg53/bfffffbg",
  "43/bg11/effebg34/ebg13/bg33/effffff3ffffeffffffbfffeg13/bf3ffb3f3ffbg18/bfffeaffffffff",
  "3fffffffff7ffffeffffff7ffffbg144/76fffefeg16/7g24/3g24/bffffafffeg18/7f7fffffffff3ffff",
  "ffeefffbfeg21/3fbffffeeffffeffffffag23/afff7g28/eg34/eeg22/eg12/eg16/eg42/efffffeffffe",
  "g11/eg53/eeg283/eg17/eefffbfbfeffffffffeeffffeffeg25/bfafeffbg10/bfbg37/eg17/eg14/afff",
  "fffffeffbg48/effeffffffffeffeffeffebfffeg12/ebfffeg17/effbffeg24/ebg17/"]

/-- Packed bitset 22 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask22 : Nat := sunMask% [
  "47f64f4221f0f62f0f4ff1f0g19/66e446f3ff65b319546ffc4462f08f2380f5b3111533115fff00042a00",
  "06220005af0ffdbb9f957f5757731f1g12/dbb9bffbbdfffffffff77df553bf715b31b9577f77533fb1f33",
  "33f5b3935537135f3313953f171533f315f31f1d3313f76ff677a22f3ffffff3f63f23222ffbbafaafffff",
  "ff66666323f223333b3f66f66baaffefabeaf3bf226766676f3333f36ba2233222a3a32f27f666ff6f6c58",
  "262f09aea8fffffffcaea9f9bfe88fffffff666f413ffd113739f466ff4137f91ffffff0b6f82367f88f26",
  "38213fb930662809b77ff0363c14ef455ffffffcaa8ffffe1f26b223fdbacfcfffffffe64544a3f135b3f9",
  "1ffffff4a2f12fa301f5b31f95aa05ffa20104aa1145b31116a20f06a2091defcff9aa8f89ba8ff9feff89",
  "ba8ffbbaefaffffffffecfc9abffcfbb9f9deeffd9abff8fefcffffffff9aa8fffafcf89aaafcdeecfd9aa",
  "ffa9aa8f9c6fc4542f0f862f81f5ff1f143f01ffbfc88fffffff7f4f4caff8fdbf9d946ffc442ff00faf20",
  "f4bf00072f222f2ff32fffffff2f1006af0f04ff02146f445223ff0fff80f4f71f002301g14/6744c933f1",
  "15775dff67f448affa8f2780fcbb88812f020faf98802b0008a30000a30f502310146f64defaefac66e4f0",
  "f6ff986261f9faec8g13/63f0c173799666f4c062f08g12/173719fe260806b6282626aa0e66f8062609f7",
  "ff751331f113391fff71ff5f311f9bbdd9fffffffffddd173f11f73191dfffff9bbff9ff311f9fbd993b33",
  "33f3311513b1119fb9991b31fff73315ffffff5f74ff466c4f4f65f46e6f7fdffdddg13/77f445777d5cee",
  "fcc466ff4fefccf4f64c4766444f66cf466e7efcef4465f75fd46655557f5d5fbfbfb73fb3f5ff1f153ff1",
  "f9bfd99fffffffffddd13ff11fff19957ff5533ff33f7f19ffff73313f911f3f15ff3fbd1fff1111bf1f93",
  "7f11166fd6d32a9fc22a96f2fedf8f2a93g14/6ed6c26bf2f33bdbf66effc22af2ff7fdff3bb93933bf39f",
  "fa92822a92f22bf2a2fa9f822e92bfef667feeefef22a2ffffffff3337ffbfeaafffffff7777ff33f2af33",
  "bb3f66f67fa6f22fffffffb2232f32222fa222bffe222f22a26fffffff2a233f6f447f222f0f2384fffe9f",
  "8f2205ffbbdd9fffffff66444f2bfc0f331d1f66f46ff7f55f3f05fff60f0f260c0f22060f2a0f0fffffff",
  "e6ff6f2244946f4c5ffffff666c5f4f6fff0220ffdffcceg12/137f11ffffff466f448aaf88f2b84ffffff",
  "f322082ffffff02af110220041b39f5137111f6f445ff20f12b280f3ff1f1222f1fbfacc9fffffff6644d2",
  "2bf8133fbf3666f45226f01f2701ffba889766445fea889f2a00122a1252f20f12224415ff7555f77f55f3",
  "f1f5ff3f17f731fdfbf9bg10/dd7f3f117f33b35f7f555fff31ff331f5f33117f3f3bffbb99fff7555f331",
  "15ff3f1ffffff46f6655777f5cefecf4f77f44f76ffdfffccfffffff67f44ffffff5777d5g13/77f7f4f76",
  "44567645f7f757d6f644f6f6454e76ff667667g120/66f677ffffff222eaf3f73f3afaaffbbaeaafffffff",
  "666f6f23f223337b3ffffff2f2f6ff232afab2222b222f6f32226eaabaaaaaaaafa23f222222f46ff45226",
  "ff2g12/222f1f9fbf88fffffff66f44023f20f33f9546ef440a3f00f23f2f0b2f00122f28f22f0002af000",
  "23f0f0a2ff0022f0g13/8aa88f8fe9f88aba9f9fac8afffffffeeccc8aff889bb999cfefcecaff88fefccf",
  "8bb88adaa98afaa898bbbbbbaaaaaa8be8fc8aa889eefccdfba8f8ffffffafebfaaaae9fbbac88ffffffff",
  "ecccfabfc8fbb9f9eeefeeeabf88fabcaffbaaf8fffffffba88cffffffafe8c8aaa8f8ffffff"]

/-- Packed bitset 23 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask23 : Nat := sunMask% [
  "46f44f4221f0f22f0f4ff1f0g19/664446f3ff253319146ff44422f00f2300f5b3111533111fff00042a00",
  "04220004af0ffdbb9f957f5755331f1g12/dbb9bffbbdfffffffff775f5533f315331b1577f75533f31f33",
  "33f5b3131533131f3313153b131533f315f31f153313f76ff673222f3ffffff3f63f23222ffbbafaafffff",
  "ff66666323f223333b3766f66baaffafabaaf3bf222766676f3333f32b2223322223a32f27f666ff6f6c50",
  "262f08aea8fffffff8aea9f9bfe88fffffff666f413ff9113739f466ff4137f91ffffff0b6f80127f80f26",
  "38013f3910262801b73ff0363814ef455ffffffcaa8ffff61f06a223fdbacf8fffffffe64544a3f115b3f9",
  "1ffffff4a2f10fa301f5b31f15a201ffa20104aa1105b31114a20f04a2011defcff9aa8f89aa8ff9feff89",
  "aa8ffbbaefafffffffeecfc9abff8fbb9f9deeffd9abff8fefcffffffff9aa8fffaf8f89aa8f8deecfd9aa",
  "ff89aa8f946f44542f0f042f81f5ff1f142f01fdbfc88fffffff6f4f4caff8fdbf99946ff4442ff00f2f00",
  "f4bf00072f222f2ff32fffffff2f1004af0f04ff00146f445023ff0fff80f0f71f002301g14/67444133f1",
  "15775dff67f448abf88f2300f8bb88812f000faf98802b0000230000a30f102310146f64dafaefa466e4f0",
  "f67f906261f9fae88g13/63f08173799466f4c062f08g12/173719f6260806b60826262a0e26f8062609f7",
  "ff551331f113391fff71ff1f311f9bbd99fffffffffddd133f11f33191dfffff9bbff9ff311f9bb9993333",
  "33f3311113b1119bb9991b31fff33111ffffff4f74ff466c4f4f65f4666f7fdffdddg13/67f445775d5cee",
  "fcc466ff4fefccf4f6444566444f664f466e76f46f4445f75f546655557f555fbfbfb33fb3f1ff1f113ff1",
  "f9bfd99fffffffffddd13ff11fff19157ff5533ff33f3f11ffff33313f111f3f11ff3f111fff1111bf1f11",
  "3f11166fd6d22a9f822a92f2fe9f8f2a93g14/6ed6c22bf2f33b9bf66effc22af2ff7fdff3bb93933bf39f",
  "fa92822a92f22bf282fa9f822a929f6f667feeefef22a2ffffffff3333ffbfeaafffffff7777ff23f22f33",
  "3b3f66f67f22f22fffffffb2232f22222f22223ffa222f22222fffffff22233f6f445f220f0f2384fffe9f",
  "8f2205ffbbdd9fffffff66444f23f40f331d1f66f44ff7f55f2f05ffb20f0f22040f22040f2a0f0fffffff",
  "e6ff4f2204146f445ffffff466c5f4f6fff0220ffdffcccg12/133f11ffffff466f448aaf88f2300ffffff",
  "f122000ffffff02af110220001b31f1133111f6f445ff20f122280f3ff1f1222f1fbfac89fffffff664452",
  "23f013333f3666f45222f01f2301faba889766445faa889f2a0012221012f20f12220015ff7555f77f55f3",
  "f1f5f73f15f331fdfbf99g10/dd5f3f117f33b35f7f555fff11ff331f5f33117f3f33ffbb99fff7555f331",
  "15ff3f1ffffff46f6455777f5cefecf4f77f44f76ffdfffccfffffff67f44ffffff5777d5g13/77f7f4f76",
  "44567645f7775546f644f676454e76ff667667g120/66f677ffffff222a2f3f73f3afaabfbbaeaafffffff",
  "666f6f23f223333b3ffffff2f2f2ff2322f2b22223222f2f22222aaabaaaaaaaafa23f222222f46ff45222",
  "ff2g12/022f1f9bbf88fffffff66f44023f00f33f91466f44023f00f23f2f0b2f00122f00f22f0002af000",
  "23f0f0a2ff0022f0g13/8aa88f8fe9f88ab89f9fac88fffffffeeccc8abf889bb999ceefcc8aff88fefccf",
  "8bb8889aa988faa898bbbbbbaaaaaa8ba8f88aa889eefccdfaa8f8ffffffafebfaaaa89fbbac88ffffffff",
  "ecccfabf88fbb9f9eeefeeaabf88fab88ffba8f8fffffffaa888ffffffafa888aaa8f8ffffff"]

/-- Packed bitset 24 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask24 : Nat := sunMask% [
  "ffffdg45/bfffffbbbfffffdfffaf8fffb9cffff9g16/adg16/bfffffffff7g17/dffdg26/5ff5ff7f7g11",
  "/77ffffffffdf77f7ffffff5ffdf7g142/d5bffffbffefffffffffdfefffffffcg13/dffff1ffffbfdf6g2",
  "0/3bffff9ffffff9ffff3ffffffff7fffdffff7g21/9fbffbbffffeffdg22/ddffffffffefdg10/df9ffe8",
  "g10/edfdffffffffaffbffbff9g120/dffddddffffdfffcdg16/cfdg16/efdffdddffffffdfffdfffffeg1",
  "0/eeg29/edffffffbfbffbffffffff75f7ff30g20/bf3f93ff7fdfff7fdfbfffbg10/8fffff0abffffffff",
  "fcg20/dff7ddffbffbffffdf1fffffdfbfffdffffdg18/1fff99g36/dffefdffffff5ffffdg17/dg14/bff",
  "ffffffdg20/bfbbffffffffbfffffbffffffff9fffffbg29/dg15/cffffeg12/dddg16/cdffffffffeffff",
  "feg12/dfdg14/eg14/dffefddfffdfdfffffbffffff5ff1f55g32/9f95fffff3ffffffff9ffffffffbffdf",
  "1fffffffffbf3ffffff3fffffbffffffffdfdbffffdffffefbffdf9fffdg20/bfffaffffdbg16/dfffffdf",
  "dbfffbg24/dg129/5d7ffbff9fffbcffff9f9ffaffffffdddg14/bfc9g10/dfffffdffff3dffff9f9fff9f",
  "9fffffffff9f1ffffffff6ff7ffefefdffdg11/cffffffff7ff0fffffcg14/7ffff3ffffffdfffffdfffff",
  "fff8g11/0f3ffffff5ffff3g12/dffffbffffd7ffbffbffe8af3ff9f37fefffffeccg15/bfcf3ffbf3ffef",
  "ffffefcfff7fdffff8fbff7fefffffffffecf7ffffff3f2ff3bfbfc3ffffd5fffffdff7f9f5ffff17ff3ff",
  "dfffdg13/7f3ff1ff33b35fffdf7fffbfffbbdffffff9ff7fbbg11/7ffffff5ffff1fffffffff7ff5ffffd",
  "fffecf5f77f55f7effffffeg21/7fd5g14/7ffffff6fddff7g11/ef7ffffff5f7g132/7f7g12/7f77f7fff",
  "fffffeeeg15/7ff77f77f7ffffff7f6fefff76effffeffff66f7g20/6ff7ffffffdfffdd7ffffbg12/3f6g",
  "21/9fffabff7fffffefdfff7fcfff7fffffffff9fffa9ffffff5feff9ffffff9f6fffffef8g15/e9ffffff",
  "ffbfbbffffefcg19/bfb999ffefdfffff8ffffdcffff9fffffdabffffffbfbbfbffffffbfffffbfaf89fff",
  "ddffffff9g21/dddg16/d9g16/9ffffdfffffbf9g29/9ffffff"]

/-- Packed bitset 25 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask25 : Nat := sunMask% [
  "ffffdg45/bfffffbg13/cfffbfeg21/ag17/bg57/5fffff7f7g11/7g11/7ff7ffffff5ffff7g143/7fffff",
  "bffeg19/eg27/6g26/bg11/3g12/dffff7g366/bfbffbg36/bfbfb3ff7fffffffffbg21/abg30/dfffdfff",
  "bffbffffdf1g11/dg23/1fffdbg36/dg34/dg23/dg20/bffbg14/bffffffff9fffffbg29/dg125/dg17/dg",
  "35/9ffffff3g22/3g11/3g12/bg11/bfffffffffeffffffbg28/eg35/bg155/d7fffff9g11/9g10/ddg16/",
  "eg11/dfffffdg12/9fffffbg11/1g11/7g59/3g42/dffff3g36/3g15/dg19/3g70/7fffffdg38/bff3g20/",
  "bffffffffbff7ffbg11/7g11/1g12/5ffffdffffcf5f7ffdg10/eg21/7fddg14/7ffffffffdg161/7g12/7",
  "f7g13/eg18/7g20/7fefffffffff7g26/7ffffffdfffddfffffbg40/bg11/dfffffdg17/bbffffffdffffb",
  "g32/eg17/efcg24/9ffefdfffffcg17/abffffffffbffbg14/afc9g11/9g23/dg17/bg29/9g36/"]

/-- Packed bitset 26 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask26 : Nat := sunMask% [
  "g68/efeffffdeg21/eg75/7ffdff7f7g11/7g11/77ffffffff7ffff7g144/bg27/eg18/7ffffffff7g21/b",
  "g16/7ffffffff7ffffffff7g21/dfffffbffffeg35/eg17/eag10/eg11/afffffbg251/bffbfffffffff7f",
  "fff32g24/bfff7fffff7g24/2bbg38/bfffffffff3fffffffbg27/3g53/7g22/dg14/bffffffffdg20/bff",
  "bg14/bffffffff9fffffbg29/dg33/dfdg16/eg30/dg29/dfffffdfffdfdg17/57g32/9f97fffff3ffffff",
  "ffdg13/bg11/7ffffff3g16/dbg11/bffff9g24/bg35/bfffbg154/df7fffff9fffbfffff9f9fffffffffd",
  "fdg39/bfffffff9g17/5g11/7ffffeg28/2fffffeg41/bg11/2g40/bfffffffff3fffff7fffffffeceg17/",
  "ef3fffffffeg25/efffffffffeg11/efffffbfeffffff7fffffdg12/7ff7g20/7ffff7ff77f77g13/bbfff",
  "ffffdff7g14/7ffffff7ffff1g251/7g47/77f77f7ffffff7f7fefff7eeg10/eg25/7g11/dfffffbg12/bg",
  "23/bfffafffffffffefffffffeg13/bfffabffffffffeffdffffffbfeg24/9g10/bbffffefeg22/9f9ffeg",
  "12/deg11/abg26/bff9g11/9g21/dfdg39/dfffffff9g29/9ffffff"]

/-- Packed bitset 27 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask27 : Nat := sunMask% [
  "ffffdg45/bfffffbfbg11/8fffbfcg21/ag17/bfffffffff7g17/dg29/7fffff7f7g11/7g11/7ff7ffffff",
  "5ffff7g142/d5ffffffffefffffffffdfffffffffcg23/bfdf6g38/7g12/dffff7g371/bfffffffff7g48/",
  "bg10/efffff2abg34/dfffbfffffffdf1fffffdfffffdg23/3fffbg37/dffeffffffff5g46/dg20/bffbff",
  "ffffffbfffffbffffffff9fffffbg29/dg125/dg12/5ff3fdg33/bfb5g28/3g18/bg17/bfffffffffefbff",
  "ffbg64/bg155/d7fffff9ffffdffffbf9g10/ddg28/dfffffdffffbdffffff9fffbfbg11/1g11/7g21/eff",
  "ffffff7ff2fffffeg14/7g26/eg11/2ffffffff7ffff3g22/dfffbfffffffff3ffbg10/eedg19/3ffbffff",
  "efffffefdfff7fdffffeffff7g11/eeffffffffbf2g14/7fffffdff7fdg10/3ffdfffdg15/bffbffbbfbdf",
  "ffffffffbfffbbfffffffbff7fbbg11/7ffffffdg17/5ffffdfffecf5f77fd5ffeffffffeg21/7g17/7g12",
  "/7g272/dfffdd7g17/7g27/bg11/dfffffffff7g13/bbffffffdffffbffffffff7fffffff9g15/ebffffff",
  "ffbffbffffefcg19/bffbfbffeg13/cg11/abffffffbfbffbg14/bf89g11/9g22/ddg17/bg16/9g12/9g36",
  "/"]

/-- Packed bitset 28 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask28 : Nat := sunMask% [
  "ffffdg45/bfffffbbffffffdfffafcfffb9eg21/edg16/bg27/dffdg26/dffdff7f7g11/77g10/77ffffff",
  "ff5ffdf7g162/dfefffffffcg23/bfdf6g33/dffff7g17/7g21/dfffffbg30/dg11/dg12/dfffdg11/dfdf",
  "fffffffbfffffbg126/dfddffffdg40/efdfffddffffffdfffdfffffeg10/eeg30/dg11/bffffffff75f7f",
  "ff0g22/7f9bff7fdfff7fdfffffbg16/0abfffffffffcg20/dfffffffbfffffffff1g11/dg23/1fffbg37/",
  "dg11/5g22/dg23/dg20/bffbffffffffbfffffbffffffff9fffffbg29/dg20/eg12/dddg16/cdffffffffe",
  "g20/dg14/eg14/dffffddfffdfdfffffbg11/55g32/9f97fffff3ffffffff9g11/dfbg18/bg17/bg11/bff",
  "ffbg219/df7ffbff9fffffffff9f9fffffffffdddg17/dg10/dfffffdffff3fffffff9g15/df5ffffffff7",
  "ff7fffffffffdg20/7ff0fffffcg14/7ffff3g21/cg11/0g13/7g17/bffffdfffbfffffffff3fffff7feff",
  "fffedcg19/3fffffffeg23/7fefffffffffedffffffff7f6fffffbfcffffff7fffffdffffffdffffffff7f",
  "fdg19/3ff1ff77f7dg13/bbfffffffdff7ffbg11/7ffffffdffff1g251/7g44/7ff77f77f7g26/eeg22/6f",
  "f7ffffffdffffdg18/bg23/9fffafffffffffefdfffffeg17/abffffffdfefffffffff9feg33/bffbffffe",
  "fcg22/dfdffeg13/eg10/dabg18/bfffffffbfd9g11/9g21/dddg17/9g16/9ffffdfffffff9g29/9ffffff"]

/-- Packed bitset 29 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask29 : Nat := sunMask% [
  "fffffffffdffffffffeg29/effffffffdg10/efeffffdeg21/eg12/dg35/dfffffdg11/dff7ffff7fffdbb",
  "7f7g11/37bf7fbff7ff77ffffffff7ffff7g14/bg129/affffbg12/efefffffffefffffffffeffdffffffb",
  "fffbfffffffbffff9g16/abg29/bg20/edfffffbffffedfdfffffffffdfdffffff7f7ffdffffff7f6fffff",
  "fdff7f3ffdffadg10/effdffffff6f2bffffbg128/5eff4fdfffdg11/cg17/cfdeg11/6g10/5fffeg11/6g",
  "20/6ffff5fffff5g11/bffffffff75f7ff70g17/cffff7fbfff7fffff7fefffffbbg11/bfff0abg11/7g24",
  "/efbeffffffff2fffffffb7fffffeg20/3ff7bg28/7g20/6g17/7ffff9ff7g11/3ffffffffdg11/dg18/bf",
  "fff9ff3fbfbfbff9ff3fbbg18/3f3fffffbff5ffffff7ff6g11/5f5effffffffdfdg16/e57ff7f7efffef7",
  "ffff5ffffff7ffff5g12/6g11/7ffdfdfffff5fffffdfffbfbg11/1fffffffffdfdg11/dbffffdfff9f97f",
  "ffff3ffffffff9g11/9fbg11/dffffffbff9fffffff9fffffdbg11/3ffff9g22/ef2fffff7fffff6fffffb",
  "fffbfffffff3g29/6ffff9ffffabfffff7ffffffff7g11/bbg22/7fefffffffff6fffff6fb3ffffffff3ff",
  "fff67g10/eg26/7ffb3f9fff9fffff9f9ffaffffffdfdffffffffeceffffff5g17/5fff2ffffeff9g17/5f",
  "fffffff6ff7ffffeg16/dffefffffaff0fffffcg14/3g17/bffffffff9g11/0g20/3ff9g16/bfffffffbf3",
  "fffffffefffffffeg11/efffffaf3fffffffeg13/bfffafffff7fefffffffffefffffffff7f6fffffbfeff",
  "ffff77ff7fdffffff7fffffff73g20/7f7ff5ff77f77f7g11/bbffffbffdff3ffbg11/5g11/1g251/7ffff",
  "ffff7g17/eg12/effff7ff77f77f7ffffff7f6fefff76efff6ff7ffeeg22/6ff7g11/deg17/ag23/afffaf",
  "ffffbdffefefffffa9g16/abffffffefeffdffffffafeg24/9bfefedfdafbbffffefefffffffffededffff",
  "affffdfdefefeg11/efffffffffb9abg18/bff9fdffbff9fffffffffdf9g21/dfdg11/dfffffdfff9g12/b",
  "ffffdfffffff9g27/9f9ffffff"]

/-- Packed bitset 30 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask30 : Nat := sunMask% [
  "g147/dfffffdg23/dff7f7g11/7g11/77ffffffff7ffff7g144/bg17/efefffffffeg112/bffffeg23/7g1",
  "1/6g11/3ffffffdg10/eg11/2fffffbg128/dfffffdfffdg11/dg91/dg21/5ffff70g22/7fbfff7fffff7f",
  "eg22/0g38/efbfffffffff2fffffffb7g26/3g53/6g22/dg14/bffffffffdg38/bfffffbff9fffffbg29/d",
  "g33/dfdg16/edffffffefffeg18/dg12/eg16/dfffffdfffffdfffffbg11/5g24/bffffdfff9f97fffff3f",
  "fffffffdg11/9fbg18/bg16/dbg11/bffffbg24/bg59/efffffffffag126/7fffff9fffbfffff9f9ffbfff",
  "fffdfdg17/dg21/3fffffff9g17/5ffffffff7ff7g21/dffffffffeff0fffffcg41/9g11/0g40/bfffffff",
  "ff3fffffffefffffffeg17/ef3fffffffeg17/afffffffefffffffffeg11/efffffbfeffffff77ffffdfff",
  "fff7ffffffff7g20/7f7ff5ff77f77g13/bbffffbffdff7g14/7g11/1g251/7g26/eg20/77ff7f7ffffff7",
  "fefeffff6efffefffffeeg22/eff7g11/deg17/ag23/afffafffffffffefefffffeg17/ebffffffefeffdf",
  "fffffafeg24/9bfffffffefbbffffefeg25/efefeg11/eg10/debg26/bff9g11/9g21/dfdg17/dg21/dfff",
  "ffff9g29/9ffffff"]

/-- Packed bitset 31 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask31 : Nat := sunMask% [
  "g147/dg25/7fffdfbg14/77g10/77g158/ag17/efefffffffeg19/bg11/bffffbg47/bg56/7g11/7g11/3f",
  "ffffbg29/bg128/5fffffdg15/cg43/dg15/6g25/7fffff7g21/5fffff0g24/bg11/efffffbg16/0g38/ef",
  "bfffffffff3fffffffb7g26/3g53/6g22/dg14/bffffffffdg35/9ffbfffffbff9ffbg29/bg27/efffffff",
  "fdfdg17/dg29/dg12/eg14/dfdg11/dfffffbg11/1g24/bffffdfffdf97fffff3ffffffffdg11/dg20/bg1",
  "0/bffffffbg16/bg24/7fffff7g11/bg41/6g10/bg26/bbg22/7fefffffffff6fffff7fb3ffffffff3ffff",
  "fe7g10/eg26/7ffbff9fffffffff9f9ffaffffffdfdg17/5g17/5fff2ffffeff9g17/5g11/7g24/efffffa",
  "ff0fffffcg32/bffffffff9g11/0g20/3ff9g16/bfffffffff3fffffffefffffffeg19/3fffffffeg17/ag",
  "17/eg17/bfeffffff77ffffdffffff7fffffff77g20/7f7ff5ff77f7ff7g20/dff3g14/5g11/1g299/77ff",
  "7f7ffffff7fefeffff6ffffeffffffeg25/7g30/bg23/afffaffffffdffefefffffedg24/efeffdffffffa",
  "g43/efeg25/efefeg21/bbg23/bffffbffbg11/9g21/dfdg17/dg29/9g27/9f9ffffff"]

/-- Packed bitset 32 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask32 : Nat := sunMask% [
  "g57/dg10/efeffffdg22/eg12/dg35/dfffffdg23/dbf7f7g11/77g10/77ffffffff7ffff7g144/ag17/ef",
  "efffffffefffffffffeffdffffffbfffbfffffffbffffdg16/ag52/dfffffbfffffdfdfffffffffdfdffff",
  "ffff7g11/7ffffffdfffffffdfffdg13/dffffffff3fffffbg128/deffffdg33/cffeg22/dfffeg11/eg43",
  "/bfffffffff5f7fff0g17/cg24/bbg15/0ag37/efbfffffffff3fffffffb7g26/3g53/6g22/dg14/bfffff",
  "fffdg35/9ffbffffffff9g60/effffffffdfdg17/dffffffeg10/dg11/dg12/eg14/dfdg11/dfffffbg11/",
  "5g23/dfffffffff9f97fffff3ffffffff9g11/9g20/bffdfffffffbg46/eg66/bffffabg26/bbg22/7feff",
  "fffffffefffff6fb3g15/7g10/eg26/7ffbff9fffffffff9fdffbffffffdfdfffffffffdfffffffdg17/5f",
  "ff3fffffff9g17/5ffffffff7ff7g30/eff0fffffcg14/7g26/9g11/0g40/bfffffffff3fffffffeffffff",
  "feg11/efffffff3fffffffeg23/7fefffffffffefffffffff7f6fffffbfeffffff77ffffdg14/77g20/7f7",
  "ff5ff77f7ff7g11/bbfffffffdff7g14/5g11/1g251/7g39/efffffff7fff7f7ffffff7feffffff6g10/ee",
  "g22/eff7g11/deg17/ag23/afffafffffbfffefffffffedg16/afffffffefeffdffffffafeg33/afbbffff",
  "efeg25/efeg13/eg11/ag19/bfffffffbffbg11/9g21/dfdg11/dfffffdg16/bffffdfffffff9g27/df9ff",
  "ffff"]

/-- Packed bitset 33 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask33 : Nat := sunMask% [
  "fffffffffdg38/effffffffdg10/efeffffdg22/eg12/dg56/7ffffffffdg17/7bfffffffff77g158/eg17",
  "/efefffffffefffffffffefffffffffbg11/bg21/eg51/eg11/eg21/7f7fffffffff7f6fffffffff7f3fff",
  "ffeg11/efffffffff6fffffffbg132/4g17/cg17/cg29/eg11/6g53/5fffff0g17/dffffffbg17/bg16/0e",
  "g37/effeffffffff3fffffffb7fffffeg20/3g53/6g37/3g47/bfbfffbfffff7g29/bfffffffff7ff6g11/",
  "5ffeffffffffdg44/7g17/6g14/dg41/dg14/bffffffffdff7fffff3ffffffffdg11/dg20/bg157/bbg22/",
  "7fefffffffff6fffff6fbfffffffff3ffffff7g10/eg42/9ffffbffffffdg11/ceg28/2g68/aff0fffffcg",
  "32/bg20/0g50/3fffffffefffffffeg11/efffffff3fffffffeg13/bfffafffff7fefffffffffeg17/bfef",
  "ffffff7g11/7fffffff77g20/7f7fffff77ffff7g23/7g318/eg11/7ffffffff7feffffff6ffffeffffffe",
  "g38/eg17/ag23/afffbfffffffffefffffffbg25/efefffffffffag29/efefffefbbffffefefffffffffef",
  "efffffafffffffefefeg23/eg22/bffffbg12/dg23/dg36/bffffdg35/9ffffffff"]

/-- Packed bitset 34 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask34 : Nat := sunMask% [
  "fff7dffff5f5g32/eeefff3ff7ff33b7ffffd5ff3f8dffb89fffff97fffffffff7dfffa89dfff1ddfffcff",
  "ffbdfdfffff777f5f7g12/dbfdbg16/dffffffff7f77bf577ff77b7fb7f377bfdbffbfff7fb7ff75bf53f5",
  "f357fffb5ffdf7f3f5bffffff77feeffffffff3f63ff3ff7ffbfeffbffffffffefff3f7ff33f73ffff6ff7",
  "bg11/bfffffffe6ffffffffbffaf3bffbfb7f7ff7fff6fff7ffd5d6e6f5g12/daef9ffbfecdfffffffeeff",
  "dffffff3773ff566ff51b7f95ffffff9bff9fffff8fff638f53fb9716f2fdffffff13f7f5fff7g17/dffff",
  "f7ffdffdg11/ddfff7ff77f7ff7ffffffdfffdfff77ffdffffdfff5dfff75dffffddd5ff7dd7f7ff77ff5d",
  "5g120/d7fdfd56f4fdffffff5ff1fd73ff9ffbfcf9fffffffffcffdfff8ffffbfff7fffd5aff8dfbf28fff",
  "ffddfff2abffffbffffffff2f1c97ffcfd5ffdb9fff7f7f6fff7ffffffff75f7f2f0bg14/efcffff3f93ff",
  "77fff6ffd7faffbff3f8cffbff9ffff0a3fffffffbb88bfef0cbff7cf7ffffffd7ffdfffeeffffffff1fff",
  "ffffe69f9fbg21/3fb7ffffffff5fbf8g16/79fffa78f17b7af37f6ef5fffff17f68ff7fff5g21/19ffbbf",
  "d9g14/3f91f733b3fffffffbbffdff31dffffff9ff73f3ff33fff3b591fffdfdfffdfff7f7d5ffffff7ff6",
  "g14/7eefffdffdddg14/7fc57777f7deefdddffffdg10/d5ffffffffecff77e7efdef6cffffdfdf6f5d5ff",
  "fdddg12/5ffff553ff9f9bfdd9g11/dfffffffffbbb5fffd53bffb7f7f19g10/d93fff5dffffbfffff1d9g",
  "30/bffffffaffbg14/effeg31/bfffbffffffbffffag19/bfffabfff7f7feg17/3fbfffbffebg14/3fbbff",
  "3fb3fffffffa7fa7fffffffbffb3ff77ffff33bfffe3aff2fbeffffffff2f7b3f7f5dffffffdfffffffff9",
  "fdf3f1fffbbdd9fffffffffdddffffddf733f3f77fd7fffff5f7f1dffffff1fff9dbff33fff3fff1ffffff",
  "ff7ff7f3b7d9f7f5f5g18/72f0fffffcg14/7fffb7ffffff7ffff5fabfbdf3bcg10/e0f3ffffff7bbfb1fa",
  "f8fdffffff73f7b5fffddfffedffffffff3ff9fffaef9fbfadcg10/dcfffffff3ffbff7e6fdffe7fcffbf9",
  "9ffbff9fff6dcfffa9affba99ffaf9ef7f6dff3ebdcffff7f7dff7f5ffffffdff3f7fff39fdfbfdbg10/dd",
  "ffbff9ff33f3df7ff5fffff5ff33ffdfff99ff7fbbffbb9ffff7d5dff3f9dffff7fffffffff7ff5ff7f5ff",
  "ffff5f77f5dffeffdfffcdg10/cdffffff7f7ff7g14/7g12/7e7ffffdfdff6c5fff6edffffff7ffee7g240",
  "/dffff57feff7g12/32g17/eefcd1f3fa3ffffff56efd5deffedff3fafdffff7ffffabff6f8f9faf8f12ff",
  "cffe6ff59ebf8g25/9bff9f9fefcbg10/cdffff8bbfbfbbffeg13/cf9bff9bffef8bffffffbbbfbbbaffeb",
  "dfeffffabf99ffffffffecfdffffffffefffbaee9fbbfcc9fffffffffeddffffffffbbfbfeeffffabf8dfb",
  "bcag15/a88fffffffbff9cffeecfdffffff"]

/-- Packed bitset 35 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask35 : Nat := sunMask% [
  "g56/bfbg11/afffbfffffffbg15/ag17/bfffffffff7g47/7f77ffff7g11/77g16/77ff7ff7g148/eg17/e",
  "fffffffefffffffffeg12/bffff6g19/bfffffffff7fbffffbg401/7g23/eg11/7g12/bg11/bffff2abfff",
  "ffffffbfbg36/3g11/bfbg21/3fb7g29/7bffff7ff3g281/7g11/bg27/bbg15/bg12/bbfffffffffbg38/b",
  "g27/eg35/bg11/bg59/eg15/bfbbg16/bg11/bbffffffff3fbg23/bg145/7ff2fffffeg14/7g19/bffffff",
  "eg10/e2fbffffff7fbffbg36/3ffbffffefffbfafeg11/efffffff3ffbffffefffffffeg15/efefffbbfff",
  "feg24/7g17/3fffff3ffffbg17/bffbffbffbg14/bbffffffbbffffbbffbfbffff7g23/7ff7g11/7f77fff",
  "ffeffffffeg11/efffffffff7g17/7g12/7g278/7feg15/7g19/efff3fbfafffffffffefffffffefff3g13",
  "/abff7fbfbfag17/bfbg25/bfffffbfefeg17/efbfbfbfffeg13/efffffbfffefafffffffbfbg17/bfbfff",
  "ffffffeg15/bfefffbffeeg10/eg24/affffeeg16/bg26/"]

/-- Packed bitset 36 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask36 : Nat := sunMask% [
  "ffffdg45/bffffffbbfffffdfffbf8ffff99g21/edg16/bg61/bf7f7g12/7bg15/75bf5ffdg148/eg15/df",
  "efffffffcfffffffffefffffffffbfffffdg27/afff7fcfdg44/dg23/dg24/dg16/dg11/dg140/dffdffdg",
  "38/cffdfffcg13/dfffdffffecg10/eeg52/5fffff0g17/cg18/dfffffbg16/0ag10/cg20/dg17/1ffffff",
  "ff6ffdg23/3g32/7bffff7ff5g11/dg45/dg23/bfffffffffbfffffbfdg73/dffddg15/7fcf7f77ffdfeff",
  "fdg25/edff7feg12/dffffffdffffddg13/5fffff5fffffdffddg22/bbf5fffdf3fffbffff99g10/dbffff",
  "fdg71/eg47/bg52/bffffffeg15/7g17/7fag16/7ffff33bfffeg24/dg17/9g11/ddg10/dffffffdg11/dg",
  "10/3dg15/7g30/dg20/7ff0fffffcg14/7g19/bfffffbcg10/e0g36/dfffefffffffff3fffffffefffffef",
  "cg11/efffffff3fffffffefffffffcfffffdfffffffff7fefffafefffeg11/efffffbfcfffffffdg11/dff",
  "3fffff3ffdg19/bfffff73ffdf7g11/bbg10/7fffffbg15/dg371/dfffff7feg15/3g19/efff1f7fafffff",
  "ffffefdg23/afff7f9fdfeg11/eg137/eg15/bfeefffffccg10/eg11/bffffefffffff8ffffcag15/e9dg1",
  "6/cffffffff"]

/-- Packed bitset 37 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask37 : Nat := sunMask% [
  "g44/eg11/bfbg11/bfffffbfffffbg15/ag17/bg59/7ffff77fff7f7ffff7g18/7fff77ffff77g36/eg29/",
  "7fffff7fffff6g65/eg35/eg11/7g25/bfffffffff6g273/76g16/73fffffbg20/affffffff7g14/bg26/a",
  "g10/7g12/6g17/3ffbg14/eg17/6fffffaffbff3ffeg20/bffbffeg24/efffffffff3fffffffefffbfbg21",
  "/3g11/7fbfag21/efff37ffeg13/bfffbg259/7ffffff3ffbfbbg44/bg68/bffbg14/effeg35/bg44/eg17",
  "/bffffffffeg15/3fbfff3fbg20/bg12/3g10/2g14/bg146/2g22/7fffbg14/abfbff3bg21/7fbfbffag10",
  "/7bffbg19/3ffffffeefffbfag21/3ffffffeeffffe7g23/afffffag159/7f7g13/eg11/efffffff7f7g43",
  "/eg13/7g253/eg16/eg17/eefffbfbfeffffffffeeg11/bfeg19/bfafefbag144/eg11/efffbaefbfbfffe",
  "g35/affbffag15/efffffffffbg17/"]

/-- Packed bitset 38 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask38 : Nat := sunMask% [
  "fffffffff7g40/3fffff77bfffffffff3fbfffffbfffffbg15/eg17/bg12/7g48/bff77g10/3f7bffbffbf",
  "ffffffff77ff77f7g15/3f7g130/e7g16/efbg15/efffffffffbff7ffffffffbf7fffffffffbfffbfffffb",
  "fffeg54/7g22/7fffff7g60/7g129/6f7g15/bg19/effffffaffffbfff7ffffffffbffbfebg10/6bfffffb",
  "g32/6g13/7fff7f2bg14/efeg21/afffff3feeg10/2ag32/7g16/3ffffffff7bfbfbg21/3ff7g29/7bfffb",
  "faf77ffeg14/7f7g29/3bfffbg17/3fbff777bffffffffbbfffffb7g16/33fff7f7g15/7f7ffffffff7ff7",
  "g14/7eeg23/7fef7777fffeeg30/efff7e7eg16/7g147/affbg14/effeg47/ag23/bffffffffeg17/7ffff",
  "ffffeg15/7g16/e7g18/7ffff77g21/7f7g123/7g23/2f2g20/7g18/abffffbbeg10/e2g27/3g12/efffff",
  "ffff3ffffffeefffbfafeg11/efffffff3ffffffe6ffffe7ffffbffbffbffbfffefefffafafffeg17/bg12",
  "/7g11/7fffff7g28/77ffff7g36/7g388/eg16/2g17/eefefff7feffffffff6eg25/efff7fffffefefffff",
  "fffeeg137/eg16/aeefffbffeg22/bfffeeffffabfaffbbeag15/aabg14/efeffffffff"]

/-- Packed bitset 39 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask39 : Nat := sunMask% [
  "7fffff6fe5ffffffff7ff5g22/7fff6f7fff7f75ffefffffff6f6ffffdff7f7f7fff777ffff56f7feg12/d",
  "ffffffff7fff7g39/7fff7ffffffffdbf7f7f7g10/73fffff3fff77ffff75ff7fff7g10/dffff7f7g127/e",
  "feeg14/efefbfffffafffffffffefffffffffbg11/bg11/afefbfffffafffefeg25/7fff7g16/dff7ff7ff",
  "fffdg11/5ffffffff7f7fffffffff7f7f7ffff77g10/dffff7f7g16/dffff7g12/dg16/abffffag24/9fff",
  "feg12/dg10/edfffffdffffeg17/bfffffff7feff4ffffffff7ff1ffeffcg17/4ffefffeffff9g12/6ffff",
  "eef6fff7ffff66fffff7g23/7g22/5fffff0bg16/4g11/dg12/effffdefffffbffff0afffffag25/7fffff",
  "effeffffffff3fffffffb73fbfbeg20/3f77ffefffff7f7f7g15/777fff773fffff7fffffffeffeffffff7",
  "g27/bf3fffbg17/3f3fff7fbg15/bf7fffbfffff7fbfffff7fffff7fffffffffbfffff3fbfffffff7ff6g1",
  "0/65ff6feffffffdg16/7fff7f7fffefefffff6ffffffcff7f7g11/edff6feg12/dffff7g143/efffffbfb",
  "g15/efeg21/efafffffffffbfbfffffffffbfag23/afffff7g21/b3g16/777fff7fefffffffffefffff6f3",
  "fffffffff3f3ffff77fff373fffef6g27/eeg10/e9ffffaf7fffbdg10/666g17/7fffff7ffff47g15/376f",
  "ffeg19/7f7g23/afb0fffffcg14/7f7g15/bfffffffbcg10/60g28/7fffffff7fffefffffffff3fffff7fe",
  "fffbfffeg11/6fffffff3fffff7f6fffff6fffffffbfffafbfff6f6fffafafffef7g15/3f6f7fffff7ff7g",
  "11/7ff7ff3g20/7f3fff7f73ff7f7g23/7fffffbg18/bg248/7fff7g21/bg18/6ffffbf6ffff7bfffffff7",
  "fef7ffff6bfffbf3ffffafffff7ffefffefffffffffabffffbfaf7fffff6feg15/2fffffbfffbfffffffff",
  "6f7f2f7f3fffffbf6fef7fbfffbg15/6f3fff6f3fefefffffffffafeg29/efffafbabfffefag10/eefafff",
  "afbffbbg17/efbfbfbffffbag22/bffffbfbfffffffffecffffffffbffbffafeebfbffcafffffffffeeg11",
  "/9ffffefffffffafffbcafffbg30/8ffffffff"]

/-- Packed bitset 40 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask40 : Nat := sunMask% [
  "g57/dg10/efeffffdg18/efffeg12/dg56/7ffffffffdbf7f7g12/7bg15/75ff7g151/eg17/efffffffeff",
  "fffffffefffffffffbg11/bg11/bfffffffffafffefeg46/dg11/dg11/dffffffff7f7fffffffff7f7g18/",
  "dffff7g192/cffffffeffffdg17/eeg10/eeg52/5fffff0g17/cg41/0ag49/3ffffffff7g26/3ff7g29/7f",
  "ffff7bg99/bg11/7g39/7g14/5ff7ffffffffdg20/7g38/dff7g14/dg174/eg47/ag23/ag28/bg22/7feff",
  "fffffffefffff6fbg16/7ffff37bfffeg42/9g11/dg41/7g16/37g53/0fffffcg14/7g26/cg11/0g40/eff",
  "fffffff3fffffffefffffffeg11/efffffff3fffffffeg13/bfffffffff7fefffafafffeg17/bfeg22/7ff",
  "fff3g22/bfffff73ffff7g23/7fffffbg393/7feg15/3g23/3f7fbfffffbf7feg25/bfff6fbfffeg11/eg1",
  "37/eg15/bfeefffffcg23/9ffffefffffffaffffcg35/cffffffff"]

/-- Packed bitset 41 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask41 : Nat := sunMask% [
  "g177/dbg16/73g10/7fffff5g152/efeg15/efefffffffefffffffffefffffffffbg11/bg11/bfefffffff",
  "bfffeg27/7fff7g49/7g11/7fff7fffff7g17/7g151/eff4g17/dg17/4ffeffffffffdg17/eff7ffffffff",
  "6g53/5fffff0bg16/4g41/0afffffag25/7fffffeffeffffffff3fffffffb73ffffeg20/3g33/7ffff73g1",
  "3/effeg34/bf3g45/bf7fffbfffffffbfffff7g21/bfbfffffff7ff6g11/5ffeffffffffdg44/7g14/dff6",
  "g14/dg174/eg23/bg23/ag23/afffff7g21/bbg18/7fffffefffffffffefffffef7fffffffffbg17/eg42/",
  "9ffffbf7ffffdg11/eg18/7fffff7ffff67g16/7g24/7f7g23/aff0fffffcg14/7g17/bg20/0g36/7fffef",
  "ffffffff3fffffffefffffffeg11/6fffffff3fffffffeg13/bfffafffffff6fffefafffeg17/bf6f7ffff",
  "f7g20/3g20/7ffffffffbg302/7fff7g40/effffff6ffff7ffffffff7fef7ffff6g11/effffffffeg21/ef",
  "7fffff6feg15/bg23/2fff3fffffbf6fff7fffffbg17/3fffef3fefeg45/afbabfffefeg10/effffffag35",
  "/ag22/bffffbg11/edg11/bffffeefffffcg28/eg11/bcffffbg30/8ffffffff"]

/-- Packed bitset 42 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask42 : Nat := sunMask% [
  "g124/7g52/dbf7fff7g10/73fffff3g10/5ff7fff7g10/dg136/eg17/efbfffffafffffffffefffffffffb",
  "g11/bg11/bfffbfffffbfffeg31/7g22/7fffffdg11/dffffffff7g11/7ffffffff7g76/ag24/bg40/eg17",
  "/bg12/5ffffffff7ff1g23/cffffffeffff9g12/6ffffeffffff7ffff66g29/7g22/5fffff2bg16/cg11/d",
  "g17/dffffffbffff2bg49/3ffffffff73fbfbg21/3ff7ffffffff7fff7g16/77fffff3fffff7g17/7g29/3",
  "g21/bf3fffffbg15/bf7g11/bfffff7fffff7g25/7ff7g11/5ff7feffffffdg20/7g38/dffffeg12/dg156",
  "/bg15/efeg21/efag21/bfag23/ag28/3g40/eg18/7ffffb7ffffeg168/2g20/7g25/beg10/e2g36/7fffe",
  "fffffffff3fffffffefffbfffeg11/efffffff3fffff7fffffffefffffffbfffffffffefefffafafffef7g",
  "15/bf6g10/7g11/7fffff7g29/7g430/eg25/bfffffffffefffffff3g11/7g21/ef3fffef3fffeg149/edg",
  "11/bffffeefffffdag22/9g12/afffbcag34/cffffffff"]

/-- Packed bitset 43 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask43 : Nat := sunMask% [
  "g120/7g56/dbg16/7ffffff3g10/5ff7g151/eg17/efffffffeg19/bg11/bg21/bg31/7fff7g49/7g11/7f",
  "ffffffff7g17/7g154/5ffffffff7ff1g23/dg11/9g17/eg11/6g53/7fffff2bg16/7g36/bffff2bfffffb",
  "g25/7g17/3fffffffb73ffffeg20/3ff7ffffffff7g26/73g16/eg34/bf3g29/bg15/bf7g11/bfffff7g31",
  "/7ff7g11/5ffffeg41/effffffcg17/dffffeg12/dg154/bg41/efbg23/ag23/afffff7g22/3g18/7fffff",
  "eg15/eg29/eg42/9ffffbg48/eg18/eg25/7g23/bfb2g38/bfffffffbg11/e2g36/7fffefffffffff3ffff",
  "fffefffffffeg11/7fffffff3fffff7g27/efffffafffeg17/bf6g22/7fffff3g29/bg430/eg43/3fffffb",
  "fffff7fffffbg15/efbfffff3fffeg149/edg11/bffffeefffffeg23/9g16/bcg35/8ffffffff"]

/-- Packed bitset 44 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask44 : Nat := sunMask% [
  "4f7f6f46ff4f133f190fff0cffff0c023ff8133f39febfaa26ff08023f8a823f8f92ff0fa23f2a273ffa02",
  "3fff467f4c42bf180aff69ffffff1f3f19ffffff5eef6cf77f7d5fff7cf6effc766f6e766f6cffffff766f",
  "6c766feed77f7fd77feffeffeedfeffcdeeffc5f6f6f56ef7c566f6dffffffdf7f7dff6f6cffffff133f19",
  "8fff8c53ff1d466fcc022f38faffa8afaf88133fffc76f4f833g15/062f0ff2efc88eaf99f22f88ffffff1",
  "f3f19ff6f6ccf6f4cdf3f1dg12/9f3f1d8fafacffafacff2f4c8f2fae8fafff9f3f2fffffffaf2ffe8f2f0",
  "ccf6ffd8fff1f8faf8cffffff9fff1dcf6f7d466ffd533f192fff1df2ef3f066f9ffffffffaafff2eff194",
  "22f9bfffffffabf9f223f3b232ff9822f19ffffff42af59032f19ffffffff3ff94f7f7c666f7ebbbfbb0ff",
  "f1c12ff1c223f3a422f39ffffffaeafbff2ff9bffffff823f1f223fbffb2ff8222f1f8f2f5c46ef5c4f6f5",
  "cffffffff3f1b4fff6c66ff6e17ff190fff4c16ff0e06ff0806ff2cfeffa836ff0906ffca86ff0f86ff0f2",
  "6ff3affffff26ff3a86ff481eff1f26ff08ffffff5fff5fefefecdeffcc9bbf999fff9debefafcaaf888aa",
  "fa8faeff8aeaf888aafaaffffff8abf8feeffeeffffff9aafa88affccaaaf988aaf88ffffffdfffdd5fff7",
  "d577f5f133f193fff1d33ff3f1b3f1913bf39fbbff9373f1d137ffbb33f1f933f1fff3f3b3f3ffb133f595",
  "77f5dg18/1f3f99g122/7f7df77f7ffbbf99fffffffbff1df3bf59f33f39fbbff9f73f19fbbf9bf33f5ff3",
  "3f5ff33f7bf33ffdf33f59fbbfd9f3bf19f33f99ffffffff3f194f6f6c466f4c577f7dcfffccffffff73bf",
  "19422f28faefb8f62ff8ffffffc22f1fcf3f0fffffff533ff9622ffa426f4842bf98432f38g19/6ff6c1ff",
  "f394fff7c12ff2c12ff2802ff28faffa827ff28ffffff8bffaff2ffff77ff7f0ffff822ff2c02ff6842ff3",
  "d22fffaffffff3fff3bfffffff77f4d333f190ffffdcbef8d8fafa903af29fbafa9373f19033f8bf32f0g1",
  "3/cbbff9432f49032f59ffffff032ff9ffffffffbf197f7f7f7f7f7dffffff7fff7d7ffffd3f3fd97f3f79",
  "ffbff9ffffddbf7fdbbf3f5fbf3fdf3f3f7bbfbff93f3f593f3f5f3fbf593f3f59ffffff3fbf595fff7dff",
  "ffff1fbf19ffffff13fffd13bf1913bf7bfbbfb937ff1993bf9bf3bf1fffffff33bf3b33bfff33bf3b13bf",
  "599fbf9bb3bf1dffffffbfbf195ffffd4e7ffc1b3ff90ffffd1aeffc2afff80a2ff8ffaffaaeaff81b3ffb",
  "8aafff8a3fff2a3fff1b3ff90a2ffc8a2ff80aaff80a2ff8ffffff5f7fff4f7f7c46ff4c1b3f192fff2e02",
  "ff1c023ff8fffffffabfa86e3f088abf8ag12/233f2a03bff8023f0802bf4803bf1f8ebfa8ffffff1fff19",
  "ffefecfeefcd9fbf99cfff8d8eef8c8eef8fceffa8feafaaafafaa8eef9e8eafcf8ebfffaebfba8ffff9ae",
  "af888eafc88eaf98g12/9fbf9dg122/7ffcf66ffff77ffdfffffcf2effcf22ffaf22ff8faaff8f62ffaf22",
  "ffaf26fffff7fffff3ffff3aff9f62ff8f22ff8f2eff8f26ff8ffffffff3ff9cfeffdcfefcd9bbfd9fffff",
  "feeffcd9bbfd98aefe9feefedaeafc9fafffb9aafcf8abfefaaffef8bafff8eafc99bbfd98aafd9caafe9f",
  "fffff9fbfdb4fff6f46ff4f57g10/46ff4f46ff4f46fffffeffefefffcff6ffcfc6ff4fceffcf66ff6fd7f",
  "fff46ff4f66ff4f47ff5f57ff5g11/7fcfefecceefccg10/8cabef8c9fbf9b8aefacfaffaaafafaacaaf8a",
  "8aaf8f8fbf8fbabfaefbbff9bbbf998aafc98eaff88aafcaffffff9fbf9f"]

/-- Packed bitset 45 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask45 : Nat := sunMask% [
  "4f7f6f467f4f133f190fff0cffff0c023ff8133f39fabfaa26ff08023f8a823f0f923f0f223f2a233ffa02",
  "3fff467f4c02bf1802ff29ffffff1f3f19ffffff566f6cf77f7d5fff7cf6effc766f6e766f6cffffff766f",
  "6c766feed77f7fd77f6ffeffeedfeffcdeeffc5f6f6f56ef7c566f6dffffff5f7f7dff6f6cffffff133f19",
  "8fff8c13ff1d466f4c022f38faffa8afaf88133fffc76f4f833g15/022f0ff22f488aaf99f22f08ffffff1",
  "f3f19ff6f6ccf6f4c9f3f1dg12/9f3f1d8fafacffafacbf2f0c8f2fae8fafff9f3f2fffffffaf2ffe8f2f0",
  "ccf6ffd8fbf1f8faf8cffffff9fff1d4f6f7d466ffd133f192fff1df2ef3f022f1ffffffffaafbf26ff190",
  "22f9bfffffffabf9f223f3b232ff9022f19ffffff02af19032f19ffffffff3ff94f7f7c666f7ebbbfbb0ff",
  "f1c12ff1c223f3a022f39ffffffaeafbff2ff9bffffff823f1f223f3ff32ff8222f1f0f2f5846ef5c4f6f5",
  "cffffffff3f1b4fff6c66ff6e17ff190fff0c16ff0e06ff0806ff28feffa836ff0906ff8a86ff0f86ff0f2",
  "6ff3affffff26ff3a06ff4816ff1f26ff08ffffff5fff5fefefecdeffcc9bbf999fff9dabefaf8aaf888aa",
  "fa8faaff8aeaf888aafaaffffff8abf8feeffeeffffff9aafa88affccaaaf988aaf88ffffffdfffdd5f7f7",
  "d577f5f133f193fff1d33ff3f133f19133f39fbbff9373f19133ffbb33f1f933f1f3f3f3b3f3ffb133f195",
  "77f5dg18/1f3f19g122/7f7df77f7ffbbf99fffffff3ff1df33f19f33f39fbbfb9f73f19fbbf9bf33f1ff3",
  "3f1ff33f3bf33ff9f33f19fbbfd9f3bf19f33f19ffffffff3f194f6f6c466f4c577f7dcfffccffffff733f",
  "19422f28faafb8f62ff8ffffffc22f1fcf3f0fffffff533ff9622ffa422f4842bf18432f38g19/6ff6c1ff",
  "f394fff7c12ff2c12ff2802ff28faffa827ff28ffffff8bffaff2ffff77ff7f0ffff822ff2802ff6802ff3",
  "d22fffaffffff3fff3bfffffff77f4d333f190ffffd8bef8d8fafa9032f29fbafa9373f19033f8bf32f0g1",
  "3/8bbff9032f09032f59ffffff032ff9ffffffff3f197f7f7f7f7f7dffffff7fff7d3ffffd3f3f593f3f79",
  "ffbff9ffffdd3f3fdbbf3f5fbf3f5f3f3f7bbfbff93f3f593f3f5f3fbf593f3f59ffffff3f3f595fff7dff",
  "ffff1fbf19ffffff13fffd13bf1913bf3bfbbfb937bf1913bf9bf3bf1fffffff33bf3b33bfff33bf3b13bf",
  "599bbf9b33bf1dffffff3fbf195ffffd4e7ffc1b3ff90ffffd1aeffc2afff80a2ff8ffaffaaeaff81b3ffb",
  "8a2fff8a3fff2a3fff1b3ff90a2ff80a2ff80aaff80a2ff8ffffff5f7fff4f7f7c467f4c133f192fff2e02",
  "ff1c023ff8fffffffabfa8263f088abf8ag12/233f2a033ff8023f08023f4803bf1f8abfa8ffffff1fff19",
  "ffefecfeefcd9fbf998fff8d8eef8c8eaf8f8effa8feafaaafafaa8eaf9a8eaf8f8ebfffaebfba8ffff9ae",
  "af888eafc88eaf98g12/9fbf9dg122/7ffcf66ffff77ffdfffffcf2effcf22ffaf22ff8faaff8f62ffaf22",
  "ffaf22fffff7fffff3ffff32ff9f22ff8f22ff8f2aff8f22ff8ffffffff3ff9cfeffdcfefcd9bbfd9fffff",
  "feeffcd9bbfd98aafe9feefedaeafc9fafffb9aafcf8abfefaabfef8bafff8aafc99bbfd98aafd98aafe9f",
  "fffff9fbfdb4fff6f46ff4f57g10/46ff4f46ff4f46fffffeffefefffcff6ffcfc6ff4fceffcf66ff6f57f",
  "fff46ff4f66ff4f47ff5f57ff5g11/7fcfefecceefccg10/8cabef8c9fbf9b8aafa8faffaaafafaa8aaf8a",
  "8aaf8f8fbf8fbabfaafbbff9bbbf998aafc98aaff88aaf8affffff9fbf9f"]

/-- Packed bitset 46 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask46 : Nat := sunMask% [
  "ffffefffffeffffffbbg17/bffffbg11/bbfffeaffffffbfffffbfffeabffffag18/bfffefffffffbg11/7",
  "eg29/6g17/6fffff7g34/77g27/eg30/bg10/bfffffbg42/bffffbfffffeffffffbfffffffffefffffeg47",
  "/eg47/eg19/7effff7bfffb3g12/7g11/bg10/77g11/ag10/37fffbfeg10/7fffffb3g16/7fffff7g11/7f",
  "ffff7g11/76g17/6g11/effff76g23/eg147/efefffeg19/bffffbefffffafffeffffffbffffbffffffbaf",
  "ffffefffefffffffefffeffffffbbfffbg18/7ffffff7fffffbfffb3g12/bffffbffffbfffffbffffff3ff",
  "fffbfffffbbfffffffffbffffff77g33/bg301/bg21/bg17/bfbg23/6fffebffffbg10/eeffffff77fffff",
  "ag17/bg10/77ffff7ffffeffffeeffffff76g16/3g15/efffffffbfffffffffefffffffbffffbfffffbfff",
  "ffbbfffebg23/bg35/bg240/7ffffffeg10/3g18/eg16/3fffffbffffffeffff7bg10/7eg10/bag22/7fff",
  "fe7fffeefffffb3g10/eg23/bbffffag12/3g11/7ffffeffffff7fffffbg11/3ffffbffffeeg22/eeg13/e",
  "g11/efffefeffeffefffffffffefffffffeffeeg283/bfffbg10/eg12/bg13/efffffeffeffag29/bfffff",
  "affeg12/b7fffef76ffef7g15/eff7fffffeg17/6fffffeffeffefffff6ffeff7fffff6ffefffffff77g29",
  "/efffeg10/efffffeefffffffefffffefffeg10/eeg13/affeeg24/baffeg13/"]

/-- Packed bitset 47 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask47 : Nat := sunMask% [
  "g17/bbg34/bbffffbffffffbg11/bg138/7g69/bfffffbg53/eg16/efffffeg47/eg47/eg378/efffffeg3",
  "5/eg11/bg36/bbfffbg35/b3g28/bffffff3g11/bbg16/77g375/bg30/bffffbg480/3g35/3g29/7g11/bb",
  "g27/effffeefffffbbg10/eg23/bbg69/eeg23/eg29/eg28/eeg298/eg12/bg25/bg35/bg256/"]

/-- Packed bitset 48 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask48 : Nat := sunMask% [
  "ffffeg36/bg11/bffffeag16/eag48/7g48/7fffff7g34/77g58/bg10/bfffffbg53/eg16/efffffeg47/e",
  "g47/eg378/efffffeg24/bffffffbfffeg11/bffffffbbfffffffffeg18/bbfffbg36/3g28/bffffff3g11",
  "/bbfffffffffbg383/bfbg27/eg16/eeg100/efffffffbfffffffffefffffffbffffbg11/bbfffebg318/3",
  "g35/3g17/7g24/bg27/effffeeg17/eg29/eg64/eeg23/eg29/eg328/eg12/bg25/bg35/bg22/7fffef7g1",
  "5/eg47/eg19/7g34/eg16/eeg17/eg10/eeg13/bg29/bffeg13/"]

/-- Packed bitset 49 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask49 : Nat := sunMask% [
  "g17/bbg22/bg12/bffffbffffffbg11/bg96/7fffff7g105/bg59/eg144/7ffffbg37/7g11/bg10/bg17/7",
  "ffffffbg16/7g17/7g17/77g17/7g189/eg41/effffffbg41/bbfffbg18/7g16/b3g28/bffffff3g11/bbg",
  "393/bg30/bffffbg18/77fffffbg34/7g17/77g382/7g17/3g35/3g42/bg22/7ffffeg12/7g40/eg64/eeg",
  "53/effffeg312/bg23/bg22/effbg35/bffeg253/"]

/-- Packed bitset 50 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask50 : Nat := sunMask% [
  "g41/bg17/bg23/bg73/eg17/6fffff7g63/eg30/bg10/bg48/bffffbfffffeg16/eg53/eg47/eg44/7g11/",
  "bg11/7g11/ag10/bffffbg12/7fffffbbg261/eg25/bfffffefffffafffeffffffbffffbffffffbafffffe",
  "fffeg18/bbfffbg18/7g17/3g28/bffffff3g11/bbg51/bg341/bfbg53/7fffffag17/bg21/eg13/7g382/",
  "7g17/3g18/eg16/3fffffbg11/7bg23/ag22/7ffffeg12/7g40/eg12/7g41/7fffffffffeeg53/effffeg1",
  "2/eg323/bg13/effffffffeffag29/bfffffaffeg253/"]

/-- Packed bitset 51 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask51 : Nat := sunMask% [
  "ffff7ff7ff7g11/7ffffffff2bffaf7bf7bfebffbffff7effbffbf2bffffaff7ffebffaf7fffbg13/2bf7a",
  "faff7fffffffffbfffffffff7eefefffffff7fff7g14/6ff6fffffffff6ffff77ffff77f7fff7fefffffeg",
  "19/77ff7f766f6fffffffff7f7fff6feeg12/bfffef7fff7fff7fff3f2f7bffffeabfafea3f3fffff7fefb",
  "f3g27/bfaffbffefeeg14/6f6fff6ffeg20/3f7fffbfefffaffeffffffff3fffffbfffff3f7g12/effffff",
  "ff6fffffff7fffefeeg10/7fff7f7f77g17/3ff7fb77g10/bbfffffff7bf73ffbfffffffbbfffff3ffbbff",
  "ffbg12/7fbfff337f7fffffffff3ffbg124/ef7fff6fffffff3fff6f3fff7fffff6f3fff6fffffef7fff6f",
  "3fffffbfffefbfffff7g21/efbfffff3fff6fffffff7fff7fffeffefeffeeg13/befeffaafefbeffeffaef",
  "faffffffbfbffbffffffbabfeffeffeeg13/affefbbbffbg18/7fff7f7f7fffffffff3fff7f33ff7fbb3ff",
  "bbfbffbffbffbffffff377fffbfff7fbb3f7fff7g17/7g21/bfbffbg244/7f7g24/3ff7b77ff7ffbfffbg1",
  "3/bff7g26/7fffffffffbf3ff7g24/eg11/ef3ff6ef3fffbf7ff7ffaffeag13/bg11/7fffffffffaffffff",
  "f2ffeff3ff7g17/7bfffffff7ffefffffff3ffffffbffefbfafefbfaffbffffff3f3ffb3f3ffbg19/bfffb",
  "fffffffb2fffffffff336g14/bg144/33ffffb3bf7ff7bffbffffff3fff7fb7bffbffbf7fffffff33bffbb",
  "3g11/3bfffbfbfffbbff7fffffffbfbf7f7fffff7f7fffffffff3ffffffaeg10/eg12/efff3fbfffbbbfff",
  "ba3fff7b3ffffbg12/affffaafff7f6g17/7f7effff6eg16/7eff7g13/eeffffeeg23/eg16/efffff7g17/",
  "7fffffeg17/efffffeebeffeffeffeffebfeabfbfeabfffffbebfefbfbfffbebffag14/bfffbebffag12/b",
  "fbg251/efeg14/effeffffffffefffbfeefefbfbfefffffffbebfefbabfeg20/bffffbaaffffaefeffffff",
  "fbfbfff7fff6f7eff6g17/effeff6ffeg14/effffffffeff6ffeffff7effeg14/effef7fffff7fff7g11/7",
  "fffefeefeefeeg11/efbefeebffffffeefeffffffebfafeeffbfffffffffbfffeffabfeeg13/aafeffeaff",
  "ebaefeg13/"]

/-- Packed bitset 52 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask52 : Nat := sunMask% [
  "g35/bffffffffbffbffffffffbffbg14/bffefffffbg14/bffag14/bfffffffff7eg42/effff77ffff77ff",
  "fff7g27/77g27/eg41/bffaffbffffffff7fffffbg29/affbfffffeg16/efffeg23/bg11/eg11/3g49/eg3",
  "78/efefffeg14/effffaag10/aeffeg18/babffffefffeg18/bbbffbg36/3g12/bbffbffffffffbffbffff",
  "ff3g11/bbbg45/bfbffbg271/bfffbfffffffbg57/bfbg27/eg16/eefbfffbfffffffeg39/ag13/bg32/ef",
  "ffffffbg15/eg15/3ffbbf3ffbg23/bg35/bg246/7f7fffffffff3fffffffeg27/3fbg10/e7fff7b3g22/a",
  "ag26/effffeeg112/eg24/efeffeffffffffeg17/eg326/eg14/eefffffbg10/effffbabfeg25/bfbffffa",
  "ffefffffffbg11/7effeg17/efffffeg32/effff7effeg19/7g30/eeffeg14/efeeg17/effafffffbfffff",
  "ffffbfffeffabfeeg23/efaffeg13/"]

/-- Packed bitset 53 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask53 : Nat := sunMask% [
  "g31/abg10/ebffbffffffffbffbfefffffaffffffbffffffffbg13/bbffafbg12/bfffffffff7g43/7ffff",
  "77ffff7ffffff7g27/77ffff7g22/eg41/affafffff3g11/bg29/bffbg26/6ffeg32/effeffffffff7g26/",
  "effffffff6g82/77g39/7fffff77g261/efefffeg13/bg17/efffeg18/babg27/bbbffbg36/3ffffffbfff",
  "ffbbg11/bfffffffff3g12/bbg45/bg276/bfffbfffffffbfffbg53/bf3g41/bfffffbfffbfffffffag39/",
  "ag13/bg40/7g15/eg15/7fff7f7g35/7fffffffff77g161/bg47/bbg23/bffffbg12/bfffffffff7f7ffff",
  "fffff3g31/efff3fbg11/7ffffbbffffbg12/affffbafff7g22/eg118/eg17/effffffffeffeffffffffef",
  "feeg13/eg39/eg266/eg34/eefefbfbfeffffffffeffffbabfeg25/bfaffffaffefffffffbfbg127/efffe",
  "ffeg13/bg21/effbfffffbg13/effbbfeg15/affffffffefaffeg13/"]

/-- Packed bitset 54 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask54 : Nat := sunMask% [
  "ffff7g17/7g17/7bg17/bg10/7ffffffefffffbg17/affff7g19/7eg10/7g18/eff7g14/7fffff7ff7g31/",
  "77g20/7ffffffeg30/bg10/bg18/bg29/bffffbg22/7g121/77g23/7g11/bg11/7g21/bfffffbg12/7ffff",
  "f33g261/efefffeg19/afffffefffffefffeffffffbffffbffffffbffffffefffeg18/bbfffbg18/7fff7g",
  "13/3fff7ffffffffbffffbg10/bffffff3fffffbfff7fbfff7g295/7g24/3ffff77ff7g60/bfbg47/3ffff",
  "f7ff7ffag17/bg21/eg13/7g20/7g11/eg23/eg68/7g256/7fffff7g11/3g18/eg16/3fffffbg12/bg23/a",
  "ffff7g21/7effff7g66/eg40/7fffffeg26/effeffffffffeg17/effeg12/eg292/eg26/efffbg28/eg32/",
  "affeg140/efffeg25/effeffffffeg18/bfffeffaffeeg24/beffeg13/"]

/-- Packed bitset 55 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask55 : Nat := sunMask% [
  "g31/2ffffffff7ffefffbg11/bf6ffffffff7ffefffafffffbg13/3fffafbff7g19/7eefefffffff7g18/e",
  "ff6fffffffff6ffff77ffff7ff7fff7fefffffeg19/77fffffeffefffffffff7f7fff6ffeg26/7fff7g10/",
  "affeg17/7g27/bfeffbg20/7f7fff7ffeg20/7f7g12/effffffff7g11/7f7g12/effffffff7g29/7fff77g",
  "23/7g23/77g39/7fffff77g12/7g127/ef7fff7fffffff3g15/6f7fff7fffffefffffff3fffffbg11/7g23",
  "/bfffff3fff6fffffff7fff7fffeffefefffeg25/effeffeeffeg25/effeeg13/bffffbbfffbg18/7fff7f",
  "7g11/3g12/b7g14/bffffff37ffffbfffffff7f7g21/7g21/bg276/3fffff7g53/7fffffffffbf3g59/ag3",
  "9/ag13/bg29/7ffeg21/efeg68/7g262/7f7fffffffff3g18/eg16/3fffffbfffffff7ffffbfffffbg12/e",
  "ffffaeg23/7f7effff7g21/7g13/eeg29/eg40/7fffffeg17/effffffffeffeffffffffeffeag12/beg10/",
  "bffffag36/bg253/efeg26/efffffeefeg14/effffffffeg20/bfffffeeffffaffeg135/efffffefeeg28/",
  "effffffeg22/effaffeeg23/efeffeg13/"]

/-- Packed bitset 56 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask56 : Nat := sunMask% [
  "g18/5fff5g13/1fff7g11/7f3ffffbffffff9fffffbg10/bg12/7ffffb9fff7fffffff9fffd9g31/7fffff",
  "effedfffffff6fffff7ffefdg15/effffffdg30/dffffdg31/7ffffbefffffefff8g13/7g34/9ffff9f6g1",
  "0/9ffff9g120/dg21/dg20/ag11/7g11/afffffffffbfffff9g12/57ffff9bffdg13/5g17/5g17/76g17/6",
  "g17/eg22/dg148/eg25/bfffffafffbfafffeffffffbefffeffffffbafffffefffeg18/bbfffbg18/5fff7",
  "dg12/3g15/dffffffffbfff9ffffdf37ffffffff5f9bfffffffffbg36/dffff9g240/dg17/dfffcg11/dff",
  "eg28/dg16/bg12/dffffbg49/7ffff77ff7ffeg16/bg11/7g24/7fffff6g14/7g37/b7fffffbfffff7ff5f",
  "fffffff3ff6g37/d3g14/7g35/dfffff7ffffffdg16/5g54/dg120/7g17/3g28/bffffff3ffffbbfffffbb",
  "ffff3bg23/bfffbbg17/5ffffcg46/dfffffeeg12/7fffeeg24/dfffefffffff5fff5fffffeeg41/eg11/e",
  "deffeg12/eg36/dfffdg246/dg31/bffe9fffffdfeffdffeffffffffcffag33/9faffeg11/dg241/"]

/-- Packed bitset 57 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask57 : Nat := sunMask% [
  "g18/7fff7g13/7fff7g11/7f3ffffbffffffbg35/bfff7g68/7g111/bg247/7g11/ag15/bg12/7fffffbbg",
  "16/7g17/7g17/77g17/6g189/eg35/bfefffeffffffbg41/bbfffbg18/7fff7g13/3g28/bffffff3ffffff",
  "fff7fbbg51/bg323/bg17/bg55/7ff7ffeg16/bg36/7fffff6g59/bg17/bffeg38/bg256/7g17/3g28/bff",
  "ffff3ffffbbfffffbbg29/bfffbg18/7ffffeg52/eeg54/7fff7fffffeeg53/effffeg350/effffffffeff",
  "ag35/affeg253/"]

/-- Packed bitset 58 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask58 : Nat := sunMask% [
  "g18/7fff7g13/3fff7g11/7f3ffffbffffffbfffffbg10/bg12/7ffffbbfff7fffffffbg42/eg17/7g100/",
  "bg10/bg48/bffffbg181/ag11/7g11/afffffffffbfffffbg12/7fffffbbg34/7g17/76g35/eg171/eg25/",
  "bfffffefffbfefffeffffffbefffeg13/efffeg18/bbfffbg18/7fff7g13/3g28/bffffff37ffffffff7fb",
  "bg51/bg341/bg55/7ff7ffeg53/7fffff6g14/7g38/7g65/7g256/7g17/3g28/bffffff3ffffbbfffffbbf",
  "ffffbg23/bfffbbg17/7ffffeg53/eg12/7ffffeg36/7fff7fffffeeg53/effffeg12/eg322/ebg25/ag35",
  "/affeg253/"]

/-- Packed bitset 59 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask59 : Nat := sunMask% [
  "g22/5g17/7g13/3ffffbg36/7ffffb9fff7fffffffdffffdg31/7g17/6fffff7g27/dg35/dg31/7g15/8g4",
  "8/bffff9feg15/dg120/dg82/dg12/7fffff9fffdg31/7g18/7g17/6g189/eg41/efffffffefffeg60/dff",
  "ffdg12/3g15/dffffffffbfffbffffff37ffffffff5g295/dg21/dg11/dg48/bg17/bg55/7ff7g19/bg36/",
  "7fffff7g14/7g65/eg37/dg51/dfffff7ffffffdg16/5g54/dg138/3g28/bffffff3ffffbbg36/bfffbbg1",
  "7/dffffcg52/eeg42/dg11/5fff5fffffeeg53/edfffeg49/dfffdg246/dg41/dfeg53/ag256/"]

/-- Packed bitset 60 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask60 : Nat := sunMask% [
  "g22/5g13/3fff7g11/7f7ffffbg12/bg10/bg12/7ffffb9fff7fffffffdfffddg31/7fffffeffeffffffff",
  "efffff7ffeg17/effffffdg35/dg31/7ffffbefffffffff8g48/bffff9feg136/dg21/dg54/bfffff9g12/",
  "7fffff9fffdg31/5g18/6g35/eg171/eg31/efffffffffefffffffefffeg17/eg42/7fff7g13/3g15/dfff",
  "fffffbfffbffffff37ffffffff5g49/dg346/bg55/7ff7g56/7fffff7g14/7g38/7g14/7g49/d7g56/7fff",
  "fffdg16/5g54/dg138/3g28/bffffff3ffffbbg12/bg23/bfffbbg17/5ffffeg52/eeg17/eg28/efffffff",
  "5fff5fffffeg42/eg11/edfffeg12/eg36/dfffdg288/dfeg51/9fag256/"]

/-- Packed bitset 61 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask61 : Nat := sunMask% [
  "g18/7fffbffffffff37fff7fff3g13/6ffffaebffbfffff3fefff3af77ffbg12/73fffb6fff7fffffff7ff",
  "f3fffffff7eef6effffff7g12/eefeffeff6efffffffe6ffff6efeff7ff7fff7ffffeffeeg18/77fffffee",
  "fefffffffff7f7fff6g28/77fff26fffffefffaffefffffffffe7ffffff7g27/bffffbfeeg17/7f7fff7ff",
  "eg20/7f3fbfffbefffffeffff7fag13/7f3fffffffff7fffffffffef7fffbg23/ef6fff6f6g13/bg11/bff",
  "fffffffefffffffbfffeg13/bfffffbbfffffbg12/7fffff3g13/7fff7f7f7f66ef7fffffff7g15/7ff6ff",
  "7ffffffffeg23/eg16/efffff77ffff6fef7fffffffff7fffefffef6fff7fffffff3g17/2fff3g11/3f2ff",
  "fffffff2fffffff2fff3g13/efffffbfffff2fff2fffffff7fff7fefeffefefffeg19/aefaffeffaafeeff",
  "effffffaeefaag10/afeefffeg13/afffebbfffbg18/7fff7f77g10/3g12/b7fff37ff7ffffffbffffff37",
  "ffffb7ff7fff7f7g12/bffffff7f7g21/7f7g125/7f7ff77f7g20/7ff7ff7ff3ffffffbff7f3fffffbbg16",
  "/7ff7g15/bf7fffbf7g12/7fffff6feef6efeeg10/effffffff3ffbff6ffbafffffffe6g17/7fbg20/eeff",
  "ff3fffbf3ffbg20/effeg20/efffffeffeffeffffffffag11/bg26/efffafffffffeg14/bffffffff7g24/",
  "efefe7ffffffeg45/efeg10/7g262/6f7ffeffffff3g12/efffffefffefffffbffffff3ffffbbbffffff7f",
  "ffebfffffb7ffbffffffef6ffafbfffb2beg15/ef7f7effff7g11/efffffffff7g13/eeffffefffffeeg12",
  "/efff7eg12/effffeg10/eg11/7fffefeffeffeg11/effffffffeefaffffffffeffaaffffffffeffeaeffe",
  "fffffffafffbag12/eeeffeg18/bfffbg249/efeg26/effebffefeffeffeg17/effafffffbg11/bfffbfff",
  "ffbfaffeg139/eeeffeg10/eg11/bfeeffaeffffeeffefefefefaeaaffefffffaffaffaefbg16/bfffffbe",
  "efeg13/"]

/-- Packed bitset 62 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask62 : Nat := sunMask% [
  "g40/7g18/bg23/bg17/bffff7g50/eff6g14/7g20/eg41/7g32/7ffffbefffffefffag13/7g34/bffffbfe",
  "g20/7g29/7g17/7g144/bfffffbg12/7fffff3g262/eg25/affeffeffeffefffeffffffbg15/effefffeg1",
  "9/bfffbg18/7fff7g13/3g17/bg10/bffffff37ffffffff7g326/3fffff7g63/bfbg59/eg59/eg53/7g65/",
  "7g274/3g35/3fffffbg12/bg23/bffff7g22/eg71/eg28/eg11/7fffffeg26/effeg12/eg13/effeg12/eg",
  "319/efffbg28/effffffffbg23/affeg253/"]

/-- Packed bitset 63 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask63 : Nat := sunMask% [
  "g31/3ffffffff7g20/bffffffff7g26/3ffffffff7g19/7eef6fffffff7g18/eff6fffffffff6ffff7g12/",
  "7g47/7fffff7g28/77fff66g22/e7ffffff7g27/bffffffeg20/7g29/7fbg15/7fbg15/7g51/6fff6feg35",
  "/eg51/7fffff7g13/7g127/ef6fff7fffffff3g17/2fff7g23/6fffffff6g23/bfffff3fff7fffffff7fff",
  "7g121/7fff7f77g10/3g12/b7fff37ff7g13/37ffffffff7fff7f7g21/7g21/7f7g245/7ffff7g23/3ffff",
  "f7g12/7g17/7g34/3g23/eg35/eg59/eg23/7g24/efefefffffffeg47/eg10/7g262/6f7fffffffff3g18/",
  "eg16/3fffffbbffffff7fffebfffffbg12/6ffffbg22/efff7fffff7g61/eg33/eg11/7fffefeffeffeg20",
  "/eefeffffffffeg16/aeffefffffffag18/eeg21/bg253/efeg26/effefffeg34/bg11/bg11/affeg139/e",
  "feg13/eg14/eg22/eaffefffffeffag29/effeg13/"]

/-- Packed bitset 64 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask64 : Nat := sunMask% [
  "g36/7fff7g13/7ffffbg23/bg12/7ffffb7fff7g50/eff6ffffffffefffff7ffeg17/eeg73/7ffff7effff",
  "fffffag13/7g34/bffffbfeg20/7g29/7fbg15/7fbg142/bfffffbg12/7fffffbg35/7g18/6g35/eg22/77",
  "ffff7g21/eg13/bg17/bg27/eg31/bfffffbg54/effeffefffefffffffeffeeg17/eg17/eg24/7fff7g13/",
  "3g17/37ff7g13/37ffffffff7g206/7ff7g12/bg11/bg35/bf7fffbf7g47/3fffff6fffbfffffffeg51/bg",
  "175/7g65/7g274/3g28/bffffff3ffffbbg12/bg23/bfffb3g64/eg10/eeg17/eg17/eg10/eg11/7fffffe",
  "g42/eg11/efeffeg12/eg331/eg23/bfffffbg21/bfag256/"]

/-- Packed bitset 65 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask65 : Nat := sunMask% [
  "g31/bffffffff3g20/bffbg11/3g20/3ffffffff7g11/7g38/eff6g14/7ffeg14/eg29/effeg44/7ffff66",
  "g22/e7g34/bffffffeg50/3fbfffbg11/7fbg41/bg119/7fffff7g141/eg13/bg17/2fff3g11/3g11/2fff",
  "ffffafff3g13/efffffbfffff3fff3fffffff7fff7g121/7g17/3g17/37ff7g13/37fffff7ff7g206/7ff7",
  "fffffbg11/bfffffbg17/7g20/7fffff7g47/3fffff6g59/3g74/bg11/bg89/efeg66/7g274/3g35/3ffff",
  "fbg12/bfffffbg10/effffffbfffffbg16/eg51/efffffeg17/7g29/eg11/7fffffeg29/affffffffeg16/",
  "aeffefffffffafffbg356/ag286/"]

/-- Packed bitset 66 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask66 : Nat := sunMask% [
  "f2ef3ff2233ff62a3ff262ffff223ff2223ffff67ff2e23fff66fff723fff2f23ffa263ffabebffbff3ff2",
  "e23ff2263ff2a23ffaffbffffffff3f37f666e6f66e76f666e6f7ff6g14/66f66f66ef6f7e666ff667ef76",
  "f66f76666f76f66feg17/77f77feeffefeefefff7777f22667f62fb7ff22f7fffffff23227f3333ff66f6f",
  "f22a37f2a227f2623ff22f27f32327fffffffabff7f66e67f2262ffaeaaffaaffffbbbbg10/6e3faf63ffa",
  "f2a3fbf33ffaf2f3faf323fefff7fafa23fbff63faf23bfafff3fbf333faff6ffafff3fafe23faf223fefa",
  "23fafffbfafaeffff333fef666fffffff6fee6fffeeff6f667f6f666f6ff66fefefef6f676f6f67effffff",
  "f7f667f6fff6fefffffefee6fffffff6fe66fffffefeffeffff777f22f6af22a3afaafaaf32f3ff223abf2",
  "322afffffff22a2af2a2aafffffff66f6ff32f2ff23b6afabffbf66f6efb333bf66e6efaaffefaaabfff33",
  "fbffaeeaf22236faaabbf3333ff33333f222a2f66f66f2fa2afaaeaaf26bbfff3f33f33333f22f63ffbff3",
  "f22e22f22222f3aa22faaffaffaebfff33b3f22663f22232f223a3f7766ff236f3ffffffff6f66f66e6ff3",
  "b3fff2623afffffffbaefaf66f66fafff3f32f22f22fa2f22a22faaffafaaaafff7777f226f2f2227ff222",
  "e2f32a6fff2263f2226ff67ff6faaaeaffe666f26e7ff22f62f32262f22b6afffffff23e72f222f2f26a72",
  "fffffffeaaefff3773ff7662fff23aff32a6fff22fffb223ff3226ff7f66ffba22ffb2a2ff727aff3fa6ff",
  "3222ff3b66ffbffbff3ea2ffb232ff3a22ffbfffffbaefff3373ffffeaf222b2f222a2ff62eff222e3f222",
  "a2ff6fe6f33bb3f3b3b3f262bafaafaef32fa2f22be2fabff3f6aea2f222a2ff2afafeaffffaaaafff33f3",
  "f2266eff2272f322e2f766fff33773f22262f66f66f3ae62f2aa62f262faff2f62f36272feabeafffff3f2",
  "2ef6f66666ff3a62fbbffbfaabfffff373ffaefaffeefeffeafaffeeffffaafbffbbffffeffeffaafaffee",
  "faffffffffbffbffaafaffaffafffffbffbffbffbbfaffbbfbffaffafffafffffbfbf7266eff2f3effffff",
  "f76f6ff62f2ffe222efeffeef72a2effa22eg13/7222ffffffffebffff62e2ef6223efffffffeaffefeaaa",
  "fff3f3ffa266ffaaabefaaaaef3622ff22227faaaaeffef66f2ae26ffa226f26f3ef23fa6f3222ff22b66f",
  "ffffff23e36f22226f27af6fffffffeefefff3f37f2a662ff2f32ff26a3f766effa222ffb3333f66f66fff",
  "ffff6a222f6667ef22f22f32322f22b62febff3f22e2afffffffa2aa2faaffafaabafff3333f2a6f2f2a2f",
  "2f2a2f3f3ffffffaafff2a2faffeff6f2bff2f3b3f3f2e6faf2aff2fba2f2feabfbfbbff3f2aefefafafaf",
  "6aaf3ffaffafaaffffff7f7faf666fef676fffffffbf22ffaf227faf3fffeff66fafa26fafaaefaf23efaf",
  "f26fffffffafb66fafff7fafe26faf226fbfb37fffffefffffffffb37f2a662f22272f2fae2f766effffff",
  "ff22662f66f66f22af2fffffff2f27af26f62f3f262f22b62fffffff22e62f66667f22a62faaffbffaaeff",
  "f33f3g242/2f62ff263fff22e3ff22ffff2623ff2262ff6f66ff2a66ffa222ff627aff2f27ff3222fffb62",
  "ffbfffff2e22ff2622ff2a22ffaffaffaag129/6266aff723ef62faaf7222ff6222bf6af2af66f6ef66e6f",
  "f6a22ef6623af62f2af7222aff2b6afffffff63e3af6f22af62a3affaffaffbaaffff33bf"]

/-- Packed bitset 67 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask67 : Nat := sunMask% [
  "f26f3ff2233ff62a3ff262ffff223ff2223ffff67ff2e23fff667ff723fff2f23ff2263ffabebffbff3ff2",
  "e23ff2263ff2a23ffaffbffffffff3f37f66666f66676f666e6f7ff6g14/66f66f66ef6f7e666ff667ef76",
  "f66f76666f76f66feg17/77f77feeffefeefefff7777f22667f22f37ff22f7fffffff23227f33337f66f67",
  "f22a37f2a227f2623ff22f27f32327fffffffabff7f66e67f22627faeaaffaaffffbbbbg10/663faf63ffa",
  "f2a3fbf33ffaf2f3faf323fefff7fafa23fbff63faf23bfafff3fbf333faff6ffafff3fafe23faf223fefa",
  "23fafffbfafaeffff333f6f666fffffff6f6e6fffeeff6f667f6f666f6ff66fefefef6f676f6f67effffff",
  "f7f667f6fff6fefffff6fe66fffffff6fe66fffffefeffeffff777f22f6af2223afaafaaf32f3ff2232bf2",
  "322afffffff22a2af2a22afffffff66f6ff32f2ff23b6afabffbf66f6ef3333bf66e6efaaffefaaabfff33",
  "fbffaeeaf22236faaabbf3333ff33333f22222f66f66f2fa22faaeaaf2633fff3f33f33333f22f63ffbff3",
  "f22e22f22222f32a22faaffaffaebfff3333f22663f22232f223a3f7766ff236f3ffffffff6f66f66e6ff3",
  "b3fff2623afffffffbaefaf66f66fafff3f32f22f22f22f22a22faaffafaaaafff7777f226f2f2227ff222",
  "e2f3226fff2263f2226ff67f76faaaeaffe666f2667ff22f62f32262f22b62fffffff23e72f222f2f26a72",
  "fffffffeaaefff3773ff7662fff232ff32a6fff22fff3223ff3226ff7f66ff3a22ffb222ff727aff3f26ff",
  "3222ff3b66ffbffbff3e22ff3232ff3a22ffbfffffbaefff3373ffffeaf222b2f222a2ff62eff222e3f222",
  "a2ff6fe6f33bb3f3b3b3f262bafaafaef32fa2f22be2fabff3f62ea2f222a2ff2af2feaffffaaaafff33f3",
  "f22666ff2272f322e2f766fff33773f22262f66f66f32e62f2a262f262faff2f62f36272feabeafffff3f2",
  "2ef6f66666ff3a62fbbffbfaabfffff373ffaefaffeefeffeafaffeeffffaafbffbbffffeffeffaafaffee",
  "faffffffffbffbffaafaffaffafffffbffbffbffbbfaffbbfbffaffafffafffffbfbf7266eff2f3effffff",
  "f76f6ff62f2ff6222efeffeef72a2effa22eg13/7222ffffffffebffff62e2ef6223efffffffeaffefeaaa",
  "fff3f3ff2266ffaaabefaaaaef3622ff22227faaaaeff6f66f22e26ffa226f26f3ef23f26f3222ff22b66f",
  "ffffff23e36f22226f27af6fffffffeefefff3f37f22662ff2f32ff26a3f7666ff2222ff33333f66f66fff",
  "ffff2a222f6667ef22f22f32322f22b62febff3f22e22fffffff22a22faaffafaabafff3333f2a6f2f2a2f",
  "2f2a2f3f3ffffffa2fff2a2f2ffeff6f2bff2f3b3f3f2e6faf2aff2f3a2f2feabfbfbbff3f2aef6fafafaf",
  "6aaf3ffaffafaaffffff7f7faf666fef676fffffffbf22ffaf227faf3fffeff66fafa26fafaaefaf23efaf",
  "f26fffffffafb66fafff7fafe26faf226fbfb37fffffefffffffff337f22662f22272f2f2e2f7666ffffff",
  "ff22662f66f66f22af2fffffff2f27af26f62f3f262f22b62fffffff22e62f66667f22a62faaffbffaaeff",
  "f3373g242/2f62ff263fff22e3ff22ffff2623ff2262ff6f66ff2a66ffa222ff627aff2f27ff3222fffb62",
  "ffbfffff2e22ff2622ff2a22ffaffaffaag129/6266aff723ef62faaf7222ff6222bf62f2af66f6ef66e6f",
  "f6a22ef6623af62f2af7222aff2b6afffffff63e3af6f22af62a3affaffaffbaaffff33bf"]

/-- Packed bitset 68 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask68 : Nat := sunMask% [
  "f3efbg15/6g10/abfbffffffffeefbfffffffff3ffff6ffbffaff3ffeffbffbff3g14/3affffbg11/bffff",
  "ff7f7fffff7fffffff7g29/7f7ffff77ffff7ff7f7f7ffff7ff7g19/77ff7g14/77f7f336fff7g17/33fff",
  "ff7g10/baafff3f2fff373fffb7ffff3a3fffffffffbbg16/bfbfffbag18/6fbfff6g17/efbfbf3fbfffff",
  "ffffefffffffffbf3fffbfffbfbf3fbfffffffbfffbfffffffff6fffffffbfbfffbfffffffff7fffff7f7g",
  "23/7fff7g17/7f7fff7g19/7g23/7g15/7f7f33ffaf76g10/7fffff76ffffb3g11/aafaf3f2faffffffff6",
  "ffff3afffff3bfag14/3ffff77effffeg11/37ffffbffaf76ff7fffffff7fffff73ff7ff2ff2g11/afffff",
  "af77fffff7ff3f7ffffffaffbfffff7ffffffffafffffbffbffaffaffffffff7ff7g121/336f2f776fffff",
  "ffff3ffffff3efbfbb3fffffffffbfafffffffff37ffffb7ffff7b3f2g21/6fff3fff3g14/37f3g125/ef7",
  "f6f7g14/eef7ff66f6g15/7f7f777ffffeffeffffffff6ff6g14/efffff7effffeg12/7f7g129/eg11/eff",
  "ffaefbg14/aefafffefeg14/affag11/bfffffffffbffffbbfbffag14/bfff6feff6g17/6ffffffffeg15/",
  "6feg14/e7g23/7g10/effeg133/3beffff6ff7g13/b2fffff7ff7g13/7fef2ff7ffffbfff3fbabf2ff3bf3",
  "g19/bfbf3fbaffbffffffff3ff3f3b6f6f7f6f7fffffff3ffffffaefffbfafefffffffbfffefffffff3fff",
  "ffbeff6fba3f6ffbbffffbg12/affffbaf7ffaffeg15/6f7fffeg17/ef7fff7g11/efefffefefff7ffffff",
  "feg27/6g13/eg11/7fff7f2f777fffffffff7f7fffffffffb67f2fffffffbebfafffffff3f7fbfbeffef7f",
  "7ffff6bf2g14/6g14/bffffffff7ff3g249/eg16/afffffbg11/aefefffffeffffffffefffffbffffffffe",
  "ffbg11/bffffffeffffaffeg135/efafffeg11/affffaeffffaffafffffffffeg11/bfbffeffaffabfaffa",
  "bfag15/afffffffbffaffeg11/bf"]

/-- Packed bitset 69 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask69 : Nat := sunMask% [
  "g43/eg12/bffff6ffbffaff3fffffbg20/3bffffbg11/bffffffff7g45/7ffff77ffff7ff7f7f7ffff7g22",
  "/77ff7g43/3g23/bfafff3f3fffffffffbfbg27/bfbg29/6g35/efffffffffbf7fffbfffffbf7fbfffffff",
  "bg13/6fffffffbfbg21/7g23/7g21/7f7fff7g187/ef7g11/7fffff7fff7fffffeg11/efffffaf7fffffff",
  "ffbf7fffffffffbg23/bfffffeg11/7g125/6fffefffffffff3ffffffbefbfbbbg21/3g11/7b3f2g21/6ff",
  "f3fff3g17/bg386/affbg14/effeg50/bffbg17/bffffffff6g26/eg15/7g41/7g10/effeg157/b2g22/7f",
  "ef3ff7ffffbfff3ffffffff3bfbg19/bfbf3fbag11/bff3fffffff7f7fffffffff3ffffffaefffbfag21/3",
  "fffffbefffffe7ffffbbffffbg12/affffbaffffag140/6g13/7f7g13/effffffffeffefffffff7f7ffffe",
  "ffff7f7ffff7g44/7g249/eg16/eg17/eefefffffeffffffffefffffbffffffffeg21/effffaffeg137/ef",
  "ffeg11/effffaefffffffeg21/bfbffeffffffbfaffbbfag15/afffffffbfffffeg13/"]

/-- Packed bitset 70 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask70 : Nat := sunMask% [
  "g44/eg11/7fffffffbfffff3fffffbfffff3g15/eg25/7g56/7ff7fff7ffff7g22/77g17/77g131/6g17/e",
  "fbfffffbfffffffffefffffffffbf7g11/7g13/bg19/bg13/7fffffff7g23/7g21/7fffff7g59/7g127/ef",
  "76g10/7fffff73ff7fffffeg11/efffffaffffffff7ffbffffffffbffbfffff7g20/affeg11/7g125/ef7f",
  "6fffffffff3fffffffefbfbfbg21/3fffffbfffffff7f6g21/6fff7g19/7f3g127/7f7g16/eef7g21/7f7f",
  "77fffffeg35/7effffeg12/7f7g129/eg16/affbg14/eeg22/affbg21/bg10/ag14/bfffffeffeg17/7fff",
  "fffffeg15/7g16/e7g23/7g10/effeg157/b2g22/7fff7fffffffbfff7ffafffffbbg28/eg11/3ff7fffff",
  "6fff6fffffffff3ffffffaefffbfffeg11/efffffff3fffffbeff7ffa7f6ffbfffffbg12/afffffeffffaf",
  "feg501/eg16/eg17/eefefffffeffffffffeg14/eg21/effffaffeg137/efffeg16/aeffffbffag26/effb",
  "ffaffaffbbfag15/ag13/eg13/"]

/-- Packed bitset 71 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask71 : Nat := sunMask% [
  "g31/abg10/effbfffffffffbffff6ffbfffff3ffeffbg20/3bg31/7fffffff7g31/7ffff77ffff7ff7fff7",
  "g27/77g18/7fff7f7g21/77fffff7g11/ag16/b7ffffff3g27/bfbffffag18/6g29/3fbfffffffffefffff",
  "ffffbf3fffbfffffff3fbg31/bfffbg17/7g23/7fff7g17/7f7fff7g19/7g39/7g127/ef7fff7fffffff7f",
  "ffff7fff7fffffeg11/afffffag11/3g11/bg29/ag11/7g121/7fef7f7f6fffffffff3g13/7g21/3fffffb",
  "fffffff3f7g21/6fff3g19/7g406/ag53/bfffffag14/bffffffff7g26/eg15/7g41/7g13/eg133/7g24/7",
  "fffff7ff7g13/7fff7ff7ffffffff3g31/bfbfffbbffbg11/3fffffff7f7fffffffff3g11/bfeg21/3ffff",
  "fbeffffff3ffffbbffffbg12/affffbaffffag18/7f7g23/7fff7g19/eg53/eg11/7fff7f6g13/7g11/b67",
  "f2ffffffffebfafffffff7f7fffbeffffff7ffffebf3g14/7g26/3g249/eg34/eefefffffeffffffffeg17",
  "/bg11/bffffffeffffaffeg135/efffffeg25/bg21/bfbffeffffffffaffabfag41/bf"]

/-- Packed bitset 72 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask72 : Nat := sunMask% [
  "g122/7g47/7g10/7ff7fff7ffff7g22/77g17/77fff7g23/bg23/7f7g28/bg16/bffffffag44/bfbfffbg1",
  "9/bg47/bg67/7fffff7g59/7g10/6g23/bg12/efffff2g10/6g11/3bg16/3fffff7effffeg11/b7fffffff",
  "ef76ff7fffffff7fffff77ff7fffffag11/efffffbffffffff7ff7g11/bg26/effeffffffff7ff7g121/7f",
  "6fff7f6fffffffff3fffffffefbfff7g21/3g13/7f6g21/6fff3g19/7g129/7f7g16/eefffff6g40/7g17/",
  "efffff7fffffeg12/7g131/eg16/bffbg15/efffffeg41/bffffbbffffag14/bffffffff6g17/effffffff",
  "eg15/6feg15/7g23/7g10/effeg133/7feffffeff7g13/b2ffffffff7g15/effff7ffffffff7g31/bfbfff",
  "bag11/3ff7g19/3ffffffaefffbg23/3ffffffeffffff7ffffbfffffbg17/beffffag18/7g29/7g23/7g67",
  "/eff7g10/7g11/bfff2g11/efffffff3fffbffeffeffffffff7bf3g14/6g23/7ff3g249/eg16/efffffbg1",
  "2/efefffffeffffffffeg14/eg14/bffffffeffffaffeg135/efefffeg17/efffffffbg23/bfffffefffff",
  "afffbfag43/"]

/-- Packed bitset 73 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask73 : Nat := sunMask% [
  "g120/777g39/7g17/77ff7ff777fff7f7g20/7g18/77g125/7fffff7fffffffffbf37ffffbfffbf3fbg10/",
  "7ffffffffbf77g10/77ffbff7g11/7bg13/bg13/3g27/7ff77f7g17/7fffff7f7g11/7fffffff7g39/7f7f",
  "f7fffff6f7g21/bg11/ee6fffa2g10/6fffff6f2fff7b7g15/337ffffeffffafffffafffff33fffffefef6",
  "667ffffffff7733ff73373fffafafffffff6feeefeaefaffffbfff7ff7fff733febfefffbff3fffe2bfffb",
  "ebffffffffaffeffafbfffb7b3g121/6f6fef6f6fffffffff3fffffff27bf2f2g21/3ff7ff6fffffff6e6g",
  "15/e7afff3f3f6fefffffffffeffeffff7f3fffffffff77g16/323ffbg18/3f2ff777bff7fffff772fff3b",
  "76ffbfffffffaaffbf77ffffffffbfffffffeg14/667g11/7fff676fff6f6g15/7f7fff77ffffeefffff6f",
  "eff67feg15/efeffffeffffeg11/77g125/efefffeg16/bbfbg14/eeffffeeg16/eefbffbg18/bfbg23/bf",
  "ff7feffeg17/3f3g15/ee7effb2feg14/e63fffffffffbg11/bbg10/affeffafbg15/eg12/bffffbbg18/e",
  "fffafffffffbffffffeffefbfffbfeeg11/effabeg15/efeffffffff6f6ffffeg16/a73fffbf7f7g13/eee",
  "fef7777fffffffff6736g15/e2g14/eeffefffffffff7b7f6fefefff6fffffffff3ffffffbefffbfffeg11",
  "/6fffffff3fffff7eff6ffe6fffebfffffbffffffefefffbfffffeffffaffefffffffff7f7g10/7g11/7ff",
  "bf33ffff3g15/bfbfffbf7bg58/bbffefffffeg12/7g10/abff2fffffffeeff6fffffffbff7bfeeffeffff",
  "fffb3b73g11/eff6f67ffffffffag11/3bf3g248/e6g23/6f7ffffffffeef7fffefbfffffbffeff7fffffb",
  "fffff7fffffffffeffffe7f3fffeg10/ag130/6f6fefff67ffffffff7f33ff6b26ff7bffbg19/7f73fffef",
  "feffef2affbbeafffffffffe7afff36bfefffffffffeffbfaffffffff"]

/-- Packed bitset 74 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask74 : Nat := sunMask% [
  "g180/7fff7ffffffff7g22/7g18/7g158/bg19/bg33/bg79/7fffff7g21/7g74/bg11/eefffffbg10/efff",
  "ffeffffffbg16/bffffffeg10/bg14/ef76g10/7fffff73ff7g23/ag20/bfffffbff3fffffbg20/bffffff",
  "ff3g121/7fffef7fefffffffff3fffffffefbfbfbg21/3g15/6g17/bfffffff7feg19/3g29/3g21/bf3ff7",
  "g18/bf7g11/bffbg34/7g17/7feg27/77fffffeg29/effffffeg16/7g149/bffbg14/eeg25/bg21/bg25/b",
  "fffffeffeg17/7g41/eg172/7g23/b7g41/effeg15/eg31/7fffffefffefffffffff3fffffffefffbfffeg",
  "11/efffffff3fffff7g25/efefffbfffffeg508/eeg23/eg10/eeg16/eff7g11/7fffffffffeffffefffff",
  "feg149/eg16/beffffbg29/efffffefffffbbg34/bg10/"]

/-- Packed bitset 75 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask75 : Nat := sunMask% [
  "g394/bg19/bg33/bg55/7g29/7g115/bg23/bg23/eg17/bfffffffff7ff7ffffffff7ff3ff7ff7g29/bg17",
  "/eg11/6g23/bfffffbg128/7g11/3fffffffb7bfbfbg21/3ff7g12/7g23/3g16/effffff7g10/7g16/b33g",
  "21/bfbffff7bg15/b77g10/bbffff77g31/7g17/7feg48/eg22/eg167/bfbg21/eg43/bg23/bg28/3g22/e",
  "feg93/bg37/eg10/eg17/eg50/bfbg23/efeg17/6g15/e2g29/b7fffffffffefffffffff3fffffffefffbf",
  "ffeg11/7fffffff3fffff7fff6fffeg17/efefffffffffeg19/7g22/7ffffb3g22/bffffffbg58/bbg370/",
  "eg23/eg13/7fffefbfffffbfffff7fffffbg15/efffffff3fffeg149/eg12/bffffeg47/beg35/afffffff",
  "f"]

/-- Packed bitset 76 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask76 : Nat := sunMask% [
  "g122/7g57/7fff7fff7ffff7g22/7g18/7g154/bfffbg19/bg113/7fffffff7g59/7g10/6g23/bg12/efff",
  "ff2g10/eg11/7bg16/3ffffffeg10/bfffff37fffffffff66g10/7fffff73g16/eg29/ebfffffbg29/bfff",
  "ffbg124/7f6fff7f6fffffffff3fffffff2fbfff6g21/3fffff7fffffff7f6g21/7fff7g19/7f3g29/3g23",
  "/2ff7g17/3ff6ffbg46/6f7g17/6g27/77fffffeg10/67g17/effffffeg17/7g131/eg16/bbfbg15/effff",
  "feg41/bg25/bfff7ffffeg17/7g18/efffff6feg15/7g171/6f6ffffeg16/a73fffff7f7g15/efef777g11",
  "/7f6g45/7f7g19/3ffffffbffffbfffeg11/efffffff3ffffffeffefffffffebfffffbg18/eg47/7fffff7",
  "g23/7g63/efffffeg23/abff2fffffffefffefffffffbfffbfeeffefffffffb3ff3g14/6g23/3ff3g249/e",
  "g35/efffffeg10/eg29/effffffeg141/efefffffeg15/efag47/bg21/eg23/"]

/-- Packed bitset 77 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask77 : Nat := sunMask% [
  "g378/bg15/bg19/bg17/bg77/7g23/7g72/6g23/bg17/eag10/eg11/7bg16/3ffffffeg10/bfffff3g10/6",
  "6efffffffff77bfff73bfffffafffffffff7ffffffaeg21/ebfffffbg29/bfffffbg130/7fefffffffff3f",
  "ffffffafbf7feg21/3fffffefffffffef7g77/3ffbg20/aff7g20/6ffbg46/66g16/67eg34/eg10/e7g24/",
  "eg166/bbfbg20/eeg17/effffbg18/bg25/bffffffffeg17/7g24/afeg74/eg12/bfffffbg22/ag14/efff",
  "fffffbffeg14/ag35/eg16/a7bfffbfff7g14/eefef77g14/6g47/7fffffffffefffffffff3g11/bfffeg1",
  "1/7fffffff3fffffffffefffffffeg25/eg45/bfbfffffbg15/bfbfffbg433/eg23/ef7g15/eg10/eff7ff",
  "fffbfffff7g14/effffffeg149/efffffffff7fbfff7fefff7bg22/7g18/bbg34/bg10/"]

/-- Packed bitset 78 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask78 : Nat := sunMask% [
  "g31/33fffffff7ffbffbfffffffff3ffff3ffbfffff3fffbfbg14/77ffff3bg19/7fffeg15/7g18/6ff6ff",
  "ffffffe7f6ff66feff7ff7fff7feffeg22/77fffffeffeg13/6g29/777fff66ffffabffff7f7f7fffffffa",
  "2ffffffff7ffffffffbg16/aebffffafffffbg40/afff3fefff7fafffffbfff3fag15/3g25/efffffbfffb",
  "g43/7f7fff7g11/7f7fffff7g39/7g19/7fffffffeff6ffeg20/3ffaffffffffaafaffeffaffffffff6g11",
  "/bbfbg14/3fffff6eg10/bffffff7fffffffefffff6fffffff3g11/afffaf6fff6fafffafbfffbfaffffff",
  "fff3fffffffafffbg13/efffffbfffffbfffbg11/7g121/7f6fffffefffffffff3g11/7f6fff7fff7fffff",
  "ffff6f6f3fffffbfff2fff3f6fffffeg13/7f6fff3g150/66f7g19/22ef6ff6ff6fbbbfffbbbfbfaeafafb",
  "bffffffffbfeeff6ffbg10/eabffff3bffffafffffbffffff7f7fffeffffeeg22/bbffffeg11/eag17/bff",
  "ffbbg17/effffbaffffbg23/eefeg26/effeffaeffffeefeffffffffbffbg26/bbffffbbffffag23/7ffeg",
  "21/6fefefffefffefffff7g40/76g13/eg133/6f6ffff6ff6g20/77f7fe7g10/7e6f6f666feff7ff7g31/e",
  "eeffffeg12/7f7g19/3g11/2f6ffffeffffefffff3b3fff3fffffaaffffff3ffffbfffffbg17/aeffffaff",
  "fffbg10/efeg47/efefffefefffff7fffffffefff6g29/eg11/7fff6feff7ef6fffffff7g11/a66f2f66ff",
  "6faebfafffffff7f6fefaeffefffffffaebf3g13/666g25/7g245/effeeg22/bbffffeffeffeefefffafef",
  "fffffffaffffffbfffffbfeg14/bfffffeaffffaffeg135/efefffeg22/bffbffeffefffefffffffffefaf",
  "afebffefffffafffbfbg19/eeag10/bg10/"]

/-- Packed bitset 79 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask79 : Nat := sunMask% [
  "g31/bffffffff7fffffbg14/7ffffffff3fffffbg20/3g40/7g21/7fffffffff7ffff77ffff7ff7fff7g27",
  "/77g22/6g30/77fff6efffffbg16/e7g34/bffffffag46/bfffbg19/ag15/3g105/7g39/7g19/7g127/eff",
  "fff7fffffff3g15/ef6fff7fffffafffffbfafffffffff7fffffffafffbg19/bfffffbfffbg11/7g121/7f",
  "7g15/3g13/7fff7fff7g13/3fffffffff7fff7f7g21/7g155/7f7g20/7ff7ff7ff7g35/7g20/7g18/7f7g3",
  "2/bg65/bfffffbg23/eefeg32/eeg58/eg23/7g24/efefefffefffeg195/7g30/7ff7ff7g14/7ff7fffff7",
  "ff7g53/7g19/3g11/bf6ffffeg16/3fffffeeffffff7ffffbfffffbg17/bfffffbg16/eg51/efffffeg13/",
  "eg33/eg11/7fffefefffefeg19/beefafeeffeffeffafffffffffefffeeffefffffffaeffbg14/eeg275/e",
  "g28/effeffeefefffffeffffffffeg29/bg14/eg141/eg25/bffeffeg13/efefafefffefffffafffffbg43",
  "/"]

/-- Packed bitset 80 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask80 : Nat := sunMask% [
  "g40/7ffbffbfffffffff7g13/3fffffbg20/3bg19/7g121/6g29/7f7fff66ffffabffff7f7f7fffffffe7f",
  "fffffff7g25/bg53/bfffbg19/bg15/bg79/7fffff7g11/7f7fffff7g59/7fffffffeff6ffeg20/bffefff",
  "fffffbafafffffaffffffff6g11/bbfbg14/3fffff7g18/7fffffffefffff6fffffff3g15/af6fff6fafff",
  "afbfffbfafffffffff7fffffffafffbg41/7g121/7f6fffffefffffffff3g11/7f6g21/3fffffffff6fff7",
  "f6fffffeg15/7fff3g151/7g28/6g16/eeeg15/eeg17/efffff7g18/7g130/eeg34/befffffeg41/bffffb",
  "bg28/7ffeg21/efffefffefffeg195/6f6ffff6ffeg21/7f7fe7g10/7f6f6f666fefffff7g51/7f7g19/3g",
  "11/2ffffffeffffeg11/3fffffeeg11/bfffffbg17/bg80/efffff7fffffffeg45/7fff7feg13/7g11/af7",
  "f2f66ff6fafbfag13/eeffefffffffaebf3g14/6g26/7g248/eeg28/effefffefefffefeffffffffeg14/e",
  "g14/bg150/efefffeg25/bfffffefffefffffffffefefafefffefffffafffbfbg43/"]

/-- Packed bitset 81 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask81 : Nat := sunMask% [
  "g31/bffffffff7ffbffbg14/bg14/bg15/7ffff3g20/7g38/effeg17/eg14/eg46/6g29/77ffff66ffffeb",
  "ffffff7f7fffffffe2g34/bg53/bfff3g17/7fbg95/7g96/6ffeg23/effffffffeffefffffeg20/bg23/7g",
  "26/efffff7fffffff3g11/bfffff6fff7g11/bg11/7fffffffafffbg13/efffffbg21/7g121/7f7g15/3g1",
  "1/7fffff7fff7g11/7f3g35/7f7g154/77f7g20/7ff7g17/bfffffbg17/7g20/7g18/7f7ffffffffeg23/b",
  "fffffeg59/bg149/7g26/efeg203/7f7g28/7ff7ff7g14/6f66ffeff7ff7g51/7f7g19/3g11/7ffffffeff",
  "ffeg11/3fffffeag11/bfffffbg17/bg22/eg51/efffffeg13/efff6g41/7fff7feff7ff6g19/b6ff2ff6f",
  "f7ffeffag14/effefffffffbfff3g15/7g25/7g278/efffffeg230/bffeg16/efffafebffeg11/bg43/"]

/-- Packed bitset 82 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask82 : Nat := sunMask% [
  "g19/3ffffff7f7g11/7ffbffbfff7fffff7ffffbffffff7f3fffffbg14/77ffff7g20/7g121/66ffffffff",
  "7fffbf7fffffffff7f7f333fff76ffffabffff7f7e7fffffff66fbfffffb7g20/afeffeefeg36/bfbg11/b",
  "fffbfffffffbfffffbfffbfbg15/bfbg59/7g13/7fff7fffff7g11/7fffffff7g11/7g47/7g10/6fffffff",
  "fbg14/3g11/bafbffeffbffffffff6g11/3bfbg14/3fffff6eg10/bfffff77ffffeeffff66fffffbfff37f",
  "bff777fffafafff7ffeff2faaffbeeeffaefbfff7fbffff7bffaefeg14/effefffefeg11/bfff77g123/7f",
  "6fffff6fff7fff3f3fffffff6fff7f6g18/e6f3fffff7fffffff6e6f7fffeg13/7f7fff7g27/eg11/7ffff",
  "bfffffe7ffffffff7fe6ffbfbeffffe2ff7fffffffb6ffffafffffe6ffbg17/7feg27/67fff7fbffffffff",
  "f676g10/6feff3fbbffbfbfff26ebffeefbfffffbff66g16/663ffff6eg12/bffff7g130/eefffffffbg20",
  "/efffffbeffffeeg10/bffffffeffffaffeg15/bg27/777ffff6ffeg13/67ffffef6fffffffefffeffffe6",
  "g70/eeffffeefeg15/eefffffffffefefffbeag15/bffefffeafffbbeeg14/afeffffeg21/6f6ffff6ffef",
  "ffff7fffffffe76ffff77f7f77fe7ffffffffeeeef666feff6ff6fff7f6g45/7f7g13/7fbfff3g11/3g23/",
  "2e6ffffag10/ebfffffbg17/eeg47/7f7fefbg15/bfbeffff7bfffffb7fffffffeg47/6effefffffffffbf",
  "3f77g10/23ff2f76ff6fabbf2g13/eeffefffffff22fe3g13/66feg21/7ff7g242/effffffeg10/bffffff",
  "eg10/effeffbeeefffefeffffffffafffffffbffffffeg14/efeffffeg141/6f6fffff6fffffffff7ffbff",
  "6f6fff7ffffffffeg14/6f6fffeffbffffeaffffbeg20/efeg21/"]

/-- Packed bitset 83 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask83 : Nat := sunMask% [
  "g240/77ffffffff7g15/7f7f3b3fff77ffffbbffff7f7f7fffffff7g89/bfffbfffffffbg11/bg15/bg75/",
  "7fff7fffff7g11/7fffffff7g59/7g10/6g23/bg11/baffffeg11/6g11/3bg16/3ffffffeg10/bfffff77g",
  "10/6g10/3fffff77g10/7fffff2fffffbeffffaefffff7g10/aeg41/7g124/7f6fffff6fffffffff3fffff",
  "ff6fff7f6g19/6f3g13/7f6fffffeg15/7fff7g27/eg23/7ffffffff7ff6g11/2ff7g20/6g50/67g17/6g1",
  "0/6ffff7g11/eeeg15/66g17/eg24/7g130/eeg28/efffffbeffffeeg22/eg18/bg28/77ffff6ffeg14/7f",
  "fffffefffffffefffeffffe6g189/6f6ffff6ffeg13/e77fffff7f7ff7g11/eefef666fefffff7g53/7g19",
  "/3g11/3g23/3ffffffeg11/bfffffbg18/eg47/7g29/7g15/eg47/7g17/7g11/2bff2f76ff6fbfbf3g13/e",
  "effefffffff33ff3g14/6g23/7ff7g249/eg28/effffffefffffeg10/eg36/eg143/6fffff6fffffffff7f",
  "ffff6f6fff7g23/efeg17/bg21/eg23/"]

/-- Packed bitset 84 in the quad geo5r10neg z certificate. -/
noncomputable def certificateQuadGeo5R10NegZMask84 : Nat := sunMask% [
  "g270/bbbfffffffffbbg94/bg11/bfffbg19/bg17/bg77/7fffff7g11/7g78/6g23/bg11/bg17/eg11/7bg",
  "16/3ffffffeg10/bfffff7g11/6efffffffff37g12/afff7fffff2fafffbeefffbg17/ag175/efffffffff",
  "3fffffffefff7feg19/7f3g15/7g86/7ff7g11/aff7g20/eg50/6g18/eg10/6ffff7g17/eeg11/7g17/7ff",
  "ffffeg148/eeg28/effffffeffffeeg22/bg18/bg34/effeg21/eg11/eg82/effeg53/effffffffbffeg67",
  "/efffffffff7f7g12/eefef7g15/6g47/7g19/3g11/bg23/3g17/eg25/eg51/efbg15/bfbg21/eg66/7g10",
  "/abff2ff6ff7fbfff3g13/eeffefffffffb3g17/eg23/7ff7g249/eg10/bg17/efffffbefffffeg10/eg29",
  "/eg156/efffffffff7fffffffefff7g23/7g19/bg45/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R10NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R10NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R10NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R10NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R10NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R10NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R10NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R10NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R10NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo5R10NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo5R10NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo5R10NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo5R10NegZMask12
private noncomputable def m13 : Nat := certificateQuadGeo5R10NegZMask13
private noncomputable def m14 : Nat := certificateQuadGeo5R10NegZMask14
private noncomputable def m15 : Nat := certificateQuadGeo5R10NegZMask15
private noncomputable def m16 : Nat := certificateQuadGeo5R10NegZMask16
private noncomputable def m17 : Nat := certificateQuadGeo5R10NegZMask17
private noncomputable def m18 : Nat := certificateQuadGeo5R10NegZMask18
private noncomputable def m19 : Nat := certificateQuadGeo5R10NegZMask19
private noncomputable def m20 : Nat := certificateQuadGeo5R10NegZMask20
private noncomputable def m21 : Nat := certificateQuadGeo5R10NegZMask21
private noncomputable def m22 : Nat := certificateQuadGeo5R10NegZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo5R10NegZMask23
private noncomputable def m23 : Nat := certificateQuadGeo5R10NegZMask24
private noncomputable def m24 : Nat := certificateQuadGeo5R10NegZMask25
private noncomputable def m25 : Nat := certificateQuadGeo5R10NegZMask26
private noncomputable def m26 : Nat := certificateQuadGeo5R10NegZMask27
private noncomputable def m27 : Nat := certificateQuadGeo5R10NegZMask28
private noncomputable def m28 : Nat := certificateQuadGeo5R10NegZMask29
private noncomputable def m29 : Nat := certificateQuadGeo5R10NegZMask30
private noncomputable def m30 : Nat := certificateQuadGeo5R10NegZMask31
private noncomputable def m31 : Nat := certificateQuadGeo5R10NegZMask32
private noncomputable def m32 : Nat := certificateQuadGeo5R10NegZMask33
private noncomputable def m33 : Nat := certificateQuadGeo5R10NegZMask34
private noncomputable def m34 : Nat := certificateQuadGeo5R10NegZMask35
private noncomputable def m35 : Nat := certificateQuadGeo5R10NegZMask36
private noncomputable def m36 : Nat := certificateQuadGeo5R10NegZMask37
private noncomputable def m37 : Nat := certificateQuadGeo5R10NegZMask38
private noncomputable def m38 : Nat := certificateQuadGeo5R10NegZMask39
private noncomputable def m39 : Nat := certificateQuadGeo5R10NegZMask40
private noncomputable def m40 : Nat := certificateQuadGeo5R10NegZMask41
private noncomputable def m41 : Nat := certificateQuadGeo5R10NegZMask42
private noncomputable def m42 : Nat := certificateQuadGeo5R10NegZMask43
private noncomputable def m43 : Nat := certificateQuadGeo5R10NegZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo5R10NegZMask45
private noncomputable def m44 : Nat := certificateQuadGeo5R10NegZMask46
private noncomputable def m45 : Nat := certificateQuadGeo5R10NegZMask47
private noncomputable def m46 : Nat := certificateQuadGeo5R10NegZMask48
private noncomputable def m47 : Nat := certificateQuadGeo5R10NegZMask49
private noncomputable def m48 : Nat := certificateQuadGeo5R10NegZMask50
private noncomputable def m49 : Nat := certificateQuadGeo5R10NegZMask51
private noncomputable def m50 : Nat := certificateQuadGeo5R10NegZMask52
private noncomputable def m51 : Nat := certificateQuadGeo5R10NegZMask53
private noncomputable def m52 : Nat := certificateQuadGeo5R10NegZMask54
private noncomputable def m53 : Nat := certificateQuadGeo5R10NegZMask55
private noncomputable def m54 : Nat := certificateQuadGeo5R10NegZMask56
private noncomputable def m55 : Nat := certificateQuadGeo5R10NegZMask57
private noncomputable def m56 : Nat := certificateQuadGeo5R10NegZMask58
private noncomputable def m57 : Nat := certificateQuadGeo5R10NegZMask59
private noncomputable def m58 : Nat := certificateQuadGeo5R10NegZMask60
private noncomputable def m59 : Nat := certificateQuadGeo5R10NegZMask61
private noncomputable def m60 : Nat := certificateQuadGeo5R10NegZMask62
private noncomputable def m61 : Nat := certificateQuadGeo5R10NegZMask63
private noncomputable def m62 : Nat := certificateQuadGeo5R10NegZMask64
private noncomputable def m63 : Nat := certificateQuadGeo5R10NegZMask65
private noncomputable def m64 : Nat := certificateQuadGeo5R10NegZMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo5R10NegZMask67
private noncomputable def m65 : Nat := certificateQuadGeo5R10NegZMask68
private noncomputable def m66 : Nat := certificateQuadGeo5R10NegZMask69
private noncomputable def m67 : Nat := certificateQuadGeo5R10NegZMask70
private noncomputable def m68 : Nat := certificateQuadGeo5R10NegZMask71
private noncomputable def m69 : Nat := certificateQuadGeo5R10NegZMask72
private noncomputable def m70 : Nat := certificateQuadGeo5R10NegZMask73
private noncomputable def m71 : Nat := certificateQuadGeo5R10NegZMask74
private noncomputable def m72 : Nat := certificateQuadGeo5R10NegZMask75
private noncomputable def m73 : Nat := certificateQuadGeo5R10NegZMask76
private noncomputable def m74 : Nat := certificateQuadGeo5R10NegZMask77
private noncomputable def m75 : Nat := certificateQuadGeo5R10NegZMask78
private noncomputable def m76 : Nat := certificateQuadGeo5R10NegZMask79
private noncomputable def m77 : Nat := certificateQuadGeo5R10NegZMask80
private noncomputable def m78 : Nat := certificateQuadGeo5R10NegZMask81
private noncomputable def m79 : Nat := (sunMask% ["g2880/"])
private noncomputable def m80 : Nat := certificateQuadGeo5R10NegZMask82
private noncomputable def m81 : Nat := certificateQuadGeo5R10NegZMask83
private noncomputable def m82 : Nat := certificateQuadGeo5R10NegZMask84
private noncomputable def m83 : Nat := (sunMask% ["g2880/"])
private noncomputable def m84 : Nat := (sunMask% ["g2880/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [78308, 42346, 42355, 31141, 132552, 193363, 35379, 35859, 128602, 35935, 139754, 98, 119117,
    24366, 141816, 33973, 18790, 214242, 134948, 53851, 107683, 24204, 18708, 43043, 64104, 73546,
    206306, 53887, 258, 85551, 64071, 24115, 85534, 176235, 200066, 7576, 31165, 7630, 43842,
    54394, 109858, 72086, 31168, 8220, 33646, 134221, 7820, 180418, 100532, 113680, 79089, 119918,
    27857, 64713, 74912, 42821, 277919, 64604, 64550, 109105, 237246, 149209, 54409, 54575,
    134467, 71610, 235514, 73609, 169402, 47632, 181509, 75079, 211378, 119277, 206412, 31548,
    69294, 89019, 176426, 135146, 111931, 245795, 218279, 64431, 46838, 150350, 111223, 197435,
    175444, 100732, 70853, 46542, 42837, 113197, 24297, 1189, 26479, 76801, 188586, 188240,
    246001, 76782, 54080, 28049, 69618, 1222, 45693, 48198, 85922, 54825, 1333, 118350, 26731,
    100944, 44152, 33688, 21210, 171446, 215481, 89028, 161959, 1656, 133175, 245820, 193632,
    192679, 65558, 140570, 71045, 56023, 34303, 211586, 189455, 230850, 19976, 56143, 135545,
    163821, 28405, 135905, 106679, 49983, 106761, 149564, 94836, 55045, 78473, 36485, 169526,
    156639, 140458, 140466, 55411, 169546, 25135, 79632, 200661, 172031, 108229, 10022, 25147,
    118535, 20434, 71972, 3142, 176776, 140623, 189426, 49060, 108551, 49095, 242440, 49927,
    101263, 37663, 135861, 83997, 9728, 200424, 112219, 114226, 49246, 55784, 49998, 10302, 20120,
    145146, 246536, 219046, 50078, 107901, 11094, 28030, 142854, 2798, 183048, 136102, 149544,
    66851, 236916, 10500, 170064, 70051, 22022, 86481, 119712, 157039, 97055, 128924, 89166,
    122021, 140536, 113742, 79729, 1785, 140144, 36727, 212389, 10271, 88401, 113789, 112232,
    80322, 246451, 119165, 233631, 254589, 11009, 102057, 220502, 159958, 120635, 232538, 125939,
    98967, 99824, 66633, 80382, 89368, 66734, 11274, 108668, 161812, 50463, 145718, 20909, 90137,
    102409, 72251, 114645, 270096, 142700, 99136, 110124, 90219, 182305, 76411, 102455, 140806,
    223521, 126076, 98831, 90304, 94470, 198340, 71089, 133026, 151835, 122572, 2946, 136306,
    31400, 108298, 223492, 205279, 106427, 20037, 266672, 50615, 150484, 114262, 34501, 75193,
    92747, 11062, 114323, 173165, 112107, 50702, 34589, 30028, 152412, 50266, 37209, 152081, 4005,
    57977, 152327, 28657, 190825, 80086, 44558, 247416, 149513, 57033, 86426, 49688, 136838,
    142847, 89546, 11411, 133284, 145827, 184447, 247726, 33722, 90290, 187648, 218418, 142719,
    80693, 111473, 46199, 37957, 119770, 145238, 3909, 211640, 180683, 242425, 131761, 55774,
    151985, 96697, 50728, 161647, 114377, 2564, 34615, 207022, 108643, 37779, 122300, 37268,
    21780, 44588, 95235, 100321, 3521, 4184, 162089, 156861, 97071, 194318, 184600, 114126, 3930,
    75404, 3941, 58563, 2982, 114854, 114920, 58869, 215773, 157112, 190970, 181786, 252862,
    207183, 250243, 282477, 254664, 216919, 272696, 44810, 233964, 75473, 182650, 162182, 157209,
    171579, 129694, 242223, 271473, 166165, 289028, 195060, 115334, 160140, 80953, 212835, 266744,
    222213, 41881, 241122, 195100, 173358, 234049, 59373, 13599, 4637, 41912, 191178, 222052,
    227227, 151219, 123030, 196068, 254886, 72926, 13750, 259100, 4786, 45571, 59456, 235960,
    151248, 181890, 281487, 97532, 266829, 73877, 283445, 77961, 276485, 157678, 285805, 14037,
    241208, 210104, 91072, 228942, 91117, 223953, 207593, 170668, 199111, 226993, 196269, 91175,
    207643, 286981, 137547, 81127, 218572, 276948, 60135, 212275, 287673]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [182662, 152842, 113438, 157981, 201965, 152935, 81551, 81579, 284969, 225454, 283602, 266926,
    276167, 75771, 273790, 291835, 60604, 160220, 246374, 171018, 268312, 208034, 292208, 130528,
    270747, 264271, 137888, 224393, 22966, 29121, 221173, 277460, 210774, 218722, 141305, 265200,
    279509, 15428, 185931, 275213, 116466, 245157, 239125, 187853, 124286, 82126, 130808, 232786,
    208462, 191817, 61506, 239964, 259831, 269064, 162644, 162726, 283674, 198791, 289523, 191927,
    266640, 130891, 283171, 126966, 260514, 291550, 32301, 254314, 68056, 287805, 235127, 249630,
    132486, 164126, 227877, 252715, 32396, 245241, 217636, 116955, 255204, 141423, 147797, 127164,
    193097, 259972, 143591, 70408, 259367, 213650, 216055, 186487, 259798, 46756, 271925, 270955,
    73381, 202810, 144772, 217788, 274538, 219624, 62266, 269925, 232632, 222796, 82800, 112722,
    285254, 241820, 247320, 241837, 143765, 225038, 174414, 242997, 288321, 68361, 202964, 95584,
    153878, 110709, 195191, 251805, 53052, 148242, 148325, 35108, 205603, 290372, 17358, 199487,
    237020, 45302, 143810, 245544, 91884, 279316, 286334, 292512, 125395, 259536, 112759, 240569,
    239765, 244307, 291437, 236821, 287105, 291097, 203350, 148793, 209472, 291305, 287131,
    289558, 92033, 92057, 265327, 83421, 278789, 267123, 40917, 95831, 63597, 141717, 282762,
    164604, 143956, 183140, 98532, 244351, 41071, 18177, 53684, 94302, 144060, 98617, 281339]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [32756, 63792, 23884, 18370, 23935, 7284, 107637, 32775, 68828, 18346, 26129, 88322, 68785,
    139718, 26178, 210527, 26217, 78709, 41282, 64178, 43577, 77040, 70662, 100493, 189637, 78753,
    100425, 35939, 27276, 119886, 36002, 31190, 43709, 126681, 27714, 204530, 92520, 24159, 85130,
    43751, 134794, 218, 18674, 31350, 172841, 33877, 200119, 8110, 151496, 47341, 88729, 24548,
    69648, 68997, 76282, 54613, 113604, 78749, 64130, 70799, 29940, 20282, 74875, 242801, 126865,
    64482, 113637, 53949, 8442, 79147, 64404, 223113, 24318, 110845, 126689, 183270, 220244,
    33992, 190247, 36479, 100889, 88370, 32918, 24581, 45906, 98723, 2110, 127589, 142587, 101975,
    1141, 135229, 8957, 54995, 113495, 43943, 1054, 8885, 100995, 45789, 8668, 181649, 161424,
    55392, 135463, 172598, 20380, 136406, 44380, 128840, 88579, 31846, 182469, 55750, 37727,
    216641, 58227, 136609, 142891, 79536, 273631, 140342, 160085, 240786, 189565, 70711, 106291,
    65420, 54354, 7695, 198867, 27391, 8231, 74972, 2003, 72360, 135422, 171958, 44052, 94869,
    27880, 199398, 24763, 72378, 188639, 120601, 69769, 172067, 168968, 140641, 46045, 194926,
    92689, 69810, 32908, 49332, 20682, 79848, 84778, 50606, 201037, 56830, 57797, 152279, 220414,
    20718, 89897, 94368, 108632, 168588, 57857, 176187, 92972, 50227, 30879, 237095, 93893, 28223,
    156794, 96417, 10422, 69905, 25394, 106938, 37366, 219837, 57254, 71259, 12637, 44776, 22099,
    58444, 46164, 222542, 29933, 41569, 77771, 50909, 34801, 22316, 240982, 243117, 220074,
    287280, 67356, 157525, 256757, 52169, 191874, 61656, 204076, 116858, 52343, 178984, 292798,
    141466, 224893, 108919, 163384, 221877, 83564, 95859, 222361]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [47231, 63812, 68776, 71518, 176268, 23977, 181055, 27261, 46809, 29697, 7516, 205926, 54058,
    42392, 41204, 140104, 132782, 120805, 71578, 194698, 70996, 274465, 127776, 70899, 43967,
    64906, 107778, 106105, 142155, 96156, 176471, 78369, 114045, 122444, 89262, 77522, 238559,
    84035, 58308, 26915, 36828, 80592, 94980, 254054, 159675]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [32784, 63812, 23977, 68776, 64055, 120567, 71518, 176268, 27261, 181055, 46809, 198981, 33182,
    160555, 46575, 41204, 53906, 29697, 43774, 54058, 120805, 68807, 107778, 106105, 74892,
    176280, 194698, 70996, 95352, 180277, 43967, 64906, 71578, 176471, 113205, 119071, 84035,
    212233, 127776, 26915, 57520, 281975, 254054, 121411, 159675, 258434]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [47231, 78324, 68776, 74666, 71518, 47243, 176268, 26166, 23977, 69043, 7516, 205926, 53930,
    41204, 29697, 181055, 107778, 140104, 70996, 1270, 70899, 78922, 142155, 96156, 251091,
    194698, 132782, 101020, 120861, 108533, 239822, 164856, 182437, 89262, 77522, 238559, 58308,
    26915, 80198, 13109, 36828, 94980, 40313, 240158, 52823]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [78324, 63812, 134864, 26166, 41204, 176268, 27261, 181414, 47447, 53930, 46809, 160555, 7517,
    205926, 132782, 198981, 70996, 181055, 88705, 1079, 176280, 88857, 486, 194698, 161973,
    215657, 29861, 56723, 250200, 95352, 1270, 70899, 78922, 25032, 71578, 36410, 54227, 167948,
    21252, 108533, 89262, 238559, 84035, 11435, 11704, 87744, 94980, 201293, 6867, 293360, 40313,
    240158, 288488, 286355, 144070]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [63792, 23977, 23884, 23935, 107637, 32775, 63812, 18346, 68785, 47304, 19053, 26178, 119886,
    41204, 134864, 204530, 78709, 27261, 29695, 100493, 100425, 42376, 31190, 68807, 64055,
    105944, 160547, 88705, 43709, 88729, 7517, 29647, 78757, 36002, 180285, 200102, 70799, 169208,
    26217, 8442, 198981, 7499, 29940, 100644, 64561, 7787, 43751, 33877, 27440, 134794, 119071,
    218, 36127, 45811, 70898, 7923, 31358, 200119, 46809, 47868, 19346, 206416, 183270, 69196,
    21188, 176280, 88370, 486, 76282, 8624, 112840, 151653, 220244, 8957, 200277, 25058, 8110,
    27647, 113205, 219448, 113350, 41292, 1141, 135229, 25032, 74892, 176305, 54227, 176519,
    126689, 19659, 167948, 8668, 79694, 79373, 84035, 41588, 189142, 94848, 106137, 150740,
    223113, 33296, 20282, 24581, 69648, 244727, 156679, 101126, 133682, 2215, 134368, 135473,
    111329, 77516, 142587, 101975, 194926, 195699, 33042, 106938, 216717, 250200, 273631, 140342,
    33865, 1079, 47988, 71578, 73553, 100889, 64459, 112147, 64404, 88857, 19725, 8885, 74972,
    47726, 54345, 113604, 46848, 114140, 219025, 132587, 206551, 261034, 204667, 136406, 114045,
    48621, 35505, 24763, 161973, 204694, 168968, 188754, 94899, 189497, 50029, 20682, 102037,
    88172, 216641, 127601, 182591, 156732, 99860, 211923, 142891, 193718, 183655, 69994, 71259,
    160085, 58444, 67071, 131732, 77732, 46191, 70958, 50909, 189565, 36410, 35551, 72360, 135422,
    171958, 42463, 184174, 200412, 94869, 46605, 106618, 184381, 69769, 176878, 156935, 29861,
    250175, 122608, 110950, 169760, 89263, 56830, 57797, 188827, 89897, 108632, 34570, 168588,
    92972, 49505, 212233, 93930, 133022, 136529, 69919, 219059, 74155, 161940, 197685, 207050,
    21089, 95352, 41448, 41569, 11704, 77771, 110213, 12823, 57629, 281975, 22316, 90621, 207260,
    152498, 181877, 91044, 129828, 196176, 266426, 34827, 14557, 32144, 133080, 130222, 262970,
    38855, 150561, 289507, 141190, 236209, 34835, 5816, 247706, 245079, 61022, 231914, 78144,
    130669, 116426, 188875, 191729, 73244, 227683, 51913, 272205, 82260, 162703, 191884, 215022,
    221516, 141466, 269302, 204121, 126983, 131256, 52950, 275462, 277561, 163388, 179839, 83556,
    245764, 95890]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [32756, 41, 7284, 47269, 68776, 68828, 120567, 26129, 70662, 18370, 33182, 43577, 189637, 574,
    88322, 210527, 70650, 64482, 42392, 53906, 106105, 151496, 78383, 126865, 120805, 44380,
    128840, 55750, 151735, 24548, 54995, 190428, 242801, 45789, 48802, 84778, 20718, 203845,
    50227, 37727, 28223, 182592, 34801, 271007, 234313, 256757, 186174, 104168, 204076, 253203,
    213683, 254054]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [41, 63838, 47269, 26129, 70610, 43566, 18370, 120567, 100572, 52, 204271, 70650, 160595, 41610,
    574, 64165, 43943, 88322, 25046, 92430, 56060, 53906, 63982, 24548, 206398, 106105, 100994,
    54641, 120805, 190187, 44380, 50142, 131712, 151735, 20269, 36281, 190428, 134550, 88579,
    164876, 92672, 48802, 164317, 156714, 75211, 203845, 56428, 3682, 114450, 182592, 2855, 37379,
    49769, 70187, 104168, 253203, 273054, 70559, 270587, 277774]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [32756, 7284, 78324, 18370, 68828, 70662, 43577, 77040, 181055, 189637, 210527, 53930, 64178,
    151496, 126865, 231461, 53949, 24318, 242801, 64482, 136609, 78749, 176255, 65420, 24548,
    78922, 54354, 7695, 54995, 43943, 27391, 113519, 74875, 190428, 45789, 2003, 135375, 190554,
    27880, 108533, 114193, 88579, 127589, 79848, 84778, 176187, 50227, 28223, 10422, 79536, 22099,
    240786, 256757, 104168, 293360, 270477, 224893, 213683, 288488, 95859, 222361, 105709, 144070]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [32756, 41, 31133, 18370, 68828, 52, 41610, 70650, 64165, 203712, 36308, 68917, 43943, 151496,
    92430, 126865, 231461, 25046, 242801, 113637, 2998, 1893, 176255, 183851, 24548, 206398, 8742,
    119845, 32918, 27391, 34274, 114193, 127589, 160901, 172873, 189239, 79848, 37140, 203845,
    152068, 106980, 42925, 134032, 70187, 61561, 178930, 253203, 144704, 293360, 264958]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [32756, 63792, 47231, 23884, 78324, 18380, 47243, 7284, 23935, 107637, 26166, 68828, 181055,
    210527, 68785, 41292, 26217, 85130, 53930, 47447, 64004, 24376, 78753, 189637, 100425, 70662,
    119886, 7516, 43577, 31188, 132782, 24159, 126681, 225957, 70982, 160555, 100493, 64130,
    172841, 126865, 183270, 27276, 200119, 106291, 70799, 78922, 64306, 242801, 8957, 113505,
    8668, 127589, 64738, 70899, 1079, 65420, 135258, 176480, 190247, 64913, 190258, 88857, 1054,
    45906, 114591, 161759, 172598, 120861, 88579, 215657, 160901, 107825, 84778, 89262, 238559,
    205789, 152279, 79536, 140342, 80198, 12637, 240786, 209982, 114747, 1270, 181283, 1141,
    33992, 29936, 24278, 8183, 54354, 106325, 26545, 69271, 55003, 36433, 64404, 43943, 36410,
    24581, 27391, 100995, 2003, 72360, 98723, 181649, 55392, 44052, 113947, 94875, 114193, 239822,
    164856, 26525, 194215, 168968, 176896, 223335, 46045, 250175, 122608, 20624, 49332, 20682,
    79848, 56830, 176187, 30879, 237095, 154812, 11552, 22099, 222542, 36828, 77771, 87744, 93229,
    94980, 220074, 201293, 201304, 262109, 13466, 242593, 167256, 162617, 256757, 174168, 188458,
    270479, 224893, 40313, 240158, 233448, 46358, 156235, 221877, 63523, 228535, 83564, 105709,
    144070, 118256]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [23977, 18346, 47278, 74666, 88322, 69043, 205926, 26129, 32775, 120802, 220244, 135229, 8442,
    70996, 36346, 36002, 69648, 194698, 160091, 189565, 78749, 107778, 88370, 142155, 251091,
    106095, 161424, 85239, 27880, 20380, 101020, 44397, 77522, 240095, 108632, 71259, 58308,
    273631, 11532, 44778, 29933, 34801, 22316, 240982, 52169, 241698, 127438, 179877, 284217]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [18346, 139718, 134864, 53949, 32775, 41204, 43709, 36002, 54613, 47341, 78749, 8442, 69648,
    113604, 135229, 8742, 88370, 167948, 220244, 95352, 189565, 100889, 198875, 20282, 135375,
    219511, 20380, 24763, 109505, 161973, 136799, 86067, 55750, 71259, 273631, 160085, 41448,
    21124, 11704, 50909, 22316, 52169, 258757, 131256, 179877, 95859]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [23977, 47278, 74666, 53913, 69043, 120802, 32773, 203648, 85566, 27334, 96069, 8442, 154546,
    194698, 77161, 161367, 142759, 78749, 118283, 35982, 140060, 107778, 54702, 183757, 100792,
    194385, 142155, 106095, 85239, 76535, 28122, 109505, 77522, 84825, 240095, 58308, 11532,
    160091, 21115, 41448, 259868, 170217, 134078, 16681, 127438, 68315, 179877, 179989, 278647]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [47278, 134864, 53913, 203648, 8702, 120802, 32773, 41204, 27334, 64561, 96069, 135229, 106095,
    83869, 95344, 142759, 118283, 35982, 140060, 1430, 194385, 135375, 244556, 20380, 109505,
    161975, 10207, 9656, 141942, 86067, 86191, 161367, 173181, 66006, 21124, 170217, 270185,
    134078, 71317, 258757, 127438, 264351, 32464, 68315, 291671]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [32756, 78324, 18370, 32775, 68828, 26166, 134864, 134849, 7451, 53814, 41204, 78709, 181055,
    85130, 160555, 108195, 18584, 100425, 119886, 7517, 112810, 47459, 41292, 88705, 47341, 31190,
    476, 198981, 64561, 29731, 135258, 111945, 225957, 121892, 29940, 206398, 176280, 88857,
    255991, 134794, 54748, 231461, 119071, 36308, 33963, 20282, 486, 193420, 126865, 168947,
    180285, 7491, 106291, 135229, 25032, 27391, 200119, 43136, 70824, 133668, 203712, 126703,
    19659, 167948, 79132, 183851, 199254, 74875, 242805, 92488, 45811, 8742, 36433, 19725, 8231,
    7711, 111919, 21252, 35982, 100889, 8668, 55392, 2998, 190554, 77068, 1079, 176480, 55003,
    150740, 36410, 8885, 21218, 43060, 135375, 132587, 244556, 113947, 200383, 20380, 24763,
    161973, 26525, 2409, 204694, 101975, 168968, 56723, 37859, 96616, 65420, 73553, 33296, 71715,
    31375, 244727, 2055, 113929, 1642, 136406, 128095, 110937, 127589, 87631, 197508, 160901,
    188754, 250175, 144458, 79848, 89263, 83869, 106829, 211439, 21658, 4089, 156982, 30958,
    229527, 58068, 90109, 136609, 71259, 79550, 273631, 161940, 160085, 22099, 42925, 95352,
    240786, 50909, 114747, 48146, 100937, 48291, 211353, 114193, 136799, 133004, 9656, 89100,
    156935, 86067, 29861, 172873, 46058, 122608, 189497, 189239, 49332, 20682, 84770, 102714,
    205789, 113393, 177038, 95028, 30879, 190802, 173181, 49560, 72482, 95179, 182552, 20748,
    172122, 49639, 261052, 44266, 58031, 177145, 136022, 136058, 95228, 198753, 95257, 41730,
    131689, 244574, 250200, 156732, 211923, 89628, 3732, 193718, 57254, 183655, 211487, 140759,
    114504, 235557, 80198, 12637, 44744, 207042, 131740, 86565, 36828, 80594, 11704, 95399,
    157090, 134032, 283741, 170221, 233975, 241062, 204765, 67356, 71317, 288340, 210731, 184890,
    170457, 90930, 173241, 176093, 277311, 162413, 129828, 119479, 220758, 14119, 143164, 202320,
    242593, 61481, 82182, 130856, 256757, 260799, 82260, 234453, 227842, 158780, 257046, 284777,
    275792, 132524, 265049, 289605, 269302, 230470, 270477, 224893, 258757, 82715, 196962, 131256,
    52634, 213683, 240158, 156235, 159372, 289616, 96063, 289644, 281252, 171326, 40655, 117847,
    119035, 250899, 277561, 288488, 179839, 40861, 240171, 144070]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [63792, 23884, 107637, 18346, 7284, 26178, 23935, 26217, 70662, 68785, 210527, 189637, 204530,
    27261, 24376, 78757, 64178, 92520, 126681, 46809, 218, 43577, 100493, 176255, 29647, 36002,
    70799, 176305, 151496, 190428, 54613, 8957, 190247, 113519, 24318, 76282, 113604, 219511,
    1855, 215657, 43709, 64404, 88370, 24581, 69648, 183270, 220244, 45906, 44052, 172598, 164856,
    1893, 194926, 238559, 53930, 1270, 1141, 78922, 71578, 19698, 36479, 43943, 1054, 54345,
    132782, 135422, 171958, 235447, 2110, 94869, 48621, 109505, 88579, 32908, 56830, 152279,
    84035, 176187, 50227, 69919, 182591, 106938, 58227, 195650, 142891, 140342, 22316, 199633,
    270185, 181259, 167256, 141466, 204121, 126983, 40313, 275462, 163388, 221877, 105709, 193983]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [63792, 23884, 27158, 18346, 107637, 52, 23935, 203647, 26217, 19053, 27261, 78757, 176255,
    31358, 31485, 100493, 29647, 8442, 7923, 176305, 218, 27287, 68917, 70799, 119845, 8702, 8957,
    76819, 32810, 88313, 220244, 105944, 43709, 69196, 70898, 78922, 74892, 19698, 64404, 69648,
    30793, 54345, 76282, 54613, 113604, 206551, 1893, 182591, 69994, 36127, 189142, 106112, 71578,
    106137, 135422, 171958, 2110, 94875, 34274, 48621, 113377, 194926, 42557, 50029, 136529,
    42647, 206822, 128546, 110078, 106938, 99860, 93095, 106980, 142891, 66006, 77740, 77771,
    110213, 281975, 22316, 243117, 205489, 277893, 186174, 104573, 144704, 141466, 229191, 204121,
    126983, 219655, 275462, 245660, 163388, 198154, 118000, 245764, 264958]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [63792, 23884, 27158, 47243, 23935, 159824, 53913, 35474, 70662, 18456, 210527, 204530, 24376,
    189637, 64178, 77040, 41221, 78757, 92520, 100493, 24159, 126681, 8702, 68785, 218, 100571,
    176569, 70799, 78922, 8957, 113505, 118283, 53930, 47447, 64130, 88313, 106095, 120802, 27334,
    131449, 140060, 106325, 47932, 190247, 64404, 24318, 54345, 30557, 132782, 107825, 93095,
    161873, 189142, 1270, 34059, 44107, 24392, 190258, 260956, 94875, 195226, 48621, 149447,
    37072, 225588, 238559, 114100, 58227, 66006, 142759, 136753, 256425, 115089, 270185, 134078,
    201304, 38267, 199091, 277893, 219664, 167256, 141466, 211748, 32464, 68315, 91974, 163388,
    285965, 291671, 105709, 193983, 118256]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [63792, 27158, 52, 23935, 159824, 210818, 35474, 53913, 18456, 70662, 19053, 218, 78757, 27334,
    210527, 154518, 176255, 54117, 176305, 41221, 113604, 92520, 8702, 29647, 68917, 140060,
    70791, 119845, 32810, 176553, 176569, 27287, 53930, 33865, 78922, 106325, 176355, 27261,
    131449, 74892, 7835, 88313, 30557, 120802, 77201, 10813, 151796, 183373, 93095, 161873,
    177315, 229763, 105944, 189142, 132956, 1270, 215466, 106112, 44107, 76819, 24392, 19698,
    132782, 135384, 227063, 37600, 48621, 107839, 194926, 21493, 149447, 37072, 225588, 88204,
    50227, 28618, 3607, 114100, 206822, 106980, 142891, 66006, 37517, 44313, 93866, 242742, 95475,
    146441, 70248, 38702, 104573, 141466, 204121, 126983, 211748, 275462, 163388, 198146, 264958,
    193983]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [52, 32773, 63838, 87170, 134864, 128602, 203647, 139754, 78709, 30310, 41282, 42376, 218,
    160547, 27261, 64119, 24366, 18614, 19053, 78731, 100425, 109450, 105944, 29647, 258, 278,
    112810, 176255, 171, 31335, 24074, 24523, 64071, 78757, 180235, 85551, 24059, 47474, 18674,
    180285, 24204, 18708, 29940, 109858, 133668, 113599, 34041, 200102, 225547, 18974, 169402,
    7904, 54184, 100864, 215466, 1333, 33646, 87188, 36089, 8068, 176305, 245805, 54117, 7835,
    180290, 447, 31375, 70898, 64818, 74997, 19612, 669, 30561, 169208, 88059, 64690, 43842, 1079,
    74892, 64627, 198981, 134794, 672, 19659, 154543, 8220, 21218, 131809, 71835, 69326, 64561,
    47666, 87402, 183961, 19142, 141844, 107738, 955, 176280, 36410, 69648, 76261, 149197, 19100,
    69029, 131479, 69196, 1222, 8206, 76819, 119845, 19725, 132571, 151653, 70853, 108264, 231448,
    1124, 33557, 106112, 85819, 19698, 206398, 25032, 24624, 199810, 88857, 1441, 26479, 46836,
    211367, 55841, 89028, 195226, 197604, 189436, 161973, 37011, 49179, 197524, 44019, 219025,
    1494, 33234, 154585, 176623, 65466, 244727, 171487, 140458, 206505, 55411, 129110, 2409,
    31846, 151927, 28425, 34319, 212389, 76557, 94899, 29861, 266379, 92672, 200606, 109944,
    156754, 55338, 154738, 144458, 151058, 72360, 135422, 195560, 42463, 255753, 194965, 165265,
    134550, 220061, 113970, 2168, 245820, 135709, 140538, 160923, 172027, 101213, 136406, 111329,
    48621, 177018, 10248, 19817, 27993, 76351, 65702, 55774, 266672, 161464, 42557, 49294, 184117,
    20120, 222512, 96667, 212593, 11062, 152068, 95179, 122156, 100321, 58068, 70958, 3930, 79570,
    77201, 220362, 55158, 133175, 108521, 34457, 109164, 200503, 189933, 48984, 210918, 194242,
    25166, 49893, 181309, 69769, 1893, 80322, 181324, 110950, 189239, 239826, 69831, 73799, 11965,
    89263, 92852, 102028, 209896, 88548, 102037, 125906, 56849, 50142, 25312, 114364, 194992,
    133995, 258118, 57915, 129204, 102771, 98991, 152097, 80473, 173490, 4036, 172122, 31943,
    108658, 184543, 3521, 86434, 181756, 13068, 11411, 203867, 110128, 20986, 41541, 200881,
    184352, 94470, 160085, 67076, 142748, 131732, 84136, 220436, 95344, 102564, 226772, 121586,
    3871, 78534, 194794, 20219, 89819, 31817, 12839, 77797, 189565, 58576, 244556, 200383, 211572,
    131884, 127224, 11889, 48504, 261034, 3142, 109696, 188772, 21531, 109410, 92903, 102098,
    11153, 37140, 152414, 80382, 89958, 114377, 71221, 50765, 190802, 177046, 12209, 122263,
    28661, 190840, 95191, 140266, 45513, 281668, 238239, 21878, 41730, 114432, 181536, 33072,
    65953, 46133, 250200, 156732, 99860, 149544, 140736, 127271, 260830, 273632, 72714, 71259,
    273631, 25502, 187720, 70130, 44744, 73827, 22085, 136270, 76618, 99886, 37554, 71116, 136306,
    3941, 66191, 176712, 101126, 79694, 101263, 219046, 11002, 86212, 127248, 212233, 193650,
    50266, 34615, 80421, 30958, 198753, 37859, 149695, 37393, 106980, 142891, 26897, 96594,
    200986, 229763, 161940, 197685, 142719, 44313, 89781, 20229, 216490, 281975, 177481, 260122,
    114951, 238730, 97091, 289452, 251170, 241007, 205453, 44810, 122880, 220573, 220578, 242464,
    173542, 243117, 162182, 152498, 28973, 97347, 278184, 251224, 59258, 177672, 13508, 41881,
    42973, 222562, 289670, 290212, 146176, 183064, 207305, 215798, 13750, 162396, 288131, 260268,
    150277, 95475, 4796, 123130, 47126, 184983, 33383, 257495, 196176, 119479, 146349, 100014,
    260328, 281389, 137390]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [270001, 38560, 173731, 282137, 14119, 269421, 152681, 38621, 91158, 261351, 38646, 152689,
    261379, 274782, 38702, 99508, 262891, 134108, 286488, 33130, 201881, 195407, 260396, 260035,
    166983, 248219, 220893, 150951, 291697, 111167, 256580, 14529, 14557, 60225, 212295, 193759,
    155930, 81445, 60266, 178308, 32144, 133078, 157973, 130222, 224135, 246657, 276640, 118694,
    171641, 224185, 150569, 220932, 167052, 279441, 60604, 5444, 176072, 255078, 192958, 236097,
    267324, 75781, 242921, 271327, 191569, 236176, 173888, 238037, 185943, 51711, 265742, 130782,
    143352, 195295, 232040, 156064, 174096, 124328, 282313, 130808, 143453, 29196, 15556, 51913,
    208462, 120281, 227741, 103995, 147320, 242593, 61481, 78233, 116565, 285043, 202375, 224733,
    232809, 112583, 250120, 52025, 15637, 253164, 259945, 186174, 259827, 104120, 260797, 281178,
    162703, 39682, 162726, 191884, 237685, 193863, 208573, 162762, 257074, 210405, 238320, 178930,
    61786, 165350, 168721, 82409, 197938, 274904, 197952, 221516, 143482, 196778, 234578, 128410,
    291741, 126377, 158754, 257054, 162848, 260897, 116971, 147797, 220116, 126594, 205045,
    288062, 243762, 68072, 74308, 284814, 110522, 46743, 226373, 144704, 138408, 291762, 251059,
    141466, 186459, 202675, 269302, 121668, 68162, 224876, 228043, 255616, 270477, 62204, 35003,
    202810, 228781, 117207, 274538, 126983, 144218, 120381, 282099, 188469, 225002, 245285, 16872,
    232457, 52694, 105085, 40374, 167547, 264450, 210506, 193962, 242997, 138961, 286077, 273054,
    192205, 162949, 62544, 221632, 271155, 268534, 282673, 16984, 52950, 179323, 110725, 159183,
    197029, 113117, 148242, 86905, 192251, 164508, 276771, 225756, 275902, 156259, 175632, 265461,
    263227, 234854, 266601, 276229, 168167, 285624, 148506, 154158, 62933, 98101, 264468, 91708,
    17358, 290322, 159372, 289616, 246225, 281252, 91746, 168879, 272381, 26030, 83309, 45302,
    159403, 109364, 279316, 175297, 42762, 243977, 236756, 219655, 240569, 117875, 245660, 163388,
    203350, 179694, 187151, 198146, 215937, 143868, 179839, 99678, 179868, 204191, 29549, 17939,
    291618, 290968, 269753, 258564, 83527, 254513, 139495, 245975, 105575, 268063, 163587, 290589,
    76129, 221948, 18179, 118194, 18234, 144070, 223359, 105806]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [41, 31133, 68785, 35863, 70610, 193363, 63812, 107637, 132552, 23977, 111250, 41257, 47347,
    107683, 26178, 24087, 84616, 214242, 7451, 100572, 100493, 18790, 141816, 43888, 41204, 88705,
    43709, 85534, 24003, 30267, 47407, 70650, 160573, 7576, 64055, 88729, 210833, 31165, 64165,
    33973, 41610, 131447, 7630, 64906, 121545, 19346, 351, 8442, 1235, 134221, 46809, 246001,
    237229, 180399, 64350, 100644, 27647, 92430, 47784, 112840, 188700, 68878, 486, 107663,
    188584, 36281, 19848, 126689, 46542, 64713, 8957, 28049, 106129, 54575, 223113, 8885, 54443,
    119277, 219448, 277919, 69201, 8742, 54227, 73609, 36372, 151689, 189142, 8330, 71799, 199830,
    71578, 25058, 31168, 1398, 71715, 113197, 65429, 100994, 79021, 27857, 36203, 56060, 131788,
    21188, 1189, 135229, 27704, 171446, 25044, 73553, 112147, 64404, 127192, 113350, 156395,
    114045, 189950, 161565, 36727, 195699, 66734, 50360, 49604, 157058, 77771, 68987, 36127,
    193985, 27529, 47988, 85922, 203773, 33296, 20282, 169502, 114140, 159893, 163762, 206551,
    233701, 74186, 108229, 211246, 48438, 48463, 206685, 87608, 204667, 45953, 135473, 195683,
    163785, 34303, 27802, 49060, 166130, 9181, 204694, 142587, 71073, 156935, 10271, 88390,
    194926, 183020, 122608, 246536, 246451, 162008, 109990, 56830, 150484, 84035, 108632, 109713,
    66633, 127601, 152081, 80400, 200818, 20748, 49650, 161812, 49688, 77652, 99089, 89577, 90137,
    67071, 127300, 111473, 110213, 171543, 131761, 42837, 48037, 76801, 74972, 145586, 77184,
    165940, 184174, 2068, 128943, 9063, 200412, 65001, 55917, 156679, 2215, 10022, 2254, 216782,
    79263, 24763, 36695, 101975, 239793, 188754, 200424, 112219, 250175, 106733, 9799, 26789,
    206876, 120516, 188827, 89897, 254780, 203845, 34589, 49505, 49532, 57928, 102170, 21702,
    261052, 193710, 161714, 95257, 150773, 169734, 50833, 149660, 90105, 216101, 2855, 37379,
    101869, 97071, 26691, 57520, 173339, 114727, 112390, 177247, 246129, 75404, 49769, 2980,
    173358, 227203, 259100, 244442, 97466, 99450, 255870, 214955, 161020, 225617, 255018, 75675,
    158007, 51239, 167075, 115865, 5287, 51348, 231809, 178366, 5586, 73201, 247641, 226249,
    73244, 227683, 116537, 84429, 272205, 61506, 61561, 150650, 82260, 260514, 138231, 270461,
    132486, 126393, 275792, 70412, 138776, 258955, 121710, 287063, 280562, 82958, 73406, 195191,
    117510, 17518, 112759, 275462, 286347, 163368, 117946, 17673, 17695, 260079, 221930, 262713]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [63792, 18346, 23935, 31141, 42365, 85647, 120567, 206310, 35918, 134774, 26217, 47304, 53906,
    43751, 810, 134948, 29695, 88370, 54641, 30807, 233594, 35551, 574, 8110, 47726, 70974, 54345,
    135166, 120805, 42821, 53851, 47912, 41588, 45811, 20269, 180418, 47868, 200320, 31548, 92533,
    109172, 11906, 88401, 165284, 190621, 96402, 102409, 57629, 71652, 41387, 24548, 24224, 94848,
    25081, 24581, 89019, 8624, 183270, 190187, 140570, 20479, 20527, 164317, 254589, 75211,
    166102, 2564, 96343, 93930, 3682, 133284, 114450, 12823, 58563, 212275, 287673, 5412, 51774,
    191729, 162704, 234689, 105390, 277774]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [7331, 45759, 47250, 100521, 31141, 156, 206310, 47304, 87332, 7433, 18480, 18834, 53906, 68917,
    29695, 215712, 43751, 35918, 53946, 150244, 128703, 121921, 1350, 88370, 574, 135166, 120805,
    53981, 47912, 24581, 183702, 24656, 105993, 257093, 222370, 54345, 231461, 98708, 92533,
    109172, 237984, 180265, 189698, 134774, 1090, 24224, 8349, 78998, 200366, 200005, 65010,
    190798, 53851, 20269, 54811, 134230, 25081, 27850, 89019, 132763, 41412, 77246, 140570, 20479,
    110937, 140625, 164317, 77522, 156714, 56339, 28603, 169432, 89492, 3682, 114450, 229838,
    93164, 57628, 67316, 248153, 41933, 137042, 120313, 162704, 131045, 164149, 105386, 277774,
    187388]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [35379, 42346, 23935, 31141, 42355, 206306, 119117, 35918, 26217, 47304, 29695, 68917, 69294,
    199254, 810, 42821, 134948, 231461, 88370, 24581, 211193, 8110, 36308, 121798, 41588, 71652,
    26455, 54811, 100944, 100532, 47726, 222368, 183270, 88401, 30915, 136838, 53981, 45811, 1141,
    54825, 183702, 257093, 121892, 200320, 20479, 46058, 165284, 190621, 11009, 102409, 95399,
    53851, 183851, 41387, 19388, 54409, 8120, 200277, 180418, 89019, 132763, 204397, 109192,
    31548, 215481, 134368, 1785, 140570, 151905, 110937, 108551, 33688, 160901, 83997, 89867,
    254589, 30879, 2564, 96343, 156982, 49639, 247416, 96523, 114450, 42925, 3909, 58563, 212275,
    287673, 60488, 281755, 147131, 241512, 51774, 191729, 246204, 112548, 126966, 253203, 158780,
    164149, 244307, 187388, 105557]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [47250, 210818, 100521, 156, 206310, 134948, 53906, 68917, 134774, 53814, 68892, 211193, 42821,
    121798, 189696, 56098, 47912, 1090, 19363, 30807, 180418, 1350, 233594, 105993, 175492, 69147,
    53981, 54811, 24224, 8120, 214295, 131427, 8349, 100582, 222370, 231461, 109172, 11044,
    237984, 132763, 270965, 206468, 187528, 78998, 109192, 140570, 200005, 20527, 11906, 65010,
    55751, 57628, 41387, 121892, 204397, 200320, 131590, 150418, 172056, 134368, 20479, 108551,
    140639, 33688, 83997, 88536, 164317, 190621, 89867, 254585, 96343, 195625, 28603, 190798,
    145387, 109734, 89492, 89628, 72779, 67161, 10593, 67316, 4609, 212275, 243484, 112408, 60488,
    76924, 85085, 175579, 278433, 120313, 162704, 202508, 289744, 158780, 131045, 226914, 105557]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [41, 31133, 68785, 7331, 45759, 35863, 70610, 107637, 132552, 47250, 156, 41257, 87332, 26178,
    100521, 214242, 41204, 47347, 53906, 206310, 7457, 139763, 189696, 7433, 210833, 64055, 30267,
    53981, 85534, 100572, 18480, 100449, 24003, 47341, 68892, 7568, 68917, 53946, 70650, 43888,
    150244, 215712, 180510, 24656, 47784, 32875, 1090, 132763, 199275, 112840, 64713, 100493,
    64165, 160573, 19036, 351, 106545, 105993, 200091, 246001, 73775, 88729, 43643, 71799, 1235,
    54227, 486, 188584, 128703, 180399, 134774, 8330, 8957, 24224, 8442, 25044, 25058, 27406,
    206480, 69147, 126689, 131447, 69201, 176148, 181058, 127192, 92430, 36372, 19848, 27529,
    54811, 134230, 72087, 1350, 100582, 27647, 64649, 8757, 180327, 106036, 211586, 56098, 157058,
    21188, 151733, 20269, 199830, 182996, 131427, 203773, 8885, 100299, 211378, 109192, 168525,
    44052, 109906, 27802, 65632, 156935, 55751, 11044, 237984, 229838, 47912, 41610, 193985,
    135229, 19388, 85922, 180416, 71715, 74972, 145586, 41412, 20362, 55917, 45953, 200005, 79430,
    166130, 109172, 108551, 9181, 135545, 204694, 9660, 33688, 65010, 10271, 76195, 88392, 194926,
    173418, 162008, 109990, 49364, 156714, 89880, 169794, 49469, 49505, 190798, 49650, 99089,
    131702, 72779, 144541, 134604, 46199, 114727, 67161, 68987, 1189, 8742, 32918, 25081, 27850,
    65429, 8349, 100994, 169502, 114140, 55372, 10627, 184174, 163762, 242306, 140487, 233701,
    172056, 77260, 48463, 226002, 223500, 175869, 204661, 140570, 20479, 156395, 163785, 156696,
    189950, 56685, 223150, 140639, 169444, 74197, 122049, 83997, 88536, 112223, 20030, 273428,
    9799, 230928, 26789, 101623, 109209, 150484, 92913, 254585, 149478, 89897, 56339, 2484,
    109713, 84067, 279792, 49532, 12996, 28603, 37211, 30639, 169432, 131992, 50360, 89412, 94420,
    187539, 161718, 149660, 89577, 90137, 256015, 3682, 58240, 195657, 89628, 30979, 121060,
    127300, 70159, 77771, 111487, 57520, 57628, 50583, 67316, 173215, 243068, 86630, 287308,
    41933, 137042, 59420, 97466, 99450, 275530, 157541, 271954, 170684, 137717, 137737, 161012,
    51034, 225424, 123723, 231809, 130405, 178366, 275662, 120313, 162704, 202508, 178918, 260890,
    289744, 275792, 6736, 35045, 126492, 105135, 226914, 186848, 234971, 83344, 288608, 286347,
    17673, 192467, 17695, 42796, 68748, 63758, 214231]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [63812, 23977, 84616, 107683, 111250, 24087, 27187, 18790, 64032, 24266, 33973, 47407, 121798,
    68878, 33889, 18834, 223113, 574, 43751, 73607, 46542, 43709, 100644, 155443, 231461, 106179,
    31165, 71578, 71137, 106129, 73553, 112151, 7986, 120805, 200366, 98708, 87608, 195699,
    131788, 64910, 171446, 31400, 33296, 199398, 77246, 65001, 156679, 108229, 48438, 135473,
    195683, 79263, 110937, 3198, 48663, 142587, 56749, 106733, 10938, 77522, 151985, 66633,
    193710, 95257, 161812, 214365, 216101, 101869, 24890, 171543, 142967, 248153, 288731, 269624,
    225617, 103152, 5586, 51939, 82260, 260514, 270461, 131045, 98181, 117946, 277774, 187388]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [63812, 84616, 193387, 210818, 24087, 27187, 149141, 24508, 18790, 78828, 43709, 18806, 210873,
    33889, 151458, 24266, 18834, 68878, 181109, 187483, 43751, 19338, 183943, 134948, 7611, 30300,
    100644, 155443, 106179, 188542, 31400, 71578, 106129, 164814, 112151, 223113, 7986, 210987,
    200366, 87608, 21387, 24763, 12816, 88872, 64910, 83946, 84965, 214303, 150746, 113673,
    120805, 98708, 44122, 114171, 85847, 242267, 45939, 65001, 200667, 195683, 44390, 11906,
    142591, 112932, 206293, 109229, 166102, 193696, 95257, 220135, 22131, 240820, 35723, 100273,
    25643, 129640, 166660, 269628, 81326, 292856, 60241, 260514, 131045, 257977, 222817, 23537,
    187388]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [84616, 63977, 88705, 210818, 24087, 149141, 121798, 53814, 18790, 47407, 24508, 18806, 252657,
    24266, 68878, 134221, 242714, 187483, 73607, 46542, 134948, 31165, 88313, 100644, 231461,
    131788, 71578, 106129, 8120, 54575, 73553, 112147, 106179, 55392, 87608, 24763, 77652, 43709,
    188542, 64906, 171446, 79147, 214303, 223117, 113673, 36485, 9332, 98907, 65001, 48438,
    135473, 79263, 142591, 188754, 71073, 258236, 106733, 188827, 84789, 151985, 99794, 34589,
    110968, 193710, 44603, 95257, 22131, 166660, 87808, 155691, 255018, 243484, 208600, 270461,
    131045, 23537, 83590, 231274, 159788]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [21, 63977, 193387, 210818, 78828, 18456, 149141, 18806, 31165, 33889, 24266, 7611, 131788,
    43751, 73607, 93795, 19338, 183943, 113691, 106179, 188542, 176415, 71578, 92611, 8120,
    164814, 176355, 120805, 21387, 110977, 88872, 64910, 34059, 214303, 150746, 1382, 33296,
    44122, 36485, 135649, 44390, 32998, 135907, 180590, 92774, 193696, 44603, 21840, 220135,
    22131, 240820, 35723, 100273, 129640, 166660, 87812, 155691, 67597, 46273, 270461, 131045,
    23537, 187388, 31116, 231274]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [210818, 35863, 42350, 70614, 193363, 132552, 18466, 18456, 180209, 119117, 100521, 41204,
    47341, 41239, 7491, 176235, 68892, 206306, 121798, 27287, 200066, 88705, 53814, 108195, 53981,
    33973, 64102, 64137, 31165, 7630, 134948, 68917, 29731, 7576, 27473, 131447, 19036, 74764,
    121892, 33865, 211193, 27440, 188586, 92430, 47784, 183851, 134221, 175492, 42821, 88313,
    111221, 112840, 36228, 69201, 1189, 270965, 8702, 54575, 31168, 31491, 64309, 132763, 154518,
    235514, 43060, 246001, 64524, 27857, 64713, 54811, 180418, 43136, 70824, 109105, 73607,
    211386, 77084, 106179, 8120, 188240, 54748, 231461, 180327, 46542, 131788, 69618, 193985,
    77068, 171446, 48198, 54409, 68959, 20282, 19751, 100582, 64431, 71652, 92666, 26455, 199830,
    85922, 8742, 73553, 223117, 32918, 211878, 119071, 156395, 44152, 24763, 77652, 1974, 65420,
    135229, 79147, 45944, 140570, 20479, 211586, 218359, 49060, 28411, 160901, 188754, 83844,
    36727, 212404, 168630, 165464, 180590, 246451, 99071, 237984, 150244, 41387, 150740, 33296,
    131590, 135375, 77169, 211013, 36485, 89152, 113929, 55917, 200661, 36640, 134368, 1743,
    175869, 9506, 135473, 140623, 77495, 108551, 20527, 11906, 135545, 37003, 32998, 135861,
    83997, 142431, 46058, 194940, 135938, 49332, 79848, 109209, 233631, 108632, 254780, 168588,
    37720, 30879, 127601, 37211, 152089, 80400, 87202, 156982, 161829, 3585, 90137, 177188,
    140759, 96616, 198340, 42925, 136689, 87731, 100273, 46199, 65365, 177247, 3909, 67161,
    132587, 150418, 10650, 9332, 20380, 106373, 48893, 135507, 205369, 204694, 142626, 200424,
    156935, 135905, 88536, 35557, 250175, 106733, 50615, 173198, 156714, 188827, 89867, 102714,
    92913, 151985, 34501, 177038, 211439, 114347, 232538, 3297, 212623, 34589, 30028, 106863,
    69876, 57928, 220319, 140255, 37779, 80663, 261052, 101762, 136033, 136501, 95257, 252199,
    3607, 229810, 58132, 46115, 89575, 244574, 133284, 270096, 93095, 89628, 193718, 177315,
    70005, 66006, 247726, 141991, 90290, 126731, 207042, 71089, 71305, 110883, 72278, 134596,
    136281, 34398, 87744, 26691, 177383, 75404, 2980, 129340, 67316, 283120, 59112, 87808, 204765,
    242223, 241101, 166165, 75525, 288340, 195074, 4609, 286951, 173358, 184890, 251299, 129828,
    266829, 290731, 277331, 146441, 225617, 191440, 32135, 173793, 51034, 75675, 130171, 146679,
    240399, 81579, 262970, 155954, 103240, 158021, 60488, 281755, 185423, 38972, 75771, 287400,
    85085, 103314, 60610, 5477, 205521, 5514, 170893, 280803, 275662, 147131, 39493, 84429,
    232786, 112548, 284257, 242941, 202508, 196720, 283171, 126966, 234500, 284548, 132486,
    158780, 253239, 104573, 132524, 229191, 230470, 148014, 142072, 272279, 271925, 247863, 30167,
    52685, 225888, 271222, 290372, 213965, 83344, 282722, 40655, 112759, 203328, 286347, 118000,
    40861, 240171, 92211, 282762, 260079, 105557, 183136]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [32756, 43, 18370, 31133, 107637, 26166, 31141, 68828, 42355, 78308, 100493, 98, 7451, 43888,
    141816, 24087, 47459, 134849, 203712, 214242, 242801, 100644, 36281, 41257, 8442, 28049,
    176148, 69294, 30793, 151494, 126703, 43709, 160573, 189142, 8957, 54825, 169502, 136838,
    41610, 25044, 71578, 54345, 19848, 188265, 200320, 107804, 36308, 36203, 44052, 176776,
    114045, 88390, 88401, 66633, 108643, 49688, 106291, 45693, 26731, 64404, 65429, 109192,
    215481, 55392, 49095, 69752, 112219, 194926, 246536, 150484, 254589, 254640, 203845, 49505,
    28618, 182552, 4089, 93022, 49604, 49639, 44266, 58031, 86426, 90109, 57076, 106938, 136102,
    102409, 2855, 114645, 67071, 110213, 95399, 243069, 196115, 276485, 257716, 191889, 138231,
    235127, 147771, 275462]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [21, 43, 31133, 107637, 111616, 47250, 156, 43888, 41257, 24087, 100572, 189696, 210833, 100493,
    139763, 7451, 30267, 26178, 63990, 47407, 43709, 199275, 214242, 8442, 28049, 64350, 151631,
    18790, 8957, 107663, 222370, 134774, 18806, 47904, 169502, 160573, 41610, 25044, 1235, 25058,
    176355, 19848, 126703, 36203, 55751, 254640, 157058, 68878, 189142, 8330, 71799, 1090, 34121,
    176148, 131427, 1378, 127192, 36064, 188265, 8511, 180399, 107804, 131842, 44052, 136350,
    56685, 194926, 49505, 110968, 89412, 93022, 131723, 111487, 63977, 70732, 21202, 19388, 33574,
    8349, 206468, 25093, 2068, 9063, 168547, 233701, 172056, 10022, 204667, 45953, 144969, 88390,
    112219, 84067, 49532, 28618, 145387, 4089, 193710, 44603, 161812, 66788, 211047, 57076, 3672,
    131702, 2855, 72779, 77771, 142967, 25660, 242115, 146028, 196115, 268941, 99450, 172711,
    167075, 283983, 178366, 191889, 293615, 228026, 267158, 139137, 23537, 275462]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [32756, 63792, 21, 111616, 26166, 27158, 42355, 68828, 27334, 78308, 63935, 18584, 141816,
    53913, 24115, 31190, 134849, 159824, 7451, 200119, 176480, 29724, 167948, 54825, 139779,
    242805, 64847, 126703, 214242, 35982, 63977, 140060, 106291, 69294, 176355, 47904, 135258,
    28049, 45693, 36433, 176553, 36308, 25093, 176776, 69752, 131723, 235557, 26731, 44107,
    127192, 8231, 7711, 109192, 215481, 131842, 36869, 21252, 37600, 36925, 87631, 37663, 112219,
    194926, 88415, 149447, 20666, 112107, 152046, 28618, 86273, 90109, 3672, 102409, 114645,
    79550, 86509, 98831, 197710, 11621, 93866, 95399, 25660, 13347, 276485, 91175, 70248, 274863,
    283674, 130871, 186298, 265049, 70408, 206184, 224893, 240030, 183169]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [32756, 21, 31133, 107637, 156, 68828, 111616, 47250, 27170, 139713, 27334, 159824, 189696,
    134849, 63990, 100449, 232907, 150377, 19009, 151494, 176355, 64847, 18806, 8442, 25044,
    199275, 242805, 169502, 160573, 139763, 106291, 127192, 19848, 180399, 36202, 55751, 63977,
    66199, 27694, 135258, 34059, 131427, 1382, 176553, 8511, 168525, 131842, 25093, 2069, 21252,
    9181, 101566, 230928, 212637, 131723, 68878, 8330, 21210, 34121, 112139, 176148, 935, 74972,
    161377, 44052, 176583, 168547, 112188, 36925, 144968, 113217, 88390, 20000, 20030, 122121,
    84067, 210658, 49505, 3970, 110968, 193675, 73816, 182552, 37262, 267941, 66788, 3672, 2855,
    69973, 152344, 226654, 11621, 72779, 89750, 25660, 242115, 152464, 260171, 242494, 13347,
    243069, 282815, 170457, 59420, 283418, 70248, 205039, 178918, 186298, 232268, 162868, 147771,
    253413, 290562, 139137, 42796, 183169, 214231]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [21, 43, 7331, 31133, 45759, 210818, 107637, 27170, 47250, 156, 41257, 100521, 63990, 41204,
    189696, 139763, 210833, 18456, 180209, 68892, 53814, 18480, 63977, 7457, 7433, 100449, 134774,
    53981, 160573, 18806, 199275, 150244, 134221, 132763, 33973, 180510, 73607, 121892, 93795,
    24266, 188542, 31165, 36064, 24254, 54068, 205760, 161329, 149141, 27529, 92430, 19848,
    106179, 1090, 19009, 176355, 180399, 43123, 8120, 214295, 64309, 242714, 64649, 214285, 77454,
    69201, 183861, 131788, 19388, 1235, 8742, 180327, 157058, 47912, 70732, 8330, 92666, 25044,
    176148, 72087, 131427, 1350, 33296, 106545, 211386, 169502, 8757, 145596, 155343, 9181,
    212404, 44222, 55751, 230928, 229806, 3970, 89412, 131447, 193985, 48189, 54811, 1020, 1117,
    68959, 1382, 8511, 132585, 77169, 36485, 219503, 77184, 44052, 112188, 200005, 211586, 66394,
    56685, 11906, 65632, 160901, 83844, 113217, 156935, 140218, 20030, 258236, 152046, 210658,
    49505, 131992, 87202, 41510, 66788, 118603, 231485, 211047, 131702, 177188, 195657, 44790,
    144541, 26691, 100273, 67161, 41387, 66199, 134230, 64623, 100102, 180416, 150746, 32918,
    48364, 74972, 44122, 131590, 161377, 169522, 238620, 55372, 10650, 168547, 10662, 183983,
    106373, 136350, 9991, 121973, 210577, 172683, 175869, 55661, 144969, 79430, 3169, 156696,
    21387, 132962, 111278, 190576, 121994, 204694, 56201, 142626, 65010, 88390, 88536, 35557,
    180590, 254780, 37720, 49532, 66701, 28603, 190798, 110968, 156949, 37211, 165486, 209848,
    173171, 220319, 145387, 135965, 109734, 215163, 44603, 161714, 149660, 220135, 127814, 126902,
    99135, 89609, 58240, 89628, 177315, 22131, 72779, 77780, 145529, 177247, 21152, 67316, 283120,
    166660, 87812, 155691, 243068, 166165, 234090, 184894, 196115, 59420, 177750, 244823, 235896,
    228626, 184961, 97466, 266785, 275534, 157541, 266829, 115492, 170684, 231809, 170893, 280803,
    268355, 242941, 202508, 196720, 205039, 178918, 208600, 292308, 232268, 237768, 6679, 265048,
    255698, 147892, 229191, 280095, 179259, 194609, 286269, 245409, 205700, 85090, 280889, 266031,
    209305, 253602, 98117, 150198, 139137, 292200, 250894, 23537, 288608, 286347, 117928, 159541,
    221968, 31116, 42796, 118187, 231274, 183169, 159788, 214231]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [35863, 111616, 42350, 193363, 214242, 132552, 24087, 26178, 47341, 121798, 88705, 100572,
    43888, 24003, 246001, 128703, 7568, 188584, 42821, 18466, 47407, 211193, 32875, 64713, 25058,
    30267, 77068, 34121, 199830, 8957, 24224, 171446, 181058, 46542, 106036, 135473, 24763,
    135545, 194926, 279792, 77652, 90137, 100493, 71799, 8442, 182996, 127192, 43060, 126703,
    2068, 20380, 55917, 223500, 46058, 34589, 140255, 49650, 187539, 95257, 270097, 3909, 177383,
    204765, 177605, 99450, 5514, 178366, 83344]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [26157, 27187, 132552, 100572, 26178, 47347, 43643, 78828, 100493, 154496, 7568, 128703, 200085,
    113691, 127192, 139957, 193387, 24003, 71137, 25058, 106313, 151733, 199830, 8957, 8442,
    176415, 71578, 935, 182996, 100994, 27406, 54924, 168525, 184017, 197468, 50728, 28628,
    110977, 77714, 46199, 7364, 30267, 351, 41610, 71799, 88872, 24224, 85922, 92611, 181058,
    24670, 10627, 140487, 194926, 84067, 128146, 72448, 193696, 49650, 121009, 99091, 21840,
    90137, 42681, 77771, 240820, 35723, 57520, 114127, 242494, 129640, 204765, 86673, 288505,
    99450, 256532, 81326, 178366, 162704, 291388, 260890, 270461, 33782, 265150, 172455, 107481,
    43416, 83344]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [26157, 42350, 27187, 111616, 68828, 193363, 232907, 47341, 88705, 27225, 211193, 8280, 42821,
    159824, 150377, 19459, 76475, 246001, 132780, 54924, 168525, 7364, 47305, 18466, 199830, 935,
    92498, 7775, 43060, 46542, 135473, 193379, 27690, 34121, 112139, 54409, 200459, 150418,
    176583, 184017, 55917, 24763, 31866, 122121, 84067, 30028, 12965, 193675, 140255, 37262,
    95257, 114660, 89750, 114127, 3909, 177383, 261139, 152464, 242494, 13347, 242223, 170457,
    272090, 252121, 198791, 263923, 253475]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [26157, 42350, 27187, 111616, 193363, 132552, 7356, 26178, 47385, 43643, 232907, 78824, 88705,
    53850, 100493, 154496, 150377, 42821, 27225, 139957, 23954, 128001, 85715, 132780, 113691,
    76475, 25058, 200085, 54924, 7364, 193379, 20269, 176415, 168525, 135473, 197468, 30475,
    180264, 135282, 71799, 64888, 106313, 34121, 112139, 24224, 182996, 24670, 176583, 184017,
    176898, 56748, 197632, 84067, 66648, 161620, 12965, 72448, 50389, 110977, 121009, 21840,
    160003, 89750, 136281, 34398, 37545, 114127, 242494, 242334, 99450, 178366, 263923, 211799,
    291388, 265150, 172455, 218012]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [63792, 78308, 63838, 87170, 18380, 32773, 26166, 134849, 87332, 18456, 139758, 47341, 100571,
    77040, 121798, 64153, 210527, 7395, 141816, 160555, 53913, 70662, 43577, 18593, 69564, 31188,
    7381, 107683, 85534, 85551, 7588, 78757, 74686, 7576, 24063, 27334, 41221, 35982, 35474,
    53930, 43043, 74935, 151631, 111239, 109007, 84655, 212169, 88313, 554, 211193, 54080, 36202,
    106291, 7835, 119071, 27694, 44107, 55003, 48291, 45532, 176569, 135168, 19121, 64913, 113585,
    106095, 242805, 30557, 92520, 64847, 70853, 8702, 106112, 8183, 84980, 183760, 64818, 74997,
    120440, 55036, 176480, 85817, 245805, 121892, 54622, 199801, 231463, 8668, 1270, 140060,
    34428, 134230, 26731, 919, 7711, 43136, 131809, 70791, 64623, 98703, 34059, 36433, 8068,
    183851, 135258, 19721, 27704, 25032, 106325, 8451, 36402, 64529, 113666, 100995, 76585,
    223117, 88857, 33646, 1430, 94778, 55123, 2111, 9371, 113929, 129110, 176804, 132960, 10813,
    31491, 131842, 244556, 2091, 235447, 24693, 21252, 111701, 176998, 77495, 48621, 111669,
    49955, 197508, 141942, 107839, 167963, 21493, 37066, 10889, 98967, 66623, 131955, 80382,
    114377, 154672, 28223, 34627, 49560, 129284, 50489, 110922, 37558, 177383, 135603, 32975,
    169526, 2055, 184129, 32984, 260956, 254228, 122023, 192679, 160921, 189933, 169955, 177255,
    101159, 184061, 55622, 171460, 176776, 36925, 20527, 26525, 9646, 151796, 257118, 142626,
    176896, 135905, 165464, 88415, 10275, 106733, 149447, 174915, 84770, 133245, 102028, 173198,
    129151, 65794, 31885, 109722, 56921, 128153, 34599, 223516, 152097, 99034, 2834, 189297,
    195650, 37503, 277817, 200881, 203791, 216607, 69531, 37939, 58463, 56505, 28280, 86149,
    240786, 121590, 50572, 11800, 114747, 203902, 108498, 71955, 144981, 212382, 216682, 77348,
    227072, 113742, 2257, 28108, 216782, 210918, 175869, 144968, 69752, 88579, 168968, 10271,
    20037, 89117, 94996, 122608, 49998, 37072, 20666, 89233, 102693, 56788, 28186, 119165, 114252,
    154618, 87698, 34501, 177038, 108316, 120020, 11152, 88204, 69876, 100143, 37209, 261071,
    125999, 149633, 66734, 72476, 172142, 170000, 136552, 149693, 170033, 126902, 114653, 270096,
    161873, 211923, 70026, 12550, 66006, 140041, 86483, 235557, 80198, 184573, 155406, 42925,
    76618, 164642, 50885, 93229, 242425, 232977, 75404, 58576, 238620, 48438, 25147, 1743, 238627,
    24772, 26652, 49938, 172873, 150435, 126894, 113257, 233631, 11062, 222463, 206996, 220319,
    89628, 211487, 170057, 71284, 58371, 187648, 229249, 98831, 197710, 198340, 13159, 259868,
    240866, 114920, 201108, 240905, 277673, 77824, 99295, 262534, 90504, 170217, 115089, 270985,
    145967, 262781, 129610, 260171, 182650, 13347, 86653, 93320, 220074, 254808, 260206, 134078,
    201304, 168664, 266744, 115398, 218951, 123137, 157525, 177904, 137322, 276485, 219664,
    254954, 59557, 14020, 14037, 261299, 84223, 261317, 281407, 170668, 217104, 38600, 206124,
    123448, 70248, 59944, 142261, 293738, 250483, 123517, 91268, 14330, 5146, 29020, 201843,
    123569, 137717, 14375, 14410, 67621, 73058, 146648, 234139, 227367, 74589, 123708, 266658,
    127828, 191499, 243523, 239040, 130222, 267859, 51153, 262970, 185388, 146769, 224185, 60488,
    281742, 226833, 115865, 115893, 81617, 199678, 146921, 115926, 158583, 156050, 153328, 208360,
    245157, 191708, 76689, 174048, 143375, 130786, 156064, 280383, 39631, 6128, 143421, 6154,
    282311, 227724, 267652, 283159, 193811, 218741, 242593, 104026, 260760]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [128354, 155183, 215597, 124447, 162601, 258145, 259831, 283824, 153619, 191874, 215014, 196696,
    234488, 73327, 182041, 168213, 225468, 45125, 249582, 238324, 61786, 82390, 124569, 273843,
    237698, 247030, 275812, 224820, 138396, 6802, 29254, 108426, 247191, 275343, 40068, 107372,
    70408, 269302, 236440, 179146, 278501, 68142, 278521, 186487, 168780, 270152, 224893, 62194,
    293322, 291637, 40198, 217788, 196962, 236529, 33448, 264351, 263961, 249743, 249757, 32464,
    233448, 68315, 175853, 46358, 280562, 273023, 40471, 226611, 285937, 192188, 134331, 82970,
    125085, 126824, 138990, 125100, 259470, 62786, 293903, 275902, 217935, 29486, 230705, 276229,
    285625, 17286, 167716, 154205, 125417, 42763, 117846, 226449, 68510, 279343, 228384, 91974,
    286726, 258178, 95776, 179729, 288490, 17727, 17729, 270619, 63385, 156331, 279755, 266633,
    76445, 291601, 258572, 76104, 291671, 239674, 245975, 149023, 18093, 23788, 29583, 53578,
    244351, 41071, 264522, 231432, 143995, 141794]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [32756, 47231, 193363, 35859, 78324, 68785, 31141, 42346, 47278, 181055, 42365, 64130, 68828,
    118283, 43540, 183185, 41292, 18573, 18704, 64104, 188218, 96069, 206306, 24366, 85130,
    214242, 113505, 125766, 154546, 181509, 188557, 7491, 47447, 132782, 232907, 24115, 18825,
    24297, 258969, 225957, 190420, 27276, 48072, 111221, 33926, 35935, 203648, 29730, 69618,
    54375, 126865, 31478, 48126, 54702, 45683, 188240, 142355, 75079, 70899, 25012, 24222, 109858,
    78922, 24581, 36975, 201086, 181283, 33992, 171446, 190247, 183757, 48282, 1333, 45461, 21218,
    8231, 88093, 2003, 215481, 181649, 28122, 49060, 20586, 49983, 55784, 238559, 56317, 79536,
    83902, 11552, 210029, 31777, 238662, 142759, 94980, 43846, 69573, 54388, 34121, 65420, 54354,
    48198, 47932, 100944, 54575, 69294, 72086, 74695, 31172, 150740, 190258, 194385, 106357,
    27391, 88936, 55392, 206528, 211353, 79632, 161759, 34277, 34299, 44152, 189951, 239822,
    56143, 49927, 30335, 37663, 46045, 144330, 74479, 161367, 219046, 49332, 79848, 254589,
    112961, 102057, 198890, 176187, 66633, 30879, 89958, 2564, 96390, 66764, 190825, 184447,
    156861, 10500, 20997, 90290, 12637, 10518, 79561, 151835, 36828, 21107, 10575, 140907, 193732,
    3909, 256425, 190970, 181786, 216957, 173215, 70201, 171579, 14080, 97671, 223953, 291919,
    288388, 59778, 199111, 51949, 202320, 259945, 256757, 104154, 226406, 144772, 45248, 121791,
    211169, 213683, 112722, 241820, 247320, 156179, 228178, 225036, 156235, 62497, 141602, 183728,
    278647, 143982, 105709, 183327, 254759, 159804, 144070, 253763]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [23884, 43511, 23935, 111616, 23977, 7322, 7284, 132552, 69043, 43190, 33973, 42821, 128602,
    134972, 47243, 189637, 7516, 24159, 30295, 211891, 77161, 134221, 246001, 240095, 78749,
    100792, 113491, 8220, 140104, 55045, 45829, 101020, 55750, 184600, 257202, 182617, 195060,
    271925, 62266, 127438, 287707]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [23884, 23935, 27158, 7284, 132552, 33973, 159824, 7630, 33963, 189637, 42821, 128602, 100417,
    134221, 246001, 47243, 7517, 211891, 100792, 45906, 24159, 100937, 46838, 168947, 55045,
    20380, 45829, 20120, 114262, 57857, 4005, 95344, 184600, 195060, 271925, 16681, 62266, 287707]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [23884, 43511, 188524, 27158, 18337, 7284, 111616, 23977, 7322, 159824, 43190, 128602, 189637,
    134972, 47243, 68776, 7516, 24159, 211891, 88867, 77161, 54511, 140222, 19673, 100792, 66409,
    65250, 233633, 97037, 136261, 95344, 131758, 191843, 104130, 271925, 127438, 287711]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [188524, 111616, 7322, 27158, 132552, 210818, 139713, 159824, 7630, 18337, 43190, 63977, 88867,
    100792, 12839, 85566, 132956, 135231, 1224, 94859, 166022, 43060, 135384, 101189, 88142,
    66409, 65250, 229861, 220543, 25561, 199600, 136261, 95344, 4268, 131758, 129666, 291450,
    288381, 130854, 104130, 210481, 287707]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32756, 27158, 193363, 78324, 210818, 132552, 42350, 42355, 68828, 159824, 134864, 41292, 74071,
    7630, 64104, 88705, 63977, 176235, 206306, 53814, 112810, 18883, 24204, 18708, 7491, 176553,
    33957, 225957, 54242, 27572, 24115, 154546, 111931, 111221, 181509, 198981, 42821, 85630,
    43873, 48198, 132956, 48126, 45683, 69294, 180418, 150740, 54375, 126865, 8742, 100937, 43060,
    69618, 78922, 100944, 31168, 24318, 188240, 8280, 77088, 135229, 107738, 1378, 215481, 25135,
    37600, 55784, 136609, 43842, 1974, 21210, 26455, 109858, 171446, 24392, 8231, 2003, 75295,
    151058, 211353, 79632, 44152, 88142, 114193, 30335, 87631, 37663, 83997, 87220, 46058, 106761,
    149564, 135938, 246536, 122121, 20719, 156949, 190825, 72482, 133265, 93095, 99140, 110124,
    79550, 201086, 122385, 183435, 247726, 210029, 229763, 207042, 95352, 244775, 65365, 142759,
    37957, 3909, 65420, 54702, 54825, 54409, 54575, 135384, 2069, 206497, 122203, 2998, 184017,
    161759, 20380, 135507, 66409, 56143, 56152, 49927, 204694, 37011, 135861, 140222, 35557,
    49983, 151967, 189239, 49332, 79848, 225588, 254589, 11009, 211439, 129024, 50702, 30879,
    89958, 190802, 93004, 102831, 152089, 4005, 57977, 89355, 3607, 159991, 183048, 75368, 177188,
    160003, 177315, 89662, 156861, 145458, 167968, 141991, 12637, 197685, 44748, 22076, 142719,
    86565, 36828, 131758, 93866, 114126, 50909, 140905, 136750, 145240, 37593, 12839, 2980, 93248,
    252862, 90587, 184763, 241062, 166165, 254822, 195982, 157304, 281487, 132156, 97671, 223953,
    146441, 91175, 272758, 232786, 202320, 116565, 256757, 147432, 52143, 225713, 162644, 132524,
    144772, 82715, 45248, 213683, 285254, 247320, 23412, 228200, 205893, 17252, 168167, 263709,
    84954, 93566, 165887, 253619, 119035, 163388, 76989, 227009, 99678, 40861, 269753, 143956]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [35859, 52, 47278, 23935, 68785, 31141, 24366, 64130, 128602, 27287, 118283, 180285, 18584,
    78709, 24159, 29731, 24297, 113505, 132782, 125766, 96069, 47447, 85130, 75079, 64713, 183185,
    134221, 246001, 49060, 161975, 33973, 188218, 203648, 181283, 28049, 47932, 190258, 27391,
    31478, 88936, 76535, 56317, 114100, 149544, 42837, 8121, 190247, 26479, 46838, 32802, 188639,
    49246, 20120, 114262, 238559, 95028, 173181, 108694, 102455, 114504, 184447, 20997, 90290,
    161940, 256425, 190970, 181786, 195060, 115334, 38267, 14119, 51949, 130856, 160577, 104154,
    147867, 271925, 249993, 62266, 287105, 262669]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [35859, 52, 31141, 24366, 111616, 180209, 139713, 126, 128602, 27287, 200066, 78709, 46542, 218,
    180285, 24376, 19053, 18584, 181394, 29731, 119845, 54133, 70816, 64713, 214242, 63935,
    154518, 19659, 168525, 33973, 68917, 49060, 161975, 30277, 27225, 190247, 251090, 134221,
    188586, 176355, 246001, 132782, 131543, 205346, 223440, 3253, 2409, 183373, 72050, 56317,
    94375, 114100, 183185, 215466, 29940, 28049, 76819, 26479, 89019, 134794, 135375, 77169,
    57679, 88534, 200606, 20120, 149602, 127601, 266152, 149544, 90290, 84107, 209982, 67161,
    166593, 95475, 291450, 38702, 51949, 104573, 271925, 276917, 225888, 239643, 181160]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [47231, 18337, 31141, 47278, 111616, 64130, 68785, 139713, 24366, 53902, 181394, 29730, 188557,
    100493, 232907, 181283, 132782, 125766, 47447, 113505, 75079, 31478, 183185, 78842, 131543,
    257356, 203648, 96069, 70899, 1138, 94859, 47932, 183757, 74695, 88093, 223095, 57679, 3253,
    240730, 56317, 30277, 43706, 1063, 28049, 190247, 48282, 43945, 106357, 166022, 33926, 88936,
    34277, 28122, 49060, 189951, 88534, 106438, 246451, 198890, 95127, 66764, 20999, 229861,
    11552, 90290, 84107, 37572, 190970, 181786, 166593, 184795, 59778, 130854, 239227, 233113,
    271921, 249993, 211169, 148523, 287707, 253763]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [32784, 18337, 47278, 111616, 139713, 180209, 27287, 53902, 68815, 33973, 88759, 181394, 29731,
    96069, 188557, 63935, 113505, 98683, 100495, 190403, 1138, 119845, 139904, 54169, 29958,
    183185, 232907, 77454, 47932, 134221, 176355, 131543, 257356, 226634, 31478, 49190, 30277,
    27225, 35437, 183757, 74695, 35580, 251090, 43713, 78842, 57679, 161975, 3253, 56317, 1063,
    8121, 106357, 19083, 215734, 31375, 168525, 135375, 77169, 205346, 211580, 197495, 25198,
    88534, 65702, 149602, 12176, 152068, 266152, 114100, 223475, 114504, 20986, 20999, 211945,
    87731, 166593, 204765, 97302, 220612, 160406, 146112, 210104, 93453, 38702, 233113, 271925,
    100083, 159596, 287707]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [47231, 27158, 68785, 78324, 193363, 31141, 210818, 18337, 188524, 7322, 47278, 42365, 111616,
    42350, 68776, 181394, 183185, 30277, 188557, 64130, 43706, 203648, 53851, 96069, 29730, 18503,
    159824, 188218, 119117, 100493, 43540, 27276, 64071, 18573, 232907, 43190, 87379, 24366, 7542,
    31380, 47481, 18704, 100792, 111221, 190420, 128709, 70879, 273419, 85566, 18825, 119926,
    113505, 85630, 71495, 125766, 183757, 74695, 132782, 181283, 88867, 94859, 54375, 203704,
    34086, 88059, 8798, 257356, 48126, 78922, 108246, 47932, 43945, 211367, 215734, 166022,
    181509, 69573, 100865, 19673, 54702, 1224, 1288, 100944, 72086, 190247, 31172, 19152, 106357,
    26477, 223095, 31478, 33926, 211353, 134517, 200925, 34299, 37011, 20586, 212340, 198890,
    107877, 233633, 75211, 49549, 57977, 79536, 183435, 229861, 11552, 210029, 83934, 136261,
    95344, 244775, 10575, 12839, 48189, 109858, 171446, 8121, 200285, 69294, 48282, 194385, 96213,
    176695, 48893, 206850, 31243, 11889, 55952, 240748, 190886, 101197, 214334, 189951, 30335,
    37663, 65250, 112931, 205398, 119287, 21558, 79928, 232538, 197639, 89355, 3382, 145387,
    156861, 20999, 220543, 25561, 199600, 10518, 111296, 4268, 84864, 131758, 140905, 282995,
    292974, 129666, 152557, 97671, 223953, 291450, 288388, 240624, 146414, 59778, 97716, 14509,
    112430, 196443, 217310, 214619, 103927, 107294, 264400, 130854, 256757, 191843, 104154,
    260490, 271921, 68250, 224943, 121791, 211169, 112722, 225036, 210481, 215448, 275932, 148554,
    53202, 83454, 225291, 287707, 270645, 209703, 105709, 159788, 254759]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [32756, 43511, 107769, 64104, 226949, 47243, 7491, 77161, 134972, 68828, 389, 132956, 211891,
    33992, 225957, 181649, 97037, 41292, 258969, 8318, 2003, 101235, 79848, 127117, 201086, 90290,
    12637, 190970, 181786, 288381, 202320, 127438, 263817, 213683, 84493]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [32756, 64104, 139713, 7491, 63977, 77161, 48198, 75079, 68828, 41292, 132956, 107697, 225957,
    8280, 135231, 54409, 150740, 2003, 88142, 3253, 88534, 79848, 30879, 201086, 12637, 31781,
    190970, 181786, 184795, 171579, 288381, 202320, 247320, 275000]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [43511, 70600, 7410, 107769, 205926, 181428, 43557, 53802, 27325, 226949, 7856, 139713, 94687,
    78955, 70637, 389, 30295, 112878, 101235, 79848, 69043, 41292, 54409, 8731, 54511, 154562,
    47793, 2003, 204418, 3095, 101340, 49043, 135861, 277758, 127117, 31781, 58536, 118486,
    190970, 288381, 81543]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [70600, 7410, 181428, 43557, 27325, 139713, 7856, 70637, 88728, 63977, 48198, 94687, 175873,
    35437, 30295, 132956, 107697, 118350, 113202, 101235, 58536, 118486, 69043, 41292, 135231,
    54409, 8731, 19083, 204418, 3095, 101340, 169622, 88142, 135861, 277758, 112044, 231508,
    135584, 29926, 190868, 184763, 207260, 271999, 288381, 219125, 246204, 193122]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [32756, 32784, 27158, 18337, 210818, 42350, 47278, 111616, 68828, 18503, 183185, 159824, 96069,
    139713, 53902, 33973, 181394, 18573, 43706, 30277, 188557, 88759, 29730, 74071, 27325, 63935,
    190403, 100495, 27227, 18708, 35437, 18883, 232907, 63977, 225957, 176553, 242706, 226721,
    31432, 251090, 93780, 54275, 131543, 29958, 106164, 48112, 78842, 111221, 54169, 176355,
    231448, 98683, 42821, 77454, 1974, 183757, 74695, 7924, 118350, 70879, 21210, 8280, 31478,
    135231, 94859, 69294, 35580, 88093, 215734, 71610, 8090, 126865, 257356, 1063, 132956, 8867,
    77088, 176148, 47932, 76819, 48282, 26371, 166022, 64475, 226634, 57679, 49190, 34321, 209908,
    80407, 244775, 142759, 43846, 1138, 1288, 48198, 1117, 54409, 107697, 8121, 48348, 8794,
    79356, 176615, 122203, 37600, 135507, 197495, 189951, 239822, 3253, 56152, 204694, 87631,
    168630, 109944, 212340, 122121, 56317, 198890, 156949, 266152, 102831, 33072, 223475, 122385,
    229861, 10518, 95344, 111296, 100273, 131758, 37572, 190868, 12839, 26455, 33557, 106357,
    19083, 55083, 20339, 10650, 132624, 211580, 65528, 279525, 28122, 109642, 88142, 66409,
    136799, 30845, 30335, 135545, 256389, 135861, 87220, 142640, 140222, 88534, 204710, 119287,
    92854, 102037, 151999, 112961, 129026, 190774, 195527, 58615, 65909, 190802, 49549, 152089,
    66764, 89382, 71243, 180609, 11367, 66842, 114833, 24855, 37393, 93095, 219404, 114705, 89662,
    11486, 20999, 220543, 57433, 229763, 12637, 160085, 135584, 37531, 36828, 57522, 93866,
    140905, 49747, 282995, 166593, 184763, 13272, 280979, 207260, 266708, 184795, 44868, 152557,
    97302, 220612, 160406, 157304, 204870, 22464, 97671, 291919, 59778, 291509, 262924, 262940,
    256759, 147470, 239227, 226324, 193300, 162745, 128391, 234500, 178930, 233113, 271921, 82715,
    138696, 211169, 247320, 52813, 254151, 261791, 257340, 275932, 148523, 284930, 110812, 264382,
    23610, 159596, 209513, 287707, 171366]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [47231, 78324, 188524, 193363, 7322, 31141, 68785, 42355, 132552, 134864, 41292, 64130, 7630,
    24366, 206306, 71495, 125766, 24115, 54375, 113505, 55784, 7491, 181283, 78922, 150740, 85630,
    211353, 10228, 112931, 156861, 43190, 109858, 190247, 119926, 135270, 43945, 26477, 181509,
    33926, 79632, 37663, 37011, 240730, 79848, 220414, 3382, 79536, 11552, 210029, 25561, 197685,
    199600, 4268, 254822, 223953, 241248, 130854, 191843, 260490, 52143, 249993, 213683, 179279,
    225291]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [21, 78324, 132552, 24028, 42355, 134864, 41292, 7630, 112810, 64185, 125766, 27287, 113505,
    150740, 85630, 168525, 87731, 88705, 7491, 181283, 78922, 200207, 211526, 160623, 141872,
    211353, 10228, 112931, 156861, 180209, 65420, 43945, 31375, 43873, 25093, 205346, 25135,
    79632, 37011, 65702, 106761, 30475, 190825, 79550, 210029, 197685, 4268, 89762, 10593, 219873,
    170344, 123305, 223953, 59796, 38702, 178192, 52685, 23412, 202901, 221732, 76989]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [47231, 78324, 188524, 193363, 7322, 47407, 43540, 7410, 69043, 64130, 70600, 24366, 54375,
    200073, 181428, 47481, 18642, 85630, 43190, 125766, 88728, 19673, 181283, 88867, 37011,
    112931, 140664, 122131, 156861, 63937, 30344, 7542, 41613, 71812, 48140, 8405, 109862, 200207,
    19698, 119926, 43945, 26477, 76261, 113505, 141872, 183625, 79632, 65250, 66438, 106746,
    21558, 199554, 3382, 79536, 11552, 210029, 25561, 199600, 4268, 58536, 118486, 271999, 223953,
    240624, 146414, 59796, 97716, 130854, 249993, 23412, 202901, 221732, 225291]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [47231, 21, 188524, 7322, 24028, 132552, 7630, 70600, 69043, 180209, 88728, 43557, 125766,
    78866, 105946, 200073, 7491, 181428, 200207, 87741, 30344, 19673, 150740, 64585, 141872,
    112931, 140664, 58319, 63937, 53814, 41613, 8405, 27529, 119926, 113202, 142171, 10228, 66438,
    106746, 26665, 30475, 25484, 11552, 210033, 25582, 199600, 42928, 102951, 29926, 4268, 10593,
    240624, 59796, 97716, 207709, 202901, 221732, 240188]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [32756, 21, 111616, 42350, 32773, 134849, 68815, 63990, 18427, 180209, 141816, 33973, 105946,
    100521, 88705, 27225, 18708, 27334, 232907, 31165, 7630, 139763, 190403, 109450, 27287, 47433,
    63977, 27325, 150244, 189696, 64309, 54117, 8068, 113599, 245795, 151494, 176355, 218279,
    144883, 150377, 73607, 100553, 7904, 31603, 168525, 64434, 8702, 7835, 180510, 242714, 19009,
    47620, 111221, 43060, 27731, 70855, 54924, 30586, 31375, 118350, 255808, 8280, 88520, 72126,
    42821, 36202, 215466, 119845, 131543, 64663, 176553, 19629, 183943, 108264, 107738, 76819,
    194027, 34059, 107697, 106291, 106357, 45461, 77088, 84980, 176148, 150746, 34121, 106112,
    134230, 48198, 1378, 25081, 47912, 27690, 132956, 192642, 87188, 135282, 135203, 140060,
    85817, 100864, 26455, 109862, 64623, 75295, 267213, 269112, 194965, 94795, 176583, 176804,
    3253, 92672, 112232, 180576, 122121, 48189, 85958, 69232, 2069, 9332, 85847, 37600, 195496,
    184017, 111703, 101213, 279525, 135507, 3169, 132960, 119081, 223440, 77516, 66409, 239822,
    101263, 204694, 257110, 112223, 65702, 216573, 26789, 10876, 102006, 65420, 55083, 135384,
    72360, 25135, 211580, 176776, 189426, 256389, 10200, 49938, 1895, 127589, 28425, 35557,
    109944, 46058, 235582, 106761, 135938, 10889, 152089, 206888, 71247, 99071, 106907, 267284,
    136838, 161829, 145718, 149693, 20943, 43259, 93065, 37393, 177188, 160003, 142891, 235543,
    182305, 216723, 177315, 37469, 57332, 96616, 167968, 30654, 216607, 218931, 102564, 89750,
    233238, 122714, 3909, 67161, 180683, 222913, 75057, 20229, 206505, 10650, 161961, 88579,
    88534, 190774, 3297, 37695, 237095, 106863, 31662, 69876, 58615, 110968, 37209, 28223, 209848,
    152111, 72482, 145387, 177434, 57986, 37262, 206810, 267941, 136001, 58664, 45513, 44603,
    200847, 237984, 49725, 252199, 50862, 41510, 3607, 180609, 2704, 93095, 3732, 163945, 122368,
    89662, 189324, 233661, 44680, 72714, 122385, 220543, 211945, 199621, 95301, 10536, 199350,
    133792, 22141, 135584, 87731, 34398, 36828, 100273, 93866, 209982, 70958, 142759, 101898,
    149757, 37572, 21152, 136306, 114747, 41866, 10593, 58576, 2055, 184133, 200383, 76553,
    140218, 135905, 44469, 65909, 58031, 2721, 46115, 65953, 2798, 3767, 140759, 66006, 184352,
    210033, 44790, 259059, 283120, 219736, 162182, 13347, 243069, 157209, 184795, 166165, 286788,
    165590, 28973, 160142, 97351, 157304, 184840, 282815, 38323, 207289, 289670, 4609, 97395,
    142986, 195100, 276451, 234049, 150813, 220706, 197778, 219090, 285760, 256170, 164722, 97449,
    284444, 244151, 184961, 272090, 266785, 227327, 278967, 91045, 196176, 137322, 59543, 137347,
    95511, 201603, 123305, 91072, 157702, 91117, 196219, 81022, 38586, 265665, 277331, 84249,
    224014, 70250, 137494, 143164, 38702, 291515, 155373, 59946, 142257, 239933, 132201, 5146,
    84933, 100020, 60021, 261398, 71353, 265424, 248549, 15938, 283859, 196720, 39715, 249582,
    32268, 178930, 291550, 191968, 82409, 121337, 178979, 272249, 107322, 247077, 158713, 16108,
    234578, 229426, 190076, 186362, 217593, 162868, 133582, 186379, 259710, 116983, 16327, 252723,
    104573, 286246, 132526, 29254, 230443, 132915, 141460, 186459, 70408, 127677, 198003, 108003,
    236440, 138427, 278521, 202726, 138457, 283993, 138469, 217735, 68162, 231125, 16639, 253346,
    62204, 226406, 218760, 251711, 40228, 120381, 221614, 16799, 202852, 232632, 225002, 40313,
    264798, 194609, 291575, 156147, 52685, 7009, 16909, 232494, 247320, 153752]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [284824, 192205, 156269, 217935, 253475, 175632, 257340, 148523, 29505, 53193, 32586, 154195,
    248815, 264468, 290372, 213965, 159351, 17389, 192401, 141575, 105336, 281565, 174649, 53360,
    203252, 254359, 236709, 91868, 23454, 278576, 282722, 40641, 159448, 63255, 100083, 113296,
    239605, 17673, 159541, 287131, 111092, 209513, 17727, 258076, 156331, 139308, 17868, 209610,
    181021, 42259, 204192, 83498, 169188, 204222, 174825, 262021, 222354, 29583, 53570, 264958,
    286121, 98617, 183169, 105783, 141794]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [63792, 193363, 210818, 27170, 27158, 68828, 24028, 26166, 52, 18614, 78308, 134864, 160555,
    53913, 18456, 63935, 78757, 47341, 24063, 159824, 218, 7491, 53814, 139713, 176255, 112810,
    18923, 70816, 188267, 54133, 1138, 211193, 139904, 121892, 64847, 69029, 183961, 43136,
    188240, 27572, 54748, 180399, 29731, 183760, 242805, 119071, 21210, 36154, 198981, 120440,
    1974, 206398, 8120, 35580, 18674, 8742, 76585, 2409, 29940, 33557, 68959, 100937, 1333, 19725,
    24693, 20501, 188639, 10813, 72044, 165464, 220302, 12176, 89392, 219404, 180418, 199810,
    33296, 31491, 131842, 77169, 227063, 244556, 150418, 89152, 36925, 129110, 176998, 218359,
    48621, 87631, 37011, 87220, 142626, 168630, 253818, 37066, 56921, 152046, 30879, 34599,
    209908, 206996, 225404, 114100, 90109, 33072, 102401, 114645, 193718, 197685, 22085, 75404,
    135375, 132585, 25093, 113929, 128950, 79632, 56544, 144968, 11906, 31866, 156935, 212389,
    94804, 28165, 37986, 254780, 65884, 89958, 66701, 156949, 193675, 86335, 220319, 3672, 149544,
    89628, 161898, 69973, 114504, 209949, 20986, 145458, 152344, 247726, 229763, 80198, 12637,
    197710, 198340, 160085, 11623, 75278, 71089, 71305, 131740, 95352, 134596, 86565, 131758,
    65365, 3900, 142969, 177383, 25650, 129340, 13295, 168996, 266744, 218951, 95475, 283418,
    281473, 129828, 248193, 266829, 33393, 285805, 97671, 38600, 165665, 252973, 191884, 215014,
    45125, 186298, 138396, 104628, 40068, 269302, 104668, 224893, 82715, 196962, 225888, 193962,
    214735, 263227, 248760, 276229, 285625, 167716, 17305, 253585, 98117, 198404, 219655, 163388,
    98399, 198146, 288488, 118000, 187226, 99678, 29549, 269753, 291601, 258572, 254513, 139495,
    258434, 231432, 29584]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [132552, 42355, 180285, 74071, 139754, 203647, 64102, 31188, 78709, 30310, 24366, 7576, 106325,
    36330, 100571, 171446, 176280, 85630, 188586, 246001, 29647, 200066, 134774, 8231, 154518,
    27473, 109105, 139779, 176569, 19659, 49060, 69618, 176480, 36433, 33646, 134221, 18974,
    43873, 260956, 200604, 21493, 20120, 71259, 235557, 35982, 43842, 34428, 85922, 19698, 31168,
    26479, 7711, 113666, 169402, 64431, 73658, 77201, 44152, 111669, 69752, 37663, 101423, 10248,
    88415, 149447, 109722, 114377, 270096, 161873, 37486, 98831, 129284, 177247, 182650, 276485,
    128391, 217788, 205893, 168167, 188196]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [132552, 47250, 107637, 156, 180285, 64137, 139754, 78709, 41332, 30310, 203647, 88755, 176518,
    100495, 29647, 54068, 200066, 199830, 7364, 134774, 134221, 176305, 18974, 199275, 246001,
    64888, 176280, 33646, 154518, 27473, 64431, 220061, 113360, 20004, 76351, 55751, 195657,
    71259, 43706, 43842, 101069, 112139, 74892, 935, 19698, 31168, 26479, 76261, 169402, 19659,
    77201, 44152, 29861, 88415, 49294, 30028, 30475, 114377, 71221, 190798, 57928, 140736, 203867,
    209965, 166062, 114127, 177247, 189565, 242334, 242223, 122923, 115492, 100014, 61756, 178918,
    188441, 144704, 62320, 186733, 276771, 221732, 168167, 253602, 245678, 187151]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [132552, 42355, 74071, 139758, 53902, 126, 35935, 100495, 31188, 88759, 41332, 77040, 7588,
    100571, 41221, 7576, 182421, 47932, 92520, 85551, 106325, 8231, 19083, 113666, 134221, 211526,
    176569, 35982, 43706, 77454, 64888, 19698, 33646, 100995, 166022, 98703, 1514, 260956, 2111,
    197495, 181700, 21493, 197639, 223516, 266152, 74144, 1270, 34428, 78922, 176480, 31168, 7711,
    43713, 43873, 166366, 73658, 111278, 26525, 107839, 88415, 76351, 149447, 109722, 114377,
    13018, 34627, 170000, 270096, 161873, 120670, 11486, 98831, 129284, 164642, 114127, 177247,
    182650, 146112, 13493, 276485, 61756, 128391, 188441, 143631, 216060, 229487, 233113, 217788,
    255311, 221732, 98040, 117846, 270619]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [27187, 139754, 203647, 53902, 64185, 100495, 88759, 30310, 31188, 188542, 94600, 41332, 43123,
    47474, 19181, 228991, 176518, 55028, 35630, 47932, 94686, 54068, 78866, 182421, 257356,
    100571, 7588, 19083, 113666, 154518, 18974, 27473, 120424, 211526, 94996, 35982, 43706,
    134774, 77454, 26437, 92498, 55449, 181700, 76351, 55751, 56748, 197639, 152305, 223516,
    195657, 195746, 145496, 43846, 101069, 27529, 935, 19698, 26479, 7711, 106559, 199275, 1514,
    96135, 144405, 132624, 2111, 200604, 106746, 20650, 149447, 30475, 190798, 266152, 96562,
    223474, 120670, 119199, 25453, 111444, 129284, 114127, 232977, 189565, 182650, 99329, 13493,
    100014, 61756, 178918, 268389, 110485, 229487, 62320, 255311, 221732, 235044, 228514, 174840]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [210818, 27170, 24028, 107637, 27187, 52, 18614, 47385, 134872, 156, 203647, 18456, 30310,
    41332, 43123, 53814, 218, 24527, 30344, 139754, 7364, 7482, 41239, 68892, 278, 180235, 100495,
    193379, 112810, 188542, 100449, 29647, 88755, 18480, 64071, 47474, 182427, 54068, 183961,
    220255, 128001, 18923, 140012, 149209, 134774, 18674, 19388, 131408, 222105, 176386, 113691,
    27714, 188267, 24480, 206398, 68959, 70816, 18974, 24252, 78866, 93795, 35630, 154518, 27473,
    199275, 139904, 228991, 198981, 43091, 69029, 8120, 935, 92498, 120424, 85715, 85665, 176518,
    43706, 131788, 106313, 1224, 19181, 222400, 8511, 43846, 64888, 8742, 79147, 19698, 32918,
    48356, 211386, 180399, 31866, 20030, 71652, 101069, 26360, 33296, 106545, 74972, 33234, 79570,
    135473, 121994, 48679, 197468, 55751, 56748, 20650, 152414, 282271, 195657, 149544, 219404,
    69201, 180418, 199810, 88857, 211367, 26479, 161377, 132585, 109914, 200005, 21387, 30845,
    142626, 212404, 253818, 76351, 183015, 44243, 49294, 212233, 3970, 193650, 12176, 190798,
    233341, 87202, 162076, 95191, 175011, 157058, 211047, 89628, 71259, 12522, 25453, 175913,
    131740, 95352, 145529, 145552, 189565, 41387, 27529, 29940, 112139, 33557, 20269, 955, 55045,
    77169, 192753, 25093, 111991, 113360, 215639, 128817, 111278, 140641, 83844, 212389, 96231,
    88390, 28165, 161464, 122107, 254780, 86245, 212623, 37720, 87498, 30475, 12965, 71221, 66701,
    57928, 156949, 28628, 34615, 131996, 177046, 193675, 89392, 173500, 101721, 108658, 25363,
    281668, 173507, 114100, 72239, 46133, 126902, 189296, 223474, 229838, 193716, 120670, 66881,
    161898, 195765, 20986, 152344, 197685, 166062, 73831, 98838, 203886, 160085, 22162, 220436,
    11651, 80594, 114127, 136750, 215561, 260171, 242334, 154928, 122923, 177604, 242881, 289932,
    268704, 267228, 59420, 47126, 266829, 115492, 100014, 33393, 97604, 269421, 81116, 165665,
    252973, 134108, 164669, 170709, 168688, 242941, 202508, 286635, 61756, 178918, 291388, 196778,
    249630, 116971, 6679, 52554, 126594, 205045, 217676, 144704, 147892, 215926, 259377, 117159,
    224906, 288463, 282099, 288316, 62320, 16819, 117386, 193962, 221732, 276229, 17305, 163240,
    172455, 218012, 279316, 17547, 205159, 281569, 163388, 245678, 187151, 105516, 198146, 288488,
    286355, 228466, 225249, 291618, 228514, 139495, 291318]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [63792, 26157, 47250, 193363, 31133, 68828, 154496, 24059, 159824, 139713, 64119, 63935, 78709,
    7491, 211193, 180285, 96011, 176305, 63873, 47341, 160547, 43136, 42376, 100937, 24431, 64847,
    19659, 176255, 74892, 131427, 244727, 29861, 209908, 49532, 25502, 22085, 78757, 77454, 25044,
    29759, 19725, 33646, 76585, 36154, 169402, 94778, 150418, 255753, 10662, 183983, 176998,
    48621, 2409, 87631, 19817, 168630, 266379, 44222, 98991, 33072, 203867, 25534, 226654, 71305,
    20219, 177247, 3941, 129340, 242223, 129828, 264687, 186298, 143653, 202757, 117207, 276771,
    168167, 209305, 258572, 139652]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [43, 26157, 193363, 47250, 266, 43643, 23866, 7356, 160547, 154496, 24059, 139957, 42376, 19848,
    74657, 78709, 7457, 31133, 64119, 19659, 64561, 257356, 176255, 74892, 169402, 64649, 85551,
    78824, 1130, 77454, 1090, 176487, 1235, 72087, 29759, 19725, 200459, 94778, 176659, 10662,
    112188, 79430, 112914, 56685, 190576, 2409, 182320, 44222, 160658, 49505, 80473, 122156,
    121009, 86427, 21840, 144541, 37545, 20219, 177247, 152498, 290825, 232268, 45168, 265150]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [63792, 31133, 27158, 43635, 68828, 24059, 53902, 160547, 64185, 53913, 154496, 18700, 159824,
    139713, 63935, 7491, 712, 94600, 94686, 63873, 47341, 29759, 19083, 43136, 24431, 64847,
    257356, 7588, 78757, 76585, 131509, 36154, 27572, 244748, 87631, 194921, 106746, 33072,
    195746, 22085, 142969, 77454, 26437, 25032, 24224, 19725, 24693, 37627, 176998, 48621, 112914,
    2409, 165464, 145803, 247523, 90109, 90197, 69973, 226654, 71305, 35723, 131758, 129340,
    13493, 285817, 264687, 23245, 202757, 208903, 258572, 255657, 139652]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [63792, 26157, 47250, 23866, 31133, 27158, 43643, 53902, 7356, 74657, 63935, 63873, 154496,
    8642, 64185, 96011, 18700, 29759, 24431, 257356, 41613, 131509, 36154, 46524, 244748, 182320,
    194921, 25502, 144541, 77454, 26437, 1372, 24224, 176487, 54409, 72087, 64649, 200459, 10662,
    176998, 112914, 87631, 106746, 160658, 20624, 108340, 142685, 33072, 90197, 69973, 76892,
    35723, 37545, 177247, 150277, 201677, 285817, 81297, 60095, 264687, 280391, 202757, 208903,
    256047, 71437, 84605, 41101, 139652]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [63792, 210818, 27158, 18337, 24028, 68828, 26166, 142121, 188209, 41332, 74071, 31188, 43123,
    100495, 18456, 160555, 63873, 35982, 53902, 63935, 7588, 53814, 43557, 47341, 53913, 78757,
    64185, 88728, 159824, 24059, 43190, 88759, 26195, 139758, 139713, 100571, 35437, 43706, 43136,
    176373, 78866, 712, 1138, 1974, 47932, 88346, 41221, 113202, 242805, 98703, 64847, 257356,
    182421, 1224, 19698, 106559, 131509, 8090, 120440, 160623, 1117, 54409, 19083, 113666, 70694,
    166022, 211526, 222021, 109642, 1270, 77454, 26437, 44107, 55003, 7711, 35580, 89152, 144405,
    2091, 205346, 160031, 2111, 24693, 88142, 197495, 181700, 10813, 142626, 94996, 106746, 24855,
    219404, 41613, 101069, 25032, 76585, 135168, 1514, 96135, 131842, 244556, 180530, 32984,
    260956, 206042, 9371, 57679, 77503, 48621, 149392, 26525, 25198, 253818, 20650, 189497, 56921,
    30475, 152305, 223516, 209908, 266152, 93004, 34627, 90109, 33072, 20953, 102401, 195746,
    70026, 165540, 96961, 175913, 197685, 95352, 102951, 75404, 64888, 27529, 33557, 180351,
    211367, 19725, 76261, 141872, 25093, 150418, 132624, 199987, 2998, 176998, 87631, 165377,
    87220, 31866, 20030, 168630, 76351, 12198, 66701, 145803, 190802, 66764, 89392, 50388, 247523,
    96562, 110097, 89589, 106285, 114653, 161873, 120670, 119199, 136630, 11486, 57437, 229249,
    229763, 80198, 57450, 197710, 160085, 129284, 57522, 131758, 114127, 89762, 140905, 11800,
    231612, 13295, 168996, 219873, 182650, 13375, 31274, 266744, 13493, 283418, 262158, 204870,
    33393, 207529, 97671, 152635, 201677, 291919, 59796, 157731, 165665, 242533, 262924, 185279,
    214531, 191874, 215014, 61756, 128391, 45125, 127653, 82390, 237698, 268389, 143631, 104628,
    104668, 216060, 183118, 229487, 202757, 233113, 270152, 271921, 217788, 82715, 264247, 256047,
    52784, 255311, 221732, 276229, 285625, 253585, 198404, 32683, 179731, 255719, 159596, 118000,
    73509, 149056]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [32784, 132552, 64153, 18614, 70662, 77040, 218, 18503, 210519, 85551, 41292, 96069, 139904,
    27572, 119071, 446, 120424, 19181, 70879, 78308, 112810, 92520, 226634, 43873, 73658, 8867,
    70791, 8121, 8742, 180418, 33644, 88093, 26371, 211353, 21493, 30879, 58319, 34428, 26731,
    48291, 79356, 77169, 30845, 37011, 183996, 49998, 220302, 80382, 156949, 89382, 220319, 66842,
    270096, 223475, 80184, 98831, 198340, 22085, 136750, 280979, 220074, 97302, 160406, 22464,
    38600, 262940, 188441, 196962, 236633, 225289, 287707, 231432]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [18614, 31133, 27170, 18503, 18639, 218, 188542, 139904, 228991, 112810, 8120, 198981, 180399,
    78308, 30344, 8742, 29759, 94686, 120424, 19181, 183961, 7491, 99739, 176280, 92521, 226634,
    94600, 21210, 24224, 180418, 128001, 199275, 211353, 55784, 44243, 30879, 195657, 22085,
    136750, 34428, 18974, 54068, 188639, 30845, 83844, 204710, 190798, 131996, 86335, 220319,
    114100, 3672, 223474, 20986, 247726, 11651, 129694, 166722, 100014, 38600, 172801, 238351,
    110485, 98089, 219655, 99678]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [63846, 32784, 31133, 70600, 64153, 18639, 18503, 200073, 96069, 8147, 69043, 31432, 54624,
    7491, 181428, 74686, 78308, 30344, 48348, 33644, 120424, 19181, 54275, 209834, 24487, 210527,
    54145, 70879, 70791, 919, 200207, 446, 226638, 140664, 80407, 229861, 10514, 69573, 34428,
    26731, 8121, 48291, 88093, 199009, 9421, 65528, 128128, 30845, 30335, 83844, 204710, 183996,
    49998, 12177, 156949, 49549, 89382, 42615, 20999, 80184, 66025, 98831, 198340, 220074, 170344,
    173557, 97302, 94546, 61786, 17643, 229223, 240188]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat := [7265]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [180197, 27158, 27170, 24028, 87332, 31133, 35935, 146, 18456, 63873, 18639, 43557, 53902, 7364,
    139758, 218, 53913, 47385, 53814, 41332, 188542, 18700, 43123, 142121, 31188, 43190, 43635,
    94600, 30344, 63935, 7482, 64071, 64185, 139713, 100495, 88759, 154496, 73578, 7588, 7517,
    26195, 7820, 128001, 183961, 43706, 121868, 54068, 100571, 47932, 29759, 24252, 712, 257356,
    193379, 99739, 190240, 222105, 150350, 55028, 45628, 182421, 94686, 71667, 8090, 19181, 78866,
    795, 31433, 1138, 1224, 68959, 200277, 19698, 176280, 18974, 199275, 211567, 74875, 222400,
    45527, 64847, 77454, 1372, 8120, 19083, 120424, 211386, 92521, 211526, 180399, 35630, 26231,
    101069, 935, 26360, 131509, 70694, 198981, 8511, 132585, 54409, 1235, 113199, 35580, 76585,
    25093, 37627, 88142, 181700, 31866, 89100, 253818, 56748, 20650, 152414, 24855, 195657,
    219404, 145552, 41613, 28042, 26437, 24224, 176487, 55003, 199810, 92498, 33296, 211367,
    48356, 24693, 65145, 113933, 77495, 21387, 109642, 244748, 121994, 48679, 20030, 204710,
    76351, 106746, 165453, 55784, 44243, 12177, 190798, 266152, 233341, 33072, 161867, 195746,
    25502, 33714, 175913, 140838, 226654, 227157, 235626, 95352, 164642, 57522, 43846, 27529,
    33557, 54495, 31491, 64533, 150418, 199987, 2111, 55449, 168564, 238196, 200005, 176998,
    189444, 112914, 184075, 30845, 199045, 87631, 140641, 151796, 83844, 88390, 194921, 21504,
    55338, 122107, 274627, 12198, 66701, 154658, 28628, 145803, 96364, 131996, 86335, 220319,
    89392, 177094, 182572, 277151, 49627, 102298, 122296, 86395, 136033, 229523, 86427, 282271,
    281668, 72239, 108340, 142685, 96562, 3672, 20953, 106285, 189296, 161873, 223474, 90197,
    72691, 120670, 119199, 161898, 69973, 195765, 209949, 20986, 25453, 57437, 229249, 94955,
    197710, 145496, 160085, 152133, 180669, 11651, 50489, 240828, 131758, 89762, 211640, 35740,
    182650, 242334, 287282, 223826, 93338, 166722, 13493, 288566, 268704, 201390, 271023, 160144,
    235847, 201408, 73865, 59420, 150277, 100014, 33393, 97671, 282137, 157731, 285817, 165665,
    164669, 168688, 172801, 130891, 61756, 264687, 281226, 239256, 238351, 164072, 45168, 52554,
    23245, 104668, 259793, 202757, 224906, 208903, 82715, 258363, 282099, 256047, 186597, 117386,
    266031, 17305, 253585, 98089, 281569, 245678, 105499, 288490, 228464, 255420, 291318, 159701,
    41145, 139652, 174840]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [63792, 210818, 68828, 27187, 24059, 18736, 18614, 112810, 18674, 70816, 228991, 93795, 159824,
    78757, 47474, 43136, 18923, 139904, 85665, 2091, 134774, 180418, 79147, 79570, 89152, 144405,
    182526, 142626, 114226, 94996, 152305, 193650, 136750, 142969, 231612, 1974, 25032, 180351,
    19725, 64510, 96135, 131842, 2998, 48621, 26525, 42893, 200604, 212233, 93004, 183031, 114100,
    110097, 89628, 247726, 111444, 145529, 242881, 266829, 242533, 178178, 158969, 163388, 108971,
    258572, 41101, 73509]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [63792, 26157, 23866, 210818, 134872, 27187, 53779, 35419, 18736, 18614, 112810, 96011, 113691,
    189831, 258969, 154518, 24480, 128603, 47474, 43136, 70816, 85665, 93795, 64649, 46524, 18674,
    131577, 180418, 33644, 24431, 228991, 64510, 89152, 182526, 37183, 193650, 89609, 22208,
    136750, 134774, 176209, 1974, 135300, 200459, 79570, 176659, 20532, 42893, 92694, 160658,
    28165, 49294, 212233, 93005, 114100, 244766, 46133, 99766, 89628, 76892, 144541, 142969, 4453,
    266829, 269421, 178918, 288463, 158969, 280787, 192136, 279727, 225249, 275488, 41101, 70591]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat := [7265]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [7265]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,7,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,5,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,7,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,5,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,3,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,3,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,1,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,3,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,1,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,1,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,7,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,5,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,7,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,5,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,3,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,3,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,1,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,3,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,1,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,1,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,-1,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,-3,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,-1,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,-3,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,-1,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,-5,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (5,2,5) (7,-7,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,-5,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (5,2,5) (5,-7,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,-3,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,-1,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,-3,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,-1,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,-3,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,-1,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,-5,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (5,2,5) (3,-7,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,-5,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,-7,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,-3,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (5,2,5) (1,-1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,7,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,5,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,7,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,5,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,3,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,3,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,1,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,3,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,1,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,1,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (5,2,5) (-5,7,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (5,2,5) (-5,5,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (5,2,5) (-7,7,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (5,2,5) (-7,5,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,3,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (5,2,5) (-5,3,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (5,2,5) (-5,1,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (5,2,5) (-7,3,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (5,2,5) (-7,1,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,1,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,-1,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,-3,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,-1,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,-3,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,-1,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,-5,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,-7,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,-5,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,-7,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,-3,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (5,2,5) (-5,-1,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (5,2,5) (-5,-3,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (5,2,5) (-7,-1,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (5,2,5) (-7,-3,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,-1,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (5,2,5) (-5,-5,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (5,2,5) (-5,-7,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (5,2,5) (-7,-5,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (5,2,5) (-7,-7,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (5,2,5) (-3,-3,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,-1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (5,2,5) (0,0,-1) (1,1,0) R10.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (5,2,5) (0,0,-1) (1,1,0) R10.union 0 :=
  done0

end Sun273568.Quad.Geo5.R10.NegZ
