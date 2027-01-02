/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R10Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R10.NegZ
/-- Packed bitset 0 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask0 : Nat := sunMask% [
  "fa8a8ffccbaaf88a8effffffffdfdfffab8af88acaf99bbffffffff99bfbfc8a8efffffffeaaaffffffff8",
  "9f8af8ca9af9fb9bf88a9bdccedf7667f7f4f6d5ffffff5f57d5ff47d554f6d5g12/755ff5fcfeddffffff",
  "7466f5fffffff44ed7f447d5d546fdffe6f7ff8e8f1f03a0ff2285ffffff7f7ff7ff22a21f0a88df13b1ff",
  "ffff3f13f1ff939fffffff1f0280ffffffff0a803fe290ff128fffca99f88a8ff403a1f54286ffffffffd7",
  "d7ff0280f00280f113f1fffffff113f9f0fa80fffffff59391fffffff02a80f153b1f0f688f4e6f59ffa8f",
  "fffffff03284g14/33b1102a809133b1ffffff1f37f1f1b391ffffff142280fffffff02b80b8eaf89fa28a",
  "f0bad1g216/bafaafb223a3f222afffffffff77f7ff3bb3b333b3f777f7fffffff733f3f3bbb3ffffffb62",
  "aa2fffffff2faa2ffffffb222baf2a2b3g13/08a94ffffffdff7d5ffc280ffffff919bb1ffffff33b3f3g1",
  "2/148280fffffff88a8871d3f1f08288f08291ff8afff88ba8f88facffffffffdffdff8aa8f8caa8f99bb9",
  "fffffff99bf9f88aa8fffffffc8aa8fffffff8dabff8cab8f9dbfbf88af9g114/13f3a0fff3a6fffffffff",
  "7d5fff38011f3809ff3b1ffffff11f3f1f1f3a0ffffff15fb8ffffffff1fb8031f791d5f7ccfdfb99bafaa",
  "fbafbaafffaaeg15/baabbfbbfbbfbfffffffffbfbfbfafaaaffffffbefaaafffffffafaaaffffbabafaef",
  "fefeff98ff8f1003a0f003c4ffffff5f57d5ff03805cf7c4b333b3ffffff1117f1f08380ffffff140380ff",
  "fffffc0b8f3663b2bf2faaf0cbf1ffbaefff53f0ff9accffffffff5ff5ff12c0ffffffff13g10/9ff9ffd6",
  "c4ffffffff52c0ffffffff1af1ff72f2ff12c8ffb3f3dc8a9f5003b0f12294ffffff5f57d5ff0a905f02f0",
  "d313f1ffffffd117f1f88a98ffffff7622b6fffffff00ad07446d4d00298ff8391f8aaaf142faff1fbg16/",
  "2aaf9f2a8f9bbbfffffffff13ffff0aa9ffffffff42a8ffffffff12a8f74fedf902b8ff1bb9f9fcaaf9f1f",
  "bfff8284ffffffff5fd5ff0280df02e0bf13b1ffffffff1bf1ffffc4ffffffdf47d4ffffffff0a92bf4290",
  "9f8af8ff8391dccecf5f47edg12/5f57ddff46ccdccecffd57fdg24/dceeccfffffffefeee7c46dcffffff",
  "fce6ddb9db9f34f3aff2038fffffff7fdfdfff139f3f02ffb113bfffffff3193fff88a8fffffff35028fff",
  "fffff00a8f30429fb2028ff4f6dg109/988eaf3203a0f0029dffffff5f57d5ff06c0102280b333f3ffffff",
  "3113f1f08f80ffffff1c4280fffffff00a823042b09042c8f0869199db9f1003aaf0f286ffffff5f57ffff",
  "4ed41002809313bdg13/993d1ffffff160290fffffff40e803263b3b0028affffff988f8f9f33bffe22a6f",
  "fffffdf77d5fff6e4180280991bb1ffffff1bf3f1f88288ffffff1c868ffffffff88fa03af2f2980288f88",
  "291"]

/-- Packed bitset 1 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask1 : Nat := sunMask% [
  "fa8a8ffccbaaf88a8effffffffdfdfffab8af88acaf99bbffffffff99bfbfc8a8efffffffeaaaffffffff8",
  "9f8af8ca9af9fb9bf88a9bdccedf7667f7f4f6d5ffffff5f57d5ff47d554f6d5g12/755ff5fcfeddffffff",
  "7466f5fffffff44ed77447d5d546fdffe6f7ff8e8f1f03a0ff2285ffffff7f7ff7ff22a21f0a88df13b1ff",
  "ffff3f13f1ff939fffffff1f0280ffffffff0a803fe290ff128fffca99f88a8ff403a1f54286ffffffffd7",
  "d7ff0280f00280f113f1fffffff113f9f0fa80fffffff59391fffffff02a80f153b1f0f688f4e6f59ffa8f",
  "fffffff03284g14/33b1102a809133b1ffffff1f37f1f1b391ffffff142280fffffff02b80b8eaf89fa28a",
  "f0bad1g216/bafaafb223a3f222afffffffff77f7ff3bb3b333b3f777f7fffffff733f3f3bbb3ffffffb62",
  "aa2fffffff2faa2ffffffb222baf2a2b3g13/08a94ffffff5ff7d5ffc280ffffff919bb1ffffff33b3f3g1",
  "2/148280fffffff88a8871d3f1f08288f08291ff8afff88ba8f88facffffffffdffdff8aa8f8caa8f99bb9",
  "fffffff99bf9f88aa8fffffffc8aa8fffffff8dabff8cab8f9dbfbf88af9g114/13f3a0fff3a6fffffffff",
  "7d5fff38011f3809ff3b1ffffff11f3f1f1f3a0ffffff15fb8ffffffff1fb8031f791d5f7ccfdfb99bafaa",
  "fbafbaafffaaeg15/baabbfbbfbbfbfffffffffbfbfbfafaaaffffffbefaaafffffffafaaaffffbabafaef",
  "fefeff98ff8f1003a0f003c4ffffff5f57d5ff03805cf7c4b333b3ffffff1117f1f08380ffffff140380ff",
  "fffffc0b8f3663b2bf2faaf0cbf1ffbaefff53f0ff9accffffffff5ff5ff12c0ffffffff13g10/9ff9ffd6",
  "c4ffffffff52c0ffffffff1af1ff72f2ff12c8ffb3f3dc8a9f5003b0f12294ffffff5f57d5ff0a905f02f0",
  "d313f1ffffff5117f1f88a98ffffff7622b6fffffff00ad07446d4d00298ff8391f8aaaf142faff1fbg16/",
  "2aaf1f2a8f9bbbfffffffff13ffff0aa9ffffffff42a8ffffffff12a8f74fedf902b8ff1bb9f9fcaaf9f1f",
  "bfff8284ffffffff5fd5ff0280df02e0bf13b1ffffffff1bf1ffffc4ffffffdf47d4ffffffff0a92bf4290",
  "9f8af8ff8391dccecf5f47edg12/5f57ddff46ccdccecffd57fdg24/dceeccfffffffefeee7c46dcffffff",
  "fce6ddb9db9f34f3aff2038fffffff7fdfdfff139f3f02ffb113bfffffff3193fff88a8fffffff35028fff",
  "fffff00a8f30429fb2028ff4f6dg109/988eaf3203a0f0029dffffff5f57d5ff06c0102280b333f3ffffff",
  "3113f1f08f80ffffff1c4280fffffff00a823042b09042c8f0869199db9f1003aaf0f286ffffff5f57ffff",
  "4ed41002809313bdg13/993d1ffffff160290fffffff40e803263b3b0028affffff988f8f1f33bffe22a6f",
  "fffff5f77d5fff6e4180280991bb1ffffff1bf3f1f88288ffffff1c868ffffffff88fa03af2f2980288f88",
  "291"]

/-- Packed bitset 2 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask2 : Nat := sunMask% [
  "ffffffffefefffeg23/affag32/ag13/aeffeg23/7g17/7fffffffff7g35/7f7g142/bffbfffffeg30/af7",
  "g20/bbg19/3fffefffffffbfffbf7g329/bffbfffffeg25/bfbffbg19/bbfbbg10/effffffffbffbefffff",
  "ffbffbbfbbg88/bffbg14/7ffbg11/eefffffeg44/bfbeffffffffbfbg11/bg188/3g10/7g12/3g32/eg25",
  "/bg59/bbg18/6feg15/7g17/7g17/eg23/efefffeg131/7fffff7g11/7g34/bbfbfffffff7f3fbffffffff",
  "3bg10/bbfbfffbfbffbbg35/3g23/bg11/ag10/7eg21/bfffbg21/7g11/3ffag32/7g11/bfbeffffffffbf",
  "fbg14/efeg27/eg35/efeg11/eeg235/bffbg56/bffbbg10/bffffffffbffbg17/bfffffffffefeg15/7g1",
  "1/6ffaf7g30/afbg19/bbbfbbffffffbbg24/7fffffffff3f6fffff7g31/bffffffffbeffeg18/"]

/-- Packed bitset 3 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask3 : Nat := sunMask% [
  "g10/eg77/ag55/7g647/bffffbg19/bffbg20/bffbffffffffbffbbfbg89/bffbg29/eg54/eg22/bg188/3",
  "g10/7g12/3g118/bbg287/bffbfffffff7fffbffffffff3g20/bg86/7g63/eg46/beg28/eg65/eg11/eg23",
  "6/bffbg80/bg20/bg42/eg34/bg20/bffbbffffffbbg34/3g48/bfffeg18/"]

/-- Packed bitset 4 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask4 : Nat := sunMask% [
  "ffffffffefeg30/ag32/eg13/afffeg41/7fffffffff7g35/7f7g583/eg25/bffffbg22/bbg10/efffffff",
  "fbffbg14/bg122/eg53/bg23/bg199/7g12/3g410/bfffffff7fffbffffffffbg20/bg86/7g48/7g14/eg3",
  "2/7g13/beg28/eg65/eg11/eeg235/bffbg59/bbg19/bffbg17/bg77/bg67/bg39/bffffffffbg22/"]

/-- Packed bitset 5 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask5 : Nat := sunMask% [
  "g10/eg77/eg703/bffffbg43/bg11/bg95/bg17/7g305/3g118/bbg311/3g23/bg83/7g63/eg47/eg106/e",
  "g236/bg83/bg118/bbg10/bg35/3g48/bfffeg18/"]

/-- Packed bitset 6 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask6 : Nat := sunMask% [
  "ffffffffefffffeg59/ag13/eeffeg89/7g151/eg74/3g11/bg335/bg60/bg22/bg11/bfffbfbbg106/7g3",
  "05/3g32/eg85/bbg18/7feg15/7g17/7g17/eg29/eg185/bg11/bg10/3bg17/bfffffbg59/bg11/ag10/7g",
  "48/7g47/7g11/bffeffffffffbg85/eg11/eeg235/bg83/bg96/ag21/bbbg94/beffeg18/"]

/-- Packed bitset 7 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask7 : Nat := sunMask% [
  "fffffffdcffffdcffeffffffffdg14/afddg40/bffaef9cffafdffdff9ff9bdddg10/dg10/dfdfffffffff",
  "5ffff7g30/757ff7g14/dfdffdg119/9dfafff4fe7f54g11/dff7ffffffff4ff6g31/5dg10/beffff9dffb",
  "fdfffefdg329/bffbg21/7ff7ffffffbf3fb3f7fff7g24/bf3fa6fffffffbffbg12/ef3ffb3g13/5cff4ff",
  "ffffdg66/9fff9fffffff3ffb3ffffffffdffdfdfffdg20/dffbffdffdg25/d9fbdfffffffbffbff9dfb9f",
  "ffffff9g123/5g17/7ffffff7ffff7fffff5g24/77g11/bfffff9fff9fffffffdfff9g10/eg25/bfffbg54",
  "/bg124/effffff5fffffcg58/c4g17/effffccffffffddfffff5cff5f5eff4ffffff5fdff7ffffffff8ffa",
  "dfdg27/77bff6fffffffbaffefdcfddfddffdffffd1fdbfff756g29/7g47/ag11/effff5ffffdfdg11/eg1",
  "1/5ff7g10/e6fffffdg24/df5fd5ffffffffafbeffffffffcffcffff99ffdfdfff5feg27/dfcfff7ffdg24",
  "/dfffccg10/eeffdfddg229/bffbf7g17/5g11/5fff9bg43/bffbff9ffb9fffffdffff99bddf9ffdfffffd",
  "fffeg22/9bg48/bbffbbfddfceg42/bfff9ffddg28/ddf9ffffffffbffbfbbfffbg10/9b"]

/-- Packed bitset 8 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask8 : Nat := sunMask% [
  "ffffffffeg32/ag46/aeffeg13/bg37/7g35/7f7g577/bg31/bfbfbbg30/bfffeg11/bg215/bg199/7g601",
  "/7g13/eeg32/7g11/afbeg28/eg29/eg35/eg11/eg239/bg35/bg47/bg17/bfffffbg35/bg103/bfffbg35",
  "/bg29/bf"]

/-- Packed bitset 9 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask9 : Nat := sunMask% [
  "ffffffffeg79/afffefffffffdfffff9fdg35/5g35/7f7g149/6feg75/eg381/bf3fbg31/bfffeg11/bg18",
  "/bg107/bg47/dg29/dg149/dg24/7g10/dg24/7g34/dg40/bg186/dg64/edg22/cdg222/dg25/7g13/efff",
  "fffdg24/dffffdffffffffafbfffffffffeffdffffd9ffffdfff7feg29/cfff7ffdg24/dfffedg16/dg265",
  "/dfffdg47/bg12/dg10/dg35/bg53/bfffffcg43/bfff9g35/bg11/bfbg15/9b"]

/-- Packed bitset 10 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask10 : Nat := sunMask% [
  "ffffffffefffffeg70/bffeeffeg89/7g142/bffffffffeff7g71/bg347/bg74/effffffffbg17/bg17/7g",
  "89/7g78/bg226/bg32/eg387/bg10/bbg143/eg11/7g59/affeg94/eg11/eeg235/bffff7g78/bg22/bg19",
  "2/bg22/"]

/-- Packed bitset 11 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask11 : Nat := sunMask% [
  "ffffffffefffffeg73/afffeg13/bg73/7f7g145/efff6fefff6g71/eg14/eg366/bfbfbbg30/bfffeeg10",
  "/bg12/eg155/bg32/bfbg11/bg199/7g45/eg25/bg295/efffffeffeffffff7g13/effeg30/7fbg11/affe",
  "g17/bffffffff6g89/eg23/eg26/eg44/afbeffffffffeffeffffbbffffffff7g35/7g31/eeg10/eeg258/",
  "7g63/bg36/eg22/bg59/eeg42/bfffbg35/bg11/bg17/bf"]

/-- Packed bitset 12 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask12 : Nat := sunMask% [
  "g16/eg59/eg12/eg42/7g72/7g128/eg44/bg29/3g11/3fffff7g387/bg25/bfffafffffffbg23/bg28/bf",
  "fffbg37/bfffbfffffffbfffff7g305/3fffbg28/eeffffeeg24/bg12/bfffbg36/bbg10/bfffefffffeef",
  "fffeeg24/bffffbg17/ag10/eg19/bg130/efbfffeg29/bg11/bg25/bg23/bg40/bg12/bg29/3g10/bg15/",
  "eg37/bffffbg17/eg23/affffffbg87/eg32/bg215/bg11/bg10/7g22/bfffffffbg29/3fffbfffffff3ff",
  "fff7g14/effbffeg68/7g10/b3g26/eeg24/bg12/bg29/bfffeg18/"]

/-- Packed bitset 13 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask13 : Nat := sunMask% [
  "g16/eg317/eg86/bg431/bg113/7g305/7g118/bbg335/bg539/bg95/bg95/7g11/3g118/"]

/-- Packed bitset 14 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask14 : Nat := sunMask% [
  "g16/eg59/eg12/eg115/7g128/eg74/3g11/3g419/bfffefffffffbg113/7g305/3g32/efffffeg79/bbg2",
  "0/efffffeg284/bg107/7g111/eg94/eg248/bg83/bg11/bg20/eg74/7g10/b3g95/bfffeg18/"]

/-- Packed bitset 15 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask15 : Nat := sunMask% [
  "g16/eg828/bfffffffbg23/bg83/bfffff7g309/bg60/bg12/bg40/bbg389/bg40/bg53/bg46/bffffffbg",
  "336/bg53/bg41/bg107/3g52/bg12/bg52/"]

/-- Packed bitset 16 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask16 : Nat := sunMask% [
  "g16/eg59/eg128/7g635/bg11/bg113/7g305/3g32/eeffffeeg78/bbg14/efffffeeffffeeg47/bg10/eg",
  "359/eg179/eg248/bg83/bg11/bg20/eg74/7g11/3g26/eeg67/bg22/"]

/-- Packed bitset 17 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask17 : Nat := sunMask% [
  "fffffffeeffffeefeg15/bbfffffffffbfbg16/bafeffffffffaaeffffffffaffeeffeefefbfbfbfffffff",
  "feeff766ffff6f6g17/7g29/eg10/7efffffffffeeefffe67ffff66g22/66g10/7g18/3fbg15/bg10/2ag1",
  "0/bafefff6feff33fffffbfbfbeeefff7ffff766g11/7fffffbg29/afefffffffffbfffffffffaeafeff77",
  "fffafffefff7fffffbg28/bbfffffffffbfffbg14/bbfbg19/bbbffffffffbfbbfbfbbbfbg216/bafaeffe",
  "ffeffff6eg10/7ffffbbfffffffff7f7g16/bbfbg10/eafffffffafbeefffffffab2fag19/7eg18/bfffff",
  "ffffbfbfbg26/eeg27/3bbfbg223/7g19/7fffffbg13/bg15/bg11/bfffffffffbfbfffff7fffff7fffffb",
  "fbfeffefffffeffffeeeg15/bfffffffffbfbg17/eg11/aeafffffffffafefffffffafaefffffffbfffef7",
  "f7fefffffeeffffff7f7fffffbg11/7ffbg14/bffaffffffff6feaffffffffafefff6ffeg11/bg109/eaff",
  "ff6fffffff6feffffff7ff7ffffbbfffffffffbfbg28/bbfffffffffbaafefef6fefaa2fefff3fbfeeefff",
  "f6g23/bg12/bg16/abg11/ag11/afffefefffefffff7bbffffffefffffffffe6eeffffffff7fffffb3g11/",
  "7g28/7ffeffffffffabfeffffffffaffaffbffffefeef7f7g24/7g10/77g29/eeefffffffffeeeg15/7g21",
  "8/baafef777ffff667ffffffff7f77ffffb7fffffffff373fbg14/affaffffffff6beafffffffbbbffff6f",
  "feba63eaf3b7fbbbffff7effeffeffeeffffff7f7g35/bg11/2ffefffffffeefeefe6fffbaafeeg19/eeee",
  "eg25/bg30/eeeffffffffaefeefefffefffffffffbff"]

/-- Packed bitset 18 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask18 : Nat := sunMask% [
  "ffffffffefffffefeg57/afeg11/eeffeg28/7g60/7g154/7g51/eg19/bg347/bg30/bg29/bffbg19/bfff",
  "eg31/7g89/7bg304/bg32/efffffeg91/bfffff7f7fefffffefffffffff7g17/7g31/eg15/eg125/bg71/b",
  "g10/baffeg26/6g53/ag49/eg11/efffffffff7g59/bffeg14/bg79/eg11/eeg235/bffff7g58/bg19/bg2",
  "2/bbg14/eg57/ag11/eg95/eg10/beffeg18/"]

/-- Packed bitset 19 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask19 : Nat := sunMask% [
  "ffffffffefffffefeg68/bffefffeffeg86/7g143/efefff7ffff7g71/beg14/eg406/eefffffffbg15/eg",
  "19/7eg88/7g227/7g77/bg32/efffffeg101/efffffeg27/7g29/6feg15/eg125/effff7fffffffffeffff",
  "ff7g49/bg10/baffeg26/6g103/efffffffffeg62/eg11/effffffffeffeg10/eg39/7g31/eeg10/eeg242",
  "/7fffff7fffffffff7g19/7g40/bbg121/eeg80/eg10/befeeg18/"]

/-- Packed bitset 20 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask20 : Nat := sunMask% [
  "g16/eg15/bg43/eg12/eg31/7g60/7g23/7g35/7g47/2g11/bffeffffffff7g442/bg30/bg29/bffbg11/b",
  "fffffffbfffefffffffbg23/7g89/7bg304/bg32/efffffeeg71/efffffffbg14/efffffefffffeeffffff",
  "ff7fffffbg11/7g20/bg10/ebffffffffefffffeg125/bg71/bg10/bbg29/eg23/bg79/eg12/effffffff7",
  "g47/7g14/eg94/eg248/bffeg71/ebfffffffbg10/bbffeffffffffbffffffffeg86/bg24/efeeg56/eg10",
  "/beffeg18/"]

/-- Packed bitset 21 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask21 : Nat := sunMask% [
  "fffffffefffffeg81/efbg17/77g65/7g47/6g11/7g47/2g11/bffeg17/bffefefff7g424/eg75/affffff",
  "fafffefffffffbg23/7g89/bg227/7g77/bg21/bfeffefffffefffffeg80/bffeg13/7fffefffffeeg26/7",
  "g29/6feaffffffffbfffffeffeg11/bg109/eeffff6g16/7g49/bg10/baffffefffffbfffffffffbfeffff",
  "ff6g103/eg21/7g50/eg11/eg22/eg71/eeg247/eefeffffffffeeg59/efebg14/efffffefeg92/effefff",
  "fffffbg23/eefeeg56/eg10/aefeeg18/"]

/-- Packed bitset 22 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask22 : Nat := sunMask% [
  "46f44dcea8f84260045f311f73f9f1ffffff42750453313166b080462f04ffffffc22224ffffff4f74f4da",
  "a88ce22002fbf99d4ff210d775fff73f31ffffffdbbbb9fbf9fdffffffd33535ffffff5fb131573f33ffff",
  "fff777755731355f77f5dffdfd7f3131dbf9bd53f13176666e77232232626f333b3f33fff3ffffffbeaeae",
  "72f2f232b222766f66ffffffba22223622f27f76f6baaaaf322222faebae3af6b2ceeecc4f62e202f28413",
  "739977fff5g12/4666f49aea88066f80ffffff8262881772844f76f4baeaff6263a08afe8c26f291fe645c",
  "fe2f304a20145b31117bfdf1ffffff4a24144a2230fab050fe3f10ffffffca2012ffffff4f74f4daa89cea",
  "a899cfe8bc4af010deecfcdef9f9defcfcbbbbfbbbfbfbffffffdabcfddaa8f89fa8f89eaff9ffffff9af8",
  "f89ea8ffffffff9aa8fcfeedfcffffff9afff846ff4c46f02062f00453f11173fbf3ffffff53f51572f22a",
  "42f802f6ff20ffffffc2f0027ff222cffcfcdaff8c73f911caf8af42ff3076f44cg13/3311f33f9f1fffff",
  "f1234044674f4f3b1150e3f00ffffff8630011630044f74f49bf99d223100aaf8fc46f454f6666e46266f0",
  "e262c1737f977fff9ffffff462ffcd62f2806f708466f08ffffff86ae0816260dff7efe9eaecc262e888fe",
  "e8c07f65857f55d5f31b113391513311137fbf3ffffff1335f553773113b591173f11ffffff9331f117311",
  "1df75ffbbf99f777555bbf9ff13f11147644c6f7666ff666f577f557ffdf5ffffff4f644c466475ffe6664",
  "66f4fffffffcf64445775554f74f4dfedcd666444eeeeee4ef454ffffff57f1b133f115ffffff3ff9f1fff",
  "fff17f51557f13133f33fffff9dffffff93f13117ff315ff5f59bf99d33f111bffbbf13f11566efecf6ab2",
  "e66ff6c33b97933f9fbffffff32ad2ce2a92822a92826bf28ffffffafab2af7b93b6ffdffbbb9bd22e9afb",
  "ae9ad32f9f8fffffff62222fefeeef333f3f3fbfbfffffff2f6f6f22222f2af32f73f32fffffff2f222f62",
  "a22ff76f6feaaaef22222fffffffaf232f66f4cf66f60f22044f33153fbf9f9fffffffbffeef6217ff2a04",
  "0fe6fc4fffffff22040f62840fff4f4faa8ccf262e2fae8ccf6ff50ceedcf5620a00f20f4ffffff33f9fff",
  "ffffff224044220210aa00407ff00ffffff8a2000b620004f74f59aa8cc22f010cae89cf2f09066644d662",
  "021222005777f57g12/6f7445622a6332a001262f01ffffffaaa88936f2016f75f5baa88df7644deae98d2",
  "3f1115f7f5dffffff7f333f5fb311fffbf5fffffffff7775f7ff55fbf315f3f11ffffffdf33915fb311fff",
  "fffdfbf9dfffffffffb9dffff99f6764cfffffff67f4457775577fff5ffffffeefecd46766446f644g12/c",
  "e76445676444ff6f4dffecc667754cefedd66f6f6g108/66666fe6222a2f222e3f333333fff3ffffff2ff6",
  "2f6a222262a222262f62g12/76f66f6f76f6ffffff262222aaeaaf23f632fffffff62f20466f44133f1137",
  "g10/466f44422f2212af02062ff0ffffff822f80362f22ff7ff4fbaf8c232f28ceefcc02ff1fdffddddff9",
  "b9faa98c9bb999bbf9fbffffff8aacaccaa8a88af8f8feaffcffffff8aa8f8ffffffeffcfcdefcccbbb9bb",
  "8ae88cg12/eeaaafaaa8ccbfb999bbf9ffffffffbbfd9deaa8afeeececeeefccffffffaaa888fea888effe",
  "febaafaeffffffaafffcaaf898"]

/-- Packed bitset 23 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask23 : Nat := sunMask% [
  "46f44dcea8f84220045f311f73f9f1ffffff42350453313142b000462f00ffffffc22000ffffff4f74f4da",
  "a88c622002dbf99d4ff0105775fff73f31ffffffdbb9b9fbf9f9ffffff533535ffffff5fb131573f33ffff",
  "ffd775755731315f75f5dffdfd7f3131dbf9bd53f13176666e77232232222f33333f33fff3ffffffbaaeae",
  "72f2f232b222766f66ffffffb222223622f27f76f6baaaaf322222faebae32f232ceeecc4f62a202f28413",
  "739177fff5g12/4666f49aea88066f80ffffff8262801772804f76f4baeaff2263808afa8c02f291fe645c",
  "fe2f304a20145b31117bf9f1ffffff4a24144a2030fab010fe3f10ffffffca2012ffffff4f74f4daa89cea",
  "a899cfe8bc4af010deecfcdef9f9defcfcbbbbfbbbfbfbffffff9abcfddaa8f89fa8f89eaff9ffffff9af8",
  "f89ea8ffffffff9aa8fcfeedfcffffff9afff846ff4c46f02042f00453f11173fbf3ffffff53f51572f222",
  "42f002f6ff00ffffffc2f0027ff222cffcfcdaff8c73f111caf8af42ff3056f44cg13/3311f33f9f1fffff",
  "f1234044674f4f3b111063f00ffffff8230011630004f74f49bf99d2231008af8fc46f454f6666e46262f0",
  "6260c1737f937fff9ffffff062ffc56272806f708062f08ffffff862608162609ff76fe9eae8c2626088fe",
  "e8c07f61857f55d5f313113311513311133fbf3ffffff1335f553313113b111173f11ffffff9331f117311",
  "15f75ff9bb99f7775559bf9ff13f11147644c6f7666ff666f577f5577fdf5ffffff4f6444466475ffe4464",
  "66f4fffffffcf64445775554f74f4dfedcd666444eeeeee46f454ffffff57f13113f115ffffff3ff9f1fff",
  "fff13f51553f13133f33fffff99ffffff93f11117ff115ff5f59bf99d33f111bbfbbf13f11166ef6cf6ab2",
  "a66fd6c33b93933f9fbffffff32ad2c62a92822a92826bf28ffffffafab2af7b93b6ffdffbbb9bd22a92fb",
  "ae9ad32f9f8fffffff62222fefeeef333f3f3fbf3fffffff2f6f6f22222f2af32f73f32fffffff2f222f62",
  "222ff76f6faaaaef22222fffffff2f232f66f4cf62f60f22044f33153fbf9f9fffffffbffeef2217ff2a04",
  "0f66f44fffffff22040f62040fff4f4faa8ccf22262fae8ccf2ff50ceedcf5620200f20f4ffffff33f9fff",
  "ffffff2240442202102a00007ff00ffffff8220001620004f74f59aa88c22f0108ae89cf2f01066644d662",
  "021222005777f57g12/6f744562222332a001262f01ffffffaaa88936f0016f75f5baa88df76445aae98d2",
  "3f1115f7f5dffffff7f333f5f3311fffbf1ffffff7ff7775f77f55fbf115f3f11ffffffdf33115f3311fff",
  "fffdfbf9dfffffffffb9dffff99f6764cfffffff67f4457775577fff5ffffffcefecd46766446f644g12/c",
  "676445676444f76f4dffecc667754cefedd66f6f6g108/66666f6622222f22263f333333fbf3ffffff2ff6",
  "2f62222222a222262f22g12/76f66f6f76f6ffffff222222aaeaaf23f232fffffff62f20466f44133f1133",
  "g10/466f44422f2212af02062ff0ffffff822f00362f22ff7ff4fbaf8c232f00ceefcc02ff1fdffddddff9",
  "b9faa98c9bb999bbf9fbffffff8aac8ccaa8a88af8f8feaff8ffffff8aa8f8ffffffcffcfcdefcccbbb9bb",
  "8ae88cg12/eea8afaaa88cbbb999bbf9ffffffffbbfd9deaa8afeeeccceeefccffffffaaa888fea888effe",
  "febaafaeffffffaafffcaaf898"]

/-- Packed bitset 24 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask24 : Nat := sunMask% [
  "fffdffffe9ffffedeffffddffffbg11/dafffbfbffffbbg17/eg15/ef8fffa9fffffddfffff9fdg26/dfff",
  "fffffdff5f7g26/77f75ff5f7g14/75f7g120/dfeffddf6fe3ffffe7dfffdffffff7g18/bfeg17/7fef9ff",
  "f95ffffffffefffff7ff1ffffddffffd5ffedddffffffffecg13/bg14/effdg21/eg16/bffdffabf9ffeff",
  "ffff99bg108/dfffcffffcefffffffdffdddg12/dffdddffffeg22/eeffffeeg11/eg10/ceg10/dcg17/df",
  "bff9f3g14/7ff7g24/bfb887g10/9fffb99bfffffffff5d7g12/5ffefddg10/bg12/dfbfb9fff7fbg38/bf",
  "99fffffffff7f9fffffdfffffdg11/dfffffbffffffffbffdfffffdffffbg21/bfbdg10/bg17/b9ffedcdf",
  "ffeeffffeefffffddfffdg11/cfdffeffdg27/ddg12/dfffddfffeeeg13/5ff9f17ffff7fffffffff9f3ff",
  "ffff5ff7fddffff5g24/1g17/bffbf9g11/dfffffdffffefffffeffffdffbffdfbffffffbffdbdffffafbf",
  "ffbbg16/efffffbg11/bdbfffbffffdeffffdf9g110/efefffffffffedfdfffffffff9fbg10/efffafffff",
  "b3f3g14/77efffafcdffffffffaffdff73f7ffedcdffffffdffdfffffcf77ffcf7ffffff7g16/7dfffffff",
  "faf7g21/4f7g15/cfffffcfffff1f3ffffef7f7fe3g27/cffff2fe33faab3g32/af8ffffeffffedcffff99",
  "3dffffdffffff7g16/7fffffffff7ffdf7ff57fbfb7g14/77f7dff7d5g10/9g11/ddffff99ffffcdffffff",
  "ff7fe7dfffdd7ffff7g10/cdff7fe57ff7f7g16/e75ff6cdg14/77d5fffedffff7f7g116/eeeg13/7ffff7",
  "g14/efeg25/7ff7eg15/67f7ffeeeffff7f7ffffffff6febg10/dd3g11/5f7fcdff6ffb3fefbbg14/7feg1",
  "7/bfbf6fffffeffdfffffffffddffff9f9ffededfffdffbff9fbffffffbffdbfffffffbffbfbg34/cfbfb9",
  "bbfffdcg22/dffffffddbff9ffffffffbffd9fffffbg28/b9g11/bg12/dfff99b"]

/-- Packed bitset 25 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask25 : Nat := sunMask% [
  "ffffffffeg13/dg65/efffefffffffdfffffdfdg35/dg35/7ffff7g17/7g120/dfffffdf6fe3ffffffdg10",
  "/7g42/dfffbfffffffffefffff7ff3g365/7g17/7g24/bfbfag11/bg18/7g18/dg23/dg49/bffbg11/bg41",
  "/dfffffdg26/bffdg144/5ffff1g17/7ffffffdffffdfffff5g24/3g17/bg16/dg36/bfffbg53/bfffffeg",
  "119/eg71/edg17/7fffffdg83/7g29/3ffffff7g99/dfdffffdg23/7g17/5g24/dffff5g23/dfffff9ffff",
  "cdg12/dfffddg20/7ffdg24/dg19/7fddg130/eg18/7g16/eg48/7g23/bg10/dg13/dfffddg59/dg10/dg8",
  "7/bfbbffffcg29/ddg12/bfff9g35/bg11/bg17/9b"]

/-- Packed bitset 26 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask26 : Nat := sunMask% [
  "ffffffffefffffedfffffdg64/efefffedfffffdg47/df7g26/77f77ff5f7g17/7g122/efffff6fe7g56/7",
  "fefbfffb5g14/7ff5g11/5ffedg10/ecg28/eg24/eg16/bfffffabffffeffffff9bg221/eg69/baag11/bg",
  "16/7g17/eg78/bg10/7g43/dfffffdg26/bffdg29/9fffdfffffeeg28/dfdfffffdg41/dfffdg20/7ffdf5",
  "g15/dg11/7fffffff5g24/3g17/bffbg13/dg40/bg11/bbg16/eg17/bdbfffffffffeffffffbg112/eg22/",
  "dg23/bfbg15/7effffffdg11/dfff3f7fffdfdg15/efffffeg59/7g29/3ffffffef7fffeg28/dffffefeff",
  "feg35/efeffffefffffdfffffdg14/7g26/7fffffff5ffbg18/7f7fffff5g23/dfffff9g225/eeg13/7g21",
  "/eg48/7g20/efebg29/dffefffffefbg17/eg21/efffffeffdfffffffffdfffff9f9ffedfdfffffffffdg2",
  "3/bg40/b9bbfffdeg46/dbg35/bg28/bbf"]

/-- Packed bitset 27 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask27 : Nat := sunMask% [
  "ffffffffebffffefffffffdg17/bg47/afffefffffffdfffff9fdg35/dg35/7ff7f7g14/77f7g120/dfeff",
  "ddf6fe7fffff7ffffdffffff7g42/dfff9dg14/7ff7ffffddfffff5g328/eg24/7g17/7g27/ba7g10/bg16",
  "/7f7g15/effdg23/dg62/7g43/dfffffdg26/bffdg144/5ffbf1g17/7ffffffdffffdfffff5g24/3g22/dg",
  "11/dg10/eg25/bfffbg59/eg132/dg58/ddg15/7f7ffffddffffffdffffffffef7fffef7ffffff7g17/dg3",
  "2/6f7g15/efffffefffff3f3ffffff7f7g35/eg41/effffffeffffefffffffdfdffffdg23/7g14/7ff5g24",
  "/dff7d5g10/bg12/dffff99ffffcdg12/dfffdg17/dfff7ffdg24/dffecdg14/77ddfffffffff7g226/7ff",
  "bg10/df7g11/dfffddff7g43/bfff7ffffffffdg10/dffffbg30/bg59/cg29/dg13/bfff9g35/9g11/bg16",
  "/b9b"]

/-- Packed bitset 28 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask28 : Nat := sunMask% [
  "ffffffffefffffefeffffddffffbg11/dg11/bg34/efcfffa9ffffffdfffffdfdg38/dg28/77f77ff7f7g1",
  "7/7g120/dfefffdf6fe7ffffeg51/7fefdfffbg15/7ff7ffffdfffffd5fffddg10/dg31/dg38/bffdffbbg",
  "11/99g109/dfffcffffcefffffffdffddg46/eeffffeeg11/eg10/eeg11/cg17/dffff9g19/7g27/8ag11/",
  "9ffff99bfffffffff5d7g12/dffeffdg23/dg51/bg10/7g13/dg26/bffdfffffdg29/dg32/eddffffeefff",
  "ffefffffdffffdg11/dfdffeffdg27/dg13/dfffddg19/5ff9f1g15/9g44/1g17/bffbf9g11/dg10/effff",
  "fefffffffbg15/bfffffefbfffbbg16/eg17/bfbfffffffffeg142/9g23/3f7g14/77ffffbffdffffffffb",
  "ffdff73f7fffffdfffffffffdfffffcfffffcffffffff7g26/bf7g21/5f7g15/cg11/1f3ffffef7f7feg28",
  "/dffffefefffeg35/ef8fffffffffefcffffddfdg41/df7ff5ffbff7g17/7dffff5g23/dfffff9g224/eee",
  "g13/7g21/eg45/6g12/7f7ffffffffefebg12/bg19/efffbfffbg17/eg19/bfefffffeffdg15/9f9ffeded",
  "fffffffffdg23/bg36/cfbfb9bbffffeg29/dg16/d9g35/bg24/dffffff"]

/-- Packed bitset 29 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask29 : Nat := sunMask% [
  "ffffffefefffefedfffffdg17/dg11/dg26/efffffffefefefedffffffffeffffffff7fffffffbg27/5f7g",
  "26/77f77ff7f77f77g10/bff3g122/efffefefebeffffdffffbg47/efbfffbfeffffdffffffefffb9effff",
  "fbffff9ffedfffffffdefa9fdfffbff7ffdg14/6f6ffdfffffdg14/7dffffffff6f7fffffbffdefabffffe",
  "fff7ff9bg109/efffff6ffcg11/dfdg18/7fffffeg20/4f7fff6f7effcfdfffffffffdfdefffff6fffffff",
  "ffeg16/dbffffdg19/7fff9f7g21/aafff74ffffffbffff9bbfffdfffff5fffff7ff6ffeff3fbfffbg19/b",
  "fffffbg27/3fb6g20/effeff3ff6ffffffff7ffff5ffffffbfffb9g14/3ff57f7ff5fffffdg14/7ff53fff",
  "b7ffffffbfffffff7ff7ffffff3fffb9eff5ef6ffee7g12/7g14/5ed6ffff5g30/7ff4fdfffffdfff5g20/",
  "7ff9f13ffdfdfffffffffdg11/7g29/7f73ffff7ffffffbffffdbff1f1g11/defffffffffefffffffbffff",
  "b7g15/afffffaf2fffbbg16/efffffff7fffffffffbdafffffffffed3ffffbfffffffffbe3g27/7f7ffaff",
  "3ffafb3g20/abffff7fffffffbfffbbbbfffffffff3ffffefeg22/dg22/bbg16/75efffafeffff4fdffafe",
  "dff72f7ffecfdfffffbeffdfffffcff2ff8ffffffff7g17/6fffffaff8g17/4fffff7ff7ffdffbfffffeff",
  "cg11/0ffffefef7f7fefff3g23/7fff7fafefffeg33/bfafafff6fffffefef3g17/7ffffffffbfbg15/7ff",
  "7ffff57fbff1g17/7fffff7g23/dfffff9g222/efeeeg13/7g17/efffeg31/7f77g10/6g23/efe9efeffdf",
  "ffffbg20/efabbfffbg17/edg11/dffffffafefffefeffdg15/9f9ffadfdfffffffffdg10/bfbfefefedg3",
  "0/effdffffffefbfb9bbfffdedg28/b9g16/bfffffbffffffdg21/bbg24/dffffff"]

/-- Packed bitset 30 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask30 : Nat := sunMask% [
  "g147/df7g26/77f77ff7f7g17/3g122/efffefefeffffffdffffbg49/bfffbg13/efffbdeg10/dffeg11/e",
  "dfffffbg22/6g23/7dg16/bfffffabffffeffffff9bg118/dg11/dg71/dfdg16/eg17/bffffdg47/aag11/",
  "bg16/5g20/bg19/bfffffbg60/7g13/dg26/bffdfffffdg23/dg35/9ffffefeffeeg28/dfdg47/dfffdg20",
  "/7ffdf5g15/dg11/7g31/73ffff7ffffffbfffffbff9f9g11/dg18/bffffbg16/afffffafbfffbbg16/eg1",
  "7/bdafffffffffedfffffbg135/dg22/bbg16/75ffffbg11/bfffff77f7fffdfdfffffbfffffffffefffff",
  "cg32/eg26/7g14/effcg11/1ffffefef7fffeg33/afefffeg33/bfafag31/7ffffffffbg17/7fffffff7ff",
  "bff9g17/7fffff7g23/dfffff9g222/efeeeg31/efffeg45/eg23/efebg11/bg20/efabbfffbg17/edg24/",
  "efeffdg15/9f9ffedfdg70/efffb9bbfffdeg29/b9g16/bfffffbg28/bbg24/dffffff"]

/-- Packed bitset 31 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask31 : Nat := sunMask% [
  "g147/df7g39/7g13/3g122/efffefefeffffffdffffbg49/bfffbfeffffdffffffefffb9efffffbffff9g1",
  "4/bg53/7g156/cg11/dg20/7g26/df7fffefffffcfdg18/7fffffffffeg16/dbffffdg47/aaffff5ffffff",
  "bfffffbffffdfffff5fffff7g14/bg19/bfffffbg57/3ff7g13/dg26/bffdfffffdg23/dg35/9fffffffff",
  "eg71/dfdfffffdg24/7ffdfdg15/dg11/7g31/7bg11/bg10/bg11/dg18/bffffbg24/ag41/ag11/3ffffbg",
  "39/7f7ffaffbffefbbg20/abg12/bfffbfbbfffffffffbffffeg24/dg40/75efffbffffffcfdffafefff7f",
  "f7ffecfdfffffbfffffffffefffffdg26/7fffffag20/5ffffffff7ffdffbfffffeg14/1ffffefef7fffeg",
  "31/7fafeg37/bfafag13/3g17/7g26/7ff7ffff7fffffdg17/7g29/dfffff9g258/efffeg31/7ff7g34/ef",
  "edg11/bg22/abbfffbg17/edg11/dg12/effffdg84/efffffffffeg11/eg29/b9g16/bfffffbg28/bbg31/"]

/-- Packed bitset 32 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask32 : Nat := sunMask% [
  "ffffffefefffefeffffffdg17/dg46/efefeffdg53/5f7g26/77f7g23/3g122/efffefefeffffffdffffbg",
  "49/bfffbg13/efffbfeg10/dfffdg11/dfffffbg46/7g17/bffdffbbg131/cg11/dg26/eg26/eg17/dfdeg",
  "15/eg17/bffffdg19/7g27/aag11/bffff9bbfffffffff7g14/7fffffbg19/bfffffbg60/7g13/dg10/bg1",
  "5/bffdg34/bg29/bffffdffeffeg32/effffdg41/dfffdg20/7ffdf5g15/dg11/7g29/7f7bg11/bfffffbf",
  "fbfbg11/dg10/eg12/bg16/afffffafffffbbg16/eg17/bg11/effffffbg11/7g32/aff3ffafb3g20/abg1",
  "2/bfffbbbbfffffffffbg29/dg23/bg16/77ffffbg11/bfffff73f7fffffdfffffbfffffffffefffffdg32",
  "/effbg38/effdg11/3ffffffef7fffeg27/7fffffafeg39/efag31/7ffffffffbfbg15/7fffffff57fbff3",
  "g17/7g29/dfffff9g222/efeeeg31/efffeg45/eg23/efeg12/bg20/efabbfffbg17/eg19/afffffefeffd",
  "g44/bfbfefefeg41/efbfbbbbffffeg29/b9g16/bfffffbg28/bbg24/dffffff"]

/-- Packed bitset 33 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask33 : Nat := sunMask% [
  "ffffffefefffefeg24/dg11/dg26/efffffffefefeg11/effffffff7g35/5g38/7ff7g136/efffefefefef",
  "ffffffffbg49/bfffbg13/efffbfefffffbfffffffefffffffffefeg27/efeg23/7fffffffff6g19/eg126",
  "/cg11/dg47/dfffffefffffcg30/eg16/dbffffdg23/dg23/aag11/bfffffbffffdfffff5fffff7ff6ffef",
  "fffffffbg19/bfffffbg27/bfbeg20/efffff7ff7g24/bg15/3fffff7g23/7fffffffbg15/7g13/bg10/eg",
  "68/7ff5g32/7fffff3ffdg11/dg11/7g32/bg11/bg170/7ffffafffffeg23/abffff7fffffffbfffbfbg10",
  "/bg29/dg40/75efffbfeffff6ffffbfefff7ffffffcg17/cg38/eg20/5ffffffff7ffdffbfffffeg14/3ff",
  "ffffef7fffeg27/7fffffag47/6fffffffff3g17/7g26/7g326/efffeg31/7ff7g34/efffefeg81/eg49/b",
  "fbfefefeg31/efffffffffefffbfbfffffeg29/bg17/bfffffbg28/bbg31/"]

/-- Packed bitset 34 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask34 : Nat := sunMask% [
  "fffeefffedfdff6fc5fff39ffff9g11/d9dff31b5ffffbg15/2ff7g15/88dff65f7fffb9dfffb9ddffdfff",
  "77ff7ffffffdfffbffbg13/dbg26/777f7777ff7fffffffffdff7f75f7fbg12/eeff7f6ff77f66ffbffbff",
  "3ffff3ffffffbffffffff2f3g20/66f73f6ff3ffffffffeeff7ff7f7ffebffbffffbdeeecf5f7ff7f6f6c5",
  "f3f3fff7fff7g18/baefbg13/b262af17fa87g12/7667e7baffdf7fffd5fffddfffffff7f75df5ff5df7ff",
  "ff7g11/ddf7ff5g20/77f7g15/dfdfffdfffffffd5ff7d7g108/deffcfd6fcedf7f4cd5bf19f73fbfbffff",
  "fffffd9df2f2bbfeffbg14/2f2af7ffaabfffffffaffaf77fffdfafaaf73ffbbfeffcg16/19ff3f9f3ffff",
  "ffffbdbffe74f7g25/63987fffffffbf99ffffdcffafafff7f7d7ffffff57eeef5fefff17f7ff77g12/aff",
  "fdfafeff7ffbg14/7aeaf57eeg14/77efcfbffe8f57f7ffffffdfff7df5fffdddf7f59ff7fbf3ffffffffb",
  "dfdf377fffbffbg14/373f3ffbbb9fffffffbf99ff775d5fffffff3f79fdfecef7f7ff7ffffff57ffdf7ff",
  "df7g12/de66f5g24/577dd7ffffffffedfd7675cffeeeef5ff7dfffffff57fdf5fffdddfffffffff9f3g10",
  "/dddff3bf33ffbg13/bff3b31fffbffffffffbff9f7ff7d5g10/9dfeffeffeffefffffefbbffffbbfffbff",
  "ffffbfffbffaffabfeg16/bfffbbffffbbfffffffbffbfffffefbaffag14/6ffe7feffeff3f3fffbfbfbg1",
  "3/223f3f2afbg14/2ffa3f62bf7ffffffffbbbff777f7fffffffbfbf3ffffdff77ff5ffffddf3fbfffbf9f",
  "bg13/735fff3g17/777fff739d9fffffffbb9fdf777f7fbfbddfffffffeedfff6fcf5fffcfdffffff77fdg",
  "10/afbdfaa8ff7fafbg20/6adb1fffffffaa8fd76f5f5fffffff3f3b1fefdef7f6defffffff7g20/ddffaa",
  "bef7eeg15/bfbbbf3efb8ffffffffae98fffedcffaebaf3bfb9fdg14/7ffdfff9ffffbf7g12/df7ff5ffbf",
  "bg15/3fb3dfbb91g10/9dfffffffffb9dffff99fffecg13/5ff7df7ffff7g10/dddf77f57g20/6e75f7ec5",
  "fffffffffeef7f77d5ffffff7ff7f7g223/66fe7566fc59bff9f37g12/effff72feb3aafbg13/bf2fa73f6",
  "fa3ffffffffbf9d7f6fedfeeffdffffffdfffdfdffffdffffddffffffbbfffbffffffbfbfbffffffffag16",
  "/baaffbg13/effcdffffffbaef8g15/eeeffeeccfbff99g13/bffd9dfaacaffeeg15/baababfeec9ffffff",
  "ffaafag13/bffb99"]

/-- Packed bitset 35 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask35 : Nat := sunMask% [
  "ffffffffefffffefeg23/bg47/afffeg87/7g19/77g124/eeefff7fffffffeg58/bbg15/7g343/eg35/bff",
  "ffeg29/bag11/bg16/7g48/eg25/7ffeg29/7g224/7g65/3fffbg11/bg17/bg11/efffffeg19/bfffbg35/",
  "bg23/eg17/efffffeg27/6g29/ag13/bfff7g14/bg110/effffffefffffeffffffff7g13/efffffeeg40/a",
  "ffffff7g11/3fbffffefff6feg33/efeg41/eg11/effffbg46/7g43/bg17/bbfffeeg19/7g19/7g30/eeg1",
  "1/efff77g11/7g226/6fefff7fffffffff7g19/6g41/bfbfff6fffffeg45/bfbfbg47/eg11/eg43/bfffbf",
  "ffeeeg27/eebfffffffffefag16/bbf"]

/-- Packed bitset 36 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask36 : Nat := sunMask% [
  "ffffefffefffffffefffffdffffdg11/dbfffb9bg41/8fffedffffffbfffff9fdffdg35/dbg27/77ff7g17",
  "/7f7g123/dfefcfdf7fffffffeg31/bfeg17/7eff9fff9g15/7fffbfffdfffffdffffddg10/dg200/dfffc",
  "ffffcefffffffdffdg23/eg23/eeffffeeg11/eg10/eeg11/cg17/dffffdg11/dbffff4g29/98g11/9ffff",
  "ddg10/7dg13/dg25/bfffdfbfeg22/eff5ffeg20/bffefffff7g24/dg15/bg35/bfbg17/dg11/9fdfedef7",
  "f7fffffffffdfffdf7g17/df6g27/5ffddfffffffffefff7f75dfffeeeg13/5ffdg17/dg12/dffff3bg25/",
  "3fffbg11/9fffffdg11/9g11/efffffeg23/bfffffag41/bg11/ag17/efffffeg27/a3ffffag23/abg12/b",
  "g16/bffffffdg22/dg16/35g28/bfdfffffffffbfffff77ffffffdfffffffffedfffffcg14/7g19/b9ffff",
  "ag23/edg10/bffffffdg11/3ffffffef7fffeg29/dfffafef7feg35/efcg11/efffffdfdg41/df7fffffbg",
  "21/dg367/efefdf7fffffffdf7g19/6fff3g19/7feg17/9f7f6fffffeg139/dg16/d9fffecag28/c9fffff",
  "ffffefag19/"]

/-- Packed bitset 37 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask37 : Nat := sunMask% [
  "ffffffffeg37/bg41/bfffefffffffbg14/77g64/77g17/7g17/eg11/6g59/6g11/eg23/efefff7g67/ag1",
  "5/7g232/effeff6fffff7ffff7fffff7g18/7g32/affffffffaffbffffffffaffaffffffffeffeg68/6ffa",
  "ffffffffbffbffffffffag24/effff7ffff7g48/7eg17/eg237/77g68/bffffffffbffbf7g15/bffeffeff",
  "fffefffffeg26/bffbg29/bffffffffbffbffffffffaffag14/6ffeffeffeg26/37g28/62g11/bfbg14/bg",
  "113/eeffff6g16/7g49/bfbffffffffbbfff7eg14/bffeffff7f6fffffffff7g54/eg23/eg136/7fffff7g",
  "19/7g29/7feg11/ef7f7g244/eeg59/efeg15/effffeeg125/effffeefeg26/bffbg26/eeg10/aefag19/"]

/-- Packed bitset 38 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask38 : Nat := sunMask% [
  "ffffffffeg12/bfffffbg16/33bg21/7g18/bbg11/bg32/bg41/777ff77g18/7ffffbg120/efeg63/76ffb",
  "fffag15/67efbg25/7g53/77g147/effeff6feeff7feeffbfbff7ffbg15/2f2bg20/7feef7ffaaffffffff",
  "effef7ffffffafebf7bffbffeffeg16/bfffbg17/ef6g27/6ffaffffffffbffbfffffeffbfffffff7fffff",
  "fff77feeg33/bfeg20/7feff77feg18/efbffebf7ff7g10/7g18/bg15/777g21/777ffffbbbffffffffbfb",
  "bfff7g10/bf7bfffefef7f7g34/e76g26/77g12/efff7f77fffeeeef7g114/efffffeffefffffeffbfffff",
  "bg20/ag38/bffbffffffffaffag14/6ffeffeffeg26/677g21/7ffeff6eg142/eeffff6feg14/7g48/eeg1",
  "1/bbff7ef7fffffffffbf3ffffffef7f6feg32/aefeg25/3fffag15/efeffaffaf3bffbg45/7g23/7g370/",
  "eefeff66feg27/7feg21/7fefffefeg15/7fefffeg125/eeg33/bbeag26/eeeg10/afag19/"]

/-- Packed bitset 39 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask39 : Nat := sunMask% [
  "effdefefeg18/dg10/756fff757ffff5g16/77ffffffff7fffffffefeg13/effffffffdg34/75g28/777ff",
  "fffffff77ffffffff7f7f7fffffbf7ff73g111/efefefeeefeffeffffffbg19/efefffbfeeg17/effbffea",
  "g17/bfafffafbfffbffffdg11/dfffffdff7g21/7ffff5g16/757fffffff7ff7g28/edfffffdfffffdffff",
  "fbfffffbg11/dg10/bdg23/9g10/ag21/efffeffffc6f6ffefffff9ff7ffbg17/27feg20/c6ffffaeffffc",
  "ffffffef7fff7feffcff6fff7fffffeg16/9bg16/5affff4g29/8affff4ffffffbfffffbffffdfffff7fff",
  "fffff6ffe7fff7fffbg19/3fffff3g24/effbfbefffffeg14/affebf7ff7g10/7g13/bg15/3fffff7f7fff",
  "bg17/7fffffbfbfff7g11/7f7g11/3fffffffff7g15/7g17/ef64fffff6g23/dff7f75ffffffff7f7fffef",
  "eeff6g121/efeg27/afafffefafffeg23/bg11/bfbfffffffffefag15/ef6g10/bfffffbg16/a32fffag23",
  "/abffff77ffffffbg16/bffffefeg16/9fffff9g17/dffffe6g22/b8effff6ffffafefff7fffffecefffff",
  "ffefedff7f7cg14/3g19/31ff2fa4g22/edff7f7dffbfffffbg14/3ffffffef7fff6fff6g23/7fefffafef",
  "7feg21/bfffag15/7f7fffffaf3fff7g13/7f3g12/bg16/7fff7fbg273/efefefffffff6ffefffffbbf7g1",
  "5/2ffffbbg31/7ff7g10/bf3fefeeaf6ff73fffffffffefffefeg29/7f7f3g19/7fffffefbfffffffffefb",
  "f3f7fffefeg47/bfbfefeeeg34/effffffefbfbfbfaffeag13/efeeefffffffbffdbg16/dbfefbcafeffeg",
  "17/dffffecefffffffbfafag19/"]

/-- Packed bitset 40 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask40 : Nat := sunMask% [
  "fffdefffeg18/dg11/deffffdfffffdg34/efeg22/dg35/5g28/77g10/77ffffffff7g127/efffffefeg11",
  "/bg49/bfffag17/bfbfffbfbffffffffdg11/dffffffff7g43/7fffffffff7g141/effffceg10/dg23/eg2",
  "4/effffeeffffcffffffeg10/eg12/eg16/9bg16/5bffff5g29/8affff6ffffffbfffffbg10/7ffffffff7",
  "ffeffffffffbg19/bfffffbg30/eg20/bffeff7ff7g10/7g13/bg15/3fffff7fffffbg17/7fffffffbg15/",
  "7g39/7g50/dff7ff5ffffffff7g11/7g123/eg29/afffffag41/bg11/ag28/bg22/a3ffffag23/abffff7f",
  "ffffffbg16/bg29/dg17/dfffff7g22/bffffff7ffffbfffff7g18/dfffffcg14/7g20/9ff7ffdg23/dff7",
  "ffdg23/3ffffffef7g31/7fefffafeg45/7fffffffaf3g55/bg389/eg35/7fff3g19/7g19/bf3f7fffffeg",
  "135/bfffbg16/dbffffcag28/ceg31/"]

/-- Packed bitset 41 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask41 : Nat := sunMask% [
  "g111/dg35/5g29/7g11/7g136/efffefefefefffffffffbg49/bfffag17/bfefffffbg51/7g23/7fffffff",
  "7g137/effffffffcg11/dg26/eg20/dfffffefffffcg14/effeg12/eg16/9bg16/dbg34/aaffffeffffffb",
  "fffffbffffdfffff7ffffffff6ffeffffffffbg19/bfffffbg27/bfbeg20/effeff7ff7g24/bg15/bfffff",
  "ff7g29/bg17/7g55/eg32/dff7ff5g20/7g123/eg29/afffffag41/bg11/eg57/eg23/abg29/bffffffeg2",
  "2/dg46/b8effff6g17/cffffffffeffdfffffcg38/6ffcg23/dfffffdg23/3ffffffef7fff7g29/efffag4",
  "9/7fffffef3g331/efefffffff7ffeg62/7ff7g20/6ff7g10/efffefeg33/7g37/efffbfffffefeg47/bfb",
  "fefefeg34/effffffefbfbfbfeffeeg49/efbfffeffeg23/cg32/"]

/-- Packed bitset 42 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask42 : Nat := sunMask% [
  "g111/dg35/5g29/77g19/7g127/efeg10/eg32/bfeg18/effbfffag19/bfffffbffffffffdg11/dfffffff",
  "f7g21/7g22/57g58/bfffffbg47/bg10/eg25/effffc6g10/9ff7ffbg17/27g22/c6ffffaeg11/ef7fffff",
  "fffeg29/9g17/5fffff5g29/8bg11/bg16/7ffffffff7ffe7g33/bg24/efffffeg20/bffebf7ff7g48/7ff",
  "fbg25/bg17/7g58/4g29/dg14/7fffffffeeff7g121/efeg27/afefffffbg27/bg11/bfbfffffffffefag1",
  "7/eg10/bfffffbg16/b3ffffeg23/abg29/bg112/effffffeg14/7g23/7fag23/eg30/3ffffffef7fff7g2",
  "9/efffefef7feg21/bfffag17/7fffffaf3g445/efffffeg59/efbg11/bfffffffffeg125/eeeg10/dg22/",
  "beg28/ecg32/"]

/-- Packed bitset 43 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask43 : Nat := sunMask% [
  "g111/dg35/5g30/7g10/7g12/7g123/efeg39/efffffeeg20/bfffag17/bfffffffbg29/7g21/7g23/7fff",
  "ffff7g146/dg11/9g23/2g29/afffffcffffffff7ffffffffcg29/bg17/7fffff7g29/abg17/bg10/7ffff",
  "ffff7g37/bg27/bfbefffffeg17/eff7ff7g48/7g29/bg17/7g58/4fffff6g23/dff7ff5ffffffff7g11/7",
  "g151/afeg33/bg11/bfbfffffffffefeg28/bg22/a36fffeg23/abfffff7g23/bffffffeg22/dg17/dg28/",
  "bceffffeg28/efff7g41/7fe6g22/eg15/bg14/3ffffffef7fff7fffeg25/efffafff7feg21/bfffag17/7",
  "fffffef3g451/eg59/efbg21/eg138/dg22/befffffeg22/ecg32/"]

/-- Packed bitset 44 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask44 : Nat := sunMask% [
  "e3f6846fffc4e7f4c4fff4f023ff90f3f08ffffffbf7f19f23f0826bf28ffffff02bf48ff7f5cffffff8ab",
  "ff93f7f0c333ff91bbf195e6f6c77ff6e7e7f6d566f6f566ffd566f6cffffffdf7f7dff6f6c766ffcdffff",
  "d76ef6eff7f7eg13/66f6cd76f6cg19/e6f4cc67f4f022fff022f08ffffffdfff19232f48262f6917bf190",
  "2aff8ff6f5c8f3ff88aaff92f6f0cf77f4c1bff998f2f0d9fbf1dcf6f5ccfefcf8faffd9f3f1dffffffbf7",
  "f7fefaf2cefafaf9fbffd8faf0cffffff8f3ffcffaffdaf6f0e8faf0cbfbf1dfb2f19f2af194e6f5d466f5",
  "fffffff822f19ffffff9f7f1b22ff1922af3917bff90aaf59ff6f5d8f3ff9cfeffdaeef9d032f1bbbbf992",
  "a2f1a42af184e6f5cff7f5f466ffd466f5cffffff9f7f19bbbf99222f38ffbf9922ff98ffffff8f7ff8cef",
  "ffd76ff5c03ff18dbbf998eff0806ff485fff5d4fff4f17fff906ff08ffffffbfff3b66ff09feff2d17ff9",
  "906ffcfffff7f8ffff88efff937ff1d07ff083fff3b9aaf8c8aaf88feefccceffcfceeffd8aaf88ffffffd",
  "fffddfaff8ceaafa89fbf998aaf88ffefdc9fbff98afff9aeefae8baf88ffffff1f3f1fb3bf1d5f7f5dfff",
  "fff137ff9577fddffffff9f7f1933bf19bbbfb99fbf9933bf7bff7f5dg12/777f1d133f193bbf3bg109/b3",
  "f19f3bf3bff7f7ff7ff5ffbbff9f33f19g10/19fbbfbff3ff39f7bf19fbbf99ff7f5dffbff9fbbffff77f1",
  "df33f19fbbf194e6f08f2af0cefeffe577f5f422ff9g14/7f19622f1bffffff57bf19ffffffff6f5cdf3ff",
  "8eaeff9666f2c432f085bbf198aff28cfffa84effec46ff6f13fff902ff28ffffff9fff3966ff6cf2ff281",
  "7ffff02ff38ffff7f9ffff88afff9f6ff2f03ff681bff3b4b3f0923af6b4f6f4d4f6f5ffb2ff9832f09fff",
  "fff9f7f19232f0923af2917bf1903af09ff6f5d8f3ff98baff9276f0dffffff1bbf193f3f593fbf797ffff",
  "d7f7f7fbffff93f3f59ffffffbf7f5dff3f593f3f793fbf593fbf7bff7f5fbf3ffbbfbffd3f7ffd3f3f59f",
  "fffffdbbff957ff5d5fff5d57ff5f17bff913ff1g13/33bfbb3fbf39ffffff13bf19ffff5f9fbff99bbfff",
  "37ff9d1bff1d1fff199b3ff9fffffffe7ffcfeefff0b2ff91bbffbffffff9ffff92a2ff86a2ff8ffbff98f",
  "aff8ff6ffc8fbff8ceefff2efffc0b2fff1bbff92a7f0c12bf0f4e7f5ff67f4f823ff9g12/9ffff9223f08",
  "2a3f29ffffff8abf88ff7f5c8fffff8abff9267ffc43bf481fbf1faeafab9fbfb9eeefeecfefcf8eaff98e",
  "eff8g10/99aeaf88ffafa89fbfb9feafaaffefdc8fbff8ffffffaeef8c8faf889fbf99g109/a6ff8f2aff8",
  "feeffcf66ffff22ff9f26ff8ffffffff7ff9f23ff8f23ff8f7bffdf2afffffeffcff3ff8faaff9f66ffcf3",
  "2ffcfffffd8aafc98fefc9ceeffdffffff9aaff98aefc9ffffff9fffd9aaafc9eeffedffffff9bbff9ffef",
  "df8fbff98beff9ffffff8bafc9bbbfff6eff6f47ff4f4eff4fffffff56ffff66g16/77ff5fffffffdfff5f",
  "47ff4fffff5fcffffffeffff66ff6f47ff5f5fff5fffffff8aaf88eeefeedfffdf8aaffffaaf88ffffff9f",
  "ff99aaafc8aabfa8ffffffffaf88ffeffcdfbff8aaeffbeeefee8baf889bbff9"]

/-- Packed bitset 45 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask45 : Nat := sunMask% [
  "e3f6846fffc4e7f4c4f7f4f023ff90f3f08ffffffbf7f19f23f0826bf28ffffff02bf48ff7f5cffffff8ab",
  "ff93f7f0c333ff91bbf195e6f6c77ff6e7e7f6d566f6f566ffd566f6cffffffdf7f7dff6f6c766ffcdffff",
  "d76ef6eff7f7eg12/766f6c576f6cg19/e6f4c467f4f022fff022f08ffffffdfff19232f48262f6917bf19",
  "02aff8ff6f5c8f3ff88aaff92f6f0cf77f4c1bff998f2f0d9fbf1dcf6f5ccfefcf8f2ffd9f3f1dffffffbf",
  "7f7fef2f2cefafaf9fbffd8faf0cffffff8f3ffcffaffdaf6f0e8faf0cbfbf1dfb2f19f2af194e6f5d466f",
  "5fffffff022f19ffffff9f7f1b22ff1922af3917bff902af59ff6f5d8f3ff9cfeffdaeef9d032f1bbbbf99",
  "2a2f1a42af184e6f5cf77f5f466ffd466f5cffffff9f7f19bbbf99222f38ffbf9922ff98ffffff8f7ff8ce",
  "fffd76ff5c03ff18dbbf990eff0806ff485fff5d4fff4f17fff906ff08ffffffbfff3b66ff09f6ff2d17ff",
  "9906ffcfffff7f8ffff88efff937ff1d07ff083fff3b9aaf8c8aaf88feefccceffcfceeffd8aaf88ffffff",
  "dfffddfaff8ceaafa89fbf998aaf88ffefdc9fbff98afff9aeefae8baf88ffffff1f3f1f33bf1d5f7f5dff",
  "ffff137ff9577fddffffff9f7f19333f19bbbfb99fbf9933bf7bff7f5dg12/777f1d133f193bbf3bg109/b",
  "3f19f3bf3bff7f7ff77f5ffbbff9f33f19g10/19fbbfbff3ff39f7bf19fbbf99ff7f5dffbff9fbbffff77f",
  "1df33f19fbbf194e6f08f2af0cefeffe577f5f422ff9g14/7f19622f1bffffff57bf19ffffffff6f5cdf3f",
  "f8eaeff9666f2c432f085bbf190aff28cfffa84effec46ff6f13fff902ff28ffffff9fff3966ff6cf2ff28",
  "17ffff02ff38ffff7f9ffff88afff9f6ff2f03ff681bff3b4b3f0923af6b4f6f4d4f6f5ff32ff9032f09ff",
  "ffff9f7f19232f0923af2917bf1903af09ff6f5d8f3ff98baff9276f0dffffff1bbf193f3f593fbf797fff",
  "fd7f7f7fbffff93f3f59ffffffbf7f5dff3f593f3f793fbf593fbf7bff7f5fbf3ffbbfbffd3f7ffd3f3f59",
  "ffffffdbbff957ff5d5fff5d57ff5f17bff913ff1g13/33bfbb3fbf39ffffff13bf19ffff5f9fbff99bbff",
  "f37ff9d13ff1d1fff191b3ff9fffffffe7ffcfe6fff0b2ff91b3ffbffffff9ffff92a2ff86a2ff8ffbff90",
  "faff8ff6ffc8fbff8ceefff2efffc0b2fff1bbff92a7f0c12bf0f4e7f5ff67f4f023ff9g12/9f7ff9223f0",
  "8223f29ffffff8abf88ff7f5c8fffff8abff9267ffc43bf481fbf1faeafab9fbfb9eeefeecfefcf8eaff98",
  "eeff8g10/99aeaf88ffafa89fbfb9feafaaffefdc8fbff8ffffffaeef8c8faf889fbf99g109/a6ff8f2aff",
  "8fe6ffcf66ffff22ff9f26ff8ffffffff7ff9f23ff8f23ff8f7bffdf2afffffeffcff3ff8faaff9f66ffcf",
  "32ffcfffffd8aafc98fefc9ceeffdffffff9aaff98aefc9ffffff9fffd9aaafc9eeffedffffff9bbff9ffe",
  "fdf8fbff98beff9ffffff8bafc9bbbfff6eff6f47ff4f4eff4fffffff56ffff66g16/77ff5fffffff57ff5",
  "f47ff4fffff5fcffffffeffff66ff6f47ff5f5fff5fffffff8aaf88eeefeedfffdf8aaffffaaf88ffffff9",
  "fff99aaafc8aabfa8ffffffffaf88ffeffcdfbff8aaeffbeeefee8baf889bbff9"]

/-- Packed bitset 46 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask46 : Nat := sunMask% [
  "ffffeg11/eg17/efffffffbg11/bfffeg25/bg10/ebg65/7g42/7g57/bffffffbffffbg18/bfffffbg132/",
  "bg11/eg17/3g10/bffffbffffff3afffbg31/effff33g34/7ffffff7g22/7eg34/7eg124/bafffffefffeg",
  "19/bg27/ag18/bffffbfbfffbfffffffbg10/bg23/7g17/bffffbfffffffbfffbbg29/7ffffffbg291/bg1",
  "9/bg23/effefffffeeffffeeffffff7fffffffffefffffffbg12/bffea3g22/bg12/33g14/efffffefffff",
  "eg17/eg12/bffffffbfffeffffffbg18/bffffbg234/bbg22/7g29/7bg34/7effff3g15/eg37/bffffbg10",
  "/ebg24/bffffb7ffffe7g24/effeeg65/efffffffefffeg229/affeg29/eg20/eg29/bg11/bg20/effeffe",
  "g14/7g59/effff77g23/effeeg16/efffffffbg11/bbffeeg24/bbfffffefffeg12/"]

/-- Packed bitset 47 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask47 : Nat := sunMask% [
  "g42/bg53/bg108/7g57/bg30/bg558/bg10/bg23/7g17/bffffbg49/bg376/bg12/bg40/bbg335/bg22/7g",
  "30/bg40/bg53/bffffbg385/bg95/bg226/"]

/-- Packed bitset 48 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask48 : Nat := sunMask% [
  "ffffeg11/eg188/7g57/bg493/bg83/bfffbfffffffbg34/7g17/bffffbg341/bg19/bg32/eeffffeeg37/",
  "bg41/bg14/efffffefffffeg30/bg17/bg313/bg40/bg15/eg428/bffeg80/bg11/bg20/eg113/eeg24/bg",
  "12/bg29/bg22/"]

/-- Packed bitset 49 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask49 : Nat := sunMask% [
  "g42/bg53/bg108/7g57/bg30/bg138/bg45/bfffffffbg40/33g100/7g125/bbg76/bg18/bg34/7g17/bff",
  "ffbg42/7ffffffbg291/bg52/eeffffeeg24/bg12/bffeg37/33g335/bg22/7g30/bg34/7fffff3g69/eg3",
  "1/7g33/eeg307/bg95/bg226/"]

/-- Packed bitset 50 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask50 : Nat := sunMask% [
  "g162/7g42/7g57/bg169/bg11/eg33/bffffff3ag40/33g227/bfffffefffeg85/bg34/7g17/bffffbg12/",
  "bg29/7ffffffbg291/bg46/efffffefffffeeg37/bffeg38/3g14/efffffefffffeg331/7g29/7bg34/7ef",
  "fffbg15/eg53/eg37/7g102/efffeg229/bffeg50/eg41/bg226/"]

/-- Packed bitset 51 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask51 : Nat := sunMask% [
  "febffffefffefeff7effff7ff7g20/7ffffffff6bg20/eg11/bfffffef3g12/efffffffef7f7feffeefeg2",
  "3/7fffffff777g17/7g16/e6f6ff76g23/6f6eff7f6f3f3g19/7bffffffbfafef3fff7fffffffff6ffefff",
  "fffffbffb7fff6fff7f6ffffffbffafefffffffff6g29/7f7g45/7f7fffafffffbffffbg10/7f7f7f77g22",
  "/bf7f7bfffffff7ffff3fbffbffffffff7g21/33bf7g119/efffffefffff7f7fff6f3g17/bfff7g11/ef3g",
  "29/7fffffbfff6ffffffffaafeffeefeg11/eg32/eafefbfbffbg11/eg11/bffefeefbafefffffffffbfff",
  "ffffff7f7f7fffffff33fffbg12/bffffbg12/bfbg11/7g21/bbbfffffbf7bg234/77ff7ffbfffbg16/7bg",
  "12/7fff7bg24/7fff7f77ff7ffffffbfeffefffffeefeffeef6ff6ff3fffbg17/bfffffff6ffeg30/bffff",
  "eff3ffefffff7bfbffefffffef7f6fef7f6ffffbfffbg12/bf7ffbffffff37afef3ffffbffffffffeg11/a",
  "fff7f6feg12/bg109/bbg16/7ff7f3fbffbg24/3g31/bfff7fffff3bff7ffffffbg13/efffffeefff7f3g1",
  "5/bg11/7e3g33/7effffbbffffffbfffffffefffffffff7f7fff7f6fff7g29/7feg15/7ffeg22/6fffffff",
  "febfeg19/bfbffbg17/bffffffffbg20/eg26/bffbg217/aafeffffffffeefffffffffbbbg28/eg18/eg14",
  "/bffffffbbefefffbffffeffefffffef7fff7fffffff7g39/7g26/effef7fff7fffff7fffffffffefeefee",
  "feefffffffbbg15/bg12/effeg15/effeffffffffeg17/bfff"]

/-- Packed bitset 52 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask52 : Nat := sunMask% [
  "g11/eg44/bg105/777g35/6ffff76g23/7g11/7g20/bffffffffbg29/bg11/7g23/eg29/7g47/7g11/bg32",
  "8/abffffeeg47/bg40/bg34/7g17/bffffbg50/bfffffbg284/bg43/effefffffeeffffeeg37/eg41/bg14",
  "/efffffefffefeg27/7ffbffffffbfbfffbffffbg20/bg293/3g33/7effffbg15/eg21/7g29/7g376/abfe",
  "ffffffffeeg81/bbefffffbg13/eg80/eg29/eefeeg24/bg61/bfff"]

/-- Packed bitset 53 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask53 : Nat := sunMask% [
  "fefffffefffffeg81/efbg102/7fffff7g23/6g11/7g20/bg38/bg11/7g101/7g29/7g310/efffffeg89/b",
  "bg33/7g17/bg53/bg274/bg42/7g16/bfeffefffffeffeffeg30/bg49/bffeg17/efffefeg27/7g41/efff",
  "ffeg209/bg10/bfffffffffbg42/bg47/7effffbbffffffbfffffffeg21/7g82/effeg320/eefeffffffff",
  "eeg83/efefffbg119/effffeefeg69/eg17/bfff"]

/-- Packed bitset 54 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask54 : Nat := sunMask% [
  "g95/eg67/7g38/7ff7g57/bg154/7g14/bg40/bffffbfffffff7fffffffffbg30/b3g227/bfffffeg89/bg",
  "34/7g17/bffffbg12/bg35/bbffffffff7g263/7g17/7bg24/7fff7g14/effefffffeffeffeg30/bffffff",
  "f6ffeg35/eff3g14/efffffefffffeg331/7g29/7g35/7effffbg15/eg11/7g41/eg50/eg323/affeg92/b",
  "g131/effeg41/eg49/"]

/-- Packed bitset 55 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask55 : Nat := sunMask% [
  "fffffffefffefeffffffff7ff7g69/efbg20/ef7f7feffeefeg23/7fffffffff7g35/6f6fff6g23/6fffff",
  "ffff3f7g20/bffffffffeg41/7g23/7g29/7f7g73/7f7ffff7g206/eg11/7f3g17/bfff7g13/3g29/7ffff",
  "fbfff7g14/eefeg11/eg35/efbffffbg26/efeefbeg23/7fffffffff77g16/bffffbg12/bg35/bffffffff",
  "f7bg235/7fffffffffbg17/bg17/bg52/effeffeffefffffbfffbg17/bfffffffeffeg35/effbfffffffff",
  "bg10/efffefefffeg327/7g17/bg11/7f7g33/7fffffbg31/7f6fff7g29/7feg41/7g31/bffffbg308/eg8",
  "3/eg125/efeffeefeffffffffbg29/effeg49/"]

/-- Packed bitset 56 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask56 : Nat := sunMask% [
  "dfff7dfffffdg12/1g17/bfffdfffffff3g35/3fff7dg12/dg15/eg25/dffffdffffff76ffffdg33/eff7g",
  "57/9fffffff6g22/9ffff9g137/9fffffdfeg32/dbffffff32ffffdffffdg30/13g34/dg30/eg22/dg11/7",
  "eg124/bffffffafffag47/eg18/bg11/befffefbg14/7g19/5g17/9fff7bg12/9fffd9g24/7ffffffbffdf",
  "ffff7g217/dfffcafaffeeg17/bg16/dg13/dfffdbg12/dffffag10/eeg12/bfff6fffffefffffefffffff",
  "bg17/bg12/7ffff3g30/eff6ff7g10/dfff4fffffefffff6g29/dg17/7g13/9g11/bfff6g11/7fffff5dg4",
  "0/7g17/ddg155/bfffffffeg10/3ffffbg17/bffffff7bfffffffffbg24/7effff3g16/cg10/7g30/dg10/",
  "eg37/7g24/effefffffffdg33/eeg31/effdedfffdg227/cdg40/ddfffffffeg41/bg226/"]

/-- Packed bitset 57 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask57 : Nat := sunMask% [
  "ffff7g19/7g17/bg11/3g35/7fff7g68/eg41/7g88/bg150/eg40/3ag40/33g65/eg34/7eg131/efffeg47",
  "/eg18/bg16/efbg14/7g19/7g17/bg17/bg29/7ffffffbffffffff7g246/bg35/bg17/bg28/7g11/eg25/b",
  "g17/bg30/eff7ff7g26/eg320/eg10/3ffffbg24/7bfffffffffbg24/7effff3g27/7g41/eg37/7g24/eff",
  "eg41/eeg31/efffeg325/bg226/"]

/-- Packed bitset 58 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask58 : Nat := sunMask% [
  "ffff7g19/7g17/bg11/3g35/7g72/7g41/7g57/bg30/bffffbg145/eg33/bfffffff2g40/33g65/eg34/7e",
  "g131/efffeg66/bg12/efffefbg14/7g19/7g17/bffffbg12/bg29/7ffffffbffffffff7g246/bg35/bg52",
  "/efffffeg38/7g35/eff6ff7g20/efffffeg320/eg10/7ffffbg17/bffffff7bfffffffffbg24/7effff3g",
  "27/7g41/eg37/7g24/effeg41/eg32/efffeg325/bg226/"]

/-- Packed bitset 59 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask59 : Nat := sunMask% [
  "ffff7g19/5g17/bfffdfffffff3g35/7fff7g68/6g41/7g88/bffff9g137/dfffffdg34/dg13/dffffdg66",
  "/dg53/dg11/7eg131/efffeg47/eg31/efffeg16/7g19/7g35/bfffd9g24/7ffffffbffdfffff7g217/dff",
  "fdffbg38/dg18/bg12/dffffbg66/bg12/7ffffbg33/7ff7g10/dfffdg11/eg29/dg31/dg33/5dg40/7g17",
  "/ddg163/eg10/7g30/bfffffffffbg24/7effff3g27/7g41/eg37/7g24/effeg41/eeg31/efffedfffdg32",
  "0/bg226/"]

/-- Packed bitset 60 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask60 : Nat := sunMask% [
  "dfff7dg36/bfffdfffffff3g35/7fff7g60/dfffffff6g38/eg60/9g30/bffff9g137/9fffffdg34/dbg12",
  "/dffffdg66/dg53/dg11/7eg131/efffeg47/eg31/efffeg16/7g19/7g17/9fff7bg12/bfffddg24/7g15/",
  "7g222/bfbg57/bg17/bg79/7g38/7g13/dfff5g11/eg29/dg17/7g13/dg27/7fffff5dg40/7g17/ddg163/",
  "eg10/7g22/bffffff7bfffffffffbg24/7eg74/eg62/effeg41/eeg31/effdeg275/dg276/"]

/-- Packed bitset 61 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask61 : Nat := sunMask% [
  "7fff7aeffffeg10/7fe3ffffff7f3bffffffff7fbfffffff77ff3fffffff6fff7eg18/7ffffe737ffbffff",
  "ff7f7fffffffee7f7fefff6f6fffffffffef6effffffff7f7ffffffff6g10/7fef6eg22/6ff76ffeg19/e6",
  "g32/bffffffe6efffffffff6feffeg26/7ffeffffffeg11/ef7fffffffffefffffff7f3fffffffbfff7g13",
  "/bfffffefff7eg24/effffeffffffff7ffbffefff6f7g15/ef6g11/7fbbg10/bfbffffbg32/6fbbffffff6",
  "fff7fffeffffeefffffff7fefffffe66f7g19/77ff7fffffff6g23/7eff7fefff7fffffffefff6fefffeg1",
  "1/7f3fffffag11/bfff3g11/3f3fffbg25/7fffff2fff7fffffbfffffefeeefeg11/efffffffbbffbbg18/",
  "efffafbfffbbg24/eeffeefbefbfffffffff7f7fffffff7f7fffffffff337ffff7g10/bf7f7bg12/bfffff",
  "7fff7g19/7fffffbbfffbfbff7g111/7f7bffffffff7g14/bf77f7g11/3bfffffff7ff3ff7ff3bg28/7ff7",
  "7fbbffffbbffffeafeefeeffefffff7ffff26ffbg14/7g16/7ffbbg25/effeff37ffbfbffbfffffefffffe",
  "ffeffeg12/bffffag12/bfffffffeffag12/eg19/effeffffffbfffffbffffefefefefefefefffefffffff",
  "ffefefeg26/7ffffefefeg266/e7fffffffff7ffffbbffffbffffffbffffbffffff7bfffffffffbefeffeg",
  "18/6efffeaffffffbfffbff7ffeffffffff7fffffffffef7g31/6fffffffefffeeg24/efff7effffffefff",
  "ebg14/efefaeeffbfeeg23/efafbffffbg24/eeffeebfffbbg226/efffffffffeg16/aeffbg19/effeg38/",
  "beffbg120/eeefeeeeefefffffffbbfffffbffbg19/bbffbg37/abefbeffffff"]

/-- Packed bitset 62 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask62 : Nat := sunMask% [
  "g22/7g95/efffffefffff7g32/7g38/6ff7g57/bfffffff7g98/7g108/bg283/effeg11/eg35/eg32/effe",
  "efbg34/7g17/bfff7bg12/bg29/7fffffbbffffffff7g246/bg35/bg31/3g20/effeffeg74/effeg23/eff",
  "fffeg320/eg10/7g29/7bg34/7effffbg69/eg107/eg32/efffeg283/eg41/bg226/"]

/-- Packed bitset 63 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask63 : Nat := sunMask% [
  "g22/7ff3g71/bg20/ef7f7fffffefeg21/7f7g21/ef6g23/6fff6g22/e7g39/eg43/7g21/eg29/bfff7g23",
  "/7g25/eg23/6f7g83/eg127/eg11/7g19/bfff7g13/3g29/7fffff2fff7g129/7fffffffff33g16/bg17/b",
  "fffffffff7g25/bbffffffff7g237/7fffff7g70/b7g19/effeffeg38/eg35/effeg19/efefefefefeg51/",
  "efeg266/e7g27/bg11/7bg12/eg21/6fffffag35/eg33/eg11/eg29/7g27/efffbeg30/eg281/eg40/effe",
  "g39/eg123/eeefefeeefeffffffffbg82/"]

/-- Packed bitset 64 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask64 : Nat := sunMask% [
  "7fff7g17/7g11/7g19/7g35/7g17/7g10/eg10/7g11/6g20/6g38/6ff7g23/eg33/bfffffff6g86/7fffff",
  "ffbfff7g13/bg52/bg41/bg60/7g30/6g22/77g34/7eg20/eg37/bg17/bg54/eg14/eg35/eg32/effeeg36",
  "/7ffffff7g10/bfff7bg12/bfffff7fff7g19/7fffffbbffffffff7g113/7bg23/bf7ff7g11/7bg17/bg28",
  "/7ff7g15/afffffeg17/bg35/bg31/3g122/eg11/eg320/eg10/7ffffbbffffbffffffbffffbffffff7bff",
  "fffffffbfffffeg18/7fffffbg16/eg52/eg71/effffffffeg26/eg32/efffeg259/bfffbg19/eg41/bg22",
  "6/"]

/-- Packed bitset 65 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask65 : Nat := sunMask% [
  "g22/7g11/3g11/bg11/3g59/eg11/7g11/6g11/7ffffffffeg38/6g26/eg40/eg95/bfff7g73/7g209/eg1",
  "5/7fffffffag27/3f3g29/7g149/33fffff7g10/bg17/bfffffffff7g25/bffffffbff7g140/7ff7g11/3g",
  "11/bg35/7fffffbfffffbg26/2g65/eg11/bg38/bg79/efffefefffeg17/eg302/eg16/bg11/bg11/7bg34",
  "/7fffffbffffffbg62/6g11/eg25/eg35/befffffeg26/bg32/effeg284/eg268/"]

/-- Packed bitset 66 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask66 : Nat := sunMask% [
  "feeefff2223ff2f63ff2627ff222bff6233ffffffff22f3ff222fffaa63ff2f23ff7667ffbfabfffffffff",
  "a23ff262fffa223ffaa23feeeeef66666f7f777f66666f6e66ef7e666fffffff66666fff77ffff66ff6666",
  "6ff6666ffeeeefffffffffe66f6f666ffe667f6e666feeeeff62227f22667fe2f2ff2222g14/22f27fa332",
  "ffefeeff22627fff667faaaag10/a6ff6ff67f2a227faaabffefeeffaf223faf26ffef62ffef22bg13/af6",
  "23fefa2ffef667faf2a3fff667fafafbg13/af233fafaf7faf2a3feffeefffffff6f766f7ff66fef66ef6f",
  "666fffffff6fee6f6ff6ffff676f6f666fff777g15/ee6fefeeef7f6e6f7f66ffeeeefff262af22f6af62e",
  "2ef2362af7666efffffff2222aff2a2ff3a27af6222aff66fefaffaafffffffffafaf22a2ef2ff2bfaaaea",
  "feeeeefa2222faaaeaf62e27f2223af26322fffffff22222f22a2ff6a263f22232ff66e6faaaaaffffffff",
  "fa22f223fafaaf22f2a2f2feeefef22222fffffff6a626f2266af37333fffffff32622fffffff6a262faaa",
  "aafffffffaabaafffffffffa62f63222ffaaaaf2a222ffeeeef22f62ff26f2f62e66f22f6af27262ffffff",
  "faaaeafffffff2f262f22262ff6666feeeeeg10/6ffaaaeaf2a6e2f6a262fffeeeff322fffbaeaff3f26ff",
  "322afffa22ffffffff3222ff323fffb262ff7322ff7666ffbaaafffffffffb22ff7666ffbf23ffb222feee",
  "fef333b3fffffff62fa6fa22aaf362f2fffffff223a2f2a2aff6a2e2f222a2ff66e6fbbbbbfffffffffaaa",
  "f223a2f2a2aaf2a3b2fffffffa2263f2f263f62666f6f26af26262fffffff22262f3337ff2f262f26262ff",
  "fffffaaefbg11/2f26262f2a666ffa262ffeefeffaafaffaafaffaeffffbbfbffeafaffffffffaffaffeef",
  "fffaafafffbffffeefeffbbfafffffffffafaffaafaffaafaffaafffefeeef6fa2ef622fef6a62fff2f2ef",
  "662fefffffff6232ef6262ffffffff623ffff666efffaaefffffffffa2efffffff6a22ff6a22effeefef22",
  "26ff62266f62626fbaaaef26226fffffff22266ff322ffeeeeef26226fffffffaabfefffffffffaaef2222",
  "6f2a226f2e226feeeeef26f62fffffff62626f2a26af26222g13/2222ff2aae6ffffffff6666faaaeaffff",
  "fffffa22f22f23f2a222faa232fffffff2b2f2ffa2f7f7a6f7fffffffbf3fbfffffffaaafaf2e6fff6a3f2",
  "fbbffbffeefefaaefafffffffffef6f2b2f2f2a3f2f2a2f2fefeeffaf2b6fff266fef6f6faf22efaf227ff",
  "fffffef2affaf22ffaf266faf2a6fff6f6fafaaeg11/6fff3fffaf226fafabefeeeeefffffff22262f626f",
  "6f226eaffe263fffffff2326af22a6ff6a263ffffffffe667feeeeefffffffffa62f33373f3b373f2a262g",
  "224/2222ff2266ff6666ff222ag14/6226ff222fffe2f2fff333ff6676ffaafag10/33ffffffffa222ffa2",
  "22g109/eeefff6222af6227af6262efffffff66a3afffffff6366af62f2ff6a26af6666effffffffeeeeff",
  "fffffffa2af66f6ffffffff7f3fff"]

/-- Packed bitset 67 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask67 : Nat := sunMask% [
  "feeffff66ffffeffffffef7ff33fbg14/33f3g20/76g17/efbffe6ffffaff3g13/777f7f7f7ffff77f7g20",
  "/77f7g13/7f7ffff77f7g21/7f7fff7fff7fff7ffeefffffefff7e6ffff2ffff373g15/bg17/3fffffff6g",
  "17/afff7ffffffe7fffbbffffffefffff7g11/6g21/bf6g17/3fffff6g23/6fffbfafffbfbfbg13/7f7fff",
  "ffff7g23/7g21/7f7g27/7f7f7ffffffefffff66fff7effeffaffff777g15/b22fag13/7f3g23/afaf7eef",
  "ef3fffbfbbfffffeffeff6ff6fffffeff2ff7f73ffbg14/2ff3g13/7ffffff7ff6g17/af7ffffffaff3ffb",
  "ffbg115/77ff6fff6feff3ef6f33ffbg13/bbafeg13/bfbffff7ef6g21/efef3f6f2f7bff3g110/eefef7f",
  "7f7ffffffff6ff6ff77g16/6ff6g15/7fffffefeg15/efef7e7f6f7f6fef7fff7g110/eefeffeefeffeffe",
  "ffaeffffbffbg17/ag21/eg17/bfbfffefeffaafaffbbg11/efeffe7fefff6g22/67feg15/7ffff7efeg15",
  "/efeg128/eefff76ffeg13/3fbg40/7ff7g15/afef7eg10/bg11/7f6f6ffffffffa6f7g19/baefeg13/bff",
  "fffffefeg17/ef7fef6fbaff6f3bbf7fffefffff6f6fffefffff6f6fff7g17/eg23/6f6g17/efffffffffe",
  "feffffffffeffeg14/77f7f377fbg13/bg25/7f7g15/bfaf7f7f7f3f3f3g231/efeffeefeffeefeg20/eef",
  "eg50/eefeffbg119/eefeffeefeffbg23/befag39/afag15/bfff"]

/-- Packed bitset 68 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask68 : Nat := sunMask% [
  "fefffffefffffeffffffff7ff7g17/3ff3g41/bffefffffbg17/77f7g32/7ff7g45/7f7fff7g21/7f6ffff",
  "fffff3f3g59/afff7fffffff7g11/efffff7g11/6g71/7fffbg23/7f7fffffff7g23/7g53/7g119/efffff",
  "6fffffefffff7f7g21/3g41/af7fffffffff3g121/7fff6fff6fefffefef3bg16/bbg52/bf6f3ffbff3g32",
  "6/effefffffeffeffeffeg26/bg41/bfffffeffaffag17/effeffefff6g22/77g41/efeg128/eeffff6g16",
  "/3fbg59/bfff7eg22/7f6g10/e6g21/bbg46/7fefffbafffffbbg29/7g82/effeg14/77f7f777g63/7f7f7",
  "g242/eefeg80/eefeffbg120/effffeefeg26/bffbg39/afag15/bfff"]

/-- Packed bitset 69 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask69 : Nat := sunMask% [
  "ffffffffeg11/ef7fffbg17/3f3g21/6g19/bg11/bg14/77f7g32/7ff7g20/77f7g21/7f7g141/6g23/6g2",
  "3/6g27/bfffffbg17/7f7fffffff7g23/7g21/7f7g152/6ff6fffffeff2ff7f73g17/2ff3g20/7ff6g17/a",
  "f7ffffffaffbffbg118/7fff6fff6fefffefffbg17/bfafeg21/eg23/efefbfefaf7g121/7f7ffffffff6f",
  "f7fff7g16/6ff7g39/efefff7f7fffefef7g120/eefefffffeffaeffffbg20/ag21/eg17/bfbfffeffffae",
  "fag17/efffffefffeg22/67feg20/7ffeg152/6g16/3fbg59/bfff7eg10/bg11/7f6f7ffffffffb7g21/ba",
  "efeg45/ef6ffaffef3g31/7g41/7g377/efeffeeg25/eg50/eeffffbg120/efefffefeg26/bffag39/afag",
  "19/"]

/-- Packed bitset 70 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask70 : Nat := sunMask% [
  "fffffff6fffffeffffffff7ff3g18/bf3g44/eg22/77ff7f7f7g31/7g21/7f7g21/7f7fff7g22/e7ffffff",
  "fff3f3g41/7g17/bg11/7fffbbg46/bf7g23/6g29/afffffbg15/7f7fffffff7g23/7g21/7f7g29/7f7g12",
  "3/6g11/7f7g21/3g43/7fffffffff7g129/6fefffef6f3g17/bfbg25/6g21/efef3f6f2f7fff3g335/effe",
  "ffeffffffffbg68/efffffeffbg14/efff7fefff7g23/7g23/efeg15/eg136/7g16/3g45/7g15/bfff7g11",
  "/bg25/7g21/bg25/eg21/7fffffbfffff3fbg25/6fff7g41/7f6g29/eg26/77f7fbg17/bg25/7f7g19/7f7",
  "f7g242/eeg83/efeg123/efeffeefeg29/bg39/eg21/"]

/-- Packed bitset 71 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask71 : Nat := sunMask% [
  "g115/77f7ffffffff77g25/7g21/7f7g21/7f7fff7g21/7f7fffffffff3f3g15/bg25/7g17/bg11/7fffbb",
  "g46/bg79/7g53/7g29/7fff7g12/66g10/bfffff7g60/eg16/bg20/eff7ffff77g20/3g41/af7fffffffff",
  "3g121/7fff6fff6fefffefffbg17/bfafeg21/eg27/3f6f2f7g121/7g83/7fff7f6fff7g121/efefffffef",
  "fbeffffbg20/eg21/eg29/efeffbbg11/efefffffefff7g23/7feg23/eg151/77ffeg13/3g61/bfff7g11/",
  "bg24/b7g21/bfeg23/eg33/3fbg11/7g17/7g41/7g58/7g22/bg27/7g15/bfef7fff7f3fff3g231/efefff",
  "efeg81/efeg123/efefffefeg69/afag19/"]

/-- Packed bitset 72 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask72 : Nat := sunMask% [
  "g115/77f7ffffffff777g21/7f77g20/7777g16/7ffff7f7fffffff7f77g122/bff7ffff77ffff37g16/77",
  "fffff7g16/77ffbfffbg13/bf3fbfbfffffbf3g17/77fffff7g24/7ffff7g16/777g44/66ffff3f6fff2e2",
  "fffffbg15/666fffef6g15/eeffffffag10/affff7bffffffafffefefffffffff66f7febbefff2e2ff7b33",
  "bg14/2623feeg17/6ee6ffeaaafffffffffafaf7f3fbfeafabffa2g117/6ffe7fff6fffffe6ffbff7bg15/",
  "bg23/efffffeeg11/effffffffbfeeaf7ff6g10/7efffbbefff3f2fffb33bg14/7777ff7f7g15/7766ffff",
  "eag10/2afff7f7ffbfaffff76g10/7g10/6ffffff7g15/e67efffffeg38/777fffefeeff6e7g118/eeg10/",
  "beffffbffbg17/bg20/eefefffbg11/bfbfffbffffeefafffag11/effff7fffffaf3fffbf3g15/233eff6e",
  "g23/abeg10/3fffffffffaebfffa6bfffffffffefffffbbefffafag21/bbffffffeg21/ebfefffffffffba",
  "effbbffffffaeffebfffffffff66feg14/3f77g20/6feeg15/eeeefbeefefffffffffb3ff37ff7fffffffe",
  "ef3ffffffff6f6f7fff6ffffbg22/eaafef7eeg21/bfffeg14/b3f7feaffef2f2g11/7fffffb7ffffffffb",
  "fb3g16/7g23/7fffbffbg16/3ffffffbffffbbg21/2g22/e3bg22/ef67g15/b6afb3bf3fbbffbfaag227/e",
  "efffff6ffffe6fffff7fbg20/eg18/6f7ffeefbg11/bffffffffeeffffa6g117/6e6efffffffffa7eg20/e",
  "bfeff6ef6g21/eefefffffffffe2ag19/"]

/-- Packed bitset 73 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask73 : Nat := sunMask% [
  "g115/7ff7g32/7ff7g23/7g23/7g133/bg59/bfffbg19/bfffffbg51/7g23/7g56/ag23/eg42/ag28/6ff7",
  "ffffffffaffff7bffbg14/2ff3ffeg20/6fffffag11/af7ffffffaffbffbg118/7fff7g13/bfffbg15/bg2",
  "9/eg21/bfefaf7g24/7ffffffffbg14/7ff7g29/bg17/7ffbg29/eg23/6g47/7ffffffefff7g120/eeg10/",
  "bfffffbffbg17/bg27/bg22/eefag15/eg34/6ffeff6eg23/eg147/76g16/3g25/eg21/beefeg13/77ff7g",
  "19/7fff7g33/efef7feg21/bfffeg17/7fffffef3g444/eefffffeffffeg29/eg23/eeg22/eeffffbg120/",
  "eg34/bfffffeg23/eeg11/eg21/"]

/-- Packed bitset 74 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask74 : Nat := sunMask% [
  "g336/bg59/bfffbg17/bfffffffbg128/efffffbfffffbg17/efffffeg23/ag10/ag36/efffffbg23/2g29",
  "/ag14/7g131/7fff7g33/bg30/eg26/7ff7g23/bfffffbbg16/77ffff7g24/bg10/bffffff7g58/efffffe",
  "g38/7g11/7g141/bg45/bg17/bg36/bg22/b3efffeg23/abg11/bg17/bg23/bg29/eg22/bfeg15/bg21/7g",
  "65/bfefeg10/bffbg14/3ffffffff7fff7g37/7feg21/bfffeg17/7fffffff3g19/b7g11/bg47/bg16/bg3",
  "53/eg59/efbg11/bg172/efffffeg22/eg33/"]

/-- Packed bitset 75 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask75 : Nat := sunMask% [
  "g115/77f7ffffffff77g25/7g21/7f7g21/7f7fffffff7f7g123/bg109/7g53/7g46/66g10/3g24/6g41/e",
  "ffff7g11/eg17/bfffff3ffff7g65/7fffffeg125/7fff7fff6fffffefffbfffbg15/bg23/eg27/bfefaf7",
  "g18/bfffffbfffffbffbg17/7g23/7g17/afffff7g21/7g17/7g69/efefff6e7g118/eeg10/beffffbffbg",
  "39/eg29/efefffag11/eg35/7fefffeg47/effffe6g117/67g18/7g41/efeg15/bfff77ff7fffffffeeg10",
  "/6f6f7ffffffffbg22/efefef7feg41/7f7fffffef2g13/7g59/7g58/3g22/eg27/7g15/bfafffffffbfff",
  "bfaag227/eefffffefffffeg77/efffffeg117/efeg33/eg43/eg21/"]

/-- Packed bitset 76 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask76 : Nat := sunMask% [
  "g336/bg63/bg25/bg120/7g11/bg66/effff7g29/bbffffbeg23/eg23/effffeg16/7g13/ag117/7fff7ff",
  "fffffffefffbfffbg15/bg23/eg33/7g24/bffffffffbg17/7g23/6fffffag11/efffff7g115/6g132/bef",
  "fffbffbg39/efefffbg29/ag47/bfefffeg23/afeg27/eg22/bg53/ebfeg27/bfffffffff77g60/efeffee",
  "feg13/77ff7g19/7fff7g37/7feg25/eg17/7fffffff2g19/bfffffffffbg79/bg341/efffffefffffffbg",
  "39/effffeefbg11/bg15/eg130/bg28/7g24/eeg11/eg21/"]

/-- Packed bitset 77 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask77 : Nat := sunMask% [
  "fffffff77g10/7ff7g21/3f3ffffffffbbf3fffffffff7f7g27/3g15/76ff6f7f7ffff76f6ffeeg17/6f6f",
  "ffffffff7fff77ffffff7f6g21/6f6fff6g15/eefffffe7fffffffff2f3g19/7fffffffefffff33ffffff7",
  "g29/7ffffabg13/7feg29/bfff3g23/7g25/eg23/7f7g53/7g29/7g16/66feffeffeff7ffeff76g28/a2fa",
  "ffbffffffefeg20/effeffffffffabfffffffffefffefffffefffff7g19/afff2fffffff6fff3f3g29/7ff",
  "fffafff2g129/7fefffef6f3g17/bfafag13/bfbfffffef6g21/efef3fff2fff2g119/7f7g14/bbg15/aff",
  "f2fffffff6aff2ff3bfffffefeg20/e7f6f2f2faffb3g17/eg11/ag17/bg11/efffffbg28/eg11/aag11/e",
  "feffeffefffeffffbg20/effffffffaeg11/efeg20/eefefffafeffaafffffffffefefefef6fefff7ffff7",
  "g16/ef7feg13/77ffffff6feg25/7f7fffff7g117/67ff6ffffffff76f6g31/6fef6fffffffff6f6g19/6e",
  "ffff6f6f6ffeg17/effffff7g21/afafffffffff6a3fffbbffffffeg27/2ffffffe2g13/7fffefffffffff",
  "efeg15/efefffffffffefef6fffffffffef6g49/eeefeff76f6fbeeg15/afffafffffff6e2fbfffffffff6",
  "f7g19/7f7f7f3f7f3g230/eeffffeeg11/bg28/eafeg39/afefffag117/eeefffeeefefffefeg19/efefef",
  "fffffffaffag49/"]

/-- Packed bitset 78 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask78 : Nat := sunMask% [
  "fffffff7g14/7g23/bffffffffbff3g55/77ff7f7f7ffff77f7g21/7f7g45/7f7fff7g22/e7fffffffff2f",
  "7g19/7fffffffefffff3fffffff7g29/7ffffbg14/7feg29/bfff7g23/7g25/eg23/7f7g53/7g29/7g127/",
  "eg11/7g19/bfff3g11/3f3g29/7fffffafff6g129/7fffffffff3g17/bg17/bfffffffff7g25/bg129/7g3",
  "5/7g11/7g33/7f7fff7g112/bg12/efeffeffefffeg34/eeg11/eg23/efefffefeg13/efefefefffeg43/7",
  "fffffffefeg151/77ff7ffffffff7ff7g31/7fff7g31/7g30/effffff7g21/bg11/6ag12/eg27/ag21/7g1",
  "3/eg33/6g11/eg57/efffbeeg29/efbg273/effffeeg40/eefeg39/efeg121/eeefffeeefeg91/"]

/-- Packed bitset 79 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask79 : Nat := sunMask% [
  "fffffff77g46/bbf3fffffffff7f7g27/3g123/efffffff7g11/3g19/7g13/3fffffff7g34/abg45/bfffb",
  "g75/7g53/7g29/7g17/6g16/76g28/bffbg44/ag20/eg25/afff3g11/3f7g29/7fffffafff3g129/7fefff",
  "efffbg17/bfafeg13/bfffffffeg27/3fff2g123/7g45/7g13/eg23/7fff6f6g125/efffffffefffeffffb",
  "g29/bg12/eg29/afeffaafffffffffefefffefffeg29/eg13/7fffffffefeg25/7g125/67ff7ffffffff76",
  "g33/7fff7fffffffffefeg19/7g12/eg46/afefffffffff7b3fffbfffffffeg27/3fffffffbg13/7g13/eg",
  "17/eg15/7g11/6g56/77ffffeg16/ag13/3fbfffffffff7f7g25/3f7f3g230/eefffffeg83/efefffeg117",
  "/efefffefefeg25/efeg63/"]

/-- Packed bitset 80 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask80 : Nat := sunMask% [
  "g22/7g21/7fbffffffffbff3g56/effeg11/eg47/eg50/e7g31/7fffffffeg13/7g34/bg14/7g31/bfff7g",
  "73/7f7g83/7g19/efffffeg53/eg20/effeffffffffbg10/eg15/7g35/3f7g29/7fffffffffeg129/7g27/",
  "bg27/7g25/bg129/7g35/bg11/3g35/7fff7fbg98/eg11/bg118/efffefefffeffffffff7g196/77ff7fff",
  "fffff77f6g31/6fff7fffffffff7f6g19/6fffff6f7feg20/effffff7g21/bg11/6ag40/bg21/7g47/6g11",
  "/eg56/77f7ffeg29/effbfffffffff7f7g25/bfffbg236/eg41/eg166/eeffffeeffeg38/bffbg49/"]

/-- Packed bitset 81 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask81 : Nat := sunMask% [
  "fffffff77f7fffffffff7g29/7ffffbbf3fffffffff7f7g20/7ffffffbf3g121/777f7f2b7ffffffefffff",
  "ag14/effa7fff7effffffff367affff7f7ffefeg20/7fffffaabbg14/bg109/7g33/7g13/7fffff7g33/7f",
  "7g10/66g10/7effff7g18/2fbffffffffbffbffa2fffff6g22/7g11/eg18/befff7eeg20/ef6affffffff7",
  "f3fff76abfffffffffefag14/7f7fffaffffffeag117/7ffe7fff6fafffeeffbffeag16/eefffffffbfffb",
  "fbfeeffffefffffeeeg19/3fff2f7f2efffffffff7fefffbfeaffffefff3fbeg16/e6ffffffffbff3ffffa",
  "fffffe6ffffeag17/7fffff3g15/7g16/7fbg17/afffffeff7f3g11/6eg26/2fafff3e3bg117/eefffffef",
  "efffeffffbffbg26/bg12/efeg27/afefffafffffffff6fefffe76fefff7ffff6g18/7fefff6fffffffff7",
  "6ffffffefefffefeg19/7feffffe6g16/baeefffeefffffaeg15/bfffffeefffffffffeeefffffffffebfe",
  "g26/eaaffffffff67feg10/7ffffefeg22/7fff7g13/eeeffeeeeg13/77ff7fffffffeeg10/7f7g33/efaf",
  "ff7f6fff7bbfffbbffffffefffbfeg17/7fffffffff3g13/7f7fffbeffffffffag17/efbeffff7effff7f7",
  "fffbbffff7f7fbffag20/efffffefbbg14/77fffff7fffffefeeg13/eg11/7bff3g10/e7g25/3fff3faabg",
  "226/eeeffffeeefffeffffffbg35/bfffffffffeefeg21/efefffeag116/6f6eff6f2ffffffeg20/ef6eff",
  "7fffff7f7fff7f6eg10/eg15/7g17/"]

/-- Packed bitset 82 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask82 : Nat := sunMask% [
  "g228/7b7g31/7g21/7g33/bbbg15/bg109/7g33/7g19/7g46/77g10/7g48/6g22/7g11/eg23/7g70/7ffff",
  "fag125/7fff7fff7fafffefffbg21/eg21/eg27/3fff2f7g12/7ffffffffag29/6g23/6g23/7fffff7g15/",
  "7g87/6fefff7g129/efffeffffbg42/efeg27/efefffag16/77fefff7ffffeg18/7fefffeg47/efffff7g1",
  "17/77g17/eg24/7g17/efeg19/77g11/eg10/7f7g35/afff7f6g17/eg33/3g13/7g15/eg25/7g17/7g58/7",
  "fffffeg44/7g25/3fff3fbbbg233/eg83/efffffeg119/7fff6f2g29/7fff7g59/"]

/-- Packed bitset 83 in the quad geo2r10neg z certificate. -/
noncomputable def certificateQuadGeo2R10NegZMask83 : Nat := sunMask% [
  "g228/bg89/bbbg15/bg143/7g66/7g60/eg22/7g30/bfffffeg23/eg28/eg16/7g13/ag117/7fff7fffefb",
  "fffefffbfffbg39/eg33/7g12/7ffffffffag29/6g23/6fffffag17/7g115/7g129/efffeffffbffbg39/e",
  "feg33/ag16/7ffeg29/efffeg23/efeg47/eg27/bg28/ebfeg27/bfffffffff7g61/efeffeefeg13/7fff7",
  "fffffffeg11/7g41/7feg23/eg27/3g19/bfffffffffbg19/bg59/bg73/7g31/abg234/efffffeg52/eeg2",
  "9/eg159/7g25/eg15/7g17/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R10NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R10NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R10NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R10NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R10NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R10NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R10NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R10NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R10NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R10NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R10NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R10NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R10NegZMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R10NegZMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R10NegZMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R10NegZMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R10NegZMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R10NegZMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R10NegZMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R10NegZMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R10NegZMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R10NegZMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R10NegZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo2R10NegZMask23
private noncomputable def m23 : Nat := certificateQuadGeo2R10NegZMask24
private noncomputable def m24 : Nat := certificateQuadGeo2R10NegZMask25
private noncomputable def m25 : Nat := certificateQuadGeo2R10NegZMask26
private noncomputable def m26 : Nat := certificateQuadGeo2R10NegZMask27
private noncomputable def m27 : Nat := certificateQuadGeo2R10NegZMask28
private noncomputable def m28 : Nat := certificateQuadGeo2R10NegZMask29
private noncomputable def m29 : Nat := certificateQuadGeo2R10NegZMask30
private noncomputable def m30 : Nat := certificateQuadGeo2R10NegZMask31
private noncomputable def m31 : Nat := certificateQuadGeo2R10NegZMask32
private noncomputable def m32 : Nat := certificateQuadGeo2R10NegZMask33
private noncomputable def m33 : Nat := certificateQuadGeo2R10NegZMask34
private noncomputable def m34 : Nat := certificateQuadGeo2R10NegZMask35
private noncomputable def m35 : Nat := certificateQuadGeo2R10NegZMask36
private noncomputable def m36 : Nat := certificateQuadGeo2R10NegZMask37
private noncomputable def m37 : Nat := certificateQuadGeo2R10NegZMask38
private noncomputable def m38 : Nat := certificateQuadGeo2R10NegZMask39
private noncomputable def m39 : Nat := certificateQuadGeo2R10NegZMask40
private noncomputable def m40 : Nat := certificateQuadGeo2R10NegZMask41
private noncomputable def m41 : Nat := certificateQuadGeo2R10NegZMask42
private noncomputable def m42 : Nat := certificateQuadGeo2R10NegZMask43
private noncomputable def m43 : Nat := certificateQuadGeo2R10NegZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo2R10NegZMask45
private noncomputable def m44 : Nat := certificateQuadGeo2R10NegZMask46
private noncomputable def m45 : Nat := certificateQuadGeo2R10NegZMask47
private noncomputable def m46 : Nat := certificateQuadGeo2R10NegZMask48
private noncomputable def m47 : Nat := certificateQuadGeo2R10NegZMask49
private noncomputable def m48 : Nat := certificateQuadGeo2R10NegZMask50
private noncomputable def m49 : Nat := certificateQuadGeo2R10NegZMask51
private noncomputable def m50 : Nat := certificateQuadGeo2R10NegZMask52
private noncomputable def m51 : Nat := certificateQuadGeo2R10NegZMask53
private noncomputable def m52 : Nat := certificateQuadGeo2R10NegZMask54
private noncomputable def m53 : Nat := certificateQuadGeo2R10NegZMask55
private noncomputable def m54 : Nat := certificateQuadGeo2R10NegZMask56
private noncomputable def m55 : Nat := certificateQuadGeo2R10NegZMask57
private noncomputable def m56 : Nat := certificateQuadGeo2R10NegZMask58
private noncomputable def m57 : Nat := certificateQuadGeo2R10NegZMask59
private noncomputable def m58 : Nat := certificateQuadGeo2R10NegZMask60
private noncomputable def m59 : Nat := certificateQuadGeo2R10NegZMask61
private noncomputable def m60 : Nat := certificateQuadGeo2R10NegZMask62
private noncomputable def m61 : Nat := certificateQuadGeo2R10NegZMask63
private noncomputable def m62 : Nat := certificateQuadGeo2R10NegZMask64
private noncomputable def m63 : Nat := certificateQuadGeo2R10NegZMask65
private noncomputable def m64 : Nat := certificateQuadGeo2R10NegZMask66
private noncomputable def m65 : Nat := certificateQuadGeo2R10NegZMask67
private noncomputable def m66 : Nat := certificateQuadGeo2R10NegZMask68
private noncomputable def m67 : Nat := certificateQuadGeo2R10NegZMask69
private noncomputable def m68 : Nat := certificateQuadGeo2R10NegZMask70
private noncomputable def m69 : Nat := certificateQuadGeo2R10NegZMask71
private noncomputable def m70 : Nat := certificateQuadGeo2R10NegZMask72
private noncomputable def m71 : Nat := certificateQuadGeo2R10NegZMask73
private noncomputable def m72 : Nat := certificateQuadGeo2R10NegZMask74
private noncomputable def m73 : Nat := certificateQuadGeo2R10NegZMask75
private noncomputable def m74 : Nat := certificateQuadGeo2R10NegZMask76
private noncomputable def m75 : Nat := certificateQuadGeo2R10NegZMask77
private noncomputable def m76 : Nat := certificateQuadGeo2R10NegZMask78
private noncomputable def m77 : Nat := certificateQuadGeo2R10NegZMask79
private noncomputable def m78 : Nat := certificateQuadGeo2R10NegZMask80
private noncomputable def m79 : Nat := (sunMask% ["g2592/"])
private noncomputable def m80 : Nat := certificateQuadGeo2R10NegZMask81
private noncomputable def m81 : Nat := certificateQuadGeo2R10NegZMask82
private noncomputable def m82 : Nat := certificateQuadGeo2R10NegZMask83
private noncomputable def m83 : Nat := (sunMask% ["g2592/"])
private noncomputable def m84 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [24993, 67967, 39798, 77901, 39786, 39811, 29125, 118216, 179075, 33523, 33939, 140, 33954,
    24049, 117533, 91493, 38525, 22654, 126792, 120532, 50411, 31893, 17302, 196866, 22578,
    225585, 225222, 63930, 167160, 137418, 22460, 67994, 189634, 17188, 40515, 59240, 59219,
    22505, 59271, 22611, 7096, 45167, 84810, 91711, 164047, 90876, 7976, 225603, 90896, 140294,
    29213, 7118, 172736, 78216, 97843, 234017, 34136, 184703, 201870, 63956, 59558, 218949, 60039,
    129329, 45252, 7322, 134151, 203947, 107198, 25699, 78893, 91740, 216270, 33749, 25633,
    106397, 65093, 134073, 41346, 193570, 102128, 29516, 167861, 59711, 69111, 162772, 72929,
    59737, 41002, 17624, 189788, 43534, 7669, 69184, 40293, 61003, 179492, 251631, 18940, 108904,
    18465, 1427, 135982, 119964, 1501, 79906, 157258, 180876, 60462, 155820, 46637, 29485, 79879,
    119344, 102325, 120921, 78024, 220863, 9682, 164333, 71239, 198547, 46405, 129828, 71411,
    45659, 23030, 134230, 197976, 179487, 51554, 136611, 198868, 210734, 129533, 35326, 38965,
    26505, 164565, 129597, 66422, 69284, 84704, 188854, 43970, 28588, 102909, 102917, 125799,
    159170, 35644, 113667, 73263, 2744, 108530, 19673, 192305, 130173, 146830, 100184, 19204,
    129463, 86416, 85704, 151995, 173044, 42652, 61558, 26110, 65465, 52612, 114993, 61693,
    107779, 214742, 125345, 44011, 149444, 4013, 125751, 125774, 163786, 11488, 100530, 53232,
    53279, 239716, 138255, 35672, 138291, 164342, 43648, 52174, 150045, 98016, 126949, 46681,
    98301, 73552, 81805, 175610, 185299, 3735, 102770, 197821, 61147, 174035, 134601, 96695,
    71513, 66938, 53826, 81956, 88118, 152064, 3431, 34868, 225289, 125714, 53012, 69340, 28148,
    20354, 2547, 96907, 70445, 11549, 176302, 121100, 86029, 52370, 4038, 3552, 3632, 35717,
    142065, 47700, 52214, 73612, 165014, 61696, 79822, 102537, 32541, 154726, 86715, 11844, 69566,
    3332, 147419, 3853, 176880, 35550, 109009, 10293, 173003, 53480, 134891, 134911, 247065,
    88388, 82750, 240881, 189564, 157579, 147008, 118571, 264957, 64634, 27080, 219306, 262618,
    232305, 138785, 130597, 138811, 254870, 125885, 242044, 165204, 4446, 177080, 122439, 12664,
    88536, 163441, 36150, 130771, 156003, 222709, 55263, 218741, 229164, 236757, 222732, 247078,
    229922, 83322, 265143, 251938, 234966, 106919, 20865, 207797, 199221, 119607, 257802, 131178,
    114737, 192850, 108305, 114773, 231948, 131252, 233410, 202417, 135279, 219668, 250545,
    222923, 36840, 256274, 198394, 163540, 211427, 263089, 153192, 263597, 252500, 143844, 110933,
    196178, 239965, 32891, 211534, 261274, 153270, 191145, 238692, 244337, 213740, 78262, 211591,
    116973, 107883, 139387, 14438, 237924, 117015, 261817, 30538, 144152, 99104, 209869, 228970,
    231493, 148525, 114837, 191326, 112981, 63016, 118958, 30570, 111385, 194457, 257979, 153608,
    153628, 235081, 151430, 215364, 150793, 212258, 166289, 257209, 114880, 210843, 144430, 49120,
    39519, 144451, 254729, 161595, 243021, 94670, 132562, 232815, 104820, 228037, 126408, 57286,
    169255, 221850, 135565, 230177, 262850, 189388, 233963, 233683, 140871, 215445, 75970, 124058,
    144644, 239678, 187613, 259239, 108005, 136501, 250258, 223291, 217005, 120308, 218976, 63442,
    242294, 262893, 87106, 163897, 205919, 262487, 95274, 85457, 242152, 124308, 179926, 214199,
    87225, 67817, 126617, 203667, 240979, 261827, 83903, 210634, 223729, 259443, 249357, 58300,
    112079, 85489, 199968, 261899, 16467, 219054, 38163, 150267, 201646, 133765, 39719]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat := [76748,172685,251733,218997,220326,244799]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [30836, 59088, 16834, 22252, 6825, 6801, 22383, 97477, 30855, 97496, 126890, 6894, 31251,
    137394, 70620, 63804, 187730, 44307, 124854, 59179, 77917, 70992, 76867, 59394, 40857, 201254,
    24089, 38530, 29142, 158444, 158450, 172726, 65783, 124973, 203136, 234076, 193039, 50377,
    66005, 184576, 29503, 96016, 27989, 25592, 25938, 112929, 227388, 84520, 202, 81321, 65015,
    59458, 41218, 95979, 26381, 84598, 84613, 86174, 51061, 201956, 64998, 78330, 78739, 38615,
    983, 137830, 60322, 60076, 87428, 120346, 59874, 169398, 142097, 60973, 26518, 50461, 17074,
    172815, 120875, 89689, 42365, 164432, 38936, 118329, 18566, 24657, 201298, 190164, 113917,
    134563, 152060, 11377, 179566, 108138, 130113, 194279, 68088, 70327, 96411, 129370, 120818,
    91692, 149272, 61343, 189218, 125445, 237595, 60835, 164361, 9222, 38835, 81532, 8936, 52588,
    194740, 77319, 26624, 11032, 138463, 197613, 46858, 183339, 218638, 92900, 165050, 217411,
    185225, 77119, 93055, 142048, 96955, 206361, 118583, 116039, 42134, 138667, 62291, 55027,
    4320, 129018, 142770, 113127, 75554, 113141, 181667, 254026, 204929, 114898, 243370, 107565,
    191529, 76013, 259615, 89531]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [44111, 63832, 7465, 22345, 95959, 164134, 18072, 115054, 65124, 147868, 34999, 50283, 25149,
    17975, 213132, 72417, 180106, 154604, 108853, 184833, 194223, 102386, 61584, 224436, 46905,
    193710, 187944, 130359, 249892, 94278]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [30864, 63832, 120483, 22345, 146635, 99322, 90735, 59303, 25149, 107655, 43583, 183733, 50283,
    95959, 41011, 18072, 34999, 33975, 31214, 23180, 65964, 213132, 180106, 65124, 154604, 184833,
    114317, 108869, 194223, 32045, 96565, 173174, 113456, 11573, 130359, 249892, 94278]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [44111, 72356, 63832, 16953, 24006, 76862, 167151, 22345, 72370, 50442, 164134, 68778, 63875,
    29360, 51486, 7465, 18072, 72417, 180106, 115054, 65124, 147868, 102386, 61584, 150950,
    108214, 54639, 130359, 243975]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [22212, 72356, 24006, 16953, 90735, 167151, 44375, 146635, 25149, 41011, 115054, 183733, 41380,
    180247, 147868, 29360, 50442, 1779, 7465, 65964, 42079, 65124, 154604, 184833, 34999, 69482,
    61584, 150950, 2417, 121512, 148212, 128533]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [59088, 22280, 6823, 6801, 22345, 22383, 97477, 22252, 30855, 97496, 120483, 126890, 50309,
    70620, 172726, 187730, 149827, 168888, 76867, 25149, 137394, 59303, 29142, 81321, 38615,
    77917, 40504, 24089, 146627, 28063, 201254, 68420, 17532, 217309, 23180, 146668, 60178, 41011,
    95979, 60076, 44486, 202, 1779, 96411, 50866, 213132, 90735, 31913, 7769, 172815, 141202,
    29503, 7872, 137749, 18130, 201288, 38540, 41218, 71041, 7652, 65964, 86174, 69006, 183733,
    101688, 44892, 189792, 18171, 201956, 173174, 34349, 91692, 87428, 155688, 164167, 112929,
    154604, 169398, 8332, 108869, 158515, 69482, 77319, 113456, 95873, 41338, 73108, 120346,
    34613, 184833, 69154, 180247, 60418, 23289, 24382, 77039, 9739, 127826, 149336, 34999, 8936,
    201298, 87763, 9810, 10918, 26624, 114420, 98792, 185122, 117862, 170524, 61786, 173163,
    145607, 185214, 185225, 71673, 9605, 101971, 149272, 61343, 237595, 60835, 227338, 140338,
    141906, 175927, 108595, 138540, 19192, 160411, 86444, 200931, 26126, 182400, 9427, 190164,
    81839, 193232, 53696, 53719, 130016, 2417, 215863, 217390, 180005, 173146, 3994, 10400, 26869,
    169027, 125372, 109442, 53168, 260802, 82519, 42048, 42776, 96392, 96955, 217507, 130498,
    4320, 4623, 232360, 142770, 211355, 195930, 75159, 182653, 225078, 21274, 237183, 257562,
    184345, 252032, 197893, 14548, 33009, 203591, 206926, 62978, 204929, 252167, 114898, 181815,
    200790, 154980, 264046, 154270, 95227, 128533, 126675, 253004]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [30836, 41, 16834, 44133, 6894, 63832, 31251, 50283, 50648, 107655, 63804, 50354, 40857, 31214,
    64998, 59179, 194223, 50377, 983, 120875, 72431, 59874, 108853, 194740, 78997, 113917, 249892,
    94278, 75554, 113141, 254026, 243370]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [41, 59134, 44133, 16834, 64930, 50369, 50283, 107655, 187319, 107173, 113631, 91538, 50354,
    118692, 187693, 91716, 59333, 59294, 108853, 160391, 176704, 38950, 194223, 92176, 8603,
    78997, 157441, 189250, 54833, 249892, 245659, 225947, 75554, 113141, 254026, 243370, 112138,
    16486, 149207]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [30836, 22212, 72356, 16834, 6894, 31251, 50648, 70992, 63804, 59394, 40857, 65783, 167151,
    120875, 193039, 64998, 59179, 65015, 25592, 121512, 50377, 50442, 78739, 183221, 203136,
    164361, 106732, 11032, 150950, 152104, 243370, 191529, 112138]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [30836, 41, 16834, 6894, 63804, 187319, 31195, 59333, 438, 63861, 113631, 91716, 34213, 213227,
    92176, 8580, 121512, 18104, 113025, 187376, 102165, 34452, 18962, 78997, 150950, 99636, 32377,
    82138, 225947, 254026, 243370, 112138]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [30836, 59088, 44111, 72356, 16844, 22252, 22212, 22383, 97496, 6894, 98115, 24006, 97477,
    31251, 70620, 29360, 59179, 167151, 16953, 63804, 25158, 135875, 239, 76862, 65783, 34250,
    124973, 203136, 158450, 27989, 234076, 50377, 38540, 44375, 50585, 24089, 50442, 59458, 78330,
    59364, 115054, 113025, 193039, 22472, 40857, 29140, 26381, 41019, 86174, 65062, 169398, 41218,
    29225, 51105, 120755, 60322, 42079, 207403, 220611, 117814, 93338, 156625, 64998, 60749,
    78739, 119191, 107674, 68088, 172815, 184576, 7465, 84598, 50733, 73108, 34345, 60076, 8332,
    237595, 147868, 155339, 189945, 38820, 23041, 45456, 195358, 52588, 61584, 85724, 77319,
    11032, 197613, 46905, 150950, 2417, 195073, 176922, 108214, 148091, 27113, 206640, 177684,
    220698, 199650, 76013, 218319]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [22345, 126890, 6801, 22869, 201254, 137394, 63875, 22639, 201956, 34410, 44142, 68778, 72370,
    137830, 180106, 30855, 95979, 1159, 70327, 30972, 108850, 60835, 142097, 77119]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [126890, 6801, 201254, 137394, 124854, 51061, 201956, 70992, 137830, 25592, 87428, 154604,
    30855, 95979, 1779, 70323, 129370, 60835, 142097, 77119, 138667, 55027, 128533]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [22345, 22869, 44142, 149827, 63875, 25366, 22639, 50361, 119669, 27928, 68778, 137830, 129370,
    44633, 30853, 44263, 1783, 96411, 78631, 180106, 108850, 151596, 60835, 106732, 66829, 31142]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [126890, 6801, 25366, 201254, 44142, 50361, 22639, 137394, 1159, 59574, 30853, 18193, 1783,
    18925, 31453, 108850, 60129, 190023, 151596, 142097, 106732, 128998]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [30836, 22212, 72356, 16834, 6801, 30855, 24006, 63804, 97496, 70568, 6894, 137394, 158444,
    16953, 50342, 65779, 167151, 149827, 97891, 146635, 44355, 6939, 78330, 201254, 44652, 59611,
    38540, 95979, 59627, 41218, 95911, 39853, 1783, 169339, 7376, 150980, 18193, 184576, 60076,
    213132, 197550, 90735, 28035, 51486, 29225, 50866, 41011, 27989, 84824, 34452, 29142, 60178,
    154604, 183221, 183733, 120346, 18171, 73100, 184457, 45107, 50733, 98984, 7652, 84468, 72907,
    187376, 211173, 112943, 61343, 18962, 136808, 151596, 142097, 150942, 64439, 69482, 187863,
    33975, 179228, 113025, 60129, 31963, 26518, 1755, 106732, 168045, 201298, 53611, 119752,
    86742, 179526, 79052, 96793, 3891, 201354, 43723, 121512, 179566, 169027, 109442, 11662,
    91320, 17048, 101971, 70323, 73108, 91692, 51148, 156435, 92072, 19263, 79967, 86444, 84568,
    19893, 101654, 117814, 52588, 9427, 26624, 11032, 46858, 185122, 117862, 194239, 150950, 2417,
    68161, 121992, 150000, 74321, 176742, 102879, 99636, 99652, 180005, 85059, 92949, 165066,
    152104, 10626, 71675, 82138, 9605, 96384, 10819, 27113, 190480, 251795, 251533, 213427,
    171037, 230444, 204256, 27157, 36271, 250296, 209330, 148212, 142940, 110105, 259501, 241555,
    202292, 200359, 227046, 150215, 117358, 114898, 163966, 243370, 231995, 181815, 76013, 148920,
    105458, 223419, 128533]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [59088, 22252, 120483, 187730, 31251, 126890, 97477, 59179, 22383, 59394, 25149, 50377, 50648,
    115054, 202, 203136, 24089, 64998, 137830, 25592, 201956, 70620, 193039, 50442, 78739, 84598,
    65964, 42079, 29503, 50585, 51061, 87428, 84520, 41380, 11377, 77917, 40857, 172815, 73142,
    7239, 86174, 169398, 149272, 180247, 237595, 112875, 60973, 51758, 26126, 90939, 77319,
    113917, 98792, 46905, 42755, 122026, 39172, 220805, 96955, 55027, 206678, 112138]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [59088, 22252, 120483, 22280, 126890, 97477, 24089, 187319, 6823, 50648, 70620, 202, 168888,
    25149, 69006, 201956, 22383, 438, 68420, 71041, 137830, 65964, 51061, 87428, 77917, 86481,
    29437, 34619, 41380, 184833, 190023, 168732, 180980, 113631, 64067, 23180, 172815, 38615,
    34349, 25204, 141202, 29914, 86174, 8350, 149272, 180247, 112875, 200931, 26126, 77319, 53696,
    98792, 61786, 224368, 32377, 217507, 130352, 42132, 148091, 4320, 4623, 191529, 112138, 16502,
    218275]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [59088, 22252, 187730, 65818, 22383, 126890, 76862, 33634, 7396, 70992, 25158, 50648, 63917,
    202, 50377, 59394, 145440, 50361, 25366, 31453, 115054, 164249, 84520, 70620, 193039, 50442,
    59458, 78739, 172815, 50585, 147868, 11377, 64998, 22472, 29360, 44375, 107674, 7465, 84598,
    86174, 42079, 108850, 190023, 78417, 237595, 188331, 112875, 53696, 46905, 92900, 11397,
    183344, 42755, 224368, 176922, 109665, 148091, 206678, 90564, 218319]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [59088, 22280, 126890, 50361, 76862, 187319, 202, 33634, 6823, 22383, 158907, 115054, 168888,
    25366, 164249, 70620, 64998, 50442, 87428, 164233, 84520, 77917, 193039, 145440, 25149,
    113631, 64067, 107674, 24316, 203422, 28669, 41380, 190023, 180247, 38936, 180980, 220805,
    63861, 31913, 71041, 7239, 25204, 141202, 29914, 108850, 34619, 149272, 9622, 188331, 185018,
    220611, 46795, 77319, 46905, 92900, 66571, 10385, 224368, 198923, 176922, 217507, 130352,
    109665, 148091, 36354, 6246, 112138, 16502, 218275, 105792]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [22280, 6823, 30853, 59134, 79442, 117533, 104, 29355, 187319, 77917, 149827, 192219, 28454,
    38530, 40504, 202, 22654, 17222, 146627, 25149, 59319, 217309, 155, 29383, 22410, 168888,
    41986, 59271, 22811, 17074, 438, 44386, 40254, 22363, 17188, 22460, 45107, 71041, 91716,
    34349, 141202, 81136, 201252, 107173, 234017, 151798, 69032, 140294, 7322, 118692, 568,
    107932, 137728, 95911, 125087, 1308, 164047, 71028, 97843, 201870, 141262, 50847, 203013,
    22781, 125067, 64067, 68420, 25204, 86481, 749, 752, 17626, 60290, 64036, 134141, 17692,
    28705, 137749, 155688, 80763, 78216, 41002, 65883, 65093, 140319, 79754, 60178, 60019, 17868,
    118251, 60098, 97976, 64101, 17702, 126836, 91692, 117553, 69093, 64158, 60129, 117607, 44722,
    211160, 170185, 60162, 51100, 18904, 183733, 120346, 18171, 29485, 41011, 29914, 18193, 41346,
    79714, 108908, 149272, 197762, 81519, 180247, 71239, 35324, 179860, 170320, 43967, 173044,
    39024, 32476, 8985, 1082, 38925, 81757, 78401, 189912, 213227, 2253, 92072, 151857, 24405,
    61001, 26037, 46627, 79595, 208805, 128944, 145656, 10847, 184833, 9622, 23289, 198067, 65222,
    188810, 2912, 19151, 121007, 154637, 1755, 115248, 92176, 127826, 121311, 170448, 163746,
    163727, 19192, 141391, 68480, 159802, 9825, 52612, 174560, 202016, 92733, 184294, 93260,
    211202, 115609, 138274, 42776, 60418, 19673, 1947, 91894, 129580, 23296, 141906, 19083, 65412,
    175927, 113602, 121883, 38936, 101061, 69482, 101654, 188842, 66858, 182400, 20097, 119743,
    221362, 32503, 114993, 147904, 35334, 216076, 26686, 147655, 183272, 66894, 77391, 84990,
    11860, 147780, 73885, 47055, 216906, 145569, 92790, 196894, 101827, 93292, 214442, 99636,
    187863, 31030, 130239, 85059, 201906, 4013, 32659, 87455, 176256, 26925, 152104, 10717, 54271,
    169090, 38865, 62072, 29030, 216340, 3648, 99763, 47259, 11797, 32377, 125408, 71717, 10823,
    173714, 206447, 129863, 163368, 101040, 115209, 32412, 46512, 114470, 160411, 79985, 140463,
    29816, 176401, 78947, 129961, 65253, 73825, 149408, 10994, 32289, 183285, 61696, 117858,
    35442, 70404, 2417, 66938, 28989, 168069, 43688, 74027, 175317, 18671, 11422, 53055, 209592,
    30155, 180980, 10439, 41542, 125799, 125372, 65528, 30220, 19487, 234683, 138231, 35634,
    93369, 89944, 113949, 127148, 152121, 88236, 71675, 127948, 29737, 23614, 251787, 213073,
    52398, 93471, 82624, 25817, 26126, 77319, 78860, 46939, 11840, 215863, 119752, 81918, 20258,
    35550, 3891, 176742, 43709, 43970, 125345, 84744, 3994, 173174, 179566, 20374, 169027, 185214,
    2547, 82519, 53349, 77105, 3552, 42048, 53480, 154798, 241236, 82667, 152183, 27041, 103124,
    190345, 258095, 20521, 86825, 251088, 170858, 260883, 82711, 152263, 218729, 130492, 157601,
    12420, 79148, 117971, 145773, 235882, 77575, 4279, 109817, 165204, 190480, 130608, 251895,
    229875, 185597, 148133, 190520, 114686, 4528, 193288, 122485, 150605, 178579, 261935, 109997,
    4675, 136994, 83057, 135119, 263415, 222360, 110048, 190615, 142770, 260899, 185716, 235665,
    221578, 254968, 159641, 224201, 135161, 110107, 36354, 251910, 259501, 122612, 207723, 194909,
    193158, 83240, 13299, 264139, 187470, 83363, 165594, 227624, 13449, 194369, 244281, 227633,
    110297, 128678, 160035, 234966, 74965, 218793, 250867, 235576, 152891, 13730, 147352, 47814,
    20930, 176012, 141518, 171390, 222510, 187503, 247858, 213613, 188421, 228358, 143358, 225897,
    131229, 224487]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [108319, 114773, 239299, 204457, 182638, 48049, 224519, 239316, 119502, 245659, 157909, 241617,
    246249, 48167, 236216, 236462, 158002, 244821, 186203, 143687, 143699, 234201, 155567, 161268,
    223105, 244966, 48440, 161296, 153362, 194655, 257786, 197893, 224852, 153406, 100231, 225947,
    131889, 80371, 225968, 244590, 193397, 235011, 150701, 139474, 205638, 140850, 239048, 101776,
    139578, 153491, 63016, 48872, 156972, 29069, 30570, 214667, 5948, 5986, 196333, 202611, 6079,
    153632, 151438, 123741, 21540, 222265, 136492, 100255, 132552, 94670, 168232, 112801, 210524,
    237983, 258613, 57286, 202634, 208321, 225507, 257255, 233683, 153914, 181884, 206758, 257405,
    184387, 202690, 225396, 228683, 57452, 221866, 37764, 263706, 226065, 154965, 212999, 128456,
    191691, 202710, 233777, 261415, 57716, 240790, 76132, 219039, 205668, 140904, 221091, 159348,
    205276, 196547, 140939, 226122, 57966, 158225, 205942, 181988, 256724, 159699, 105356, 105366,
    111815, 253808, 172412, 24957, 16142, 252235, 231616, 43370, 245830, 126617, 21792, 163905,
    97808, 112138, 235810, 95663, 89348, 141052, 159405, 214237, 206854, 24974, 172577, 89410,
    162092, 133860, 172653, 182223, 112252, 247028, 64905, 126754, 16709, 258072, 95735, 151501,
    50268]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [41, 6801, 64930, 33943, 24993, 97477, 179075, 22345, 118216, 107147, 28416, 50332, 22489,
    163983, 221326, 137394, 120483, 17302, 78312, 225585, 241, 196866, 6939, 44255, 44195, 146653,
    22739, 225222, 59303, 28507, 126792, 383, 91493, 59333, 7096, 81321, 193201, 114282, 38615,
    29213, 7769, 29197, 163669, 90876, 17532, 39853, 23180, 73108, 7562, 44486, 218949, 137769,
    158444, 175846, 84810, 39870, 101688, 50732, 78636, 68992, 50606, 18104, 108585, 44808, 7118,
    128634, 45268, 31929, 51083, 106397, 73037, 31986, 72446, 7638, 50866, 45167, 7436, 86010,
    157214, 174284, 201288, 25633, 31893, 95873, 95979, 1779, 188653, 112383, 129257, 34484,
    18130, 167311, 43534, 34427, 184982, 28561, 101971, 80717, 192271, 125108, 91711, 169339,
    112929, 59737, 151836, 155820, 214379, 174650, 102303, 151880, 117882, 11316, 109011, 63950,
    113631, 25389, 2672, 24521, 65964, 216253, 251631, 221337, 184457, 125435, 41184, 108869,
    1521, 227332, 33743, 23030, 9717, 146830, 43648, 180876, 38965, 31714, 71447, 84836, 138379,
    121384, 99257, 42652, 79642, 84704, 9427, 52214, 193232, 197821, 114420, 61147, 96586, 32541,
    246353, 30077, 189250, 11277, 23502, 174716, 90027, 125714, 125396, 35717, 9605, 24144, 65050,
    178339, 120818, 78893, 18465, 78385, 125169, 227406, 120921, 71167, 45283, 162318, 197976,
    189933, 77052, 206026, 138540, 107753, 19204, 179243, 46737, 98301, 212334, 200931, 69284,
    20027, 190164, 129969, 149395, 175134, 9441, 78997, 80963, 53719, 54414, 192599, 68646,
    105905, 183802, 47058, 3765, 3838, 141936, 176880, 54493, 147711, 168732, 218655, 122004,
    217393, 173163, 30169, 125751, 224368, 86796, 73469, 194260, 68686, 20493, 115803, 130498,
    54833, 138785, 4391, 136385, 202164, 188055, 4623, 233249, 163018, 245236, 247822, 91146,
    245625, 211355, 55704, 251938, 160790, 106919, 207797, 176427, 179811, 47830, 173276, 201169,
    181420, 257848, 131178, 242700, 241574, 214317, 186027, 93631, 256278, 198394, 242469, 264221,
    93740, 116694, 159923, 244944, 42886, 13933, 240563, 13993, 229562, 197112, 235606, 219740,
    203591, 48778, 131967, 220701, 63071, 114898, 87018, 27742, 218077, 148817, 133175, 242152,
    255819, 245722, 38163, 187255, 260074, 220326]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [59088, 39798, 50283, 22383, 67967, 39821, 29125, 140, 126890, 28063, 50309, 24089, 50354,
    107655, 91538, 189638, 730, 7872, 50411, 120326, 120734, 29516, 31195, 120532, 60037, 51297,
    44892, 187693, 168408, 59643, 81469, 10918, 77254, 138463, 54371, 102770, 210106, 7740,
    184695, 66005, 172815, 17591, 45252, 7652, 59807, 29503, 108853, 169398, 184672, 84389, 8999,
    218667, 115465, 140338, 176704, 23314, 45732, 129533, 18546, 18566, 97556, 129463, 8603,
    81805, 61634, 79658, 185122, 86715, 170524, 179772, 173146, 176672, 74147, 108205, 249892,
    4320, 229164, 47726, 253201, 152922, 14438, 144152, 218328, 104820, 154270, 205924, 133615,
    239506]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [6851, 44114, 42319, 29125, 22702, 28063, 7049, 44190, 126890, 50354, 63861, 108833, 22578,
    189638, 50458, 50411, 172726, 16903, 17266, 135892, 124948, 59478, 64012, 167195, 60037,
    120734, 187693, 120326, 61279, 59643, 184718, 129432, 7740, 81469, 164134, 18053, 137819,
    34049, 162917, 115151, 211173, 89716, 84389, 8999, 34602, 45732, 18566, 46599, 77254, 170580,
    50477, 25428, 41131, 66005, 24308, 18365, 45260, 44863, 18382, 156586, 108853, 40006, 60408,
    70865, 176704, 18546, 183245, 26092, 33785, 73612, 84884, 54371, 152019, 72500, 41445, 10093,
    20213, 11284, 151050, 200926, 26209, 86763, 118557, 61764, 180002, 173146, 12055, 251041,
    249892, 202158, 199059, 88548, 251204, 47726, 36991, 252012, 111188, 249161, 212266, 104820,
    124362, 209523, 133615, 230323]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [33523, 39798, 6894, 67967, 39811, 39786, 140, 29125, 22383, 126890, 108758, 31195, 50309,
    24089, 50411, 172726, 137418, 189634, 63861, 730, 29516, 64012, 120532, 28063, 187693, 184703,
    34213, 173689, 129463, 10918, 138463, 50477, 24308, 172815, 7652, 25699, 59807, 162917,
    211173, 98920, 184672, 34452, 115465, 19006, 140338, 176704, 45732, 129533, 46681, 86444,
    61693, 102770, 98792, 185122, 86715, 28588, 74147, 47247, 36090, 229164, 47726, 262500,
    131138, 257802, 192850, 14438, 144152, 212266, 216146, 104820, 154980, 154270]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [44114, 22702, 126890, 108758, 120532, 167195, 50342, 50354, 189638, 63861, 120326, 28475,
    31195, 64012, 22578, 45080, 91538, 124896, 187693, 168408, 129432, 61275, 59643, 41239, 43488,
    44863, 156586, 244917, 8999, 50477, 18365, 81469, 18053, 162932, 64331, 211173, 98920, 200162,
    73504, 138077, 10918, 192402, 170580, 118557, 25428, 41131, 24308, 18382, 137832, 34213,
    34049, 162917, 189844, 72982, 184672, 40293, 129533, 18546, 8603, 26092, 115477, 81197, 33787,
    84884, 54371, 152019, 72500, 41445, 211194, 20213, 151050, 24703, 52857, 74321, 71582, 61764,
    64514, 11442, 173140, 125376, 74147, 47247, 35995, 202158, 199059, 88548, 243761, 262500,
    176519, 99807, 114806, 36991, 252012, 249161, 75481, 231118, 212266, 216146, 255612, 98640,
    154270, 205924, 133615, 230323, 192015]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [41, 6801, 64930, 33943, 42319, 6851, 97477, 44114, 107147, 118216, 163983, 221318, 120483,
    124835, 142, 196866, 44195, 59303, 6945, 241, 50458, 193201, 7049, 167195, 189638, 22739,
    28507, 50354, 172726, 22702, 114173, 383, 50477, 63861, 146653, 7088, 135892, 22578, 22659,
    167682, 90876, 59333, 29197, 50606, 78005, 18104, 101688, 114282, 175846, 18053, 164051,
    39853, 115151, 30955, 68992, 31929, 163932, 7436, 193570, 189808, 157214, 44808, 59737, 81321,
    41115, 64277, 125110, 7562, 169339, 31871, 59817, 8005, 45080, 28561, 101971, 25389, 31986,
    18382, 178339, 129257, 45268, 31805, 64331, 120326, 100175, 23180, 72446, 18365, 137832,
    128634, 86010, 68047, 7740, 994, 59643, 7769, 18347, 43488, 162917, 39870, 167311, 96100,
    8999, 195475, 113631, 25428, 61275, 41131, 80748, 188653, 50866, 41239, 65050, 34484, 98920,
    1521, 46480, 129432, 184900, 127474, 102303, 155411, 99257, 30998, 192402, 117882, 170580,
    248982, 1779, 24308, 41151, 24521, 112383, 84619, 60009, 112929, 221337, 184457, 41380,
    121738, 8474, 108869, 127786, 71167, 52005, 159021, 8813, 184982, 38965, 206026, 31714,
    174650, 45927, 1760, 138101, 8603, 158993, 154653, 170399, 92211, 79642, 212334, 53617, 52214,
    84884, 149403, 9441, 52704, 3224, 147943, 20213, 151050, 23502, 3348, 3838, 71582, 125751,
    26292, 81278, 125865, 157508, 1008, 95996, 45260, 44863, 25444, 25907, 120818, 156586, 155773,
    18429, 103017, 125435, 18465, 41184, 19622, 86307, 9682, 1926, 45283, 33743, 19021, 198769,
    178404, 9697, 70865, 151836, 9717, 73504, 18546, 71447, 107753, 84836, 9258, 179243, 114372,
    46108, 26092, 115477, 81197, 200931, 29793, 179464, 26132, 33787, 190166, 73608, 3735, 193232,
    54371, 80963, 152019, 197821, 157441, 96586, 72500, 194239, 41445, 176285, 246353, 211194,
    187442, 183802, 189250, 11277, 3284, 99628, 19347, 24703, 90027, 118557, 44037, 101246,
    168732, 130065, 64514, 11442, 157086, 180002, 173140, 187902, 218397, 134839, 99748, 121675,
    10737, 125376, 97964, 73743, 20455, 74147, 35717, 68686, 47247, 9605, 130498, 221491, 4391,
    199059, 219404, 4508, 4623, 233249, 245236, 215033, 243761, 245625, 148212, 122749, 127039,
    152725, 171272, 138947, 240472, 29302, 251204, 116479, 106919, 157098, 216352, 152914, 173276,
    257848, 48122, 244944, 212575, 156870, 240563, 36991, 13993, 229562, 235606, 252012, 203591,
    231118, 166111, 262160, 111363, 212985, 144405, 254045, 166316, 257910, 153729, 265389, 27728,
    148817, 202846, 133615, 230323, 192015, 242615, 16502, 187255, 260074, 220308, 220326, 162254]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [24993, 22345, 25043, 17302, 225585, 108758, 137394, 78312, 59248, 44255, 17266, 63950, 38615,
    44190, 60037, 50732, 89716, 167128, 24042, 29213, 164185, 192271, 78636, 137819, 84810,
    218949, 25593, 211173, 187693, 26209, 158444, 91493, 7638, 7194, 81469, 43534, 34602, 121725,
    46599, 138379, 61634, 1190, 17591, 188663, 65964, 95923, 108853, 184718, 23018, 9635, 45308,
    162318, 81169, 32110, 42593, 183245, 20027, 47398, 30077, 175311, 54493, 125714, 20493,
    249892, 87550, 251938, 205847, 242700, 264221, 201397, 197112, 228571, 124362, 87359]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [65802, 25043, 17302, 44168, 97494, 134053, 78312, 7131, 72668, 63950, 44441, 17674, 44190,
    17266, 17563, 209170, 76995, 137819, 7262, 193451, 89716, 403, 24040, 173950, 164185, 38615,
    86203, 50732, 78636, 84810, 193221, 187693, 158445, 167128, 120532, 59970, 7194, 81469,
    108783, 81379, 187723, 34602, 121725, 40006, 102684, 61634, 28587, 237070, 28556, 65167,
    41216, 1190, 45130, 44590, 170093, 141267, 95923, 184718, 120908, 184930, 117754, 102359,
    45308, 162318, 81169, 32110, 28541, 138379, 81560, 235512, 101108, 20027, 47396, 211291,
    11237, 175311, 32313, 92866, 125714, 66555, 98219, 129709, 109184, 115802, 254903, 122851,
    113510, 205847, 48778, 228571, 175713, 105076, 262487, 224240, 182036, 124362, 235260, 50084]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [24993, 17302, 225585, 44168, 108758, 97494, 134053, 50342, 78312, 59289, 22489, 50332, 218949,
    137819, 44255, 24040, 173950, 29213, 65167, 38615, 78636, 84810, 25593, 43534, 158444, 91493,
    120532, 192271, 7646, 91835, 108783, 73108, 44574, 28475, 170093, 211173, 34602, 121725,
    102684, 102359, 79801, 138379, 10918, 61634, 125714, 28587, 1190, 45130, 91711, 70912, 81379,
    34049, 95923, 23018, 117754, 45308, 125478, 32110, 23314, 235512, 9351, 176734, 47398, 175134,
    211291, 54493, 74321, 114597, 106444, 224368, 121661, 20493, 115802, 260828, 262500, 242700,
    197112, 216146, 255612, 230603, 262487, 235260]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [21, 65802, 40760, 59289, 44168, 7131, 72668, 29213, 7247, 218949, 17674, 134053, 1159, 7262,
    17744, 25593, 102139, 97494, 164185, 50848, 108783, 65167, 59978, 86203, 73108, 200658, 81379,
    85667, 34602, 79801, 86333, 26209, 66555, 109184, 167128, 44190, 24040, 173950, 1190, 45130,
    7194, 44590, 95923, 108853, 23018, 120908, 184930, 118783, 117754, 190023, 99344, 159107,
    73347, 66380, 211291, 11237, 175311, 74321, 92866, 114597, 98219, 40126, 106444, 125824,
    237070, 115802, 260161, 229237, 182571, 221127, 251288, 233429, 14005, 230603, 206389, 175713,
    182036, 218232, 235260]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [6801, 64934, 33943, 39790, 24993, 179075, 118216, 6894, 31195, 50332, 137394, 97496, 44446,
    28896, 91493, 108758, 64012, 167169, 50342, 59238, 29213, 22659, 22489, 225222, 158444, 76866,
    97891, 189634, 59465, 135892, 28035, 31913, 31893, 7096, 50477, 63861, 7118, 192271, 22578,
    197550, 101971, 31986, 29197, 218949, 25428, 73108, 17532, 169339, 50733, 50866, 34213, 51148,
    44574, 28475, 44486, 34085, 244917, 193578, 113631, 44808, 60252, 8350, 120532, 25389, 101688,
    34436, 95873, 1779, 24316, 108783, 18382, 25699, 25907, 70912, 59711, 70988, 59737, 41216,
    7646, 44863, 162917, 162932, 167239, 90735, 40293, 180876, 19690, 129432, 19204, 102289,
    42652, 86444, 184703, 125108, 91711, 78893, 194726, 43534, 103017, 41380, 41184, 190023,
    151596, 129533, 60462, 150942, 68621, 98007, 52174, 145567, 235512, 241022, 10918, 84704,
    9427, 192402, 176734, 79070, 74321, 173204, 47247, 41338, 95923, 25633, 184457, 125244, 60848,
    23030, 198769, 200162, 9154, 9717, 204004, 138540, 164474, 154653, 40668, 53579, 212334,
    69284, 175134, 193232, 114420, 54414, 194239, 41445, 3224, 47541, 41478, 109306, 24703,
    121970, 39060, 150000, 71582, 99652, 200248, 122095, 234118, 81274, 125396, 35717, 20493,
    24521, 211173, 108869, 19006, 158993, 19263, 81197, 9351, 53617, 47350, 164736, 3735, 79808,
    117775, 61147, 96586, 238684, 154726, 114565, 52803, 117882, 96675, 179526, 42485, 68161,
    11316, 54483, 39096, 168732, 135931, 218655, 122004, 217393, 92949, 224368, 217410, 149463,
    11549, 127183, 82474, 198923, 53279, 31097, 176302, 86029, 91320, 53409, 73743, 141127, 77480,
    9605, 130498, 42132, 138666, 252279, 35995, 138785, 199059, 36090, 256162, 137446, 264400,
    71899, 229164, 160673, 209330, 148212, 110163, 250947, 55704, 251938, 110355, 262500, 179811,
    176519, 47830, 181420, 242700, 216753, 159275, 157845, 251269, 253438, 198394, 135314, 159923,
    194197, 110726, 67385, 240563, 232039, 36991, 14005, 234178, 30360, 202519, 263501, 260553,
    250111, 75602, 183962, 153556, 258291, 111363, 111432, 41711, 212266, 153656, 150215, 174875,
    217216, 98569, 216146, 114898, 72195, 132562, 198036, 255612, 262850, 31135, 241374, 15428,
    166421, 225409, 195026, 206389, 98640, 97260, 27728, 33269, 262487, 111956, 237489, 105524,
    192015, 38163, 16502, 128533, 220232, 133756, 22017, 255297, 41920, 218275, 253327, 249866,
    222104, 222595, 196859]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [30836, 43, 67967, 16834, 29125, 97477, 39798, 39811, 126890, 24006, 28416, 120483, 140, 63804,
    163983, 241, 6939, 23180, 39853, 225585, 90876, 18104, 196866, 7769, 44355, 86010, 155820,
    146653, 137830, 84810, 175257, 164333, 183221, 95979, 69006, 7436, 124896, 173689, 98920,
    34427, 18465, 76951, 71167, 126792, 45167, 65964, 113025, 112943, 184672, 97516, 34452,
    119344, 18962, 206026, 8580, 138379, 129463, 185122, 32541, 86715, 183802, 43723, 125714,
    121512, 130065, 82138, 4391, 149958, 4623, 247822, 220326]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [43, 21, 97477, 44114, 107147, 28416, 241, 100704, 163983, 28507, 225585, 193201, 120326,
    163669, 140, 6939, 124835, 28494, 90876, 18104, 44255, 196866, 23180, 7769, 86010, 17302,
    137832, 84810, 7562, 179841, 146653, 17142, 45080, 129257, 120818, 39870, 173689, 167311,
    97516, 34427, 184982, 11089, 167195, 28561, 200700, 70745, 188653, 84619, 43488, 7247, 124896,
    112943, 18465, 117754, 76951, 84836, 138379, 170580, 23502, 112521, 106444, 59289, 63950,
    65167, 41151, 41241, 65050, 45268, 59807, 7436, 189844, 8399, 9035, 77958, 217095, 227332,
    151836, 146830, 206026, 179165, 121384, 96178, 92211, 72500, 26697, 32541, 183802, 47058,
    151050, 90027, 118557, 125714, 130065, 183576, 175707, 11442, 240249, 74147, 68686, 115803,
    91083, 4391, 149958, 4628, 163018, 249071, 93627, 48083, 244952, 242076, 229562, 197112,
    177577, 230025, 262160, 153729, 230323, 242615, 260074, 220326]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [30836, 59088, 21, 67967, 39798, 39811, 22212, 28416, 24049, 63804, 24006, 167151, 50361, 22505,
    29142, 100704, 225585, 25366, 59611, 145440, 6939, 17048, 90876, 84810, 203422, 150980,
    154604, 196866, 22611, 95979, 164233, 136808, 140, 28075, 84468, 59727, 34452, 9035, 18962,
    228187, 126792, 59289, 183221, 200700, 80717, 17596, 124896, 112943, 98920, 119344, 150924,
    2256, 179165, 109575, 164951, 134757, 93246, 183022, 43723, 125714, 66571, 121512, 240249,
    102917, 10626, 39296, 116026, 232305, 82848, 55263, 247078, 14924, 239513, 124553, 76748]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [30836, 21, 39798, 107147, 97477, 63804, 44114, 22212, 163983, 25026, 124849, 100704, 25366,
    145440, 212459, 40959, 1159, 17596, 150980, 141086, 18104, 86010, 203422, 124835, 137832,
    7562, 7436, 34426, 59289, 63950, 45080, 39870, 29394, 179841, 164233, 9035, 146653, 17142,
    183221, 200700, 7716, 59727, 8399, 167311, 221337, 2981, 96178, 114597, 240249, 121039,
    129735, 65167, 41151, 7247, 157214, 2256, 206026, 31714, 34673, 179165, 109575, 151734,
    152019, 72500, 102557, 26697, 134757, 183802, 47036, 170580, 79052, 92852, 43723, 121566,
    35583, 185041, 19531, 26939, 82532, 237062, 136674, 243886, 82848, 4391, 130646, 149958,
    260828, 169610, 254903, 55358, 227587, 152530, 126079, 255709, 37473, 144405, 135547, 179352,
    137382, 182036, 235260, 262763, 76738, 64913, 220326]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [21, 43, 42319, 6851, 6801, 97477, 25026, 44114, 107147, 163983, 44168, 65802, 78284, 91493,
    97496, 172726, 39838, 241, 124835, 167195, 193201, 50342, 167169, 7049, 59289, 6945, 146653,
    135892, 29213, 50477, 22659, 173950, 134053, 7562, 167682, 7247, 17142, 200658, 235528, 33710,
    218949, 179841, 7426, 18104, 188736, 137832, 7258, 162917, 39870, 85667, 59817, 120326, 42035,
    70745, 72446, 18053, 1139, 44574, 193578, 8005, 170117, 113631, 100175, 1159, 84619, 170093,
    169339, 196909, 167311, 31893, 45080, 25428, 200700, 192271, 25389, 18347, 125110, 108783,
    175846, 45268, 157214, 167239, 147521, 23018, 218603, 65167, 80748, 64277, 41241, 43488,
    44863, 18382, 25907, 17744, 8399, 95923, 117754, 2256, 206026, 184900, 164474, 23426, 145597,
    237062, 41216, 1779, 24316, 59643, 7646, 188661, 178339, 91711, 41380, 86362, 108869, 125244,
    129432, 8568, 34673, 28541, 66380, 138101, 99257, 9794, 170399, 96178, 92211, 80963, 52704,
    41445, 190092, 99628, 3348, 90027, 92852, 173117, 28587, 122341, 106444, 97964, 175363,
    115802, 60214, 45260, 23198, 65050, 18419, 9033, 125435, 121738, 8474, 120908, 118783, 41184,
    119971, 127786, 217095, 99344, 52005, 200162, 178404, 1670, 46480, 98007, 31714, 142281,
    79801, 78932, 84836, 91345, 154653, 215954, 3735, 78997, 152019, 114420, 72500, 194239, 26697,
    183802, 47036, 11277, 151050, 24703, 66977, 68161, 54483, 71582, 114597, 168732, 130065,
    32638, 175707, 11442, 20337, 224368, 71320, 138594, 73743, 47247, 125865, 109184, 243886,
    252279, 77562, 35995, 4391, 203644, 199059, 232830, 249424, 4623, 4628, 23618, 157706, 169610,
    254903, 258561, 103575, 122749, 240472, 93740, 212575, 242076, 36991, 14005, 252442, 100582,
    231116, 249605, 262160, 153556, 111363, 150215, 174875, 144405, 236339, 153729, 255612,
    101484, 250121, 99157, 206389, 57519, 265389, 15912, 85972, 240943, 202846, 182036, 203779,
    233817, 230283, 256547, 145108, 105552, 230323, 192013, 242615, 235260, 16502, 169326, 222078,
    220326]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [179075, 39790, 33943, 100704, 118216, 108758, 196866, 22739, 7088, 142, 44255, 383, 41131,
    30955, 50332, 28507, 44298, 7769, 120818, 34049, 28475, 43534, 96100, 59737, 112521, 101971,
    61275, 23180, 45130, 18365, 73108, 81379, 40293, 150942, 3224, 23502, 187902, 1008, 95996,
    24521, 50866, 129257, 115151, 112943, 184457, 214461, 76951, 9717, 184982, 45927, 11089,
    79808, 211291, 189250, 3284, 3824, 183576, 64514, 180002, 9605, 130498, 82822, 188369, 148212,
    233429, 229562, 255819, 111956, 133615, 87272]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [23965, 221318, 25043, 118216, 120483, 41115, 44298, 140240, 72668, 7088, 40760, 44195, 142,
    383, 86474, 25593, 22739, 39853, 102139, 8999, 61275, 41131, 7769, 120818, 164051, 28507,
    101971, 17727, 23180, 45130, 50866, 112383, 81379, 211291, 125824, 77480, 225222, 59978,
    95996, 41151, 24521, 18365, 50848, 60009, 73108, 115151, 51196, 155773, 102462, 121831, 9717,
    38965, 45929, 19848, 86333, 221023, 183557, 54371, 157441, 10042, 11223, 189250, 3284, 3364,
    231875, 183576, 64514, 187902, 9605, 27006, 130498, 260161, 82822, 188369, 4508, 148212,
    254531, 241832, 233429, 229562, 37377, 87337]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [23965, 179075, 39790, 63804, 24993, 25043, 100704, 44446, 44298, 41131, 17875, 6890, 70587,
    40959, 145440, 212459, 17596, 72678, 115052, 43534, 151596, 3224, 101971, 28475, 7716, 40293,
    9654, 150942, 66461, 41151, 120770, 50848, 50866, 45167, 73108, 51196, 7928, 184457, 121201,
    107715, 79808, 117775, 157441, 46907, 40101, 3364, 231875, 64524, 125824, 77480, 9605, 130498,
    188369, 36110, 55358, 227587, 148212, 55444, 191044, 250111, 100066, 211912, 210510, 135547,
    64913]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [23965, 179075, 39790, 25043, 25108, 100704, 118216, 41115, 31228, 120483, 40760, 140240, 70587,
    50410, 44298, 72664, 142, 183033, 430, 212459, 41131, 17727, 17596, 87421, 115052, 44233,
    101971, 61275, 72676, 7716, 102139, 51196, 40293, 99610, 225222, 120770, 50848, 45167, 125169,
    214461, 121201, 107715, 45929, 19848, 9332, 211291, 11223, 40101, 3364, 231875, 184064, 66569,
    64524, 187902, 125832, 226462, 62108, 164903, 130498, 260161, 227587, 5345, 37377, 230838,
    94586, 162254]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [59088, 22212, 59134, 79442, 16844, 30853, 24006, 158444, 63917, 24053, 6899, 28416, 137394,
    149827, 41994, 217309, 70992, 108758, 59433, 193039, 7011, 126792, 146635, 50361, 64998,
    40857, 17201, 25158, 40254, 167151, 64028, 29140, 68830, 7096, 22367, 25366, 64012, 29360,
    65779, 33634, 50442, 40515, 189754, 7326, 234470, 50919, 119016, 34136, 59611, 34188, 99322,
    18193, 22832, 87672, 1222, 84468, 72907, 22635, 78295, 150489, 158907, 203422, 124973, 7445,
    218945, 90735, 51105, 71030, 127395, 63958, 59558, 120875, 41019, 50705, 164249, 120736,
    60098, 69093, 17921, 211175, 34426, 7669, 214727, 84520, 28669, 184425, 89711, 59727, 65093,
    8332, 70323, 29227, 84598, 51070, 42092, 117553, 107592, 51212, 8350, 51486, 107674, 86063,
    18382, 95873, 164184, 184576, 17596, 1783, 95996, 71115, 1091, 7465, 7213, 168826, 119867,
    188331, 65110, 106043, 71447, 185096, 101975, 68088, 22937, 38921, 141854, 31688, 184467,
    3669, 151127, 219174, 150924, 151596, 168017, 18573, 217125, 99428, 38795, 98007, 142135,
    138358, 46627, 198353, 137478, 11112, 35748, 10019, 176922, 125408, 10819, 50733, 119362,
    127774, 158523, 60848, 129855, 212142, 23296, 125494, 136611, 77052, 146830, 212473, 92042,
    217365, 61001, 155232, 152161, 9289, 85704, 121951, 86444, 229794, 225628, 92602, 200102,
    47346, 188854, 3185, 157298, 46937, 176876, 130034, 2417, 195421, 164631, 157086, 182336,
    3566, 176679, 29750, 74113, 46325, 81116, 38865, 97964, 129787, 206013, 102992, 125863,
    141322, 96392, 108904, 184937, 38669, 129828, 101710, 1947, 65222, 160364, 107047, 32203,
    51716, 2912, 113602, 198868, 60933, 2253, 158991, 198747, 46017, 184753, 160411, 206467,
    46093, 9825, 19901, 101654, 220611, 217437, 46795, 117814, 129944, 106764, 65249, 46834,
    77315, 10002, 164953, 117854, 87879, 66894, 234080, 164783, 105914, 125714, 20277, 125345,
    11422, 61878, 71584, 185238, 165066, 74056, 78876, 114435, 195073, 138229, 121602, 127148,
    9569, 10626, 10678, 54275, 20441, 169090, 82116, 29898, 216336, 194261, 212807, 164682,
    184849, 200162, 45494, 138101, 46681, 145656, 70377, 167997, 46905, 120035, 102879, 40139,
    61920, 85059, 11982, 106001, 102919, 175969, 12033, 121100, 109179, 47657, 74148, 181051,
    209620, 207039, 78444, 130388, 242827, 227492, 12385, 109665, 252279, 130578, 118602, 148091,
    12504, 27113, 55263, 122541, 27157, 152487, 177223, 147082, 118023, 118035, 194097, 228299,
    178638, 231916, 251910, 128094, 245274, 245281, 171252, 251198, 62440, 13273, 246486, 110255,
    256397, 148359, 83397, 171272, 85928, 233332, 27267, 258966, 202337, 160035, 251205, 106918,
    262500, 230482, 139076, 237367, 27301, 20952, 259752, 165655, 55794, 186012, 224487, 222868,
    193344, 110590, 213707, 188592, 55998, 265707, 242475, 107129, 202504, 155567, 244966, 204784,
    48498, 128210, 222377, 80290, 234234, 48659, 187548, 14583, 201191, 227046, 111259, 177673,
    257178, 140850, 230094, 180189, 56814, 48820, 94399, 112680, 112981, 235030, 5882, 5895,
    232849, 226014, 182708, 213805, 178881, 248558, 157005, 240015, 254729, 6246, 126328, 27601,
    63141, 108750, 15279, 144485, 123836, 237956, 206678, 243597, 106484, 215419, 230177, 223255,
    117416, 70091, 237996, 225409, 117447, 112831, 260315, 6500, 250258, 263527, 227002, 216995,
    210562, 33181, 263448, 120308, 139939, 246861, 15605, 113020, 159348, 105211, 210589, 156220,
    262929, 245709, 239577, 240334, 146274, 161920, 105539, 178132, 40375, 187024, 39657]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [179004, 178191, 239513, 149000, 219054, 223432, 206231, 21949, 192039, 205424, 205468, 133771,
    203685, 133836, 253327, 250760, 101612, 76748, 145389, 133984, 178243, 124762, 255863, 222595,
    105787, 238322, 90652, 151519]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [30836, 44111, 33939, 179075, 72356, 39798, 67967, 29125, 39786, 140, 77901, 97496, 44142,
    63804, 76862, 225585, 22505, 39821, 98115, 167160, 22578, 65818, 17293, 38540, 17184, 59240,
    22654, 189634, 59458, 90876, 137418, 78330, 50608, 137703, 6894, 173674, 158450, 27928, 50585,
    31869, 28408, 17257, 212459, 22611, 150980, 115054, 196866, 34250, 69111, 113025, 31846,
    44375, 28034, 26381, 120818, 167861, 29430, 16953, 41218, 51100, 60039, 96001, 86074, 45039,
    40994, 34345, 60332, 237595, 99480, 64439, 195358, 74194, 85724, 194806, 107600, 3646, 119191,
    22912, 164021, 18925, 77128, 91692, 42079, 41091, 81675, 86381, 9682, 78417, 136808, 8749,
    8555, 164565, 65425, 107772, 66829, 114404, 20079, 11032, 197613, 174560, 129649, 11549,
    108062, 217197, 183592, 176302, 100820, 32718, 79509, 4038, 43556, 142256, 108071, 82599,
    108214, 159844, 244173, 88705, 207740, 74763, 122681, 225460, 101883, 206640, 135447, 191280,
    234999, 131989, 220698, 199650, 76003, 111631, 221282, 226067, 31142, 248949, 175692, 89578,
    218319]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [22252, 22383, 126875, 6842, 22345, 63875, 6825, 135875, 44633, 100704, 70620, 40774, 31893,
    30889, 33962, 50377, 63930, 25699, 134081, 203947, 207403, 118216, 44263, 84505, 120755,
    142065, 189564]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [22252, 22383, 33954, 135875, 24993, 145440, 239, 70620, 31893, 50377, 189687, 225222, 38525,
    31453, 203947, 156435, 7118, 25699, 118216, 63930, 120754, 29485, 86174, 31963, 190023,
    112875, 106732, 128998, 189564]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [22252, 63735, 6825, 189687, 135875, 6842, 22345, 100704, 40774, 30889, 63930, 134081, 145440,
    50377, 120754, 150045, 30007, 126992, 46367, 142065, 82624, 189564]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [6842, 63735, 6825, 189687, 100704, 59289, 24993, 118216, 40774, 124849, 7118, 25699, 134184,
    31453, 145440, 60178, 18218, 60060, 120754, 154637, 106732, 126992, 152254, 160219]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [30836, 39798, 67967, 6823, 179075, 72356, 118216, 39790, 24993, 63804, 39811, 97496, 65818,
    91493, 225585, 38540, 145440, 76862, 117533, 189687, 149853, 22578, 50342, 7118, 87630, 59289,
    22460, 17188, 59240, 6894, 50585, 44609, 150980, 225222, 189634, 151798, 31453, 183733, 17235,
    70711, 7928, 40961, 41218, 164233, 16953, 22611, 64067, 40293, 9071, 195358, 32472, 183221,
    184703, 33751, 38638, 25699, 167861, 113025, 61343, 119344, 134306, 179165, 69480, 43723,
    60178, 24316, 120754, 7239, 31957, 190023, 136808, 112851, 121007, 8555, 106732, 46057, 19263,
    46858, 79808, 99652, 187863, 10385, 62072, 28075, 91692, 184457, 60462, 121311, 64439, 19192,
    19204, 185018, 66422, 65465, 26624, 11835, 117771, 114422, 86715, 187442, 47541, 134757,
    215859, 121512, 113441, 183344, 42755, 44011, 26840, 130239, 67033, 218405, 173003, 101255,
    53132, 20354, 11488, 96907, 11549, 19518, 234114, 86029, 82550, 65600, 35717, 77480, 189564,
    88458, 130562, 120467, 230444, 146576, 160643, 148212, 13094, 74763, 122681, 200359, 225460,
    191280, 148525, 62965, 144461, 161595, 57074, 114898, 259273, 221091, 77793, 173493, 196547,
    231612, 249357, 58360, 209548, 192142, 160219, 43385, 175692, 223552]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [33939, 140, 77901, 22383, 27928, 44142, 29125, 59458, 158450, 59219, 90876, 17048, 50608,
    201254, 22654, 173674, 137418, 29503, 31893, 86074, 120818, 147488, 29430, 78417, 28408,
    50377, 78330, 7976, 29485, 42079, 115054, 69111, 71239, 237595, 92900, 43970, 66122, 78739,
    60039, 73108, 78893, 141087, 203947, 59737, 129489, 86381, 107772, 128944, 52214, 11032,
    163786, 128998, 194806, 176294, 4038, 138291, 244173, 88705, 220698, 199650, 31142, 220052,
    38163, 237356, 218319]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [33939, 6801, 140, 77901, 22280, 27920, 187319, 100704, 29125, 202, 167169, 188733, 7376,
    124849, 89667, 137418, 90876, 120346, 22654, 22472, 213132, 141087, 115054, 63861, 28035,
    17048, 29485, 42079, 203947, 18171, 38936, 127475, 180980, 60039, 50866, 73108, 29914, 155773,
    43534, 59737, 129533, 128944, 61693, 52280, 43970, 163786, 128998, 82848, 107483, 260756,
    235260, 38163]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [44111, 77901, 140, 29125, 100704, 44142, 28034, 59458, 124849, 27928, 63735, 158450, 115054,
    89667, 137418, 119191, 60060, 50608, 69111, 233164, 31846, 86074, 120818, 141087, 29430,
    22654, 212459, 60039, 45039, 1139, 42079, 203947, 129489, 86381, 9682, 154637, 142358, 76964,
    183285, 61693, 61716, 11844, 226613, 125372, 194806, 183592, 39261, 152254, 199003, 55023,
    88705, 143111, 220698, 221282, 31142, 240821, 196638, 85812, 89578]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [30864, 169376, 27920, 44142, 28035, 100704, 124849, 63735, 167169, 31893, 50608, 87633, 89739,
    29430, 89667, 33613, 7376, 34241, 207018, 227100, 59152, 212459, 200700, 45039, 60060, 28006,
    233164, 127755, 227429, 29170, 7959, 31351, 73108, 155773, 129489, 86381, 169409, 38936,
    154637, 162756, 73391, 66476, 54011, 237276, 226613, 128998, 125372, 194806, 18829, 89944,
    183592, 11682, 39261, 237070, 109643, 152254, 262000, 141453, 36354, 107483, 240821, 235260,
    239784, 89578]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [44111, 6825, 39798, 67967, 179075, 72356, 29125, 77901, 63735, 44142, 6842, 39821, 63832,
    27928, 39790, 100704, 76862, 44147, 225585, 22505, 65818, 17257, 50411, 7062, 7003, 29460,
    22654, 28034, 59271, 173674, 79683, 145440, 44393, 40774, 212459, 158450, 50585, 135849,
    17293, 137418, 25063, 17532, 50608, 44633, 17184, 45039, 60060, 137665, 31790, 31871, 31942,
    80763, 89667, 97843, 44609, 150980, 115054, 187368, 115157, 18218, 7959, 96001, 167861,
    247467, 16953, 59458, 119191, 51100, 60178, 164021, 65177, 86351, 233164, 52803, 4038, 108071,
    22912, 18310, 86074, 120754, 18925, 84810, 65151, 86381, 250062, 29955, 121883, 25656, 227100,
    108107, 107772, 40648, 20079, 102780, 194806, 129750, 34938, 82599, 126992, 60196, 33751,
    31351, 24323, 34345, 77128, 1139, 29430, 31846, 51932, 78417, 164342, 81740, 137992, 8749,
    42575, 96248, 1927, 200718, 25782, 154637, 8555, 19192, 164474, 195358, 89765, 30007, 80934,
    29249, 52612, 84938, 183285, 174560, 86715, 105952, 226615, 30181, 127183, 125374, 183592,
    176302, 66594, 100820, 32718, 82550, 43556, 142256, 3646, 32749, 35717, 142065, 82624, 79148,
    55023, 122681, 47785, 174745, 131231, 261693, 181446, 204469, 36809, 236046, 144152, 222141,
    113109, 220698, 62965, 139537, 132092, 177896, 31142, 205338, 240821, 196638, 89578, 244043]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [30836, 38540, 97625, 44460, 22578, 34250, 6894, 97496, 90876, 134081, 63804, 189100, 31453,
    453, 59240, 28551, 7902, 99480, 134306, 74194, 101201, 53221, 46367, 13096, 191280]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [30836, 38540, 59289, 7928, 22578, 6894, 97496, 134081, 63804, 189687, 59240, 69111, 62072,
    124849, 28551, 31453, 92086, 134306, 61716, 114422, 101201, 53221, 74763, 191280, 259273,
    105366]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [38540, 44460, 7026, 25261, 63875, 97625, 28551, 167828, 189717, 96411, 50668, 6890, 22697, 453,
    45091, 38893, 18391, 9145, 204004, 124849, 7654, 189100, 134081, 198057, 31453, 44657, 7902,
    178310, 145490, 134306, 84482, 115511, 197613, 235537, 61716, 53221, 46367, 123414, 259273,
    105366]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [63763, 38540, 63875, 7026, 59289, 45091, 28551, 167828, 81320, 33613, 1363, 6890, 22697, 38893,
    18391, 87647, 61716, 124849, 25261, 7654, 189100, 134081, 44657, 178310, 162296, 145488,
    106732, 115511, 190303, 235541, 53221, 235988, 123414, 191280, 259273, 105366]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [30836, 39798, 30864, 63735, 39790, 24993, 107146, 63804, 44142, 100704, 27920, 97496, 65818,
    124849, 31893, 6890, 17293, 225585, 189687, 38506, 28034, 25079, 7003, 59152, 25261, 145440,
    59289, 40274, 17235, 212459, 89667, 33613, 98986, 50608, 87633, 7700, 7928, 17188, 70711,
    65177, 29503, 31453, 164233, 89739, 233164, 150980, 220833, 59675, 28006, 207018, 29430,
    18925, 50762, 117543, 95844, 65151, 29704, 211160, 40293, 78024, 183221, 64067, 31986, 45039,
    60060, 25699, 1139, 113025, 160327, 195358, 7959, 41150, 59992, 23198, 34345, 207073, 117666,
    192275, 86381, 178310, 2764, 127855, 30007, 52747, 11682, 62072, 29170, 60178, 200700, 120754,
    38638, 31351, 24323, 197552, 164274, 60368, 79582, 136800, 8749, 112851, 142358, 89858, 92579,
    70388, 96542, 134528, 11835, 46859, 52803, 43723, 101255, 194806, 217193, 82550, 93087, 45080,
    18218, 8314, 169409, 127755, 164338, 154637, 8555, 121311, 106732, 19192, 195508, 92251,
    227429, 60516, 80904, 18646, 9332, 23446, 73391, 11822, 235541, 78969, 183285, 79808, 102780,
    114422, 115409, 32556, 129667, 215859, 54011, 67033, 91012, 10385, 61978, 32645, 62014,
    237276, 224368, 39193, 226613, 164863, 30181, 125372, 18829, 19518, 11622, 183592, 90159,
    100820, 12068, 3632, 39261, 126992, 134403, 71364, 108214, 82624, 82671, 134911, 242249,
    103169, 198989, 152254, 189564, 54867, 262000, 265864, 141453, 188065, 160643, 255677, 236757,
    192800, 190762, 116412, 13515, 83557, 90494, 204396, 80325, 107483, 191280, 220698, 148525,
    70006, 62965, 219793, 139537, 242982, 118135, 177801, 168199, 238830, 182809, 43296, 172164,
    259273, 154365, 161806, 240821, 166658, 205376, 58442, 239784, 231827, 38212, 160219, 259108,
    89578, 89647, 259722]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [44111, 179075, 6825, 72356, 169376, 67967, 29125, 76862, 6842, 39811, 118216, 22505, 38540,
    22654, 189634, 137418, 7062, 59458, 7118, 50585, 40774, 16953, 22611, 86074, 44609, 250062,
    25656, 31790, 167861, 78417, 227100, 76964, 174560, 79148, 120467, 235893, 244179, 74763,
    31142]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [21, 6823, 169376, 72356, 118216, 22396, 167682, 39811, 38540, 7118, 41216, 50585, 44609, 7376,
    34241, 194038, 61343, 16953, 59681, 155773, 146799, 40961, 19263, 32472, 89944, 167169, 59401,
    184703, 33749, 29485, 91711, 195323, 162296, 38936, 121007, 179165, 84690, 184775, 192428,
    19410, 173003, 113474, 77105, 141127, 237070, 130562, 120467, 69812, 244179, 74761, 180328,
    110323, 175747, 249357]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [44111, 179075, 72356, 6842, 76862, 63875, 44255, 22505, 22654, 7026, 44393, 189100, 40774,
    86192, 158450, 16953, 137418, 59458, 50585, 44609, 7062, 167828, 81320, 28612, 25656, 84690,
    28440, 59685, 77128, 78893, 31790, 77965, 192465, 162296, 137992, 183053, 227100, 107772,
    69459, 174671, 76964, 80934, 192518, 164728, 26702, 82304, 61756, 113474, 127183, 34938,
    183835, 79148, 235893, 55023, 162474, 124149, 50100]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [44111, 21, 118216, 22396, 6842, 169376, 167682, 63875, 31429, 7118, 167169, 28384, 34241,
    28440, 81320, 60757, 78568, 226484, 50342, 86192, 164213, 59681, 1363, 210790, 31790, 182240,
    167828, 33749, 29485, 106617, 59753, 77965, 84644, 162296, 179165, 84690, 174671, 19263,
    109110, 26702, 192428, 93246, 113474, 237070, 130562, 120467, 235893, 244179, 194923, 162474,
    74875, 78167, 180328, 175747]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [30836, 21, 24993, 22212, 100704, 39790, 30853, 107146, 187319, 44160, 91493, 167169, 126792,
    31893, 78284, 149853, 225222, 124835, 167682, 17188, 25366, 212459, 29213, 7118, 135892,
    25261, 59289, 25490, 227388, 40959, 197498, 155318, 170093, 106617, 203418, 7376, 34241,
    200700, 33749, 29225, 17596, 86481, 7716, 117543, 59863, 164233, 29683, 41216, 44863, 7239,
    25907, 34349, 60060, 98986, 65918, 164184, 18347, 7638, 25507, 65095, 170151, 81160, 40293,
    34426, 91792, 29485, 59898, 97976, 231856, 164213, 51196, 18301, 155773, 59922, 7928, 8350,
    70745, 22832, 31986, 91711, 24316, 41150, 41346, 178366, 117674, 61343, 81757, 78024, 162296,
    125244, 179165, 77098, 19263, 9332, 45107, 38737, 184876, 189216, 117741, 117799, 184467,
    29161, 168017, 60933, 179866, 80861, 2256, 184995, 150942, 167927, 106041, 52174, 81598,
    46637, 151995, 46057, 160409, 241022, 184457, 164274, 183757, 46512, 68118, 154637, 19192,
    158991, 78712, 46681, 96573, 81879, 93260, 179526, 42485, 81918, 35500, 109315, 82399, 203456,
    39060, 217115, 115433, 164631, 99636, 18683, 175707, 85059, 10385, 173003, 20374, 240249,
    92949, 92981, 89944, 121100, 66602, 81274, 29898, 4095, 93087, 125865, 237070, 71364, 18573,
    98007, 34673, 125315, 183285, 26664, 114420, 87879, 234088, 46937, 134757, 163399, 157321,
    20225, 41478, 113412, 23502, 40101, 24703, 66977, 157335, 119914, 147003, 150000, 225289,
    99652, 168732, 242802, 34881, 173117, 11397, 157086, 61998, 187874, 101253, 237276, 164863,
    185240, 125372, 64544, 190275, 170696, 214760, 170554, 115659, 134801, 82550, 82567, 62072,
    39261, 176922, 165089, 164951, 102537, 35748, 3110, 66476, 47541, 152060, 26192, 92790,
    152064, 93292, 211227, 71582, 66571, 183344, 217410, 138231, 93422, 90159, 113067, 145712,
    42048, 157496, 47657, 82624, 79128, 214855, 229723, 236611, 117981, 261224, 54867, 220685,
    130562, 262000, 260177, 74710, 140591, 118606, 141453, 150096, 12504, 109805, 77625, 254870,
    125877, 169424, 258872, 185597, 221508, 181148, 213487, 130711, 125976, 252585, 231076, 36150,
    4575, 230723, 12768, 71877, 4628, 71899, 235567, 218741, 23618, 136144, 36228, 36271, 251175,
    204277, 146576, 110048, 55358, 181272, 227587, 260732, 236757, 103596, 36354, 13094, 209353,
    165431, 86885, 244179, 74761, 138878, 245285, 255709, 236776, 181350, 190762, 258917, 127025,
    152725, 88820, 86973, 232917, 152820, 138984, 77675, 39471, 160769, 27285, 13565, 242984,
    250111, 239543, 132170, 153556, 41663, 163227, 6085, 37473, 41711, 153656, 150215, 174875,
    217216, 199592, 260129, 33085, 6271, 260756, 218328, 176452, 123787, 231995, 15307, 211912,
    254069, 99157, 250132, 137459, 191463, 255185, 94821, 199635, 237983, 206713, 202632, 63276,
    132759, 243962, 195162, 212361, 23824, 166417, 209489, 206389, 238063, 197466, 247308, 227000,
    212958, 217005, 43319, 263448, 15542, 263474, 172181, 15564, 57621, 154365, 161806, 162647,
    166620, 15888, 178086, 49806, 264048, 39560, 250154, 163075, 182036, 98714, 179924, 232658,
    257935, 43370, 133517, 187020, 105499, 16313, 161920, 70235, 85985, 256315, 39657, 222008,
    223762, 21900, 178191, 235260, 196724, 248668, 40747, 219063, 209095, 16502, 214237, 133840,
    63706, 126658, 209548, 223488, 124555, 250391, 221004, 43385, 222104, 242706, 64913, 76832,
    222603, 136543, 196859]
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, -1, -2) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [59088, 179075, 6801, 6823, 63804, 25026, 22396, 39798, 27920, 24006, 158444, 97496, 6894,
    117533, 137394, 63917, 50361, 17222, 202, 146635, 22367, 28384, 16953, 50342, 124849, 25428,
    29394, 91600, 145440, 63958, 149827, 87633, 218949, 125067, 51148, 25699, 150980, 170185,
    28035, 17074, 124973, 183733, 167311, 107592, 64101, 183221, 59727, 18193, 73108, 173691,
    151127, 72492, 188331, 138358, 46017, 51623, 34868, 19490, 127148, 18041, 41011, 29914, 78893,
    90735, 38921, 10847, 141854, 40020, 197762, 121311, 201894, 92251, 150045, 69459, 152161,
    69480, 238684, 43723, 61912, 180980, 129731, 64067, 60178, 70323, 7671, 151596, 38936, 162756,
    79808, 118504, 41445, 11840, 35822, 52261, 118527, 195421, 102879, 52280, 121512, 11422,
    26840, 61920, 62014, 128998, 60653, 18829, 12033, 9569, 88236, 3552, 243886, 252279, 12450,
    35995, 120467, 148091, 55263, 208913, 235665, 55444, 129036, 207691, 62440, 250947, 13299,
    243153, 107515, 63018, 111363, 188162, 254729, 114898, 94761, 135547, 94805, 195268, 225409,
    132819, 175745, 221091, 256724, 133474, 105524, 85534, 235810, 239513, 219052, 21941, 253327,
    250760, 160219, 203355, 76738, 22112]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [118216, 67967, 39811, 24053, 70711, 22280, 28454, 29140, 22654, 225585, 7096, 59238, 164249,
    28416, 217309, 40961, 184703, 7213, 34394, 32476, 120326, 50866, 59611, 59711, 18171, 79879,
    136808, 134306, 9818, 11112, 28075, 101975, 107674, 91692, 84468, 72907, 203947, 108908,
    119344, 9035, 129533, 128944, 8985, 43970, 218405, 99718, 86029, 10626, 9605, 136672, 82848,
    148212, 166100, 120308, 250347, 249357, 95663, 105792]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [118216, 97477, 44114, 169376, 77917, 28454, 59465, 22280, 38548, 44298, 217309, 168888, 72804,
    120326, 184606, 32476, 192271, 25389, 107932, 59711, 221337, 41380, 41184, 127755, 136808,
    9818, 102557, 114597, 65167, 101975, 1159, 23198, 91692, 119344, 9035, 115248, 227429, 215954,
    128944, 151734, 8985, 193232, 152019, 73885, 43970, 61175, 31030, 218405, 137932, 126967,
    185043, 86029, 127948, 122355, 9605, 109184, 93471, 4279, 188369, 169610, 254903, 148212,
    57452, 221866, 49761, 39681, 172653, 220326]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [118216, 39811, 24053, 169376, 70711, 25158, 22280, 29140, 31429, 7096, 38548, 29360, 184703,
    217309, 214727, 84520, 164249, 28416, 70992, 25079, 208757, 194038, 40961, 84810, 92323,
    32472, 101975, 59992, 7213, 91692, 120875, 136808, 11112, 45080, 28075, 7959, 107674, 89711,
    127755, 150924, 227429, 46093, 164783, 125714, 218405, 32645, 53104, 85750, 250776, 86029,
    10626, 159490, 141322, 9605, 163019, 195796, 69812, 260638, 148212, 166100, 112981, 118135,
    177801, 126328, 223242, 238830, 186602, 43296, 120308, 249357]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [25043, 169376, 29360, 22280, 39838, 430, 59401, 28454, 29140, 31429, 173950, 38548, 42035,
    208757, 44386, 72804, 44298, 40478, 217309, 25079, 25461, 194038, 24323, 120875, 51204,
    233164, 120326, 86152, 26378, 59992, 50848, 107932, 9035, 92323, 206467, 9818, 102557, 66461,
    250776, 45080, 51332, 101975, 7959, 40458, 25389, 7213, 23198, 25444, 127755, 217125, 46558,
    179725, 52509, 130065, 218407, 90073, 179566, 185224, 137932, 85750, 10626, 127948, 122355,
    109184, 93471, 247756, 67221, 169610, 69812, 122698, 112981, 163206, 223240, 221866, 43296,
    220326, 235836]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [22280, 6801, 6823, 25026, 22396, 97477, 25043, 169376, 117533, 97496, 39838, 77917, 17222, 202,
    40760, 44298, 44233, 28454, 172726, 28440, 430, 22815, 38548, 42035, 50342, 59271, 17074,
    65802, 25699, 44386, 25428, 125067, 137832, 182967, 169339, 193578, 173950, 189100, 107932,
    50847, 91600, 102139, 17737, 50848, 72804, 201870, 141086, 25938, 64101, 80748, 218949,
    183733, 40478, 25389, 64036, 188770, 134073, 201967, 95911, 173691, 164166, 8399, 167311,
    170185, 227406, 31714, 52509, 45080, 65167, 50538, 28635, 85667, 41075, 23232, 9033, 119971,
    53526, 64426, 8568, 179725, 197796, 91345, 154653, 69480, 9818, 145569, 102875, 52280, 179566,
    120326, 1159, 40458, 120770, 10847, 9654, 204026, 127755, 38936, 1755, 28541, 26037, 69459,
    42215, 125634, 96178, 72500, 66461, 238684, 226639, 184294, 32597, 3448, 130065, 70419,
    180980, 137932, 126967, 100850, 125817, 122095, 125824, 127948, 29030, 64067, 125110, 23198,
    170448, 163746, 98016, 141900, 151734, 152019, 194239, 102557, 11840, 169511, 190271, 196886,
    3348, 74027, 211202, 71288, 187863, 64524, 135931, 11442, 20337, 231782, 35558, 218407, 90073,
    88180, 173204, 19487, 129735, 88236, 82519, 53349, 77105, 226462, 109184, 115802, 93471,
    243886, 247756, 35995, 199059, 122505, 178579, 169610, 150120, 235669, 254957, 240415, 152629,
    122749, 130951, 227624, 244281, 33035, 111363, 166188, 200476, 144405, 63135, 144461, 126328,
    94670, 157173, 6362, 223240, 94805, 75813, 106497, 132676, 243614, 225396, 262258, 247179,
    221866, 256724, 262486, 31154, 255820, 76428, 68545, 226197, 145175, 38162, 141731, 231764,
    160303, 220326, 235836]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [59088, 23965, 44114, 63804, 179075, 22363, 6890, 168888, 124849, 25079, 87403, 247342, 59319,
    7562, 145440, 22659, 40504, 140240, 175792, 59727, 146627, 438, 18193, 26378, 101971, 192271,
    73108, 178339, 151127, 127786, 8899, 158993, 32476, 128944, 183272, 106444, 10439, 65528,
    234683, 12033, 122355, 138666, 252279, 258561, 148318, 152672, 262160, 236339, 135547, 228683,
    57452, 226120, 106376, 249866, 260077]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [43, 23965, 63763, 44114, 25108, 22363, 41115, 68769, 179075, 40504, 168888, 163983, 125087,
    41131, 31228, 72399, 7562, 22659, 17727, 149827, 146627, 59319, 6945, 438, 924, 72664, 26378,
    18053, 200658, 18104, 60129, 233164, 34955, 84836, 62108, 140240, 64257, 1779, 192271, 87421,
    178339, 18171, 35324, 108037, 189584, 121330, 52704, 183272, 26734, 119752, 248982, 20355,
    82619, 252279, 258561, 262160, 104534, 236339, 263706, 191691, 226120, 260077]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [59088, 27920, 29360, 6890, 22363, 63804, 31429, 41107, 25079, 17324, 59401, 208757, 50361,
    50750, 145440, 124849, 146627, 128983, 140240, 86152, 42234, 26378, 25461, 207071, 59727,
    233164, 34955, 20355, 185224, 74111, 62108, 51332, 60178, 87421, 25444, 840, 141854, 129516,
    71387, 127765, 217125, 189586, 206461, 45552, 11422, 61912, 190159, 122355, 77480, 252279,
    221119, 185760, 122698, 222839, 112981, 135547, 153776, 43296, 70221, 239513, 124419, 16642,
    260077]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [59088, 23965, 63763, 44114, 25108, 29360, 6890, 41115, 68769, 247342, 208757, 25079, 50750,
    163983, 438, 924, 96027, 140240, 107035, 8290, 44428, 17727, 26378, 178339, 207071, 233164,
    128983, 39936, 74111, 62108, 59401, 87403, 87421, 25461, 109045, 214774, 34955, 127765,
    127786, 217125, 189586, 128944, 248982, 20355, 106010, 185224, 121619, 138274, 122355, 82619,
    77480, 42815, 258561, 262160, 236339, 57115, 153776, 228683, 226120, 124419, 260077, 244792]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [59088, 6823, 63804, 22396, 39798, 27920, 24006, 63735, 169376, 97496, 63917, 6894, 137394,
    29360, 44296, 173665, 225585, 31429, 59152, 59401, 50361, 217309, 22363, 25079, 146635, 28384,
    70711, 50342, 40774, 42035, 29140, 38548, 127113, 208757, 33613, 28416, 145440, 146799,
    120754, 124849, 81320, 87633, 59558, 218945, 194038, 29170, 24323, 81661, 150980, 124973, 840,
    233164, 1363, 120875, 120736, 51623, 101975, 7959, 50848, 59681, 23198, 25444, 84810, 89711,
    159771, 164338, 92323, 61878, 61912, 85750, 3566, 183221, 64067, 59992, 38638, 7213, 59727,
    107592, 38921, 141854, 60368, 102693, 206467, 69480, 129540, 61690, 11112, 192428, 102879,
    43723, 39091, 125714, 149444, 61920, 20355, 185224, 102590, 127948, 122355, 212942, 32749,
    141322, 45080, 7465, 45091, 7671, 189884, 102463, 197552, 127755, 151596, 188331, 142358,
    138358, 227429, 152161, 9289, 96475, 84581, 118494, 46859, 79808, 118504, 10029, 164783, 2417,
    81995, 52989, 20277, 114597, 35842, 62014, 18829, 250776, 10626, 88236, 77105, 11682, 12068,
    226462, 79078, 164903, 141127, 77480, 109184, 148091, 82855, 67163, 165341, 27137, 214959,
    69796, 160643, 116299, 69812, 229912, 235665, 142884, 178638, 194908, 122698, 197849, 233310,
    36654, 180328, 112981, 177801, 37537, 94761, 137259, 224356, 94805, 186602, 43296, 175747,
    261764, 181982, 137350, 248372, 223746, 235811, 218881, 21949, 262752, 208735]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [30864, 118216, 24053, 70992, 64998, 59433, 202, 158444, 17222, 193031, 16953, 207018, 38540,
    25699, 84520, 40961, 25428, 63958, 65151, 68830, 184703, 31351, 84468, 50762, 95844, 90735,
    192275, 151127, 121007, 195358, 164507, 38865, 18193, 168826, 214727, 150924, 155232, 52509,
    84690, 85704, 175969, 127148, 9569, 46325, 82116, 3632, 252279, 120467, 188065, 208913,
    207691, 110323, 118135, 178881, 240821, 253327, 160219]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [33954, 17071, 39838, 17222, 430, 25026, 202, 173950, 72804, 16953, 25428, 207018, 189100,
    118430, 183733, 84521, 167311, 42234, 63958, 170185, 47678, 28440, 86152, 25699, 52509,
    102557, 238684, 52280, 54037, 100820, 87413, 25461, 151127, 121007, 179725, 141900, 66461,
    32567, 3448, 92925, 11422, 137932, 82112, 38865, 243886, 252279, 12450, 35995, 122516, 208913,
    13299, 74869, 74944, 222839, 111363, 240205, 135547, 139820, 253327, 250760, 146429, 220326,
    235836]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [59110, 30864, 17071, 24053, 63875, 59433, 404, 207022, 158444, 193039, 68830, 45039, 31790,
    29704, 60757, 25699, 63958, 50762, 214727, 65151, 23239, 28440, 38506, 167828, 44957, 31351,
    84468, 99322, 78568, 95844, 29430, 192275, 178310, 255996, 30007, 100820, 226484, 38865,
    18016, 1190, 65177, 18925, 168826, 51264, 192234, 77965, 151127, 127774, 150924, 195358,
    168045, 155240, 206461, 93246, 92925, 142335, 127148, 74111, 9569, 53330, 46325, 3632, 202093,
    180212, 120467, 250501, 74869, 118135, 178881, 75903, 191637, 139820, 240821, 58237, 250760,
    160219]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat := [6785]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [167109, 6823, 22396, 25026, 63735, 169376, 33954, 97494, 39838, 40760, 6890, 202, 438, 29360,
    44296, 17071, 28440, 44233, 28384, 28416, 40774, 50361, 50505, 31429, 42035, 50342, 17324,
    430, 59152, 25079, 41107, 127113, 38548, 124849, 29140, 173950, 59401, 86152, 68074, 59271,
    44975, 208757, 84383, 84521, 50750, 72804, 107035, 201870, 189100, 207071, 193578, 59681,
    64036, 95911, 218949, 183733, 194038, 167311, 40478, 140240, 25461, 50690, 87633, 170185,
    25428, 715, 42087, 840, 24071, 50848, 118430, 59727, 8399, 51204, 233164, 147738, 45080,
    18888, 183025, 42234, 50538, 7777, 59992, 1363, 1139, 45268, 29705, 119971, 60368, 159775,
    180861, 66293, 96261, 179725, 26033, 198353, 128983, 20355, 85750, 125824, 190159, 47678,
    183221, 7959, 1091, 17737, 87421, 25444, 141854, 29234, 34955, 71387, 89819, 32430, 188331,
    100184, 189944, 31714, 73330, 52509, 91345, 152175, 92323, 72500, 238684, 176880, 102875,
    3448, 39936, 54037, 20337, 61920, 64529, 185224, 137932, 126967, 102590, 73441, 74111, 11678,
    62108, 77480, 51332, 60178, 71115, 45091, 120770, 23198, 77140, 129516, 127755, 164338,
    150540, 121007, 115248, 121311, 170448, 28541, 201894, 92251, 150045, 189275, 137875, 154653,
    141900, 45552, 70888, 162756, 118494, 102557, 147775, 192428, 35822, 32567, 226639, 169511,
    190271, 32597, 47615, 19364, 43723, 39091, 114597, 71288, 61808, 42756, 142180, 61897, 35558,
    61912, 125817, 18829, 11682, 127948, 122355, 79078, 96926, 29030, 164903, 109188, 36037,
    165237, 168084, 223654, 177154, 36341, 142854, 69812, 254957, 240415, 122698, 127020, 221037,
    197849, 74944, 222839, 180328, 112981, 27520, 63113, 200476, 219892, 37537, 94761, 240205,
    137259, 6362, 75813, 57362, 262258, 216688, 43296, 175732, 154115, 139820, 175745, 261764,
    256724, 70221, 85534, 226229, 251699, 239513, 124419, 141731, 192083, 205491, 146429, 159738,
    16671, 260077, 220326, 208735, 235836]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [59088, 6801, 22280, 27920, 63804, 25043, 25108, 22363, 44428, 217309, 145440, 17222, 24323,
    28654, 141086, 51625, 17074, 52280, 17104, 120326, 65167, 80748, 25389, 25699, 85667, 59918,
    64067, 7209, 125067, 107932, 248580, 102463, 127765, 127607, 118504, 10019, 125714, 77105,
    3566, 165341, 169610, 208913, 235665, 142884, 138817, 185760, 33035, 49369, 230314, 200655,
    244792]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [59088, 23965, 63763, 6801, 22280, 25108, 117535, 247342, 33627, 44428, 25043, 137832, 141086,
    102139, 163983, 17104, 24323, 59817, 17222, 120326, 17074, 80748, 924, 25699, 96027, 85667,
    59918, 175863, 52280, 164001, 65167, 28635, 25389, 127765, 106010, 179566, 121619, 53349,
    165341, 42815, 169610, 235669, 40731, 244792]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat := [6785]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [6785]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,7,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,5,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,7,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,5,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,3,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,3,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,1,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,3,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,1,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,1,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,7,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,5,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,7,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,5,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,3,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,3,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,1,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,3,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,1,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,1,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,-1,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,-3,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,-1,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,-3,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,-1,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,-5,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,-7,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,-5,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,-7,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,-3,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,-1,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,-3,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,-1,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,-3,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,-1,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,-5,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,-7,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,-5,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,-7,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,-3,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,-1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,7,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,5,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,7,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,5,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,3,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,3,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,1,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,3,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,1,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,1,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (5,2,5) (-5,7,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (5,2,5) (-5,5,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (5,2,5) (-7,7,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (5,2,5) (-7,5,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,3,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (5,2,5) (-5,3,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (5,2,5) (-5,1,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (5,2,5) (-7,3,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (5,2,5) (-7,1,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,1,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,-1,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,-3,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,-1,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,-3,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,-1,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,-5,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,-7,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,-5,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,-7,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,-3,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (5,2,5) (-5,-1,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (5,2,5) (-5,-3,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (5,2,5) (-7,-1,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (5,2,5) (-7,-3,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,-1,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (5,2,5) (-5,-5,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (5,2,5) (-5,-7,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (5,2,5) (-7,-5,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (5,2,5) (-7,-7,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,-3,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,-1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (5,2,5) (0,0,-1) (1,1,0) R10.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (5,2,5) (0,0,-1) (1,1,0) R10.union 0 :=
  done0

end Sun273568.Quad.Geo2.R10.NegZ
