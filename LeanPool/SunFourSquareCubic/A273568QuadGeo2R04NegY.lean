/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R04Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R04.NegY
/-- Packed bitset 0 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask0 : Nat := sunMask% [
  "ffffff6f622f6ff00fef408fffd99fffcf8f7ff00f6f404fefccffef404fef400feff98f7f57dfff504f6f",
  "f44fff430fff600f7f713f2feff02f00002ff00faf00a0ff88882f48002ff005ef88ca2f88f12f0010af50",
  "08aff9f86f4445ff010aaff8f8g12/3f20f02feff22f40882ff0e0afc888ffd9992f44842ff084ffffff2f",
  "48f02ff080afc888aff9886f44c4ff62aa6ffcc4ff42803f6080ffffffffa0f0ff8020ffff26ff80f0fff8",
  "8fffc000fff444ffffffff88f0fff000ff8008fff988ffc444ff800ffff0c0ffa226ffaf00ffa0226ff4f4",
  "6ff5f4eff5c4fffffffffcec6ff4f46ff464fff446effcf46fffc5fff4eceffffe6ff45cfff44c6ff444ff",
  "f77deff4c4g12/afc889bff898bfd9bfffd9fdbfd99beffcccafcccaafccf8afc888afc8fcfff9d9effccc",
  "ffe8cfffffffffcaf8efe8c8bff8a8afaefa6f4444ffffffaf0480ffcccc2f4f00ffffff2f0c422f0df92f",
  "2622af8c8faffd887f4f44ff0618ffffffff4601afac88ff2420ffb3f3ffffff7ff555bfff91ff9999ff5f",
  "55ffffff3f33533f19f13f119fbf1519bff999ff55f5ff9f193ff155ff13117ff5553fb133afa8f82f0008",
  "2ff101af0080ff8888ffffff6ff0046f00422f48f0af0000af1008effd897f5555ff0ff83ff140ff0f002f",
  "20013f2f22ffffffff89f8fff9f8ff99f8ff89fcffc9f8fffffcff99faffa9faff89f8ff89fcfff9fafffd",
  "ffffcdfcfff9fcff9bf8fff9f8ffa9f8bfb1f13f19117ff5f5bf1fd1ff9f9dbfdf993ff1153fff533f19f9",
  "7f1511bf111dfffdddffddfdff11193ff151ff1b11ff3151bfb9fdffffffff6666ffff66ffffe6ffffffff",
  "446ffff466ffddffff4cfeff4466ffcdeefffdeeff5466ff446efff566ff4666ff6f6eff7466eff4f62ff0",
  "ff3ff0f4aff0f4fffcfc6ff0f4affff46ff4f66ffcf42ff0f4aff0fcfff9fdeffcfcfffffcaff8fcfff3fd",
  "2ff0f4ffffffafecfa2f60c2ffffffeff4feffe88a3f71132ff006ffffff3f79f32f6082af600faff98eef",
  "ecfeff644e2ff042ff62026f6f463f60232fa6f0ff6644ffffffaf2ea0ffae892f6604ffffff2f26423f3f",
  "ff3f3600af2608afff886f6664ff2708ffffffff27012f26f83ff622g108/2fb0f02f10002ff000fffffff",
  "f98992f50002fff26ffffff2f18f02f9008af10f8affbaa6f5444fff008aff8c9ff52002f30013f3f28fff",
  "fffff444f6ff44fff118fff888f2f4f0f2ff80f2f004f2f08ff2f000fbf000fbff98f6f444ffff22f6ff46",
  "fff464fffffff3f602f2fe0ff2f001f3ff03fff109fff899fafc99f2ff81f2f0fff2f08ffefccdfff001fe",
  "ff99g10/01f2ff05fff021f2f201f3f2f3fffa2f42f00206ff4f4af01f0ff8cf86ff4742ff024ff02622f0",
  "8f02f0020ff00a8aff9a86f4464ffffff2ff06fffffff6f2f203faf202ff0ff2f00882ff2aaaf8898ff88e",
  "83f51992ff08cafc8ca2f08f96f4ccdaf008aaff9887f5fddff0088ffffffff028a2f21883f20afffa0f06",
  "f101g15/88986f40106ff0f4ffffffefccffff2232ff1519fff99d6f4554ff88b96ff2f2ffffff6f2010ff",
  "21302fa0f8ffffff2ff008ef00c8ffffffff557dffffff2f414a2f09f9ffffffefccccaff9886f4f4cffff",
  "ff3ff15fff02082f20083f2428ffa1f0ffffffaff88faf2180ffa888ffffff6ff4c4ff2f422f28f0ffffff",
  "af2008aff98c6f6444fff0082ff240ff2f222f22f27fe828"]

/-- Packed bitset 1 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask1 : Nat := sunMask% [
  "ffffff6f622f6ff00fef408fffd99fffcf8f7ff00f6f404fefc8ff6f400fef400feff98f7f575fff500f6f",
  "f04fff430fff600f7f713f2faff02f00002ff00faf00a0ff88882f40002ff005af88ca2f08f12f0010af10",
  "08aff9f86f4445ff010aaff8f8g12/3f20f02feff22f40802ff0a0afc888ffd9992f40802ff084ffffff2f",
  "48f02ff080afc888aff9886f44c4ff62aa6ff4c4ff42803f6080ffffffffa0f0ff8020ffff22ff80f0fff8",
  "8fffc000fff444ffffffff88f0fff000ff8008fff988ffc444ff800ffff040ffa222ffaf00ffa0226ff4f4",
  "6ff5f46ff544fffffffffcec6ff4f46ff464fff4466ffcf46fff45fff46ceffffe6ff454fff44c6ff444ff",
  "f7756ff444g12/afc889bff898bfd9bfffd9f9bfd99beffcccafc8caafc8f8afc888afc8f8fff999effccc",
  "ffe88fffffffffcaf8afe888bff8a8afaefa6f4444ffffffaf0480ffcccc2f4f00ffffff2f04422f0df12f",
  "2622af8c8faffd887f4f44ff0618ffffffff0601afac88ff2420ffb3f3ffffff7ff555bfff91ff99997f5f",
  "55ffffff3f33533f19f13f111fbf1119bff999ff55f5ff1f193ff151ff13117ff5553f3133afa8f82f0000",
  "2ff101af0080ff8888ffffff2ff0042f00422f08f02f0000af1008aff9897f5555ff0ff83ff140ff0f002f",
  "20013f2f22ffffffff89f8fff9f8ff99f8ff89f8ffc9f8fffffcff99faffa9faff89f8ff89f8fff9fafffd",
  "ffffcdfcfff9f8ff9bf8fff9f8ffa9f83fb1f13f11117ff5f5bf1f91ff9f99bfdf993ff1153fff533f19f1",
  "3f1111bf1119fffdddffddfdff11193ff151ff1311ff3111bfb9fdffffffff6666ffff66ffffe6ffffffff",
  "446ffff466ffddffff4cf6ff4466ffcdeefffdeeff5466ff446efff566ff4666ff6f66ff74666ff4f62ff0",
  "ff3ff0f4aff0f4fff8fc2ff0f42ffff46ff4f66ffcf42ff0f4aff0fcfff9fdeffcfcfffffcaff8fcfff3f5",
  "2ff0f4ffffffafe8fa2f6002ffffffeff4f6ffe88a3f71132ff006ffffff3f79f32f6002af600faff98aef",
  "ecfeff644e2ff042ff62026f6f463f60232fa6f0ff6644ffffffaf26a0ffae892f6600ffffff2f26423f3f",
  "ff3f3600af2608afff886f6664ff2708ffffffff27012f26f03ff622g108/2fb0f02f10002ff000fffffff",
  "f98992f50002fff26ffffff2f18f02f1000af10f8affbaa6f5444fff008aff8c9ff12002f30013f3f20fff",
  "fffff444f6ff44fff118fff888f2f4f0f2ff00f2f004f2f08ff2f000fbf000fbff98f6f444ffff22f6ff46",
  "fff464fffffff3f202f2fa0ff2f001f3ff03fff109fff899fafc99f2ff01f2f0fff2f08ffefccdfff001fa",
  "ff99g10/01f2ff05fff021f2f201f3f2f3fffa2f02f00206ff4f4af01f0ff88f86ff4742ff024ff02622f0",
  "8f02f0020ff0028aff9a86f4464ffffff2ff06fffffff2f2f203f2f202ff0ff2f00882ff2aaaf8898ff88a",
  "83f51992ff08caf88ca2f08f96f44cdaf008aaff9887f5fddff0088ffffffff028a2f21883f20afffa0f06",
  "f101g15/88986f40106ff0f4ffffffefccffff2232ff1119fff9996f4554ff88b96ff2f2ffffff6f20107f",
  "21302fa0f8ffffff2ff008af0088ffffffff557dffffff2f014a2f09f9ffffffefccccaff9886f4f4cffff",
  "ff3ff15fff02082f20083f2028ffa1f0ffffffaff88faf2180ffa888ffffff6ff444ff2f422f28f0ffffff",
  "af2008aff9886f6444fff0082ff240ff2f222f22f23f2020"]

/-- Packed bitset 2 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask2 : Nat := sunMask% [
  "g16/6g17/efffffefffeg15/eg11/7fffffffffeg10/7g19/6fffffffff7ffffa7faffbbfbfffff7fffbff",
  "ffebfag23/afff7effff7eeg21/bf2g12/eff7efffebfffffbbf7ff7efaffbag23/efafffafeff7efffeff",
  "fefffeffffbff3feg12/3f7g10/2effb3fag10/66fff76g29/aafff767ffe76ffffffbg10/2ffffb3g124/",
  "bfafffbfffffbg16/effeg12/affbfefffffbefffeg18/bffebeffffbbbg23/bffffff7fff7fffffffbg17",
  "/bfffbg17/7g13/bfffbg10/7f7fffffffff77g17/77g28/7g10/7f7ffff7g10/7ffffff7ffffff7g15/ba",
  "fefbbffffbbg12/eg19/efffeg23/eg17/eg112/bg16/bfffffbfbg10/bg23/bg20/bffffbffbg12/bg18/",
  "7g16/77ffff77g34/7ffffe77effff77g16/77fffff7g11/eg12/7ff7g13/eg12/bffbffffffffeg10/eef",
  "fffefff7ff3g29/eff7fffffbbbfff777fffbag22/32fffffafefffffffff6g10/bfbg10/23fff7f6g12/e",
  "feffeffbffbg14/affag12/efffffefffffeff7f7fff7feffffffffb7f3g11/2g113/bfffffffff33g10/b",
  "ffffff66ffff3g24/affffaafffffffff76fffffebg16/2ag20/bbffffbbbfffff6fffff2fbfbg18/32fff",
  "ffbffff76ffff76fefffeffff7g12/2ffff7g11/bbfffb3g14/affbbfbg20/3ffeg14/77fbfff7ffffffff",
  "fefbfffff3ffffbfeg12/efabfaffbffbfffffeaffbefffabfbg28/eg19/efefag10/bg16/abfaffbbfbff",
  "ffffbffbag19/bffbfbbfffag25/bfefag12/eg20/bfbfffff77eg27/3fffffbfffffffffefffeffff6g16",
  "/3ffff7fbfffffffff3faffeffefffffffff77fffffffbfeffag18/bfffeag26/e76fffff6ffff3fefffff",
  "feffbfffff3g17/7g20/aff3fefffffe7g10/eeffffeffffff6ff7fffffbfe"]

/-- Packed bitset 3 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask3 : Nat := sunMask% [
  "g72/7g40/6g15/7g13/7g11/eg23/efff7fffffffeg54/7g65/7g14/7g17/7g53/7f7g185/eg90/7g80/7f",
  "7g69/7f7g15/7g371/7g41/7fffffffeg57/7g13/eg24/eg10/efffffefff7ff7g46/7g36/eg38/7f6g17/",
  "eg23/eg27/7f7g15/7f7g155/6g35/eg111/7g17/7g157/eg185/eg83/eg41/eg23/eg23/eg57/7g50/7g2",
  "3/7ff7ffffffff"]

/-- Packed bitset 4 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask4 : Nat := sunMask% [
  "g152/eg37/eg101/efffffffeg283/eg297/eg497/eg531/efffffefeg149/eg25/eg31/eg23/eg199/eg1",
  "23/eg91/eg23/"]

/-- Packed bitset 5 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask5 : Nat := sunMask% [
  "g424/eg175/eg39/eg241/eg539/eg477/eg11/eg215/eg23/eg199/eg123/eg91/eg23/"]

/-- Packed bitset 6 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask6 : Nat := sunMask% [
  "g60/eg11/7g40/7g29/7g102/7ff7g41/7g20/7g14/7g17/7g17/7g35/7f7g198/eg11/eg65/7g80/7f7g6",
  "9/7f7g29/7g357/7fffff7g35/7g37/7g66/eg20/7ff7g46/7g71/7fff7f7g69/7f7g29/7g143/7g135/7g",
  "11/7g17/7g373/7g75/7g29/7g146/7g23/7g11/"]

/-- Packed bitset 7 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask7 : Nat := sunMask% [
  "g110/effefffffffffbfffffffaffbbfbfffffffffbffffabfaffaffbffebg25/eg21/bfaffeffeffffffe",
  "ffbfeaffbbaffffbbfffffffffbbeffffffefeffaaffbffbffbbbg17/eeffffeg20/abfeffeffeffffbeff",
  "fbg19/effffffffaffafffbfffffbbbg23/bffebg11/bfbg114/efeffffffbfafffffffffbg13/effefffa",
  "ffffbafebffaffbg28/effbfffffffffbbag18/bfffbbg18/bg17/bfffbg30/bg126/efeffffffbbfafffb",
  "fffbg13/bffffbffffffffafabg26/bg31/eg14/bffbg17/bffbffeg44/bg11/bg116/effeg41/effeg26/",
  "eg30/eg10/eg23/efffffeeffffeeffffebffbg19/ebffffeg66/bffffbbffbffffffbg28/bfbg10/bbffa",
  "ffeffeffeg11/effbffbg14/bffbffbfffffbg35/affbg11/ag113/efffffffffbbafffffffffbbbg10/be",
  "g12/bffbfebg23/bffffbg16/bag12/eg13/bfffffffffbfffffbfbfffafbfffag29/eg26/bffefeffffff",
  "bffffffbfffbfbfffffffbffbffbfbfffafefffefeffffffbg32/eg13/affeffeffeffffffaffffaffbffb",
  "ffffffbffbbfffabfbafaffbffbbfeg36/eg17/efefffffffffeffffeg17/efffffeg48/eg13/affeeg19/",
  "bfbbg11/effffffefefffffaffeffffbbg18/effffaffffffefffffffffbaffbfffffffffeffffeg24/bff",
  "bfag58/bbffebfeffffffeffbbffffbbeg20/effaffeffaffffffeffbbbg18/affffafffffbfffffffffbb",
  "a"]

/-- Packed bitset 8 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask8 : Nat := sunMask% [
  "g131/bffbbg16/effbffeg54/bfbg12/efffffeffbffffffbg19/eg35/eg26/bg12/bffffbg28/eg38/bg1",
  "41/bg28/eg15/bffbg41/bg25/bg18/bg17/bfffbg167/bfefffffffbg453/eg11/bffbg139/bg11/bg26/",
  "bffbg14/bffbg44/bffbg11/bg123/bbg10/bg79/bg12/eg13/bg15/bfbg39/eg38/bg12/bg34/bg62/eff",
  "ffbffbffbg14/efffefeg45/eg29/eg115/bfbg19/efeg13/bg19/eg11/eg58/bg81/bg42/bg19/ag20/bf",
  "f"]

/-- Packed bitset 9 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask9 : Nat := sunMask% [
  "g110/eg20/bffbg12/bg10/effbg29/eg21/bfbg12/effbfffffbg26/eg35/eg25/ag14/eg32/effag11/b",
  "g177/bg16/eg15/bffbg41/bbg19/bffffbg18/bg17/bg181/bg13/bg90/bffbg17/bffbffeg56/bg161/e",
  "g71/eg23/efffffeeffffeg29/ebg133/bg23/bffbg77/bg148/bg19/bg45/bg27/bg15/bfbg66/bg11/bf",
  "fffffbfffbg12/bg23/bg46/ag15/bffffbffbffbfffffffffbbfffefffbfeffbg42/eg145/bfbbg11/eff",
  "ffffefeg14/bg18/effffeffffffeg13/bfffffffffeffffeg29/eg58/bbg21/bbg21/efffffeg33/bg20/",
  "bbf"]

/-- Packed bitset 10 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask10 : Nat := sunMask% [
  "g110/eg12/bfffffffbffbbg11/bffffaffbffeffffffbg47/bfbg12/effbfffffbffffffbg19/efefffaf",
  "fbg26/eg25/bbg17/bg28/effffffbg34/ebg11/bfbg123/bfbfffffffffbg16/efffffffffbfebg37/bff",
  "fffffffbbg19/bffffbg18/bg52/bg138/bfffffffbg13/bg15/abg73/bg20/bffbffeg44/bg11/bg164/e",
  "g216/bg35/bfbg10/bbffbg23/bffbg17/bffffffffbg35/bffbg11/bg148/bg13/bg29/bg49/bg15/bfbf",
  "ffffffffbg56/bg11/bg10/bfbg10/bg86/ag20/bbg55/eg145/bfbbg18/efefffffbg27/eg11/eg13/bff",
  "fffffffeg93/bg13/effbfffffbg28/efffffffffeg23/bg10/bg10/bf"]

/-- Packed bitset 11 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask11 : Nat := sunMask% [
  "g110/eg20/bffbbfbg14/ebfbffeffffffbg47/bfbffefffffffffeffffffffbffffffbg21/efffaffbg26",
  "/eg25/bbg12/bffffbg28/effffffbg47/bg125/bfbfffffffffbg16/efffefffffafebffeg31/effbffff",
  "fffffbbg24/bg18/bg52/bg135/bbfefffffffbg29/bbg322/eg252/bfbg10/bbffbg23/bffbg17/bfffff",
  "fffbg35/bffbg11/bg123/bbg10/bg29/bg31/bg16/bbg12/eg13/bg15/bfbfffffffffag29/eg26/bg11/",
  "bg10/bfbg13/bfbfffefffffefeg69/effffbg21/bfbeg47/eg121/ag23/bfbg19/efefffffbg27/eg11/e",
  "fffffffffbfffbg117/efffbg43/eg45/bf"]

/-- Packed bitset 12 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask12 : Nat := sunMask% [
  "g108/bfeg12/effbfeeffffaaffbfefffbffaffffaaffffefffbffafffffeg38/bfaaffbfefffafebbfaff",
  "affffeaffffffbfafeefffffeg10/efffaffabg16/efffffeffeffeffffffffbfeabfffffffffbbffffabb",
  "fffffbffffafffffbg11/eg10/effffffbbffffeg11/efffffefffffbffffbabfffafffffbbg116/afebff",
  "fffabg10/bg11/effefeeffefefffafeabfeffeg28/eaffefeeffbffabfbfaeg14/bfaffffffeffbg11/bf",
  "aeffffeg12/eg28/eeffbfaeg118/eeffafafbffffbbfbfaeffffafbfffffffefffbffffaffefefffffaab",
  "feffeg28/efffbffbbfbfefbfffffffffag23/eg11/bfffffeg41/bg11/eg143/effffffeg16/eg18/efff",
  "ffeg10/eeffffeg117/bfeeffafebg16/eag26/afeabg22/eg10/eabfffffffffeabfffbg23/bg29/bg35/",
  "bg125/baffafbbbfaffabfffffffffbaffaffaffafffbg13/bfbabfeffeg17/efffffbfffffabfafbaffbf",
  "bfbg21/bbffffbbffbfffffbffbffbfbbffffffffbffbg50/bffbffffebbfbffaffffbfffffafbfafebffa",
  "ffaffbfbfffefffffefeefffffeg17/efffffbfffffaffbfbfbfffeffffffaffaffbbfffffffaffffffffe",
  "ffeffefffffbbffffeffeffffffffefffffeg11/effffffffeg11/efffbfbfffbfffffffffeffffffeffff",
  "eeffffeeg11/effffeg53/efffffeeffffafffffbfbg15/afbfefefffeg11/efefffffbfbg25/eg11/efbf",
  "ffffbfbfbfaag11/abfefeeg20/efffffefefffffffffeffeg34/aabfbfbfbfffabffffffffeffbffefbbf",
  "fffefffffffffeg13/eg36/bffffafffbfbbffffebff"]

/-- Packed bitset 13 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask13 : Nat := sunMask% [
  "g110/eg17/efffffbbg11/bffffabffffeffffffbg47/bffffffffefffffeffffffffbffffffbg55/eg11/",
  "bfffbfffffffffbbg12/bffffbfffffbg29/bg29/bg10/effffffbg116/effffffffbg11/bg20/eg11/eg3",
  "5/efeffffffbbfffbg17/bg21/bfbg186/bbfffbfffffbfbg11/bffffbg10/bbg322/eg165/eg47/effbg4",
  "8/bfffbg23/bg29/bg174/bbg10/bg12/bg16/bg29/bg18/bg21/bbffffbfffffffffbfffffbfbffffffff",
  "fbffbg53/bffffffffbffbffffbfffffbfbfffffffaffbffbfbfffefffffefeg30/bffffffffbfffbg25/e",
  "g29/eg47/efffbg27/eg77/eg11/ag23/bfbfffffffeg11/efefffffbg27/eg11/efffffffffbg121/eg23",
  "/eg71/"]

/-- Packed bitset 14 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask14 : Nat := sunMask% [
  "g110/eg17/eg18/bffffabg11/bg46/bbg14/effbffffebg32/affbg26/eg13/eg11/bbg17/bg35/bg29/b",
  "ffffbbbfffffffffbbg116/efeffffffbg28/efffffffffafebffeg32/bffefefffbffbffffag15/bfag21",
  "/bfag53/eg119/efffefeffffffbbfbfag19/bffffbg10/abg46/eg47/bg59/eg167/eg35/eg177/bffbg3",
  "5/bbg10/bbfffbg53/bg35/bg129/effffffffbbg19/afffbg13/bffbffeg26/bfffffbbfffffffbg25/bg",
  "15/bfffffbfbfffffffffbg56/bffffefffbffbffffbg15/affbg47/bg16/eg21/ag20/bbg55/eg19/eg89",
  "/eg11/ag33/eg47/eg11/efffffffffbfffbbg94/efffbfbfbfffebffffffffeffbfffffbg65/bffffeg11",
  "/efff"]

/-- Packed bitset 15 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask15 : Nat := sunMask% [
  "g128/eeg17/bffffaag11/ag46/aag23/affffffffbg50/effeffeg11/eg11/bg17/eg35/bfffffeg11/eg",
  "29/bg164/efefffeg31/efffefefffffffffbg17/bfafffffffffbg61/efffffeg120/eg32/effffffffeg",
  "334/eg18/efffffeg134/bg104/bg230/affbbg13/bfffffbfffbg13/bffabfeffeg17/eg11/bbfeffeffb",
  "g25/bbffffffffbffffffffbffffbfffffffffbffbg50/bg11/bfffffffbfffffffffbfffffaffeffffbg3",
  "6/eg22/effffffag14/bg20/bbffffeg17/eg11/effffffffeg11/efffffbg25/eeg17/effffeg53/eg45/",
  "eg47/eg11/eg11/bffbg56/eg41/bg25/bg71/ag11/efff"]

/-- Packed bitset 16 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask16 : Nat := sunMask% [
  "g129/efffffeg17/eg11/eg47/eg23/effffffffeffeg41/efffffeffeg14/eg29/eg41/eg11/eg200/eg3",
  "5/eg272/eg14/effeg335/eg17/eg149/eg53/eg11/eg11/eg230/eg14/effeffeffeg20/effeg20/eg11/",
  "effeffeg155/eg53/eg41/effeffeg11/eg11/efffffeg11/effffffffeg11/eg32/efffffeg11/eg104/e",
  "g47/eg239/"]

/-- Packed bitset 17 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask17 : Nat := sunMask% [
  "ffffff6fff6f6fff6fff7g11/dfefffffefeg11/ef7f6fefff6fffffff7fdfffffff7g19/7f7f7ffffffff",
  "f7f6ffff7g12/efff7f6g29/eg16/77g21/7fff7fffff6f77efeff7efffffffffdfff6f57effff7eg19/ef",
  "ffefefffffffd7efffffffefffefffffff7ff7g11/7fffff7ffffffeffff7g10/dfeffff76g22/77g10/76",
  "fffff7ffff7g12/6fffff6fffffff6fffffefffeg11/ef6fffffeg21/efffffffefffff7fff7fffff7g13/",
  "eg17/eg19/dfffffdfffffffffeg17/eg11/efffeg15/dfffefffefffffeg10/76g10/7ffffdfff6fff6ff",
  "fffffefdg29/df6ffff77fffffffffdfffffffeg125/efffffffefffffffdfeg29/efefffefffffffffdg1",
  "3/efffffffefffffffffeg119/7f7ff7ffff7g18/77g15/7g59/7f7fffff6g15/776ffff76fffdg11/7f6f",
  "ffffefffffffffd7fffff77ffff76fff77g12/7g115/6g27/7fffff7g13/eg17/efffffffff7feg21/7f7g",
  "17/ef7fffffffef6f7fefffffffeg11/7f7fffefffefefffff6fffeg19/6fffff7fffeg124/77g23/7g40/",
  "7g18/7fff7f7fffffffff776g10/7ffffdfefef5f7fffff6fefdfffffffff6ffffffff76g10/76ffff77ff",
  "fffffff57ffffffff7f7f6ffff7ffff7f7fffffffff77ffffdg13/7fffdg18/77g16/7fffff77ffff7g12/",
  "7ffff7ff7fffffeff7fffff7ffffffff6ff77f6ff76g13/6fff6ffff7efffffffffd76g19/6fffef7fff6f",
  "7ff7ff7f77ff7ff7eg11/ef7fdfff7ff7eg22/7ffffffff7fdg17/5fff7ff7eg37/efff7feg19/7f7ffff7",
  "7fffffffeg11/eff7g11/7ffff7f7ffff7g11/7fffff7g11/77g31/eg20/77g10/77fffff6g13/eg23/6g2",
  "9/efffff7g23/6g11/"]

/-- Packed bitset 18 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask18 : Nat := sunMask% [
  "ffffff6g35/eg17/eg161/7ff7g20/7ff7fffff7g35/7g35/7g17/7g17/7g35/7g11/7g26/6g23/7g35/eg",
  "29/eg71/eg11/eg65/7g542/7g41/7g11/7g278/eg17/efffffefffffeg305/eg56/7g17/7g41/7g23/7g2",
  "3/7g17/7g11/7fffff7g23/7g11/7g251/7g17/7g11/7g53/7g92/7g23/6g11/"]

/-- Packed bitset 19 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask19 : Nat := sunMask% [
  "ffffff6fff6fefff6fff7g13/efffffefeg11/ef7f6feg11/7fffffffff7g23/7g16/7g65/7g32/6f77efe",
  "ff7eg13/7ff7effff7eg25/effffffff7efffffffefffefffffff7g14/7fffff7ffffffeffff7g17/76g34",
  "/76fffff7ffff7g12/eg121/eg53/eg11/eg27/efffffeg31/7g195/eg47/efeg27/eg17/eg225/7f7ffff",
  "f7g16/77ffff77g15/7f7g16/7fffff77ffff77fff77g12/7g115/eg27/7fffff7g13/eg17/efffffffff7",
  "g23/7g21/7g35/7g174/77g23/7g40/7g24/7fffffffff776g10/7g18/6feg11/6ffffffff7g11/76fffff",
  "7g23/effff7ffff7g11/77g41/7g17/7fffff77g17/7ffff7ff7g14/7ffffffff7ff7ffeff76g17/6g16/7",
  "6g19/6fffeg10/7ff7f77g20/7fffffffffeg22/7g32/7ff7g42/7feg21/7g25/eg21/7ffff7g29/77g52/",
  "77g10/77fffffeg13/eg23/eg29/efffff7g23/7g11/"]

/-- Packed bitset 20 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask20 : Nat := sunMask% [
  "ffffff6fff6f6fff6g15/dfffffffeg13/ef7f6feg21/7g21/7f7fffffffff7f6g21/7f6g47/7g21/7ffff",
  "fffff6f7fefefffeg13/6f7feg25/eg15/eg11/eg267/dg27/eg11/eg23/efffefffffeg31/6fff6g41/6f",
  "ffff7g159/dg31/efeg27/efffffffefffffffffeg119/7f7fffffff7g35/7g95/dg205/7fffff7g41/7g2",
  "3/7f7g29/6g23/7fffffeg11/6fffeg155/7g87/7f7fffffffff7f7g15/dfffff5f7fffff7fffdffffffff",
  "f7g27/7g45/7fffffdg17/dg43/7g17/7g109/7fffffff7fff7fffeg13/7fdfffffffeg31/7g23/7g45/7g",
  "21/7f7g45/7g91/7g31/eg59/7g23/7g11/"]

/-- Packed bitset 21 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask21 : Nat := sunMask% [
  "ffffff6fff6fefffeg23/eg19/eg41/7g15/6g71/7g247/6g51/eg23/7g13/eg37/dg33/eg11/efffeg23/",
  "eg17/6g65/6fffff7g159/dg31/efeg35/eg243/eg27/dg13/eg197/7g41/7g85/eg11/efffeg19/eg219/",
  "7g17/6g29/6fffdfffffffffeg21/efffff7g19/7fffeg41/7fffdg43/7g143/eg23/eg125/7g137/7g17/",
  "eg13/eg59/7g23/6g11/"]

/-- Packed bitset 22 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask22 : Nat := sunMask% [
  "fbaabfeeefffaaaaffaaaabg14/bbbbfbafabfafaabfefeeffaabg10/efeffabefbfaaaafffaffbfeeeeff",
  "faaabfbbaebfffffffafaafag19/baafabaaabaafaafaaeaabaafabfffffffffeeefebfeabaaaeafefeeff",
  "eeefeffaabababbefbfffffffaaeaffeafag16/eeffbaeabfafeabfafeabfbaebg14/eeeeffaaeafffeefb",
  "ffeefffaaefbffbaebfeefffeefeffeaaeebag13/baebbfeeefeafaebabfbfbbabeefafffffffeeefeaeee",
  "babbbffffeafbaeeeeffaabebabbffbfeefffeaafffeaaffbeg17/ebbffbfffffbeeefffeeafffefffffff",
  "efffeaaffbeaafffefaffbeeeffffaaffbfffbbbfffeg11/babag14/eefeffaabaffafbaffaabafffag11/",
  "efefffbbbffffffffbfbaffeeffffaababbaabfffefffaaaffaabafbag18/baaabaafaebaeeaabaaaaafaf",
  "ffffffeeffeeeeefeaaaafefaffbaeeeefffaeabaffffffefeffeafeefag21/ababfaabaafafbabfeabaaf",
  "aafaffffffffeeffbffbbbafaefeffafbaefeeffafabbaffeeffeeeffffbbbffaaaabg14/baabffaaabfef",
  "efffaeabffbbbg10/eeeffaaeag14/efeeffabaaffbfffbfeeeffeaffffaaaffbag14/afbbbfafbbafafba",
  "aebfbaaaeffafffffffeeffeabeffaeeeffefaafbaeeefffafafbaffeefffeeffefffffffeeefeg15/efef",
  "eeefeffeefefeeefffeeefefffffffeeefefffffffeeefefeeffefeeefffeeffebfeabfffffffaeeaffaee",
  "abag14/eababefabbeffabfaeeabag13/eeefeeeeeffeeeefefeefbaeeeeffaeebbaffbbbffffffffbbbfb",
  "fbbbbbg13/bbfbbffbbfbffffffffbbbbfbbbfbg13/bfbfbfbbffffbbfbbffffffffbbbbbbaebfefeffeaa",
  "aafag24/baaafaffffffaeaabafbbbfbfffffffeeefeeeeefeafaffefbafbaeeefffbaaababbbfbfeffffe",
  "ffffffeefffeg13/bbfbfbbffbbafbfbfbfbfbaaabffafffffffefffeafffbaaabffffebfbbfefffffabfb",
  "affffffffeffebbbfffababbag13/beababbabbaefaebabfaabaebaafaffffffffeefeefeeffbbfbfffbaf",
  "baefeeffafafbaffeebfeeeffffbg23/befbfbaeebfafeebfbeeebfaaeeg10/efffaafebfbbfffffaefbfe",
  "feeffaaefffbfbbbfffffffbbbbffbbfbfbg13/bbbbbbbbbbbbfbbbbbffbbbbbbffbg12/bbfbbbbfbbg14/",
  "bbbbbbbfbfbfefeffebfaefaefafbag14/eebaffffffbfaebfafaebabfaffaffffffffeffeafeebaffaefe",
  "ffbfbbffeeffffaebabbaebfefeffeffffffafaffeg13/bbbbbbfaabebfafbaafeafag14/eefebbeabafff",
  "ffffbafbaefeeffabaabafffffffeeffffeeefffeeefeg14/eefefeeffeffeefffeeefefeeefefffffffee",
  "efefeeefeffeefefffffffeeefffeeefefbaeffeeeffeeaaefeeaaefag14/aebaffffffefaebaeeaebefab",
  "efbfffffffeeeffeaeebbeaaefefabfffeeeeffeafebabbaabfefefffeeeefeg19/bbbbbfefefeffffffae",
  "afbfeeeefefffffffefefeaaeabaaaeaffffffffeeeeffbbbbbbbbabbffeeffeeaabfaaaabbag13/bfbbab",
  "aabbaffabbaaeefbaefabfffffffffeefffafebbfbaabfefaafbaffffffaaafba"]

/-- Packed bitset 23 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask23 : Nat := sunMask% [
  "g110/eg12/bfag20/bbfbffffffffaffaffeg26/eg20/bbfbg12/effbffeffbg16/efffbfffffefffffeff",
  "fffbfebg20/affbg22/ag14/eg20/effbffefffffaffag11/bg11/efffffeffbg17/bffbg146/efffffeg1",
  "1/effffffbg40/ebbg13/bffffabffffag18/bfaffebfaffaffffffbfaffbg11/efffffeffeffeg14/ebfb",
  "g110/eg35/afbfffafffefefffefefffbfbg39/efeg26/bg14/bfffffbffbffeg11/effbg20/eg17/affbg",
  "120/afffffeffffbg14/ebfefffffbefffffefeg39/efffffffebfbg15/bfffffbbg15/bfbg45/bg18/bbg",
  "111/bg20/eg23/bffbg14/bg38/bffbg110/efbg33/efbfbfeg11/efffag23/bg17/bfffffffbg20/bg14/",
  "bfffbfbfffbfbfffffffffbfbffbg18/bg17/bffffbffbfbfffffffbfffffffffbg25/bfbfffffffffbfbg",
  "23/bg152/eg23/eg14/eg23/effeg30/effffeeg19/efbaffffffefeffbffeffffffffbg18/effffefffff",
  "feg13/bbbfffffffeffffeg20/bbbbfffffeg12/efeg21/efeg19/bbffffbfffffffeffbfabffbbg16/bbf",
  "ffeffaffeffaefefffeg23/bfebfeg14/efbf"]

/-- Packed bitset 24 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask24 : Nat := sunMask% [
  "g123/bfag21/bfbffffffffeffbffeg26/eg21/bfbg12/effbfffffbg26/eg11/bffbg20/eg25/ag14/eg2",
  "3/bffefffffeffag11/bg194/eg18/bg41/bbg19/bffffbg18/bfbg15/bffffbg190/bg15/eg74/bg20/bf",
  "fbffeg14/bg41/bg164/eg66/bg202/bg104/bg148/bfbg17/bg89/bfbfffbg81/bg342/effffffefeffff",
  "feffffffffbg18/effffeffffffeg13/bfffffffffeffffeg29/eg58/bbg15/bfffffbg22/effaffeffag3",
  "0/bffbfeg16/bf"]

/-- Packed bitset 25 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask25 : Nat := sunMask% [
  "g123/bfbg20/bbfbg14/eg161/eg14/eg23/bffeffffffffag11/bg11/efffffeg170/efffffeg18/bg88/",
  "bg20/bg152/eg35/efbfffefffefffffffeg45/eg43/bfffffbffbg17/bg162/eg25/effeffffffeffffff",
  "feg39/eg26/bg202/bg62/bg152/efbg33/efbfbfeg15/bg23/bg65/bfbfffbg35/bg25/bfbg55/bfbg299",
  "/effeffffffefffffffeg27/effffeffffffeg13/bfbfffffffeffffeg20/bbbbg70/bg10/bfag21/bbfff",
  "fffafffffag30/bffffeg18/"]

/-- Packed bitset 26 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask26 : Nat := sunMask% [
  "g123/bg23/bg10/bfffffeg47/bbg112/eg41/eg215/eg18/bg40/ebbg45/afffffbg11/ag41/ebg112/eg",
  "41/efffefffffffeg47/eg47/bg17/eg23/eg17/eg123/afffffeg20/bffffffffefffffffeg39/effffff",
  "febg220/bg47/bg53/bg151/bfbg17/ag23/bg17/bg47/bfbfffbfbg51/bfffffffbg47/bfffffffffbfbg",
  "23/bg191/eg63/eg65/eg11/eg13/bbffffffffeg47/efeg21/efeg19/bg16/bg23/bbg43/bfebg16/efff"]

/-- Packed bitset 27 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask27 : Nat := sunMask% [
  "g110/eg12/bg23/bg10/afffffeg48/bg14/effbfffffbg26/efffffefffffbffbg20/eg25/bg47/ag209/",
  "eg11/effffffbg41/bbg19/bg23/bfbg15/bfbg155/eg37/bfffffffefefffffeg95/bfffffeg221/eg269",
  "/bg47/bg205/bfbg17/ag23/bg65/bfbfffbfbg11/bg47/bfffffffffbg35/bfbg11/bg279/eg29/efefff",
  "ffeg27/eg11/eg13/bbffffffffeg93/bg16/bfffffbg17/bbfffffffffeg33/bffbg20/"]

/-- Packed bitset 28 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask28 : Nat := sunMask% [
  "g123/bfbg20/abg10/bg23/effffffafbffeeg11/effffbabg111/efffffffffeffffeg20/efffffeffebf",
  "fffaffffffbffffbffffffffeffeaffffabg17/bffffbg110/bbg34/eeffffafffffbfbg10/ag17/bg22/a",
  "fbg24/eg20/effeffbffaffffffffaefbffffffffeffefffefeffeefefffffffffeffffeafag12/effeg28",
  "/eg17/eeg20/efeeffffffffefeeffefefffffeeg10/bg23/afffffafffeg11/bfbg11/effffffag64/bfb",
  "fbfbffbeg13/effbffffffffefffffffffefeffeg12/afeffbg120/afffffeffffeg14/ebfefffffbeg28/",
  "eefffffffeffeffffffefefffafebfaffffbg10/bg65/bg23/bbbg110/bg20/eg23/bffbg14/bg20/bg17/",
  "bffag39/ebg22/ag23/bg170/bfbfffbfbg14/bg18/bg17/bffffbffbfbfffffffffbffaeffffeg14/eeg1",
  "0/bfffffffffbfaffbg15/ebaffbefeffffffffeeg139/eg65/effffffffeg21/effefeeg19/eefeg10/ba",
  "g20/efffeffebbeffefeffffffeg13/bbbg33/bbbg19/efeeg17/afbeffag11/eg12/bfffffffeffbfag21",
  "/bbffffffaffffbeg20/efffaffbbfbfeffeg12/efeffe"]

/-- Packed bitset 29 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask29 : Nat := sunMask% [
  "g123/bg23/bg43/bg144/effffeg29/ebffffaffffffbffffbg11/ebffffabg169/efffffag18/bg40/eg6",
  "8/bg152/eg35/efffffafffeg97/bfffffbffbg17/bg20/eg17/eg123/eg25/effeffffffeg47/efffffff",
  "eg18/bg202/bg62/bg82/bg46/bg170/bfbfffbg35/bg25/bfbg55/bfbg19/bfffbg218/eg56/effeg40/b",
  "beffffeffffffeg13/bbbg33/bbbg42/bg28/bg10/bfag21/bbg12/eg24/bfffbfffeffeg14/efff"]

/-- Packed bitset 30 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask30 : Nat := sunMask% [
  "g123/bg23/bg65/bbg157/bg11/bg17/afffffbg133/bbg40/ag18/bg40/afbg205/efffffefffffffeg11",
  "/bg23/afffffbfffeg25/eg71/bfbfbfbg29/eg11/eg15/afeg149/efffffffffeg29/efffffffeg11/eff",
  "fffeg18/bg89/bbg111/bg101/bg43/bg22/bg23/bg170/bfbfffbg35/bg25/bfbg55/bfbg19/bfffbg227",
  "/eg47/eg39/efffbg13/eg13/bbbg33/bbbg46/bg24/bg10/bg23/bbg33/efffafffbfffeg17/efff"]

/-- Packed bitset 31 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask31 : Nat := sunMask% [
  "g123/bg23/bg41/bg23/bg170/bg17/ag139/bg41/ag59/ag47/eg17/ag11/effffffeffffeeg11/effffe",
  "g66/eg23/effffffffeffeffefffffffeeg34/eg35/eg71/bfbfbfbg17/eg11/eg11/eg15/afeg189/eg24",
  "7/bg101/bg43/bg22/ag23/bg170/bfbg39/bg25/bfbfffffffffbg66/ebfffbeg11/eg239/eg22/eg39/e",
  "ffebffffeffffffffeg49/bbbg19/efeeg17/afffffag11/eg23/bg23/bg34/eg11/eg17/efff"]

/-- Packed bitset 32 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask32 : Nat := sunMask% [
  "g123/bg22/bbg41/bg22/bbbg111/eg35/efffffefffbg11/bg17/afffffbg133/bbg34/efffffafffffbg",
  "12/bg40/afbg45/efffffbg11/ag23/eg17/ebg98/efffffefffffffeg35/efffffefffeg97/bfffffbg17",
  "/eg23/eg15/efeg123/bg25/efffffffffeg29/efffffffefffffffffefffffffebg220/bg47/bg53/bg43",
  "/bg22/bg23/bg170/bfbfffbfbg33/bg25/bfbfffffffffbg35/bfffffffffbfbg19/bfffbg275/eg39/ef",
  "ffbg13/eg49/bbbg19/efeg18/bg30/bg10/bg23/bbg43/bfeg17/efff"]

/-- Packed bitset 33 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask33 : Nat := sunMask% [
  "g109/bbg11/bbg21/babg22/abg17/abffeeeg11/efffbbbg112/eeg17/eg16/afffffeeg14/efeeg10/ef",
  "ffaffeffffbg11/eeffffffffbbfffffeffffbeffffeeg22/bg35/affffffag26/bg33/efffffeg37/bg15",
  "/efffffeffffbfafffffffffebg28/eeag16/aeg10/effffefefffeeeg11/efffbeaffffffffeffffffffe",
  "g29/eg41/effffffffeffeffefffffffeeg34/effffefeg27/eeffffefeg20/efeeffbfffbg33/bfbfbfbg",
  "17/eg11/efffeg17/efefffafeg10/eg11/efeg21/efeg27/eg11/eg13/effffffffbffbbfffffffbefeff",
  "eefeg18/bfbffeg32/eefefffffeffffffffeffefffffbg218/bbbfffeg55/bg15/ag24/bbg42/bg23/ag1",
  "0/effffffefffffbg10/eeg130/bg27/bfbg59/bfffffbfbfefffffbfbfffeg41/bfbg18/ebfffbeg11/eg",
  "129/efefffefeg40/eeg22/eeg11/effffeeg17/efffffeg16/eg24/eg14/effebfffeeffffffffeg17/eg",
  "30/bbbbffefeg14/efeefffffffffeffffbefafffaeaffffffffeffeffffffffbbfffffefffffffbfffeg1",
  "7/bfbfffefbg27/eeg11/eg17/efff"]

/-- Packed bitset 34 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask34 : Nat := sunMask% [
  "g123/bg23/bg22/abg17/abfffeeg11/effffbbg188/efffffffbg173/eg59/eg17/bg29/eg17/aeg10/ef",
  "fffffeffffeeg11/effffeag17/eg71/effffffffeffeffefffffffeeg77/eg68/bfbg17/eg11/eg27/efe",
  "g111/bffbffffffffbfffffeg59/eg17/effffffffbg220/bg101/bg66/ag23/bg170/bfbg65/bfffeffff",
  "fffbfffeg41/bfbg18/ebfffbeg11/eg178/eg123/efffbg13/eg50/bbg19/efeeg17/affffeeg11/eg23/",
  "bg23/bg34/eg11/eg17/efff"]

/-- Packed bitset 35 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask35 : Nat := sunMask% [
  "g123/bg21/bfbg23/bg18/bg22/bg112/eg35/efffffeg29/efffeg29/bbg10/beffffeeg22/bg35/affff",
  "ffag66/eg59/eg17/bg29/eg17/aeg10/effffffeffffeeg11/efffbeg90/effffffffeffeffefffffffee",
  "g34/effffeg29/eeg71/bfbfbfbg17/eg11/eg27/afeg22/eg53/eg11/eg22/bffbffffffffbfffffeg21/",
  "bfbg35/eg26/bg219/bbfffeg55/bg41/bg66/ag23/bg170/bfbg65/bfbfefffffffbfffeg62/ebfffbeg1",
  "1/eg239/eg62/effebffffeffffffffeg48/bbbbffeg16/efeefffffffffefffffefafffafag11/effffff",
  "ffbbg13/bg21/bfbfffeg29/eeg11/eg17/efff"]

/-- Packed bitset 36 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask36 : Nat := sunMask% [
  "g123/bg21/bfbg23/bg18/bg20/bfbg113/eg56/effeg56/bg29/bg35/bg151/bg29/eag16/ag11/efffff",
  "feffffeeg15/befffffffffeg38/eg56/effffffffeg41/eg27/eg76/bfbg57/efeg48/eg74/bfffffeg23",
  "/bg35/eg26/bg224/eg55/bg40/bbg42/bg23/ag10/eg12/bg142/bg27/bfbg59/bfffffffffefffffbfff",
  "ffeg62/ebfffbg144/eg71/eg16/eeg80/efffbg31/eg30/bfbfffffeg14/efeefffffffffefffffefafff",
  "ffag35/bfffeg17/bfbfffffbg27/eeg11/eg17/efff"]

/-- Packed bitset 37 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask37 : Nat := sunMask% [
  "g122/bbg23/bg42/bg21/bbg113/eg56/effeg14/effeg178/eg59/eg16/ebg28/eeg17/eeg10/eg28/bea",
  "g17/eg71/eg14/effffffffeg39/eg29/efffffefeg20/effeg46/bg17/eg15/eg23/efeg123/bffeffeg5",
  "9/eefeg23/bg224/eg96/bbg42/bg23/eg10/eg12/bg172/bg69/efffffbfffffeg62/ebfffbeg141/efeg",
  "46/eeg23/eg98/efffbg31/eg30/bfbfffeg16/efeg10/efffffefafffeeeg27/efffffffbfffeg17/bfbf",
  "ffeg29/eeg11/eg17/efff"]

/-- Packed bitset 38 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask38 : Nat := sunMask% [
  "g109/bag11/bag23/afffaaefffffffffefabfffeg18/bbfffffffffeg11/babg13/aafafffafag20/baea",
  "ffffffffafeabfffeg15/eefefffaeafffffffffeeg30/eg17/effffeeg10/bfbfffeeg11/efffffebfffb",
  "fffffafbfffeeffffbg119/eg35/ebg10/efbg22/bbg15/efffffebffbbaaffffffffaabfffbbag21/baaa",
  "g14/efeefffffffffeffffeefefffbbbffffffffeeeefffaeag112/eeffeeeg10/eeg22/eeefffffffffee",
  "g16/efeffeefeg22/eeg20/eag24/ag10/effffffeg10/effffebfffffeefffffbfffeeefffffeg111/bff",
  "bffffffffaeffffaefag17/abfbg11/afebbg14/efeffeefefffeefffffffbfeeeffffeebbg109/bbafffe",
  "fefffaabbg38/aeabbg14/effffeeg12/efbfeeefffbaabbfbbbfffeg11/eg23/bbg10/bfbfbfeg12/efff",
  "fbfffbfffffffffbfbffffffffabfbg115/eefffffbg23/bffbfbg11/beffbfeg17/aaffbffbffffffffbf",
  "efffffbaffffbffbg14/bbfbg20/bfbbffffffffbffbg50/bfbfffffefffbfbfffefag18/eg22/eg15/aff",
  "ebfffaeg11/effffeffffbfeffeg11/ag18/bfbbfbffaffffffffbffbg17/eg18/bfeffeffbbfbbfffffff",
  "feeffffefefffeeeg17/efffeeg17/eeg15/effffffeeg10/eefffffffffbaffffeefffeeffffeag20/bg3",
  "2/effffeaffbffebfffffffffeeeffffaffbfbfaaffffffffeefeg27/efeg14/efeeg15/afabffeeefffff",
  "ffffeeeffbbffbffbfbfffeeffffabbffbabbg15/bfbbffabfffffffffbfffbg14/eg11/aabg15/eefff"]

/-- Packed bitset 39 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask39 : Nat := sunMask% [
  "g110/eg12/ag23/affffbg12/ag46/bag14/effafffffag32/afeaffffeg15/eg19/eg71/eg29/afbfffff",
  "ffffbg119/eg35/eg11/eg41/effffffbg20/bg23/bfag17/eeg17/eg22/eeg112/eeg52/eg47/eg47/bg1",
  "7/eg35/efffffeg123/bg26/ag14/bfebg17/efffffeg16/efffffebg220/bg53/bg165/eg33/bfbg11/bf",
  "ffffeg17/eg23/bg47/bfbfffffffffbg55/bfffffefffbg26/eg22/eg15/effeg44/bg20/bbg16/bg58/e",
  "g12/eg40/eeg23/eg10/eg11/eg75/eg17/efefffffffbfbfbbffffffffeffeg82/eeffbfffbfffffffffe",
  "ffffffbfffffbg17/bbg46/bg16/efff"]

/-- Packed bitset 40 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask40 : Nat := sunMask% [
  "g123/bg23/bg18/bg22/bg22/bag166/bg29/bg173/eg53/efffffeg47/eg17/eeg17/eg17/effffeag112",
  "/eeg40/eg11/eg24/eg22/eg47/bg17/eg23/eg11/efffffeg111/bffbffffffffbfffffeg20/eg14/afeb",
  "g20/effeffffefffffffffefefffffebg220/bg101/bg117/eg53/eg17/eg71/bfbfffffffffbg55/bffff",
  "fffffbfffffeg20/eg22/eg18/ebfffbeg11/eg178/eg23/eg11/eg87/efffbg13/eg26/eg44/efeeg17/a",
  "ffffeeg11/effbg20/bg23/bg46/ebg16/efff"]

/-- Packed bitset 41 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask41 : Nat := sunMask% [
  "g123/bg23/bffffbg10/efabfffeg19/bfffffffffeg11/bbg131/eg23/eg17/eg17/eg178/eg13/bg45/e",
  "g16/ag29/eeag16/eefffffffffefffffefeg21/beag113/eg39/efeg27/effffeefeg23/eg46/ag17/eg1",
  "5/efffffffefffffbg11/eg123/bg41/bfeg16/efffffefeffffeg17/ebg219/bg101/bbg166/effffeg17",
  "/eg73/bfffffffffbg65/bfffffeg62/ebfffbg142/efefffefeg21/eeg17/eeg22/eeg27/efffffeg59/e",
  "ffffeeffbg38/efeg27/efeg14/eg18/efefffeeeg14/bbfffffbg13/bfffeg17/bfbfffebfffffffffbg1",
  "8/eg12/abg16/efff"]

/-- Packed bitset 42 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask42 : Nat := sunMask% [
  "g109/bg37/bfffbbg12/ag46/bag14/bffbfffbfbg32/bffbg71/eg36/bffffeg11/efffffebg11/bg165/",
  "eg11/efbg61/beffffbbag41/eg10/efffffeg23/aeg114/eg15/eg23/efeg32/eeg25/eg230/beffffbg3",
  "5/bfebg17/efffefefffeeg16/eebg110/bbg71/efffffeg12/eg10/aabfffbg41/bg59/bg119/eg29/bff",
  "bg13/bfffbfeg17/afffbffbffffffffbfffffffbag23/bg24/bfffffffffbg53/bg11/bfffffffbg18/eg",
  "22/eg15/affebfffbg22/bfeg14/bg18/bfbbffffeffffffffbffbg17/eg45/efefffffeg21/eeg17/eeg4",
  "5/bfffffeg32/bg32/effffeeffbffebg16/affffbffafffffffffefeg27/eg16/effeg21/eeeg14/bbfff",
  "ffbfbffffeffffffbffbabbg17/bg33/eg12/ag16/eefff"]

/-- Packed bitset 43 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask43 : Nat := sunMask% [
  "g109/b33f3fe6676fa22fffeeefefbf23ffa2333fafb76fa2632fffffffa223ffe677efff2f2faaebafeae",
  "32fa6232fa233afffffffb33fbffffffbf7373bb33bfffffffbff33fbb33ffbbfb73fb3337g18/bfff37bb",
  "bfbbfff77ffb3333bb3333g12/ebfafffefabffaf2fffefeffebfebfeaffbfeffbfffef6fffffffffaf3bf",
  "eef7fffff3ffeafabfeff2bffaf2bfeefbbfffffffeaf2ffbb33ffae6232baaabfeeeefeabf23faa2273ff",
  "fffffb3333ffffffee667ffe6776aff276ffffffaea2b2fa2232aa2332ffffffea22f2ab7ff2ee6f3ag12/",
  "abfffffa6f33eeff76fa6f33ffffffaa6f3beeff76ffff32aaefbabeef32fa6f3faa6f33ffffffaa6ff2fb",
  "23fbfffffffa27ffffeffffbf3fffffffffafbg16/27fbfee7fffffbfbfeag10/bbbf3ff33f3fffffffa23",
  "f3fb33fbaeeabafe66ffeffffebbf33faa2fb3aafb72fa2232ffffffba223fee6776aff232fababaaeaf33",
  "fa6272aa2f32ffffffee66feabbaffaff23eba33bffefffeabf23faa3237eafbf7fa3a7effffffaa337fff",
  "7777bfff36aababeeeb237fa3236g12/aa32f6efa2fafffffffaaabfeeeffeebf33feaa237eafb72faaf33",
  "ffffffeee67feeeff6eff233eafabaeeee76faa232faa772ffffffefe6f6ffffffaf627abf23ffefeefebf",
  "f27faffag10/2272ffffffaf22fbffffffaff272afaafbafa272ffffffbf3373ffffffaf22f6fb22f2fe62",
  "b2fa22ffffeefefbf23ffa2273fefb72fa2232fffffffa2f3bfe677effff76faaabafea23afe6f76faf336",
  "fffffffaaafafbf3f3ff7733fb33bffffffffbff3ffb3333fffb73g13/bb33bfffffffff333ffffffffb33",
  "ffb3733fb33f3ffffffff3ff3eb23f2af6732bf23bfeeefffeff77faa2333fffffffaa332g14/6777eff77",
  "6bfbbbbaea732faabbaaa2332ffffffaaabfaebaafabffbbbbffabfefeefeabfabfebaabbfffffffbfbbaf",
  "fffffafaebbefeffeffffffabaabafffbbbffffffbfbbbbffffffabaafaafe2f6ae6f76bfffffeeeefefff",
  "7ffae6273bffbf3g12/be76fbfe6776aff2f2aeeafaeee6f6ff7373g12/af62f2g114/af723ffb32bfffff",
  "ffaff23fbb333fabfb7ffb3a3fffffffaff3bfffffffaff23fffffffafb23fff767fab33ffffffffef32ff",
  "ab36f2aef632bb77bfeefffeabf63faa3633aafff2g12/aaf63bee7776eff677aabfbafebebafb363aaab7",
  "32ffffffaa36f2fb33f3bf7333bb33bfffffffbbf37fbb3733bbfb73ffbfbbffffffbb3b3fff7f77bff333",
  "bbbbbbbfb3f3fbb333bbbbbbffffffbb33fbabg11/a22bfeeeefeeff67faaa333aaff73fa2232ffffffaa2",
  "23beeeffeeffabaaaafbaaea2f2fe66f6g12/aa22f2fffffffe6f72fe6fffeeeffeabff3fbb3ff3aaff72g",
  "12/aa2f3fffff77ffffffeaafbaaeaf32fa2f3aaa3fb3ffffffaa2ff2af22f2ae7272bb33bfeeeefefffff",
  "faa2333bafb72faeafaffffffbb33fbee7f76aff232aaaafaaea232fa2232aa2372ffffffbb33f3bb23f2b",
  "e62f6ba23fffeeeffbbf3ffba26fffafbf2fa22f2ffffffbb33fbfe67ffbff3f3baaafbbeafffff22f2ba2",
  "3f2fffffffe6ff6"]

/-- Packed bitset 44 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask44 : Nat := sunMask% [
  "g109/b33f3fe6676fa22fffeeefefbf23ffa2333fafb76fa2632fffffffa223ffe677efff2f2faaebafeae",
  "32fa6232fa233afffffffb33fbffffffbf7373bb33bfffffffbff33fbb33ffbbfb73fb3337g18/bfff37bb",
  "bfbbfff77ffb3333bb3333g12/ebfafffefabffaf2fffefeffebfebfeaffbfeffbfffef6fffffffffaf3bf",
  "eef7fffff3ffeafabfeff2bffaf2bfeefbbfffffffeaf2ffbb33ffae6232baaabfeeeefeabf23faa2273ff",
  "fffffb3333ffffffee667ffe6776aff276ffffffaea2b2fa2232aa2332ffffffea22f2ab7ff2ee6f3ag12/",
  "abfffffa6f33eeff76fa6f33ffffffaa6f3beeff76ffff32aaefbabeef32fa6f3faa6f33ffffffaa6ff2fb",
  "23fbfffffffa27ffffeffffbf3fffffffffafbg16/27fbfee7fffffbfbfeag10/bbbf3ff33f3fffffffa23",
  "f3fb33fbaeeabafe66ffeffffebbf33faa2fb3aafb72fa2232ffffffba223fee6776aff232fababaaeaf33",
  "fa6272aa2f32ffffffee66feabbaffaff23eba33bffefffeabf23faa3237eafbf7fa3a7effffffaa337fff",
  "7777bfff36aababeeeb237fa3236g12/aa32f6efa2fafffffffaaabfeeeffeebf33feaa237eafb72faaf33",
  "ffffffeee67feeeff6eff233eafabaeeee76faa232faa772ffffffefe6f6ffffffaf627abf23ffefeefebf",
  "f27faffag10/2272ffffffaf22fbffffffaff272afaafbafa272ffffffbf3373ffffffaf22f6fb22f2fe62",
  "b2fa22ffffeefefbf23ffa2273fefb72fa2232fffffffa2f3bfe677effff76faaabafea23afe6f76faf336",
  "fffffffaaafafbf3f3ff7733fb33bffffffffbff3ffb3333fffb73g13/bb33bfffffffff333ffffffffb33",
  "ffb3733fb33f3ffffffff3ff3eb23f2af6732bf23bfeeefffeff77faa2333fffffffaa332g14/6777eff77",
  "6bfbbbbaea732faabbaaa2332ffffffaaabfaebaafabffbbbbffabfefeefeabfabfebaabbfffffffbfbbaf",
  "fffffafaebbefeffeffffffabaabafffbbbffffffbfbbbbffffffabaafaaf62f6ae6f76bfffffeeeefefff",
  "7ffae6273bffbf3g12/be76fbfe6776aff2f2aeeafaeee6f6ff7373g12/af62f2g114/af723ffb32bfffff",
  "ffaff23fbb333fabfb7ffb3a3fffffffaff3bfffffffaff23fffffffafb23fff767fab33ffffffffef32ff",
  "ab36f2aef632bb77bfeefffeabf63faa3633aafff2g12/aaf63bee7776eff677aabfbafebebafb363aaab7",
  "32ffffffaa36f2fb33f3bf7333bb33bfffffffbbf37fbb3733bbfb73ffbfbbffffffbb3b3fff7f77bff333",
  "bbbbbbbfb3f3fbb333bbbbbbffffffbb33fbabg11/a22bfeeeefeeff67faa2333aaff73fa2232ffffffaa2",
  "23beeeffeeffabaaaafbaaea2f2fe66f6g12/aa22f2fffffffe6f72fe6fffeeeffeabff3fbb3ff3aaff72g",
  "12/aa2f3fffff77ffffffeaafbaaeaf32fa2f3aaa3fb3ffffffaa2ff2af22f2ae7272bb33bfeeeefefffff",
  "faa2333bafb72faeafaffffffbb33fbee7f76aff232aaaafaaea232fa2232aa2372ffffffbb33f3bb23f2b",
  "e62f6ba23fffeeeffbbf3ffba26fffafbf2fa22f2ffffffbb33fbfe67ffbff3f3baaafbbeafffff22f2ba2",
  "3f2fffffffe6ff6"]

/-- Packed bitset 45 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask45 : Nat := sunMask% [
  "g109/bfffffe677ffffbfffeeefffbf23ffa6f3ffffffffa26fffffffffaa23ffe6g18/e3ffffffffa2g10",
  "/b33g10/777fbb7bbfffffffbff73fbb77g10/73g35/77fff773fbbff3g14/bfafffffbbffffffffefeffe",
  "bfebg14/ef6fffffffffef7ffeef7fffffffffafafffff2bffef6bfeeffbg122/bg23/bfffffaef3fffff7",
  "ffaeg10/aef3ffeg11/affffffff3ffeeffffaff7ffffffffeeffffbfbfffffffffa67ffffeffffff3ffff",
  "fffffbfbg16/e7fffee7fffffffffeg12/bfffff3g10/a2g114/effeff77ffff7fffeffffefff7fff7e7fe",
  "ffffffefefffffffffef77fff77ffffffffeefeffeef6g21/e76g116/af637fbf73ffefeefffff2ffaffeg",
  "10/aaffffffffafa2g14/effaffaffaffffffffbf3fffffffffbfaag10/73bffa63ffffeg10/a637g20/be",
  "fbg16/afffefabffeef7ffaff3ffffffffaebg111/bfbffbf777fbf63ffffffffeff77fabef7ffffffffaf",
  "3g16/77g11/bffeef77fffffffaaff7fffffffbaabfffbg16/efffffafffbffbffbg19/bfffbfeg11/ebff",
  "ffffffbfffffffbfbfbfffffffbbbffffffeffeeff7fffffffeefefffff7fffef6g21/ef6fffef7fffffff",
  "feefeffeef6fffff77g16/6g118/7b7ffb7bffffffffbffb7fbb7b7ffbfb7ffb3bffffffffbffbg23/b7ff",
  "f7f7fbbbg15/bfffffffff7fbf77bfefffffaff63faf763fag23/ef77g17/ebfff373g16/efffbfbffff73",
  "3ffb73bg10/77fff773ffbfbg15/bfb3fff7g12/bg15/bffbffffffffb73g15/eeefffeeefffffefffeg11",
  "/eeg10/eeefffeeg10/efffffefffffeeeg15/eeefffffffffe6f7ffe6fffffffffabff3ffb7fffabff7g3",
  "1/eaffffaeffbffeffffee7g10/affffbffaffff7fffbb7bbfeeeeg14/bbfbfffefeg14/ee7fffffffffef",
  "ffffaef2bffe66g14/bb3ffffbfbffbf63ffffe3fffeeffffbf3ffba66fffffffffa32ffffffffbbb3g15/",
  "efag10/26ffba6g10/eefff"]

/-- Packed bitset 46 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask46 : Nat := sunMask% [
  "g109/bg17/eeg10/bg11/aaefffffffffag36/bg10/bbg15/bffbg14/bbg56/bg40/eg60/bfffffbg171/e",
  "g11/efbg23/bg21/effffbg11/affffffeg16/bg24/eg10/eg29/aeg114/eg15/eg23/efefffffffffeg22",
  "/eeg257/eg19/bg22/efbg16/afffefebffeefffffffbffffffffeebg111/bg10/bffbg14/bbg11/afbg29",
  "/bfffeg23/aabfffbg16/eg12/bg22/bfffbfeg21/bg11/bffffffffbfffffffeg14/effeg53/effeffeg1",
  "64/bbfbfffbfbffffbfffffffffbg26/bg26/bg11/bg17/bg50/ebfffbfbg20/bfbfffffffffbfbg21/bfb",
  "g15/bg47/bfbg15/effffffeg22/eeg10/eefffffeg22/eeg29/effffeg59/affffeeffbffeg17/affffbf",
  "faffffffffbbfbg27/efeg14/eg24/eeg15/bbfffffbffffffeg10/eg10/bbg41/eg12/bfffffeg10/eeff",
  "f"]

/-- Packed bitset 47 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask47 : Nat := sunMask% [
  "g140/7g10/b2eg10/aaffffeg19/3fffffffff2g10/b3bg11/7ffbb7bg29/bg35/77fff773fffffbg16/eg",
  "17/eg23/eg11/7ffeff7g17/6g174/7fffeg13/3g23/3g11/7fffffffffeg16/aefffffeg35/e7ffffe7ff",
  "fffffffeg12/bg16/beg114/eg11/7g16/7g10/efefffffffffef77ffff7fffffffffeffffeef6g22/7eg1",
  "18/77g10/eeg34/e6g34/7g11/eg18/3g17/7g24/bg20/efeffffff7fffff3g10/bg118/77ffbfebg27/af",
  "bg32/eef77g11/7ffffffffbabg56/bfffbfeg21/bg11/bffffffffbbg36/7g29/7g17/efffff7g136/7g3",
  "5/bbffffffffbffbg28/7g33/bf77ffeg13/77g26/eff7g17/ebfff3f3g16/eg10/77fffb73g16/7ffffbf",
  "bg17/b7g44/bfbg15/efeffffeeg21/eeg10/eeeffffeg23/eeg16/eefffffffffe6ffffe6g17/7fffffff",
  "7g32/affffeeffbfffffffff7g10/bg16/bb7bg27/efeg14/eg18/ef6ffff66g14/bbg12/67fffff3fffeg",
  "13/7fffffffffa33ffffffffbff7g15/eg12/27g16/efff"]

/-- Packed bitset 48 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask48 : Nat := sunMask% [
  "g123/bfffeeefffffabfffffbffffffffbaeg10/affffeeg18/eg10/ag10/bbg11/77ffbf7bbfffffffbff",
  "73g15/73g35/77fff773fbg41/eg35/eg29/eg156/bff3fffff7ffaeg10/aff7ffeg11/affffffff3g11/7",
  "g26/a67ffffeffffff3fffffffffbfbg16/effffee7fffffffffeg12/bg17/2g126/7ffffffffeg18/efef",
  "ffffffffeff7fff77g14/eefeg22/76g118/7fffff7fffffeffffff7g16/eeg10/eg35/7g11/eg18/3g17/",
  "37g20/bffbg20/effffffff7fffff7ffffffffbfbg118/77ffbfe3ffffffffeff77fbbff7ffffffffaf3g1",
  "6/7g12/bffeef77fffffffafff7fffffffbbbbg20/efffffafffbffbffbg25/eg11/efffffffffbfffffff",
  "bfbg10/bg25/efffff7fffff7g29/7g17/6fffff7g17/6g118/7ffffb7bffffffffbffbffbbfbg10/3bfff",
  "fffffbg26/bffff7fffbfbg27/bf7fbfefffffffff3fbf7f3g25/ef7g19/bfff3f3g27/77fffb73bg10/77",
  "fff7f3ffbfbg15/bff3fff7g12/bg27/bfbg118/effffeefffffffffefffbffffffffbg34/eaffffeeg10/",
  "eg12/bg16/bb7bbg20/bfbfffefeg14/ee7fffffffffeffffffef2bfff67g14/bbg12/67fffffbfffeeg10",
  "/bf7g20/bbg17/eg12/37ffbg13/efff"]

/-- Packed bitset 49 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask49 : Nat := sunMask% [
  "g127/eeefffbfag15/aaeg10/ag24/efffffffffaag10/bbg15/bffbbfffffffbfff3ffbg50/7fffff3ffb",
  "g26/bffffffffeffffebg34/eg21/bfffffbfeeffbg161/7g17/3g23/3g11/7g26/aefffffeg16/bg24/eg",
  "10/eg18/bg11/ag135/eg18/eg11/effffff7g15/eeg24/7g120/bffbf7bffefeg23/aaffffffffafag15/",
  "eg19/3fffffffffbfaag15/e6bffffeg11/7b7g21/eg24/bbfffff7ffeg12/ebg118/7fffbffbffffffffe",
  "fff7fbbff7ffffffffafbg16/7g12/bfffeff7fffffffeaff7ffffffffbbbg20/efffffffffbffbg22/bff",
  "fbfeg11/ebffffffffbg43/eefeg56/eefeg142/7bg20/bb7b7ffbfb7fff3fffffffffbg26/b7fffff7g33",
  "/7g17/7g29/7g19/bfffff3g27/7bbffb7bbg11/7fff7f7ffbfbg15/bff3fff7g28/bg11/bfbg118/6ffff",
  "e6fffffffffafff3fffffffafff7g31/eeffffeeg10/ee7g27/bbfbbg26/efeg14/eg11/eg29/bbbg11/7f",
  "ffffeg10/bffffbb7g21/bbbg16/eg17/a6g11/efff"]

/-- Packed bitset 50 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask50 : Nat := sunMask% [
  "g123/bfffeeffffffbbfff7ffffbfbfffb263fffffffffaefffeeg17/ee3fff667fff6f7ffffffffb33g10",
  "/77ffbb7bg11/33g14/b733g23/3g10/77fff773fbf7fbg28/6fffffeg23/eg11/7ffeff7ffffffffeffff",
  "ffff7ffffffffeg29/bbfbffffffffbff33ffff7fffffffffbf33g10/77g11/7fffffffbffbfffff37ffff",
  "f3g21/eg31/7ffbef3ffffffffeffbffeffffffff3ffaefffffff7g11/3g26/a67ffffeffffff3g28/a7ff",
  "fee7fffffffffeg12/bbffff3g10/b2bg124/77g12/7fff7g10/efefffffffffef77ffff7ffffffffeefff",
  "feefeg20/ef76g20/effffffff77ffff7ffffff7fffef7fffffffffe67fefefffffff7fefffffefee7ffff",
  "77fffefffffffffefe6g10/77g10/eefffff77g15/667fffffffffe6g12/7fffeffffff77fffffffff7g11",
  "/6g18/2fffffefffff73ffff7g11/63g11/bffeffffffff7ffafffffef6ffffff7fffff7ffffffffbfag11",
  "6/ef67ffbf6bffeefffffff77ffff7fffffffffaa37g27/bfffeef77fffabg14/bbabg26/bfffbg14/bffb",
  "fffffffbfffbfefefffffffffefffffffffbfffffffbfbfbffffffffbag11/6g18/7ffff77fffffbg14/bf",
  "fffffff7ffbfffffffefffffe6fffff3g14/bf63g116/ef7ffffbfag11/3fffff7fffbfbffff3affffffff",
  "aff7ffffffffag14/2ffff76ffafbg11/b3ffffffffefffffbf77ffefffffffff3fff77g23/6ffeff7ffff",
  "ff7g10/ebfff3f3g13/bf76g123/aeaffefeg16/bfffffeeefffffffffeeebfeeeg10/aafffafeaffffeeg",
  "14/abbefffffffffe6ffffe6ffffeefffffff3g43/eaffffeeff3fffffffef7fbg19/eff7ffbb73g21/bfb",
  "fffafaffffffffbfbfffeeffffafffffeafffffee2bfff62ffafag22/e67fffff3fffeeeg11/7fffbfbfff",
  "a32ffffffffbff7ffffffffbffffffeeg11/22g16/efff"]

/-- Packed bitset 51 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask51 : Nat := sunMask% [
  "g123/bg16/7ffffbfbffff3g11/aeffffeg17/ee3fffffffff6f7ffffffffb3bg131/eg23/eg11/7ffeff7",
  "ffffffffeffffffff7g142/eg31/7fffeg10/eg17/affffffff7g11/3g26/affffffeg35/a7ffffeg10/eg",
  "12/bg16/bebg125/7g16/7g12/eg11/77ffff7ffffffffeefffffefeg22/76g118/77g10/eeg34/e6g16/e",
  "ffffff77fffffffff7g11/eg18/2fffffeg11/7g24/bg20/ef6ffffff7fffff7g10/bg119/7ffbffbg29/3",
  "g28/bfffeef77fffag15/bbabg74/efffffffffbg11/bffffffffbbg11/6g23/77fffffbg14/bffffffff7",
  "g10/efffffeefffff7g14/bf6g119/7ffffbfbg28/bbffffffffbg59/efffffbf77ffeg13/77g23/7ffeff",
  "7g17/ebfff3f3g16/6g123/efeffffeg23/eg10/eeeffffeg11/efffffeeffffeeg17/efffffffffe6ffff",
  "e7g57/eaffffeeff3fffffffff7g21/eg38/eg14/eg11/eefffffee2bfff66g27/e67fffff3fffeeg12/7g",
  "10/33ffffffffbff7g15/eeg11/2g17/efff"]

/-- Packed bitset 52 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask52 : Nat := sunMask% [
  "g123/bg21/bfbg42/bg20/bfbg131/eg23/eg14/eg11/eg47/bbg64/bg75/bffffffffeg14/bg50/bg42/a",
  "fffffeg10/eg12/bbg15/bag156/eg27/eg28/effeg20/eg83/efeg24/eg34/eeg16/eg79/bg11/bg14/ag",
  "29/bg118/efffffbffbfffeg25/bg28/bfffeeffffffag15/bbabg48/bg35/bg21/bg42/bg41/efffffbg1",
  "7/bg123/bfbg28/bbffffffffbg11/bg37/bbffffffffefffffbfffffeg62/ebfffbfbg16/eg123/bfag46",
  "/eg10/aag12/eg15/bbeg74/efffffefffbg148/bfffeg19/bg26/bffffffeeg11/ag17/efff"]

/-- Packed bitset 53 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask53 : Nat := sunMask% [
  "g123/bg11/bbg17/bg56/bfbg170/eg29/eg29/bbfbffffffffbffbbg16/bbg47/bg59/bffffffffeg38/b",
  "g26/befffffeffffffbg28/afffffeg10/eg12/bfffffbg11/ag156/eg26/eg29/effeg130/eg35/eeg16/",
  "eg91/bg14/afffffeg23/bg120/efffbfeg30/bg28/bfffefffffffag15/bbbbg26/bfffbg17/bg13/efeg",
  "27/bfffbfffffffffag42/bg14/bg26/eg20/bffbg123/bfbg11/bg17/bffffffffbg50/bg20/effffffff",
  "fbg28/eg23/effffbfbg140/affffeg26/efffffffffefeffeg12/abfffeffag20/ebbeg16/eg13/bg43/e",
  "fffffefffbg11/bg129/effffffbffffeeg23/eg27/eeg11/ag17/efff"]

/-- Packed bitset 54 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask54 : Nat := sunMask% [
  "g123/bffffeffffffbbg15/aeg10/aefffeeg18/eg10/eg10/bbbg10/7fffbf7bg11/33g41/3g10/77fff7",
  "73fbfffbg73/eg29/eg165/7g14/efffffeffffffff3ffag20/3g26/a67ffffeffffff3g28/e7fffee7fff",
  "ffffffeg12/bfffff3g11/2bg125/7g16/7g12/efffffffffef77ffff7ffffffffefffffeefeg22/76g118",
  "/7g11/effffff7g16/eeg10/e6g16/eg17/7g73/bg20/eg14/7ffffffffbg120/77ffbfeg12/77g16/3g28",
  "/bfffeff77fffag15/bbbbg26/bfffbg31/efefffffffffefffffffffbfffffffbfbfbffffffffbag30/7g",
  "11/bg14/bg26/6fffff7g14/bff3g118/7ffffbfbg11/bg16/7bffffffffbg11/bg14/bffff7fffbg29/bf",
  "7fffefffffffff3fff7g37/7g11/bfff3f3g140/ag23/bg17/efebffeg11/abfffbffeg20/bbbeffffffff",
  "feeffffeeg13/bg43/eaffffeeffbg140/e6ffffffbffffeg12/7g10/76ffffffffbff7g15/eeg11/27g16",
  "/efff"]

/-- Packed bitset 55 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask55 : Nat := sunMask% [
  "g115/eeeg10/eefffffebfffffbfffffffffeebfffffffffeffffeeg10/eefbffefeg10/eg10/bg12/7fff",
  "bf7bbfffffffbffb3g15/3bg24/7g15/3f3fbfbf3g37/efffffeg29/eg29/eg61/7g41/7g28/effbg20/ef",
  "f7fffff7fffff3ffffffffafffffeffffffff7ffaffbfffffbffffffffeff3g26/aefffffeffffffbfffff",
  "ffffbfbg16/effffeeg10/eg12/bfffff3g11/2bg134/eg20/efffffffffeg16/efffffeefeg20/ef7eg16",
  "/eeffffefffefff7fefeeffffff7fffef7fffffffffef7g11/7fefffffeffe7fffef7fffefffffffffefee",
  "g16/6bffffeffffffbffeffag20/efefffffffffeffeffefafffeffa7fffffffff3f7fffffffefbbg12/bg",
  "44/affbg14/affbffeg14/7ffffffffbg120/7fffbfefffffffffefff7fafaf7g10/b7g15/eg11/bfffeff",
  "f7fffag15/bbbbg22/eeffbffabg16/bg14/efefffffffffabafbg13/bfbg11/abg23/eg47/eg11/eg23/e",
  "g118/7afffbfeffffffffafffffbffb7fffff7ffffb7fffffffbg11/effe7g10/affff7f7fag11/ef7bg14",
  "/bf7fbfffffffefffbfbfbf3g19/efffffefffffefff7g15/3f3g13/eg13/7bfffb7g13/7fffff7ffbfbg1",
  "8/7g11/7g10/bg21/bfbg15/affbfffffffeffeffafbf3ffbff7ffffe7ffffffffabg12/effefbfbfaffeg",
  "20/afbeg15/eefffffffffefffbg43/eaefbfeeffbffffffffeffbfffffffefeg118/e6fffbffbffffeeff",
  "fffffffefeg10/6effffffffbbbffffeeg10/eeg11/2fffbeg12/efff"]

/-- Packed bitset 56 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask56 : Nat := sunMask% [
  "g128/eeg12/bfffffffffeeg10/eg16/eefbffefeg10/eg10/bg16/bffbbfffffffbfff3g16/bg24/7g17/",
  "3fbfff3g73/eg29/eg156/eff7fffff7g14/bfffffeffffffff7ffaffbg17/3g26/aefffffeffffffbffff",
  "fffffbfbg16/effffeeg10/eg18/3g11/2g156/efffffffffeg16/efffffeefeg22/7eg140/effeg20/eg1",
  "7/eg90/bffbg17/bffeg14/7ffffffffbg120/7fffbfeg13/7fafef7g10/bg16/eg11/bg27/bbbbg22/eff",
  "fbfffbg31/efefffffffffafefbg13/bfbg11/eg24/eg59/eg142/7efffbg10/bfffffbffbg11/bfffffff",
  "fbg26/affffffffag29/bf7fbg13/bfffbg25/efffffffff7g17/3g27/7ffffb7g19/7ffbfbg18/7g11/7g",
  "50/affbg13/afff3ffbff7ffffefffffffffag18/bfbfaffeg20/bfbeg15/eeg13/bg49/eeffbg11/bg129",
  "/7ffffffbffffeefffffffffefeg10/7effffffffbbbg16/eeg15/bg13/efff"]

/-- Packed bitset 57 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask57 : Nat := sunMask% [
  "g128/eeffffffbg15/eebfffffffffeffffeeg10/eefbffefeg10/eg10/bg16/bffbg11/bg62/bg77/eg29",
  "/eg156/eg14/bffffffffafffffeg11/ag20/bg26/aefffffeffffffbfffffffffbfbg16/effffeeg10/eg",
  "12/bfffffbg11/ag156/efffffffffeg16/eg29/effeg17/eg17/eg47/eg23/eg32/effeg20/eg17/eg29/",
  "eg63/bg17/bffeg23/bg124/bfeg15/efeg12/bg28/bg11/ag15/bbbbg26/bfffbg31/efefffffffffbfef",
  "bg13/bfbg11/ag84/eg143/efffbg10/bg20/bffffffffbg11/eg14/ag23/bg30/bg57/bfbg140/affbg13",
  "/eg14/efffffffffag16/efbfbfaffeg20/afbeg16/eg13/bg53/bg11/bg129/effffffbffffeeffffffff",
  "fefeg11/eg27/eeg11/ag17/efff"]

/-- Packed bitset 58 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask58 : Nat := sunMask% [
  "g117/eg11/eg23/eg27/efffffefeg38/bffbffffffffbg19/bg45/bg41/eg35/eg29/eg61/7g118/bffff",
  "feg11/ag17/eg29/ag47/eg11/eg30/bg166/eg22/eeg151/bg17/bg20/eg50/bg57/ag168/7fffbg11/ef",
  "ffffafbg41/bg27/bfbbg26/bg20/bg14/eg11/abbg15/bg14/bg23/eg59/eg23/eg119/efffbg10/affff",
  "ffffbg11/bffffffffbg14/eg11/affffffffag31/7g102/bfffb7g106/bg10/eg20/efffffffffbbg12/e",
  "ffffffffaffeg20/bfbeg15/eg65/eg11/eg132/7g12/efffffffffefeg20/bbbffffeg11/eg16/beg16/"]

/-- Packed bitset 59 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask59 : Nat := sunMask% [
  "g116/eefffaeaffffeeg11/bfffffffffaeeg10/eg14/bfbfffffefefffffffffaebfffffffffbg16/bffb",
  "bfffffffbfff3ffbfbg10/bff7g18/bfff37g16/3bbbfbf7g22/bffeg10/effffffaffbffffffffeg11/ef",
  "fffeeg20/bfffffffeeffbg152/aefbbffff7ffa6g10/bfffbfeffffffff3bfaefbffeffbbfffffffa7f7g",
  "26/aefffffeffffffbfffffffffbfbg16/effbfeeg10/eg15/bff3bf7ffffffff2g123/bg11/ag16/7feg1",
  "0/aebfffff7ff7g12/eeg22/bf3ff7g117/bfbbffbffeffffffffaffaffbg11/affffffffag11/bfffffaf",
  "fag14/bffb77ffffffbffag10/7bbbfa6affffeeg10/6a7bg19/affbbg10/7fffefbfffffbbffff7ffafb7",
  "ffffffffbebfbg11/bfffbg15/bfbfbfffbfbg13/bg25/bfffffffbfffff7g20/7ffbbfebffffffffefff7",
  "faaef7bfffffffafbf7g14/6ff7ffffffffbbfffeff77ffffffaafff7ffffffbbbbfbfffffffffbfbbfffb",
  "fefffffaffbbffbfbfbg24/eg11/abefbffffbbfffffffbffbffffffffbbebg23/eg39/eg17/efeg23/eg1",
  "19/bfffbffbfffffffbffbbfbbfb3g10/bffffffffbfffbfffffffbfff3fffffffbffb3fffff7fbbfbg26/",
  "bf7fbfefffffafffffef7f7g25/ef7ff7efff77g16/3bg17/bffffffff7bbbfb7bbfffffffbfff7fbf7f3b",
  "bbfb7bg12/bbbfbfff7fffbfff3fbfbbbg14/bbbffffffffbb3bfbg13/bffbg11/7fbbff3bfbff73fbbff7",
  "fffffffbbfbbg10/bbbbbfffbffff3g18/bfbff3g13/eefffffffffafffbfffffffbg17/afag15/eeafffe",
  "eg10/aeffbfffffffffag17/7g17/ef7fffff7ffeeeg14/ee7ff7efff77feeefffefe77ffff7fff7ff7fff",
  "fffff7ff7ffffffff7afffffbffffeeffbffbfffa6eg20/bbbffbg13/aag14/bba7bg10/6fff"]

/-- Packed bitset 60 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask60 : Nat := sunMask% [
  "g121/bfbfffffeg11/bfffffffffafeg33/efefffffffffafbg26/bffbbfffffffbfff3ffbfbg56/bbfbg2",
  "7/eg10/eg18/eg16/eeg20/bfffffffeeffbg152/affffffff7ffeg11/bfffffeg11/afffffeffbfffffff",
  "fbg29/ag47/eg11/eg166/eg18/eg11/effffff7g15/eeg145/bfffffbffeg14/bg11/affffffffag17/ag",
  "17/bffbg22/7bbfff7afffffeg10/7b7g41/bfffffbfffff7ffafbg130/7fffbffbffffffffefff7faaff7",
  "ffffffffafbg16/7g12/bfffeff7fffffffaag34/effffffffbbffbfbg26/eg11/abffbffffbbfffffffbf",
  "fbg35/eg39/eg17/efeg143/bg21/bfb7g19/bfffbg22/b3fffff7fbbfbg28/7g17/7f7g27/7g25/3g140/",
  "bffbg11/7g11/7ffbbg10/bbfbg19/bg42/eg10/afffbg49/eeg10/aeffbg56/efeg14/eeg54/7bg17/bff",
  "fe7eg20/bbbg16/eg16/bafbg14/"]

/-- Packed bitset 61 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask61 : Nat := sunMask% [
  "g116/eg11/eeg22/eeg10/eg22/efeg10/eg27/bffbbfffffffbfff3g59/3fbg41/eg35/eg21/bfffffffe",
  "fffbg152/effbfffff7g14/bfffffeg11/affffffffbffffffffeff7g26/aefffffeg35/effffeeg10/eg1",
  "8/3g147/eg30/effffff7g15/eeg145/bg35/affffffffeg17/effbg47/afffffeg11/a7g20/bffbg17/bg",
  "11/7ffeg132/7fffbfebffffffffefff7fafef7g10/bg16/7g11/bbffffff7fffffffag41/afffbffffbg2",
  "6/eg11/abefbffffbbfffffffbg38/eg59/eg143/bfffbg10/bfffffbffb7g10/bffffffffbg26/b7fffff",
  "7fbg29/bf7fbg15/7f7g27/7g25/3g27/7bfffb7g13/7fff7f7g20/bffffff7g12/bg45/bffbg13/bfff3f",
  "ffff7g14/bg16/bfbfffbg42/eefffffffffefffbg43/eeafffeeg10/eeffbg27/7g29/eeg15/e7g11/eff",
  "ffefeg10/7g23/7bg10/eefffffffffefeg20/bbbg16/eeg15/beg16/"]

/-- Packed bitset 62 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask62 : Nat := sunMask% [
  "g117/eg11/eg23/eg27/bfffffefeg38/bffbffffffffbg19/bff7g23/7g17/bbg30/eg10/effffffeg23/",
  "effffeg30/eg179/bfffbfeg11/afffffffffbfffffffeg29/ag45/bfeg11/eg15/bfffff7g144/eg16/7g",
  "13/effffff7ff7g12/eeg151/bg17/bg20/eg62/bfffffafffffeg11/ag21/eg27/bfffffffeg132/7ffbb",
  "g11/efffffaffffbg11/7g14/7ff7ffffffffbbg14/ag41/ag35/eg11/abg16/bg38/eg59/eg256/7g47/7",
  "g26/bg31/b7g40/bg19/bg45/bg27/7fffff7fffffffbbg21/bg42/eg65/eg11/eg30/7g30/eg15/e7ff7f",
  "ffff7feg42/7ag21/efeg20/bbbg16/eg15/bbeg16/"]

/-- Packed bitset 63 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask63 : Nat := sunMask% [
  "g117/efffafefffffeg23/eg33/efefffffffffeg28/bffbg17/bg56/bffbg24/bffeg10/effffffeffbg2",
  "0/effffeeg29/effbg161/7g14/bg17/efffffeg41/ag47/eg11/eg154/bg11/ag29/aeffffff7g15/eeg1",
  "45/bfffffbffeg14/bg20/ag35/bffb7g22/bbfff7afffffeg10/7a7g53/7ffefbg29/bg17/bg47/bg34/7",
  "fffbffbffffffffefff7fafff7g27/7g12/bg14/ag26/bffbfffbfefffffafffbffffbg26/eg11/abffbff",
  "ffbffffffffbffbg35/eg57/efeg168/7g47/7g39/7fffffffffbfffffff7f7g27/7g25/3g140/bffbg23/",
  "7fffbg10/bbg21/bg42/eg10/bfffbg25/bfbg22/eg10/beffbg47/7fffff7ffffeg15/eg13/effffff7ff",
  "fff7g27/7ag21/e7eg20/bbbg16/ag34/"]

/-- Packed bitset 64 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask64 : Nat := sunMask% [
  "88cbff008a2f004e2fc8abff108affa88fef118f2ff8aaffffffff000e2f044bffffffff00fe2f0ffa6fff",
  "ffff020b2f2aaa2f232aff01ffff042a4f806a4f086aff22aaef206a4f15bb1ffa2affffffff02ae0f047f",
  "ffffffff11fb1f00fa0f513g15/222aff227fff081a0f355b1f483aff009a8f201a6g25/045bffffffff80",
  "fe0f00fa0f445f4f33fbffaabeaf22ffff115bff2faf2f224afff82aff008a8f200a4ffffffff80fffffff",
  "ff11ff9f045bfffffffff3fb3f22ff2f410f8f02fa0ff2aa2f222ag116/5f1fffffffff4f3fff4f8f8fff0",
  "fcf5f8fcg13/4f8f8f4g11/5fff8f4fff8f4f1fff6f2fffefefef6f2ffffa4ffff00f0ff04f0ff82ffff5d",
  "fdff01f4ff1ff2g14/32f2ff44g10/4ff2fffff0ffffffff20f8fffef6ff73fff087bff08fa1f086e0f4c6",
  "fff89aa8f286fcf09fb0ffa2affffffff282e0f0c6bffffffff0cfa0f08fa0f4c6f4f0a2f2f3aaa2faaaef",
  "f805bff953f1f91fb1f8a7aff809aafffffffa1df0ffa1afffffffff01f0fc45bffffffff91fb1fc0fa0fc",
  "05f0fffffffa2ba2fa27g117/00fa0f007bff2a2fff00ff8fa22acff3aa2ff82affffffff002f2f046ffff",
  "fffffa2fa2g13/022a2f32aa2f2a2afffffffff15b1ff24affff6afff5ffdff06b5ff1cffff84effffffff",
  "f14f1g16/a1ffafb9ff86f1ff27a1ffafe3ff26affb15bffffffff3f5bff7d7fff339bfff11bffb19bfff9",
  "1bffffffff311fffb75bffffffff31fbffb9fbff711fff331bff33bfffffffff2f6bff202e0fa8ea8fffff",
  "ff60aa8f20aa4fffbb1g19/357bffffffff20fb1f74fe4fffffff666e4fffffff2a2aff88cbff9ddbdfaff",
  "aaf88eafffeeabfa8cacffffffffcfeffffffff98ce8faefbffffffff88fa8ff8fa9ff8cf8f8aca8faaeaa",
  "faafaff444fff44ce4ffcceff4c6eff44cecf666e6f45ce4ffcceg14/664fffffffff44fe6f44fe4f444f4",
  "f466f4fffffff666eff0f5fff223a2f005a0fffffff049a9f223e6f059a0g13/989e8f045bffffffff00fa",
  "0f21fe0f40ff0f0a1a0f22ba2f223aff1f5fff511b1ffffffff93bff999b9f311b5ff19b3ffd1fffffffff",
  "11ff9f157bg14/95fb3fff1f1f135b1f3bbf3f7f7fff1f4bfff44e4f0f4a0ffa2aff008a8f200a4f018a0f",
  "f80ag14/444g15/00fa0ff51f1f4ffe4f22aa2f2a2aff004bff800a0f084a1f082aff308e8f2f0e4f418a0",
  "ff80effffffff080e0f266bffffffff0ffa0f00fa4f4fff0f020a1f23aa2f222bff504bff911b1f004a0f0",
  "f2aff008a8f319b5f018a0ff80affffffff888e8f044bffffffff00fa4f10fb0f400f0f020f0f22ef3f262",
  "aff8ccbff000a0f004a0f082aff208b8fa88acf019a0fff0affffffff002e2f064bffffffff08fa4f22fa2",
  "f488f0f222a2f22ba3f223aff00fbff00ff0f00fa0f0afafff0fa8f20fa6f8ffa8ff8faffffffff11ff1f0",
  "4fbffffffff40faff0ffa0ff5ff5f0afa0f22fa3f22fafff04bff0f1affc8caff193bff008aff280aff4fc",
  "eg14/000eff575bffffffff88g10/511fff820aff22aaff666eff"]

/-- Packed bitset 65 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask65 : Nat := sunMask% [
  "88cbff000a2f004e2f88abff108affa88fef118f2ff82affffffff000e2f044bffffffff00fe2f0ffa6fff",
  "ffff020b2f22aa2f232aff01ffff042a4f006a4f086aff22aaef206a4f15bb1ffa2affffffff022e0f047f",
  "ffffffff11fb1f00fa0f513g15/222aff227fff001a0f355b1f083aff009a8f201a6g25/045bffffffff00",
  "fe0f00fa0f445f4f33fbffaabeaf22ffff115bff2f2f2f224afff82aff008a8f200a4ffffffff80fffffff",
  "ff11ff1f045bfffffffff3fb3f22ff2f410f0f02fa0ff2aa2f222ag116/5f1fffffffff4f3fff4f8f8fff0",
  "fcf5f8fcg13/4f0f8f4g11/5fff8f4fff8f4f1fff6f2fff6fefef6f2ffff24ffff00f0ff04f0ff82ffff5d",
  "fdff01f4ff1ff2g14/32f2ff44g10/4ff2fffff0ffffffff20f0fffef6ff73fff087bff08fa1f086e0f4c6",
  "fff89aa8f286f4f09fb0ffa2affffffff282e0f0c6bffffffff0cfa0f08fa0f4c6f4f0a2f2f3aaa2faaaef",
  "f805bff953f1f91fb1f8a7aff809aafffffffa1df0ffa1afffffffff01f0f845bffffffff91fb1f80fa0fc",
  "05f0fffffffa2ba2fa27g117/00fa0f007bff2a2fff00ff8f222a4ff3aa2ff82affffffff002f2f046ffff",
  "fffff22fa2g13/022a2f32aa2f222afffffffff15b1ff24affff6afff5ffdff06b5ff1cffff84effffffff",
  "f14f1g16/a1ffafb9ff06f1ff27a1ff2fe3ff26aff315bffffffff3f5bff7d7fff339bfff11bff319bfff9",
  "1bffffffff311fff375bffffffff31fbffb9fbff711fff331bff33bfffffffff2f6bff202e0fa8ea8fffff",
  "ff20aa8f202a4fffbb1g19/357bffffffff20fb1f74fe4fffffff666e4fffffff222aff88cbff9ddbdfaff",
  "aaf88eafffeeabfa8cacffffffffcfeffffffff98ce8faefbffffffff88fa8ff8fa9ff8cf8f8aca8faaeaa",
  "faafaff444fff444e4ff44eff4c6eff44cecf666e6f45ce4ffcceg14/664fffffffff44fe6f44fe4f444f4",
  "f466f4fffffff666eff0f5fff223a2f005a0fffffff049a9f223e6f059a0g13/989e8f045bffffffff00fa",
  "0f21fe0f40ff0f021a0f22ba2f223aff1f5fff111b1ffffffff93bff999b9f311b5ff19b3ffd1fffffffff",
  "11ff1f157bg14/15fb3fff1f1f135b1f33bf3f7f7fff1f4bfff44e4f0f4a0ffa2aff008a8f200a4f018a0f",
  "f80ag14/044g15/00fa0ff51f1f4ffe4f22aa2f222aff004bff000a0f004a1f082aff308e8f2f0e4f018a0",
  "ff80effffffff000e0f266bffffffff0ffa0f00fa4f4fff0f020a1f23aa2f222bff104bff111b1f004a0f0",
  "f2aff008a8f311b5f018a0ff80affffffff888e8f044bffffffff00fa4f10fb0f400f0f020f0f22ef3f262",
  "aff8ccbff000a0f004a0f082aff208b8fa88acf019a0fff0affffffff002e2f064bffffffff00fa4f22fa2",
  "f400f0f222a2f22ba3f223aff00fbff00ff0f00fa0f0afafff0fa8f20fa6f8ffa8ff8faffffffff11ff1f0",
  "4fbffffffff00faff0ffa0ff5ff5f02fa0f22fa3f22fafff04bff0f1aff88caff193bff008aff200aff4fc",
  "eg14/000eff175bffffffff88g10/511fff020aff22aaff666eff"]

/-- Packed bitset 66 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask66 : Nat := sunMask% [
  "ffffffffde6f6f5f6feffffffffeffefdfff7fdfeffffeffffffff7f7e6f6f5g15/effe7g11/6fffffff7f",
  "7ffff5ffffff7f6fff7f6ffdfefff7feeffd7f6fffff7ffffeg11/e7g20/5fe7g20/77eg10/7eef7f7ffff",
  "efeffffffef6f7eeg25/6f7g10/6feeffffeffffffeffffffffeffefffffff77g10/6fdffffffefff4deg2",
  "6/75g17/7ffffeeg17/7ffffeefeg118/dfffffffff7fffffffdfefff5fffffdfeg19/6g11/7fffeg19/ef",
  "ffef6ffffffedfffffdf6fffdf6ffcfffff5dffffeff7g38/cff6fffff7ffffffff6ffeg23/7f7f7f7g15/",
  "7g21/7f7f7g13/7fffffffff7fffff7fffffff7fff7ffffffffe5fffff7f7fffffffee7ffffedeefffffff",
  "ffdffffefefffffffffdffefeg15/7ffcffffffff6ffffffffefe6feeg122/7f7f7fff7f7g16/7ff7ffdg1",
  "0/757f7f7f7g10/7ff7g62/efffffddffffddg10/dg23/eg23/efeg112/7fffff7g16/5fefffcfe7fffff7",
  "g21/7g10/4fffff4fe7ffffffff6ff7fffffffff7eg20/ecfffffeffffecg11/eg11/dffffeg11/efffeg1",
  "1/efffffffeeffefffffff76dfffffdeefffdfff6efffff4dfeffefefff5defffcdeg16/dfffffffff64fe",
  "6fe4fe7fffff6ff6g16/7f7fffff7eff6fff7ffffffff5feffeffefff7g19/eff6f7g13/7fedfeffffff7f",
  "ffff7f67ff7f777eg10/5g10/dg11/d7f7ff5ff7ffddfffffffff75ffff7f7g16/5ff7ffffffff7ff7f7ff",
  "f7f7f7g11/dfffff7f7fff7efff4defffcdffffffe7ffcdg17/5g16/4feffffff7ffffffff7ff7ffffffff",
  "f5fffff7effff5fffff7ffffffefffffefffffefffffeg10/7fffff7g12/efffffeg17/effff7fff77g10/",
  "7fff7g13/7ffffffdfffffdg18/7fffffffff77ff7ff7ff7ffffffff7ff7ff7ff7ffffffffefffffffe7g2",
  "0/efefff7ff7g14/77f7fff7g10/eg17/6fe7ff7ff7ff67fff76g14/ef7efffff4ffeffcff6ffffffffeg1",
  "0/75ff7g29/7ffffffffeffff66fffff45fffffffffefdfff7f7ffff4dfff6f5fff7fdg21/7f5fffffffff",
  "eeg17/6ffff66g10/"]

/-- Packed bitset 67 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask67 : Nat := sunMask% [
  "fffffffffeefffff6g23/effffeg16/5g18/eg34/7feffffffffdffffffffeg16/eg11/e7g57/7eeffffff",
  "ffeg42/7g10/7fffffffeg27/7g71/7g168/dg49/eg23/eg17/effffffffeg53/eff6g14/eg125/effffff",
  "7g10/e7fffffdg31/eg40/eeg155/7g15/7g94/dg197/dg47/4g17/eg35/cfffffeg17/eg32/eg40/eeg14",
  "/eg13/efffefeg30/7g11/7ffeg41/dg31/eg23/eg34/7g10/dg20/7ffddg17/7g70/eg13/e7ffeg18/7g2",
  "5/7g27/7g11/7g18/efffffeg10/7g18/eg94/7g46/efffffffeg46/7fffff7g46/6g17/eg23/eg14/7g29",
  "/7g20/cg23/cg65/eg16/"]

/-- Packed bitset 68 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask68 : Nat := sunMask% [
  "g10/ef6fff6g10/eg12/effffeg10/7e6fef7g15/effe7g11/6fffffff7f7g11/7f6g10/efffffeg17/eg1",
  "1/eg24/7g21/7eg10/7fef7ffffffefeg38/eg12/efeeffffeffffffeffffffffeg31/eg81/efeg170/eg1",
  "1/7g23/efffef7ffffffeg17/eg53/effefffff7ffffffffeffeg122/eg16/eeg38/efeg27/effffffffef",
  "eeg125/7f7fffff7f7g33/7f7fffff7g148/eg139/eg12/7g50/eff7g10/eg20/eeg23/eg16/eg11/efffe",
  "g19/eg131/6fff7g10/eg29/effef7g15/effeg12/7f6fff7f7f7g11/7g31/7g13/7fffffff7g19/7g11/7",
  "g33/7efffffeg11/eg22/7g25/7g11/7g15/7g11/7ffffffeg11/efffffeg10/7g18/eg44/7g49/7ffffff",
  "fff7g36/eg38/7g15/7f7fff7g10/eg26/7ffe7ffffeg14/effeg23/eg44/7ffffffffefffffefffffeg16",
  "/7g72/effff7eg10/"]

/-- Packed bitset 69 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask69 : Nat := sunMask% [
  "fffffffffeefffff6g23/effffeg10/7e6fff7g19/7g11/6g21/7g12/efff7g19/eg35/eg34/7eefffffff",
  "fefeffffffeg44/6feeffffeg18/eg28/efff6g29/7g17/7g170/eg11/eg59/effffffffeg23/7g47/effe",
  "fffff7ffffffffeffeg122/effffff7g10/e7g22/eg192/7g34/77g16/7g258/7g16/7g36/7g28/eg35/ef",
  "ffffeg50/eg23/effffffffeg17/efffff6ffeffffffff7feg42/7ffffffffeg132/7g28/7ff7g14/7ffff",
  "ff7g19/7g11/7fffff7g23/7fff7ffff6g13/eg22/7g18/effffff7g143/7g56/7g26/7ffffffffeg35/7f",
  "f7g14/77f7g32/eff7fffff7ffffffffeg14/effefffff7g17/eg44/7g39/7g87/"]

/-- Packed bitset 70 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask70 : Nat := sunMask% [
  "fffffffffeefffff6g21/dfeffffeg16/5g31/eg21/7g36/eg70/7eeffffffffeg42/7g10/6feeffffeg81",
  "/7g17/7g180/dg37/eg23/effffffffeffffffffefffff6fffffffffdg46/cffeg14/effeg29/7g41/7g41",
  "/7g260/7ff7ffdg11/77g16/7g77/dg263/eg35/cfffffeg50/eg23/eg32/eg11/dfefffcfeg45/eg132/7",
  "g10/dg17/7ff7ffddg10/7ffffff7g65/7ffffeg13/eg22/7g18/effffff7g58/eg35/efffffeg63/dg71/",
  "eg35/7g17/77g34/eg17/eg14/effeffffffffeg14/eg11/7ff7g29/7g20/dg18/7fffffdg11/dg23/dg45",
  "/"]

/-- Packed bitset 71 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask71 : Nat := sunMask% [
  "ffffffffebff22ff3feaabffb3fbffaaefff73ff7ffaaaffffffff232e7f676fffffffff33ffbf2ffe7fff",
  "ffff6a2b3f2aaa7f333bfff7ffffff6ffff66ffffaeafff3aafffa6ffffffbfffa2afffffffff3fefff77g",
  "16/2fag21/72ag10/7f7f377b3ffabaffa7bfbf227ag26/eg12/6febf2ffa3f677f7f7bfbffbabebffffff",
  "f73fbffffffff66fffffffeffe3fag26/73ffff67g11/3fbff62ffff63g11/effff72fag134/efefffffef",
  "ff7g17/efefbf6g17/6fffff6fffff6fefffefefff7ffffffag17/aaffff7ffffffff7ffbff7g20/7eg10/",
  "effffffff7ffffffffaafffffff7ff7bg111/b6fbffff7f3fb7fb3fbeffffb7babfffffffe7fffffe3afff",
  "ffffff73f3fe77fffffffffb7fbbff6ffffe67f7fffffffa6fa3fb67g120/b3f267bffaeaffff7ffbfa66g",
  "10/eaaffffffff272fff676fffffffffa6fabg13/7f3b3f36fa7f3eaag10/7bbffe6g16/e6b7g21/6g18/a",
  "bffefbbffe6f3ffefbbfffff3ffeg112/3ffbffff7fbfbffbbfffffffe3aaff67ef7g26/77fffffffff2ff",
  "bff76fe7fffffff6e6f7fffffff7a2affbag16/eeffffffffbffbg11/eg10/bfffffeg11/aaffbfffffbff",
  "ag10/eeg10/76ffffffff7ffeffffeefefff7fffff6feff67feg21/7g10/66feff66fe7f7fff7f6eg24/7b",
  "3f22fb3fffffffafbaffaafefff7fa7g13/bbbebf677fffffffff22faff23fe3fe2ffbf6fbb3f22baff323",
  "ag10/7bfffffffffbbbffbfbfff337b7ff3fb7fff3fffffffff37ffff7f7g16/7fb7fff3f7ffffffffbbf7",
  "g17/7fff6b7fffbaffffaabfff6afffffag22/6g18/abfff3f3fffffffffbf3fffbffff2fbffff7b3f2a7b",
  "3fbafbfff7feff2ffe7febfafffa7effffffff2b7e3f677fffffffff2ffebfffffff6fff3fffffff63fa3f",
  "32fbg10/7ffff26f3fbfaefff7eeff33ff7f77fe7ffa2g10/baebff76fffffffff33ffff36g10/7eff7f73",
  "ef3f36aeffbeffffff6f3fb77f7g19/a7ff7fffeg10/73f3g13/aeffffaeffbfeeg10/aebf3ff63fff3ffb",
  "fffffffff2fbbfaafafff3fag15/efeg14/67g10/6g12/7g10/22fabfb2fefff2g11/aefffbbbfffb3afff",
  "3f6g39/bag10/7f3ffffa2fff32affffeefff"]

/-- Packed bitset 72 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask72 : Nat := sunMask% [
  "g12/efffffeg26/effffffffeffeffeg17/effeg17/eg29/efffffeg17/eg11/eg47/eg21/efeffffffffe",
  "ffeg26/eg12/efefffffeffeg12/eg31/eg57/eg17/eg178/eg17/eg17/eg12/eg17/eg53/eg17/eg125/e",
  "g17/efffffffeg15/efeg14/eg18/eg17/efeg255/eg43/efffeg11/eg11/eg191/eg11/eg34/eeg23/eg1",
  "6/eg11/eg155/eg14/effeffeg23/effeg17/effeffeg11/effefffffeg137/eg11/eg41/eg38/eg14/eff",
  "effefffffefffffeffffffffeg20/effffffffeg11/effeg117/eg70/eeffffeeffffeg18/eg22/eeg23/e",
  "g53/eg11/eg71/eg17/eg11/effff"]

/-- Packed bitset 73 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask73 : Nat := sunMask% [
  "g128/eefffffafffbg11/baafffffffffbg25/bg22/aag14/bffbbffbbbffffffbfbbg59/bg17/bfbg17/e",
  "fffbfeg27/bg17/bfbfffffffffbg17/bfbg164/efefffeg31/eg16/bg17/aag16/bg35/eg17/aag11/bg1",
  "30/eg16/effffffefeg33/effffeeg247/bbg45/eg18/afffefbbffefffffefbbffffffffeg112/bg74/bf",
  "ffeg12/eg10/aabffbbg16/eeffffffffbffbg22/bfffffeg12/affffffffbg142/bbfaffbbg10/affbbg2",
  "2/bbffbfeg12/afaffaffebffbfffffffbbfffffffbafag21/bbfffffffffbbfffffbfbffffbfffffffffb",
  "g26/bg46/bffffffebg10/eg22/eg18/ebg28/bfffffbbfffffffbg20/bg62/bg123/bg25/eg36/effffee",
  "ffbfeeg17/effffbffbg11/bbfeefefffffeg15/efeg14/eg41/bbfffffbg16/bbbffffbffffbg42/ag17/",
  "aag10/eefff"]

/-- Packed bitset 74 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask74 : Nat := sunMask% [
  "g121/efffffefefffbfag15/abag35/eg34/7fff3f7bbffbfbffbfffbf7b7g43/bfffff7f7fff7f7bg28/6",
  "eg10/ebg28/7fffff6g12/bg10/6bg154/eg11/7g21/bf6g23/6fffff6g36/bbg16/bg35/eg161/eg23/eg",
  "16/ef7g21/eg140/bffff7bffafbfffffffffbg13/baffffffffafbg15/ag43/7bbffe7g16/e7b7g40/ebf",
  "fffbbfffff7ffefbbg129/7fbfbffbbfffffffefffff6fff7g27/7g12/bffffff7fffffff6eff7g31/eeff",
  "ffffffbffbg11/eg16/eg11/afffbfffffbg43/eefefffffffffefeg44/effeff7g139/7bfffffffffbbff",
  "fffffff3b7b7ffbfb7fffbfffffffffbg27/7g39/7fffffbfffffffbg33/7g19/bfffff3g140/bffbfbfbf",
  "ffffffff3fffff7fff7ffbbg10/bbfbg13/bbffffbg11/7g25/7fbfff7g21/bfff7g31/aeffffefffffeg3",
  "6/bfbbg10/eg15/efeg14/7g60/affffbbbffffbffff3f7g39/bag10/7g23/"]

/-- Packed bitset 75 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask75 : Nat := sunMask% [
  "fffffffffbffffff3fffbbfffffbg12/7fffbag10/7fffff7g13/bfffff7g11/3g14/7ffffff7fffff7fff",
  "fffafff7baffff7g11/bag33/7feg34/7fffff7fbfffbfffffbfbfff7g40/7ffbfffffbff7g23/7g19/eff",
  "fffeg27/7g17/7g11/7g258/bffff7g47/eg17/eg125/7ffffff7g10/efffff7bg10/7fffffebg11/bffff",
  "7g17/7fffff7g139/bbfffffffffbg23/bbg10/3g82/eg43/ebffffbbg10/bbg129/7fbg14/7g35/77g12/",
  "bg15/eg35/effffffffbg14/eg32/bfffffbg26/7g17/efefff7fffffefefff7feg21/7g17/7feg142/7bg",
  "22/7b7ff7fb7fffbg10/7ffffff7g16/7ff7g39/7f7fffbbffffbabg10/ag22/7g18/affffff7g143/3g23",
  "/7fffbg11/bffff7g11/7fffff7g38/bg26/7ff7g32/eg37/bg11/bbffefbfffffbg15/eg65/7g18/bffff",
  "7bfffff7g40/eg34/"]

/-- Packed bitset 76 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask76 : Nat := sunMask% [
  "fffffffffeff667effeg11/eeffff77ff7ffefeffffffff767fff667fffffffffe7feffefff7ffffffffef",
  "f7g26/afafffffeg21/abag10/bg24/eg38/377bfffbfbffbbfffffb3bg27/77fffffffffb7ffffbffb7f7",
  "7ff7f3bfbg26/6eg10/aag17/eg16/6eg23/bffffaag142/efbfff6fffffff3fff7fbg17/bfff6g21/bf6f",
  "ffff6g30/27ffffbbffff7fffffabffff3g17/37f7ff6g11/eg150/3fffb7ffffbfffffag12/7fffffebg1",
  "0/e3fffe67g15/efffffe7g139/bbffffbffafbfffffffbfbffbg10/baffffffffaf3g15/ag21/7g22/bbf",
  "ff7afffffefffffffffe7b7g40/ebffffbbfffff7ffafbbg28/bfffffffff7fbfffffbfffffbg33/7fffff",
  "ffbfff7g30/3fffaffaffffffff66feff2abf7g26/77fffffffffbffbg14/6eff7g22/bffafffbfeffffff",
  "efbbffbfbfffffffffeg16/eg11/afffbffffbbffbffbg32/efefffffeff7ffffffefe7ff7ff7g20/6g17/",
  "7feff7g139/3bfffffffffbbg10/b7b7ff3bb7fffbfffffffffb3ffff7f7g15/b7ff3fffffff3bfbbg27/7",
  "fffffbffff6ffbfff7f7fffbg22/67g19/bff7ff3g140/3ffbfbfbg15/7fff7ffbbfffffffffbbbfff77g1",
  "0/b3ffffb7ffff77ffff7g25/7fbf667effbfbfff2fffbfffffff37fe7fffbeffffffff2f3f7f66g10/bff",
  "fffe7fe7fefffbf2effbg25/3bfbbfabfafffafaffffff7fbffafffefeg14/7eg16/bffb3fffff7f2afbg2",
  "2/3afffaffffbbbbff32faff3e3efffffeg14/333fff77g10/bag10/7g23/"]

/-- Packed bitset 77 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask77 : Nat := sunMask% [
  "fffffffffeg27/7fffffffeg16/7g10/7g17/eff7g34/eg21/efeg35/eg40/7g17/7g40/7g11/7ff7g44/e",
  "g17/eg305/7g47/eg150/7g28/7fffffeg18/7g22/7g313/eg148/7g16/6g36/7g28/eg41/eg103/eg11/e",
  "fff7g43/eg142/7g23/7f7ff7ff7g21/7g59/7g10/6g36/7g22/7ff7g200/7g71/7fe7g40/efffffffffeg",
  "37/efffeg17/efeg42/7ffeg48/7g75/"]

/-- Packed bitset 78 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask78 : Nat := sunMask% [
  "fffffffffefffe7eg24/7ffefeg16/7g19/7ffffffffeff7g26/efefffffeg21/efeg35/eg108/7g38/eg1",
  "1/eg17/eg47/eg245/eg59/eg185/eg18/7g198/eg76/7eg15/e7f7g53/7ffeg132/7g16/effffffff7g27",
  "/7g28/eg59/eg77/efffffffefffffffffefeg47/eg168/7fffff7g41/7g39/7g17/7g29/7g25/7g167/7g",
  "75/7ffffe7g25/7g41/7ffffffffeg41/efeg15/efeg36/7fffff7g32/eg11/effffff7g40/eg34/"]

/-- Packed bitset 79 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask79 : Nat := sunMask% [
  "fffffffffeffffffffeg17/77ff7g14/effffe67fffffffffeffeffeg12/eff7g26/efefffffeg23/eg35/",
  "eg38/7g77/7g29/eeg11/eg17/eg47/eg160/7g84/6g23/7g23/6g11/eg185/eg11/effffee7g21/eg176/",
  "effffffffeg39/7g27/7efffffeg10/7f7g53/7ffeg41/7g47/7g42/7fffeg11/76fffffeff7g27/7g27/e",
  "eg28/efffffeffffffeg17/eg16/eg11/eg48/efffffffeg15/7g23/6g19/eg168/7g55/7g31/7g10/efff",
  "fff7f7g26/77g25/7g140/7g22/7fff7g32/7g46/eeg40/efffffeeg16/eg11/eeg41/effffffff7ffffff",
  "ffefeg15/eg26/7feeg25/eg14/77ffffff7eg27/7g46/"]

/-- Packed bitset 80 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask80 : Nat := sunMask% [
  "fffffffffefffeg23/7fffffeg18/7g28/eff7g26/efffffffeg59/eg99/7g11/7g359/eg23/7g35/eg487",
  "/eg53/eg148/7g53/7g28/eg41/eg95/efffffffeg15/7ff7g40/eg168/7ff7g84/7g10/effffff7g29/7g",
  "22/7ff7g167/7g32/7g11/7g30/7g72/efffffffffeg41/effffffff7ffffffffeg44/7ffeg48/7g75/"]

/-- Packed bitset 81 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask81 : Nat := sunMask% [
  "fffffffffeefff7f6ffefffff6g11/7ffeffffefffffffff77eeffe7g10/7ffeg14/eff6fffff6g28/eg23",
  "/eg35/eg34/7eefff7ffffefeffffffefff7e6g26/e7g10/6feeffffefff7ff7g11/eg28/efff6fffffffe",
  "fffffffffeg11/7g17/7g11/7g158/eg11/eg35/eg23/eg17/efffff6g20/7g23/eg11/6ffeg14/effeg29",
  "/6g11/efffffefffff6ffffeg11/e6g16/eeg11/7fffffefffff6g232/eeffffffffe7ffff6ffefff7ffff",
  "7fe6ffeg11/77f6g14/6ffeg23/eg28/eg21/efeg178/7g53/7g28/eg35/efffffeg50/eg23/eg26/efeff",
  "f6ffeffffe7ff7fe6ffefeg15/eg19/efffffffffeff6g129/7g23/7f7ff7ff7g14/7ffffff7g37/7g16/e",
  "efff7f7fff7ffff6ffefff7eeffffeeg21/7g18/efff7ff7g143/7g56/7g42/7feffffffffe7eg15/7ff6g",
  "14/77e6ffeg19/efffffffffeff6fffff7g23/effefffff6ffefffff6ffffffffeg17/eg23/7ff7ffeg36/",
  "7g11/7g75/"]

/-- Packed bitset 82 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask82 : Nat := sunMask% [
  "fffffffffeefffff6ffefffffeg14/eg17/eg17/eg14/effefffff6g28/eg94/7eefff7ffffefeffffffeg",
  "33/7g10/6feeffffeg18/eg32/eg29/7g17/7g170/eg11/eg35/eg23/eg17/efffff6g56/effeg14/effeg",
  "29/6g11/eg11/eg17/6g16/eg12/7g11/6g260/7ff7g14/77f7g14/7g55/eg202/7g53/7g28/eg35/effff",
  "feg50/eg23/eg26/eg19/efffeg47/eg132/7g28/7ff7g14/7ffffff7g55/efffff7ffffffffeffeg10/ee",
  "g40/effffff7g143/7g56/7g53/efeg15/7g17/77g34/eg32/effefffffeffeg14/eg44/7g39/7g87/"]

/-- Packed bitset 83 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask83 : Nat := sunMask% [
  "fffffffffeffffff7g28/eg10/7fffff7g31/7g34/eg23/eg35/eg34/7fffff7g17/7g29/7g10/7g278/eg",
  "11/eg83/6g56/effeg14/effeg357/7g11/7g22/77g16/7g258/7g53/7g28/eg35/efffffeg50/eg50/eff",
  "fff6ffeffffefff7feg41/efffffffffeg132/7g23/7f7ff7ff7g14/7ffffff7g54/eefff7f7fff7ffff6f",
  "fefffffeffffeeg21/7g18/effffff7g143/7g56/7g71/7g17/77g34/eg35/efffffeffffffff7ffffffff",
  "eg44/7g39/7g11/7g75/"]

/-- Packed bitset 84 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask84 : Nat := sunMask% [
  "fffffffffeg15/7g11/7g17/77fffff7g28/eff7g34/eg59/eg40/7g17/7g40/7g11/7g266/eg11/eg104/",
  "7g414/7ffff6ffefff7g22/77f6g70/eg202/7g53/7g28/eg41/eg50/eg52/eg11/efff7ff6g40/eg142/7",
  "g23/7f7ff7g17/7ffffff7g55/efff7fffff7ffff6ffffff7fefffffeg21/7g22/7ff7g200/7g42/7g46/7",
  "7f6g22/efffffffffeff6g38/effffffff6ffffffffeg44/7ffeg36/7g11/7g75/"]

/-- Packed bitset 85 in the quad geo2r04neg y certificate. -/
noncomputable def certificateQuadGeo2R04NegYMask85 : Nat := sunMask% [
  "fffffffffeffffff7ffffffffeg65/eg37/eg100/7g47/7g289/eg11/eg35/eg41/efffff7g77/eg29/7g1",
  "1/eg11/6g17/6g16/eeg11/7fffffeg249/7ffffeffeg11/6g14/77f6g14/effeg52/eg21/eg180/7g53/7",
  "g28/eg41/eg50/eg71/6ffeg47/effeg129/7g25/7ff7g17/7ffffff7g55/efffff7ffffffffeffeg11/eg",
  "47/7g143/7g112/eg33/77g34/eg41/effefffff7ffffffffeg44/7ffeg36/7g87/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R04NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R04NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R04NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R04NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R04NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R04NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R04NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R04NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R04NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R04NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R04NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R04NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R04NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R04NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R04NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R04NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R04NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R04NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R04NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R04NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R04NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R04NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R04NegYMask22
private noncomputable def m23 : Nat := certificateQuadGeo2R04NegYMask23
private noncomputable def m24 : Nat := certificateQuadGeo2R04NegYMask24
private noncomputable def m25 : Nat := certificateQuadGeo2R04NegYMask25
private noncomputable def m26 : Nat := certificateQuadGeo2R04NegYMask26
private noncomputable def m27 : Nat := certificateQuadGeo2R04NegYMask27
private noncomputable def m28 : Nat := certificateQuadGeo2R04NegYMask28
private noncomputable def m29 : Nat := certificateQuadGeo2R04NegYMask29
private noncomputable def m30 : Nat := certificateQuadGeo2R04NegYMask30
private noncomputable def m31 : Nat := certificateQuadGeo2R04NegYMask31
private noncomputable def m32 : Nat := certificateQuadGeo2R04NegYMask32
private noncomputable def m33 : Nat := certificateQuadGeo2R04NegYMask33
private noncomputable def m34 : Nat := certificateQuadGeo2R04NegYMask34
private noncomputable def m35 : Nat := certificateQuadGeo2R04NegYMask35
private noncomputable def m36 : Nat := certificateQuadGeo2R04NegYMask36
private noncomputable def m37 : Nat := certificateQuadGeo2R04NegYMask37
private noncomputable def m38 : Nat := certificateQuadGeo2R04NegYMask38
private noncomputable def m39 : Nat := certificateQuadGeo2R04NegYMask39
private noncomputable def m40 : Nat := certificateQuadGeo2R04NegYMask40
private noncomputable def m41 : Nat := certificateQuadGeo2R04NegYMask41
private noncomputable def m42 : Nat := certificateQuadGeo2R04NegYMask42
private noncomputable def m43 : Nat := certificateQuadGeo2R04NegYMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo2R04NegYMask44
private noncomputable def m44 : Nat := certificateQuadGeo2R04NegYMask45
private noncomputable def m45 : Nat := certificateQuadGeo2R04NegYMask46
private noncomputable def m46 : Nat := certificateQuadGeo2R04NegYMask47
private noncomputable def m47 : Nat := certificateQuadGeo2R04NegYMask48
private noncomputable def m48 : Nat := certificateQuadGeo2R04NegYMask49
private noncomputable def m49 : Nat := certificateQuadGeo2R04NegYMask50
private noncomputable def m50 : Nat := certificateQuadGeo2R04NegYMask51
private noncomputable def m51 : Nat := certificateQuadGeo2R04NegYMask52
private noncomputable def m52 : Nat := certificateQuadGeo2R04NegYMask53
private noncomputable def m53 : Nat := certificateQuadGeo2R04NegYMask54
private noncomputable def m54 : Nat := certificateQuadGeo2R04NegYMask55
private noncomputable def m55 : Nat := certificateQuadGeo2R04NegYMask56
private noncomputable def m56 : Nat := certificateQuadGeo2R04NegYMask57
private noncomputable def m57 : Nat := (sunMask% ["g2592/"])
private noncomputable def m58 : Nat := certificateQuadGeo2R04NegYMask58
private noncomputable def m59 : Nat := certificateQuadGeo2R04NegYMask59
private noncomputable def m60 : Nat := certificateQuadGeo2R04NegYMask60
private noncomputable def m61 : Nat := certificateQuadGeo2R04NegYMask61
private noncomputable def m62 : Nat := certificateQuadGeo2R04NegYMask62
private noncomputable def m63 : Nat := certificateQuadGeo2R04NegYMask63
private noncomputable def m64 : Nat := certificateQuadGeo2R04NegYMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo2R04NegYMask65
private noncomputable def m65 : Nat := certificateQuadGeo2R04NegYMask66
private noncomputable def m66 : Nat := certificateQuadGeo2R04NegYMask67
private noncomputable def m67 : Nat := certificateQuadGeo2R04NegYMask68
private noncomputable def m68 : Nat := certificateQuadGeo2R04NegYMask69
private noncomputable def m69 : Nat := certificateQuadGeo2R04NegYMask70
private noncomputable def m70 : Nat := certificateQuadGeo2R04NegYMask71
private noncomputable def m71 : Nat := certificateQuadGeo2R04NegYMask72
private noncomputable def m72 : Nat := certificateQuadGeo2R04NegYMask73
private noncomputable def m73 : Nat := certificateQuadGeo2R04NegYMask74
private noncomputable def m74 : Nat := certificateQuadGeo2R04NegYMask75
private noncomputable def m75 : Nat := certificateQuadGeo2R04NegYMask76
private noncomputable def m76 : Nat := certificateQuadGeo2R04NegYMask77
private noncomputable def m77 : Nat := certificateQuadGeo2R04NegYMask78
private noncomputable def m78 : Nat := certificateQuadGeo2R04NegYMask79
private noncomputable def m79 : Nat := certificateQuadGeo2R04NegYMask80
private noncomputable def m80 : Nat := certificateQuadGeo2R04NegYMask81
private noncomputable def m81 : Nat := certificateQuadGeo2R04NegYMask82
private noncomputable def m82 : Nat := certificateQuadGeo2R04NegYMask83
private noncomputable def m83 : Nat := certificateQuadGeo2R04NegYMask84
private noncomputable def m84 : Nat := certificateQuadGeo2R04NegYMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [41, 42319, 44133, 6904, 33566, 64973, 78283, 31243, 150462, 91513, 170021, 59438, 178302,
    17410, 167179, 17303, 59327, 167822, 72410, 59333, 16967, 59151, 22604, 7121, 7089, 84402,
    22610, 347, 403, 33605, 29202, 78607, 81379, 137668, 183711, 100756, 7350, 164051, 17472,
    135918, 72749, 34536, 129328, 120823, 91666, 658, 34288, 31799, 238659, 91600, 43441, 44976,
    44915, 28655, 107173, 163932, 31976, 50848, 924, 86474, 112341, 7214, 7229, 38650, 51295,
    31937, 8023, 29551, 29567, 180760, 81418, 100975, 164185, 101948, 38570, 30939, 45005, 78638,
    117568, 38712, 18897, 50875, 81468, 45168, 129257, 141200, 211153, 118283, 43488, 18055,
    170100, 170168, 17727, 45256, 188661, 85667, 24569, 169470, 868, 156568, 183206, 197524,
    169405, 84436, 178385, 201849, 174491, 50542, 114282, 91811, 70988, 118291, 65167, 60307,
    18398, 34327, 34304, 59807, 60068, 96119, 41347, 213254, 121748, 51660, 207103, 203745, 77160,
    127765, 45390, 60975, 193480, 195515, 218374, 182256, 155411, 76961, 102262, 40624, 1862,
    184876, 125174, 64204, 136589, 2776, 209261, 127548, 157279, 113829, 61491, 120947, 38815,
    129598, 194752, 45898, 196927, 23048, 73206, 45440, 52121, 216881, 180952, 167945, 61517,
    38683, 200186, 96165, 45535, 89825, 134719, 33785, 11020, 179207, 35330, 54371, 84726, 138205,
    19318, 226632, 106417, 201751, 125688, 179521, 66483, 120093, 68156, 32597, 81968, 127859,
    99052, 184064, 66503, 32305, 195579, 53036, 126896, 117711, 214774, 23279, 216106, 33743,
    18531, 1984, 156791, 97995, 174008, 195390, 99473, 32461, 2277, 142281, 189584, 1760, 146699,
    19829, 78040, 134676, 175773, 9272, 99257, 70884, 152011, 35035, 51889, 66406, 66832, 207105,
    78053, 232898, 30998, 10976, 174541, 115523, 79736, 134549, 243794, 10040, 11139, 10087,
    175879, 47538, 54425, 96694, 98350, 42269, 3765, 99608, 3806, 52829, 128802, 112521, 170537,
    115590, 42689, 74029, 216293, 158934, 26254, 52299, 85012, 194112, 85043, 61931, 142219,
    173189, 229036, 216308, 66636, 112591, 129801, 67109, 189203, 141849, 103024, 73746, 129837,
    184949, 183253, 159107, 106650, 70357, 52065, 8530, 98012, 46548, 149330, 64446, 80890, 97936,
    176662, 51871, 200935, 225307, 90940, 174029, 9989, 115700, 52708, 41410, 238684, 69219,
    96645, 64241, 70410, 73894, 141304, 113427, 182446, 157334, 190098, 197995, 217106, 64524,
    173106, 70419, 204052, 125824, 47209, 34929, 102632, 53443, 54319, 127003, 24817, 206004,
    142340, 92557, 32759, 96954, 108533, 136871, 224447, 3452, 92907, 82579, 74137, 10781, 53461,
    205579, 82640, 82676, 74403, 12167, 185463, 240967, 227456, 12229, 136951, 236422, 115944,
    228208, 130395, 218719, 198972, 20533, 258330, 85193, 152256, 193819, 260465, 250451, 193129,
    203504, 27092, 238913, 260486, 200293, 188041, 40703, 39345, 130639, 232350, 213441, 259773,
    198669, 122455, 213492, 259906, 252417, 193853, 4551, 165265, 152435, 179310, 231184, 135100,
    197036, 55209, 55242, 243632, 90273, 244556, 137020, 225823, 232378, 230461, 254933, 192779,
    217632, 130859, 165557, 116363, 42829, 13419, 255959, 260500, 202328, 36686, 219619, 4992,
    190833, 83556, 20837, 106110, 246590, 99780, 211366, 236374, 64740, 231443, 251231, 199285,
    221673, 159264, 181459, 203363, 220489, 223931, 201821, 100216, 143428, 171436, 171445,
    145971, 213700, 80203, 216117, 147098, 183601, 106596, 259699, 99834, 113541, 246213, 171509,
    260520, 260530, 30382, 237526, 122941, 156032]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [177612, 94233, 236104, 81305, 260553, 186413, 228534, 216635, 252729, 202560, 148535, 236568,
    243347, 242962, 226761, 226772, 197947, 258787, 248513, 255141, 189313, 171838, 191362,
    214422, 258808, 5994, 248555, 199516, 161545, 229373, 166270, 37490, 132425, 155214, 167591,
    211841, 260574, 233601, 15177, 212685, 243754, 218961, 6290, 57100, 99303, 242582, 227823,
    101485, 6458, 216211, 235155, 156113, 226954, 244426, 196404, 212945, 260580, 117483, 212993,
    186781, 57590, 132981, 144792, 148793, 98081, 252527, 240059, 184025, 88934, 102033, 221915,
    158165, 214012, 140046, 155010, 166581, 210870, 166600, 226142, 205296, 260607, 251558,
    160049, 196620, 210604, 58041, 239820, 214139, 260616, 232685, 191894, 40185, 233810, 245024,
    237496, 241141, 166788, 95486, 145083, 224257, 251699, 248220, 147399, 203359, 84251, 198636,
    160303, 154536, 76817, 235836, 90647, 59080]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [30837, 16857, 6807, 16819, 39793, 23958, 22372, 29356, 95837, 24001, 7136, 59248, 95809, 76853,
    7029, 167200, 24042, 76894, 117535, 70319, 95951, 245, 225590, 168886, 25182, 140240, 78310,
    176245, 105813, 28556, 7047, 63861, 327, 426, 80679, 31228, 136283, 22815, 107932, 7405,
    42001, 7723, 25420, 34478, 167734, 31364, 68434, 59201, 90880, 229775, 59548, 113026, 169966,
    96041, 91645, 164271, 189699, 170039, 17571, 128634, 22820, 183033, 18200, 7799, 1129, 120717,
    156586, 28017, 64316, 247468, 60740, 28068, 18027, 76995, 40542, 170053, 68424, 23180, 7769,
    115175, 175267, 51061, 18110, 44689, 65360, 7740, 59978, 42228, 50949, 50975, 2672, 59995,
    42382, 50882, 28196, 195337, 59933, 29593, 108944, 136109, 189864, 179716, 73820, 201338,
    23402, 129549, 119223, 119196, 108805, 66005, 200869, 68087, 119692, 160022, 174432, 118758,
    97882, 8243, 1394, 187905, 121719, 180777, 43591, 19663, 61365, 51507, 151134, 225148, 154677,
    73337, 8574, 164554, 45929, 127476, 146706, 182387, 40068, 45578, 188572, 9832, 219202, 53629,
    173071, 96543, 159816, 193232, 84959, 98045, 33818, 115422, 92685, 97668, 242791, 2451,
    157350, 61917, 41563, 39959, 74116, 10812, 18857, 246340, 107653, 59350, 61279, 100175, 69011,
    44855, 78894, 22857, 84521, 97534, 120398, 18419, 118463, 117724, 42199, 26413, 78824, 115347,
    192472, 71241, 134650, 164366, 154658, 145540, 136826, 174319, 163741, 106684, 52487, 30976,
    51834, 169502, 173050, 179515, 246327, 212327, 73400, 182307, 52589, 138407, 140489, 174694,
    20132, 164754, 11070, 170678, 30065, 28223, 32569, 47557, 119748, 19335, 92768, 20254, 84998,
    3280, 169519, 108986, 90013, 127630, 82373, 23505, 195538, 96824, 11329, 43968, 40120, 102015,
    82109, 76977, 46319, 170651, 108066, 212937, 77447, 93067, 74180, 175355, 96934, 47695, 47250,
    157507, 237062, 12207, 142436, 12255, 193098, 196996, 106817, 109703, 213389, 214491, 150097,
    255493, 260629, 260640, 83363, 165579, 204346, 103693, 138999, 104335, 242515, 14832, 113288,
    253923, 168593, 5911, 179895, 104534, 112723, 230551, 112749, 177840, 211839, 101890, 257822,
    236472, 43842, 156430, 246234, 220111, 177944, 214069, 87168, 235783, 180510, 126590, 240987,
    252452, 232985, 158300, 235807, 158379, 133960, 238523, 84310]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [70280, 16810, 59118, 22285, 50285, 22236, 22219, 16912, 59311, 225229, 188777, 28439, 44758,
    17115, 167785, 398, 59278, 101952, 31523, 39787, 212793, 42036, 184646, 513, 98754, 201122,
    9676, 149297, 198552, 125329, 187926, 92649, 80068, 177972, 105181]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [70280, 8, 64934, 22219, 67956, 63912, 50285, 6989, 22659, 22236, 70572, 64038, 28439, 25159,
    299, 25043, 178, 513, 59278, 8133, 89883, 65210, 119975, 3139, 165050, 254264]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [70280, 8, 64934, 59118, 22219, 17115, 67956, 164067, 44301, 50285, 70572, 64038, 25159, 59278,
    513, 136563, 66, 25043, 40330, 17980, 184234, 9676, 3065, 200125, 254264, 177342]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [70280, 16810, 64934, 59118, 50285, 16912, 225229, 68792, 167188, 59278, 167785, 188777, 31523,
    17115, 60197, 513, 101952, 147590, 212793, 17083, 17980, 184646, 60149, 98754, 77085, 102292,
    125328, 32471, 92649, 4077, 177342, 65732]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [30837, 8, 16857, 187310, 67956, 120483, 97494, 29356, 95837, 22396, 44195, 17222, 59248, 25043,
    178, 70572, 63861, 70319, 22372, 168886, 22659, 28556, 117535, 24042, 59575, 245, 44441, 6989,
    28523, 34275, 59270, 7405, 223578, 44638, 70345, 7136, 299, 50667, 42001, 64038, 225590,
    193209, 90880, 229775, 31364, 8005, 8382, 22815, 64277, 84521, 25506, 28196, 112939, 327,
    107653, 76995, 7982, 18370, 175267, 118758, 60748, 42228, 7799, 45130, 91832, 44855, 66295,
    108037, 96148, 73347, 40542, 100175, 50949, 96041, 68087, 164271, 193594, 24144, 160022,
    128634, 174432, 65964, 1467, 8481, 119975, 71241, 68468, 73783, 195485, 8574, 102272, 149395,
    43829, 68194, 42535, 109512, 41216, 59978, 108805, 66005, 118267, 50967, 42382, 65846, 178339,
    8648, 120398, 18419, 121719, 89883, 180777, 201122, 61365, 164368, 115465, 81519, 237586,
    134650, 64387, 72492, 154658, 100191, 46539, 45856, 45929, 185018, 174501, 134385, 136784,
    73569, 20132, 109248, 11834, 115422, 210106, 32569, 19335, 84998, 2451, 168068, 71545, 71555,
    35542, 3871, 119914, 157350, 225288, 99650, 10353, 134845, 61256, 170651, 108066, 18857,
    93453, 237062, 126936, 12207, 253179, 207032, 182510, 136962, 193098, 260668, 260685, 260703,
    196996, 188339, 209944, 224332, 180568, 157706, 4744, 83363, 223701, 204346, 195909, 254413,
    14747, 144287, 75527, 104534, 166215, 177840, 41691, 229006, 153699, 101890, 257822, 37529,
    236472, 6322, 114073, 240024, 172017, 157070, 111649, 97262, 258447, 49334]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [64934, 6807, 40754, 16817, 25182, 22219, 24001, 44301, 426, 102075, 221318, 7723, 64316,
    189864, 39825, 6926, 17249, 91645, 137830, 63912, 169966, 105813, 31350, 8060, 180876, 29570,
    44359, 170053, 60258, 17868, 108853, 18564, 136826, 174319, 163741, 106684, 52487, 188572,
    219202, 174694, 159816, 28223, 90978, 150002, 152066, 188865, 47250, 110056, 62934, 101784,
    257599, 37630, 43842, 191458]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [6807, 16817, 22260, 102075, 95950, 98, 189638, 28398, 17249, 22584, 17626, 193221, 22337,
    172726, 383, 6926, 28454, 221318, 167187, 28035, 113631, 63912, 31350, 168817, 137830, 225601,
    201254, 72982, 26518, 189864, 184910, 185345, 1789, 60258, 112369, 77121, 72896, 102129,
    28017, 17868, 10847, 180876, 18564, 19715, 106684, 52613, 28223, 150002, 152066, 53063,
    248982, 29010, 229484, 54695, 190384, 257707, 220923, 217736, 62934, 101784, 173362, 75671,
    257597, 224969, 37630, 218543, 97280]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [64934, 63776, 40754, 16817, 6926, 426, 28454, 172726, 221318, 189640, 32025, 66, 167187,
    201254, 189837, 17868, 72982, 95950, 69011, 31350, 102129, 28017, 64237, 184910, 19715,
    185345, 39981, 47695, 1789, 72896, 129496, 164366, 155328, 26018, 188572, 28219, 157321,
    150002, 152066, 20286, 3953, 248982, 10411, 88162, 220923, 217736, 127067, 111192, 216568,
    62934, 101784, 139555, 231116, 129161]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [64934, 63776, 40754, 16817, 22219, 24001, 426, 102075, 68792, 7723, 32025, 66, 169966, 189837,
    64316, 184910, 44370, 105813, 170053, 102129, 28017, 8060, 39981, 60258, 18110, 44689, 59933,
    117674, 129496, 164366, 145540, 174319, 155328, 73337, 26018, 163741, 106684, 188572, 174694,
    159816, 28223, 3953, 190119, 217049, 47695, 47250, 220923, 216568, 257202, 250121, 43842]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [30837, 8, 21, 187310, 63776, 67956, 25043, 40754, 66, 44195, 17222, 28454, 29356, 22396, 22372,
    22815, 59270, 70319, 90897, 303, 120738, 44441, 193209, 65351, 42001, 25185, 28017, 426,
    194024, 189837, 17674, 64038, 22963, 102129, 32025, 70961, 76995, 65846, 91832, 65964, 140248,
    28068, 25506, 65101, 28196, 96041, 164213, 117674, 121719, 72492, 155328, 19725, 102272,
    41107, 18200, 59978, 68087, 193594, 69011, 50575, 60009, 174446, 8648, 18419, 244159, 66670,
    118459, 248253, 193079, 115465, 202000, 237586, 164366, 214787, 64420, 184910, 61023, 73820,
    96148, 106684, 47096, 168068, 92478, 71555, 119914, 114581, 3953, 43829, 53131, 134845, 39981,
    47695, 47250, 237062, 71356, 183033, 7769, 17980, 184577, 72434, 45130, 25461, 50999, 43591,
    129496, 164368, 102689, 53526, 100768, 92075, 174319, 46539, 45929, 11834, 193232, 79658,
    46849, 115403, 212415, 210106, 28219, 28237, 118526, 98356, 52841, 46287, 35064, 35542, 3871,
    9506, 35860, 190119, 187875, 109512, 217051, 74167, 93443, 102648, 20478, 32377, 142074, 4367,
    254673, 12631, 200305, 130680, 194836, 177122, 260706, 257098, 235921, 27124, 257052, 163009,
    224332, 180560, 4744, 260724, 83143, 150125, 220923, 204346, 219560, 260737, 152797, 127067,
    228630, 166215, 112751, 41691, 191378, 222287, 153699, 101890, 148758, 217955, 260755, 250121,
    104841, 128329, 239478, 260774, 253951, 247215, 49334, 257224]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [16857, 97494, 168886, 105813, 70572, 169966, 167798, 95837, 34275, 117535, 59248, 24042, 68792,
    33635, 225590, 107932, 18110, 136259, 7723, 194038, 24001, 107653, 59350, 170053, 44689,
    108944, 28556, 40542, 136275, 100836, 154630, 73521, 163741, 60748, 41216, 22820, 119196,
    42228, 50949, 42382, 1129, 34141, 59933, 136563, 119371, 8481, 42550, 151134, 179973, 154658,
    183042, 108037, 73347, 32569, 19335, 242791, 84998, 23505, 195538, 176887, 147700, 173123,
    3518, 10788, 119940, 157706, 247093, 243339, 138999, 112723, 257822, 37529]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [16857, 97494, 23976, 120483, 39793, 70572, 95837, 178, 34275, 24042, 28552, 8382, 107653,
    112939, 60748, 41002, 31350, 18370, 31364, 66295, 154658, 73347, 125865, 7730, 22820, 119196,
    42228, 100175, 42382, 66132, 72896, 136571, 2797, 71241, 91917, 157321, 107800, 43968, 195555,
    20286, 10353, 74180, 126936, 192759, 142836, 218766, 13348, 260793, 195909, 231116, 107505,
    27560, 37529, 236472, 6322, 49362]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [23976, 97494, 120483, 39793, 25183, 70572, 68078, 219, 167798, 44298, 28552, 60060, 70914, 637,
    245560, 18289, 44428, 68792, 38892, 34483, 235463, 18110, 24001, 34005, 33635, 59401, 41003,
    193578, 43516, 107652, 59350, 7730, 66132, 60753, 120573, 194038, 8186, 829, 136571, 100836,
    73347, 163741, 147700, 170053, 91714, 113173, 18370, 72904, 29934, 237465, 115347, 78420,
    47289, 41299, 69585, 23519, 234671, 10245, 107800, 141994, 52977, 3518, 10812, 55084, 169348,
    190830, 145889, 27560, 153692, 240673]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [70280, 59118, 68078, 39793, 637, 39865, 245560, 235463, 212791, 34483, 43516, 44428, 60062,
    38892, 7740, 170053, 42382, 41003, 136259, 91714, 113175, 40940, 187905, 42550, 115347, 9676,
    78420, 41299, 2451, 69585, 10245, 54335, 142604, 125938, 55084, 169348, 244621, 138999]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [70280, 21, 33528, 16857, 6851, 59118, 39793, 95809, 76894, 22396, 70319, 7136, 66, 105813,
    28556, 299, 140240, 212791, 101924, 167854, 179136, 159744, 84383, 86014, 164067, 239197,
    59201, 72668, 25420, 68434, 28017, 98754, 426, 721, 68792, 25185, 33635, 184234, 31523, 70961,
    174430, 187767, 59350, 120717, 97882, 8243, 24001, 50949, 40330, 17980, 65846, 107197, 17902,
    63970, 7740, 18200, 8268, 8434, 68424, 193594, 38884, 120878, 25737, 68630, 87714, 96179,
    169966, 28068, 119196, 61279, 18027, 40542, 40452, 7769, 42382, 64125, 136259, 96410, 119692,
    45267, 42550, 127784, 179973, 201338, 38834, 85709, 47323, 40068, 125328, 32471, 129539,
    170678, 66906, 47559, 92753, 114581, 99650, 114597, 76977, 39959, 53394, 62065, 10812, 77470,
    93443, 115802, 76995, 60205, 38592, 100171, 170053, 17571, 59995, 44955, 1129, 60009, 17744,
    120398, 187905, 180777, 42199, 19622, 193079, 119959, 125442, 164368, 115347, 38664, 164300,
    151134, 9676, 102689, 207391, 61443, 129883, 184963, 194480, 79763, 222655, 248386, 137871,
    84489, 136317, 156623, 246327, 193232, 11093, 2339, 84959, 213170, 3139, 198904, 33818, 46222,
    136887, 68868, 114565, 214821, 118526, 109123, 20213, 168052, 41299, 2451, 109336, 130302,
    113655, 213280, 53939, 101826, 147700, 26817, 158569, 71282, 35862, 3953, 3518, 87953, 175896,
    53115, 71298, 46315, 40812, 39981, 10788, 93067, 96934, 47695, 211336, 47250, 32377, 109184,
    119940, 109677, 74718, 214491, 260640, 36606, 220923, 13394, 177342, 138999, 258986, 21194,
    216452, 135645, 220821, 146215, 83774, 144945, 87168, 197685, 253809, 235783, 95333, 180510,
    124362, 230294, 27831, 252964, 169878, 126702, 255328, 223543, 16798, 84310, 230659]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [16810, 23958, 30837, 50285, 39787, 59373, 16912, 189699, 17083, 198202, 17115, 167188, 225590,
    22815, 24042, 183033, 188777, 40259, 29595, 127577, 59248, 78308, 225229, 42234, 108805,
    23180, 91645, 115175, 121719, 164399, 8523, 70783, 74264, 11946, 102015, 74116, 4077, 185072,
    165579, 243339, 85481, 97430, 97452]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [30837, 22372, 28384, 59270, 41107, 78310, 168886, 167734, 184265, 189699, 34478, 225590, 327,
    22815, 128634, 170039, 247468, 29595, 24042, 60740, 60180, 174446, 11834, 42535, 59248, 22820,
    59978, 96041, 23180, 7799, 91645, 87665, 164213, 188777, 33677, 244159, 121719, 51507, 19195,
    92274, 173050, 9300, 96468, 92211, 3065, 102846, 242791, 47111, 102015, 254264, 12532, 165579,
    204346, 243339, 238570, 203400, 33386, 166692, 203779, 105473, 230647]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [167109, 22372, 28384, 173675, 34005, 468, 28454, 42001, 38498, 68050, 17083, 34478, 51162,
    67956, 44428, 184265, 64299, 28056, 19195, 22401, 95872, 183033, 25461, 188777, 170039,
    136756, 87826, 225229, 28931, 60753, 113175, 61291, 164213, 59684, 223581, 244159, 81727,
    8523, 115209, 77075, 127577, 173050, 40687, 114501, 3065, 79658, 52231, 246362, 30065, 53361,
    141115, 231353, 257493, 246896, 97452, 134032]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [167109, 6824, 23958, 97476, 28384, 34005, 468, 59373, 25289, 22798, 42001, 184265, 173675,
    44428, 167188, 17083, 67956, 38498, 17208, 72927, 124868, 78308, 95872, 76922, 7539, 188777,
    40259, 64299, 70783, 24042, 95967, 28931, 988, 7473, 81496, 81727, 51539, 77075, 146706,
    136756, 3065, 246362, 102015, 85763, 254835, 246896, 76728, 97430]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [30837, 8, 187310, 67956, 23976, 120483, 6904, 95837, 97494, 70572, 28454, 63876, 44195, 17222,
    22584, 65806, 78206, 59151, 167187, 347, 189640, 63861, 95950, 59333, 25185, 193209, 72668,
    31913, 17338, 17028, 42035, 25159, 28398, 172726, 64038, 31364, 70961, 183000, 90897, 159078,
    134176, 151798, 28523, 201254, 102129, 194024, 65076, 24251, 18370, 60009, 65050, 167285,
    18289, 72982, 8399, 188315, 8205, 70978, 28017, 22980, 64321, 184625, 169405, 156435, 7799,
    64277, 18322, 1275, 174446, 50955, 1779, 100146, 50848, 91832, 43488, 76995, 31350, 7219,
    18053, 89682, 77121, 18065, 184910, 100175, 174491, 8648, 180777, 193079, 164368, 175058,
    99473, 34667, 60975, 115262, 45929, 73347, 102272, 60180, 25907, 84449, 65964, 248253, 9033,
    120908, 184936, 136571, 9694, 102684, 127786, 99410, 92086, 173736, 125304, 98002, 45856,
    142281, 91917, 41216, 59978, 43591, 29934, 108869, 202000, 66293, 112367, 19715, 50999, 61339,
    119971, 127741, 86307, 237586, 198343, 150515, 200902, 19168, 79640, 174501, 81779, 52203,
    29248, 167971, 106751, 30998, 78947, 138430, 20132, 164798, 93275, 34854, 99628, 82373, 39050,
    53913, 121492, 128966, 3871, 9506, 231875, 66503, 107800, 195555, 114597, 35840, 71609, 3986,
    185188, 187875, 26869, 185212, 187402, 30207, 112556, 254779, 115766, 35147, 84752, 260808,
    28606, 90151, 69241, 26958, 125824, 53361, 68194, 109512, 3648, 46108, 200935, 93163, 93174,
    222161, 47337, 66858, 33793, 26149, 92620, 138461, 109248, 9443, 147925, 78997, 80973, 102787,
    26715, 211194, 64241, 228164, 157321, 106417, 47036, 96694, 81933, 96709, 73946, 52829, 81968,
    119912, 172971, 184064, 167393, 173116, 11393, 248982, 30169, 53104, 102926, 226622, 128998,
    11562, 35583, 203742, 18767, 10612, 106813, 66602, 145709, 93038, 239717, 4017, 108066, 74167,
    125865, 237062, 115802, 142074, 93143, 74407, 247063, 240969, 91388, 119407, 115975, 207467,
    206366, 190384, 4367, 221491, 190484, 55084, 194836, 85272, 169348, 114678, 260706, 199089,
    194852, 119452, 192759, 169597, 260828, 177186, 20606, 258211, 181259, 250300, 224334, 180568,
    4744, 116295, 195843, 118039, 218766, 224201, 148230, 141461, 245799, 36429, 244179, 83218,
    55554, 246197, 258937, 238738, 103605, 165557, 220923, 127052, 246499, 87527, 180312, 204346,
    260737, 171285, 202328, 232412, 217736, 106892, 5000, 157835, 128678, 177685, 62934, 139555,
    149610, 232547, 231116, 258236, 202594, 111352, 148584, 253757, 177806, 212985, 260844,
    248355, 37483, 49080, 221772, 144357, 211803, 214344, 220714, 258147, 37529, 212685, 214715,
    181735, 107000, 94688, 229381, 186507, 169920, 244733, 240024, 221830, 113570, 176371, 123893,
    126399, 107643, 181834, 259223, 139631, 260855, 128713, 240039, 202687, 154955, 33144, 144692,
    111649, 70155, 221289, 43327, 15534, 260874, 186799, 97288, 257224, 169372]
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -2, -1) (1, 0, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [41, 16859, 120, 22260, 22396, 44133, 30853, 25047, 22337, 29356, 22372, 16817, 6926, 59438,
    170021, 29202, 22659, 28556, 22610, 28484, 59215, 299, 17249, 90686, 42001, 59270, 221318,
    225601, 189681, 235523, 24042, 70345, 17674, 8382, 100975, 112939, 59575, 51469, 167311,
    44441, 81321, 84402, 180760, 17626, 168817, 22856, 169470, 120326, 327, 113631, 118267, 68087,
    164271, 45130, 154658, 2981, 64446, 41107, 129328, 112383, 72904, 108853, 73263, 72492, 26518,
    195485, 96148, 138566, 30976, 190166, 66864, 170500, 149395, 138262, 81272, 7730, 22820,
    17727, 30939, 50967, 68424, 43473, 17980, 193594, 65846, 45256, 178339, 121719, 201122,
    213254, 125445, 69420, 102339, 71241, 29161, 73476, 92075, 46548, 1760, 84715, 30037, 9938,
    73412, 11834, 210110, 130016, 47538, 168068, 42697, 158934, 150002, 152066, 3397, 155893,
    168732, 20289, 2494, 53063, 10353, 88162, 134845, 54319, 66636, 74147, 206012, 232138, 198972,
    196996, 171089, 128049, 114691, 147073, 157706, 230461, 190652, 195909, 111192, 48778, 230529,
    14747, 119642, 177770, 72187, 199516, 257597, 173839, 218961, 217275, 98888, 170000, 97262,
    97268, 49362]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [91513, 59256, 168886, 70319, 150462, 17410, 193221, 98, 31243, 33605, 63912, 225590, 72410,
    7121, 107653, 81468, 120551, 18350, 24144, 78638, 129257, 68468, 195390, 2277, 92176, 174541,
    43829, 118291, 66005, 1040, 7982, 34538, 136264, 1122, 112341, 175267, 7405, 229775, 52065,
    18564, 8530, 119221, 46763, 207105, 52613, 185147, 115747, 53443, 170651, 29010, 121701,
    218719, 260703, 88685, 257822, 6458, 230187, 49334]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [6879, 77889, 97477, 59256, 150462, 63912, 17463, 193221, 168886, 68379, 17410, 120551, 167861,
    26505, 7982, 170066, 78636, 92176, 66005, 34538, 120796, 136264, 24144, 50732, 1122, 129257,
    229775, 18161, 114470, 46763, 176861, 33785, 10962, 52613, 66938, 196988, 156803, 29010,
    121701, 169610, 88685, 257822, 57219, 181760, 230187]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [21, 97477, 91513, 66, 17463, 28420, 219, 31243, 68379, 18161, 107652, 120551, 81468, 43516,
    118283, 34538, 66132, 136264, 78638, 28655, 8746, 210896, 52065, 92176, 170645, 29010, 11797,
    171117, 169610, 165594, 228108, 235126, 230187]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [21, 91513, 168886, 150462, 66, 33605, 155724, 31243, 225590, 107653, 24144, 17410, 426, 7982,
    34536, 81468, 195390, 43829, 59248, 66005, 184577, 42382, 50875, 112341, 78638, 129257, 29567,
    164366, 210896, 52065, 10087, 53443, 170651, 39981, 47695, 121701, 169610, 230187, 49334]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [41, 6807, 22260, 25043, 30853, 22337, 28420, 97477, 16817, 33550, 7025, 22372, 59438, 221318,
    22739, 28552, 68379, 44441, 50458, 299, 59270, 17463, 59215, 67981, 17249, 17090, 180722,
    107173, 22659, 59575, 167861, 108817, 383, 7088, 162774, 112939, 24042, 80692, 8382, 167311,
    120326, 327, 78218, 113631, 22856, 8273, 18161, 81321, 1008, 178339, 136059, 195475, 95975,
    184577, 164271, 17626, 129257, 72399, 248577, 168961, 210896, 72492, 154658, 7740, 41336,
    51100, 79720, 50542, 1122, 112383, 129364, 60019, 188736, 108853, 18427, 213254, 125445,
    151135, 71241, 8746, 2981, 26518, 1760, 30976, 47055, 168069, 113495, 54257, 77429, 50967,
    43473, 45256, 170066, 114282, 168817, 59807, 8474, 201122, 184872, 170247, 204026, 81519,
    102339, 162302, 73476, 19153, 46548, 92176, 114470, 134702, 140463, 225307, 176861, 20019,
    10962, 149395, 87850, 165010, 87864, 138181, 210110, 202016, 26192, 66938, 175317, 150002,
    152066, 92878, 115437, 43968, 61786, 168732, 61826, 69340, 163786, 88162, 134845, 10658,
    211297, 190225, 170645, 32734, 29010, 216336, 74147, 26987, 47247, 11797, 205598, 260883,
    217551, 205833, 219356, 177059, 168738, 4623, 171089, 171117, 231377, 36230, 169610, 165594,
    13449, 179601, 136199, 48776, 230529, 14739, 246666, 183942, 132199, 132361, 173837, 235119,
    257908, 200497, 49141, 218961, 228108, 98888, 6362, 230187, 246188]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [16859, 6879, 59256, 178302, 6926, 42001, 118305, 193221, 77889, 29202, 235523, 63912, 17410,
    167822, 59406, 225601, 28484, 170021, 66005, 118267, 7982, 78636, 90686, 138566, 33785,
    182400, 84402, 17727, 68087, 24144, 70345, 95931, 26505, 84715, 52613, 11019, 183802, 164618,
    196988, 138262, 81272, 35205, 121701, 190652, 181760]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [21, 16859, 63912, 59416, 118305, 78187, 193221, 59256, 17410, 17142, 59406, 203013, 77889,
    28484, 6926, 7982, 51336, 23180, 68468, 32445, 183802, 196988, 138262, 53349, 81274, 90171,
    157392, 36338, 260899, 161643, 257338]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [21, 39793, 202, 219, 66, 17142, 78187, 17410, 22460, 59406, 60214, 162917, 203013, 77889,
    33749, 60331, 72999, 44298, 59416, 183733, 188759, 93260, 51336, 17727, 24316, 95996, 23180,
    196904, 43516, 175339, 196964, 43838, 53349, 81272, 90171, 181150, 260899, 257338]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [21, 16859, 42001, 219, 66, 17142, 78187, 6926, 60214, 203013, 60331, 28484, 77889, 90686,
    193445, 81272, 84402, 51336, 17727, 68087, 125110, 43516, 92075, 42686, 53349, 157392, 190652,
    94605]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [21, 6807, 39793, 25043, 22260, 97477, 22337, 28420, 30853, 33550, 66, 219, 7025, 225222, 22532,
    44298, 299, 318, 68078, 25366, 59215, 67981, 22659, 28552, 162917, 180722, 31437, 68379,
    17090, 247332, 78187, 60331, 141776, 22551, 115151, 8382, 22460, 17142, 99323, 183733, 112939,
    17626, 175792, 167311, 78218, 51336, 60214, 124919, 29683, 120326, 327, 65167, 95975, 17727,
    184577, 17588, 8273, 169470, 213156, 2981, 140240, 127422, 113623, 17980, 1122, 45260, 129364,
    84814, 60019, 18398, 125006, 43516, 68460, 121738, 8746, 210896, 19151, 114470, 102879,
    125734, 90119, 121039, 81272, 113495, 173223, 77429, 41107, 79720, 18041, 112383, 7247,
    178339, 7258, 84626, 17744, 248577, 8463, 225672, 204026, 157220, 102339, 170417, 84542,
    162302, 73476, 52065, 9200, 92176, 87856, 174036, 215859, 66938, 185385, 109336, 152066,
    92878, 196964, 115437, 18671, 69340, 43838, 88162, 11994, 180840, 121068, 53349, 10658, 54271,
    170645, 32734, 195599, 26987, 47247, 32377, 125408, 122251, 71717, 219356, 207552, 162793,
    4623, 218741, 181243, 169610, 126104, 13159, 223694, 20726, 171226, 20808, 237684, 241316,
    173837, 15129, 94605, 257910, 63135, 228108, 6362, 166409, 191614, 246188, 211119]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [41, 221318, 91513, 22372, 108817, 22815, 383, 162774, 28006, 31243, 59270, 168961, 59438,
    22739, 41336, 22856, 81321, 84402, 7730, 51100, 1008, 91666, 141200, 59807, 184679, 8474,
    125445, 214787, 53526, 92075, 1760, 30976, 138181, 160466, 163786, 134845, 190225, 11797,
    177059, 171089, 42815, 235119, 98888, 191657, 144778]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [221318, 59416, 108817, 383, 162774, 202, 128791, 22856, 207341, 72943, 168961, 22739, 41336,
    95986, 33749, 59807, 72399, 18161, 195337, 125445, 93260, 7730, 61279, 51100, 1008, 1082,
    7194, 41241, 91666, 8474, 184876, 170247, 151135, 180548, 214787, 45794, 1760, 30976, 26192,
    175339, 43968, 160466, 70440, 113945, 134845, 90171, 190225, 108181, 11797, 91363, 177059,
    4675, 171089, 260899, 189357, 123647, 235119, 202634]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [63767, 187327, 91513, 149847, 50342, 29374, 22815, 59416, 162774, 28006, 24107, 72399, 72678,
    18110, 72943, 202, 97831, 95986, 33749, 128791, 168961, 118783, 170247, 93260, 108181, 24316,
    1082, 207341, 184679, 8474, 53526, 106055, 175339, 214442, 66569, 160466, 64524, 256247,
    113945, 190224, 213427, 181148, 249424, 4675, 150147, 20827, 123647, 161644]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [63767, 187327, 22372, 221318, 91513, 63776, 202, 22815, 24107, 72399, 28006, 44428, 72678,
    18110, 109045, 7730, 173968, 92075, 108181, 24316, 141200, 22856, 184679, 8474, 214787, 53526,
    46464, 1760, 41478, 47148, 160466, 64524, 70440, 113945, 206890, 121100, 190225, 171089,
    123647, 161644, 226916]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [21, 39793, 25043, 44133, 22396, 22372, 63776, 59438, 66, 219, 91513, 225222, 16930, 31243, 299,
    42001, 25366, 59215, 22815, 22610, 28552, 180726, 107652, 141776, 28655, 196904, 189837, 426,
    65846, 86474, 193445, 124835, 129328, 41002, 193578, 169470, 180760, 68087, 45005, 66132,
    43516, 32025, 214787, 84402, 210896, 192350, 1760, 7730, 64067, 17727, 60214, 81468, 72896,
    121719, 109041, 170261, 2797, 114470, 41107, 43441, 96041, 17980, 91666, 213254, 192273,
    237465, 136589, 73472, 164366, 72492, 92075, 52065, 180935, 170462, 3953, 93304, 88162, 70440,
    23565, 190225, 183033, 164185, 184577, 113173, 25461, 34327, 25506, 18427, 8658, 66670,
    201122, 53526, 46539, 96148, 11834, 115403, 243794, 210106, 3237, 226632, 98350, 41478, 98356,
    3806, 68156, 168068, 10245, 32313, 155893, 52977, 229036, 53131, 26887, 134820, 81272, 134845,
    77429, 39981, 66636, 47695, 9596, 32377, 71356, 129801, 67109, 128001, 259773, 177122, 162793,
    135072, 209921, 171089, 169610, 150125, 229623, 199178, 69849, 210272, 127067, 258986, 107505,
    177785, 178897, 201230, 15129, 171934, 257910, 68518, 108474, 230187, 166409, 225244, 215460,
    226916]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [41, 22337, 29356, 221318, 150462, 59219, 22659, 43406, 383, 59270, 22856, 128623, 170021,
    17674, 81321, 29202, 60748, 42382, 8382, 327, 112341, 41347, 29567, 81725, 71241, 42697,
    101948, 30939, 164271, 34536, 50875, 112383, 7214, 78638, 128634, 129257, 18398, 112939,
    167311, 248577, 117674, 34602, 40624, 118459, 121748, 243709, 35324, 195390, 30976, 134549,
    10087, 201751, 3257, 147949, 120093, 152066, 26254, 3452, 115437, 43968, 194112, 10353, 43829,
    42535, 24817, 206012, 71717, 209647, 255467, 207636, 230461, 130859, 90424, 100241, 6322,
    258313, 191657, 49334, 97268, 49362]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [41, 22337, 97477, 30853, 28420, 22260, 221318, 31412, 59270, 68379, 318, 383, 108817, 44298,
    60331, 22659, 170021, 22856, 29202, 78187, 28006, 67981, 327, 81321, 68078, 118283, 136264,
    17626, 60019, 18398, 188759, 8273, 112939, 127650, 113495, 51336, 164271, 84814, 8382, 167311,
    248577, 34602, 204026, 162302, 8746, 121007, 46512, 92176, 30976, 87864, 138181, 201751,
    42697, 152066, 92878, 115437, 10353, 54257, 71717, 168738, 4623, 231377, 237684, 183942,
    94605, 6362, 191657]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [22337, 97477, 63767, 30853, 28420, 31412, 25183, 59401, 318, 68379, 247332, 44298, 162917,
    22659, 17538, 22551, 29683, 128623, 67981, 44428, 327, 68078, 60331, 22856, 72678, 124919,
    183733, 18110, 8273, 8382, 243709, 2981, 7214, 84814, 41347, 78187, 44707, 45777, 46512,
    121039, 102606, 113495, 140248, 113623, 7258, 60019, 18398, 125006, 167311, 8463, 118459,
    170417, 213156, 162302, 119987, 46464, 30976, 47148, 41496, 42689, 152066, 54037, 180840,
    206890, 121100, 86020, 91321, 108187, 173223, 26987, 82132, 71717, 27168, 251910, 255872,
    13135, 130906, 123647, 94605, 100241, 6362, 132970]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [63767, 17104, 24001, 25183, 44298, 44428, 59401, 60060, 59270, 60753, 45168, 30939, 18110,
    170021, 22856, 78187, 245560, 175792, 8382, 68078, 60748, 118283, 69011, 7214, 126801, 235463,
    128623, 65101, 44707, 8186, 243709, 140248, 18897, 112341, 41347, 120573, 124919, 125006,
    17674, 28196, 118459, 121756, 51689, 234671, 42689, 121031, 101948, 34536, 50875, 112383,
    91714, 78638, 81496, 18398, 51196, 29567, 162302, 71101, 81725, 195390, 106684, 120093, 26831,
    3452, 197588, 53162, 112412, 113944, 206890, 102606, 86020, 24817, 206012, 252417, 168738,
    207636, 27168, 225823, 142836, 254933, 130859, 255872, 13135, 67291, 145889, 248513, 226004,
    123647, 191378, 260774]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [30837, 63767, 39793, 187310, 63746, 197486, 33550, 25043, 63776, 28420, 44160, 163983, 43406,
    63876, 17104, 22690, 89671, 16967, 91513, 438, 44233, 22815, 68078, 44298, 31243, 25083,
    225222, 44428, 72410, 44370, 59401, 24107, 33605, 68379, 28552, 140248, 41107, 31929, 124919,
    137728, 72678, 17552, 198729, 87647, 127346, 64081, 134176, 50776, 182941, 70912, 34039,
    162917, 78187, 59978, 120839, 100171, 18289, 60060, 17588, 7258, 84626, 235463, 183733, 84521,
    7904, 125006, 43516, 59289, 29622, 193578, 18110, 184679, 40458, 45107, 31350, 17744, 193428,
    193445, 170185, 50848, 182981, 169470, 38884, 87413, 60753, 91832, 175846, 38900, 60019,
    164166, 41075, 8064, 180760, 17727, 188661, 18398, 72904, 125010, 173968, 167256, 7175, 70745,
    44975, 108783, 25461, 45260, 77121, 200902, 8648, 210896, 213217, 176829, 150515, 173736,
    66363, 46539, 45440, 8463, 9033, 201122, 60786, 184876, 155443, 127741, 127765, 119987,
    137995, 149325, 53526, 52065, 32461, 19703, 19732, 108037, 170448, 52176, 137869, 129484,
    51581, 80884, 84873, 32157, 102262, 84572, 223885, 221337, 136571, 192273, 157220, 192467,
    190019, 102684, 8746, 175058, 141929, 127205, 115248, 142281, 160345, 66380, 19215, 164483,
    46645, 189271, 180493, 35035, 96509, 174501, 121442, 99610, 190271, 41496, 192434, 190098,
    96822, 147964, 52977, 38921, 109045, 86362, 31554, 78356, 180116, 8503, 64381, 24419, 235506,
    170399, 140463, 81779, 82182, 74215, 82213, 79736, 77347, 35746, 152019, 11129, 109271, 10042,
    66888, 129667, 154757, 96645, 157321, 253389, 53786, 41478, 113427, 175304, 9476, 163417,
    44037, 64524, 35854, 35860, 248982, 34911, 106010, 204052, 71324, 121039, 86780, 18797,
    203201, 113495, 82579, 10781, 102648, 32377, 2764, 227431, 134338, 151734, 159802, 78053,
    86643, 138578, 66878, 65494, 26697, 187939, 147775, 68868, 210106, 174036, 202018, 2396,
    134765, 96717, 52829, 47148, 119912, 216289, 172971, 90046, 216308, 197588, 92989, 11994,
    187402, 125817, 64544, 210809, 18765, 87471, 236661, 206890, 121619, 66602, 71652, 134820,
    239717, 108187, 130132, 108076, 79078, 77440, 62108, 47247, 79844, 122251, 67109, 96958,
    12145, 229823, 82694, 248606, 91388, 257029, 103174, 142462, 259164, 207467, 260660, 178507,
    241980, 181069, 85229, 90229, 169348, 202195, 4528, 159858, 221520, 163454, 223655, 228881,
    155979, 230723, 162793, 88554, 231184, 55209, 260828, 36230, 27168, 90340, 156373, 55440,
    251659, 259489, 126125, 201597, 64682, 55554, 257108, 74885, 145873, 260926, 255957, 171285,
    232404, 246515, 219586, 180338, 127067, 156046, 150644, 131912, 62864, 64831, 56746, 154872,
    62953, 177734, 70006, 151408, 56794, 216660, 144304, 217944, 256953, 230838, 5897, 148584,
    260941, 111363, 248455, 173352, 101412, 80587, 186492, 106235, 260946, 112777, 49026, 233577,
    123647, 232579, 97147, 166301, 146102, 213838, 191378, 171934, 104652, 104680, 237944, 217216,
    260968, 248925, 15226, 112797, 171999, 94692, 100087, 260983, 227823, 161644, 107643, 181834,
    259223, 153893, 184006, 184385, 132829, 216688, 155602, 246838, 57519, 216734, 212993, 175433,
    211115, 246858, 132970, 113016, 191718, 245487, 65732, 76070, 133008, 67683, 147219, 191775,
    15719, 213961, 232628, 245860, 140046, 133238, 85958, 181941, 83706, 215489, 135658, 221260,
    220506, 220172, 150970, 140110, 175519, 159699, 114107, 95354, 83863, 49899, 49916, 111935,
    43370, 126609, 163909, 63528, 16351, 261002, 226229, 83958, 261012, 242611]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat := [252964,261028]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [21, 22372, 22396, 24001, 67956, 66, 219, 44195, 25183, 42001, 65802, 303, 31913, 80679, 25185,
    59201, 42035, 28454, 127113, 22744, 61291, 28384, 59366, 96075, 135918, 17538, 50756, 28017,
    68083, 159076, 127389, 76995, 66132, 904, 90897, 28655, 22868, 198202, 70961, 120573, 96023,
    41003, 96127, 25506, 51196, 169973, 51336, 1779, 129328, 102129, 32025, 184577, 100146,
    113173, 164213, 81496, 149969, 38950, 50955, 96041, 17980, 24531, 60009, 41347, 70978, 114267,
    162302, 79925, 68116, 184064, 107800, 66122, 66573, 60214, 45005, 91714, 18053, 8204, 180253,
    71101, 102689, 214787, 92075, 184910, 2277, 26018, 102230, 106629, 216881, 164461, 129612,
    92257, 206451, 9818, 157440, 224447, 100424, 3237, 93255, 3806, 203470, 92478, 71553, 26831,
    40156, 26887, 53162, 102606, 10612, 61339, 118459, 193079, 200154, 127784, 99473, 96261,
    38994, 248386, 19195, 19810, 19829, 141391, 19259, 208792, 115403, 214408, 84726, 141414,
    69585, 234671, 42689, 52927, 32305, 99650, 243630, 115766, 60584, 19498, 195053, 35197, 73447,
    90159, 86020, 69241, 43555, 41587, 2576, 20417, 39981, 10812, 54335, 65604, 164897, 71356,
    142340, 129801, 4367, 227505, 260706, 257098, 165265, 135072, 236516, 177186, 169610, 4744,
    91149, 243907, 199178, 210251, 202273, 202330, 156643, 62539, 239540, 123748, 260570, 201076,
    126310, 210059, 186538, 75813, 252808, 146170, 166474, 257224, 199856, 256084, 161858, 261043,
    252928, 105473, 161902, 27833, 230314, 41871, 206803, 215733, 253680]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [8, 23976, 70572, 17222, 59438, 16930, 17028, 97494, 59151, 68792, 25366, 192213, 170021,
    167187, 30939, 24251, 64038, 65351, 172726, 18370, 141776, 184625, 7730, 34536, 69011, 40940,
    8399, 180709, 25067, 452, 81468, 120713, 29567, 8186, 121756, 3953, 22610, 7745, 101948,
    60180, 170053, 118283, 174491, 65846, 50875, 112341, 91792, 65964, 169405, 150291, 213254,
    18472, 164366, 106684, 212415, 226632, 201751, 120093, 41299, 23519, 66206, 158934, 155893,
    195555, 229036, 113944, 26958, 53443, 24817, 259773, 258887, 229407, 207636, 225823, 150125,
    224201, 255872, 67291, 111352, 166236, 135474, 215903, 212685, 181735, 240701, 215460, 202687,
    40735, 260774]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [23976, 95837, 70572, 17222, 187327, 16930, 67981, 97494, 84366, 17028, 59151, 22460, 154582,
    25366, 247332, 167187, 127422, 64038, 59554, 172726, 149847, 18370, 65964, 141776, 151798,
    22980, 120326, 24316, 65050, 51026, 8226, 187767, 45777, 64067, 7194, 81468, 43488, 98986,
    25907, 84814, 194024, 8273, 184625, 92084, 114470, 1760, 52136, 46703, 128944, 234080, 164798,
    115578, 155893, 60180, 174491, 84449, 60331, 8399, 169405, 120908, 170417, 213156, 84542,
    125244, 192350, 106684, 8930, 81552, 162760, 46868, 47036, 106055, 109315, 109393, 231875,
    195555, 54037, 125764, 82021, 122341, 169027, 151246, 130098, 53260, 113945, 121100, 26958,
    190224, 259773, 194852, 109985, 150125, 255872, 13159, 86910, 111352, 144357, 181735, 100241,
    169920, 215456, 202687, 260774, 140065, 140949, 223373, 202834, 261061]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [179039, 169376, 17222, 70572, 17071, 16930, 376, 192213, 97494, 84366, 167784, 22460, 25366,
    69011, 247332, 50363, 167187, 127422, 622, 22980, 73056, 149847, 22503, 98986, 51026, 8273,
    223836, 180709, 44923, 44863, 84814, 40940, 169405, 121756, 92084, 46512, 114468, 52136,
    212415, 155893, 225289, 195555, 53260, 121100, 190224, 35240, 174491, 44830, 91792, 84449,
    65964, 1397, 150291, 159775, 213156, 84542, 125244, 45408, 192501, 2256, 134498, 89839, 46868,
    241800, 234080, 47036, 92790, 109315, 109393, 74029, 106077, 54037, 125764, 82021, 169027,
    130098, 74081, 217193, 26958, 125942, 165335, 86910, 214591, 62998, 56946, 166236, 259864,
    169920, 153776, 215456, 40735, 212107, 180538, 241141, 235490]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [167109, 179039, 169376, 70572, 17030, 150462, 17071, 68792, 376, 84366, 212791, 192213, 25067,
    247332, 508, 141776, 65351, 194704, 184627, 149847, 85836, 44830, 69011, 59945, 17607, 223836,
    180709, 33989, 452, 167784, 95872, 975, 81468, 120713, 84449, 187767, 169543, 45777, 60180,
    1091, 29567, 147629, 121756, 151134, 45408, 65234, 212415, 146955, 92790, 200917, 197995,
    53260, 88299, 28056, 7745, 164270, 34581, 65846, 50875, 112341, 91792, 44923, 65964, 40940,
    1397, 178310, 164368, 42550, 213156, 149999, 125244, 172922, 45886, 106684, 34842, 92336,
    128945, 46868, 241800, 20167, 23519, 74029, 3518, 93112, 165335, 185742, 67291, 214591, 62998,
    166188, 166215, 215903, 153776, 215460, 126502, 40735, 260774, 249312, 83793, 95486, 232708]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [21, 22396, 169376, 95837, 30853, 66, 70572, 219, 50342, 31228, 97494, 65806, 22460, 17222,
    63985, 16930, 149847, 117527, 80679, 67981, 167187, 120326, 347, 31917, 25366, 42035, 84366,
    28384, 159076, 96075, 154582, 25185, 66132, 90897, 22503, 247332, 183000, 17538, 96023, 50756,
    172726, 200700, 59554, 29683, 22980, 127422, 78218, 113623, 155318, 151798, 51026, 169973,
    42228, 8273, 8399, 149969, 1779, 17980, 18370, 65964, 70978, 219143, 65167, 51336, 174491,
    60214, 184577, 113173, 44863, 25907, 51196, 167311, 169405, 162302, 225289, 66258, 24316,
    50538, 1308, 80748, 41241, 61291, 98986, 178339, 84449, 84814, 120908, 43591, 118783, 170417,
    84542, 99410, 19151, 92084, 2256, 73794, 134498, 19259, 69482, 162760, 9818, 224447, 150061,
    234080, 47036, 106055, 115578, 66569, 29002, 43998, 39936, 169905, 53278, 121100, 26958,
    190224, 43555, 66613, 82112, 2683, 18041, 91792, 7247, 18053, 163688, 213156, 127784, 125244,
    60933, 99473, 46464, 96261, 203978, 138540, 19810, 64455, 125624, 175773, 141391, 174674,
    179504, 151749, 214408, 241800, 101193, 147649, 109315, 69585, 39042, 92478, 71545, 71553,
    66206, 180132, 125734, 54037, 125764, 82021, 70419, 187875, 169027, 115766, 130098, 115661,
    53260, 113945, 102606, 90159, 106813, 53349, 54283, 203193, 211322, 39981, 35240, 53486,
    47666, 254870, 125877, 219390, 258885, 194852, 253045, 177186, 218741, 67209, 181243, 36271,
    169610, 4744, 142856, 255872, 261083, 86910, 152672, 157783, 238748, 110281, 202328, 237684,
    62998, 225109, 67549, 6079, 41711, 15133, 255154, 63135, 107000, 169920, 63223, 215456,
    248031, 257216, 140065, 254232, 196601, 214126, 87223, 261061, 252928, 133583, 161902, 27833,
    105489, 166788, 67829, 218215, 261089, 206803, 215733]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [23976, 24001, 97477, 22372, 67956, 44195, 29360, 59201, 28454, 59151, 141776, 68083, 129364,
    120573, 198202, 7194, 180722, 28017, 194024, 187767, 76995, 129328, 904, 81468, 60009, 65050,
    102129, 184625, 8226, 243709, 114267, 71101, 214787, 46512, 2277, 114470, 164798, 184064,
    40156, 60180, 79720, 28655, 52405, 38950, 184910, 9272, 8930, 128944, 150382, 66938, 203470,
    231875, 52927, 26831, 195555, 168732, 173116, 53162, 69241, 54271, 173223, 4367, 260706,
    13159, 130906, 181735, 100241, 186612, 202834, 230314, 253680, 16502]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [8, 100704, 22260, 23976, 202, 29360, 97477, 28454, 72653, 22532, 22659, 318, 72668, 193597,
    180722, 141776, 28017, 303, 59416, 17090, 95986, 194024, 38650, 97831, 1122, 102129, 170117,
    34695, 46512, 142356, 114468, 40157, 190275, 79720, 973, 33749, 112369, 207341, 68460, 121738,
    66673, 90917, 52405, 204026, 73185, 121007, 99237, 150382, 93260, 66938, 34854, 184064,
    102879, 160466, 256247, 69650, 19459, 69241, 4055, 77429, 69383, 71877, 224334, 130906,
    150147, 250947, 74904, 13387, 114178]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [8, 100704, 202, 97477, 29360, 28454, 120733, 72653, 17324, 22532, 29209, 120573, 107146, 22744,
    141776, 376, 97831, 95986, 38650, 198269, 95931, 25067, 24531, 40940, 208757, 170117, 34695,
    46512, 142356, 2277, 114468, 3877, 40157, 190275, 60180, 79720, 86038, 1091, 33749, 904,
    112369, 96127, 207341, 89697, 114267, 136804, 192501, 121007, 147738, 213170, 150382, 226639,
    147806, 74029, 147007, 69650, 211243, 69383, 165335, 71877, 130906, 250947, 69861, 74904,
    156972, 181718, 100241, 153776, 247643, 15501]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [100704, 24001, 22372, 17071, 72653, 59201, 29360, 28454, 167784, 120733, 376, 22744, 198202,
    50363, 208757, 120573, 28017, 97831, 112338, 40940, 198269, 25067, 24531, 96127, 189767,
    46512, 142356, 2277, 114468, 92257, 206451, 40156, 53162, 303, 68083, 1082, 1091, 22832,
    33749, 29225, 189735, 28655, 89697, 114267, 71101, 214787, 38950, 192501, 46029, 89839,
    203456, 74029, 3877, 147007, 130324, 96840, 26831, 129706, 211243, 175953, 69383, 260706,
    165265, 165335, 71877, 69861, 56946, 186538, 153776, 40735, 247643, 124125, 247431, 137341,
    256084, 180538, 241141, 230314, 58301, 235490]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [21, 167109, 100704, 22396, 169376, 219, 66, 50342, 167179, 63985, 22460, 107146, 17071, 72653,
    31917, 303, 29360, 376, 149847, 25067, 167187, 97831, 25366, 50363, 67981, 192213, 22744,
    42035, 106617, 200700, 84366, 127113, 159076, 17538, 120733, 28384, 65802, 22503, 59152,
    59366, 247332, 208757, 34188, 59623, 34549, 8273, 8420, 167784, 66132, 50756, 29683, 25507,
    51196, 32025, 233164, 127422, 7185, 40940, 120573, 59554, 95923, 42228, 51026, 189767, 167243,
    167311, 169405, 50538, 44923, 18055, 198269, 23018, 96261, 113173, 98986, 200154, 162302,
    2256, 46512, 106546, 225289, 68814, 1789, 174491, 60214, 86038, 80740, 1113, 884, 904, 189735,
    44863, 96127, 89697, 163688, 51512, 136804, 125244, 142356, 219143, 2277, 114468, 216881,
    19259, 136119, 150061, 84991, 176880, 130324, 26817, 39936, 40156, 125764, 229287, 217459,
    53260, 102606, 121100, 26958, 43555, 66613, 51336, 50955, 65928, 1091, 22832, 2683, 41241,
    988, 24531, 60008, 84814, 91711, 115289, 43591, 64343, 164398, 159454, 159775, 114267, 127784,
    71101, 102693, 64237, 115218, 99410, 19151, 99473, 92084, 192501, 155335, 125566, 106041,
    26018, 106629, 195405, 164461, 52136, 198748, 19810, 64455, 46625, 129612, 134498, 102241,
    46029, 141391, 208792, 92323, 92337, 162760, 241800, 213170, 234080, 187952, 115536, 203456,
    71553, 74029, 3877, 147007, 169905, 129706, 71298, 127183, 125372, 60584, 211243, 175953,
    74081, 90151, 41595, 38692, 211322, 39981, 129791, 254870, 242040, 169424, 258885, 165335,
    71877, 255872, 199214, 238748, 69861, 62507, 202328, 39471, 214591, 62998, 56946, 174817,
    229070, 233627, 186538, 117393, 202634, 153776, 63319, 40735, 247643, 231584, 6573, 247308,
    70190, 137341, 223320, 133376, 196601, 220973, 256084, 180538, 166788, 230314, 58301, 239513,
    235490, 182149]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [24001, 150462, 117527, 40871, 59201, 28655, 17222, 23179, 97494, 31228, 120326, 25185, 16930,
    180709, 44830, 43465, 135918, 17607, 44941, 184577, 164270, 65964, 70978, 210721, 53162, 347,
    45005, 1082, 41003, 45063, 18923, 178310, 85681, 19195, 214408, 119759, 107800, 130098,
    125877, 169610, 185742, 199178, 110281, 150414, 173365, 181718, 201076, 259864, 232813, 63223,
    257216, 83793]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-5, -8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [8, 95837, 117527, 17324, 30853, 17222, 22532, 31228, 25185, 29209, 115144, 59898, 97494, 95986,
    23179, 65964, 70978, 121007, 16930, 113623, 60180, 184577, 207341, 120908, 147738, 53162,
    115661, 44941, 1082, 33749, 112338, 164213, 64299, 170417, 85681, 60933, 2301, 52231, 130098,
    53349, 54283, 82112, 47666, 125877, 194852, 36271, 169610, 157783, 74904, 42840, 181718,
    232813, 63223, 257216]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-5, -8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [6797]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-7, -8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [16811, 59110, 150462, 24001, 17002, 38506, 28655, 24030, 158465, 51264, 180709, 85836, 40871,
    44830, 23179, 63959, 17607, 59646, 69011, 43465, 193061, 64299, 179045, 52108, 53162, 81292,
    7072, 45005, 44941, 7783, 38616, 164270, 91653, 51072, 147629, 134441, 178310, 85681, 210721,
    147738, 8971, 119759, 243630, 42785, 150414, 64709, 181718, 230560, 118176, 259259, 151670,
    259864, 243383, 257216]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-7, -8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [167109, 64934, 22396, 22372, 169376, 24001, 7015, 179039, 150462, 17071, 127113, 303, 50363,
    149847, 85836, 376, 40871, 31917, 59201, 25067, 59186, 28454, 7121, 33989, 31228, 135918,
    192213, 119012, 68999, 22503, 17548, 22744, 101952, 72714, 7072, 69011, 904, 28655, 187717,
    84366, 180709, 7089, 247332, 159078, 208757, 28384, 452, 44830, 119666, 51186, 64148, 175021,
    167784, 42228, 113173, 120573, 51072, 17868, 64317, 194704, 829, 51026, 189767, 95923, 174413,
    17607, 45005, 50538, 38616, 1091, 41003, 988, 44923, 96127, 81496, 223581, 8186, 65360, 96261,
    50955, 80740, 189735, 40940, 8204, 137779, 23018, 149273, 65210, 223836, 46512, 2277, 114468,
    52108, 66122, 60214, 975, 2683, 164270, 24531, 18923, 60008, 60149, 147629, 121121, 178310,
    200154, 51512, 114267, 102693, 115218, 45405, 45408, 99487, 68116, 38994, 106629, 164461,
    201894, 46029, 34842, 187438, 46738, 119901, 81802, 212415, 100424, 146955, 169519, 92790,
    3452, 39936, 11427, 40156, 43838, 229287, 53162, 53260, 74081, 102606, 51336, 68814, 96041,
    24306, 68083, 65928, 34581, 29534, 91792, 134441, 127786, 136804, 71101, 125244, 214787,
    192501, 91917, 129612, 134498, 102241, 46658, 206451, 92337, 128945, 53582, 134702, 60560,
    23465, 47350, 66858, 87818, 82239, 89954, 61726, 241800, 213170, 174562, 74252, 10134, 163403,
    93255, 20167, 11914, 184313, 23500, 203470, 35543, 74029, 52927, 26831, 52961, 99650, 39122,
    54074, 129706, 169027, 60584, 175953, 53230, 19498, 54200, 195053, 176301, 169076, 190224,
    41587, 42048, 66613, 53457, 93112, 164897, 26355, 4367, 227556, 165335, 224048, 177186,
    135988, 232369, 185742, 67291, 177303, 202330, 150414, 80317, 111277, 179606, 81305, 245377,
    196270, 214591, 62998, 239540, 111315, 194436, 56946, 37437, 166188, 118176, 233601, 233627,
    255689, 126310, 186538, 117393, 153776, 215460, 126502, 40735, 166474, 247643, 6573, 124125,
    155630, 6663, 212107, 257216, 243129, 256084, 133711, 206803, 182149]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [21, 30850, 59118, 22235, 67956, 66, 212791, 38498, 24030, 219, 42001, 1327, 149969, 66132,
    164213, 65234, 59646, 120713, 18053, 622, 90897, 65351, 29567, 59945, 169543, 87680, 162302,
    172922, 3110, 197995, 121101, 91029, 88299, 17972, 112341, 164368, 151134, 2256, 8574, 147738,
    216881, 214408, 243794, 52231, 200917, 23519, 3518, 26887, 43555, 39981, 175344, 65600,
    213086, 257098, 206899, 199178, 202611, 259259, 37718, 249312]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-5, -8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [21, 22235, 67956, 29360, 65802, 106617, 24030, 34188, 22460, 17002, 97831, 25366, 34549, 25507,
    8420, 66, 219, 59366, 66132, 51264, 149969, 89697, 32025, 162302, 59152, 127422, 18055, 84449,
    622, 90897, 167243, 169405, 2256, 125764, 121100, 17972, 61291, 164213, 98986, 44863, 70978,
    43591, 193079, 92084, 219143, 216881, 208792, 214408, 52231, 115536, 106077, 225289, 125362,
    26887, 217459, 90151, 43555, 39981, 91029, 199178, 88849, 156972, 202611, 123748, 259259,
    229070, 63223, 70190, 249312]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-5, -8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [16811, 22235, 59110, 145440, 66, 29360, 24030, 65802, 34188, 106617, 107146, 38506, 17002,
    64299, 51268, 8420, 219, 59366, 59623, 59646, 7783, 89697, 169405, 59152, 67994, 22460,
    127422, 23179, 7185, 1327, 91653, 167243, 32025, 29511, 169541, 162302, 2256, 172922, 106546,
    216881, 195405, 121101, 97831, 86038, 44941, 7792, 66132, 98986, 44863, 18055, 622, 43465,
    43591, 179045, 151134, 219143, 147738, 127475, 8971, 185018, 134382, 174029, 147007, 125362,
    90151, 12078, 39981, 36429, 88849, 258361, 146615, 180191, 230560, 259259, 229070, 161572,
    70190, 177930, 251342, 205970, 243117]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-7, -8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [21, 30850, 59118, 22235, 145440, 67956, 29360, 106617, 34188, 24030, 17002, 38506, 64299,
    42001, 7783, 31822, 51268, 1327, 65177, 89697, 167243, 59646, 7185, 91653, 59898, 59945,
    169541, 60930, 137564, 172922, 147738, 121101, 91029, 40330, 44943, 17972, 29225, 86474,
    112341, 44863, 69060, 40483, 29567, 65151, 87680, 151134, 39016, 3110, 170679, 69665, 26887,
    53213, 12078, 213086, 249476, 199178, 88849, 156972, 259259, 168239, 249312, 58456]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-7, -8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [21, 67956, 39793, 33528, 167109, 24001, 22372, 136247, 50288, 28384, 59201, 418, 31235, 303,
    42001, 44428, 28454, 63876, 127113, 44298, 17030, 33605, 68379, 44233, 33635, 140240, 7121,
    68078, 167854, 120608, 34103, 120573, 155326, 42346, 17548, 29609, 99323, 84383, 200630,
    87614, 22892, 7506, 40940, 34039, 39865, 159078, 65351, 22963, 25499, 100171, 38570, 41003,
    60062, 38892, 91714, 113175, 44923, 96045, 40458, 8434, 44830, 50538, 24569, 29567, 829,
    208781, 18200, 43443, 34581, 45260, 235463, 128598, 118283, 60009, 120713, 17744, 18110,
    194038, 80754, 7229, 34478, 175829, 8204, 60214, 167256, 77121, 25737, 8186, 69011, 86474,
    96224, 136067, 17888, 176622, 81163, 25424, 924, 112341, 41347, 91815, 118291, 100146, 60753,
    164368, 207103, 51689, 119987, 79925, 100836, 106629, 66670, 118459, 115289, 121756, 18472,
    65210, 155443, 192290, 115347, 151134, 127784, 78420, 81727, 3685, 77066, 46459, 108551,
    210896, 214787, 99487, 2277, 71255, 147716, 127587, 84489, 102713, 45521, 128945, 65494,
    141304, 134765, 101234, 26259, 3518, 156632, 99500, 82495, 74045, 60584, 53162, 195053, 10587,
    86020, 79500, 82536, 113068, 93067, 26963, 24817, 47247, 129801, 150291, 40624, 121121,
    193079, 60828, 38664, 102689, 8523, 164366, 200080, 168455, 99343, 51998, 66084, 134302,
    207391, 34636, 92132, 113829, 45702, 92238, 247735, 122303, 183042, 147881, 195388, 9761,
    189584, 127577, 40575, 89839, 246327, 121436, 100424, 115708, 119567, 92729, 2396, 114581,
    121513, 35840, 35862, 194112, 85078, 71298, 179265, 114205, 142012, 185047, 112427, 113944,
    206890, 176301, 71666, 145709, 10665, 108187, 39981, 10812, 206012, 43886, 71356, 4136, 19602,
    125510, 176790, 100768, 92075, 38994, 45973, 174450, 129612, 78787, 92336, 40687, 243794,
    212415, 52782, 118526, 201751, 93275, 3257, 20213, 53780, 41299, 169519, 31729, 234671,
    168068, 190098, 115590, 197995, 74029, 52927, 11946, 96850, 99650, 248982, 185188, 129706,
    41535, 125778, 250924, 112402, 31082, 121629, 10686, 68194, 151280, 54249, 20417, 77470,
    80079, 102648, 88299, 127806, 169903, 2141, 201297, 179452, 86743, 97668, 11293, 109340,
    69585, 41496, 23519, 147700, 66499, 26254, 141994, 159833, 106008, 11994, 109677, 185547,
    193788, 62276, 116052, 138660, 27092, 54991, 261114, 86836, 128015, 39345, 227505, 125938,
    200305, 109889, 169348, 36136, 122485, 257098, 55190, 199126, 259736, 88554, 27124, 257052,
    209192, 122534, 135988, 168120, 225823, 247823, 260724, 91125, 195843, 91149, 185742, 72582,
    74727, 13039, 13110, 13135, 199178, 250513, 165535, 200352, 261132, 103622, 30297, 67291,
    4888, 260751, 202330, 152797, 36686, 160237, 217749, 13542, 210305, 253057, 118918, 220489,
    139213, 216172, 36777, 131282, 202418, 171419, 171436, 143465, 55966, 163171, 21194, 43003,
    118121, 131516, 261136, 208971, 165881, 139307, 104106, 75274, 191131, 14302, 128182, 199424,
    163032, 32922, 261157, 123218, 252064, 123242, 75343, 104164, 171689, 223154, 227222, 198681,
    37356, 153411, 14534, 117173, 255141, 111315, 194436, 114982, 249654, 80587, 15031, 106984,
    230118, 6120, 21530, 43199, 232579, 161558, 211142, 191378, 15129, 229012, 237944, 153692,
    233601, 258147, 104726, 15226, 148758, 261175, 214715, 217955, 217975, 234654, 94684, 181771,
    211933, 6414, 230578, 63252, 128329, 117393, 153776, 132700, 94857, 195298, 153893, 215460,
    104917, 226916, 256466, 65710, 40735, 239079, 94945, 153969, 257606]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [246838, 132873, 111663, 154106, 191637, 247215, 139914, 97288, 37844, 257216, 154190, 212731,
    161796, 210870, 150970, 146213, 172345, 140110, 252379, 89282, 161947, 235444, 252964, 206803,
    237329, 161986, 179020, 169878, 232002, 89354, 141053, 146361, 234332, 58564, 214218, 202888,
    39710, 220748, 201637, 156259, 210690, 105718, 205528, 156695, 182923, 259105, 38375, 84156,
    84160, 133960, 89552, 154536, 58972, 167073, 151498, 226325, 90647]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [70280, 42319, 59118, 6851, 16946, 178302, 66, 180709, 163648, 179039, 59438, 149852, 59373,
    59151, 403, 25067, 150462, 59465, 38498, 120527, 173675, 468, 28556, 225229, 63970, 212791,
    34005, 637, 164067, 151107, 17083, 64299, 22401, 25185, 40491, 7454, 34483, 239197, 85667,
    721, 50410, 68792, 162256, 187767, 34397, 8243, 164213, 70961, 81418, 134097, 29637, 7745,
    34536, 178399, 45083, 18027, 68424, 223581, 184234, 107197, 201849, 180760, 22923, 43488,
    72904, 90728, 28056, 76995, 170053, 17980, 65846, 136259, 50875, 7214, 18398, 126801, 1862,
    69273, 77075, 9245, 46708, 87714, 95872, 28931, 42234, 60205, 38592, 30939, 30971, 69062,
    7473, 1354, 59839, 78638, 18053, 120823, 91666, 7258, 18003, 18065, 126896, 187905, 117674,
    176642, 73289, 136589, 24605, 138326, 195515, 198358, 183557, 96165, 70884, 136756, 174036,
    141414, 101849, 142219, 254777, 10462, 35572, 130101, 10546, 74078, 147839, 107383, 80808,
    130132, 43862, 53461, 60714, 47250, 28068, 101948, 18897, 40330, 64125, 164270, 81468, 96127,
    7997, 60068, 85855, 129496, 73306, 42550, 77160, 9676, 64221, 24377, 61443, 52458, 184949,
    184963, 222655, 120411, 134671, 159107, 100997, 102292, 38834, 102262, 121408, 98286, 32471,
    224447, 213170, 3139, 84726, 52708, 41410, 136887, 246362, 10134, 142396, 226632, 109123,
    98350, 179521, 242793, 73913, 120093, 146571, 136926, 32597, 130302, 92474, 90021, 35543,
    42689, 10245, 154771, 101826, 26817, 3452, 61869, 44014, 216308, 20355, 204052, 222678, 32682,
    53260, 122121, 256338, 188870, 35677, 53394, 61256, 142055, 112463, 47695, 117971, 193129,
    231353, 138767, 257493, 200293, 147041, 198671, 193855, 194852, 142649, 77637, 140599, 248538,
    13262, 62445, 127020, 260640, 130947, 165557, 90424, 145872, 86913, 259694, 138999, 217764,
    245947, 122962, 116865, 196147, 216452, 196200, 236838, 250887, 70523, 232051, 246620, 37168,
    144054, 131677, 62689, 224731, 250593, 261187, 236895, 161229, 94111, 105214, 166602, 233033,
    226178, 205352, 87168, 256735, 58041, 209089, 192040, 239605, 168337, 128530, 233898, 223444,
    129231, 259293, 176208, 208662, 97452, 222089, 208705, 223543, 76817, 50239]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [167722, 6824, 22235, 40255, 170021, 155311, 17120, 70586, 31429, 64973, 17002, 25182, 72723,
    7136, 76865, 84366, 150983, 188282, 22396, 124868, 91513, 40422, 169966, 72927, 7539, 101924,
    167834, 188661, 160022, 156568, 154616, 18969, 29925, 59350, 24107, 164185, 96410, 129257,
    89682, 182355, 47559, 128889, 184692, 38712, 45005, 44943, 7792, 1129, 119692, 25443, 120878,
    22857, 7927, 175865, 42199, 87680, 2776, 209261, 194473, 179973, 92284, 155411, 68854, 129539,
    187933, 54371, 84959, 68868, 125688, 81947, 69348, 151765, 116170, 214491, 142604, 259773,
    223005, 144945]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [30837, 63750, 6824, 44133, 22396, 76894, 238659, 170021, 22610, 64085, 40255, 184265, 90897,
    156568, 25183, 97882, 59350, 164185, 28655, 87626, 43516, 38712, 44943, 96410, 129257, 25461,
    129409, 19195, 47559, 17727, 45005, 7792, 129328, 108783, 119692, 120878, 50999, 210070,
    42199, 182355, 167945, 80884, 40068, 129539, 96179, 45578, 54371, 84959, 52231, 68868, 210106,
    106417, 125688, 198752, 100854, 64544, 77440, 212804, 211336, 4367, 142604, 259773, 235921,
    83774, 144945, 133485, 95486, 198636]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [30837, 167722, 6824, 22235, 30850, 40255, 17120, 31429, 22396, 33989, 452, 70649, 150983,
    127396, 170021, 975, 84366, 51346, 135863, 25183, 7539, 87626, 7927, 85836, 129328, 17588,
    108783, 129257, 255996, 64544, 184692, 95888, 44943, 31350, 25461, 70914, 23018, 87680, 51960,
    182355, 80884, 173053, 11129, 52231, 68868, 64500, 81947, 99628, 90038, 69348, 180927, 121611,
    233074, 71847, 36501, 173512, 58394, 237513]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [167722, 6824, 22330, 22235, 40255, 170021, 17120, 31429, 22561, 64973, 63888, 17002, 25183,
    452, 150983, 135854, 101924, 975, 127396, 167834, 188282, 167201, 40422, 22744, 72927, 141695,
    84366, 51346, 135863, 7539, 87626, 64544, 59350, 31467, 988, 160022, 156568, 255996, 121611,
    50505, 27956, 184692, 95888, 200869, 44943, 1129, 31350, 91832, 25443, 89682, 70914, 175865,
    87680, 51960, 209261, 194473, 179975, 141905, 115209, 92284, 173053, 129539, 84959, 68868,
    96645, 81947, 69348, 54004, 180927, 170969, 116170, 259773, 36062, 55133, 71847, 36501,
    223005, 49602, 58394, 133693]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [30837, 187310, 22396, 66, 180709, 25067, 28552, 212791, 22815, 59401, 63776, 163983, 31913,
    25185, 25183, 91513, 68792, 22744, 64085, 28655, 34005, 141776, 101948, 72678, 135918, 31929,
    87626, 150983, 25593, 194704, 64148, 637, 508, 189767, 29709, 18897, 126801, 70961, 189837,
    184627, 8243, 452, 45005, 61291, 90897, 28017, 76995, 34536, 164213, 28056, 164185, 30939,
    65846, 129257, 43516, 25506, 170053, 129328, 30971, 32025, 169470, 184679, 8100, 180760,
    60180, 31350, 7214, 72904, 70914, 187767, 169973, 7745, 60205, 68083, 81468, 108783, 91792,
    50999, 60068, 188736, 149969, 19732, 87714, 95872, 17980, 184577, 18053, 221337, 1862, 136589,
    76948, 149999, 2215, 79785, 61023, 26018, 248386, 80884, 208792, 10463, 26887, 64544, 53287,
    134820, 142055, 47250, 17588, 50875, 91832, 25461, 18398, 126896, 117674, 9033, 213254,
    184876, 129496, 200154, 23279, 184910, 2303, 45929, 91917, 106684, 164461, 19195, 19829,
    79658, 224447, 11129, 84726, 68868, 214821, 226632, 179521, 120093, 3806, 157334, 92474,
    35543, 42689, 10245, 158569, 179998, 179773, 66573, 3953, 240247, 197588, 113481, 74074,
    147839, 77111, 53394, 130132, 60714, 164897, 79844, 67109, 120823, 1817, 201122, 71101, 53488,
    174319, 8547, 102230, 160345, 201894, 164483, 39931, 19234, 200186, 206451, 45578, 115403,
    52704, 52231, 136887, 210106, 174036, 141414, 154753, 64500, 28219, 96645, 10134, 98350,
    203470, 90021, 158934, 3452, 39091, 52977, 142219, 229036, 20355, 32682, 118805, 203742,
    10546, 236661, 19512, 43555, 61256, 108076, 54319, 77440, 212804, 47695, 4367, 260706, 152435,
    142688, 254933, 55465, 229623, 248794, 210251, 165557, 90424, 122831, 64718, 145889, 127067,
    197947, 100925, 106218, 248513, 168588, 204944, 171838, 228630, 41663, 166215, 100010, 199516,
    112751, 243171, 215903, 213876, 240673, 75807, 57261, 215947, 216238, 163358, 15382, 208342,
    161667, 205096, 132829, 219963, 37746, 166474, 260774, 118652, 156113, 216747, 212993, 6700,
    175433, 154194, 105214, 249312, 162634, 241751, 233033, 83793, 58041, 159699, 133485, 58216,
    95486, 230314, 105535, 133693, 245531, 255411, 150252, 58619, 259293, 241380, 38257, 126670,
    196758, 27901, 172702]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [70280, 8, 59118, 44133, 59438, 179039, 163648, 149852, 403, 59465, 34483, 59151, 120527, 22610,
    134097, 29637, 223581, 193578, 17083, 183033, 18419, 187905, 73289, 174491, 68424, 136259,
    8648, 244159, 73306, 242793, 146571, 222678, 130101, 122121, 107383, 134845, 76977, 80808,
    102632, 259773, 193853, 235921, 233084, 224201, 130947, 198242, 116363, 86913, 219627]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [8, 63767, 25043, 70572, 17222, 219, 59438, 179039, 43406, 44195, 44133, 438, 163648, 17104,
    403, 96023, 18289, 51312, 134176, 64038, 150462, 170021, 22610, 658, 96075, 169405, 59151,
    107652, 174446, 45168, 124919, 193578, 29637, 173736, 73820, 192213, 17727, 66132, 167798,
    8648, 18419, 248253, 155328, 138067, 108037, 193683, 81968, 174491, 64125, 50856, 51196,
    167300, 136571, 119971, 72492, 47289, 194752, 52121, 19318, 10231, 99052, 71553, 3871, 119912,
    39058, 259773, 224201, 148230, 126125, 145873, 41691, 106241, 260574, 260968, 212685, 225007]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [63746, 63767, 25043, 33550, 30850, 22235, 59118, 169376, 219, 17104, 167784, 150462, 179039,
    40892, 38498, 438, 84366, 7454, 17071, 24101, 87647, 44160, 376, 38592, 66132, 201938, 23018,
    41107, 120839, 975, 44975, 223581, 50756, 182981, 223836, 173736, 73820, 213086, 33989, 85836,
    124919, 40483, 193578, 45408, 138067, 108037, 193683, 189271, 200917, 224411, 130101, 192213,
    40330, 17727, 68424, 24531, 7247, 70978, 24361, 38921, 60786, 178310, 157220, 179047, 51512,
    190019, 45771, 150515, 192501, 68116, 115244, 65234, 170448, 96165, 102262, 241800, 47111,
    39058, 92989, 151262, 122184, 41587, 170666, 65604, 55554, 88849, 41691, 6152, 260570, 126498,
    6573, 141599, 173512, 221260, 205352, 232729, 208705]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [167722, 41982, 63763, 22235, 59118, 33550, 30850, 163648, 150462, 33989, 24107, 59465, 38498,
    40892, 17104, 85836, 179039, 173675, 134190, 66132, 84366, 151107, 73055, 201938, 40491,
    38592, 44943, 975, 34483, 29637, 8399, 178399, 23018, 31957, 59438, 192213, 164270, 78638,
    45168, 658, 34275, 7927, 108037, 198358, 120839, 40330, 95888, 173968, 38616, 44975, 64125,
    69060, 7473, 1354, 59839, 193578, 176642, 45408, 192501, 125302, 52110, 147738, 96165, 92318,
    134338, 121408, 9319, 213170, 114545, 47111, 99628, 200917, 10231, 208856, 39058, 53939,
    101849, 34911, 53115, 224411, 130101, 53260, 193855, 233074, 55554, 216677, 196310, 168618,
    6152, 256437, 212677, 173512, 221260, 191851, 205352, 239605, 129231, 124483, 187657]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [30837, 63763, 22235, 30850, 187310, 59118, 33550, 22396, 169376, 7049, 17071, 25067, 180709,
    24101, 179039, 163983, 63776, 17104, 150462, 38506, 212791, 167784, 33989, 28552, 59289,
    84366, 438, 150983, 34005, 376, 151107, 85836, 208757, 34275, 124919, 167285, 7089, 40892,
    72680, 87626, 7454, 51072, 51026, 189767, 194704, 59401, 65151, 64148, 68424, 87647, 40483,
    43516, 34401, 60205, 70914, 80727, 129328, 91792, 1327, 164213, 69060, 201938, 188736, 59898,
    107597, 24361, 192213, 108783, 7473, 18927, 1363, 51186, 31957, 8100, 120839, 44943, 975,
    17980, 904, 91832, 7258, 223581, 87680, 190019, 60930, 79785, 113347, 2303, 129594, 45931,
    64544, 22744, 40330, 38616, 44975, 31350, 17588, 24531, 25461, 81496, 23018, 169541, 200154,
    179047, 51512, 180116, 114267, 176829, 150515, 45408, 192501, 68116, 184910, 108037, 193683,
    170448, 91917, 164461, 160345, 232888, 164483, 173053, 92318, 121408, 89952, 11129, 200917,
    203456, 34911, 125809, 121039, 130101, 53230, 203742, 53260, 18817, 10568, 203201, 121101,
    88272, 41587, 53457, 175344, 93112, 164897, 79844, 213086, 42234, 68083, 173968, 164270,
    87413, 221337, 180775, 60786, 178310, 157220, 213156, 136804, 255996, 71101, 125246, 45405,
    137564, 172922, 115248, 52108, 51819, 147738, 227429, 134498, 51581, 109221, 40653, 134338,
    9319, 136756, 51625, 61129, 241800, 68868, 114545, 64500, 96645, 10134, 47111, 99628, 23500,
    92474, 35543, 39058, 101826, 90046, 39122, 31048, 224411, 10463, 118805, 65562, 87471, 54200,
    122184, 130132, 108076, 170666, 165087, 77440, 60714, 159858, 230723, 165424, 88718, 190735,
    88849, 259694, 216677, 186492, 208200, 6152, 104680, 259259, 255689, 186538, 6371, 244485,
    106495, 244231, 161667, 184385, 37718, 144615, 126498, 186691, 212993, 175433, 215489, 173512,
    105192, 249312, 221260, 241751, 191851, 57992, 58394, 226229, 58456, 58619, 259293, 154468,
    187657, 209538, 141183, 135822, 232729, 208705]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [70282, 167722, 163648, 59186, 78572, 22561, 141776, 637, 137704, 173675, 68792, 66, 70649,
    126801, 51346, 7927, 96165, 38592, 170053, 18897, 81460, 61291, 91653, 120823, 187767, 176642,
    80884, 46708, 174036, 141414, 108986, 136926, 42689, 240249, 180927, 55141, 74806, 226178,
    251827, 239605, 38257, 237513]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-5, -8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [70282, 167722, 63746, 59186, 141776, 68792, 22815, 7072, 17607, 126801, 193578, 31913, 38592,
    81460, 61291, 38900, 98161, 120823, 187767, 149273, 223836, 34842, 61726, 3110, 174036,
    141414, 92790, 42689, 172971, 92989, 74078, 73447, 229895, 210251, 83793]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-5, -8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [70282, 50363, 59186, 22561, 238660, 1139, 149847, 222461, 68434, 22815, 51346, 17868, 17002,
    7072, 189735, 17607, 34394, 128754, 44348, 91645, 118418, 98161, 97885, 223836, 96934, 59978,
    68814, 7783, 38900, 91653, 59685, 193578, 34426, 39014, 129484, 92323, 61726, 3110, 74252,
    174036, 92790, 172971, 92989, 53184, 234486, 61216, 74081, 12078, 129791, 62108, 71711,
    209375, 90424, 116430, 182149, 168700, 251388, 187218]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-7, -8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [70282, 167722, 59186, 78572, 22561, 22330, 141776, 38526, 637, 65982, 124966, 173675, 68792,
    25361, 66, 7072, 41241, 97548, 34483, 51346, 17607, 189735, 7927, 38592, 91653, 59685, 120823,
    126801, 176642, 76944, 92323, 3110, 74252, 240249, 53184, 180927, 61216, 229895, 226178,
    83793, 251827, 182149, 237513]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-7, -8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [70282, 30837, 167722, 59118, 22235, 30850, 22330, 169376, 135863, 179039, 22561, 180709,
    163648, 17120, 173675, 17071, 31429, 66, 137704, 84366, 78572, 164067, 637, 50505, 38506,
    70649, 150983, 40255, 34005, 151107, 150462, 70914, 87626, 17342, 40483, 25185, 126801, 34483,
    187767, 452, 17142, 7539, 201938, 184234, 68792, 59401, 31467, 975, 23018, 22744, 38592,
    65846, 30971, 51346, 7927, 87680, 184692, 28931, 42234, 60205, 18897, 95888, 68424, 44975,
    34538, 129328, 31350, 91792, 91653, 97548, 179047, 255996, 46708, 173053, 89952, 114545,
    64544, 18176, 170053, 40330, 44943, 91645, 136259, 81468, 1327, 69060, 59685, 18053, 120823,
    81496, 176642, 85855, 51960, 200154, 51512, 76948, 9245, 19803, 102292, 232888, 92310, 121408,
    98286, 70884, 9319, 136756, 136887, 102854, 82348, 99608, 99628, 200917, 136926, 130302,
    203456, 154771, 46301, 101826, 90038, 62015, 121039, 130101, 65562, 180927, 74339, 121611,
    147839, 180227, 138767, 256382, 229895, 55141, 233074, 71847, 165424, 209375, 74806, 13262,
    199837, 105184, 191851, 226178, 83793, 87168, 205963, 144971, 58394, 251827, 237513]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [6824, 59438, 167834, 64973, 16946, 221313, 149852, 192213, 43424, 40465, 40556, 141695, 174036,
    76995, 22923, 50875, 43488, 25443, 229782, 178399, 175865, 114336, 183557, 40669, 96179,
    81947, 142021, 117971, 256789, 116170, 259773, 194852, 142649, 171226, 49602, 259293]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-5, -8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [22396, 17104, 59438, 167834, 59465, 164237, 25361, 63763, 16946, 149852, 7214, 192213, 376,
    17588, 108783, 178399, 136589, 174036, 76995, 22923, 43488, 1354, 25461, 31957, 51660, 190019,
    96165, 52231, 68868, 141414, 64500, 42689, 240247, 117971, 193855, 194852, 105214, 239605,
    259293]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-5, -8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [22396, 17104, 63763, 25361, 208757, 164237, 16946, 41107, 167784, 108783, 65982, 120839, 7783,
    41241, 87647, 192213, 376, 178399, 31957, 180116, 125246, 16976, 44348, 17588, 904, 184855,
    34695, 114267, 136804, 40669, 51625, 52231, 74252, 141414, 64500, 146955, 26843, 240249,
    125817, 53184, 142021, 221591, 259293]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-7, -8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [17104, 63763, 167834, 70567, 64973, 208757, 40438, 164237, 221313, 16946, 59616, 149852, 16976,
    192213, 44348, 43424, 25361, 40465, 167784, 141695, 178399, 40556, 184855, 180116, 125246,
    376, 22923, 41241, 43488, 175865, 34695, 40669, 96179, 51625, 74252, 141414, 81947, 125817,
    259773, 194852, 16636]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-7, -8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,-8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,-8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,-8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,-8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,-8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,-8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,-8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,-8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,-8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,-8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,-8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,-8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,-8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,-8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,-8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,-8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-4,-1) (1,0,1) R04.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-4,-3) (1,0,1) R04.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (2,1,4) (-5,-8,-5) (1,0,1) R04.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (2,1,4) (-5,-8,-7) (1,0,1) R04.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (2,1,4) (-7,-8,-7) (1,0,1) R04.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (2,1,4) (-7,-8,-5) (1,0,1) R04.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-4,-3) (1,0,1) R04.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (2,1,4) (-5,-8,-1) (1,0,1) R04.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (2,1,4) (-5,-8,-3) (1,0,1) R04.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (2,1,4) (-7,-8,-3) (1,0,1) R04.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (2,1,4) (-7,-8,-1) (1,0,1) R04.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-4,-1) (1,0,1) R04.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-8,7) (1,0,1) R04.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-8,5) (1,0,1) R04.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-8,5) (1,0,1) R04.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-8,7) (1,0,1) R04.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-4,3) (1,0,1) R04.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-8,3) (1,0,1) R04.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-8,1) (1,0,1) R04.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-8,1) (1,0,1) R04.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-8,3) (1,0,1) R04.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-4,1) (1,0,1) R04.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (2,1,4) (-5,-8,3) (1,0,1) R04.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (2,1,4) (-5,-8,1) (1,0,1) R04.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (2,1,4) (-7,-8,1) (1,0,1) R04.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (2,1,4) (-7,-8,3) (1,0,1) R04.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-4,1) (1,0,1) R04.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (2,1,4) (-5,-8,7) (1,0,1) R04.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (2,1,4) (-5,-8,5) (1,0,1) R04.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (2,1,4) (-7,-8,5) (1,0,1) R04.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (2,1,4) (-7,-8,7) (1,0,1) R04.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-4,3) (1,0,1) R04.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (2,1,4) (0,-1,0) (1,0,1) R04.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (2,1,4) (0,-1,0) (1,0,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo2.R04.NegY
