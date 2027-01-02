/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R08Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R08.NegX
/-- Packed bitset 0 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask0 : Nat := sunMask% [
  "ffffff99f99f119f115555f5197151ffffff111191115111111159fffffff11f9f13f1337f77f7b33f11ff",
  "ffff11191119ff99555555fffffff474c4f4ffc6f57fc4fc74c4ffffffff75dfffffffff74c4fffffffd75",
  "f5f6fcc7fe76e6f4f4cffffffff47cc5fcf4d4fcfcccffffff1f5f882f9f086f7f6e4fff4cffffff3f1fb9",
  "0f1f48df9ff9ffffff3f3fbbffffff7f7f7fcf7ffcffffff0f9f1dffff884f5f4cffffff2ff22fffffff44",
  "f66f28ff4fffffff15f3bf01f20f00f24g13/33fb1f77f77ff1f31fffffff00feffc8f20f6ef66fffffffa",
  "51422f19c006d5c44f95f40ffffff3335b1211100311050ffffff311191abfafaeffeeef574f4ffffff213",
  "80529ff0467f44cffffff049f0fffffff76ff6f0fffefffffff999f9f5fdf4f889fcfffffff13dfdf13ff9",
  "feeffef80bfffffffff22bfff0fff0f46df4fffffffaf7e22ff9d114f54440f7240ffffff5f55910f10100",
  "f10f0ffffff1f11910ff0826f7ff68f3000ffffff0f1a110ffff06f7f66ffffff33373f119f1f75557f1d5",
  "55g13/19111f1f1f5fffffff11519f3ff11f77777ff5775fffffff119g10/7555fffffff0f30f2fffc4fff",
  "55460f504affffff3f11938f988a0f90c2ffffffff11934ff6467f77778fbc8affffff3f3b3f0ff0f26f76",
  "67g114/11f111f4fc0144f44d88f8d9ffffff99f99955f555g12/19f19546fcf766f66780f011ffffff08f",
  "c4118f04fccfccdfffffff21ffbfffffff75f55fe5645fffffff31191f31011fa1841fffffff31995f2f00",
  "bff76e7f23003fffffff2f8f1fef4f5f6544dffffff0290012fbe2a5ef4448ad041ffffff77fff70390000",
  "29040g12/02f80266f66683b001ffffff029801aafaaf66f666ffffff0a3a08029cf8ffffff0a5049fffff",
  "f1f13d923110847d64cffffff5755dd02f00a7777ff933559ffffff0218090afc0866766effffff501f005",
  "09e02545444d8dcccffffff5117b1f37622501c48ffffff5915d972fe23767767d8bc88ffffff501d4159f",
  "400545544ffffff3f3333bfbf3fffffff3f7373ffffffbffbbb3f333bffbffbffffff3f37b37ff77f7ff77",
  "fbf3333ffffff3ffbf3fff3337f77f7ffffff01104f40bc434454c599f9d9ffffff9999f98b98cb001041f",
  "fffff99ddd962f663667f77803041ffffff001c5108f049f45445ffffff2054042ffc20645c4f287440fff",
  "fffb9dd9d2f540220fc48g12/22f4826f7766a0f400ffffff205c2f2aff00f45f44g12/039e4246d4448ad",
  "af8ffffff133f91475444f29240ffffff9b999946fd46eefeeeg12/0a18010af022465ff4g108/"]

/-- Packed bitset 1 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask1 : Nat := sunMask% [
  "ffffff99f99f119f115555f5197151ffffff111191115111111159fffffff11f9f13f1337f77f7b33f11ff",
  "ffff11191119ff99555555fffffff474c4f4ffc6f57fc4fc74c4ffffffff75dfffffffff74c4fffffff575",
  "f5f6f4c7f676e6f4f4cffffffff47cc5fcf4d4fcfcccffffff1f5f082f9f086f7f6e4fff4cffffff3f1fb9",
  "0f1f48df9ff9ffffff3f3fbbffffff7f7f7fcf7ffcffffff0f1f1dffff884f5f4cffffff2ff22fffffff44",
  "f66f28ff4fffffff15f3bf01f20f00f24g13/33f31f77f77ff1f31fffffff00feff48f20f66f66fffffff2",
  "51422f19c00655444f95f40ffffff3335b1211100311050ffffff311191abfafaeffeeef574f4ffffff213",
  "80529ff0467f44cffffff049f0fffffff76ff6f0fff6fffffff999f9f5fdf4f889fcfffffff13dfdf13ff9",
  "feeffef80bfffffffff22bfff0fff0f46df4fffffff2f7622ff9d114f54440f7240ffffff5f55910f10100",
  "f10f0ffffff1f11910ff0826f7ff68f3000ffffff0f1a110ffff06f7f66ffffff33373f119f1f75557f1d5",
  "55g13/11111f1f1f5fffffff11519f3ff11f77777ff5775fffffff111g10/7555fffffff0f30f2fffc4fff",
  "55460f504affffff3f11938f988a0f1042ffffffff11934ff6467f77778fbc8affffff3f3b3f0ff0f26f76",
  "67g114/11f111f4fc0144f44d88f8d9ffffff99f99955f555g12/11f19546f4f766f66780f011ffffff00f",
  "c4118f04fccfccdfffffff21ffbfffffff75f55fe5645fffffff31191f31011f21041fffffff31195f2f00",
  "bff76e7f23003fffffff2f8f1fef4f5f6544dffffff0290012fbe2a56f4440ad041ffffff77fff70390000",
  "29040g12/02f00266f66683b001ffffff029801aafaaf66f666ffffff023208029cf8ffffff0a5049fffff",
  "f1f13d923110847564cffffff5755dd02f00a7777ff933559ffffff0218090af40866766effffff501f005",
  "09e02545444d8dcccffffff5117b1737622501448ffffff5115d972f623767767d8bc88ffffff501d4159f",
  "400545544ffffff3f33333fbf3fffffff3f7373ffffffbffbbb3f333bffbffbffffff3f37b37ff77f7ff77",
  "fbf3333ffffff3ffbf3fff3337f77f7ffffff01104f40bc4344544599f9d9ffffff9999f98b98cb001041f",
  "fffff99ddd962f663667f77803041ffffff001c5108f049f45445ffffff2054042ffc2064544f287440fff",
  "fffb9dd9d2f540220f448g12/22f4826f7766a0f400ffffff205c2f2aff00f45f44g12/039e424654448ad",
  "af8ffffff133f91475444f21240ffffff9b999946f546eefeeeg12/0218010af022465ff4g108/"]

/-- Packed bitset 2 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask2 : Nat := sunMask% [
  "fffffffffdg40/bg11/df9g13/bbg10/dfffdfddffdfdfdfdg115/dfdg15/cg65/cfdfffffffdfcfdfdg22",
  "/eefedg22/affbg14/bffbbffffffffbffdfffffffedfffffffeffeffeffffffffbf9fffffffffefffefff",
  "dfeg19/bfbffbffffffff9f99affffbg22/dfffffddfffffdffffff9g17/dg35/bfffffbbffbfffffff8bb",
  "fffffffffeg11/cfffdg12/bg17/dg18/affag14/affafbffffffbfffdbffffffefdfdg19/bfbg15/ddfdg",
  "20/bfbfffffffff9fdfbg91/effffbg16/eg25/dg137/eeffefccfffdg30/9fffdfeefeffffffffcfffddf",
  "fffffdeffefdcfedg15/bg16/edfeg20/ebg11/9f9ffaffaffffffffaffeg20/edfdfffffffffdg10/efef",
  "ffeddg21/efaeg14/efbafffffffffbfdfffffffffdfdg10/effffffffdffff9g12/deddedg22/efffffff",
  "ffdfddfaffebfffffffbbfd9fffffffeffeffffffffefeg163/bffffffffbfbbg14/bg141/bg11/eefeffe",
  "ffdfdg18/befefbg49/cdfddg216/"]

/-- Packed bitset 3 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask3 : Nat := sunMask% [
  "g79/bg14/dffdffdfdfdfdg133/cg75/dfcfffdg22/effedg22/ag30/bffdffffffffdg78/dg31/dfffffd",
  "dg30/dg35/bfffffbbg11/bg160/ddfdg36/bg91/eg47/dg143/cdg34/bfffffeefeg24/efddfeg36/eg38",
  "/bg59/efefffefdg21/efeg15/eg64/defdeg33/dfdffag11/bffdffffffffeffeffffffffeg347/efefff",
  "ffdg21/efeg272/"]

/-- Packed bitset 4 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask4 : Nat := sunMask% [
  "g50/bg28/bg17/dffdfffdfdg209/dfffffdg22/eg29/bg17/bfffffffffbffdg200/bg11/bg161/dg24/b",
  "g337/dffeg15/dg10/effefeg33/effeg20/ebg11/bffffag35/eg23/efefffedg22/efag15/eg12/bg52/",
  "effeg33/dfddfag11/bffddfffffffeffeffffffffeg176/bg15/bg154/efeg27/efeg51/cdfdg217/"]

/-- Packed bitset 5 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask5 : Nat := sunMask% [
  "g62/df9g14/bg17/dffdfdfdfdg209/dfcfdfdg22/eeg25/ag30/bffdg16/effeg53/bfbg11/dfdg109/bb",
  "g11/bg161/dg22/bfbfffffffff9fffbg319/9fffffeefeg29/eg34/dfeg20/ebg11/9f9ffag35/edfdg20",
  "/efefffedg22/efeg15/eg12/bg52/edfeg33/dfdffag11/bbfdffffffffeg11/eg174/bfbg15/bg154/ef",
  "eg27/efeg272/"]

/-- Packed bitset 6 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask6 : Nat := sunMask% [
  "g78/bbg10/dffffffdffdfdfdfdg199/cfffffffffdg28/eg26/bffbg14/bffbfffffffffbffdfffffffed",
  "g190/bbg10/8bg10/eg46/dg18/affag14/affafbg18/eg42/dg135/bg42/dg137/eeffeffcfffdg52/ddf",
  "ffffffeffeffcfedg32/effeg20/eg17/ag11/bffeg20/eg23/efefffeg23/efag15/eg14/dg11/dg38/ed",
  "fedg37/afffbfffffffbffddfffffffeffeffffffffeg346/eefeg26/befeg51/cffdg217/"]

/-- Packed bitset 7 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask7 : Nat := sunMask% [
  "g232/0eg10/6eg34/bg11/7g23/deffff4eg19/dg29/dff4g14/bfbfffffffff9ff5ffffffffdfefff9ffd",
  "fffff6g171/dfdffbffffffffeff9g20/7fffdf4g122/bff3ffffffffdg43/5g12/7ffffffffddg11/7f7g",
  "21/55f7ff5f6eg20/bfdeffffffff199ffff7feff7777g16/7g11/77g121/eff27fff5g39/9f19ffffdfff",
  "ef667f8ff57fffffffcfe5g135/bf2ffff5fffadf6g20/aff4g14/efdfffef67ffbbf5ffffffffede4ffff",
  "ffffeffeg14/b9g10/effeg23/cefffffffffddffaf8feg10/dffffffffedfcffafcdefeffeeg13/8ff06f",
  "ffff7f8ffeeg19/9ff6ffffffff9ffdffaffffffff77f9ffcffffffffcff47f9ff56fcff46g14/bf3g33/b",
  "g11/37bg15/bf7g12/7fff377ff7g16/9bfcffffffff9g23/93g10/ddffffbffffff7f7ffbbf6ffffffffd",
  "5f5ff9ffdffd5f4g18/efdddg27/cfffeg13/efcfefffffeg14/deffffffdefcdfdeg13/bbfeefffffffaf",
  "ffeg19/abfeeffffffffbbfffefffefeffeeg13/e7f67g120/"]

/-- Packed bitset 8 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask8 : Nat := sunMask% [
  "g232/9g83/dg76/bfffffffffbffdg10/eg189/bffffffffeffbg149/bffbffffffffdg371/efeeffbg11/",
  "efedg146/edg22/eg17/eg12/bg11/dg28/bbg10/effeg38/afeg12/dffffffffeffeffffcdg129/bfbg63",
  "/bg184/eg42/deg27/bg11/eg23/eg17/efffffeg17/eg124/"]

/-- Packed bitset 9 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask9 : Nat := sunMask% [
  "g232/3g47/bg11/7g23/deg58/cg225/dfdg11/eg23/7g131/3g143/dfffffffff9d9g29/7g134/eff37g5",
  "5/ef667feg11/dffdg135/bg34/eg23/efeffffbg11/decg27/9g52/efffeg22/dffefcdeg19/cffd6g31/",
  "dff6ffffffffdffdffeffffffff77g16/57fdff56g20/bg47/bg17/bg40/dffdg32/dg11/ddg13/7g14/dd",
  "f5ffdffdg24/eg35/eg13/efffefffffeg14/deg28/bg34/effeeffffffffbffffeg26/77g120/"]

/-- Packed bitset 10 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask10 : Nat := sunMask% [
  "g233/eg11/eg34/bg11/7g23/deffff7eg52/5g14/bg11/bff5g23/6g173/dffbffffffffeffbg20/7ffff",
  "f4g122/bg55/7g12/7g23/7g24/7ffdf7g23/deg17/eg22/7g11/77g121/efff7fff7g51/ef6e7fbfff7ff",
  "fffffdff5g147/df6g20/eff6g14/efffffeff7fffbg11/df7g11/eg14/bbg10/effeg34/ddffafefeg10/",
  "dg11/effafcdefeffeeg13/8g11/cffeg20/9ff6ffffffff9ffdffaffffffff7ffbffdg11/4ff9ffdffcff",
  "4g63/b7g16/bf7g16/37g20/bbg10/bg23/bg12/dg16/bg12/dg11/dg20/eg31/cfffeg13/efefffffffeg",
  "14/defffffffffcdfdeg13/bg11/ag23/ag12/bffffeg26/7g121/"]

/-- Packed bitset 11 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask11 : Nat := sunMask% [
  "g232/bg83/deg58/6g26/9ffdffffffffdfffff9g185/bg32/7g128/bffbg74/ddg109/7g200/9ffdg10/e",
  "dg135/bg34/eg30/bg11/dfdg26/b9g37/eeg13/afffeg10/dg17/deg128/bg35/bg29/bg14/7fff377g13",
  "1/eg31/efffeg13/efffeg20/deffffffdg20/bg35/abg43/7g121/"]

/-- Packed bitset 12 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask12 : Nat := sunMask% [
  "fffffffffddff9fffffffff7ff7ff7g31/95f9g14/bg11/d5ffff9ff9ffddfdg117/dfdg51/7g29/dfffff",
  "ffcfffdfdg11/3ffffffffefe6g26/af2dg14/bfbfffffffffbffdffffffffefefffaf20ffeff6g119/1g5",
  "6/bg11/bg20/4fffff6g119/3ffbg11/dff5g23/5ffffffff9fd9ffff7g34/5f7fffffffff7ff7g10/67ff",
  "dfdg23/d7g10/bffffff6g22/7fffffffff7f67g121/efff7fff7g39/9fd9ffefef7fffffffbg13/efffaf",
  "26fffffcfffffffff7g13/77ffdfcg20/afaf7fffffffb1d9ffag12/bfdffffffffefffffff4f7fedf4g11",
  "/3ffffefffefefffedf6g20/ef26g14/efbg10/bg11/df7g11/6g10/bfffabefefffffffeffeg33/dddffa",
  "fbfeg10/dffffffffeffeffafc8efeffeeg10/5ffcfffffefeeffcffcg20/cfe4ffffffffdffdffeg14/df",
  "fffffffcff4ffdf46ffcff4g27/7ff7g32/3fbg15/bg18/33fff7g11/5d7ffbbdfffff7f7g27/7f7ffffff",
  "fbddfffff7fffffffffbg12/dg11/5f77fffffffffdfffffef6fefe7fffff5g20/8fefeg13/ef6g22/5e7f",
  "fffffffcdf56g216/"]

/-- Packed bitset 13 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask13 : Nat := sunMask% [
  "g61/bdf9g14/bg17/dffdffddfdg201/dfffffffdfffdfdg52/eg27/bffdg16/ecg182/bg11/bg20/dg176",
  "/bffbg326/efeg29/eeg33/dfcg20/efafffffffffb9f9ffag14/dg16/efffedfdg20/efefffedg22/efag",
  "15/eg24/dg40/eg36/dfdffag14/dffffffffeg186/bfbg170/efeg27/efeg41/eg230/"]

/-- Packed bitset 14 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask14 : Nat := sunMask% [
  "g13/dg47/95f9g14/bg11/d5ffff9fffffddfdg171/7g29/dfffffffdfffdg52/bf2dg26/bffdg10/efffb",
  "f34fffff6g188/bg20/6fffff6g122/bg90/7f7g24/7g70/7g11/77g121/efff7g61/bg26/cg27/dfcg20/",
  "efafffffffffb1fdg17/dg16/7fffedfcg20/efffffedf6g20/efeeg39/df7g11/6g14/bbg10/effeg35/d",
  "g17/dffffffffeffeffaffcg20/cfffffefffffdffcg20/dg11/dffdg17/dffffffffcfffffdffeffcff4g",
  "27/7ff7g32/3g36/37fff7g16/bbffffffff7g29/7ffffffffdg16/bg12/dg11/5ff7g17/6feffffffff7g",
  "20/cfefeg38/5e7ffffffffcdf56g216/"]

/-- Packed bitset 15 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask15 : Nat := sunMask% [
  "g10/dff9g47/95f9g14/bg12/5ffffdfffffddfdg201/dfffffffdfffdg13/7g38/afeg27/bffdffffffff",
  "efffffef74ffeff6g119/1g68/bg20/4fffff6g122/bg47/bffbg41/7fffffffff7ff7g10/7g81/7f77g12",
  "1/efff7g61/bg26/eg27/dfcg20/afbf7fffffffb1fdg17/dffffffffefffffff7f7ffdf4g20/efffffedf",
  "6g20/ef6eg39/dg13/6g14/abg10/eg38/dg17/dffffffffeg29/dffffffffeffdffcg32/dffdg17/dffff",
  "ffffdfffffdf7effdff6g27/7ff7g32/bfbg35/7fff7g11/5ffffbbffffff7g29/7fffffffffbg17/bg12/",
  "dg11/5g20/6feg29/cfefeg39/eg230/"]

/-- Packed bitset 16 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask16 : Nat := sunMask% [
  "g13/dg65/bg17/dffdfffdfdg201/dfffffffdfffdfdg22/eg29/bg17/bfffffffffbffdg10/effffffdg1",
  "82/bg11/bg149/bg11/dg359/bffdffefeg66/eg20/efbfffffffffbbfbffag35/eg23/efefffedg22/eff",
  "eg14/eg12/bg11/dg28/bbg10/effeg33/dfdffag14/dffffffffeffeffffffffeg174/bfbg15/bg154/ef",
  "eg27/eg43/efffffffffcdfdg217/"]

/-- Packed bitset 17 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask17 : Nat := sunMask% [
  "g12/9d9fdg19/999f9fffffffbfbg15/bg11/bbg10/9bffffddffdg20/cg25/dg11/eg15/eg11/cg11/efe",
  "fffcg22/afff8g23/bg37/cg11/cfffffffffdg43/9dfbbffffaffaffbeg13/bfffbffffffff9ffdffffff",
  "fa9fefffdg154/99bfdfffffffaeg16/bbg10/88bfffffffffaag33/dg11/dfffffffffdfffffaffag17/a",
  "g11/cg11/8g29/d99f9ffffffffdg19/bg36/dg40/eg29/afffffeg18/eg22/bffdffdg141/cfffdffffff",
  "f9fb9dg37/9ffddfffffffefecffcfeg33/effeffffffffbbfbffffffffebg16/affbffffffffbg17/eg22",
  "/afbfeffffffffefffdg15/bffaefag28/bffdffffffbffbdg26/b9g10/edfedffffffffdffdg10/eg14/a",
  "ffefffffffffbfddfffffffaffffffffddg126/bfbfbg19/bfffbffffbg32/bfbfffffffffbg137/affdef",
  "fffffffcffeg19/befeeg14/effefffffffb9ffdfffffffa8feefffffdg20/bfefffffffffeg11/bffffff",
  "fefffebag15/eg23/afabffffeg116/"]

/-- Packed bitset 18 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask18 : Nat := sunMask% [
  "g66/bg11/bbg10/bbg202/eg11/eg65/bffbg14/bfffbffffffffbg10/abg190/bbg10/abg10/ag65/ag17",
  "/ag23/ag176/eg189/eg65/effeg38/effeg20/eg17/affbffffffffbg76/effag81/effeg38/ag23/ag36",
  "5/eg23/efeg38/eeg107/bffbg121/"]

/-- Packed bitset 19 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask19 : Nat := sunMask% [
  "g187/eg11/efefffeg22/bg65/eg11/eg65/afffeg13/bfffbffffffffbg10/abg191/bg23/ag64/bg17/b",
  "g23/bg30/bffbg184/bg215/eg134/bg35/ag41/bg30/bg11/effeg23/eg14/ag23/eg136/bfffbg61/bg1",
  "1/bg150/effeg20/eg17/eg23/eg29/bg11/eg23/eg41/afbbg121/"]

/-- Packed bitset 20 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask20 : Nat := sunMask% [
  "g50/bg28/bg17/dffdg215/dg86/bffdffffffffdfefffdg185/bg11/bg161/dg323/cfffdg52/ddffffff",
  "feffeg146/eg23/eg30/bg13/dg38/edfedg22/eg14/ag14/ddfffffffeg389/eg43/effffffdg57/bg165",
  "/"]

/-- Packed bitset 21 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask21 : Nat := sunMask% [
  "g187/eg11/eg94/eg11/eg53/bfffbfffffffaffbeg13/bfffbg19/abg191/bg23/bg64/bg17/bg23/bg17",
  "6/eg428/effag81/effeg23/eg14/ag23/ag160/bfffbg49/bg150/eg23/efeg38/eeg107/bffbg121/"]

/-- Packed bitset 22 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask22 : Nat := sunMask% [
  "g216/7fca01ffff08ffffff5fd9f1ffcc447fccf05fcdf0ffeaa25fdf105fcc04dfc8bf5fcc015ff911fff",
  "fffffcf005fc808ffdc01ffffff7fccc55fff4cffffff5fddf5ffccff5fdcf4ffffff5fcfc4dfcfcdffeee",
  "fffeefedfdddd5fed44ffffff5fcf445fdf57ffffff5fcc453ffa111fff19ff890f1f99f1ffffff1faff11",
  "f8d211f88911f8f011fce859f99991fcef11fe901ffffff3faf235f88f11f8c819f88897f880f7fff4c7fc",
  "d4f7f99f1ffec44ff88f87f8d407fccdfff8f98ffffffffccdc7fccf0ffe988ffffffff8ff07f88007f8c0",
  "17f8800g108/bf88991fff383f995fbf99f9ffcc541f89f0ffffff1f8fd01f8f909fcf9cff8c9f9fdf10ff",
  "f911ffffff9f8f987faaf2ffffff1f88143fccf11fff083fc90fffd9f3ffcc441fc8f0ffffffffc8a01fcf",
  "00ffffff9fc89a3fcc00ffe900ffffff5fcf005fdf19ffffff1fc8013fcf153fff3f3fd91fffd9f1ffce54",
  "3feaf21fcd30ffc89f1fcf10ffffff9fd898ffcc1c1fe914ffffff1fcf105fec101fdc11ffffff7f88011f",
  "ff08ffab2f5f9df1ffcf443ffaf21f8d005fccc45fcf441fcd04ffffff3fee223feb00ffffff5fcf445fec",
  "5f1fff011f8cf0ffffcd1fff883f8f8fff9ff1ffcfc41f8ff01fdf989f8ff81f8f803fcf849f9f9c3fefa2",
  "1fef80g12/5f8f801f8f819f8f88ffffff1fff083f894f5fddf5ffcd441f88f41f8df01f8c801f8f00ffdd",
  "159f989affffff3fe900ffffffdf8f005fcc4f9f8c895fccc47fcc4d5ffffd7fcd4fffffffffee665fddf5",
  "5fcd44ffffff5fcff6ffcccdffffff5fcc445fedf4ffffff5fdf44dfdccf5fccf55fcc443f88f1ffffff3f",
  "89ff1f99ffffccff1f88f21fcdf03faaf21ffff11fccf49f88f81fccf13fe9f0ffffff5fdff55ff9f11ffc",
  "f53faaf23f99591fff593f995f1f9df1ffdd551f99ff9f9d511f99d19f9fd99ffddd9f99f91fdf711ff9f1",
  "ffffff1f9f53ff9951ffffff1f99513fbf091fff883ff90f3fbbfbffec4c9fa8f81fbd391fa9883faf0c1f",
  "ee0c9fa898bfec2e1fe908ffffff1faf085fa8085fac291ff808bf8f89dfff88bf898fbfbbfbffdddd9f88",
  "f89f9d999f888f9f8f88bfeeae9f8898ffcccc9ff988ffffff9f8ff8ffffff9ffc89g17/83fc90f1fddf1f",
  "fdf5d1f88f01f8d001f9880ffaf001fdd159f8898ffcc001fff1fffffff9f8f005ff8001f8c01ffffff3f8",
  "8111fff08ffffff1f99f1ffddf51f88f09fad8c1f88841f8f00ffcf04df88985fcc441ff90fffffff1f8f0",
  "05f880f1f8e011f8800"]

/-- Packed bitset 23 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask23 : Nat := sunMask% [
  "g226/9eg36/5ffff67ffff6ffffbfffffff5fff77g10/067fffffffff5g11/cg43/dfffdffffefffffeffd",
  "ffddg13/5fff465fff57g15/b1fdfffffff9f1fdfddg26/3fff37ffdff79ff9ffdfdfff9ffdffffffffbfb",
  "fff5ffbf73fbdf7df999fff9a2g15/99g40/dcdffffcfffffdefffffffff9ff77fbbf77fbd57ff9d07g114",
  "/dfffbfffff5ffffdg48/5g13/dfff9ffffff7fffffffffb37ffdeff9fff9g10/9g26/9fdf8fffffff9fd8",
  "9fffdc4g13/5fdf0f5fff1fffffffdfd91g111/9a0f9fff9fffbf7fdf9dg32/bfdff7g24/dfdf47dfffdff",
  "fffffdfddf7g120/bf9fdfdfddg28/bfaeg23/eg14/dfdfffffffdfddcg112/affffffff7f9fffffbg27/5",
  "ffff7fffeffdf9fffdfdeff7ffff7ffffff5fdff75ffff77ffef7ffbbf7ff9b5fffffdf7f9fffbf9dg28/9",
  "fdfbfffffff99ffffdf7f3ffdf7ffffff3f9f57ffbbf7ffffffffbb7fffbf0f9fff9f3fff9fbffbg26/3fb",
  "f0e3ffffedffcdffffd6e3ffd6effffff3fbf0fdfbb1f7fbc7fdffd0effdfdfffffdeg38/dfdefffffeffd",
  "efffffcdefffdfeg11/eg29/e3fff1fdffdg30/8e3ffff79ff9dffffd6eg12/9fff265ffb17g14/bafffff",
  "fbeffffffbffbg26/3fbf66fffffffffeffffff7fbfff6fffffffbfbfae7fbb3f3fbf77ffffff"]

/-- Packed bitset 24 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask24 : Nat := sunMask% [
  "g226/9eg47/effffbg11/77g22/dg11/cg47/dg17/dg23/dg123/9f7g57/dfdg11/eg15/bfffffbf7g125/",
  "bfffff7g53/5g39/dg49/8fffffffffd99ffffc4g23/7g125/4g11/7g42/7g34/dg135/bg37/beg23/eg14",
  "/dfdg198/7g17/7fffff7ffffffffbf7fffffffffbg47/bfffffff7ffffff7g15/bf7g16/5fffff9fffff9",
  "g35/3g11/dfffff7fffff7g17/5fffbf7g17/deg41/efffffefffffffffcdffffdfeg46/bg35/aefffff7f",
  "ffbffffff6g22/b37g14/bfffffffbg42/6g16/7g21/bb7fffbff7ffffff"]

/-- Packed bitset 25 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask25 : Nat := sunMask% [
  "g275/6ffffbg11/77g10/1g11/5g59/dg35/57g21/b9g47/bg10/9g22/bg11/bdffff999g64/ddg28/bfff",
  "ffd5fffff2g125/7g71/9g16/b3fffdg49/8fffffffffd9bg23/1g15/d91g111/df8g51/dg29/dfdg15/dg",
  "330/eg100/bbffffdbg10/9g37/dfffffffff99g13/7ffffffff9fdffffbg10/bb7g60/eg39/dg60/dffff",
  "ffeg17/eg46/3g35/cffffff7ffffdg23/bg22/bg89/bffffbfffffffff"]

/-- Packed bitset 26 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask26 : Nat := sunMask% [
  "g226/bg48/6ffffbg11/77g10/0eg10/5g59/dg35/46g146/9g41/dfdg11/eg16/bffffff5fff9f0g119/b",
  "fffff7g89/37ffdfffffffbg41/8fffffffffdf9g21/dg17/df1g111/9f8fffffffffbf7g42/7g26/df47g",
  "14/dff7g122/bfffffdg31/aeg23/eg248/bg11/bfffffbg41/bg14/7g26/bg113/dfdffffffeg47/effdg",
  "14/eg11/eg34/3g35/9ffffff7g28/27g20/bfffffffbg42/7g39/bg14/"]

/-- Packed bitset 27 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask27 : Nat := sunMask% [
  "g270/7ffff6ffffbfffffff7fff77g10/17g10/5g59/dg16/ddg17/dg191/dg11/eg12/7fffff7ffff7g13",
  "1/7g53/5g17/9g21/dg45/bfdf8fffffffbfd9bfffdcg18/1f7g127/dfeg51/dg29/dfdg139/bfbg35/bfb",
  "eg23/eg150/7fdg47/dfffffffff7ffff7ffffff7fdff77ffff7g14/db7fffffff7fbg35/9fdfbfffffff9",
  "dg20/3f9f57fffbf7g16/4fffffff3fffbg31/3fff9f3fffffffffdfffff7f7fff6fffffff3fff1fffff3f",
  "7fff7g66/eg10/defffffeg42/3fffbg37/3ffff7bfffdg19/bfffbf7ffff7g15/ag49/eg16/7fffff7g16",
  "/b3fbfbf7fffffff"]

/-- Packed bitset 28 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask28 : Nat := sunMask% [
  "g248/dff9ffdff5ffffabffdffdfffff4ffdfffffff7g15/df1dfffffbffdfcg40/cfcg16/cdffffefffff",
  "fefffdddffff66g10/ddg21/ab9g26/bffdffdfb1fffabfffbfa7ffffcdfff9f9ffdffdffff67ffffffffb",
  "g11/9ccfff989g29/dffff9f9fffdf9g10/9dfffffffffdddfffffdg21/bf7g10/9g141/99f9g14/dfd4g1",
  "4/df5dg14/9f9dfffbf7ffffffff9a1fffddg12/bg11/efffd9g11/bafffdf8fffffffffd99fffddg18/bg",
  "15/d88fffdffdffffffffdg11/dfdg12/7fffbbfffdf95ffffffffd9b9ffdf5dg23/bffdddfffffffffd9a",
  "g21/dg12/d9g17/cg45/ddffffffedg26/9ff9ffdf99ffffffff9f8cffffc4ffdf9g12/7g17/7ffffdfffb",
  "fag220/cfdg26/bcfffffdf9fffff7g11/4fffffafffdfdfffff6g11/7fffff3ffffffffbeffffd9fbffff",
  "ffff9f7fffffffffdfdfff9dffffdddfffbbf3ff9fdfffffdfffd9g13/7ffffffff9f57fffbfbffffffffb",
  "b7g17/3g11/cfffbafffffdb9ffffefffbfbfffff6g11/7fffff6effffffffbf9g10/dffffffcg15/dg11/",
  "dfdfffffffffdfbfffffafffdf9fffffeeffffbaffdfdfffffeeg46/bg11/dffffdg13/bfffff7ffff77ff",
  "ff99ffff7g17/9ffffff7fffcdg10/cg29/8f8fffd9dfffee7ffffccffff45fffffffffd5dffff6g16/bff",
  "ffffefffffff"]

/-- Packed bitset 29 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask29 : Nat := sunMask% [
  "g262/eg12/6g26/df1ffffffbffdfdg59/dg23/66g10/dg22/bbbg46/bfffffdg27/bg11/bfffffbf9g65/",
  "dg28/bg12/bg161/d7g32/df9g15/db1fffdg13/bg29/efffff8fffffffffdfbg23/bg15/df8fffdg11/dg",
  "47/dbfbg32/dg11/dfag53/dg45/dfffffffeg54/6g17/7g28/eg276/efffffbg29/bffffffffbfffffdbg",
  "10/9g32/7ffffdfffffdfffdbg13/7ffffffffbfdffffbfbffffffffbb7g168/eg17/eg46/bg42/7ffff9b",
  "g22/9g66/7g45/bg14/"]

/-- Packed bitset 30 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask30 : Nat := sunMask% [
  "g248/dg53/df3g52/efeg16/efffffeffffffeg183/bg18/9g11/dg28/bg12/9g161/d7g39/bg10/db1fff",
  "dg13/bg29/efffff8g11/bg23/bg15/df8fffdg11/dg48/bg46/dg55/dg45/dfffffffeg27/dg19/cfffff",
  "dg47/eg249/beg25/eg35/bg15/bg43/7g29/7g10/77fffffbfffffffffb7g123/dg37/bg11/bag10/eeg4",
  "6/bg36/7g11/bg22/9g10/eg55/7g45/bg14/"]

/-- Packed bitset 31 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask31 : Nat := sunMask% [
  "g262/bg41/3ffffffbg45/efeg40/66g88/dg82/bg30/dg28/bg12/9g141/dbg18/d7g50/9b1fffdg43/af",
  "ffffafffffffffdfbg23/bg15/dfafffdg11/dg30/bffffffdg10/bfbg29/bg14/dbag53/dg53/eg27/dg1",
  "9/cfffffd7g46/eg250/eg25/eg35/bffffffffbfffffdg11/9g17/dg11/bff3ffffdfffffdg18/7ffffff",
  "ffbfdg15/bf7g123/dg31/efffff9g11/bbg10/eeg83/7ffff77g28/dg52/bg13/7ffffdffffff7g33/bg1",
  "4/"]

/-- Packed bitset 32 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask32 : Nat := sunMask% [
  "g254/dfffffffefffdffffffffeg26/dfbffffffbffdfeg65/eg17/6g34/abbg34/b9fffeffffbfffffffe",
  "g17/eg23/efffb8bg54/dg39/bf7g10/bg159/dg35/dfbffffbg10/db3fffddg12/bg29/efffdg37/bg15/",
  "d8afffdffdffffffffdg83/ddg10/dg37/bg63/dfffffffeg35/bbffffffffbfffffffeeg17/7g26/bfag2",
  "20/dfdg35/9fffff7g11/cg17/6g11/7fffff3ffffffffbefffffbg43/7g29/7g10/77fffbg11/b7g41/b9",
  "ffffefffbfffffffeg17/eeffffffffbfbg10/dg22/dg23/dfbfffffffffdfffffffeg17/eeg46/bg71/bf",
  "fffff7g15/eg36/bffffee7g28/6g16/bffffffefffffff"]

/-- Packed bitset 33 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask33 : Nat := sunMask% [
  "g236/dff7g21/eabffff93ffdf56g26/df0efffafbffff5fffffffffcg17/dg11/defeg16/dfffffffffeg",
  "13/77ffffffffdf46g28/7bffff7fffdff7g21/bb3ffff93ffffdg17/73g26/df9g15/cf6fff9ff7ffffff",
  "ffebg19/bffffffffcfdg11/ebg15/bffffff5fffaf0g119/3aff9f7g15/dbg18/d6ffffffff8f9g11/73f",
  "fffffff9f9eg14/9f16ffcfffffff3fffdf7fffdg25/afffffafffffffffcfbg21/df3g15/cf2fffdfbfff",
  "ff3fffdf3fffdff3g22/bfffffb3g10/bbg22/37fffffbffff7fffffffff8f8fffffbbffffeg35/dfffcfd",
  "g27/dfdfffeg11/8fffffffcfffffffffdfffffdff7ffffffffcg19/c7ffcfd7ffdfdfffffffffefe7g14/",
  "eg11/cfcg15/9f7fffdg11/dbg10/bfffffff93ffff77ffff9bg10/73g22/dfffffffffcfefffffffffcf6",
  "g15/dg20/7g32/df57fffeg10/cf47ffag29/eag11/afbffffffffeffeffebfbg27/bfbffffffffafffff9",
  "fffffff7bff9f7fff9ffbffffffffdg11/bbf3ffffdbffffdfff9bg13/3ffffffff9fdg15/bf77g11/afff",
  "fffffbffbffffffffeag11/bg28/eg14/effeeg25/effeg17/dg19/dfffeffeffcg14/eg11/eg29/bffdf3",
  "ffffff3ffffffffeg14/bffff83ffdf57ffcf9bg22/27fffffbg14/dfffffff3bg21/bg13/7ffff93ffdfd",
  "7g33/bg14/"]

/-- Packed bitset 34 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask34 : Nat := sunMask% [
  "g263/bfffff3ffdff6g28/0efffbffffff5g40/efeg16/dg23/77g10/46g146/9g12/bg19/bffffffffdfd",
  "g11/eg16/bffffff5fffbf0g119/3bffdf7g60/bg26/9f17ffdfffffff3g41/afffffffffdfbg21/dg17/d",
  "f3fffdfffffff3fffdf3fffdg31/b3g10/bbg22/37g10/7g11/cfffffbbffffeg71/dg23/cfffffffffdg3",
  "7/c7ffdff7g16/eg29/eg15/dfffffdg11/dg19/dg11/9bg11/bg171/eg11/afbg47/bffffffffbfffffbf",
  "ffffff7bffffffffbffbg23/7fffffbffffffffbg14/3g26/bg26/bfffffffffag11/bg73/eg20/dg19/df",
  "fffffeffdg14/eg11/eg32/df7g35/d7ffdff7ffdg55/3bg21/bg13/7ffffb3g39/bg14/"]

/-- Packed bitset 35 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask35 : Nat := sunMask% [
  "g236/dff7g23/bffff9ffffffeg28/0eg10/5g40/efeg16/dg23/77g10/46g38/dff7g23/7fffff7ffffdg",
  "17/77g53/7ffffffffebg28/cfdg11/eg16/bffffff7fffaf8g123/9f7g15/dbg18/d6ffffffffcf9g12/b",
  "g26/9f1fffdg13/7g29/efffffafffffffffcfbg21/dg17/cf2fffdg11/dffffffffbg41/bg29/bg14/8fc",
  "g47/dfffffdg53/cg18/7ffffffffdg19/cfffffd7g14/efeg29/eg219/eg30/ag11/bg13/effebg31/bff",
  "ffffffafffff9g11/9f7g15/dg11/bff3g10/dfffdg14/3ffffffff9fdg15/bf7g21/bffbg21/bg76/eg37",
  "/dfffffffffdg14/eg53/7g29/7ffff57ffffdg76/bg13/7ffff9ffffff7g33/bg14/"]

/-- Packed bitset 36 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask36 : Nat := sunMask% [
  "g261/efbffff93ffdffeg28/0efffaffffff5g39/defeg16/dfffffffffeg13/77ffffffffdf46g28/7fff",
  "ff7ffffff7g28/d7ffffdg17/77g44/cf6fffbff7ffffffffebg19/bg22/eg16/bffffff7fffbf0g119/7f",
  "ff9f7g45/9f9g12/bg26/9f17ffdfffffffbfffdf7fffdg31/afffffffffcfbg21/dg17/df7fffdfffffff",
  "3fffdf3fffdff3g28/b3g10/bbg22/37fffffbg16/cfffffbbffffeg35/dfffffdg29/dg23/cg47/c7ffdf",
  "d7g14/efeg15/eg11/dfcg15/df7fffdg12/bg18/d7g22/73g32/efefffffffffcf6g15/dg20/7g32/df57",
  "fffeg16/ag30/eg11/ag10/eg36/bfbffffffffbfffff9g11/df7g15/dg14/7fffffbffffdfff9g14/3g26",
  "/bg14/ag11/bffffffffeag11/bg43/effeeg28/eg37/dfffffffffcg14/eg44/dffffffff7g28/d7ffff5",
  "7ffcfdg45/dfffffff3bg21/bg13/7ffff93g39/bg14/"]

/-- Packed bitset 37 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask37 : Nat := sunMask% [
  "g272/dff6g26/df0eg10/5g40/efeg16/dg23/77g10/46g63/bf7ffffb7g50/df9g34/bg28/dfdg28/bfff",
  "fff7fffbfag123/9f7g15/dbg52/df9g15/9f1fffdg13/7g35/afffffffffdfbg23/3g15/df2fffdfbffff",
  "fffffdf3g47/bbg34/7fffffffff9f8g51/dg47/dfffffffcg27/dg19/c7ffdff7g17/7g28/eg250/ag11/",
  "ag17/bfbg29/bffffffffbfffff9g11/9g17/dg11/bbf3ffffdfffffffffdbg13/7ffffffff9fdg15/bf7g",
  "34/ag11/bg114/dffffffeffdg14/eg46/3g30/bffffcffffff7ffffdbg22/affffffbg45/bg13/7g45/bg",
  "14/"]

/-- Packed bitset 38 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask38 : Nat := sunMask% [
  "g220/03g35/effffeffffffefffff6g10/6fffff77g10/17fffffbffff0g10/dg43/effffcdffffeg10/dd",
  "dffff6g11/d5g21/b33g32/9f39fffeffffbfafffff8dffffffffdefdfffd65ffffffffbf77fff9f1ffbfa",
  "fff988g53/9dg15/dfdg17/7fffbf7ffff7fffffbg113/9g47/dg17/5g17/9ffffbg11/a1fffdcg11/b3g2",
  "8/eefffdf8g15/dcg18/1g15/d80fffdff5ffffffffdg25/36g26/dd5cffff74g10/17ffffffffdd9fffff",
  "ffffdfa9g34/99g16/9dg26/dfddg10/8fffdfffffffeg35/bbffffffffbfb7ffffa6g11/efffff7g20/bf",
  "ffffbfag220/9f5ffffffffb9g25/efffefffffff5fffdf6fffffffffcfdfffff4g11/5fffff3ffffffffb",
  "afffff9fdffffffffb9g22/df57fffff7ff9fddfffdddg15/df5ffffffff9f57fff9f5ffffffffb97fffff",
  "0dfffffffffd3g21/bf3bffffeeffbf9fffffaeg10/6efffd6cffffffffbf1ffff9fffffdbfffff0g17/bg",
  "21/dfbfffffffffdf9fffffaeg10/ccffffecg11/dg10/8g22/9bg30/eg11/7g10/eeg16/9ffffdf7g15/e",
  "g36/bffffee6fffffeg16/7fffff7g16/bffffff2fffffff"]

/-- Packed bitset 39 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask39 : Nat := sunMask% [
  "g220/0g54/6g16/77g10/9g11/5g76/dddg16/d5g22/7g33/df7dg17/dffffffffdffdfffffdg17/7fffff",
  "ffffddg72/dg17/7fffff7ffff7fffffbg113/9g65/7g17/9ffffbg11/b3fffdeg46/dg17/dcg18/1g15/d",
  "91g111/dfag35/9dg17/dg26/dfddg14/dg330/bg10/bg54/efdfffff7g11/5fffff7ffffffffbbfffffbg",
  "10/bg25/dfffffffff9ffffffffdg26/9f57fffbf7ffffffffbb7fffff0g11/bg23/3g29/7ffffd6g11/1g",
  "10/dffffff1g39/dg20/eg11/cfffffcg11/dg34/bg42/7g11/eg16/9ffffff7g15/eg36/bg12/eg16/7ff",
  "fff7g16/bffffff7fffffff"]

/-- Packed bitset 40 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask40 : Nat := sunMask% [
  "g262/eg12/6g10/7fffff77g10/bffffffbffffeg10/dg49/dffffeg10/dfdffff6g12/dg21/bbbg34/bdf",
  "ffeffffbfffffffag12/dffffedg20/bfefffb9bg54/dg35/7fffbf7g10/bg113/bg65/7g17/bffffbg11/",
  "b3fffddg11/bbg29/efffdg17/ddg18/bg15/d9bfffdff5ffffffffdg25/b7g26/df7dg26/ddg10/dg37/b",
  "g17/bg41/efffdfffffffeg35/bbffffffffbfffffffa6g17/7g20/bfffffbfbg220/df5ffffffffbdg43/",
  "6fffffffffdfdfffff6g11/5fffff3ffffffffbffffff9g11/9g22/dffffffff7ffdg37/77fff9g11/b7g4",
  "1/bfffffeg11/ag11/7fffff6g11/3g10/dg24/bg21/dfbfffffffffdfffffffag17/ecg22/eg22/dbg42/",
  "7g28/bffffdf7g15/eg41/ee7g22/7fffff7g16/bffffffefffffff"]

/-- Packed bitset 41 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask41 : Nat := sunMask% [
  "g269/efffff6g10/7fffff77g10/1ffffffbffffdg59/dg16/ddfffff7g11/d7g21/bbg45/bfbg15/dffff",
  "ffdg10/bg11/bfffff999g53/9g36/7fffbf7g10/bg161/dg17/5g17/9g16/b3fffdg47/df8g15/ddg18/9",
  "g15/d98g111/dfag99/dg330/bg10/bg44/6g17/7g11/7fffff3ffffffffbbfffffbg10/bg35/9fdg22/df",
  "7ffffffff9f57fffbf7ffffffffbb7g17/bg35/bg17/7ffffd6g11/1g10/dffffff4g51/dffffffffeg17/",
  "eg46/bg42/7g28/9ffffff7g15/eg49/eg16/7fffff7g16/bg14/"]

/-- Packed bitset 42 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask42 : Nat := sunMask% [
  "g221/bg47/eg22/7g11/9ffffffbffff9g65/eg10/dddffff6g11/d5g22/7g63/dffdffff65g10/77fffff",
  "5ffffefffdfdg90/7fffff7g124/9g65/7g17/9ffffbg11/bbfffdg47/dg17/ddg18/9g15/d99g15/dg25/",
  "b7g26/dd5dffff74g10/17ffffffffddg10/dffdg52/9g27/dfddg10/8fffdg332/5ffffffffbdg53/dfdf",
  "ffff7g11/5fffff3ffffffffbffffffbg10/bbg34/9g35/9ff7fff9g10/b9g42/3g17/ag11/7fffff6g11/",
  "1g10/dbg45/dg11/dg20/dfffffeg11/dg33/9bg71/9ffffdf7g15/eg49/eg16/7fffff7g16/bffffffeff",
  "fffff"]

/-- Packed bitset 43 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask43 : Nat := sunMask% [
  "f46f4ffc4a4ff44f02f45b23f44782f44262fffffff44ffafff602f446f6f4460bfffffff66666f44bf3f6",
  "6222f542f2f44322fccf8ag109/d3f1ffdf202ff2f62fffffffd0712fdf373ff131bff22f2fdf713fd46f6",
  "ff262bffffffff3373fd03f3fd0202fd0202fd4302ff0ff2f42fcffe6262f40f62f63f63fffffff40f72ff",
  "1353f406f2fcf656fe66f6ff464g10/362f60f47f41242fd8afafffffff62f62g110/2f0ffd4a03f50f47f",
  "51303f507f3ff8aabff1313fd03f3fffffff546f7f5464ffffffff7f2e3f54303fffffff52203ff4307ff0",
  "f03g109/53f1ffd5333f77f33fffbbbfffffff51f33fff3f3f513f7fffffff557f7f5171bffffffffbbfbf",
  "77777f55313f5df57fffffff51f13f42f0ffd4202f51f13f41703f40702f51333ff1f13fc8afffffe8af54",
  "7f6fc0e0bg13/c8b8bf403f2f5f35bf44f0ff51f13f42f2fff7f3ff40f22fc1f23f42f67f62ff2ff1f33f4",
  "0ff2fcff22ff4ff6f40f2bfffffff63f66fc8fabf62f22f50f22f44f22fffffff42f0ffc43f3f40f03g14/",
  "02a3ff1313f402f3fcf603ffc6f7ff060bfffffff6a263fc0303f44203f56f47fffffff50f03fcffcffc5f",
  "43f40f43fffffff407c3fff263ff1b53fc8afbfcf647ff46f7f4164bfffffff62267ff3343fffffff5034b",
  "f44347f40f43ff2g11/0f0af45747f40702f40226ff7f57f402f2fcf603f447f7f4ff4ffffffff62262ff0",
  "303fffffff5020ff44302f60f02f42f0ffc4242f40f02ff1f03f6372af41222ff57f7f402f2fffffff446f",
  "6f4f60ffffffff72262f51313f40202f5f202f44b02f40f02f42f2ffc6f0efc3f0af43b0bf467cef4262af",
  "f331bf622fafcf60ffceefef4260bfffffff6226afeb38bf4220ff5220af5638af42f0af72f2ffe6f22f62",
  "f22febbabf66766f6f222ff7777f622f2fef622feeefef6262ffffffff62262ff3333g13/6632ff62ff2ff",
  "fffffc42f2f44ffff413f3f407f3fc8afafff3f3f482f2fcf6f2f4f6f6fc06fbfffffff622f2f443f3fc8a",
  "faf546fff453fff55ff7f46f5ffc6656f66f76f6777ff64756f44676ff5757f4f6f6fcf656f447f6f446ff",
  "fffffff666f6f44fd7f44656ff4656fffffff4cf56f42f0ffffffff40f02ff5747f407f2f40322ff1713f4",
  "12f2fcf612f557f7fc060bfffffff6a266fffffff51333f5f313f66322f70f02f57ffffd7313f59ff3ff73",
  "33f51713ffffffff9b9bf557f7fdf713fffffff517fbg13/51313f51313f7f337f553f3f51f17"]

/-- Packed bitset 44 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask44 : Nat := sunMask% [
  "ffffffffcecfffffaeff7f2fff6fc6fffbg28/579g15/7bf7fff226ff46ffffffaeffdfdeg122/7f6g63/7",
  "7ffffffefffdeffffffdfffdg13/6fffff7g65/5ffffa4ffffeg12/6g117/cf0fffbfffff9fffffbffffff",
  "fbg27/dfdg17/9fffffffffefffffff0fffdf4g118/7ffff7f3fffffbfffffffffbg31/9g15/777g21/5f7",
  "fffffffff6fa7ffffffff7f6fff6f6g60/7g10/2fff7f77g10/bfffdfeeff9fafffefeg33/dg17/bffffff",
  "faeg11/eg15/3f7ffff27g15/bbg16/ecg28/3f7fff207g16/4fffffffff5ff7g14/9fcg24/7ffffffff1f",
  "dg15/3757g15/767ffdf4g21/dg11/bg18/6eg27/bfbfffffffffd7g12/6g10/bffffbg13/efff9bbg29/d",
  "g17/dg10/effffff8g15/7f0fffff6effbfafffefceffbfbg16/7cfffffffff379g15/bf9fffff0ffff6ff",
  "fff7efffff4eg16/67ffbfafffffe7g22/efffffffff3fbg15/3f3g17/2fff7g11/56ffff5fffff97ffffb",
  "ffffffbg17/6feffffffff1g17/73fffffafeffcg11/5g11/76ffff7f76ff777fffdf57ffdg18/6fefffff",
  "fff57g23/6deff56g10/df56g216/"]

/-- Packed bitset 45 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask45 : Nat := sunMask% [
  "g10/dg51/5f9g15/7ff7ffff77ff5fffffffbfffdfdg201/dg11/dg13/6g71/dffffeeffffeg12/6g117/e",
  "fffffbg49/dg27/efffffff6fffff6g131/bg41/9g15/777g21/5f7fffffffff7ff7g10/6g66/7g10/2fff",
  "7f77g119/7fffff7g63/7f7fff667g16/6g27/dfeg24/7ffffffff1fdg15/7757g15/7f7ffdf4g52/6eg39",
  "/d7g12/6g10/bffffbg49/dg17/dg10/effffffbg29/afffffcg35/9g17/dg16/7efffff4g18/7g11/7g32",
  "/bg17/7g23/7g11/5g42/7feffffffffdg17/77fffffffeffcg11/5g12/efffffff6g33/efeg33/6fefff6",
  "g10/dff6g216/"]

/-- Packed bitset 46 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask46 : Nat := sunMask% [
  "fffffffffeefffffeeg45/7g19/7fff666g11/efffffeg124/6g71/efffdeg10/dg19/7g65/5ffffecg17/",
  "6g123/bfffff9g41/dfdg17/dfffffffffefffffff7fffff4g125/7g47/dg16/77g21/df7g11/a7g77/7g1",
  "37/7ffff27g63/7f7fff627g16/6g129/dg31/eg39/dg13/6g10/bffffbg49/dg17/dg10/eg30/eg35/eg1",
  "0/79g17/dfffff1g10/7ffffff4g18/7ffbg41/bg54/eg10/9g32/effffffffdg24/efeffcg11/dg12/eff",
  "ffff76g35/effffffffd7g23/edeffdeg10/df56g216/"]

/-- Packed bitset 47 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask47 : Nat := sunMask% [
  "ffffffffeeeffffffeffffafff7feffffbg28/7fbg15/7ffffff6eeg10/beg128/7g73/efffdeg10/dg13/",
  "eg71/dffffecffffeg12/eg129/9g13/bg27/dfdg17/dfffffffffefffffffbfffffeg118/7ffff7ffffff",
  "fbg41/9g15/77g22/7g14/7g10/efffffeg60/7g10/bg17/bffffffeff9fafffefeg33/dg25/eeg11/eg15",
  "/7f7fffff7g16/bg16/eeg28/7f7fff6e7g16/efffffffff5ff7g14/dfeg24/7g26/7fd7g15/7f7g26/dg3",
  "0/7eg39/d7g12/eg10/bg22/dbbg29/dg17/dg10/effffffbg29/afffffefffffbg29/9g17/dg16/7fffff",
  "fcg18/7ffffafffffe7g22/efffffffff3fbg35/bg15/57g10/9g30/7feffffffff9g17/77fffffffeffcg",
  "11/5g12/6fffffff7g11/7ffdg18/6g35/edffff6g10/dfdg217/"]

/-- Packed bitset 48 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask48 : Nat := sunMask% [
  "g10/dfffffffff7fffff7fd7g32/7g17/7ff7fff77fffdg203/7fffffffefffdfffffffdfffdg13/6g71/d",
  "ffffecffffeg12/6g119/0fffffffff9g41/dfdg35/5fffff6g189/777g21/5f7g11/a7ffffffff7fffff7",
  "f6g60/7g14/7f77g117/bf7fffff7g63/3f7fff647g16/4g129/dg31/eg27/bg11/dg13/6g10/bffffbg13",
  "/eg35/dg17/dg10/effffffdg17/0g17/cg23/eg10/79g17/dfffff4g10/7ffffff4g21/bffffffff7g32/",
  "3g17/3g23/7g12/eg43/effffffffdg17/7bfffffefeffdg11/5g12/efffffff6ff7fffffff7g24/eg33/e",
  "deffdeg10/df56g216/"]

/-- Packed bitset 49 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask49 : Nat := sunMask% [
  "ffefdfffffffffcf6fffff7fffffffffceeg17/dfffdff7ffcfdg23/67g140/eg30/efbffff93ffdff6ffe",
  "fbg11/73g10/0afffeffffff5fffffffffafcfffffffff9f7g28/ef7ffffd6ffffffffcfdg11/62fffffff",
  "f9f46g14/bf66g122/cf6fff9f57ffffffffebag21/dff7g32/eaffffff5fffbf07g119/3ffff7g27/bbf7",
  "g11/7ffdfdg12/bg26/9f17ffefefffff22ffff7fffff73g28/bg36/2fffffbg10/77g10/3fffdf3fffdf7",
  "3g23/3fffff7ffdff7ffdfbbg10/77g10/33fffffbg16/cffffff3ffffag17/ag17/d7fffff7g16/e3g10/",
  "83g16/c7ffffcfffffe7ffcfeg17/eg17/c7ffcff7g14/efeg15/efffffffdfffdfcfffeg11/cf2fffdf57",
  "ffffffffeg14/bffffc7ffcg17/ef63g14/eg11/df8fffefcffffff7ffcf6fffdf77ffffffffdg12/eg47/",
  "eg16/ag30/eg11/afbffffffffeffefffffbg27/bfbffffffffbfffffbg13/7fffbffbg23/7fffffbfffff",
  "fffbg14/3g26/bg14/affffffffbffbffffffffeag11/afbg26/eefbg11/affeeg16/efdffffff6ffef7ff",
  "fff7fffffffffcefeg11/7ffffd6ffeff6ffcg12/ef6ffffffffdfdeg16/76g14/cf6fffdfdg12/effffff",
  "fffef7ffffd6fffff7ffcfdfffffffffef6g23/7g17/b3ffdg32/7ffff93g32/df13fffbg10/df57"]

/-- Packed bitset 50 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask50 : Nat := sunMask% [
  "g14/dfeg15/deg54/67g171/eg30/77g10/aefffeffffffdg52/ef7ffffd6g34/46g16/67g128/9ff7g76/",
  "5fffbf07g124/7g27/bbg16/dfdg39/9f1g11/26g11/7g65/7g28/3fffdf3fffdff7g23/7g14/dg25/bg30",
  "/7ffffag35/dg23/e7g10/87g16/cg11/e7g40/c7g20/efeg23/dg23/3fffdg11/eg19/cg21/ef7g15/eg1",
  "3/ag33/dg12/eg47/eg47/eg11/ag78/7fffbg41/bg14/7g63/ag11/ag28/eeg13/effeg26/6ffff7g15/c",
  "efeg11/7fffff6ffffffffdg12/ef7g10/deg16/76g216/"]

/-- Packed bitset 51 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask51 : Nat := sunMask% [
  "ffffdfffffffffdf7fffff7g29/dfffdfffffdfdg165/eg30/efbffff93ffdffeffffbg23/0efffeffffff",
  "dg11/dg47/d6ffffffffeg13/66ffffffffdf46g140/cf6fffbff7ffffffffebg59/affffff5fffbf0g125",
  "/7g27/bbf7g14/dfdg12/bg26/9f17ffefefffff3fffff7fffff7g29/bg53/7g11/3fffdf3fffdf77g40/b",
  "bg22/37fffffbg16/effffff7ffffag35/d7fffff7g16/e3g10/d7g17/7ffffcffffff7ffcfeg35/c7ffcf",
  "f7g14/efeg15/eg11/dfcg15/df7fffdf5g30/7ffdg19/73g32/efcffffff7ffcf6g15/dg12/eg47/eg16/",
  "ag30/eg11/afbffffffffeg36/bfbffffffffbg19/7g36/bffffffffbg14/3g41/ag11/bfffffffffag11/",
  "bg43/effeeg25/6ffefffffff7fffffffffdg14/7ffffd7ffffffffcg14/6g11/eg32/df7g28/effffffd7",
  "fffff7ffcfdg53/bbffdg32/7ffff93g39/bg10/df57"]

/-- Packed bitset 52 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask52 : Nat := sunMask% [
  "g14/dfffffff7fffffffffdg23/dff7ffdfdg196/efbffffffffdfffffffbg11/73g10/2afffeffffffdg2",
  "1/9f7g28/ef7ffffd6ffffffffeg13/63g10/46g142/6fffbg11/eg23/dff7g40/5fffbf0g125/7g27/bbg",
  "16/dfdg39/9f1g11/32ffff7fffff7g95/3fffff3fffdf7g24/7ffffffffdfffffffbbg22/bg30/7ffffag",
  "17/bg17/dg23/e3g10/83g17/7g11/7g41/7ffeg17/eg17/eg29/dfffffdf5g33/dg19/7g47/6fffdg11/d",
  "g12/eg47/eg47/eg22/effeg64/7g36/bffffffffbg14/7g41/bffffffffbg12/eg11/ag29/efbg11/affe",
  "g26/6g10/7fffffffffcffeg11/7ffffd6ffffffffcg14/7g10/deg16/76g216/"]

/-- Packed bitset 53 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask53 : Nat := sunMask% [
  "g230/eg30/eg13/6ffffbg11/77g10/0efffeffffff5fffffffffefcg47/d7ffffffffeg23/df46g140/cf",
  "ffff9ff7ffffffffeg60/effffff5fffbf0g125/7g27/bbg16/dfdg39/9f1fffefefffff3g41/bg53/7g11",
  "/3fffdf3fffdff7g29/7g10/bg23/bg23/cffffff7ffffag59/e7g10/c7g17/7ffffcffffff7ffcfeg35/c",
  "7fffff7g14/efeg23/dfffdfcg15/df7fffdff7g28/d7g23/7g32/efcfffffffffcfeg15/dg12/eg47/eg4",
  "7/eg11/ag10/eg53/bg13/7fffbg26/7g14/bg14/7g26/bg35/eag11/bg43/effeg17/efdffffffeffeg17",
  "/dg23/effeffcg14/eg11/eg34/7g30/7fffff7fffff7ffeg11/ef6g139/"]

/-- Packed bitset 54 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask54 : Nat := sunMask% [
  "ffffffff6aefffdfaeff7f3fff4fe7fffaefffffffff7ffeg14/df9fffffffff66ffff7ff7fff266ffffff",
  "fff336fffffeg122/7f6fffffffff67g12/7fff66g28/777fff7fffffff6fffdeg28/1f77g26/66f6g32/7",
  "f57fffa46ffdeg10/7f66g122/7ff7ff1fffff5ff7ffefafffffffff6ff7g29/7ffffdfffffffffeffffff",
  "f37ff7f47g122/7f3fffffbg21/33g16/9f9fffffffffbfffff777g21/7f7g10/6a7g10/3ffff76g12/7g4",
  "5/7f7g26/7fbfff3f26ff1f3fff6f67g14/6ff6g14/dg13/67g10/aeffdfffffff7g16/7f7ffff27g15/ea",
  "fffffbffff6f7ffffeg22/667fff7f7fff227g16/efffffffff7ff7ff5f67ffffffffdffffffeefffff77g",
  "11/7g20/66e7ff7f57ffffffffeffffff777g20/dfffffdfdfffffffffefffffff7ffff7ffffffeg21/6f6",
  "fffffdfffffffffdffffff37fffff6g10/3ffff3f3fff5f1fff776fffdbbfffffffff22g18/9g15/775g10",
  "/effffffbg23/eeffff9fff67efffffbfffff3ffffafeffffcfffffffffbf9g17/dfffff3g10/7ffffff6e",
  "g16/67ffbfbfffffe7ffffafffff77g11/7ffffffffbfbfffffffffafefffff77g32/73g10/1fffff67fff",
  "fdg12/3feg14/9g11/afffff77fffffbfeffcg11/dg11/e6f7ffff76ffff7ffff777ffcefeffff77fff7f6",
  "ffffd6ffffffffdg12/6f7fffffffffedeffeeg10/df56g216/"]

/-- Packed bitset 55 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask55 : Nat := sunMask% [
  "ffffffffeaeffffffeffffbfff6feffffbg30/bg22/2eeg10/bg129/7g73/efffdeg31/7g69/ec7fffeg12",
  "/e7g125/7ffbffffffff7ffffbg57/efffffffb7ffffe7g130/bg41/9g54/7g16/eg60/7g28/bffffffeff",
  "bfbfffefeg33/dg25/aeg27/7f7fffff7g16/bg17/eg34/2a7g16/efffffffff7ff7g41/7g45/7f7g58/eg",
  "39/dg13/eg10/bg18/efffdbbg29/9g28/effffffbg24/effffbfff6fefffffbg27/bfbg34/7ffffffeeg1",
  "7/7ffffbfffffe7g23/7ffffffffbfbg51/77g10/3fffff6fffffdg29/9g24/bfeffcg11/dg12/eg22/dg2",
  "9/dg24/edffffeg10/dfdg217/"]

/-- Packed bitset 56 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask56 : Nat := sunMask% [
  "g22/7g238/eg30/7g11/6ffffeg28/df7g28/ef7g39/e46g160/eg57/eg13/cg153/bbg16/9f9g52/ea7g1",
  "0/7g95/bfffff3fffdf7g24/7g40/bg30/7ffffag17/ag41/e7g10/a7g16/eg12/7ffff7g16/eg19/7g20/",
  "eeg16/eg29/dfffffdfdg83/7g17/7fffdg11/dg12/eg47/eg138/6g17/bg18/7ffffffffbfbfffffffffe",
  "feg51/bg24/bg43/effeg26/7ffff7fffff7fffffffffcffeg11/7fffff6ffffffffdg25/deg16/7eg216/"]

/-- Packed bitset 57 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask57 : Nat := sunMask% [
  "g232/6g28/eg30/7g11/6ffffeg28/df7g70/e47fffeg169/7g58/c7g124/bfffffbg21/bbg28/bg44/7g1",
  "0/7g66/7g28/bfffff3fffff7g24/7g40/bg30/7ffff2g17/bg17/eg23/eg11/27g16/eg12/7g41/7g21/e",
  "g46/dg37/eg21/eg24/bffffff6g33/dg60/eg138/eg36/7ffffffffbfbfffffffffafeg51/bg24/bfeg44",
  "/eg24/eg22/dg29/dg24/edfffeg11/dfdg217/"]

/-- Packed bitset 58 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask58 : Nat := sunMask% [
  "ffffffffeeefffffefffff7g65/6eg11/efffffeg184/7g11/effffeg28/df7g70/e47g16/67g128/9g13/",
  "bg57/efffffff77ffff47g124/7g45/9f9g41/7g11/a7g10/7g66/7g28/bfffffffff9g41/dg25/bg30/7f",
  "fff2g17/bg17/eg23/e7g10/27g16/eg12/7g41/7g20/eef7g23/7g26/dg31/eg21/ef6g29/6g33/dg60/e",
  "g142/bg41/bg65/bg53/eg14/effeg24/ef7ffff7fffff7fffffffffdg20/6ffffffffdg12/ef7ffffffff",
  "fedeffeeg12/7eg216/"]

/-- Packed bitset 59 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask59 : Nat := sunMask% [
  "f7fffffffe4ffcdfcfffdff7g28/46f7f7f7f6f7fffffffff6f6fff7fff7f7f666f5defffcd7fefefffeg1",
  "17/a86g45/6f6fff7bg10/377fff3ffffd706fddefefdd75effdff6f7ffeg47/5ffff7g24/5fffdecfffdg",
  "10/7ff6g111/bf6ffffffff59ffffd9g40/5dfdg11/eg14/dffffffff5fff9f0g119/3ff7ff7ffffbg53/b",
  "fff7f77ffffffff5df5ffffffff59f1ff6ff6ffffa06fffffffedff7g28/def7f7f6g25/7d7f7f7ff7ffff",
  "ffff7df17g109/6ff6ffffbf7f6ff27g39/6g15/6f267fff317f7f647f5ff4ffffffff5ff07g110/bg11/b",
  "f2ffcdg28/cff4ff7f7g15/6f67fffb79ffffffff5de4ffffffff69f8fffbfeffffafefc9f9eg37/efefff",
  "eff9g10/bffffffdffffffffdfecefcdfdefebfaef6ff6fffff0efcbf0efcbg28/cff6ffefefffcb79ffff",
  "ffff7f37fffb79ff7b70ff7fe4efdf3defcff0effbf7fffff77ffbf77ffbg41/b7g11/bf7ffb37g21/bg12",
  "/afff5dffffffbg27/dfff6fffffefddg10/7fff6f7fbf7ffdefef5dffffddbfff5dff7ffff7ffffe56fff",
  "f76feg29/dfff6fef7f6fcd7g11/6f6ffffd7fffedeffdefefffffffcdf56g14/bfaeg31/eff76f7f7f7ff",
  "bg22/7f737ffff77g120/"]

/-- Packed bitset 60 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask60 : Nat := sunMask% [
  "g280/bg11/7g15/dfffffffdfffdg55/dg29/5g23/6g128/d9g40/ddfdg11/eg23/5fffdf4g125/7g64/77",
  "g23/7g11/b7g11/7g82/77g119/7feff27g55/ef6e7fff3f7fffffffdg14/4g128/cdg28/cffeg20/eff7g",
  "14/ddg10/effeg10/affffbg49/dg17/dg10/ecffeffdeg16/1ffcff6ffcg29/cffeffffffffdff9g11/7f",
  "ffffdg11/cffdffdffcff4g21/bg41/bg17/bf7g74/dfff7fffffffddg14/7g13/ddg10/ddff7fffffffff",
  "ed7ffff76feg29/dfffeg21/7f6g14/defffffffffcdf56g14/bfeeg31/efffeffffffffbg153/"]

/-- Packed bitset 61 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask61 : Nat := sunMask% [
  "g275/6ffffbg11/77g10/06fffeffffff5g11/eg47/dg33/dfcg131/eg15/9g41/dfdg11/eg23/5fffbf0g",
  "125/7g87/9f1g11/26ffffffffdg31/deg32/dff7g14/df17g112/effffff7ffff2g59/67g10/47g17/7g1",
  "24/6fffdg31/cg51/df8fffffeffffffeffdg78/eg124/bfffffff77ffffffffbg41/bg14/7g26/bg122/e",
  "g41/efffffeffdg14/eg11/eg32/bfag36/efffff7ffbg153/"]

/-- Packed bitset 62 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask62 : Nat := sunMask% [
  "fffffffffe6fffffeg58/6g11/666fffffffff7fefffffeg183/77g11/8ffffefffff75g59/dg34/ecg17/",
  "6g129/9g41/dfdg11/eg23/5fffff4g125/7g87/df5g11/27g11/7g65/7g16/77g119/7ffff2g58/6e7fff",
  "ffffff647g16/4g125/3fffdg31/cg23/7g29/eg10/eg83/efffffffeg26/bg78/7g24/7fffbg41/bg54/b",
  "g77/efeg27/ef7ffff7g36/6ffffffffdg12/6f6fffffffffedefffeg12/76g216/"]

/-- Packed bitset 63 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask63 : Nat := sunMask% [
  "g226/d6g52/bg11/77g17/effffdeg10/eg47/dg29/5g135/bf6g15/bg41/dfdg11/eg23/7g125/3fffff7",
  "g65/7g11/7g23/1fffffffffdg31/dg41/7g132/7ffff2g58/667fff31g11/dg135/bfafffdg31/eg22/ef",
  "fffff9fffffffffdecg17/effffffeff9g67/dg10/edeffdffeg10/6fffff5fffffcg35/6g11/dg11/7fff",
  "ffdg11/5fffffdeffffffffbf7fffffffffbfffffbg41/b7g17/37g87/dg29/dfffffdg19/deg41/efffff",
  "fffdg14/effffdfffffffffdeg28/bfeg36/effffffffbg31/77g120/"]

/-- Packed bitset 64 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask64 : Nat := sunMask% [
  "5a8184ffffff4c0054ffffffcc45ec4804046f0f15ffffff4f0306791315fbbbbf5f11fd4c4464eaaaffd9",
  "311f48520c681f0ffffffffa8b8dfffffff000f4fffffff54565f00044f0081dffffffff4746f11115f99f",
  "fdf2000cf44464f0802ff99f9df04a44f00fffffffff10ff06ffffff22ff36ffffff66ff66f5ff17f0ffbg",
  "13/9dff9fbbffbf02fffec4ff77c4ff6f91ff1788fffef0ff0fffffffccfdccfffffff4ff54g12/64f4447",
  "4f555ffffff44ff465df5d5ddfddd5ffd5d44f465fcf44fdff55544fff6g12/66f66fffffff446454fffff",
  "f44446444444564445dffffff444f465555f5fdddfdce4f4c4fff64c4c4cf555555444644646f6ffffffff",
  "42f25fffffff76ff6fffffffc6fe4f02f14f13f1ffffffff82f06f9bf9dfdffddf33ffdfcefecfffffff13",
  "f15f07f46ff2f2fffffff1f113dffffffff113dfffffffff57dffffff3f113dffffff1f9f3f5f1f3dbf99b",
  "d1ff13f7f55fd9fd33f3f333f1f533d3f117ffffffff8f88fffffff00f81fffffff54fcef40f80f28ff1g1",
  "3/11f99fddfddf4ffc4fffffffccfe4fb9f99f00fbff23f80fffffff44444g19/66666f55555f22627ffff",
  "fff1f430f11711f99d99f02404f64546f91d3ff33733f20431f24f01fffffff8feff4ffffffaf4214fffff",
  "fcf4464cf4044bf5915g12/df5f55ffd9bd8fc00ccf56648fe00f9f71158f42ffbf51fffffffff080fcfff",
  "ffff08036fffffffcc464f2a226f0a015fffffffff31fff9515fdddddf2a32effc464f1991ff9d99dfcfec",
  "cf080g128/8f0816ffffffc44f6cd11115a22af7ffffffc08b16911117bbbbbfffffffe6666691971f911f",
  "f5a04204a0808g115/40f014ffffff004014ffffff6666f6e2e23666667fffffff01c31e11513599dfdd02",
  "401c66677789c99f1f511500435420601fffffff081105ffffff08231fffffff6e7767f8810528011dffff",
  "fff8038f19f315f99d9d0a010fffffff88812f1f1f1508f385a80f0fffffff050f04ffffff052314ffffff",
  "454de4cf898d273337ffffff058b061511159ddd9d27232e6565748dcb8f15151505471465010ffffffffc",
  "ccccffffffffeffefffffffeeeeffcecccfcccddfffffffeffcefffffffdfddffeccccfccdecfdfddffddd",
  "fdfcceffffcccfffffff804006ffffff800016ffffffdddfffc00006a24017fffffff8ab8eb5111f99999f",
  "c2400effffff80820f99999f804206aafaafffffffa02a0cffffffd13917fffffff46c74c82404a06015ff",
  "ffff8023f6ffffffddfdfdc6655cd5757580a00f99b99d806204a0230fffffff"]

/-- Packed bitset 65 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask65 : Nat := sunMask% [
  "5a0184ffffff4c0054ffffff4c45ec4804046f0f15ffffff4f0306791315fbbbbf5f11fd4c4464eaa2ff59",
  "311f48520c681f0ffffffffa8b8dfffffff000f4fffffff54565f00044f0001dffffffff4746f11115f99f",
  "fdf2000cf44464f0802ff99f9df04a44f00fffffffff10ff06ffffff22ff36ffffff66ff66f5ff17f0ffbg",
  "13/9dff9fbbffbf02fffe44ff77c4ff6f11ff1788fffef0ff0fffffffccfdccfffffff4ff54g12/64f4447",
  "4f555ffffff44f74655f5d5ddfddd57f55d44f465f4f44f5ff55544fff6g12/66f66fffffff446454fffff",
  "f44446444444564445dffffff4447465555f5fdddfd464f4c4fff64c4c4cf555555444644646f6ffffffff",
  "42f25fffffff76ff6fffffff46fe4f02f14f13f1ffffffff02f06f9bf9dfdffddf33ffdfcefecfffffff13",
  "f15f07f46ff2f2fffffff1f113dffffffff113dfffffffff57dffffff3f113dffffff1f1f3f5f1f3dbf99b",
  "d1ff13f7f55fd9fd33f3f333f1f533d3f117ffffffff8f88fffffff00f81fffffff54fcef40f80f20ff1g1",
  "3/11f99fddfddf4ffc4fffffffc4fe4fb9f99f00fbff23f80fffffff44444g19/66666f55555f22627ffff",
  "fff1f430f11711f99d99f02404f64546f91d3ff33733f20431f24f01fffffff8f6ff4ffffffaf4214fffff",
  "fcf4464cf4044bf5115g12/df5f55ffd9bd8f400ccf56648fe00f9f71158f42ffbf51fffffffff080fcfff",
  "ffff08036fffffff4c464f2a226f0a015fffffffff31fff9515fdddddf2a32effc464f1911ff9d99dfcfec",
  "cf080g128/8f0016ffffffc44f6cd11115a222f7ffffffc00316911117bbbbbfffffffe6666691971f911f",
  "f5a04204a0008g115/40f014ffffff004014ffffff6666f662623666667fffffff01431e11513599dfdd02",
  "401c66677789c99f1f511500435420601fffffff081105ffffff08231fffffff6e7767f8010528011dffff",
  "fff8038f19f315f99d9d0a010fffffff88812f1f1f1508f385280f0fffffff050f04ffffff052314ffffff",
  "4545e4cf898d273337ffffff0503061511159ddd9d27232e6565748dcb8f15151505471465010ffffffffc",
  "ccccffffffffeffefffffffeeeeffcecccfcccddfffffffeffcefffffffdfddffeccccfccdecfdfddffddd",
  "fdfcceffffcccfffffff804006ffffff800016ffffffdddfffc00006a24017fffffff8ab8eb5111f99999f",
  "c2400effffff80820f99999f804206aafaafffffffa0220cffffffd13117fffffff46474c02404a06015ff",
  "ffff8023f6ffffffddfdfdc6655cd5757580a00f99b99d806204a0230fffffff"]

/-- Packed bitset 66 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask66 : Nat := sunMask% [
  "g121/ag13/7fffffaffff7g11/7g16/3g11/ag11/2g28/bag10/66ff7eg36/22fffeffffffeeg10/aag49/",
  "eff7g11/67ff66g16/7g50/efffeffffff66ff66g18/76ff76g12/eeg11/eg10/e6ffff77ff7g35/eg20/a",
  "ff2g14/3g23/3ffffffff7g22/bg11/7g20/3g17/3g11/bg11/bffbff3g24/afebfffffff76feeffffag32",
  "/6fff7ffffffffeffefffffff6afbff7g35/6f7e6fffffff3f7g27/6f7f7g19/bffb3f3ffbg20/bffffeff",
  "ffffefffeeffffffbfffbg25/eg11/afffeg13/bg26/bg17/ag17/bg30/bg10/efff7f7g128/bffafeffff",
  "ffeffffffffbffbg11/effbg26/bg11/affaeffffbg236/befbbg19/3fffbffffffffaf7bg13/6eff7ffff",
  "fffbfffbfffffff2afbbfffff7g140/effeffffeg15/effeeg13/efffeg19/eg28/bafag17/effbf7g10/a",
  "ffbeg14/7ffeg19/efe7g29/bfffffffff7ff7ffffffbf7fb7ffffffeffff6g14/7f7effffffafffbfffff",
  "ffafffffff7f7fffffff"]

/-- Packed bitset 67 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask67 : Nat := sunMask% [
  "g121/eg65/eg11/eg94/eg11/eg300/bg23/bg82/bg23/bg30/afebffffffffeffeg50/effefffffffeag2",
  "47/bg290/efffeg241/bffbg20/bg53/bbg149/effeg62/eg29/bfag108/bg19/bfffbg37/ag11/ag17/"]

/-- Packed bitset 68 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask68 : Nat := sunMask% [
  "g282/eg11/eg65/7g88/eg48/eg29/7fff7g107/7g181/efff7g19/7ffbff7g47/3f7g29/7f7g19/bfffbg",
  "354/eg318/bg80/bffffff7g235/bg23/bg34/eg22/7g29/bg19/bf7fb7g26/7f7fffffffag11/bg17/"]

/-- Packed bitset 69 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask69 : Nat := sunMask% [
  "g121/eg65/eg11/eg94/eg11/ag65/efffeg212/eg17/bg23/bg82/bg23/bffbffbg24/affbg49/eg12/ef",
  "fefffffffeag109/bg215/eg134/bg23/bg11/eg41/affeeg241/bg23/bfffbg37/bg11/bg174/effeg14/",
  "eg23/eg29/ag35/eg41/eg32/bg19/bfffbfffffffeg29/ag11/bg17/"]

/-- Packed bitset 70 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask70 : Nat := sunMask% [
  "g121/ag65/ag11/ag82/eag10/eeg11/ag190/eeg11/eg10/eeg83/bg23/bg137/efeg50/eg12/effeffff",
  "fffeag52/bg53/bfffbg25/bg23/bfffbg25/eg11/afffeg40/bg290/efffeg241/bffbg20/bg53/bbg245",
  "/bfag128/bfffbg37/ag11/ag17/"]

/-- Packed bitset 71 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask71 : Nat := sunMask% [
  "g220/4g61/eg11/efffffffff9g11/1g11/cg11/5g19/7fff5fffffffeg23/6ff76ffffdffffffd5g21/77",
  "g33/dffdffffff6fffffffdfffffffffefffff6fff65ffffff7fff777ffff56fff6g11/77g71/dg10/77ff",
  "fff7ffff3g119/cfffffffaff87g37/bffb9fffffffefff7fffffffeffeffbfff9fbffbffaff80g55/bfdf",
  "fffffdffffffffefffff6ff76fbfdbffffff3ffffbffaff89g12/dffffffafdag24/37g14/dfdg11/7eeff",
  "764afffffbfff17bfffffffd1g10/dffdffffffffdf7g23/77g14/df9g17/efff9fffffdf9dffffdg340/7",
  "d5ffffffffddg32/eff7feffddffffffffefffffeff7f7fffdffffdfd5fffff7g15/7ffffffff2fbbg24/5",
  "fffffffff9bffbffbdg19/bff9ff3f9f57fffbd5g16/5fffffff3ffb1g19/3fff3fffffff3fffffbffbbg1",
  "1/7f7fff7fbfffff3fff1f3fff1f7ff19g45/dffdg29/effffecg11/dfffffffffccg11/cfffffffbff89g",
  "19/bfff97fffffffffbffbffbg13/effffffbffeffffff9fffffd7g15/eg32/bfffbfffffffafbbfeg16/7",
  "ffff777afbeffbfbfbfbfffbfafb32fffffff"]

/-- Packed bitset 72 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask72 : Nat := sunMask% [
  "g282/eg11/eg65/7g11/eg107/7g17/eg21/77ffffff7fff7g95/77fffff7ffff7g130/eg41/bffffffffe",
  "fff7g10/eg11/bffffff7g79/efff7fbffbg38/bffeg24/bg31/efffeeafffffbg575/bg41/bffbg26/3ff",
  "f77fffbg193/effffeeg42/bfffbg19/bffff7g12/bffbg13/effffffbg16/7g48/bfffbfffffffeffffeg",
  "16/7fffff77afffffbfffffbfffbg13/"]

/-- Packed bitset 73 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask73 : Nat := sunMask% [
  "g220/4g61/eg21/9g11/1g55/eg23/efffeg11/dg23/7g43/6g17/efffff6fff65ffffff7fff77fffff57g",
  "100/7fffff7ffff7g119/dfffffffaffbg50/efff7g13/bfff9fbfffffbffd1g55/bfdg15/eg21/bg31/af",
  "deg24/37g28/7fefff74g10/17bfffffffddg10/dffdg52/dg27/dfddg347/5fffffffffdg32/effffefff",
  "dffffffffefffffeg16/5fffff7g24/3fbbg34/9fffbg38/bg50/7fff3fffffff7fffffffffbg11/7f7fff",
  "7fffffff7fff9f7fffff7ffdbg45/dffdg34/eeg11/dg10/dg19/bff9bg19/bfff97g12/bg33/9ffffff7g",
  "48/bg11/affffeg16/7fffff7g13/bg17/"]

/-- Packed bitset 74 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask74 : Nat := sunMask% [
  "g282/eg21/9g11/9g55/eg39/ddg66/7g17/efffff6fff65ffffff7fff777ffff56g88/dg11/7fffff7fff",
  "f7g127/eff87g49/efff7g17/9ffffbffeffc1g55/bfdg15/eg21/3g31/bffag24/37g28/7fefff74fffff",
  "fbfff37fffffffffdg64/dg29/dfdfffffdg351/dg33/effffeffdfffffffffeg10/7ffffffffdff5fffff",
  "7g24/3fbbg24/dfffffffff9fffbg29/3f9f57fffbd5g24/7g23/7fff3fffffff3fffffbg15/7f7fff7fff",
  "ffff3fff1f3fffff7fffbg45/dffdg35/cg11/dfffffffffcdg19/bffbbg19/bfff97g12/bg33/9fffffd7",
  "g48/bfffbfffffffeffffeg16/7fffff7g13/bfffbfafff3fffffff"]

/-- Packed bitset 75 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask75 : Nat := sunMask% [
  "g282/eg11/eg21/7g79/efffeg97/efffffefff67ffffff7fff77ffffff7fff7g95/77fffff7ffff7g130/",
  "bg50/efff7g28/b3g85/bffbg17/bbg19/bffag24/37g28/7fefff66afffffbfff77fffffffffbg560/bff",
  "bg38/bffbg35/bg198/eeg42/bffag20/bffff7g12/bffbg20/bg16/7g48/bg33/7fffff77ag11/bg17/"]

/-- Packed bitset 76 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask76 : Nat := sunMask% [
  "g280/bf6fffffffff77efffffffff17g10/dg43/7g11/efffcg17/dg10/5ffffffdd7ffff7g158/bf9ffff",
  "fffffbf0g11/dg11/efffffffffbf1fffffffffbf7g127/7fff1g37/7g11/6fff5fffffffeffeffffff9f7",
  "ffbff6fff7g55/bfdf8ffff5ffbfd99f2fdf5f6ff46ffff7ffffffff3ffb5g135/bf7eg20/bf95g14/d5f5",
  "ffddddfffffffff664ffbdffffdfdfffffdg133/afbfbeg18/afbfffffffffefbfbeffffffbfbfbg10/efe",
  "bfbfffffffffbfdf9dg132/6ffffcg18/6g11/6fff3eg10/ddefff9e7ffff7efffff7fff157fff556fff7g",
  "19/3fbg35/bfff7ff7f7ffbg15/bfb3ff3fbf77fffbf7ffbf7g19/6fff9g19/2fbfbfffffff2f9f0fffdff",
  "fffdfdf6fff3f6fff7fafffff3f9f1f3fdf1f6f9f5g24/eg34/ceg16/defffdecg11/dffdfffffdcdg19/a",
  "fff1g19/afff97g10/8efff5ffbff9dfefff5effffffbff7ffbfffbfbffb17g26/bf3g19/bfffbfffffffe",
  "ffff6g16/7ffff77fafb2ffbfbfbfbfff37afb37fffffff"]

/-- Packed bitset 77 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask77 : Nat := sunMask% [
  "g294/eg21/dg55/efffeg37/7ffff7g172/eg45/bf7g131/9g49/6fff7g19/7fffff6g77/6fff7g22/b7g2",
  "15/dg133/affffeg30/eg45/dg241/bfbg35/bg27/bfbg12/bf7ffff7g132/eg35/eg17/eg20/dfffffdcd",
  "g19/bg40/eg17/eg22/77g26/bfbg31/effff6g16/7fffffffafbg17/bf7fffffff"]

/-- Packed bitset 78 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask78 : Nat := sunMask% [
  "g280/bfefffffffff7fefffffffff1g11/dg55/eg21/dg10/dffffffdg165/bg11/bg13/dg11/effffffff",
  "fbfdfffffffffbf7g131/5g49/efff5fffffffefffffffff9g67/bfdffffffdffbfd9bfefdg21/7fff5g13",
  "5/bf7g23/d7g14/dg23/bfffffdfdfffffdg133/ag23/ag11/eg28/ebg15/dg133/eg23/eg11/effffeg12",
  "/eg10/7g11/7fffff7g24/3fbg35/bg11/bg15/bffbff3fbf77fffbf7g24/6fff9g19/3fffbfffffff2g15",
  "/dfefff7f6fff7fafffff3fff1fffff1f6fff7g77/defffdfeg21/cdg19/bfff9g23/97g18/bfffdffffff",
  "effffffbfffffffffbfffffd7g48/bfffbfffffffeffffeg16/7ffff77fafbbffbfbfbfffffbfafb37ffff",
  "fff"]

/-- Packed bitset 79 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask79 : Nat := sunMask% [
  "g280/bg11/77g22/dg59/cg215/cg11/dg11/eg21/bf7g131/3g139/bfdfcfffffffbfd99fbg23/7fff7g1",
  "37/7g58/766g16/dg133/bfbfbg36/eg23/ebg13/dfdg133/7g35/7fff7g11/dfffffff7ffff7g12/7fff5",
  "77fff7g21/bg35/bg11/bg15/bfbg12/bf7g24/7fff9g31/3f9f7fffffffffdfdfffffff7fff7fbg13/df5",
  "f7f9f5g60/eg17/efffffeg42/bg40/effffffbffbfffffffeg21/b37g65/6g24/bfbg13/7fbfb37ffffff",
  "f"]

/-- Packed bitset 80 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask80 : Nat := sunMask% [
  "g280/bfeg11/eg65/7g11/efffeg215/6g47/7g181/efff7g10/eg11/bg74/bffbbfeg23/bffb7g349/bg2",
  "3/bg11/eg11/bg17/bg11/bg245/bg80/bf7g172/eeg17/eg48/bg23/bffff7g29/effffffbg16/7g48/bf",
  "ffbfffffffeffffeg16/7fffffffaffbffffffffbfffbffff37fffffff"]

/-- Packed bitset 81 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask81 : Nat := sunMask% [
  "fefff6fffffffeeffeg22/b7g13/bffbg15/6f66faefffff7fffffff7fff7f7fffffffffeg10/afag22/7g",
  "28/eef7ffffffffaeafffffffffbff77g13/6g35/7g28/e2fffefeffffeeffeff3ff7ffbg17/efffefffff",
  "ffefffeg18/77f7g33/6ffe7g33/7g13/eg48/eeffffffff67fffffff7ff77f7ff7f77ff7ffffffff7fff7",
  "g31/3g47/3ff77f3fff7ffff7g128/afeg20/7bg19/bbfffffffefff7ffffffffefeeffbfbff7bfffffffb",
  "g44/337g15/bbffbffffffff37f7ff6ff7fbbfbffffffffb7ffbf37fb7g12/effffffbffffeg18/bfffb7g",
  "24/afffbfffff66afffafbfff77g31/beg67/bg14/7g443/eg10/beebg21/b77g14/bbfbg26/3f7f77g140",
  "/eg56/effefeeg35/7ffffffbffabg19/bff7f7g12/bffbg12/7effffffbffeaffffbffffff77g13/76g13",
  "/bg19/b777b7g24/ef6f7eff7f77afefbfbffbffbfffbg13/"]

/-- Packed bitset 82 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask82 : Nat := sunMask% [
  "g121/afag22/7g40/aeafffffffffbg82/e2g10/eeg11/bg52/7g137/eeg17/7ff77f7ffff7fff7g98/3ff",
  "ffffff7g128/efeg41/bffffffffefff7ffffffffefeffffffff7bg52/3f7g15/bbffbfffffffff7f7g19/",
  "bfffbf3ffb7g19/bg23/bfffbg25/efffbfffffffafffffbg37/eg82/7g454/befbg38/bbfbg26/3fff7g2",
  "47/bffag20/bg17/bffbg12/7fffffffbg15/7g49/bf7fb7g24/ef7f7fffffffafefffbfffffbfffbg13/"]

/-- Packed bitset 83 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask83 : Nat := sunMask% [
  "g13/efffeg58/77g204/eg11/eeg41/efffeg18/7g36/6ffeg97/efffffffff67fffffff7ff77ffffff7ff",
  "f7g92/3ff77g10/7g128/ag43/bbfffffffefff7g14/bg13/bg81/6ffffbbfbg17/bg20/bffffeg22/b7g3",
  "4/66afffffbfff77g570/bffbg38/bffbg229/effffeeg42/bffbg20/bffff7g12/bffbg13/effffffbg65",
  "/bfffb7g24/efff7effff77afffffbfffffbg17/"]

/-- Packed bitset 84 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask84 : Nat := sunMask% [
  "g282/eg11/eg46/eg18/7g88/eg48/eg21/77ffffff7fff7g95/7g11/7g130/eg41/bffffffffefff7g10/",
  "eg94/7fffffff7fbg15/bfbffbg20/bffffeg18/bfffbg36/eafffffbg575/bffbg38/bffbg26/3fff77g1",
  "97/effffeg43/bffag20/bffff7g12/bffbg13/effffffbg65/bfffbg25/ef7f7fff7f77afffffbfffffbf",
  "ffbg13/"]

/-- Packed bitset 85 in the quad geo1r08neg x certificate. -/
noncomputable def certificateQuadGeo1R08NegXMask85 : Nat := sunMask% [
  "g77/7g16/7fff7f7g152/7g28/effffffeffffeeg64/77f7g36/eg97/eg18/7ff77ffff7f7fff7g44/3g47",
  "/3ff7g11/7g128/ag22/7bg19/bffffffffefff7g19/7g53/73g35/effffbbfbg12/bf77fbg48/bg37/eg4",
  "2/bg83/7g454/bffbg23/7g14/bffbg278/bffbg20/bff7g14/bffbg20/bg65/b7f7bg25/efff7fffff77a",
  "fffffbfffffbfffbg13/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R08NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R08NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R08NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R08NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R08NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R08NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R08NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R08NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R08NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo1R08NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo1R08NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo1R08NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo1R08NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo1R08NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo1R08NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo1R08NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo1R08NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo1R08NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo1R08NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo1R08NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo1R08NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo1R08NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo1R08NegXMask22
private noncomputable def m23 : Nat := certificateQuadGeo1R08NegXMask23
private noncomputable def m24 : Nat := certificateQuadGeo1R08NegXMask24
private noncomputable def m25 : Nat := certificateQuadGeo1R08NegXMask25
private noncomputable def m26 : Nat := certificateQuadGeo1R08NegXMask26
private noncomputable def m27 : Nat := certificateQuadGeo1R08NegXMask27
private noncomputable def m28 : Nat := certificateQuadGeo1R08NegXMask28
private noncomputable def m29 : Nat := certificateQuadGeo1R08NegXMask29
private noncomputable def m30 : Nat := certificateQuadGeo1R08NegXMask30
private noncomputable def m31 : Nat := certificateQuadGeo1R08NegXMask31
private noncomputable def m32 : Nat := certificateQuadGeo1R08NegXMask32
private noncomputable def m33 : Nat := certificateQuadGeo1R08NegXMask33
private noncomputable def m34 : Nat := certificateQuadGeo1R08NegXMask34
private noncomputable def m35 : Nat := certificateQuadGeo1R08NegXMask35
private noncomputable def m36 : Nat := certificateQuadGeo1R08NegXMask36
private noncomputable def m37 : Nat := certificateQuadGeo1R08NegXMask37
private noncomputable def m38 : Nat := certificateQuadGeo1R08NegXMask38
private noncomputable def m39 : Nat := certificateQuadGeo1R08NegXMask39
private noncomputable def m40 : Nat := certificateQuadGeo1R08NegXMask40
private noncomputable def m41 : Nat := certificateQuadGeo1R08NegXMask41
private noncomputable def m42 : Nat := certificateQuadGeo1R08NegXMask42
private noncomputable def m43 : Nat := certificateQuadGeo1R08NegXMask43
private noncomputable def m44 : Nat := certificateQuadGeo1R08NegXMask44
private noncomputable def m45 : Nat := certificateQuadGeo1R08NegXMask45
private noncomputable def m46 : Nat := certificateQuadGeo1R08NegXMask46
private noncomputable def m47 : Nat := certificateQuadGeo1R08NegXMask47
private noncomputable def m48 : Nat := certificateQuadGeo1R08NegXMask48
private noncomputable def m49 : Nat := certificateQuadGeo1R08NegXMask49
private noncomputable def m50 : Nat := certificateQuadGeo1R08NegXMask50
private noncomputable def m51 : Nat := certificateQuadGeo1R08NegXMask51
private noncomputable def m52 : Nat := certificateQuadGeo1R08NegXMask52
private noncomputable def m53 : Nat := certificateQuadGeo1R08NegXMask53
private noncomputable def m54 : Nat := certificateQuadGeo1R08NegXMask54
private noncomputable def m55 : Nat := certificateQuadGeo1R08NegXMask55
private noncomputable def m56 : Nat := certificateQuadGeo1R08NegXMask56
private noncomputable def m57 : Nat := certificateQuadGeo1R08NegXMask57
private noncomputable def m58 : Nat := certificateQuadGeo1R08NegXMask58
private noncomputable def m59 : Nat := certificateQuadGeo1R08NegXMask59
private noncomputable def m60 : Nat := certificateQuadGeo1R08NegXMask60
private noncomputable def m61 : Nat := certificateQuadGeo1R08NegXMask61
private noncomputable def m62 : Nat := certificateQuadGeo1R08NegXMask62
private noncomputable def m63 : Nat := certificateQuadGeo1R08NegXMask63
private noncomputable def m64 : Nat := certificateQuadGeo1R08NegXMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo1R08NegXMask65
private noncomputable def m65 : Nat := certificateQuadGeo1R08NegXMask66
private noncomputable def m66 : Nat := certificateQuadGeo1R08NegXMask67
private noncomputable def m67 : Nat := certificateQuadGeo1R08NegXMask68
private noncomputable def m68 : Nat := certificateQuadGeo1R08NegXMask69
private noncomputable def m69 : Nat := certificateQuadGeo1R08NegXMask70
private noncomputable def m70 : Nat := certificateQuadGeo1R08NegXMask71
private noncomputable def m71 : Nat := certificateQuadGeo1R08NegXMask72
private noncomputable def m72 : Nat := certificateQuadGeo1R08NegXMask73
private noncomputable def m73 : Nat := certificateQuadGeo1R08NegXMask74
private noncomputable def m74 : Nat := certificateQuadGeo1R08NegXMask75
private noncomputable def m75 : Nat := certificateQuadGeo1R08NegXMask76
private noncomputable def m76 : Nat := certificateQuadGeo1R08NegXMask77
private noncomputable def m77 : Nat := certificateQuadGeo1R08NegXMask78
private noncomputable def m78 : Nat := certificateQuadGeo1R08NegXMask79
private noncomputable def m79 : Nat := certificateQuadGeo1R08NegXMask80
private noncomputable def m80 : Nat := certificateQuadGeo1R08NegXMask81
private noncomputable def m81 : Nat := certificateQuadGeo1R08NegXMask82
private noncomputable def m82 : Nat := certificateQuadGeo1R08NegXMask83
private noncomputable def m83 : Nat := certificateQuadGeo1R08NegXMask84
private noncomputable def m84 : Nat := certificateQuadGeo1R08NegXMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [49163, 5504, 5532, 136482, 5546, 5562, 46036, 118846, 5590, 5631, 22081, 49287, 18781, 33730,
    13780, 133, 5637, 29755, 5706, 13822, 140033, 153198, 5772, 33256, 5738, 25561, 5750, 62849,
    18749, 68500, 19543, 5776, 150027, 5814, 5971, 5829, 5945, 5994, 19735, 125303, 1283, 161576,
    1203, 22001, 6149, 6160, 62955, 46765, 6288, 5871, 963, 34040, 72126, 149844, 6585, 6592,
    6287, 148967, 6198, 71531, 136962, 6367, 6553, 167826, 134267, 6314, 6645, 6665, 853, 6186,
    162878, 79203, 6784, 6815, 6709, 6373, 31681, 6819, 165640, 6476, 6677, 6921, 97662, 131041,
    135963, 6703, 14411, 80690, 7674, 7036, 7381, 98092, 14750, 124675, 7062, 15128, 7141, 92769,
    97867, 7578, 111726, 90655, 27001, 168514, 110324, 79194, 18923, 7706, 7369, 97771, 1528,
    61440, 72782, 67655, 73147, 7823, 7487, 15143, 66049, 102205, 105485, 7119, 7135, 7862,
    105818, 70942, 59691, 26531, 177243, 126929, 7235, 20123, 131211, 126926, 8240, 8265, 26324,
    8289, 121780, 7359, 141227, 7718, 7397, 167720, 7769, 51342, 7497, 26474, 73170, 9129, 119831,
    119669, 41131, 8486, 8534, 73342, 8560, 126050, 57134, 36206, 41304, 8869, 98914, 2908, 8920,
    8202, 8208, 7507, 18078, 108983, 7212, 7542, 47755, 8986, 7619, 7642, 7728, 7795, 27058,
    52664, 144484, 8339, 7929, 78402, 8448, 131422, 192402, 9100, 9116, 27110, 119842, 181732,
    9539, 9164, 68555, 129612, 9209, 81547, 18190, 8579, 8607, 63568, 134449, 8016, 9237, 8061,
    131777, 8693, 8778, 155057, 8156, 55010, 139425, 57227, 166692, 47137, 35643, 86839, 2995,
    27352, 8953, 8319, 7418, 7855, 95538, 9519, 7973, 139377, 87528, 3066, 27412, 25341, 8521,
    81327, 120900, 68052, 63541, 41294, 109104, 8672, 9270, 8725, 178507, 8745, 8752, 64196, 9381,
    56910, 8837, 73861, 98417, 20411, 9402, 180295, 2227, 9493, 70957, 150539, 162075, 22987,
    26718, 9177, 8617, 8707, 47917, 64120, 9343, 8831, 9663, 95885, 181756, 9690, 21821, 195872,
    9765, 218296, 9782, 215469, 217467, 48172, 32280, 9804, 96471, 9856, 200980, 220982, 9894,
    174449, 124315, 9952, 9973, 9993, 220599, 177531, 217364, 10177, 130633, 216914, 10249, 10277,
    61659, 136286, 43207, 10415, 88429, 83154, 174509, 83170, 10531, 106813, 10601, 106925, 10649,
    142472, 74025, 10677, 10698, 156295, 207002, 146693, 166988, 178381, 163643, 179956, 176887,
    178385, 160091, 48510, 28221, 217656, 211082, 10741, 10809, 93721, 127364, 10832, 142605,
    136879, 10853, 10864, 222816, 10901, 144593, 168642, 10912, 188408, 186530, 10988, 11002,
    213571, 11024, 205645, 11068, 16353, 104177, 11100, 11126, 11151, 210741, 219814, 167160,
    102877, 11177, 11226, 11248, 148562, 11321, 11337, 11353, 11363, 11417, 11445, 11459, 11481,
    109742, 154828, 89054, 90374, 120396, 207521, 11641, 121084, 75076, 11711, 142925, 160556,
    121089, 11818, 37569, 21890, 221282, 176410, 83922, 133199, 11907, 135925, 216269, 92272,
    11930, 190871, 100231, 37796, 28854, 11961, 191201, 12000, 12031, 220662, 184232, 37872,
    117320, 86033, 12041, 12064, 12101, 12127, 205657, 86425, 12160, 12252, 155238, 18584, 12309,
    171819, 12323, 182599, 110276, 5439, 182661, 12369, 12421, 12457, 201743, 12495, 50200, 12501,
    12528, 12549, 206167, 156955, 12602, 12618, 202690, 210769, 170679, 190417, 12666, 12672,
    84517, 12688]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [108185, 12730, 12739, 12781, 200484, 45421, 12812, 12826, 209620, 12837, 12858, 201810, 143406,
    12873, 12886, 144066, 89713, 12896, 196611, 12943, 12956, 174328, 174732, 13036, 89886, 13097,
    13109, 13148, 167777, 13257, 149262, 221358, 193165, 199611, 84832, 122600, 136824, 167672,
    13414, 13452, 207704, 68494, 181003]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [7, 19384, 17151, 19375, 38711, 17086, 55384, 140018, 5604, 50285, 17258, 17206, 97288, 119,
    19523, 38775, 13748, 21531, 33863, 50821, 130776, 5680, 145739, 25663, 131064, 13660, 329,
    62637, 77860, 313, 52498, 14054, 13866, 84969, 6047, 19811, 14137, 34642, 39170, 24358,
    188760, 19622, 471, 119568, 131089, 84985, 13983, 54221, 150238, 19673, 38824, 1076, 95479,
    1594, 80181, 195794, 14261, 34148, 20169, 878, 19935, 130871, 17653, 7183, 85871, 86185, 7587,
    92386, 198025, 81169, 17980, 130814, 46328, 15520, 150077, 119154, 19861, 149293, 97575,
    86993, 22168, 87429, 92516, 81684, 125912, 80738, 41009, 35556, 137333, 8859, 82096, 76661,
    62033, 25898, 31783, 19903, 81900, 14969, 22757, 51556, 15039, 49800, 14675, 15590, 20538,
    35895, 35908, 20277, 20672, 20698, 90183, 27405, 20748, 27443, 3129, 144808, 15827, 140813,
    47902, 143799, 141207, 73032, 20905, 20922, 20934, 59820, 9359, 41480, 90846, 18348, 162312,
    103905, 60119, 48093, 15974, 181656, 78493, 156018, 112385, 21091, 149444, 189893, 127481,
    177485, 10024, 99489, 206698, 16136, 169425, 173639, 216786, 43299, 79064, 55290, 60641,
    215590, 166966, 216583, 10713, 96017, 160200, 198638, 54329, 123596, 24860, 144302, 182359,
    179808, 119128, 220622, 185648, 21417, 215098, 80153]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [13562, 63, 23515, 13568, 21536, 46070, 17433, 76488, 22031, 91584, 21957, 345, 141057, 17722,
    103768, 161773, 21712, 29820, 22450, 90468, 135053, 177213, 39389, 131008, 168503, 55676,
    25181, 33793, 13701, 95230, 92324, 46308, 154619, 21641, 124970, 46922, 158743, 146094, 2054,
    101613, 92960, 193426, 153355, 161236, 149716, 191383, 215172, 115255, 61707, 130057, 158963,
    75520]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [134820, 13551, 63, 21536, 13562, 13568, 76488, 13740, 50898, 103768, 137015, 55676, 368, 29820,
    14249, 21641, 177213, 97499, 21750, 111758, 13701, 134402, 21712, 168503, 56273, 35410, 95745,
    2054, 78023, 80801, 92960, 14873, 21834, 27743, 158963, 160676]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [13562, 63, 54029, 13568, 364, 21536, 46070, 17433, 5795, 21957, 144, 13740, 22031, 50898,
    161773, 21712, 55676, 29820, 17722, 137015, 22460, 97499, 168503, 21750, 46922, 56020, 54039,
    46308, 177213, 54132, 124970, 1828, 78023, 101613, 92960, 14873, 15446, 193426, 2926, 161236,
    215172, 156314]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [17107, 13562, 13551, 364, 21536, 23515, 13740, 76488, 50898, 29820, 25213, 25272, 170728,
    38862, 22450, 166017, 21641, 168503, 25181, 39389, 95678, 201377, 94760, 56273, 35410, 158743,
    2054, 22885, 193426, 153355, 115343, 125150, 211205, 3845, 211734, 130057, 21339]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [134820, 19384, 13562, 17086, 13551, 17134, 50290, 63, 140018, 49201, 13568, 54029, 21536, 89,
    5604, 13740, 13750, 33960, 13683, 50898, 13763, 17233, 13715, 368, 13916, 14054, 13701, 13833,
    71912, 14928, 14229, 25663, 14249, 161, 13932, 39170, 50535, 13983, 31626, 150238, 56020,
    24358, 34738, 34386, 810, 6047, 17972, 62637, 14137, 61076, 14064, 108902, 14261, 119568,
    17394, 22648, 137015, 24513, 24265, 14108, 1745, 14703, 135876, 2054, 34573, 14527, 71812,
    14575, 2393, 127794, 85871, 15068, 14675, 1743, 57310, 1808, 56273, 15114, 139313, 24476,
    98996, 27405, 141207, 137333, 68687, 14969, 22759, 15039, 81684, 131229, 111758, 129556,
    149010, 46898, 1828, 15635, 7758, 72590, 15663, 82050, 35908, 15260, 3082, 105670, 143723,
    15322, 78023, 143799, 14822, 9359, 14886, 48022, 15932, 186186, 194183, 156018, 220311,
    127479, 27743, 16079, 16101, 85274, 79644, 4526, 24956, 16640, 217279, 170389, 209401, 138977,
    100823, 45438, 108320, 200285, 16853]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [7, 19367, 17151, 50285, 17107, 17091, 17206, 17258, 13880, 38775, 97288, 17337, 80181, 19840,
    86993, 87429, 878, 95479, 177213, 97499, 7183, 7587, 130836, 134402, 188760, 72285, 149293,
    95678, 17786, 95745, 95803, 56836, 153838, 20886, 18256, 24044, 41480, 21834, 48205, 112385,
    60275, 198638, 24938, 44920]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [17091, 32479, 18710, 60420, 32484, 23758, 18681, 822, 120837, 97339, 39243, 17337, 1216, 80181,
    134998, 6063, 134402, 97499, 130836, 76862, 101262, 751, 14639, 161505, 25462, 65880, 62408,
    81820, 34455, 24182, 72285, 71837, 1600, 131149, 141733, 2463, 26438, 144462, 150762, 103993,
    2672, 144513, 18354, 61839, 198050, 21834, 171751, 88718, 128894, 19260, 215783, 170700]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [139293, 18681, 17961, 72001, 822, 101364, 65895, 329, 38775, 39243, 97499, 17337, 21970,
    134402, 52812, 80181, 177213, 86993, 55676, 17350, 130836, 62408, 878, 6063, 76862, 92347,
    130871, 87429, 7587, 95745, 95803, 153838, 38824, 80273, 55981, 101262, 751, 71837, 2432,
    17786, 131389, 15630, 22473, 24579, 202141, 115752, 77336, 103993, 2672, 20886, 20934, 189790,
    214276, 48205, 194379, 57777, 170764, 128894, 215783, 24938, 199891, 108140, 121606]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [19367, 17151, 17091, 17107, 21531, 18710, 60420, 23758, 17250, 17423, 17274, 65895, 120837,
    39243, 97339, 134998, 71976, 1180, 19840, 86993, 87429, 7587, 18256, 18681, 34455, 72285,
    17653, 95678, 67828, 131149, 2463, 26438, 35895, 1909, 150762, 56836, 2672, 20886, 171117,
    41480, 198050, 21834, 60273, 198638]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [134820, 19384, 13551, 17086, 63, 140018, 55384, 49201, 13568, 54029, 21530, 21536, 17423, 5604,
    139293, 13740, 17206, 19523, 17337, 55676, 50898, 329, 13673, 134772, 13715, 145739, 13750,
    17961, 14054, 17237, 130836, 61076, 24358, 24272, 49496, 101364, 38775, 119, 17350, 54039,
    19622, 17980, 1594, 80181, 52498, 38824, 80273, 13983, 34386, 14329, 136436, 62964, 150238,
    177213, 1076, 134402, 24265, 150273, 137015, 101262, 14261, 130871, 97499, 72165, 86993,
    87429, 21712, 21750, 68767, 24307, 56804, 27443, 95803, 150769, 102244, 878, 62637, 14137,
    15520, 54132, 2393, 7587, 125912, 111758, 92386, 17786, 57310, 14703, 1808, 24409, 41009,
    102177, 202475, 166452, 17856, 24579, 24476, 41051, 115752, 27395, 35410, 143723, 20026,
    24664, 35556, 101613, 141207, 73032, 155632, 137333, 92960, 6890, 17653, 15039, 168503, 14675,
    80738, 161730, 2463, 20538, 131389, 1828, 22473, 24422, 24463, 72830, 111775, 202141, 69128,
    77336, 60720, 20672, 95745, 113997, 135876, 105900, 175585, 161201, 35575, 15322, 78023,
    73487, 20934, 14873, 8859, 15446, 189790, 48205, 194379, 149444, 205204, 175810, 189893,
    127481, 110723, 99489, 146592, 202082, 144777, 188846, 205095, 58676, 215785, 24938, 24956,
    208883, 217271, 12587, 210794, 25001, 221699, 45438, 200285, 16823, 217960, 16837, 25072,
    215106]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [7, 19375, 38711, 13562, 97288, 25161, 131064, 50285, 17151, 119568, 17258, 22031, 19815,
    113747, 148477, 188760, 25442, 55981, 23564, 46636, 161773, 96706, 7183, 26216, 77930, 20054,
    25898, 21978, 22460, 119154, 149293, 49800, 85871, 198025, 56273, 103992, 2679, 47902, 41480,
    127245, 112385, 215172, 216583, 160200, 54329]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [13562, 52467, 25161, 368, 14229, 119568, 71912, 820, 14249, 31626, 25442, 13916, 141057, 77860,
    55981, 110191, 55480, 148477, 25248, 49865, 13866, 13833, 20054, 162776, 161, 72001, 25898,
    21970, 34738, 60487, 25222, 751, 753, 14421, 62891, 14969, 127794, 85871, 81684, 131229,
    46898, 1552, 15663, 103993, 148977, 127245, 206238, 170764, 78534, 79644, 16639, 199891,
    157089, 16853]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [52467, 25161, 97288, 5795, 22031, 70766, 19811, 14229, 49254, 820, 23564, 25442, 77930, 20054,
    55981, 110191, 55480, 554, 148477, 25248, 72001, 60487, 6028, 50947, 72337, 162776, 121885,
    41198, 82298, 47902, 161, 141057, 71990, 21978, 145335, 34738, 147784, 25222, 79135, 46636,
    161773, 72377, 753, 773, 149293, 96706, 14969, 49800, 76972, 15663, 73683, 24625, 3129,
    103993, 2679, 2861, 148977, 73797, 103348, 127245, 104093, 78992, 78534, 216583, 54329,
    199891, 19325, 148936]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [7, 19375, 13562, 97288, 17151, 76488, 50285, 131064, 13880, 19811, 14249, 103768, 119568,
    17258, 39170, 25722, 25663, 188760, 368, 5680, 14229, 14421, 7183, 6047, 25898, 21978, 95479,
    113747, 101462, 149293, 85871, 81684, 198025, 2054, 103992, 47902, 59820, 41480, 112385,
    160200, 54329, 179808, 119128, 16703]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [7, 13562, 17151, 19375, 13551, 17107, 17091, 13568, 24167, 50285, 17258, 17206, 364, 97288,
    38775, 89, 13740, 21531, 13748, 46142, 33950, 29820, 23758, 31668, 13763, 38862, 76488, 21574,
    71976, 90775, 25663, 17296, 313, 5884, 39170, 24358, 119, 38824, 61118, 188760, 22569, 14137,
    34455, 471, 13866, 141669, 13701, 61076, 131089, 878, 19840, 119568, 21641, 87429, 57310,
    19786, 22168, 39389, 14996, 67828, 15615, 15948, 46097, 17980, 62033, 25898, 95479, 34386,
    119154, 19861, 19903, 72285, 17653, 86993, 22693, 81684, 162914, 20169, 27405, 35410, 1909,
    19123, 73353, 51220, 15283, 153338, 25213, 34738, 880, 130871, 187393, 95678, 39927, 26125,
    127794, 7587, 14643, 15590, 92386, 72718, 94760, 149010, 145037, 68923, 137481, 27443, 8496,
    159033, 207831, 56836, 8551, 2054, 158194, 124759, 67288, 22885, 20886, 122298, 9359, 18256,
    15868, 41480, 36583, 189576, 162312, 60155, 19173, 198050, 142151, 21834, 112385, 21091,
    177485, 222717, 173639, 211205, 43299, 191522, 116633, 60273, 204987, 198638, 54329, 192664,
    4673, 123596, 122178, 91189, 4939, 107578, 31397, 30550, 123738, 16484, 208619, 119128,
    220622, 21419, 165342, 165611, 209713, 136788, 107846, 16703, 123935]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [23503, 38711, 17086, 19384, 50821, 23513, 140018, 161, 23804, 150238, 53245, 13983, 25181,
    144158, 22450, 113799, 14261, 23788, 122950, 51556, 7183, 198025, 134469, 48093, 3845]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [23503, 17086, 23513, 19384, 13880, 50290, 33960, 17134, 136430, 161, 25472, 144158, 23628,
    1180, 71812, 113799, 17722, 14229, 13983, 31962, 14421, 15017, 47074, 143723, 2672, 26905,
    171117, 186186, 197249, 100437]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [134820, 17086, 38711, 19384, 5604, 50290, 140018, 33960, 21536, 80181, 53245, 14229, 150238,
    14261, 14054, 19811, 62637, 71812, 137333, 8859, 63, 25181, 329, 7183, 14675, 198025, 103992,
    78023, 48205, 215590, 160676]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [23503, 38711, 50290, 17134, 19384, 50821, 136430, 23513, 161, 23804, 25472, 150238, 53245,
    59576, 1180, 5935, 144158, 113799, 23628, 23788, 122950, 31962, 15017, 96952, 198025, 24028,
    101830, 111844, 18301, 66585, 186186, 106407]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [32, 19403, 63, 140018, 17134, 144119, 134141, 18681, 121, 46151, 76465, 89, 70717, 198, 133,
    300, 25462, 313, 281, 13683, 368, 218, 33960, 245, 364, 810, 97684, 924, 56020, 853, 34455,
    1260, 38903, 1187, 1114, 963, 49693, 76763, 125645, 421, 153773, 21652, 534, 554, 432, 492,
    499, 23775, 147800, 85761, 22024, 17387, 101351, 751, 668, 158689, 72337, 61304, 822, 22141,
    54564, 129915, 92347, 104626, 1216, 33975, 569, 25874, 597, 155444, 62889, 62408, 836, 1132,
    1055, 144839, 124700, 149277, 796, 17649, 46308, 61138, 38882, 1203, 1283, 14639, 18974,
    46824, 1727, 34824, 1466, 1478, 1529, 7505, 1337, 26531, 1347, 135105, 178177, 2374, 2393,
    1706, 203495, 19073, 7678, 2417, 147992, 111758, 2432, 1801, 72718, 96637, 1828, 1509, 7393,
    1867, 2508, 81289, 147845, 63385, 109027, 168849, 2522, 95467, 68923, 68553, 1929, 2649,
    85122, 2010, 1600, 18064, 1376, 1398, 2355, 1743, 57310, 3034, 135819, 1488, 20169, 7432,
    115521, 7769, 67866, 18988, 7805, 29979, 181697, 66136, 27031, 32917, 7487, 27058, 144462,
    32943, 27087, 35329, 82050, 195827, 15749, 66298, 8393, 140753, 71605, 155764, 41107, 73276,
    63457, 1872, 2531, 22987, 2607, 2613, 144808, 24664, 148724, 71406, 176813, 2784, 2805, 3164,
    41313, 2131, 2165, 41332, 2892, 2250, 143812, 48050, 105597, 134552, 69101, 8920, 110519,
    41592, 2979, 3295, 2995, 2293, 2309, 2345, 164827, 7194, 85650, 193274, 18153, 217047, 35325,
    145396, 27110, 3082, 2668, 2035, 41828, 2688, 3148, 135729, 96302, 20376, 155812, 2821,
    126184, 144513, 3253, 2908, 134520, 17688, 104737, 8206, 8952, 2320, 63293, 67961, 3089, 2672,
    2707, 158429, 135589, 145940, 31124, 162299, 189576, 9663, 191775, 135366, 9690, 109424,
    196855, 106111, 171729, 211937, 186186, 3401, 57622, 3434, 159766, 3440, 132109, 64630,
    102593, 99268, 3491, 184968, 198209, 3594, 203550, 172152, 99336, 136056, 189929, 3631,
    158564, 71224, 116353, 156094, 3685, 201009, 3717, 204356, 3734, 176151, 78508, 184068,
    153432, 110384, 36690, 208728, 106910, 60955, 3992, 4009, 4017, 160040, 166984, 128797,
    163643, 4106, 4144, 16324, 93721, 144226, 4265, 4278, 4291, 4352, 4377, 4432, 4460, 4570,
    33093, 4604, 11068, 109704, 174557, 91080, 4764, 4796, 4815, 4828, 4860, 160421, 109742,
    155298, 156594, 162345, 218352, 221274, 207521, 172711, 187864, 210447, 62303, 208812, 220645,
    4943, 4960, 4988, 5004, 5008, 75333, 23854, 140883, 214045, 16519, 172878, 133329, 117367,
    118545, 5306, 174286, 222110, 113198, 48900, 89518, 113319, 200847, 5456, 38164, 70199,
    167527, 184327, 108009, 76011, 202687, 38324, 216132, 170389, 108110, 178036, 138971, 25070,
    124938, 65817, 17002, 134104, 199640, 175431, 175958, 78824, 139236, 13475]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-2, -1, -1) (0, 1, 1) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [54029, 46036, 13568, 19384, 5532, 17086, 5562, 50290, 25142, 18710, 33403, 46260, 161, 130727,
    30720, 50873, 13916, 18723, 33248, 25510, 97339, 110608, 134998, 14928, 144, 72129, 101528,
    19735, 120912, 121725, 144167, 13701, 46296, 17972, 154946, 108910, 96724, 14229, 5835, 61076,
    17489, 6815, 113842, 34573, 34738, 24513, 46408, 165629, 39154, 195416, 167895, 17709, 5776,
    17722, 33290, 120837, 81788, 23608, 51076, 6028, 39170, 31626, 6677, 81854, 39389, 6063,
    31681, 14249, 62959, 14496, 134948, 125758, 150238, 46898, 130836, 76862, 17394, 25213,
    150077, 34055, 183463, 105828, 14448, 85871, 141733, 155510, 105311, 30914, 31862, 7062,
    119852, 27405, 9177, 31083, 23565, 71812, 32618, 79306, 129556, 161730, 119066, 15114, 15663,
    36379, 158375, 131436, 150762, 207753, 27193, 86775, 98279, 173840, 14842, 67479, 15520,
    72208, 14969, 14575, 8240, 26298, 8265, 92374, 103829, 193407, 102124, 26438, 73206, 192402,
    22846, 27146, 73707, 119890, 15322, 9312, 32185, 14822, 184868, 183502, 27316, 109051, 55041,
    90824, 73648, 109344, 9634, 48205, 142210, 3475, 151105, 174666, 55124, 189022, 156314,
    182116, 185128, 217656, 28236, 222047, 28403, 93838, 132847, 4490, 209946, 37070, 151862,
    139581, 11353, 148249, 190838, 168157, 28819, 143022, 205869, 138686, 5104, 16533, 133326,
    104293, 197966, 110008, 33647, 217279, 221083, 113474, 138977, 16982, 50267]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [134820, 49163, 17091, 13551, 60420, 33730, 19457, 13833, 5772, 13763, 17337, 17233, 49287,
    13932, 19543, 137070, 71912, 6106, 23521, 140033, 931, 23591, 81719, 168514, 72689, 72622,
    41166, 63527, 8560, 13820, 68500, 5971, 6645, 122650, 81684, 126926, 14703, 9493, 27040,
    98996, 15260, 148052, 143723, 9278, 26841, 51480, 21834, 124994, 218998, 48449, 140186,
    122178, 28854]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [134820, 52467, 72001, 60420, 13562, 31500, 21918, 54254, 86539, 5795, 49287, 97359, 17337,
    118846, 60687, 72306, 76716, 97311, 22593, 126869, 59586, 29820, 134237, 101308, 71875,
    157469, 81632, 81719, 110191, 130548, 25248, 191063, 26463, 31379, 212991, 39683, 34381, 931,
    18831, 111511, 94678, 49540, 7214, 154558, 72689, 101573, 102144, 19006, 26665, 72646, 131825,
    148052, 95821, 66422, 69243, 18233, 54974, 98316, 71097, 218133, 219477, 154766, 183363,
    18468, 205044, 133416, 48967, 213142, 126695]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [134820, 25161, 72001, 13551, 52467, 5795, 33730, 19457, 97311, 54254, 17337, 72314, 25705,
    76716, 81627, 50898, 31257, 9148, 95221, 6745, 87165, 130548, 101262, 86697, 94678, 101308,
    71875, 59586, 157469, 81820, 81632, 72092, 23587, 25222, 110191, 72689, 212991, 103670,
    110159, 39683, 931, 155035, 25248, 191063, 49540, 67852, 168514, 92683, 131825, 162075,
    148052, 105670, 143723, 63527, 153847, 80044, 99110, 98316, 71097, 198042, 214276, 205044,
    133416, 81083, 48967]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [17091, 13551, 32677, 60420, 13562, 21918, 5772, 103670, 13833, 86539, 97359, 71912, 135037,
    49287, 13932, 76834, 130548, 65977, 59586, 33903, 30102, 81646, 23587, 72306, 144158, 22593,
    25958, 31767, 59797, 5631, 29820, 134237, 136430, 6073, 81719, 6106, 25248, 94678, 52530,
    80316, 150495, 112021, 141856, 212991, 66422, 157469, 68500, 90775, 31909, 47201, 49540,
    81684, 26174, 154558, 168514, 102144, 98660, 26463, 72646, 41166, 143723, 18233, 51851, 8725,
    112113, 216444, 21834, 218133, 154766, 183363, 109627, 210724, 28854, 12545, 108764]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [134820, 46036, 31500, 60420, 25142, 13562, 24163, 103670, 118846, 61000, 5631, 134996, 79,
    126869, 59586, 31567, 5803, 17512, 13916, 33256, 86539, 21918, 110616, 144167, 13740, 71875,
    30720, 33903, 34103, 153755, 18781, 153211, 130548, 165792, 31626, 109, 29723, 50337, 101528,
    111511, 108910, 101308, 97318, 97359, 157469, 14496, 62813, 87197, 26030, 80690, 5776, 18930,
    120837, 25248, 60437, 39099, 14249, 76628, 97653, 61023, 29820, 67578, 46296, 81632, 81719,
    155035, 134948, 125296, 1576, 60687, 25705, 32702, 97413, 87172, 191063, 56655, 34381, 31048,
    5835, 13966, 5938, 19591, 72306, 22593, 94678, 19847, 14448, 26174, 137262, 154558, 155512,
    56443, 178170, 77317, 110826, 109289, 31909, 97647, 55451, 17394, 1022, 76867, 30803, 38971,
    55981, 94745, 105394, 49540, 105286, 79230, 150446, 102059, 53117, 80258, 56611, 14732, 32894,
    35798, 102144, 26463, 31862, 31760, 115860, 131825, 15260, 114849, 120068, 135345, 121868,
    158375, 59797, 9177, 23040, 23064, 171707, 95821, 42181, 30102, 6049, 33290, 76848, 67782,
    62959, 145282, 7214, 39966, 135253, 191322, 21750, 7623, 191942, 162918, 207592, 193407,
    80316, 79290, 103791, 136141, 90951, 24438, 80780, 72743, 19006, 26665, 72646, 18140, 169032,
    49837, 7497, 128422, 99007, 59944, 135143, 73206, 115744, 111977, 68010, 141856, 165384,
    68934, 60074, 27176, 99052, 57332, 105973, 57358, 66422, 150789, 69243, 18233, 98279, 63708,
    172009, 98316, 106071, 198034, 145372, 159094, 27541, 216444, 21095, 218032, 191436, 106260,
    159910, 127039, 36628, 16214, 132545, 79601, 55622, 209930, 168608, 149754, 128782, 28172,
    48449, 74141, 164971, 74249, 205760, 132847, 206792, 74956, 196557, 221820, 221305, 209681,
    210047, 167360, 148249, 168157, 135931, 175230, 123744, 12064, 120548, 48967, 126695, 113404,
    177956, 113430]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [54029, 5532, 17086, 25161, 52467, 72001, 103363, 17337, 18710, 97311, 144, 54254, 76488, 55643,
    39563, 76716, 161, 38791, 31083, 55464, 46408, 165629, 14928, 34525, 150238, 85846, 110336,
    78092, 161826, 31379, 131436, 33403, 134237, 878, 931, 97562, 39170, 30824, 34136, 81854,
    111558, 72328, 31853, 8265, 161730, 15114, 35345, 150762, 99036, 71097, 48205, 219477, 156314,
    154766, 142645, 109801, 205044]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [13540, 54029, 25161, 17086, 52467, 72001, 103363, 33737, 97311, 17337, 18710, 46238, 55643,
    54254, 62765, 72094, 34570, 62976, 25632, 101475, 61868, 55464, 79026, 33997, 110336, 76716,
    101331, 5706, 46445, 33535, 49474, 20067, 124731, 36077, 134237, 46538, 931, 97562, 46475,
    30824, 62995, 111558, 213652, 31853, 78092, 188919, 119723, 39927, 35095, 98576, 135799,
    47329, 22778, 15166, 63420, 20296, 41166, 98716, 35526, 82420, 154766, 190838, 31406, 205044]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [54029, 25161, 17086, 52467, 25489, 72001, 18710, 97311, 17337, 144, 55643, 54254, 13848, 71986,
    72094, 39563, 33997, 110201, 110336, 76716, 61868, 38791, 5706, 46408, 165629, 122776, 31853,
    101331, 46475, 79026, 20067, 213652, 31379, 131436, 78898, 78152, 78124, 81820, 878, 931,
    97562, 49474, 38990, 110191, 30824, 85846, 124731, 35095, 8265, 98576, 15166, 219761, 51459,
    80806, 40797, 71097, 48205, 88475, 156295, 156314, 142645, 83468, 75020, 211353, 109801,
    80998, 133199, 205044, 202625, 65078, 182806]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [5581, 5532, 17106, 52467, 103363, 60857, 46238, 33737, 76488, 18710, 33403, 68500, 38791,
    33880, 131089, 101475, 134237, 55464, 85846, 101331, 14928, 20067, 78092, 144857, 22954,
    60620, 36077, 57134, 78898, 31083, 62995, 119723, 39927, 51278, 147889, 46872, 120895, 72799,
    15114, 15166, 35345, 20296, 131890, 181800, 55272, 169933, 170032, 197117, 60381]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [134820, 54029, 25161, 52467, 17086, 18710, 72001, 17337, 5803, 97311, 161, 94629, 134996,
    55643, 24163, 144, 5706, 59586, 97318, 97359, 50898, 19457, 17709, 118846, 121725, 81627,
    29723, 130548, 103670, 13916, 6761, 165794, 33997, 120912, 54254, 31257, 25705, 30742, 110201,
    6476, 31626, 6677, 23608, 150238, 109, 71875, 101530, 110191, 25248, 94678, 101308, 158363,
    157469, 46296, 878, 81632, 113842, 153211, 72314, 154946, 39310, 76716, 111511, 34525, 14496,
    134948, 62813, 39170, 39563, 72328, 31048, 38990, 50955, 6454, 122776, 191063, 26030, 50836,
    95221, 81820, 97562, 33290, 76848, 1022, 13966, 25222, 6028, 81719, 46408, 71812, 87172,
    130859, 59691, 122859, 135253, 72689, 34381, 55451, 30803, 150077, 110336, 14554, 39966,
    70840, 128445, 110776, 14448, 32745, 103829, 103791, 14732, 32894, 102144, 31379, 31862,
    109100, 148052, 131436, 165386, 207753, 54783, 212991, 17894, 15338, 40829, 98316, 33903,
    39683, 130836, 78152, 14229, 931, 6049, 67782, 72208, 155035, 154647, 145785, 49540, 7212,
    192187, 8265, 96332, 102093, 105311, 183753, 105322, 159443, 19006, 98127, 26665, 169032,
    49837, 141549, 7870, 98688, 92683, 59944, 131825, 15260, 57070, 9046, 73707, 95565, 99110,
    72946, 15847, 124625, 157547, 54974, 26874, 40797, 109344, 82645, 71097, 198042, 189604,
    116022, 190931, 222775, 48205, 106260, 209115, 126332, 146366, 197840, 99354, 158111, 3669,
    88178, 64815, 156295, 156314, 182116, 183363, 166198, 77590, 132839, 83468, 85321, 198609,
    104177, 28516, 196557, 144327, 221820, 196983, 167348, 11695, 148249, 176394, 133199, 86969,
    5144, 175230, 123744, 205044, 133416, 16590, 12064, 81083, 48967, 182806]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [46036, 13551, 25142, 13848, 33730, 46260, 19541, 130727, 97339, 46142, 72092, 5776, 14249,
    5637, 33403, 18849, 62955, 196643, 30720, 46467, 34738, 62987, 24515, 6106, 101262, 157454,
    79230, 76972, 77036, 192402, 9148, 9177, 17972, 6745, 31083, 5835, 147784, 15520, 39643,
    14421, 14969, 22473, 35345, 35374, 73206, 56755, 162075, 105670, 150762, 119890, 51459,
    137227, 192422, 106093, 214276, 121906, 75020, 94395, 136553, 24956, 75488, 217279, 202625]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [13562, 25142, 31502, 13848, 67578, 25489, 78898, 5776, 31853, 30720, 72092, 153755, 144167,
    62955, 18849, 79026, 24378, 219761, 71986, 33256, 97647, 46475, 25687, 32702, 60457, 79230,
    77036, 9148, 110826, 121376, 49474, 1576, 5938, 60687, 187382, 120837, 51053, 6106, 87197,
    191322, 98576, 150450, 155510, 34850, 162918, 24438, 72646, 18142, 99007, 35374, 135143,
    73206, 109008, 93065, 119890, 51459, 104006, 77443, 192422, 214276, 198158, 172120, 211885,
    137981, 219009, 88475, 149754, 107042, 121906, 75020, 75488, 202625, 65078, 126695]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [13848, 19541, 25489, 20052, 5637, 46142, 72092, 95242, 18849, 6745, 19733, 22438, 31083, 24378,
    71986, 46475, 49474, 34738, 62987, 147784, 15534, 1594, 6106, 157454, 76972, 86798, 77036,
    105465, 9148, 110818, 137227, 78124, 23564, 5938, 101262, 14969, 124731, 101507, 191322,
    105286, 131211, 92453, 46852, 1789, 22473, 68801, 99007, 98229, 35374, 162075, 93065, 51459,
    3182, 105750, 134973, 137207, 104006, 146102, 106093, 214276, 211885, 106335, 88475, 149754,
    107042, 161630, 43935, 93936, 121906, 75020, 44256, 221305, 94395, 136553, 217279, 202625,
    65078]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [46036, 60420, 13562, 31500, 25142, 46260, 153755, 46142, 5631, 14249, 33403, 33256, 144167,
    5776, 39099, 34738, 62959, 97647, 17394, 46475, 55464, 60457, 81854, 79230, 26463, 7062, 9177,
    30720, 18831, 31083, 5835, 1576, 5938, 60687, 120837, 32702, 105394, 155510, 162918, 193407,
    101573, 24438, 72646, 15114, 35345, 135143, 73206, 150762, 119890, 18233, 106093, 219477,
    149754, 120396, 221305, 209681, 211351, 190838, 168157, 178999, 75488, 126695]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [134820, 46036, 31500, 5532, 17106, 18710, 60420, 13562, 25142, 24167, 103363, 5631, 5803,
    126869, 33403, 59586, 134996, 68500, 76488, 31567, 97359, 21918, 110616, 86539, 33256, 25510,
    30720, 134237, 18930, 72129, 29820, 33903, 153755, 130548, 165792, 144167, 108902, 131089,
    13701, 55464, 60687, 81719, 65977, 33880, 46384, 46296, 120837, 6673, 101308, 101528, 14928,
    31083, 72306, 25248, 85100, 5776, 5835, 62847, 22593, 80690, 110826, 81646, 76848, 6073,
    19591, 25628, 105193, 105828, 155512, 178170, 35345, 144857, 22954, 141856, 59797, 27174,
    109289, 24511, 67578, 31909, 25898, 33290, 17394, 18831, 31048, 62959, 94745, 105394, 49540,
    161826, 105286, 81684, 143686, 8240, 26174, 102059, 53117, 56443, 162918, 147889, 80316,
    136141, 103851, 102144, 59944, 131825, 109015, 8401, 114849, 9116, 41166, 9177, 68934, 171707,
    36048, 95821, 57134, 36542, 172009, 30102, 25213, 76867, 34136, 47201, 119723, 39927, 63275,
    101556, 51278, 32005, 105601, 131326, 2407, 161730, 193407, 119658, 90951, 24438, 26463,
    26665, 72646, 15114, 169032, 98165, 7889, 73206, 141609, 63428, 135689, 165384, 180304,
    150762, 207753, 212991, 119894, 162256, 69243, 18233, 9312, 15373, 61602, 216444, 163275,
    142210, 9981, 218032, 165521, 132547, 186789, 95009, 157732, 209930, 116682, 219477, 156314,
    36884, 74141, 109627, 164971, 142550, 28319, 161319, 43706, 93838, 132847, 199825, 210724,
    169933, 196559, 216334, 207921, 109801, 167360, 205100, 148251, 194197, 78890, 185607, 120528,
    213142, 126695, 147460, 127637, 60381, 65210, 193172, 213636]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [5562, 25498, 50290, 19384, 60857, 46260, 17709, 13916, 126837, 103670, 13932, 39170, 31626,
    144158, 144948, 39152, 13568, 135037, 76834, 144, 161, 157469, 5772, 34573, 24513, 14297,
    111558, 31862, 120895, 7062, 7497, 36379, 14229, 23587, 150238, 51076, 14575, 14448, 85871,
    51287, 105624, 22798, 61505, 8672, 8725, 213555, 135925, 12545, 138977]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [5581, 79, 60857, 126837, 38791, 31626, 13928, 61000, 134948, 76628, 34381, 55451, 101475,
    18781, 60437, 61023, 135037, 39099, 155035, 62813, 125296, 85846, 97653, 157469, 76834, 31923,
    20067, 120895, 15260, 60620, 36077, 97647, 97413, 139912, 191063, 191322, 14448, 165215,
    159067, 51287, 207584, 31760, 18140, 7497, 135143, 115744, 105973, 131890, 191436, 106262,
    55272, 203356, 142621, 142645, 203599, 135931, 170032, 198403, 113430]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [54029, 17086, 5562, 19384, 50290, 46260, 79, 13916, 71875, 31626, 144, 103670, 134948, 39170,
    39154, 60437, 61023, 34381, 155035, 165629, 111558, 161, 17709, 157469, 13928, 135037, 97647,
    14496, 31862, 7062, 24513, 150238, 51076, 14575, 59691, 191322, 14448, 85871, 21750, 207584,
    15260, 48205, 48449, 217547, 135931, 138686, 48967, 138977]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [25498, 50290, 19384, 60857, 155358, 126837, 46203, 13928, 161, 84962, 144158, 144948, 39152,
    49881, 60518, 18783, 60437, 61023, 135037, 76834, 62927, 49703, 62793, 150238, 97653, 6198,
    56781, 5772, 24513, 62825, 111558, 120851, 139912, 126137, 63846, 114865, 3108, 60620, 36077,
    31923, 61093, 19747, 191322, 85871, 165215, 51287, 105624, 120895, 20296, 178132, 30237,
    181756, 127238, 36652, 28346, 142621, 23190, 213555, 211366, 125155, 135925, 12545, 222443,
    143291, 68377]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [134820, 52467, 63, 13551, 140018, 54029, 25161, 32479, 18781, 97311, 5637, 109, 46142, 17337,
    161, 72001, 118846, 50836, 17709, 33730, 46260, 50898, 13916, 19457, 59576, 14229, 62408,
    113842, 17385, 87165, 5814, 137015, 34386, 147784, 25222, 15534, 5971, 6028, 24265, 171665,
    6233, 46408, 39243, 34087, 120912, 101262, 25234, 167908, 72165, 76716, 97686, 6745, 14527,
    150238, 14261, 61176, 101308, 81820, 76862, 33235, 101395, 86697, 24272, 103727, 130836, 6890,
    54221, 6783, 72328, 753, 773, 853, 134402, 207104, 55981, 110191, 55480, 6476, 23608, 6677,
    13983, 33584, 931, 34738, 31083, 40027, 26141, 72622, 51334, 77036, 193186, 7870, 24476,
    14969, 71837, 7507, 18064, 1347, 135253, 110780, 92664, 72716, 164717, 18923, 136141, 81932,
    14750, 102124, 1867, 68767, 72743, 77264, 181697, 18153, 15141, 32943, 109062, 73683, 35410,
    9148, 9539, 113997, 25341, 165405, 63527, 115978, 92733, 148977, 15336, 137227, 60883, 40397,
    92769, 7212, 8984, 79245, 96315, 78277, 14675, 8265, 111758, 96332, 2432, 1745, 171967,
    161730, 14703, 2463, 8311, 72689, 1828, 32894, 137265, 15630, 178478, 15663, 217047, 41676,
    202141, 41051, 35329, 60720, 87528, 162075, 148052, 27146, 66380, 36017, 166583, 207753,
    162134, 92885, 186649, 131777, 41304, 2165, 15322, 124625, 145966, 157547, 66485, 141265,
    87600, 92919, 40797, 118245, 51480, 79530, 14873, 98347, 64240, 27502, 101931, 171214, 85199,
    73884, 24761, 27292, 57225, 61544, 134804, 7274, 192187, 147992, 3034, 207592, 166379, 150470,
    59944, 137584, 15260, 8380, 145396, 41131, 73707, 159025, 122171, 103993, 82552, 95565,
    195260, 78454, 30037, 80044, 3253, 20949, 8776, 137333, 15888, 87827, 173893, 32548, 77248,
    150721, 82176, 8448, 20309, 120900, 72942, 8617, 40829, 50499, 8812, 131906, 9727, 208463,
    64384, 214276, 48205, 218817, 21095, 205204, 99224, 166776, 174666, 209097, 151135, 209115,
    159910, 197285, 198234, 169274, 118276, 222731, 3605, 158564, 156094, 169308, 21143, 204351,
    213677, 99414, 99445, 217366, 112422, 210454, 218660, 169399, 78534, 182116, 115360, 74170,
    4098, 78550, 4432, 198314, 136719, 187799, 213980, 123478, 74378, 74432, 104896, 102839,
    172541, 74501, 169724, 48539, 158477, 102885, 178922, 192711, 158681, 183015, 96182, 74917,
    11597, 171374, 194716, 162345, 221820, 220452, 115392, 75045, 62303, 144625, 118492, 115422,
    122178, 201671, 149054, 157924, 147051, 11885, 182393, 220519, 16505, 182437, 94395, 140549,
    16544, 164142, 178999, 215783, 16564, 44718, 5295, 211447, 24956, 80101, 197117, 38164,
    222737, 60381, 138948, 202690, 199891, 114596, 12652, 121141, 84549, 200620, 117657, 221699,
    124938, 200484, 38420, 108320, 117691, 143514, 200285, 16823, 84676, 222753, 217960, 12943,
    111168, 205465, 29444, 206467, 189657, 152826, 157288, 164584, 200681, 152905, 105125, 157327,
    221361, 164642, 222477, 168280]
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-2, 1, -1) (0, 1, 1) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [32, 13568, 55384, 19384, 21530, 17086, 5504, 136482, 5550, 29727, 54187, 49287, 5795, 121745,
    13715, 5706, 19541, 5776, 78905, 52498, 25442, 55676, 5590, 71939, 5772, 153198, 5604, 329,
    25914, 6149, 38824, 71986, 145763, 95236, 25248, 14054, 72126, 6373, 140033, 54039, 5945,
    1594, 177213, 13740, 141057, 72092, 22001, 17653, 72337, 17972, 14284, 1283, 50947, 130548,
    131041, 68500, 24515, 177189, 34023, 183059, 20018, 20054, 62637, 820, 72111, 161576, 128365,
    178443, 1808, 72828, 95745, 137489, 73342, 52685, 35575, 8693, 101613, 178507, 49250, 80273,
    46539, 21970, 6819, 145335, 23591, 23564, 87425, 52602, 54132, 2393, 163044, 76947, 22473,
    1546, 86798, 9493, 202475, 98660, 77023, 30014, 24307, 17856, 24579, 7141, 77336, 114865,
    27443, 95803, 8534, 56852, 150769, 8579, 73372, 93087, 2821, 78943, 30364, 27237, 98316, 878,
    14137, 38971, 55500, 191934, 177243, 15039, 111726, 125662, 92453, 122840, 1764, 17790,
    168514, 110320, 7381, 150502, 15635, 72489, 32762, 24422, 41009, 20208, 7487, 7119, 7135,
    111960, 15715, 35908, 20672, 66221, 143723, 114201, 131725, 24664, 41198, 79391, 41812,
    153847, 47965, 20905, 97114, 127245, 149444, 215234, 55167, 104093, 16016, 197842, 21859,
    159924, 222788, 93436, 146592, 202082, 93600, 11024, 11068, 16353, 74422, 188846, 152163,
    154456, 11907, 11945, 84065, 24938, 217271, 12421, 12495, 121458, 12528, 170679, 45234,
    114577, 70313, 25001, 213699, 77738, 84635, 201810, 12886, 16837, 222802, 25072, 204760,
    210864, 215106]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [29755, 5562, 5532, 139293, 17350, 103297, 77930, 17237, 133, 71930, 24358, 136436, 6592,
    121885, 199822, 38737, 119, 25431, 17961, 5994, 60487, 79135, 148477, 6481, 130871, 751,
    73289, 33256, 5829, 95293, 46636, 130926, 39486, 166452, 9116, 24625, 8521, 8560, 47902,
    130814, 87275, 150273, 168503, 36343, 80791, 31767, 81961, 7823, 73772, 73036, 8752, 112318,
    194379, 174449, 213219, 213549, 213571, 11100, 205095, 117320, 12587, 143406, 12873, 144066,
    148936]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [18681, 18710, 50290, 5532, 5562, 368, 22551, 33960, 81627, 39170, 101204, 54254, 72208, 31626,
    136442, 38737, 25431, 33264, 67763, 97401, 39486, 133, 31257, 281, 17961, 17237, 49266,
    150077, 102030, 59902, 5829, 751, 77888, 2337, 46898, 26339, 36343, 25310, 22353, 31767,
    144513, 174451, 173987, 79644, 77590, 4988, 170700, 52339]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [25401, 22551, 139293, 103297, 76447, 39170, 17237, 71964, 72208, 131120, 33264, 46467, 119483,
    38737, 121, 25431, 17961, 54643, 67763, 25652, 110201, 6481, 125767, 31257, 130814, 5994,
    14011, 168503, 24625, 8560, 144513, 49266, 60865, 46636, 30911, 2337, 85860, 131229, 104760,
    36343, 80791, 22353, 7823, 47366, 51768, 77094, 157524, 142065, 174451, 54279, 151547, 138427,
    179944, 123758, 16623, 173233, 189464, 12873, 173781]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [50290, 29755, 5562, 5532, 139293, 368, 281, 33960, 103297, 54254, 17237, 39170, 31626, 24358,
    136436, 6592, 46036, 17961, 5994, 133, 101204, 31257, 33256, 14249, 5829, 46765, 39486,
    168503, 102030, 59902, 131229, 14822, 56020, 62955, 751, 77888, 46898, 22353, 31767, 81961,
    7823, 141853, 139377, 8486, 63568, 174449, 79644, 11100, 12587]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32, 18681, 134141, 19403, 18710, 17086, 300, 70717, 5803, 46151, 133, 13848, 19541, 97318,
    29723, 101204, 59586, 5706, 25442, 55643, 218, 245, 281, 25462, 25705, 24163, 71875, 25248,
    54254, 33960, 21652, 95242, 6761, 33997, 103670, 157469, 62813, 39310, 121725, 149277, 39170,
    751, 17649, 796, 89, 81627, 14274, 130548, 144839, 170707, 157454, 72337, 31257, 810, 20052,
    30102, 72092, 947, 50955, 30742, 6106, 85761, 97562, 77180, 72208, 150077, 31626, 31651,
    110201, 62889, 67782, 23564, 72314, 6454, 30911, 26030, 108860, 313, 61304, 18849, 111511,
    820, 21970, 22438, 38903, 62694, 1594, 49693, 492, 158147, 14421, 110336, 1600, 26339, 196643,
    7393, 33264, 46467, 62987, 14496, 87172, 104574, 54132, 2355, 61981, 145867, 102030, 135799,
    76972, 1509, 101753, 72406, 22353, 141549, 139313, 35294, 63387, 67961, 131825, 1872, 114203,
    36040, 24664, 41198, 1991, 134973, 71986, 1216, 78124, 56020, 24322, 38882, 19733, 38990,
    67763, 134948, 87341, 145799, 111927, 170735, 131211, 49559, 1727, 32745, 108925, 92453,
    76905, 1764, 90495, 1789, 22473, 7432, 193274, 7805, 66136, 105465, 171727, 35374, 80010,
    15749, 141243, 8393, 41107, 105871, 3082, 2688, 2821, 51459, 3182, 104006, 144513, 98316,
    109344, 71097, 198042, 189604, 116022, 97112, 222775, 60939, 130317, 217494, 106260, 126332,
    197840, 136056, 106335, 158111, 3669, 88178, 179326, 77590, 196557, 115379, 121906, 142910,
    196983, 167348, 11695, 92011, 133199, 4988, 5144, 123744, 140883, 134980, 205044, 133416,
    16590, 12064, 81083, 217279, 48967, 202625, 222997, 206165, 75981, 195644, 170389, 187990,
    170679, 153659, 21474]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [13568, 5504, 136482, 55384, 5550, 368, 145763, 198, 49287, 34573, 13715, 14054, 68500, 5772,
    54643, 23591, 1203, 49266, 55443, 6819, 5945, 6221, 125619, 111726, 59902, 72630, 56852, 5604,
    145335, 55459, 54039, 17465, 1283, 24515, 6870, 22001, 191934, 125377, 125662, 17790, 168514,
    76947, 30014, 72830, 111960, 143723, 79391, 77094, 153847, 8693, 191775, 165828, 194183,
    195897, 137944, 211981, 124335, 53776, 74422, 136553, 111106, 114577]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [94629, 134996, 29744, 81632, 76465, 198, 46296, 165794, 22024, 95221, 6049, 1022, 49474, 1283,
    33903, 55451, 1260, 1187, 30803, 24378, 1203, 81719, 154946, 94678, 70840, 105286, 46824,
    102093, 109027, 168849, 20026, 78152, 31048, 55459, 534, 145785, 49540, 141742, 102069,
    166433, 96637, 26410, 36343, 86798, 150523, 159443, 32773, 169032, 92683, 57070, 91679,
    109100, 131710, 9046, 2531, 60072, 99110, 106093, 3491, 211885, 99354, 163396, 211981, 132839,
    83468, 161630, 144327, 75020, 4960, 181543, 136553, 113370, 65078, 133783, 89636, 111106,
    191619]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [136482, 5550, 55382, 94629, 49250, 29744, 76483, 68500, 94640, 5604, 46296, 145763, 14054,
    23587, 95221, 49474, 1027, 105516, 33903, 5772, 49266, 55451, 6870, 114815, 6221, 46824,
    72630, 91345, 168849, 20026, 55459, 54039, 17465, 24378, 154946, 22001, 115513, 81230, 6553,
    125662, 141742, 17790, 104758, 36343, 119183, 30014, 40001, 105503, 72830, 92683, 150398,
    137298, 57070, 60072, 79391, 77094, 153847, 99110, 78932, 165828, 211885, 99354, 83468,
    161630, 74422, 74965, 172697, 75020, 138624, 138646, 4960, 113370, 111106, 191619]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [13568, 17134, 5550, 94629, 13683, 368, 134996, 110159, 13763, 198, 46296, 68500, 34573, 76465,
    13715, 95221, 23587, 122859, 5604, 55451, 5835, 30803, 1203, 154946, 534, 94678, 70840, 46824,
    72630, 168849, 56852, 14842, 22024, 14928, 1260, 1197, 1283, 24515, 71812, 96067, 49540,
    96637, 92683, 150398, 109027, 2531, 22846, 143723, 79391, 153847, 8693, 99110, 135102, 106093,
    171729, 165828, 3491, 211885, 99354, 132847, 83468, 4960, 136553]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [32, 13568, 55384, 5504, 5550, 136482, 29723, 54254, 25462, 71964, 49287, 19541, 22551, 5706,
    121745, 52498, 5803, 71900, 33960, 5772, 71939, 55676, 5590, 14054, 33880, 81627, 5604, 71990,
    65951, 145763, 121, 947, 39170, 95236, 25248, 89, 24163, 81765, 14284, 97566, 72118, 72337,
    25442, 55643, 31257, 150077, 110201, 183059, 6454, 6553, 68500, 25914, 130548, 22001, 38737,
    54643, 34573, 6481, 131120, 25431, 38824, 49250, 20052, 72092, 1594, 67763, 72208, 25652,
    54039, 17465, 6870, 60865, 121725, 30911, 110336, 63143, 33264, 55459, 72111, 62694, 23564,
    24515, 50947, 177189, 72282, 157454, 178443, 22353, 77023, 137094, 17846, 24307, 72828, 20026,
    52685, 96369, 49266, 80273, 46467, 22438, 6819, 76867, 1132, 38971, 62987, 54132, 2355, 47278,
    61981, 111726, 85860, 102030, 163044, 76947, 22473, 86798, 72630, 72799, 26474, 7851, 17856,
    24579, 77956, 95729, 115791, 27443, 66356, 207836, 137489, 56852, 73372, 72981, 73440, 15353,
    27237, 144513, 98316, 878, 19733, 820, 21970, 23591, 38990, 87425, 1618, 2345, 191934, 104574,
    2393, 15039, 1706, 170735, 145969, 125662, 141742, 92453, 76905, 131229, 211918, 1764, 17790,
    104760, 76922, 7397, 72406, 7430, 36343, 25310, 62446, 72778, 30014, 111960, 15715, 159599,
    131825, 111992, 77336, 57079, 95745, 93067, 114201, 95803, 73340, 31096, 15792, 51768, 56886,
    153838, 183832, 77094, 153847, 2821, 157524, 71037, 189604, 97112, 195897, 174451, 217494,
    106260, 42685, 197840, 136056, 93378, 211981, 53776, 222788, 151547, 77590, 4416, 4609,
    116997, 74422, 83841, 149038, 4943, 154456, 23854, 28878, 179944, 84065, 123744, 89301, 81075,
    75455, 217271, 66780, 108086, 220289, 111106, 190417, 25001, 170700, 77738, 143448, 108340,
    78254, 76169, 222800, 117813, 120750, 215106]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [25401, 19384, 21530, 19403, 54187, 139293, 17206, 13688, 78905, 17086, 13715, 5776, 76447,
    13740, 119483, 6373, 329, 5945, 125767, 33787, 17972, 14011, 189693, 24625, 8560, 8579,
    101613, 178507, 76483, 1283, 96706, 92505, 168503, 150446, 72518, 168514, 150502, 32762,
    24422, 7141, 8693, 73036, 142065, 16016, 4460, 11068, 95148, 16623, 173781]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [18681, 134141, 18710, 19403, 29744, 300, 17086, 46151, 70717, 101204, 97318, 103670, 94629,
    33903, 46294, 62813, 6761, 31651, 87172, 85761, 76447, 18760, 59586, 97401, 492, 94640,
    108860, 33787, 55443, 1027, 14011, 209817, 145867, 36040, 76483, 78152, 78124, 61304, 30102,
    111511, 38882, 67782, 24378, 144839, 95660, 125767, 72518, 26410, 105375, 7805, 40001, 92683,
    105516, 20638, 8393, 109344, 222775, 82862, 211885, 124333, 159924, 179326, 83468, 161630,
    4988, 133416, 173233, 202625, 187990, 170679, 191619]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [17125, 18681, 134141, 18710, 19403, 300, 54187, 13688, 46151, 70717, 17086, 17206, 97318,
    103670, 46185, 46294, 14242, 30804, 24292, 119483, 18760, 1027, 5945, 6761, 87172, 85761,
    33787, 59586, 1241, 39111, 24378, 14011, 26410, 8560, 329, 25899, 55443, 111511, 38882, 95660,
    189693, 94640, 96706, 39486, 209817, 14554, 124709, 191298, 72518, 104783, 150502, 32762,
    105375, 40001, 81305, 8534, 109304, 55582, 41896, 73036, 109344, 194183, 197254, 121606]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [18681, 19384, 18710, 134141, 19403, 300, 54187, 70717, 17086, 46151, 101204, 103670, 78905,
    97318, 31651, 85761, 133, 76447, 1283, 5945, 97401, 492, 17972, 77180, 189693, 87172, 751,
    125767, 145867, 1546, 36040, 13715, 329, 30102, 111511, 38882, 55500, 31626, 95660, 94640,
    125619, 39486, 62889, 168514, 7805, 7487, 143723, 130008, 8693, 109344, 159924, 4988, 133416,
    173233, 170679, 114577, 121606]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [18681, 13568, 46036, 5532, 19384, 18710, 50290, 5562, 5550, 17086, 13715, 368, 133, 110159,
    134173, 5604, 33960, 145739, 153198, 5764, 13763, 55668, 19543, 17972, 101204, 6149, 14284,
    6063, 21652, 25705, 14054, 140033, 14928, 72092, 72126, 6106, 67616, 56020, 24515, 80181,
    6160, 50535, 810, 14249, 5829, 1203, 6431, 97401, 492, 136442, 6444, 281, 68500, 150027,
    21970, 166488, 22001, 796, 77888, 49693, 39170, 31626, 119568, 17649, 125627, 1180, 34573,
    19735, 23591, 72208, 150077, 20486, 751, 14575, 1216, 14137, 822, 6819, 14496, 6287, 97471,
    145799, 7578, 102030, 59902, 1808, 22353, 31767, 98996, 72830, 119852, 27405, 56852, 31049,
    1283, 97499, 14421, 15579, 168514, 57310, 47346, 171136, 7487, 168543, 159599, 63924, 192402,
    115791, 143723, 36040, 24664, 68052, 14822, 98442, 1197, 134948, 191934, 135105, 126926,
    96637, 46898, 98660, 7805, 73147, 139313, 153934, 82050, 35908, 36379, 51672, 3082, 22987,
    105670, 79391, 153847, 14842, 49904, 64196, 48022, 114283, 8869, 96100, 87084, 212401, 64451,
    97112, 194183, 156018, 195897, 173987, 151094, 27689, 126289, 55124, 218998, 171751, 10249,
    207002, 79644, 28403, 132847, 128894, 86915, 4988, 11907, 213995, 182400, 16519, 16533,
    220662, 24911, 205044, 217279, 221083, 12495, 38210, 38251, 170389, 170679, 108140, 12781,
    188028, 100823, 191703, 208662, 167645, 13257]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [49163, 17134, 49201, 5504, 136482, 5590, 33256, 54254, 71939, 71912, 25442, 17961, 13833, 5631,
    17237, 5994, 25248, 177213, 5706, 71986, 20054, 878, 62955, 50947, 177189, 24358, 162878,
    85871, 137489, 49287, 38824, 329, 5750, 62637, 1594, 154946, 130548, 6186, 157454, 87425,
    127794, 56804, 95745, 41198, 153838, 31257, 5776, 5738, 80273, 54132, 111726, 8240, 17790,
    7381, 22473, 9493, 77023, 17846, 15114, 111960, 94787, 139377, 150762, 8534, 155632, 124315,
    11100, 172625, 83922, 154456, 188817, 12528, 121606, 21474, 213707]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [32, 134141, 300, 17134, 19403, 5803, 13683, 245, 46151, 103670, 70717, 50955, 121725, 85761,
    71875, 218, 157469, 168849, 22024, 924, 18849, 22141, 534, 25248, 157454, 72337, 81627, 31257,
    5706, 20052, 46296, 61304, 38903, 62955, 144839, 1600, 41198, 54254, 130727, 24322, 38882,
    67763, 130548, 30911, 22473, 98989, 15114, 35325, 35374, 73206, 131825, 1872, 2531, 22846,
    150762, 2010, 51459, 98316, 109344, 71097, 198042, 77590, 4960, 133416, 81083]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [32, 19403, 300, 5504, 136482, 55384, 103670, 5590, 71939, 5803, 5631, 25442, 70717, 25462,
    54039, 50947, 85761, 46151, 177189, 38824, 5706, 121745, 329, 72337, 81627, 31257, 20052,
    1594, 130548, 144839, 25248, 30911, 145867, 111726, 41198, 33264, 24322, 97566, 38882, 145335,
    157454, 1600, 54132, 125377, 170735, 1764, 17790, 22473, 7430, 17846, 111960, 15715, 131825,
    105871, 1872, 73372, 153838, 98316, 109344, 71097, 219440, 77590, 74422, 188846, 188817,
    133416, 114577, 121606, 21474]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [32, 17091, 49163, 17134, 5504, 13683, 245, 71912, 33256, 97339, 70717, 13932, 5631, 134998,
    17233, 24182, 13833, 154946, 261, 13701, 38882, 62959, 1594, 1600, 14639, 15114, 8534, 36077,
    2010, 65880, 5776, 76763, 6993, 81684, 141733, 26324, 72546, 9493, 26438, 144462, 8347, 70957,
    73276, 1872, 150762, 144513, 198050, 186186, 124315, 83922, 175898, 133326, 170700]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [17091, 19384, 60420, 13562, 25138, 50290, 13568, 21918, 49287, 25413, 25462, 5631, 121, 13683,
    25472, 161, 25498, 76465, 59586, 65878, 5772, 33256, 25510, 13701, 25520, 90775, 136430,
    18749, 25561, 5776, 134998, 68500, 17722, 34455, 76763, 24513, 55464, 6063, 76834, 25663,
    31083, 25628, 34738, 120837, 72129, 61076, 23587, 14297, 149844, 71703, 34386, 144948, 14333,
    34055, 25759, 108902, 14108, 6288, 130871, 25722, 25923, 87197, 125782, 171059, 26051, 6993,
    166418, 19053, 62408, 50535, 131089, 80209, 52530, 25958, 50971, 61892, 1180, 17394, 25804,
    6486, 85100, 149277, 17649, 81508, 158167, 26003, 143619, 183059, 47201, 96881, 62077, 2374,
    97947, 59902, 26556, 147889, 109058, 22759, 40413, 26531, 26140, 109171, 9485, 15590, 51287,
    26298, 7619, 1719, 131326, 2407, 27001, 2431, 26565, 26304, 161730, 1488, 26595, 30914, 26463,
    17831, 15114, 105485, 7893, 40322, 26240, 14998, 95678, 108983, 135249, 79245, 26281, 18966,
    15615, 131229, 80258, 18923, 149010, 26214, 26339, 26357, 119658, 51314, 159443, 26438, 98660,
    23654, 7805, 121813, 27040, 145037, 27103, 35393, 27110, 22798, 41166, 36077, 27174, 19123,
    8579, 15283, 2805, 8776, 73825, 87831, 57225, 55041, 8970, 143668, 8267, 26588, 2463, 72718,
    7359, 1830, 27370, 166391, 7432, 18978, 85026, 72782, 35345, 114865, 41131, 27395, 159601,
    27128, 113987, 68923, 137481, 176861, 26726, 57134, 26755, 125416, 61505, 53527, 26784, 66465,
    163137, 27221, 2784, 26816, 9278, 9311, 67320, 31124, 26851, 14842, 26512, 27253, 26918,
    101931, 8156, 173892, 73574, 2898, 8922, 19173, 27514, 27352, 27525, 165351, 56615, 27087,
    8347, 141853, 174653, 22954, 139377, 178132, 47074, 26704, 3108, 1929, 2672, 73751, 27193,
    42145, 26774, 51220, 2115, 94814, 8725, 41393, 2892, 9359, 26499, 30066, 56910, 2227, 27312,
    61560, 2273, 166705, 27333, 81684, 150539, 129593, 62165, 53159, 2531, 27414, 27146, 56852,
    158429, 8707, 26841, 60119, 181756, 215504, 183140, 189604, 127985, 204098, 184749, 22209,
    169213, 27552, 215469, 27573, 9804, 9834, 151042, 21834, 222775, 27642, 142178, 142210,
    174449, 27673, 116164, 27711, 124315, 9952, 135970, 27743, 172103, 27760, 198884, 222717,
    189022, 10076, 130612, 27814, 137944, 116315, 3605, 18392, 99369, 142317, 200039, 185054,
    16079, 16101, 70081, 125120, 132423, 211205, 173934, 184440, 28068, 28083, 88440, 176151,
    209667, 111336, 154021, 157768, 156314, 3972, 148788, 28113, 28172, 61707, 215979, 176887,
    148813, 28236, 4144, 138370, 163661, 28300, 140848, 10737, 52690, 28319, 28346, 28364, 142621,
    23190, 161319, 4340, 132779, 178839, 93838, 199825, 184552, 28425, 188225, 219602, 4570,
    187810, 197907, 11096, 210724, 28518, 28533, 28569, 19260, 151816, 206094, 123542, 202883,
    4673, 60317, 192733, 139581, 179775, 28659, 28677, 187844, 28709, 158950, 180041, 28748,
    142935, 160556, 194781, 133126, 28777, 37569, 75191, 176420, 28789, 107578, 135925, 107630,
    11937, 37796, 28854, 218390, 138728, 177162, 164142, 215783, 28937, 123785, 117320, 136932,
    209713, 5333, 28995, 107846, 216028, 29066, 156846, 16703, 29129, 222096, 181125, 29183,
    110008, 216052, 129281, 144650, 222997, 12545, 222443, 147460, 127637, 60381, 65120, 183053,
    117618, 59115, 67527, 187990, 113474, 84481, 127663, 210403, 143305, 23317, 218956, 200616,
    209401, 12730, 221699, 188028, 122203]
private theorem eq64c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [81421, 38420, 12833, 141036, 157089, 128052, 19322, 124065, 164468, 76068, 38455, 195049,
    65492, 76112, 29397, 211683, 129435, 171497, 173368, 13017, 108413, 29456, 157245, 134001,
    181627, 66971, 167645, 153517, 152893, 157327, 23432, 117933, 129485, 13329, 16955, 13360,
    101096, 103243, 29612, 202818, 167805, 212196, 29674]
private theorem eq64c450 : m64c0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [23503, 136482, 19367, 17151, 17134, 21531, 49163, 46036, 29727, 23513, 17274, 46238, 59576,
    23804, 17423, 109, 33880, 17107, 23744, 198, 29798, 38824, 13750, 29737, 97339, 21574, 78905,
    38862, 29788, 5738, 125303, 78260, 50836, 22648, 144158, 31626, 18783, 29820, 29763, 60668,
    134189, 5814, 25213, 111423, 140033, 46097, 68514, 6160, 6373, 30102, 72285, 39389, 39229,
    80312, 15663, 94658, 23628, 119568, 141225, 125488, 73170, 171117, 141669, 14936, 67909,
    46539, 5935, 963, 6677, 196631, 19840, 23644, 31962, 80664, 40397, 92817, 9493, 30010, 119852,
    2522, 53473, 126050, 32669, 36206, 109104, 60155, 14137, 34465, 1203, 6198, 7507, 105818,
    15017, 20005, 7718, 150495, 86217, 150502, 26638, 72603, 67655, 7098, 61463, 137601, 9129,
    181732, 9539, 174874, 8496, 2660, 23071, 56836, 171707, 36094, 122950, 24028, 30266, 87039,
    8812, 26905, 139425, 153338, 181716, 180295, 77970, 30412, 181016, 57468, 69459, 137680, 9765,
    61839, 146131, 137699, 186186, 96471, 112385, 21091, 197249, 88011, 64694, 110722, 122325,
    106407, 136286, 43207, 140186, 78591, 91189, 4939, 83922, 11961, 23200, 22287, 18584, 23290,
    84428, 186606, 143549, 16890, 13109, 45661, 13379, 171508, 19353]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [7, 30719, 5562, 13551, 5532, 50817, 5750, 50285, 133, 97288, 13780, 751, 23788, 364, 31681,
    95479, 24358, 53245, 50447, 22168, 124759, 119154, 53325, 94760, 24012, 159550, 67288, 18301,
    66585, 124288, 122178, 123935]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [32, 18710, 30719, 5532, 30720, 5562, 63, 13916, 32484, 17489, 23788, 56020, 751, 158689,
    144167, 55806, 6073, 14421, 134520, 30419, 140018, 30777, 134237, 53325, 114103, 29979, 68895,
    41829, 54153, 4988, 182775]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [7, 18710, 50285, 5532, 31468, 5562, 13916, 13551, 5750, 133, 13780, 24358, 22168, 31681, 14421,
    50447, 150027, 56020, 61138, 119154, 71812, 94760, 3066, 150762, 120900, 15948, 162312,
    214472, 122178, 31397]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [7, 30719, 18710, 5532, 50817, 50285, 63, 133, 97288, 751, 23788, 61138, 30777, 24358, 119514,
    53245, 50447, 158689, 124759, 53325, 114103, 32032, 114713, 73060, 18593]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [32, 5532, 17134, 18710, 140018, 63, 31500, 32677, 46036, 18681, 17106, 32484, 38775, 30720,
    60857, 33880, 46238, 153163, 70717, 110616, 218, 134237, 134772, 13673, 33403, 18723, 23758,
    135037, 144167, 13928, 1216, 54564, 144158, 6160, 61365, 33408, 18783, 17423, 155358, 60687,
    136014, 14936, 81719, 17489, 31567, 29820, 31909, 963, 61138, 39152, 6589, 751, 193417, 65977,
    31776, 1055, 61093, 125645, 1114, 534, 147800, 23644, 158689, 6198, 32618, 203495, 56443,
    80316, 135828, 25310, 112021, 68934, 171707, 36048, 2064, 30102, 6073, 25213, 1197, 105828,
    128260, 32005, 143686, 101717, 102059, 53117, 34824, 126137, 136141, 102144, 26638, 31881,
    72642, 15663, 144462, 32943, 7098, 144857, 15775, 20300, 119842, 2522, 110818, 150762, 207753,
    8656, 2131, 157532, 134520, 81524, 112113, 25874, 6673, 29948, 18064, 49540, 51278, 73127,
    155510, 102111, 90951, 120895, 30931, 29979, 7487, 27058, 59762, 82050, 68895, 35383, 141856,
    68553, 87656, 126032, 63952, 2741, 24511, 3164, 32965, 41332, 172009, 15373, 15483, 105597,
    30419, 155742, 9684, 61602, 171729, 127238, 192437, 83086, 78508, 165521, 157732, 209930,
    74141, 163643, 74146, 4203, 4265, 4278, 132847, 213555, 11782, 194197, 125155, 4988, 5008,
    143048, 121117, 215199, 123739, 195781, 213142, 65210, 213636, 168205]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [23503, 17151, 136482, 23804, 19367, 78905, 23513, 524, 31468, 55806, 51196, 34573, 39389,
    17266, 31626, 136962, 60668, 125303, 46260, 52484, 56020, 71812, 114103, 46539, 24343, 33282,
    5935, 62395, 31820, 144414, 53325, 9493, 31767, 63846, 36094, 41829, 42040, 30412, 57468,
    194349, 43207, 91189, 189337, 171508]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [19403, 134141, 23804, 5803, 6750, 78870, 55806, 56020, 67582, 76848, 31048, 97359, 46203,
    81646, 1132, 62793, 130548, 144839, 124700, 25234, 300, 62927, 49693, 72306, 101308, 166725,
    63846, 148034, 49881, 212991, 133, 33903, 46384, 33290, 18831, 1260, 38903, 1203, 49703, 597,
    155444, 31820, 62995, 139912, 113817, 155421, 70840, 57310, 96637, 103948, 147845, 41689,
    95467, 60620, 24653, 41829, 120911, 87745, 60533, 36652, 60955, 168649, 205100, 120528,
    108110, 211012, 65279, 171508]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [136482, 19403, 134141, 46260, 56020, 39389, 13833, 76848, 34573, 39170, 97359, 33960, 46384,
    31520, 1132, 62793, 130548, 144839, 124700, 56797, 71912, 68514, 81646, 166725, 133, 300,
    46539, 33290, 38903, 62927, 1203, 150238, 597, 71812, 72330, 14575, 54708, 57310, 96637,
    150495, 9493, 31767, 7497, 147845, 41828, 198734, 165508, 60955, 10901, 205100, 75779, 108110,
    148920, 138977]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [23503, 17151, 30719, 136482, 23804, 134141, 524, 23513, 19367, 39389, 17266, 55806, 6750,
    62793, 60668, 62395, 97359, 31048, 1132, 62995, 139912, 113817, 70940, 114103, 46203, 46539,
    81646, 33290, 119512, 31820, 31962, 1637, 53325, 103948, 31767, 63846, 41829, 120911, 30412,
    205100, 91189, 215376, 189337, 65279, 171508]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [32, 5532, 136482, 18710, 17134, 13551, 5562, 140018, 63, 32677, 46036, 18681, 32484, 30720,
    109, 33880, 23758, 13916, 33730, 218, 97339, 13932, 33403, 46260, 33960, 144167, 140033,
    71912, 13833, 17972, 56020, 125303, 34573, 133, 17233, 31626, 6815, 61138, 39170, 751, 14229,
    144158, 963, 1203, 14928, 113842, 24343, 6073, 25213, 72126, 125396, 6160, 39389, 158689,
    6819, 5829, 5884, 1114, 34040, 125645, 32917, 144462, 126032, 36094, 14249, 101351, 14421,
    1637, 105828, 103829, 34824, 141733, 168514, 46898, 150495, 136141, 31767, 129944, 29979,
    178478, 15663, 15775, 119852, 134520, 80526, 105818, 14575, 18064, 63275, 32831, 32838, 57310,
    96637, 7706, 90951, 9493, 171136, 32943, 7497, 82050, 68895, 36379, 158406, 22846, 73707,
    150762, 15322, 9312, 144513, 180295, 194295, 183502, 60136, 171729, 193668, 165508, 182116,
    79644, 179956, 4203, 16324, 222047, 4265, 132847, 122178, 190838, 28819, 33119, 121119,
    190871, 182599, 12369, 154854, 199867, 138977]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [17151, 19367, 49163, 21531, 17107, 17086, 5504, 13750, 38775, 17250, 17274, 29834, 22001, 499,
    13763, 29788, 19543, 31681, 23644, 72285, 80316, 26638, 181716, 54029, 5814, 6677, 19840,
    126926, 7718, 125488, 147913, 27058, 61463, 53473, 143723, 8496, 120900, 30282, 15948, 30412,
    140186, 83922, 84428, 13379]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [60857, 54029, 135037, 300, 76862, 33408, 134237, 29834, 17423, 499, 32618, 70717, 33290, 1055,
    127896, 17489, 23644, 65977, 110616, 155358, 1216, 853, 30102, 19735, 822, 33235, 6198, 80316,
    26638, 141856, 68934, 66422, 29820, 31909, 1132, 534, 150238, 29948, 49540, 1398, 102059,
    1801, 181697, 72642, 61463, 41828, 120900, 3164, 157532, 172009, 15483, 9690, 61602, 60955,
    185128, 154766, 11782, 125155, 4960, 4988, 92165, 148920, 16982]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [49163, 144119, 17086, 5504, 21536, 13750, 54029, 76862, 22001, 13763, 499, 70717, 130836,
    17489, 19543, 19735, 1055, 32618, 1216, 822, 534, 150238, 72622, 167952, 118846, 13820, 853,
    61304, 5814, 19840, 137070, 126926, 14703, 72689, 1801, 147913, 27058, 98996, 15260, 143723,
    41828, 120900, 9690, 48449, 140186, 83922, 148618, 165342, 33647, 64998, 16982, 207704]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [23503, 17151, 19367, 23513, 21531, 49163, 46238, 17266, 31468, 17423, 23804, 70717, 17489,
    23644, 72285, 80316, 30102, 5935, 65977, 32618, 114103, 26638, 1216, 1055, 60668, 19840,
    31820, 7718, 72642, 61463, 141856, 8496, 68934, 66422, 181716, 30412, 87480, 61602, 33372,
    91189, 83922, 4988, 84430, 13379]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [23503, 5532, 19367, 17151, 30719, 18710, 31500, 63, 30720, 23513, 17274, 46238, 23804, 18783,
    153163, 17423, 23744, 17107, 23743, 50817, 31596, 52484, 18723, 125303, 524, 134152, 134237,
    6073, 50836, 31520, 31567, 71933, 144167, 68514, 55806, 24343, 29871, 25213, 144158, 60668,
    31626, 136014, 111423, 39389, 6373, 159357, 61138, 569, 751, 90045, 29820, 31776, 5935, 81719,
    17489, 31983, 158689, 31744, 40397, 30102, 97591, 6673, 6198, 53325, 114103, 72573, 26638,
    31767, 7098, 31269, 14936, 31923, 1197, 31717, 14496, 22751, 31820, 23628, 23644, 31962,
    80664, 32005, 80316, 90928, 9493, 31881, 30931, 8656, 54420, 134520, 30419, 67909, 46539,
    34420, 1087, 196631, 39629, 96637, 7704, 32032, 103948, 90951, 67655, 29979, 59762, 63846,
    15775, 158406, 63428, 20300, 20727, 119852, 174854, 115937, 66380, 171707, 24653, 110683,
    120972, 30282, 30308, 9312, 15373, 105947, 114767, 64169, 26905, 31893, 8831, 103438, 114713,
    63785, 26953, 180295, 15483, 42040, 30412, 127972, 57468, 69459, 146141, 123063, 194349,
    64822, 186527, 126440, 194197, 91189, 4939, 28819, 143048, 121117, 120501, 23200, 100425,
    164213, 208922, 22287, 195781, 177042, 189337, 66812, 182775, 65279, 213358, 189448, 215269,
    18636, 186606, 220578, 45661, 211608, 13379, 171508]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [21531, 136482, 17134, 59576, 32484, 50275, 33880, 78905, 38824, 218, 14137, 85013, 19001,
    21574, 6405, 119514, 39229, 120895, 30777, 119568, 1637, 15017, 7718, 32496, 137601, 2522,
    121334, 36094, 18278, 32538, 198566, 147359, 18584, 18593, 86482, 45191, 170493]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [136482, 140018, 18681, 46036, 59576, 32484, 13806, 19517, 5803, 13601, 101204, 33880, 6750,
    218, 113817, 135828, 110616, 38824, 150027, 1114, 119512, 32618, 59698, 25310, 120895, 14229,
    33584, 60687, 65977, 111906, 18064, 102144, 144857, 68895, 98831, 32538, 64176, 81524, 105597,
    155742, 215376, 170679]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [32, 17134, 140018, 32484, 136482, 46036, 78905, 33880, 218, 51196, 1114, 110616, 38824, 46260,
    34573, 65977, 39229, 32618, 25310, 32943, 140033, 1055, 1637, 135828, 120895, 20629, 68895,
    2522, 141856, 36094, 81524, 105597, 54153, 220395, 83922, 190871]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [136482, 140018, 50275, 46036, 32484, 13806, 19517, 78905, 6750, 55517, 13601, 141533, 46384,
    150027, 51196, 113817, 135828, 38824, 119514, 31344, 119568, 14196, 65977, 39532, 120895,
    110616, 30777, 32517, 140033, 18854, 13936, 33584, 122787, 39229, 111906, 59698, 144857,
    121334, 36094, 119910, 18278, 32538, 64176, 81524, 220395, 203940, 221312, 83983, 215376,
    140938, 12666, 170493]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R08.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,7,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,5,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,7,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,5,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (4,0,4) (-4,3,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,3,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,1,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,3,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,1,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (4,0,4) (-4,1,1) (0,1,1) R08.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,7,3) (0,1,1) R08.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,5,1) (0,1,1) R08.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,7,1) (0,1,1) R08.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,5,3) (0,1,1) R08.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (4,0,4) (-4,3,1) (0,1,1) R08.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,3,7) (0,1,1) R08.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,1,5) (0,1,1) R08.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,3,5) (0,1,1) R08.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,1,7) (0,1,1) R08.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (4,0,4) (-4,1,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (4,0,4) (-2,1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-1,-1) (0,1,1) R08.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-3,-3) (0,1,1) R08.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-1,-3) (0,1,1) R08.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-3,-1) (0,1,1) R08.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (4,0,4) (-4,-1,-1) (0,1,1) R08.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-5,-5) (0,1,1) R08.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-7,-7) (0,1,1) R08.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-5,-7) (0,1,1) R08.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-7,-5) (0,1,1) R08.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (4,0,4) (-4,-3,-3) (0,1,1) R08.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-1,-5) (0,1,1) R08.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-3,-7) (0,1,1) R08.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-1,-7) (0,1,1) R08.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-3,-5) (0,1,1) R08.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (4,0,4) (-4,-1,-3) (0,1,1) R08.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-5,-1) (0,1,1) R08.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-7,-3) (0,1,1) R08.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-5,-3) (0,1,1) R08.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-7,-1) (0,1,1) R08.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (4,0,4) (-4,-3,-1) (0,1,1) R08.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (4,0,4) (-2,-1,-1) (0,1,1) R08.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,7,-1) (0,1,1) R08.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,5,-3) (0,1,1) R08.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,7,-3) (0,1,1) R08.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,5,-1) (0,1,1) R08.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (4,0,4) (-4,3,-1) (0,1,1) R08.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,3,-5) (0,1,1) R08.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,1,-7) (0,1,1) R08.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,3,-7) (0,1,1) R08.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,1,-5) (0,1,1) R08.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (4,0,4) (-4,1,-3) (0,1,1) R08.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,7,-5) (0,1,1) R08.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,5,-7) (0,1,1) R08.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,7,-7) (0,1,1) R08.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,5,-5) (0,1,1) R08.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (4,0,4) (-4,3,-3) (0,1,1) R08.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,3,-1) (0,1,1) R08.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,1,-3) (0,1,1) R08.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,3,-3) (0,1,1) R08.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,1,-1) (0,1,1) R08.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (4,0,4) (-4,1,-1) (0,1,1) R08.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (4,0,4) (-2,1,-1) (0,1,1) R08.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-1,7) (0,1,1) R08.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-3,5) (0,1,1) R08.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-1,5) (0,1,1) R08.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-3,7) (0,1,1) R08.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (4,0,4) (-4,-1,3) (0,1,1) R08.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-5,3) (0,1,1) R08.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-7,1) (0,1,1) R08.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-5,1) (0,1,1) R08.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-7,3) (0,1,1) R08.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (4,0,4) (-4,-3,1) (0,1,1) R08.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-1,3) (0,1,1) R08.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-3,1) (0,1,1) R08.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-1,1) (0,1,1) R08.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-3,3) (0,1,1) R08.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (4,0,4) (-4,-1,1) (0,1,1) R08.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-5,7) (0,1,1) R08.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-7,5) (0,1,1) R08.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-5,5) (0,1,1) R08.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (4,0,4) (-8,-7,7) (0,1,1) R08.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (4,0,4) (-4,-3,3) (0,1,1) R08.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (4,0,4) (-2,-1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,0,0) (0,1,1) R08.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,0,0) (0,1,1) R08.union 0 :=
  done0

end Sun273568.Quad.Geo1.R08.NegX
