/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R07Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R07.NegY
/-- Packed bitset 0 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask0 : Nat := sunMask% [
  "fefefdecccfcffffffececececccffefccecfffffffccdecffffffeefefefefeeeeccffeffffffecccecec",
  "ccfcfccceeffffffefccecb988bbe988b9a988e9a9a8a9f98cbfafe8a9bf9fbffdfcefffffffabfafbfbfa",
  "fbb9dfbffddffda988a9ab89f9bbaeabffffffaf8efbbbfabbfbaabag12/abaebfffaaaaabaaefffeeeeff",
  "ffffbbfbfbfbfaaaabfebabbbbbbabeaaaabbaffbbafaaffffffafaeeafcfcfffffffffdedfcececfcecfd",
  "ffefeffeeeeg15/eefefeg13/dfdfdececfceffffcfcecfeffffffefecfcb898fdef8cfcffffffa8a8fcaa",
  "feffff88feaa88g14/aafafefafafee888febd99fda888fda8c8ffbcccfeffffffffaefefeefffeaaafaaf",
  "affaaaafaaaaaebfbfbbbbeaaaag13/eefefefbfbbbefeefebbbfbbaaeaaaffffffbaaeaaffffffafbeeab",
  "8fff9eafaffa9f8ecadf8f8a8fcffaff8e8aaf8effcfeeffffffffefafafafaeaaff8fab9f9f9a8faeafdf",
  "dfdf8fceaffffffaffce8bd89bfe9c8bca989eca9afacf98cbfaf8facab88affddcfcffffffabfafefffaa",
  "ebb88ffb9d9fda9a8fcf9f8fcb98caeffffffefccecf88efbffacf8f9fcf8f8aef8f88cffff8cf8ffccfff",
  "fccfcg11/bfafefbff8ffaf99df9f98cfff88cf8f88cg14/b898bbe88abbffffffa8b8aba88cffbf8cabba",
  "88affccfefffffffaffafbfafefbe898bfbd99bbffffffaf8ffbf88cabg12/bfbfb9ffb9b9bfb9fdbfb9f9",
  "bffdbfbfb9b9bfb9bffffdfdffffffbffffbffffbfbfbbbbbfbdbbbfbdf9bfb9f9bfbdfbffffffbffdfffc",
  "ecfdfcccfcfdccfcececfcecdcffefcffceefeg21/efefeefccffffffffeccefeecccfcfcccfeffffffefc",
  "ffcbfafbfebafbfabafffbfafaffbffbfafbfafffafafffefefffffffaffffffbffafbfafbfbbbfbfabefa",
  "ffbag17/afefb88ffdg12/ecefffa88fffaf9ff8ba8g15/eefffefafffaaf8ffafddffda88ffca88ff8b88",
  "ffeffffffaf8ff8bf8abfef8fbfffffffffaea8af8ebfaf8fa8ffffffffceecffffffaffafafffaaaaf9ab",
  "abfbbbbef8aa8ffffffbf8faaffffffaf8eecbd9db9fdddfdbf99f9b9b9b9b99dffffffffbb99bffddffdf",
  "fffffbbfbfffbfbbbb9dffbbd9db9bbbbbfffffffbd9dbbffffffbf9dfbbff8b9ef88b8afaaeaefeceeefc",
  "cbfaf8fa8ffffffffccecffffffaffafafffaaaaf8abbbfd9b9afa8a8aff8f8ff8dbaffffffaf8ce9g216/",
  "baaebbe888f8bba8f8a8bcaaf88cbfbf8fa9faffaffdccecffffffaefafafafaaaa89cbabfbbfba888a8a8",
  "88f8f88caaffffffaf8cfcb8acfbecb8faa9a8faa8acfaa8acffafecfaaea8ffffecffffffffabfafafafe",
  "fab9b9fbb9b9fba8e8fba8acfffcecfeffffffafacfag12/a988e8a8a8a8b99dbfbf88a8fb99bffcccecg1",
  "3/efefea888bab9d9bba888aca8c8f8fcccfeffffffaf8cecg12/a9f8edfffdfdaaffbfaff9afaaf8affdf",
  "cedg13/afaafa8f8bfb9f9bff8f8adaff8ffbcfcafffffffbffdfdfeeeffffeefefffeeefeeeeefeeeffff",
  "eeeefefeeffeeeeg12/eg19/eeefefffffffeeeeeffffffffefeebb8abdeb8fb8b98ae8adbaf8edceffafa",
  "aafffffffffceecffffffaffafafbfafab98abab99bb9af8aa8a98af8bd8eaag12/b9fff9e98ff8a9afefa",
  "9afe8a98fffafffe8ab8feg13/abfffaffffeaabfffab99ff9ab8ffaa9cff8f9ffefffffffbf8fffbaffbb",
  "e88fb9fd8fe9a8bfe9aeafbfaf9fa9af8faffccfedffffffaafffbfbffabac8fbfb99fbfb88fa9edcfffb8",
  "ffafffffffaf8febb8fff9f8f8ffbff8fdbcf9f8bbfdffbff9f9baf8fffcfcg15/afafaf8f8fbbdf9f9f8f",
  "9f8fff8f8b8fdfbffffffbffcffb8f9b9eaabbabb89f8a8a9a8a88dbfffffffba8dfffccdecg13/afbafa8",
  "89babf99bfaf89faa88bfabaffaaffffffafafe8b898ffe888ffa988ffafa8ffa88dffefccffaa88fffcde",
  "ffffffffeefffffafaffe888ffb999ffa888ffedccffbcfcffffffffaf8fff"]

/-- Packed bitset 1 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask1 : Nat := sunMask% [
  "fcfcfdecccfcffffffececececccffefccecfffffffccdecffffffeefefefefeeeeccffeffffffecccecec",
  "ccfcfccceeffffffefccecb988b9e988b9a988e9a9a8a9f98cbfaf88a9bf9fbffdfcefffffffabfafbfbfa",
  "fbb99fbffdddfda988a9a989f9bbaeabffffffaf8cfbbbfabbfbaabag12/abaebfbfaaaaabaaafffeeeeff",
  "ffffbbfbfbfbfaaaabfababbbbbbabaaaaabbaffbbafaaffffffafaeeafcfcfdfffffffdedfcececfcecfd",
  "ffefeffeeeeg15/eefefeg13/dfdfdececfceffffcfcecfeffffffefecfcb898fdef88fcffffffa8a8fcaa",
  "feffff88fcaa88g14/aafafefafafea888feb999fda888fda888ffb88cfeffffffffaefefeefffeaaabaaf",
  "affaaaafaaaaaebfbfbbbbaaaaag13/eefefefbfbbbefeefebbbbbbaaaaaaffffffbaaeaaffffffafbeeab",
  "8fff9eafaffa9f8e8a9f8f8a8fcffaff8e8aaf8effcfceffffffffafafafafaeaaff8fab9f9f9a8f8eafdf",
  "dfdf8fceaffffffaffce8b989bfe988bca989eca9afacf98cbfaf8facab88affddcfcffffffabfafefffaa",
  "eb988bfb999bda988fcf9f8fcb98caeffffffefccecf88cf9ff8cf8f9fcf8f8acf8f88cffff8cf8ff8cfff",
  "fccfcfffffffbfffbfafefbff8ffaf99df9f98cfff88cf8f88cg14/b898bbe888bbffffffa8b8aba88cffb",
  "f88abba88affccfefffffffaffafbfafafba898bfb999bbffffffaf8ffbb88cabg12/bfbfb9ffb9b9bfb9f",
  "9bfb9b9bfbdbfbfb9b9bfb9bffffdfdffffffbffffbfffbbfbfb9bbbfb9bbbfb9f9bfb9f9bfbdbbffffffb",
  "fbdfffcccfdfcccfcfdccfcececfcecdcffefcffceefeg21/efefeefccffffffffecccfeecccfcfcccfeff",
  "ffffefcffcbbafbfebafbfabafffbbafaffbffbfafbfaffbafafffefefffffffaffffffbffafbfafbfbbbf",
  "bfabafaffbag17/afefb88ff9g12/ecefffa88fffaf9ff8ba8g15/eefffefafffaaf8ffafddffda88ff8a8",
  "8ff8b88ffaffffffaf8ff8bf8abfef8fbfffffffffaaa8af8ebfaf8fa8ffffffffceecffffffaffafafffa",
  "aaaf9ababfbbbbaf8aa8ffffffbf8faaffffffaf8ee8b999b9fdddfdbf99f9b9b9b9b99dffffffffbb99bf",
  "fddffdffffffbbfbfbfbfbbbb99ffbb999b9bbbbbfffffffb99dbbffffffbf9dfbbff8b9ef88b8afaaeaef",
  "ececaf8cbfaf8fa8ffffffffccecffffffaffafafffaaaaf88bbbf99b9af88a8aff8f8ff8dbaffffffaf8c",
  "e9g216/baaabbe888b8b988f8a8b8a8f88cbfbf8fa9faffaffdccecffffffaafafafafaaaa898babbbbfba",
  "888a8a888f8f88caaffffffaf8cf8b8a8fbe8b8faa9a8faa8a8faa8acffafa8faaaa8ffffecffffffffabf",
  "afafafafab9b9fbb9b9fba8a8fba8a8fffcecfeffffffafacfag12/a988e8a8a8a8b99dbfbf88a8fb99bff",
  "cccecg13/efefea888bab999bba888a8a888f8fcccfeffffffaf8ce8g12/a9f8edfffdfdaaffbfaff9afaa",
  "f8affdfcedg13/afaafa8f8bfb9f9bff8f8adaff8ffb8fcafffffffbffdfdfeeeffffeefefffeeefeeeeef",
  "eeeffffeeeefefeeffeeeeg12/eg19/eeefefffffffeeeeeffffffffefeeb98ab9e98fb8b98ae8a9baf8ed",
  "ceffaf8aaffffffffdceecffffffabfafafbfafab98abab99bb9af8aa8a98af8b98eaag12/b9fff9e98ff8",
  "a98fefa9afe8a98fffafffe8ab8feg13/abfffaffffeaabfffab99ff9a98ffaa98ff8f9ffefffffffbf8ff",
  "fbaffbbe88fb9f98fe9a8bfa9aaafbfaf9fa9af8faffccfedffffffaafffbfbffaba88fbfb99fbfb88fa9e",
  "dcfffb8ffafffffffaf8febb8fff9f8f8ffbff8f9b8f9f8b9fdffbff9f9baf8fffcfcg15/afafab8f8fbb9",
  "f9f9b8f9f8fff8f8b8fdfbffffffbffcffb8f9b9eaabbab989f8a8a9a8a88dbfffffffba89fffccdecg13/",
  "afbafa889babf99bfaf89faa889fabaffaaffffffaf8fe8b898ffe888ffa988ffafa8ffa88dffefccffaa8",
  "8fffcdcffffffffeefffffafaffa888ffb999ffa888ffedccffb8fcffffffffaf8fff"]

/-- Packed bitset 2 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask2 : Nat := sunMask% [
  "g19/dg23/dffecg16/eefdg21/eg17/cg43/dg23/dg15/dg24/bffbg24/bg35/eebg11/bffbffefffffbff",
  "fbeg25/dfffffdg87/dbffbfdg12/abffffag11/bag19/bfffafbfefdg17/9fffffffffeg11/eg18/abffa",
  "bg12/eaffag20/bfbbbeg28/affffffbfffeag12/bffbffffffffbg32/bfbfffbfbbg11/bffffbg11/bfff",
  "fffbffffbg13/dfffdg25/dg21/eg13/dfffdfdfffeg17/cg111/bfbg13/bfffbbg11/bbg21/bfbfffbeg1",
  "7/afffffffffbbg137/effffffeg11/eeg23/efffeg41/eg13/bffffbg66/bg238/bg89/bffffbg12/bffb",
  "ffffffffbffbffffffffefffbg28/bfffffbafag14/bg12/bfffffffbg329/bffffbffffffbbfbfbbbfffb",
  "g35/bfbfffbfbg10/bffbfbg144/a9fbedffffffeg11/eaffag20/bfbbg14/9fbfdag17/bffffdg17/efff",
  "ffeg82/eebffffdfffffff9ffecedg26/edg17/abbg15/9b9fffbbffffag17/dfffffffbfffffbfffeg13/",
  "bg27/eg19/9fffeg126/bffffbg18/bg11/bbg27/bfbg11/bfbfbffffffbffffbffffffbg20/bf8ffffbbf",
  "fffbg17/ecg16/ag29/bag49/efffffeg17/eg46/"]

/-- Packed bitset 3 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask3 : Nat := sunMask% [
  "g151/dg23/dg43/bg123/dg93/dg18/ag11/bg20/bfffffffeg41/eg37/affag25/eg28/bg10/eg391/eg1",
  "7/eg155/eg11/eeg23/efffeg60/bg416/bffffffffbffbffffffffeg32/bfffffbefeg27/bfffffffbg55",
  "7/affffdffffffeg12/ag23/bffbg19/eg17/bg22/efffffeg83/efffffdfffffff9ffffedg26/edg17/ag",
  "18/bdfffbbg30/bfffffbfffeg13/bg27/eg23/eg131/bg18/bg40/bg24/bffffbffffffbg20/bf8ffffbb",
  "g22/ecg16/ag29/bbg49/eg23/eg46/"]

/-- Packed bitset 4 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask4 : Nat := sunMask% [
  "g46/eeg16/eeg85/dg67/bg60/eg19/efffffbg36/dg91/bg14/ebffffeg12/ag19/bfffafbfeg19/dg40/",
  "efffeg13/eaffag25/eg98/bfffffbg14/bg23/bg287/eg17/eg148/eg43/efffeg60/bg863/bbg47/bg13",
  "/bg147/9fffdffffffeg12/affeg20/bg22/ag17/bg22/efffffeg97/bffefeg27/eg18/efbg16/bfffffb",
  "g30/bfffffffffeg13/bg27/eg23/eg216/bg11/bg22/cg29/cg16/eg80/eg23/eg46/"]

/-- Packed bitset 5 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask5 : Nat := sunMask% [
  "g46/eg17/eeg41/eg136/bg35/efbg11/bfffffefffffbg162/bg19/bfffbg64/efffag14/affag25/eg39",
  "/eg348/bg12/bbg21/bfbfffbeg17/afffffffffbbg137/eg43/efffeg60/bg863/bffffbg41/bfbg15/bg",
  "145/bg10/eg11/eag25/bbg19/eg40/efffffeg83/eg121/bfffffffffeg13/bg27/eg23/eg191/bfbg15/",
  "bg39/bfaffffbbffffbg17/eeg16/eg29/bag120/"]

/-- Packed bitset 6 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask6 : Nat := sunMask% [
  "g244/bg35/eg29/bg145/eg12/bg23/afffeg29/eg11/eg19/bffbbg13/affag25/eg28/ag10/eg174/eg4",
  "1/eg144/bbg27/beg17/afffffffffbbg144/eg11/eeg23/efffeg60/bg66/bg328/bffffbg36/eg39/eg5",
  "95/abg10/eg12/ag25/bbg14/bffffeg40/efffffeg83/eg13/bffffeg27/eg18/ag17/bfbfffbbffffag2",
  "5/bfffffbfffeg13/bg27/eg19/bfffeg162/bbg27/bg13/bfffbffffffbffffbg27/bfaffffbbffffbg17",
  "/eeg16/ag29/bag120/"]

/-- Packed bitset 7 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask7 : Nat := sunMask% [
  "g18/efeffeefeg19/eeffffffeffefeffffffffeg35/eg28/bffbffffeefffffbffffeffffffffebfaffff",
  "fffffbffbg12/beffffffffeabfffffffffefbfffeg24/bfffeaeg35/bfffffffafefefeffeffbfffeg122",
  "/efeg14/ebefffebffffffeaffeaeag15/afag29/bffffeefeffffffffeg21/abefbefffffffffbbfeafab",
  "g13/effefefffffffffeffbfffffeeefffffffffbfeefeffffffbffeg14/afffefbffffbeffffffffeffbf",
  "fbfffffeg11/afag12/bffbffafffebfffffffffeeaffffffbffeebg18/eg26/effffffffeffeg20/effff",
  "ffffefffffeg15/eeg10/bfffaffeffafaeg11/eg29/eg10/beffffffffbffeg40/bffffffeeefbbfffffe",
  "ffefffffffeffffbfffffffafebg13/afefffffefabg46/bfffffbg29/bg38/eeeg10/effefffffffeffff",
  "ffeg46/eeg40/befffbfffag11/efffefeg38/beg23/efefffeg15/efefffeeeg11/eg29/efffffffffabe",
  "ffffeeffaffeffeffffffbffffbffeeg16/efefefefbfffefag10/eeg10/afafffffffffafffffbfbefefe",
  "fffffffbfefeag24/bg26/bg17/bg20/bg11/bffffbg338/eeg10/effaffffaaffefffffefag10/eeeffff",
  "fffffafafffffffffefffffbfbffefeffffbfafffeeaffffffffeefffeeg15/abeffbfbefffffeffffeeg1",
  "6/bfffafffffffbfffffbffffefeffbefefffffeg11/effbg121/bffefffffffeag11/afaeffffeg26/bbf",
  "bfffaffefaffefffffeefffffffbffffffeeeg13/efffffefeffffffefeffffeeg39/eg23/efeffffeffff",
  "fffffbfffaeg14/aeg10/eeg10/efefffffffbfbffbbfffbefffebbffbfbbffeag26/befffffeffeffeg10",
  "/beg16/bfffafffffffbfffffbfffbffeffbfffffbg127/eg23/bfffffffbfffffffffefeg21/bfbffffff",
  "fffafffbfffaffbffffbffffffbg19/effefffffffeeg11/effffeffeg38/eeffeffffeeg13/efefffffff",
  "fefffffefefffeeefffffeeffeeeeg14/eeg12/eeffffffffeeefffefeefffffeg10/efff"]

/-- Packed bitset 8 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask8 : Nat := sunMask% [
  "g20/eg25/eeg56/eg139/bfffefeg49/efffffbfffeg145/efffffffebfffeeg18/bg68/abffbg10/bbfea",
  "ffbg49/bg35/bg17/bg20/bg20/bg23/bg23/eg102/bfffefffffefbg114/efefbbfffffeg23/ag16/afff",
  "ffffffag47/bfffffbg69/eg14/efffffffeg120/eg71/eg15/efefffeeg12/eg29/efffffffffbffffffe",
  "fffeg12/bg170/bg20/bg355/eg14/effffeeffffffffefag11/eg10/bg31/eg14/efffffeg15/abfffffb",
  "g11/eeg28/bg16/eg144/bffefffffffeag14/eg43/ag17/bfffffffeg14/efffffefeg14/eg63/eg20/ee",
  "g15/eg11/eg37/bfffffbg30/bfffffffffeg13/beg202/bfffffffbg33/bg22/bg11/bg22/eg76/eg33/e",
  "g11/effffeeg29/eg35/efff"]

/-- Packed bitset 9 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask9 : Nat := sunMask% [
  "g18/effffeg30/effffeg73/bffbg11/bg13/ebg28/efffffffffeg16/eg24/bffffeeg49/effeffbfffeg",
  "124/eg29/efffeg55/eg32/abg13/bfffbg16/eg14/eg20/bffeg30/efbg17/bffffffffeg13/eg12/bffb",
  "ffbg14/eefffffffbffeg20/eg26/effffffffeg38/eg27/bfffefffffefeg107/bfffffffeefbbfffffef",
  "fefffffffeg14/eg24/ag47/bfffffbg68/efeg13/efffffffeg104/bg11/efffffeg85/effffffeg59/eg",
  "16/bffffffffeg30/bg10/eeg10/bg11/bfffffbg14/bg74/bg20/bg356/eg13/efffffeg10/ag10/eeg10",
  "/bfeg15/bg11/bfeg15/efffeg16/abfffffbg11/eg17/bg17/bg155/bffeffffffffag14/eg31/bbg10/a",
  "ffefffffeeg14/efeg19/efeg14/eg65/eg34/beg10/eeg12/eg13/bg10/bffbffbffeg27/bfffffffffeg",
  "31/bfffeg13/bg143/eg23/bfffffffbfffffffffeg25/bg20/bg11/bg22/efffffffeg17/eg41/effffff",
  "ffeg14/efeffffffffefffffeg14/efffeg16/eg14/eg14/effeg20/"]

/-- Packed bitset 10 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask10 : Nat := sunMask% [
  "g46/eeg85/bffbfffffefffffbg13/ebg14/bg13/eg51/bffffeeg35/bfffffffafffefeffeffbfffeg262",
  "/bffeafag17/eg11/effffffffeeg10/bffeg26/efffeg16/efffffbfffffeg11/efeg15/bffeg14/eeeff",
  "fffffffeeg46/effffffffeg23/eg162/bfffffffeeffbfffffeffefffffffeg14/ebg13/afffffffffag4",
  "7/bg35/bg38/efeg13/efffffffeg53/eg161/eg52/effffffefffefffffeg15/eg30/ag10/eeg10/bg11/",
  "bfffffbffefffefffffffbffffeg51/bg17/bg20/bg356/eg30/ag10/eeg10/ag17/bg11/bg17/efffeg23",
  "/bg11/eg17/bg17/bffffefffffeg144/bg11/ag46/bbfffffeffffag24/efeg21/effffffffeffffeeg65",
  "/eg18/eg15/aeg10/eeg12/eg12/bbffffefffffbffbffbffeg27/bg41/bfffeg13/bg143/eg23/bffffff",
  "fbfffffffffefeg23/bfffffffffeg45/eg25/eg41/efffeffffeeg13/efeffffffffeg20/effeeg16/eeg",
  "13/effffffffeeffffeffefffffeg14/"]

/-- Packed bitset 11 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask11 : Nat := sunMask% [
  "g46/eeg196/bg49/bfffffefffffbg162/bg19/bg83/bffeag52/bg29/bg44/bfbg18/bffffbg11/bg265/",
  "bg21/bg24/afffffffffbg47/bfffffbg84/eg330/efffffffffbg11/eg12/bfffffffffbg20/bffffag69",
  "/bg420/eg10/bg31/efffffeg71/bfffffffbg15/bg145/bg10/eg12/ag46/ag40/eg211/bg69/bfffffbg",
  "159/bg33/bg15/bg41/eg25/effeg38/efffffffffeg24/eg11/eg12/eg70/"]

/-- Packed bitset 12 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask12 : Nat := sunMask% [
  "fefeg20/eeg17/effeefffffffefefeffffffeeg10/eeffeeg21/eeeg25/bffbfbfffbbg18/bbfffbfffff",
  "fbbg16/bffffbg21/eg21/bffbffffabefffffffffeeeg18/abfefffbfbfbabffeaafffffbfffbag13/efe",
  "g20/eeffffeffffeeeg40/eefffeg11/efffffffffefeg25/bg11/bfbg17/bg17/bg33/effffefffffag17",
  "/bffbffeafag17/effffffffeffeffffffffaag10/bg14/eg122/afffeg13/afffbfebfaeffffeffffffff",
  "abg10/bbfafffffbffag11/bfffbg10/eeg134/bffffbffebffbfbg14/affaffffffffeafag14/afffffff",
  "ffbg25/bg15/bfbffbbg19/bg11/bffbffffffffbfffffbg24/efefffefffffffffeffffffeeffffeffffe",
  "g42/eeffffeefffeg24/efffffbbg16/ag35/bffffffbg145/eg20/efffbfafffbafffffffffeefffffffb",
  "ffbfaffffffaffbfffffbfbefffeeffffffbfffbag24/bg26/bg14/bffbffffffffbg11/bg11/bffffbg33",
  "9/efffffffffbg11/bffbffffffffbffeffffeeg10/afffffffffbfefffffbfffbffeg11/bg10/efffefef",
  "feeg16/ebffffeffeffeefeg14/bbfafaffffffbbfbfffbfbffeffffbaefffffffffefffffffffefeg121/",
  "bg10/eaffbfbffbbfeafffffffeg27/bfbfffaffffafffffffffbg14/efeg13/efffffffeg13/eefffffeg",
  "36/eg11/eg11/eg114/efffffefffeffffffffbffffaffffaffffeg13/bbg10/abfffffbfffbaffffaafff",
  "fbg127/efffffeffffbg12/bffffbffbfffefefffefeg21/bfbfffffffbfafffag21/efffeffffeeffffbf",
  "fffaffffffefffbg14/effeeg36/aefffabfffbag10/eeg108/"]

/-- Packed bitset 13 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask13 : Nat := sunMask% [
  "g24/eg18/effeffffffffefffefffffffeg39/eg136/bg17/eg19/ag11/afffefefffffbg162/bg107/ag2",
  "8/eg11/eeg10/bg137/eg41/eg23/eg174/bg16/ag11/eg17/afffffffffbg41/bg96/eg61/eg94/bg173/",
  "efffbg17/eg12/affffffaffbffffffffefffefffffffbffffag66/bffbg32/bffffbg364/bg17/eg10/bg",
  "24/eg11/bg50/eg16/bbfffeffffffbbfbffffffffeffffbeg144/bg10/eg11/eag41/affffafffffffffb",
  "g30/eg89/eg163/bg11/bg15/bfffffbg193/bg11/bfffbg41/eg28/eeg47/eg120/"]

/-- Packed bitset 14 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask14 : Nat := sunMask% [
  "g43/effeefffffffefeffffffffeg40/eg25/bffbg25/bbg10/bg44/eg21/bffbffffag32/bffffffbffff",
  "abffefefffffbg20/eg21/efffffffffeeeg40/eeg15/efffffffffefeg138/bffbffeafag17/effffffff",
  "effeffffffffeeg10/bg137/ag17/bffffffbfbfffffeffffffffabg10/bffaffffffffag11/bg150/bg11",
  "/bg16/ag11/eg17/afffffffffbg47/bg74/efeg13/efffffffefffffffffeg43/eg40/bbg16/eg35/bfff",
  "fffbg145/eg26/efffbefffffffffeefffffffbffbfaffffffaffbffffffffefffefffffffbffffag24/bg",
  "26/bg14/bffbg20/bg11/bffffbg339/eg41/eeg10/ag11/efffffbffffffeg22/efffeg23/bffffefffff",
  "feg17/bfffaffffffbffffffbffffeffffbfeg21/eg121/bg11/affbfbfffbfebg35/bfffffaffffafffff",
  "ffffbg14/efeg13/efffffffeg13/eefffffeg60/eg133/bfffffffffbg19/bg17/bfffbfffffbfffffbg1",
  "27/eg23/bffffbffbfffffffffefeg31/bfafffbg41/eg25/effeg42/efffffeg120/"]

/-- Packed bitset 15 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask15 : Nat := sunMask% [
  "g43/efffeg19/eg38/eeg154/eeg18/bbfffffbfffbg17/ag48/eeg57/eg11/eg336/afffeg19/ebg16/ab",
  "g10/bbfffffffbg14/bg162/bg16/effbffffffffeafbg14/efffffffffbg25/bg41/bg11/bffbg14/bg30",
  "/eg106/eg59/bg206/bffffffffaffbg20/bfffbag66/bffbffffffffbg23/bffffbg349/bg32/eg10/bff",
  "fffffffbfffffffbg18/bg19/eeg28/eeg17/bfffag13/bg21/eg133/bg22/eg47/afffffffffbg30/eg77",
  "/eg11/eg120/eg41/bg11/ag10/bffffffbffffbg163/eg29/bg57/eg28/eg37/effffefffffeg10/eeg10",
  "8/"]

/-- Packed bitset 16 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask16 : Nat := sunMask% [
  "g24/eg18/effeg20/eg10/eeffeg24/eg136/bg17/eeg30/afffebg10/bag49/eg41/eg15/eg348/ag41/a",
  "bg10/bbg10/ag11/bg179/affbffffffffeg17/afffffffffbg41/bg40/bg117/eg94/bg173/efffbg28/b",
  "ffffffffaffbffffffffefffefffffffbffffag102/bffffbg468/eg11/eeg19/bfeffffffbbfbffffffff",
  "effffbg11/eg133/bg10/efffbfffffffeeg41/affffafffffffffbg30/eg77/eg11/eg120/eg41/bbg10/",
  "abg10/affffbfffffbg193/bg11/bg45/ag10/bg17/eg42/affffbag10/eeg108/"]

/-- Packed bitset 17 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask17 : Nat := sunMask% [
  "g24/eg18/effeg14/effeefefffeffffffeeffeg24/eg132/efffbg17/eeg16/efbffffaffffffafffabaf",
  "ffffffffbag29/efffffeg13/eg69/eg24/eg12/bg16/effffffafffffeg10/eeg40/bffffbffffbbg13/a",
  "ffag25/eg11/aaffafffffffbffffag10/eg121/abg23/bfffffffffeffffffabfffffffffebbg10/ag11/",
  "bg16/eg126/bffbffeg11/bbffbg13/affbffffffffeg17/afffffffffbg28/bfffffbffffffbg40/bg55/",
  "effffffeg11/eeg23/efffeg13/eg15/eg24/efffffbg47/bg11/ag160/aefffbg25/effbffffffbbaffbf",
  "bffffffefffefffffffbffffag10/eg19/bffbfbg13/bg23/bfbg26/bffffbg34/eg23/efffffffeg11/eg",
  "17/eg359/abfbfabffffaeg11/eeg16/affbfffafffbbbfbfbffffffaffffbeafffffffffeg132/abg10/e",
  "fffbfffffffaag25/bbfeeg11/affbfeg40/efffffeg71/eg11/eg13/bffeefffffeeg21/efffffffeffff",
  "ffbfffafffffeg10/abebfffafffffag35/ag12/ebg17/bfffffffffaebfffaffffffeffffbfbfffag191/",
  "afbfffbfffffffbfffbfffffag31/bfbfafffbbfffffbffffffffaffffffffeeg13/efbeg18/bfafffafff",
  "fbag10/eeg108/"]

/-- Packed bitset 18 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask18 : Nat := sunMask% [
  "g244/bg35/efbg11/bfffbfafffffffffbg145/eg29/effffffag274/eg52/eg174/eg29/eg11/eg17/aff",
  "fffffffbg34/bg110/eg11/eeg23/efffeg60/bg395/bffffbg672/abg10/eg38/bg15/bffffeg40/effff",
  "feg71/eg11/eg13/bfffeffffffeg21/eg18/ag16/bfebfffafffffag35/bg41/bg19/bfffbg191/bfbg11",
  "/bg45/afffbbfffffbg35/eg24/affffbag120/"]

/-- Packed bitset 19 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask19 : Nat := sunMask% [
  "g24/eg21/eg60/eg136/bg37/bg11/afffefefffffffffbeg157/bg107/ag28/eg11/eeg10/bg137/eg41/",
  "eg23/eg155/bffbg14/bbg16/eg11/eg17/afffffffffbg34/bg103/effffffeg54/eg46/bg395/bffffbg",
  "462/bffffbg42/bbg15/bg145/bg10/eg11/aag41/affffeg40/efffffeg83/eg131/ag31/bg11/bg21/ag",
  "193/bg11/bfffbg39/bfafffbbfffffbg17/eeg41/bffffbag120/"]

/-- Packed bitset 20 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask20 : Nat := sunMask% [
  "g244/bg17/eeg23/affffffafffag11/bag49/eg124/eg12/eg10/eeg481/bffeg29/affbffffffffeg17/",
  "afffffffffbg34/bffffffbg40/bg117/eg94/bg11/ag160/eefffbg25/eg11/affbfbffffffefffefffff",
  "ffbffffag10/eg91/bffffbg456/abfffafffffaeg11/eeg16/bffbffffffffbbfbffffffffafffffeg10/",
  "eg132/abg10/eg54/affffeg40/efffffeg71/eg11/eg163/bg11/bfffaffffffeg10/ag193/bg11/bg45/",
  "afffbbfffffbffffffffeg51/affffbag10/eeg108/"]

/-- Packed bitset 21 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask21 : Nat := sunMask% [
  "g240/eg22/eg30/afffffbg10/ag29/efffffeg13/eg124/effffffafffffeg10/eeg256/eg41/eg10/eg1",
  "2/eg161/eg29/affbffffffffeg17/afffffffffbg28/bfffffbffffffbg103/eg40/eg29/eg24/eg53/bg",
  "11/ag160/affffbg37/bg15/eg23/eg62/bg28/bg63/efffffffeg29/eg359/abfbfefffffeeg12/eg23/a",
  "fffffbg10/afffffeg10/eg132/abg10/eg41/eeg11/affffeg40/efffffeg71/eg11/eg17/effffffeg21",
  "/efffffffeg10/ag16/afeffffafffffag35/ag41/ag12/effffffbfffag191/efbg11/bfffffffffag35/",
  "afffbbfffffbg35/eg24/afffffag10/eeg108/"]

/-- Packed bitset 22 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask22 : Nat := sunMask% [
  "66f76767fff7feff6f66f7e77eff677fff7766f76766f767ffffff66f767ffffff6fff6fffffff67f76766",
  "f7f7f7f777feffefefffef22ffa266fff7ffffffabffaafaffba2fff2233ff3323ff26ffffff22fff2ffff",
  "ff3fffff22g10/22fff2a2ff22faffaaf3ff222af2227ff7f72aff222ef2a27affa62ffaee2af6f2fafe26",
  "ffffff2af263ffffff2ffa2f6afff32af2622af6f2aaf262faffaa2bf6a222f6f2ffffff33ff3f22f62f72",
  "ffa23ffe2222fe22g12/62f66ag12/32fef322f76622f6f2a2f622faffaa23f626ffffff66f6f7ffffff77",
  "f7f7f2fff26ffef662f2f262f2f6ffffff6ff2faffffff6ffaffffffff6af2f262f2ffe6f6f6fafffae3f6",
  "f22af2236ff6f72aff2b2bfff37aff232ffb2f2af2a3g12/2af263ffffff2ffeaf3ff3f36ef6672ef2ffaa",
  "f263ffffabffffff66fe66ffffff73ff2a62fa227fff2f6ffa2262fa22f2fa26ffffff62fa72ffffff6ffa",
  "2fe2faff62faf266faf2e3fa22faffaa63fe22aafaafeefeffaeffafaafeaffeffefffffffeafaafaafaaf",
  "ffffffaafeefffffffbffaefaffbffeaffffaafbffaafeafffffffbbffbf2af2a26ff6f72affa22af2b6fe",
  "fff62ffaa26ffff62af2a6ffffffaaf2e2ffffff2ffaaffaf2f32ff3e22ef2f2aaf2e2ffffaa2bf6a2ffff",
  "fffffef722ff22e6fe6673fff36ffe6633ff33f2fa2effffff23fa62ffffff2ffa2ffffffff2fa6f22fbf2",
  "a2fa22faffab23fe223fff3377fff7bbffbb33ff33f3ff733fff3fffffff3bff37ffffffb3ff73ffffff3f",
  "ff3f33ffff33fff333fff3b3ff33ffffbbffffff62f2fa66f6ff62ff2262f622faffaf6ffa2a62f222g24/",
  "6ffa2ffffbfb62f26262f2f2f2ff2ffaffaag12/66f6ff33ff3f22f2af72ff2f2fff2f66f66f73f33fffff",
  "ff32f26fffffffbfff2faafafffafaffaafaffe6f66ffbffbf23f62fbafaaf6ef6f76eff6e2af2227aff22",
  "2ffa222af2222af2a6ffffff2ff262ffffffaffa2fabf2f76ff6667af2f2fbfaaafaffea3bf733a2f226ff",
  "ffff22ff2322f22272ff62ffff2a26f2f222f226ffffff33f37bffffffbffbbf22f2f366f66666f6f6f2f2",
  "22faffabffffff37ff33ffffff3fff3737f33777ffb33ffb3bfffbbb37f337ffffff3ff37fffffff3ffb3f",
  "77f7f737f373ffffffb7f333ffffbf37f73feefeeeeffeffeeffeeeefeeefeffeeeffeeeffffffeffefeff",
  "ffffeefefeffffffeffeffeefefffffffffefefefffffffeffeeeffeeef2fb36f6fff7f2ff36fff336faff",
  "36fffb36f2f3b6f3f3fefffffff3f7f6g10/3ff2f3f7f2f376f2f3fff2f377fbffbffff73f23ffff67g10/",
  "23ffff73ffff2ffffff7ffff23g10/67g10/2fffff23ffff23fffff3ffffa3fffffbffff23ffff62f62b66",
  "f6f762ff2362f233ffffff6fff2fffffffeafaafffffff63f26bffffff6ffb2f62faf362f267f2f2f3e2f2",
  "23fafffbe3f6f332ff2266fff7eeffeea2ff22f3ff222fff2f22ff2362ff26ffffffaaffeaffffff2fff2f",
  "f2ffff66ff6662fff2a2ff22faffaf23ffa2aff22af6f6ff2ffff2aefaaa7fff233ffb33f7f333aefabeff",
  "ffff2ef262ffffff2ffa2f26f2f3ffffff26f2f2f6f223feffabaffeaag13/aff22b3fb33f2ff22affa22a",
  "2fa22a2fb66g18/affa3fa2faf3a2faeeb3fbf3a2fa22fbffbfabfe2222f22ef6f6ff22ff2a22f2ff72ff2",
  "a2ffe6a22f22a23f22eg18/3ffbff22f2fb22f6eaffffffa2ff2afaffaa23f62a23f22267f6f723fff2fff",
  "fff73ff2a2ffaa637f3f3f3f226ffffff23f362g12/23faf323f26223f2f2a3fa22ffffaa23ffa2ffffff6",
  "6f6f722fff222f22272ff222ffa22f2f3222ff22fffffff23f266ffffff2ffa2f33f3f322f26233f3f3aff",
  "222fbffbf33f6f22bfa22eefefff2ff222ffa6272fff22ffaf6f6fe662afe26ffffff22fe62ffffff2ffa2",
  "f22fbfbf2faf22ffaf2a6fa32faffaaf3fe2322f2eag12/66f66772ff622ffa6222f26222f26eg18/bffbf",
  "f22f2f322f262ffffffe6f66ffaffea33f77377f77766f6f766ff6e66f6667effe66ffe6666f6766ef677f",
  "fffff66ff66ffffff6ffe6f6ff6f766f66667f6f6eefeeefeffee67f66fa2f22a66ffff22ff2a2ff22a72f",
  "f2a2ffa2a22f22a22f22effffffa2ff6affffff2ffaaf22f2fb22f26a22f2faa2f22afaffaa23ff2a"]

/-- Packed bitset 23 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask23 : Nat := sunMask% [
  "66f76767fff7f6ff6f66f76776ff677fff7766f76766f767ffffff66f767ffffff6fff6fffffff67f76766",
  "f7f7f7f777feffefefffef22ff2266fff7ffffffabffaafaffba2fff2233ff3323ff26ffffff22fff2ffff",
  "ff3fffff22g10/22fff2a2ff22faffaaf3ff222af2227ff7f72aff222af2227aff262ffa662af6f2faf626",
  "ffffff2af263ffffff2ffa2f2afff32af2622af6f2aaf262faffaa2bf62222f6f2ffffff33ff3f22f62f72",
  "ff223ffe2222f622g12/22f662g12/32f6f322f76622f6f2a2f622faffaa23f626ffffff66f6f7ffffff77",
  "f7f7f2fff26ffef662f2f262f2f6ffffff6ff2f2ffffff6ffaffffffff62f2f262f2ffe6f6f6fafffa63f6",
  "f22af2236ff6f72aff232bfff37aff232ffb2f2af223g12/2af263ffffff2ffe2f3ff3f36ef6672ef2ffaa",
  "f263ffffabffffff66fe66ffffff73ff2262fa227fff2f6ffa2262fa22f2fa26ffffff62fa72ffffff6ffa",
  "2f62faff62faf266faf2e3fa22faffaa63fe22aafaafeefeffaaffafaafeaffeffefffffffaafaafaafaaf",
  "ffffffaafeefffffffbffaefaffbffaaffffaafbffaafeafffffffbbffbf2af2a26ff6f72affa22af2b6fe",
  "fff62ffaa22ffff62af2a6ffffff2af2e2ffffff2ffaaffaf2f32ff3e22ef2f2aaf2e2ffffaa2bf6a2ffff",
  "fffffef722ff2266fe6673fff36ffe6633ff33f2fa26ffffff23fa62ffffff2ffa2ffffffff2fa6f22fbf2",
  "a2fa22faffab23fe223fff3377fff7bbffbb33ff33f3ff733fff3fffffff33ff37ffffff33ff73ffffff3f",
  "ff3f33ffff33fff333fff3b3ff33ffffbbffffff62f2f266f6ff62ff2262f622faffaf6ffa2262f222g24/",
  "6ffa2ffffbfb62f26262f2f2f2ff2ffaffaag12/66f6ff33ff3f22f22f72ff2f2fff2f66f66f33f33fffff",
  "ff32f26fffffff3fff2faafafffafaffaafaffe6f66ffbffbf23f62fbafaaf6ef6f76eff662af2227aff22",
  "2ffa222af2222af226ffffff2ff262ffffff2ffa2f2bf2f76ff6663af2f2fbfaaafaffea3bf73322f226ff",
  "ffff22ff2322f22272ff62ffff2222f2f222f226ffffff33f373ffffffbffbbf22f2f366f66666f6f6f2f2",
  "22faffabffffff37ff33ffffff3fff3737f33777ff333ffb33fffbbb37f337ffffff3ff37fffffff3ffb3f",
  "77f7f737f373ffffffb7f333ffffbf37f73feefeeeeffeffeeffeeeefeeefeffeeeffeeeffffffeffefeff",
  "ffffeefefeffffffeffeffeefefffffffffefefefffffffeffeeeffeeef2f336f6f7f7f2ff36fff336f2ff",
  "36fffb36f2f336f3f3f6fffffff3f7f6g10/3ff2f3f7f2f376f2f3fff2f377fbffbffff73f23ffff67g10/",
  "23ffff73ffff2ffffff3ffff23g10/67g10/2fffff23ffff23fffff3ffffa3fffffbffff23ffff62f62366",
  "f6f762ff2362f233ffffff6fff2fffffffeafaafffffff63f263ffffff6ffb2f62f2f362f267f2f2f3e2f2",
  "23fafffb63f6f332ff2266fff7eeffee22ff22f3ff222fff2f22ff2322ff26ffffffaaffeaffffff2fff2f",
  "f2ffff66ff6622fff2a2ff22faffaf23ff2227f222f6f6ff2ffff2aefaaa7fff233ffb33f7f333aefabeff",
  "ffff26f262ffffff2ffa2f26f2f3ffffff26f2f2f6f223feffabaffeaag13/2ff22b3fb33f2ff22affa22a",
  "2fa22a2fb66g18/affa3fa2faf3a2fa66b3fbf3a2fa22fbffbfa3fe2222f22ef6f6ff22ff2a22f2ff72ff2",
  "a2ffe6a22f22a23f22eg18/3ffbff22f2fb22f66affffffa2ff2afaffaa23f62a23f22267f6f723fff2fff",
  "fff73ff222ffa2633f3f3f3f226ffffff23f362g12/23f2f323f26223f2f2a3f222ffffaa23ff22ffffff6",
  "6f6f722fff222f22272ff222ffa22f2f3222ff22fffffff23f266ffffff2ffa2f33f3f322f26233f3f3aff",
  "222fbffbf33f6f223fa22eefefff2ff222ffa6272fff22ffaf6f6fe6622fe26ffffff22fe62ffffff2ffa2",
  "f22fbf3f2faf22ffaf2a6fa32faffaaf3fe2322f262g12/66f66772ff622ffa6222f26222f266g18/bffbf",
  "f22f2f322f262ffffffe6f66ffaffea33f77377f77766f6f766ff6666f66676ff666ffe6666f67666f677f",
  "fffff66ff66ffffff6ffe6f6ff6f766f66667f6f6eefeeefeffee67f66f22f22a66ffff22ff2a2ff22a72f",
  "f2a2ffa2a22f22a22f22effffff22ff6affffff2ffa2f22f2fb22f26a22f2faa2f22afaffaa23ff2a"]

/-- Packed bitset 24 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask24 : Nat := sunMask% [
  "g36/efffeg13/efffeg11/efffffffefffeg23/eg26/bffbfefffefbbffbfffffeffffffffbg16/bbg10/a",
  "fffffffffag38/bffbfeffaefbag17/bfbg11/eaffbffffaafaefeefeffbffaeg10/efffffeg29/eeeeefe",
  "eg13/eefeeeg18/eeffeeeefefefffeeg10/eeg34/efeeefeg17/eg20/eefeg11/eg11/eg27/effffbffbb",
  "feafabg13/eefeg11/ebfffffffeefeffffffffbffag15/efeeffffffffbffeeg15/bffebfaeffefefffff",
  "ffffefefeg18/ebfafeeefefefffeeg10/eeffefeeg20/eg10/eafaaffefeefffffffeaffeg10/bfffffff",
  "feaffffbefbffbffeag17/effffffffbfffefffffffeffffffffbffffffffeffeeg22/ag11/eefefffefff",
  "feg11/eg13/ebffaffffffffbfffffffeefbbffbffeffefffffffeffaeg10/aag13/affbffbffaag47/bg3",
  "5/bg38/efeg13/efffffffeg53/efefefefefeg34/bg13/afffaffffeeg31/bbfffffbfeffaffefffffeeg",
  "11/eg13/eg12/effffaffffefffffffefffeg24/bbffffeffffeg27/eefffffffefffag17/befffffffffe",
  "eefffffffffbg11/bffffffffeffeeeg54/bffbfffffbg38/bg11/bffbg147/efffffffffefeg41/eg53/b",
  "ffffbg41/bbffffbg30/efeeg29/ag10/eeg10/aeg10/beg14/efbg17/efffeffeg20/bffbfafffaffaffa",
  "g14/bg14/bfffffffeefffeg10/eg16/eeg25/bfffbfffffbffefeffffffffeefeeeg12/bg20/eag10/eeg",
  "14/bffeffffffffag13/aeffeg28/bbfffffefaeg10/eeg14/efeg21/efffffffefefefeg39/efefeg49/b",
  "ffbfaffaeg10/eeg12/eg12/bbffffeffffebffbffbffaag26/bfffefffffffeffffffffeffaffafffffef",
  "fffffffbfffeg10/affbfffffffffeg10/ag26/bg11/effffeffffffefffffeg10/ebg16/bbg35/eg23/bf",
  "fffbffbfffffffffefeg23/bfffffffffafag42/eefffffffeffffffffeefffffffefeg43/efffeeg14/ef",
  "effffffffeg17/effeffeeg16/eg14/effffffffeefeffeffefffffeg14/"]

/-- Packed bitset 25 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask25 : Nat := sunMask% [
  "g133/bffbg107/bffffbg36/bg19/bg263/bffbbffbffbg49/bg50/bfffbg43/bg63/bffbg28/bg20/bfff",
  "bg26/bg107/bffbffffffffbg10/bbg31/bbg23/bg47/bg35/bg161/bg55/bbg64/bg111/bg22/bg11/bg7",
  "1/bg44/bg387/bg22/bg29/bg45/bffbfbfffbfffffbg29/bg158/bg11/bg46/bbg170/bfbffbg39/bg10/",
  "bffbffbfffbg134/bg58/bbg59/bffffbffbg35/bg254/"]

/-- Packed bitset 26 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask26 : Nat := sunMask% [
  "g136/bg55/bg51/bfffffffbg20/bg20/bg11/bffbg260/bffbg59/bg162/bg28/bg14/bffbffbfffbg263",
  "/bg211/bg53/bg53/bg93/bg17/bg22/bg11/bg392/bg47/bg63/bg103/bg107/bfffbfffffbg53/bg94/b",
  "g488/bffbg47/bg242/"]

/-- Packed bitset 27 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask27 : Nat := sunMask% [
  "g136/bg65/bg41/bffffbg23/bg20/bg11/bg263/bffbfffffbg101/bg113/bbg28/bg17/bffbfffbg157/",
  "bg47/bfffffffffbg47/bg265/bg53/bg111/bg22/bg11/bg68/bffbfffffbg38/bg387/bg22/bg78/bfbf",
  "ffbfffffbg214/bg530/bffbg35/bg254/"]

/-- Packed bitset 28 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask28 : Nat := sunMask% [
  "g142/bfffffffbfffbg37/bg51/bg25/bffbg20/bg11/bffbg233/bbg25/bffbbg19/bg38/bg126/bg41/b",
  "fffffffbg14/bg14/bffbffbfffbg17/bg11/bg29/bg115/bg57/bg29/bg11/bg47/bg151/bg23/bffbg23",
  "/bffbg17/bg35/bffbffffffffbg44/bfffffbffffffffbfffffffffbg11/bg17/bg19/bffbg11/bg392/b",
  "g59/bg21/bg11/bg17/bg34/bg92/bg35/bg20/bg26/bffbbfffffffbfffbfffffffbffbg35/bbfffffffb",
  "g21/bg11/bfbffbbfffffffbg38/bffffffffbg129/bg25/bffbg50/bffbfffffbbfffffffbg47/bfffbff",
  "fffffbg23/bfffffbg17/bg143/bffbg47/bg20/bg221/"]

/-- Packed bitset 29 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask29 : Nat := sunMask% [
  "g154/bg115/bg35/bg263/bffbg20/bg38/bg168/bfffffffbg29/bffbffbfffbg175/bg99/bg47/bg205/",
  "bg56/bffffffffbg50/bg30/bg445/bg59/bg33/bg145/bg35/bg47/bg11/bg11/bg69/bg16/bg215/bg50",
  "/bffffffffbg56/bfffbfffffffbg191/bg293/"]

/-- Packed bitset 30 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask30 : Nat := sunMask% [
  "g150/bg41/bg77/bffbg32/bffbg260/bffbg59/bg168/bfffffffbg29/bffbffbfffbg175/bg299/bg53/",
  "bg65/bg81/bg445/bg59/bg33/bg52/bg128/bg47/bg11/bfffbfffffffbg39/bg46/bg332/bfffbffffff",
  "fbg29/bg161/bg293/"]

/-- Packed bitset 31 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask31 : Nat := sunMask% [
  "fef7fffffffffeffeg13/7fffff7ff7e7g24/7fffeg13/7ff7fffff7f7g10/effffff7feg22/bffff6ffff",
  "ffbfffbeffffffbeg10/bg17/bfffffbfffb6feffefffffag13/7fffa6g12/7ffffefffff6g12/bbg10/3f",
  "ffef7bg16/bffffffeffaeffffaffffff7ffffff3fffbg13/3ffef6fffeeeg31/bg19/6e6fbffaffbfebg1",
  "10/ef6fffffffffeg16/bffbfffff6g14/bafbffffffffbffeg14/bff3fffff7g19/7ffffff7fffbg13/7f",
  "fff7fffffffbffbg26/bg10/7fffffffffb7ffffbffffffffefeeffeffffbeg26/effaffafffffffbg29/b",
  "ffbffbfffbg134/effbg13/7g12/affbfffffffbbg10/3g27/bffeffbfffffbg31/7g12/bffb7fffffffbg",
  "10/7fffff7bg20/b7g25/effaeg15/ag51/bfbg12/aeg36/bffffffff6fffbg10/bbfaffffffffbffffffb",
  "g10/bbfbfffff6fffbfffffbfefffffffffeg25/aff7ff6e7baffe7ffffffbffeffffffffbffaeffbfff7f",
  "fffff7ffffffffaeffag11/efeffffffffbeffbg18/efffffeg12/bbfbffffffffbffbfffbg23/affbg116",
  "/eg11/efffeg17/eg19/efffeg40/eeffffeg139/bg54/bffffbg18/ef6eg11/a7g12/7g24/bfeffffffff",
  "7ffffffbfff7fffffffbfffffff3b7fafffffffefffeffeg25/3fffff7fffe7ffffe6ffffffbbg10/3fffe",
  "g19/bffff6fefffffbffeffffefffeg22/3ffff7fffff7bg11/bffefeg33/ee7ffffefffffeg14/effaeg1",
  "2/bffbfffffeefbg50/aeeffffbg127/bg17/bffafffffffffbffeg26/bg10/bbfffffffaeffffffffbg11",
  "/effff3g29/bfffafffffffbg11/3fffef7g11/3g15/bg10/efffefffffefff6g15/af7fffef6fefff6fff",
  "ffffffefeffffff7ffeff7g22/6fefffefffeffffffeg25/3ffff6ffffeefaffeeg18/bffffffbg20/effa",
  "ffeefbfffffff7f7fffffffeffeeg15/ef6fffffffeg11/efffeffffff7ffeef7ffff7g15/eeefeffeefff",
  "efffef6effeg28/7ff7ffbaffeg19/bffaff7g11/bffbfffffffffbffaffbffaf"]

/-- Packed bitset 32 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask32 : Nat := sunMask% [
  "g150/bg41/bfffffbfffbg67/bg35/bfffffffffbg253/bffbg90/bg29/bg47/bfffffbg53/bfffffffbg2",
  "9/bffbffbfffbg175/bg99/bg47/bg151/bg23/bffbg26/bffbg62/bg81/bg37/bffbg11/bg30/bg361/bg",
  "59/bg33/bg121/bg59/bg47/bg11/bg11/bg83/bffbffffffffbg57/bg265/bfffbfffffffbg29/bg15/bg",
  "145/bg293/"]

/-- Packed bitset 33 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask33 : Nat := sunMask% [
  "g84/7ff7fffff7g60/bg47/bg25/7fffbg37/bg17/7g17/bfffffffffbg253/bffbg20/bg29/bff3fffff7",
  "g30/bg13/7ffff7g10/bg37/7fffffffffbfffffbg61/bg29/bffbffbfffbg175/bg99/bg47/bg175/bg29",
  "/bffbfffff7g47/bffffffffbg11/bg29/7ffffffffbg30/bg83/bg361/bg59/bg33/bg13/7g46/7g16/bg",
  "43/7g107/3ffff7fffff7bg11/bg69/bg25/bg206/bg59/bg26/7g29/bfffbfffffffbg17/7g11/3g161/3",
  "ffff7g107/7g180/"]

/-- Packed bitset 34 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask34 : Nat := sunMask% [
  "g232/b7g23/7g58/bg23/bg16/efffffffeg53/effffbffffeg143/bg53/7g55/7g159/bg282/bg78/eg15",
  "/bg53/bg13/eg147/bg59/bg55/eg191/eg41/eg41/eg238/bg60/7g27/eg49/7g47/eg47/7fffff7g17/e",
  "g33/eg107/bg155/eg59/eg60/bg216/eg53/eg222/"]

/-- Packed bitset 35 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask35 : Nat := sunMask% [
  "feg11/eg219/eg17/eg18/bbg17/bg16/bfffffffffbfffffbg13/bg17/bffffefffeg33/bg21/efbffbff",
  "bfebg112/efffffffffeg16/bffbfffffeg29/eg17/bg129/efeffffffffbeg29/ag10/bg29/bffbffbg13",
  "8/eg29/ag10/bbg41/eg56/bg74/efffeg15/ag53/bg13/eg36/bg12/bg10/bbfag15/bg10/bffbfffffef",
  "ffbfffffffeg35/bffffffffbbg10/bg14/bg23/bfffbg45/eg18/bbfbg11/bg30/bg440/efeg51/bfeg15",
  "/bg23/bfffffffefffeg53/bg39/efefffffbg11/eg22/bg11/bg14/efeg33/eg114/bg269/bfffffffbg2",
  "9/bg26/eg13/eg15/ag23/efeg35/efffffefffeg45/afffeg49/afffeg222/"]

/-- Packed bitset 36 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask36 : Nat := sunMask% [
  "feg11/eg22/eeffeffeffefffffffeeg10/efffefffffffefffeg14/effefffffeg31/effffafbffffffff",
  "efffffffabfffaffffffbffffffbg10/affffabbffbaffffeeffffeefefeeg28/afeeafefffefeeeffffff",
  "bbfbfbffffffbffaeffbfffbaafeeaaefefabbfaeaffffbbffffeefefeg31/eeefeeg37/eeffeeffffffff",
  "feeefeffeefffefeg109/eg10/ag17/bffbffeafag14/eefeffffffffaffeffffffffeefefffefag21/eg1",
  "1/bffeeg12/effffeeaffeffeffefffffffeefffeg18/eafffefffffffbffeefeffeeffffeefefeeffffff",
  "faeffeg19/ebfbeffefeefffffffaag10/bffaeffffbffefffffaefbffbffeag133/aaffeeg12/effffefb",
  "fffffeffeeffffffaffbfeffffffeffbeffffffffaffefaefbfefbfbaefaffafffffeeg12/bg17/bg23/bg",
  "11/bg11/bg11/bfffbfffffbffffffffefefffefffffefffeg15/efeg43/efefefefefeg11/eg12/eg23/a",
  "ffffffffeg26/bffffffbfffffffeffaffefffffefffbg22/eeg16/bffffaeafffffefffeg18/ag11/efff",
  "fefefffafbfffafefffefffffffffeffffffffaffffbg17/efffffffffeffffffffbffbfbffffffbffbfff",
  "fffffeffefeeffefefffbbfffffbg19/bg17/bffbfbg18/bffbffffffffbg11/bffffbffffffbffbfbg258",
  "/bg42/bffffbg11/bbg17/efeefeeffffeaffebg12/eg23/effafbffffffefffeffbfbfbfaffeffefffbfb",
  "fabbfbfffbfffefffeffefeeg22/efffffeeffeg14/afffaffffffbffffffbffffeefffffeffffbbffaaff",
  "ffafffffeefffffffeg22/bffbfbfffbfffefefeffffffaefafeg15/bfbffffffbffbfbfffabbffffabfff",
  "eeeg13/efffeg12/bfffffeg10/eg31/efffeg11/effffbffffffffefeeffeffffaaffebg12/effeffebfa",
  "effffeeg19/bffbfffbfbfbaafefbffffffbbffaafaffaefffefeg12/eg17/effeg11/eefffffffeg23/ef",
  "feefeffefffffeefffffeg13/eeffffaefffag12/effafafffffffffeefffffffbg11/affaeffffbfbaffe",
  "fabffbfbg10/bffffefefffffffefffffafffag12/bffffefffffffefffeffffffbbfffaffffffbg16/aff",
  "ffffbffffffafffafffffffeffeg25/bffbfbeefeeffefeeg22/bfffbfbfbeafeeag13/affeg13/eeffffe",
  "effeeg17/efffffffefeffffffffeeg10/effeeg13/effffefffeeefefffefffeeg109/"]

/-- Packed bitset 37 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask37 : Nat := sunMask% [
  "g36/eeg17/eg14/eg35/eg55/bbg17/bg67/afffeg16/bbfbg11/eeffbg10/eefeffbbffeg16/eg31/eeeg",
  "55/efefffffffffeg111/eg28/bffbffeafag15/efeg11/eg51/bffeeg17/eebffefffffeg12/eg31/bffe",
  "eg10/eg13/bfffeg19/ebfbeffffeefffffffabg13/ag17/bffbffeag133/eeffeg20/bfffffeffeffffff",
  "fag15/eg13/affffffbffag122/efefffffffffefffeg17/eg49/efefeg48/affffffffeg33/bg10/affeg",
  "32/eg17/bffffeg11/eg37/efffefbfffeg15/eg31/efffffffffeffffffffbffbg11/bg50/bg41/bffbg3",
  "2/bg342/efefffffffffeg43/ag27/eg19/efffeg28/effffffeffeg14/bg17/bg20/eg11/eg122/eg16/b",
  "fffffeg72/efefffffffffeg25/eefffffeg239/eg50/ag29/eg10/bbg34/bg18/eg28/bffbfffffffffef",
  "eg23/bg55/eg17/efffffffeg11/eg14/eg18/effffeeg10/eg109/"]

/-- Packed bitset 38 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask38 : Nat := sunMask% [
  "g36/efffeg13/eg15/eg35/eg31/effffeg10/efffffffag29/affffeffffbeg45/efffffeg14/bffbg11/",
  "eeg16/effbffag49/eeffeeg52/eeefffffffffeg140/bffbffeffag14/effeg11/eg149/eefffffffbg23",
  "/effbefffffefffffffag14/bg14/bffbffbfffbg151/eg23/ag147/bg16/eg13/eg15/eg53/efeg48/ag5",
  "3/affefffffeg26/eg34/eg47/eg24/ag22/eg18/bffbg11/bg392/bg59/bg20/eeg11/eg13/eg23/effeg",
  "47/effffffeg25/efffffefffeg49/bffffeg10/eg31/bffbfffffbg17/afeg33/abg10/eeg31/bfffffeg",
  "75/efffffffefffeg19/effeefffffeg47/eeg42/effeg12/eg37/effffffffeeg25/ag33/efffffffbg15",
  "/eg13/bg77/bg35/bg47/bg89/efffeeg17/eg18/eg14/eeg18/efffeeefffffffffeeg109/"]

/-- Packed bitset 39 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask39 : Nat := sunMask% [
  "feg11/eg22/efffeg25/efffeg26/effefffffeg36/bg18/bbg10/bg17/bffffbbg52/eg19/bg10/bfffef",
  "fbg16/bfffffffffbfffffeeg35/eeffeeg52/efefffffffffefeg109/eg10/eg17/bffbffeffag14/eefe",
  "ffffffffaffeg17/bg21/eg14/eeg12/effffeefffeffeffefffffffeefffeg35/efeffeeffffeffefeeff",
  "fffffbeg22/effbeffeg10/ag11/bffag14/bffbffbg138/affeg13/eg12/effefffffffag11/efffeg13/",
  "bg12/affefffffeg122/efffeg15/efeg65/eg12/eg23/affffffffeg26/bffffffbg10/bffffffffefffb",
  "g76/bg53/eg22/eg18/bffbfbffffffbffbg23/bffffffbg440/efeefffffffebffeg13/eg23/effefffff",
  "fffeffffffbg19/bfffbfffffffefffeffefeeg22/efffffefffeg14/bfffbg30/bffffeg10/eefffffffe",
  "g39/efffffffffefeg33/effffffeffffeeeg13/efffeg12/bfffffeg10/eg47/eg234/eg10/ag17/ag10/",
  "efffffffbg11/afffeffffffbffffffbffffbg17/eg112/eg25/bffffbffffeffeffeg30/bg19/affeg223",
  "/"]

/-- Packed bitset 40 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask40 : Nat := sunMask% [
  "feg41/eg22/efffeg35/eg36/bg19/bfffbg29/bg19/effeg30/efffffffeffeefffffffbfffbffffffbff",
  "feffbfffbg11/afffffag13/efeg31/eefffeg52/efefffffffffefeg109/eg10/ag17/bffbffeffag14/e",
  "efeffffffffeffeg150/efffffffafffeg19/effbfffffeffffffffabg10/bffaeffffbg11/bffbfffbg13",
  "4/effeg13/eg23/ag11/efffeg13/ag35/bg17/bg23/bg11/bg23/bg18/efefffefffffeg73/eg26/eg23/",
  "affffffffeg26/bffffffbg10/affeg163/efffffffffeffffffffbffbffffffffbffbg23/bbg446/efeef",
  "fffffffag43/ag15/bfbg17/abg10/efffeffefeeg22/efffffefffeg14/afffag35/eg10/eefffffffeg3",
  "5/efefeg45/eg11/eeeg13/eg16/bfffffeg72/effefffffffeg23/efffefffffeg48/eg11/eg125/bg17/",
  "ag18/bg11/afffeffffffbffffffbffffbg17/eg109/eg28/bg46/bg36/eefffffefffeg25/eg10/eeg10/",
  "efffeg13/effffefffffeg10/eg109/"]

/-- Packed bitset 41 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask41 : Nat := sunMask% [
  "feff3afdff7dfcff70fffffffcff2ffdffb9ffff22fcfff4fcff2ffffffffeffe6ffff20feff20fffffffd",
  "ff39fffff0fcff64fcff20fc40f0fe456cfff664fffffff8902ff888b8ff0025f80420f8f03ffaf8a8fcfc",
  "fcffa0f0fe4474ffffffff1139ff18f0fa0420f80220fc0f24fffffffc0f64fffffff83f2ffccffcff2f64",
  "f8ff24f80f3ffbffbdfcffe6ffff24fa0f24fffffffd1f3fff0ff4fe2f26f80f24fcf022fe676eff0262ff",
  "fffff8102ff899baff0022f8042af8022fffffaafdf4e6ff2022fa002g15/18f2f80422f80036fd9fb1fdf",
  "f7g14/99f3ff99fb9ffbfb1f99ff1f99f3fffffb9fdfff5ffbf33fbbf33fffffffd9f39ff9ff1fffffffbf",
  "f33fcc12fff456ffc026ffffffff8902ff9a8bfff002ff8062ff8943ffefceffdf4ffff646ffaf02ffffff",
  "ffd113ffffffff8042ffffffffc4ff4feff6ffccf64fffffffc5f6ffccffeff4fe4fc5f64fc4f6ffeffeef",
  "cffe4ff6f6cfe4f74fffffffd5f7fff7ff6fc4f6cfc4f64fc8ca8fccdecfceae8fffffff89caffcccfcffc",
  "9a8f88cfaf888affaf8a8fefcecffa8a8faaaaaffffffffbbbbff99f9fecdeef9f8aaff88affcddeffc8af",
  "ffffffffdddfff8a8bfff88aff98caff888affaf9bffffcefffa8affa88afffffffffbbbffff8fffffffff",
  "88aaffd1ff1fffffffc8fe0fffffff9fffff88ffcff1fe0f88fe8fc0feffafff8feffeeffafe8ffffe4fff",
  "ffffd1ff9ff2ff2f80fe0ff4fe0fffffffc4decfcff64g13/88cbcff106ff8f426f888affaf8bcfffce4ff",
  "f024fa0066fffffffd113dff1dfdf80424f840f6fc04b0fc45ecfc0fe0fffffff818aff8a8bcfffffff915",
  "b1fc44effffffffcf4e4ff35b1g13/d99b9ff4df4f804a0g13/d55fcg13/910ffff88f8ff20f2f904f0ff8",
  "8fffbfafaffffffff30f0ff88f8fffffffdf1f9ff08f2f90cf8fb22f6fd1975fd557dff1371fffffff9517",
  "ff999ffff1171f91771f9117ffff9f9fdfff7ff3f75ff5575g14/19f1fd5575fffffffcf8b8fffffffcaaf",
  "8fffffff8f8bff8b8b8ffafb8f8acb8f8f8bffaf8b9fcfcfcffb9b9fff8b8fffffffdfdb9ffa8f8f8ecbaf",
  "8acbffcf024fc456cff0260fffffff8146ff888b8ff4f64f80420fc8f2ffffffffcf6e4ffa8a8fa4028fff",
  "ffffffd7dff3af2f80524f88020ffaaafffddffff8ag10/99bfff88bfffaaafff9dbfffbaaffff9affffce",
  "fffb9bfff8bafffffffff99bfffa8ffff8cefffc8afff9830fcc57cg13/ab23ffcccfcff8030f884f8f8f0",
  "3ffbfcf8fcf4fffffffffaa272fffffffd9139ff88f0f98430f8883g110/c2fa0fd757ffcaae8fffffff8b",
  "82ffaa8f8ffa8a8fd6464f8202ffaf8a8fff5e4ff2ff0fa2020fffffffd7f3bff2af0f924a0f8a020fcf46",
  "cfcc56cfca260fffffff9f17ffccdfdff8f6ff88e60fcc47ffaf9e8fcf4e4g19/d9979ffd8f0f88cf8f884",
  "e0fffffffd557dg13/d546ffdccfdfff464ffc464fccceffefceefcf4e4fff4e4ff6666g14/4cf4ff4464f",
  "c4464fc0120fffffffd6664fffffff8f12ff899b9fffffffb24f2f888affffeecfffffffff0f0fa4220fff",
  "ffffd1139ff28f8f80420f81830fc0320fdd77dfc1360fffffff8172ff88bf8ff0334ff072aff032ffbfbb",
  "ffcf7e4ff2320fa0320g14/4ff6f82f20f8a330ff777ffd5f7ffdg12/557ffdddffff55fffdfdfffdd57ff",
  "ffdfffdfdffff777fff557fffffffff557fffddfffdddfffd557ffd0020fd456cfd0260fffffff9182ff98",
  "9b8g13/9442ffbf9b9fdffe5ff22a6fb0020ffffffff9139ff4cf4f90420f90020fd1139fcc5fcfc02f0ff",
  "fffff8153ff888bfff1034fc4474ff447ffaf8b8fcf4f4ff3131ff0130g14/09f0fa0430f80830fcffa0g1",
  "0/60fffffff8ff2ff8ffb8ffffacf8ff20fcff2fffffa8fcffefffff28feffa8fffffffdff3bfffff1f8ff",
  "a8g222/"]

/-- Packed bitset 42 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask42 : Nat := sunMask% [
  "feff32fdff7dfcff70fffffffcff2ffdffb9ffff22fcfff0fcff2ffffffffeffe6ffff20feff20fffffffd",
  "ff39fffff0fcff20fcff20fc00f0fc456cfff664fffffff8102ff888b8ff0021f80420f8f03ffaf8a8fcfc",
  "fcff20f0fe4474ffffffff1139ff18f0fa0420f80220fc0f24fffffffc0f64fffffff83f2ffccffcff2f24",
  "f8ff24f80f3ffbffbdfcffe6ffff24fa0f24fffffffd1f3fff0ff4fa2f26f80f24fcf022fe676eff0262ff",
  "fffff8102ff899baff0022f80422f8022fffffaafdf4e6ff2022fa002g15/18f2f80422f80032fd9f31fdf",
  "f7g14/99f3ff99fb9ffbf31f99ff1f99f3fffffb9fdfff5ffbf33fbbf33fffffffd9f39ff9ff1fffffffbf",
  "f33fc012fff456ffc026ffffffff8102ff9a8bfff002ff8062ff8103ffefceffdf4ffff646ffaf02ffffff",
  "ffd113ffffffff8042ffffffffc4ff4fcff6ffc4f64fffffffc5f6ffccffeff4f64fc5f64fc4f6ffeffeef",
  "cffe4ff6f64fe4f74fffffffd5f7fff7ff6fc4f64fc4f64fc88a8fccdecfcaae8fffffff898affcccfcff8",
  "9a8f88cfaf888affaf8a8fefcecffa8a8faaaaaffffffffbbbbff99f9fecdeef9f8aaff88affcddeffc8af",
  "ffffffffdddfff8a8bfff88aff98caff888affaf9bffffcefffa8affa88afffffffffbbbffff8fffffffff",
  "88aaffd1ff1fffffffc0fe0fffffff9fffff88ff8ff1fe0f88fe8f80feffafff8feffe6ffafe8ffffe4fff",
  "ffffd1ff9ff2ff2f80fe0ff0fe0fffffffc456cfcff64g13/888bcff102ff8f426f888affaf8bcfff4e4ff",
  "f024fa0026fffffffd113dff19f5f80424f800f6fc00b0fc45ecfc0fe0fffffff810aff8a8b8fffffff915",
  "b1fc44effffffffcf4e4ff31b1g13/d11b9ff4df4f804a0g13/d55fcg13/910ffff88f8ff20f2f904f0ff8",
  "8fffbfafaffffffff30f0ff88f8fffffffdf1f9ff08f2f904f0fb22f2fd1171fd557dfd1371fffffff9117",
  "ff999ffff1171f91771f9117ffff9f9fdfff7ff3f71ff5575g14/19f1fd5575fffffffcf8b8fffffffcaaf",
  "8fffffff8b8bff8b8b8ffafb8f8acb8f8f8bffaf8b9fcfcfcffb9b9fff8b8fffffffdb9b9ffa8f8f8acbaf",
  "8a8bffcf020fc456cff0260fffffff8102ff888b8ff4f64f80420f80f2ffffffffcf6e4ffa8a8fa0020fff",
  "ffffff57dff3af2f80520f80020ffaaafffddffff8ag10/99bfff88bfffaaafff9dbfffbaaffff9affffce",
  "fffb9bfff8bafffffffff99bfffa8ffff8cafff88affd9030fcc57cg13/ab23ffcccfcff8030f884f0f8f0",
  "3ffbf8f8fcf4fffffffffaa232fffffffd9139ff88f0f98430f8803g110/c2f20fd757ffcaae8fffffff83",
  "02ff8a8f8ffa8a8fd6464f8202ffaf8a8fff5e4ff2ff0fa2020fffffffd3f3bff2af0f92420f82020fcf46",
  "4fcc56cfca260fffffff9f17ffccdfdff8f6ff88660fcc47ffaf9e8fcf4e4g19/d9179ff98f0f88cf8f880",
  "60fffffffd557dg13/d546ffdccfdfff464ff4464fccceffefceefcf4e4fff464ff6666g14/4cf4ff4464f",
  "c4464fc0120fffffffd6664fffffff8f12ff899b9fffffff924f2f888affffeecfffffffff0f0fa0220fff",
  "ffffd1139ff28f0f80420f81030fc0320fd577dfc1360fffffff8132ff88bb8ff0330ff0722ff032ffbfbb",
  "ffcf7e4ff2320fa0320g14/4ff6f82f20f82330ff777ffd5f7ffdg11/d557ffdddffff55fffdfdfffd557f",
  "fffdfffdfdffff777fff557fffffffff557fff5dfffd557ffd557ffd0020fd456cfd0260fffffff9102ff9",
  "89b8g13/9002ffbf9b9fdffe5ff2222fb0020ffffffff1139ff4cf4f90420f90020fd1131fc457cfc02f0f",
  "ffffff8113ff888bfff1030fc4474ff447ffaf8b8fcf4f4ff3131ff0130g14/09f0fa0430f80030fcff20g",
  "10/60fffffff8ff2ff8ffb8ffffa8f8ff20f8ff2fffffa8fcffefffff20faffa8fffffffdff3bfffff1f8f",
  "f20g222/"]

/-- Packed bitset 43 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask43 : Nat := sunMask% [
  "fefffffdfffdfcg17/dffffffffeffcfffcfdg35/dffbffffffafcffecfdffeefdfffdg11/dg13/9fff9ff",
  "fffffdfffdf9ffbffbfff9g28/bbfffffbfbffb9fdfffdfcffedfffffffcffecg13/cfffcffffeffcffecf",
  "bffbffbfffdg13/bg11/dfffffffffeffffaefdffecfffefffffffefffffbg13/dfbfafff9fffdfdfffdfb",
  "g17/9fffff9g17/8fafdfffbfdfcfeg217/cfffdfffffffdffecg17/effffeffcffeffdfffffefffeg25/d",
  "fffffffffefcffecffffeefcffefffffeffcffeg26/cg11/ag17/bg14/bffffffffeffeg128/cffeg14/9f",
  "fffffffeffffffffdg56/effffffffcffecfcffedg13/cfcfffffffffcfcfefffbbffefffefffffffffbff",
  "fffdfffffffffdfdfffffdfffcfcacfffffffdfcfffdfffffdfff8g13/9fffcg33/dg15/dfdfffffdfefbf",
  "efag13/dfffcg21/8fafffefffdfcfcfff9g23/9fffffffffdf9fbfffcfff9fff9fffefeg125/8g15/8fcf",
  "ffffffffcfcfff9bffff9f9fffffffff9g17/dbbfff8fafffcfefffcfffcfcedfeffeeffffeag13/9f9f9f",
  "fffeg28/bfffffdg17/afaf9fdbffdfcecg325/effeffdfffffeg17/af8fffffffffdfceff9f9bffaf8g15",
  "/bf9fffffffffdffbffffafff9fdaffdfceffcffedfcffecfcffe8g13/cffffffffeffffffdfdfffffafff",
  "ag25/dfffbfffffaf8fff8fdfffdfffffffdfffdg19/dfdfdfffdfffffdfffdfdfffffdg35/dfffffdfdfd",
  "fdfdg13/dffecg13/9fff9g11/efdffbg35/bbfffffafbfffffffffdfeffeffffffffeffeag21/bffffffe",
  "g22/bfffbfbg19/efaffacfffffcg109/dfcedffffecffffe8g15/9f8g13/dfdfffffbfdfffffffffbffff",
  "f9g11/9bbg10/bbfffcfcg109/effeg11/eg14/8fffdffffeffdfffdfdg35/dg11/affeeg222/"]

/-- Packed bitset 44 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask44 : Nat := sunMask% [
  "g13/eg29/eg62/eg56/bg44/bg23/eeg17/eg10/eefffffffbg17/bg21/effffbg42/ag59/efffffbfffff",
  "eg337/effeg26/eg11/ag368/bg24/bg79/bfffbg53/eg49/bfffbfffffeg143/eg21/bg83/bfbg57/bfbg",
  "391/afbg15/bfbg17/bfffbg17/efffffeffeag22/eg14/afffag35/ag155/bg59/bfbg27/ag21/bg33/bf",
  "bg19/effffbffffffeg124/ebg15/bfag21/bg17/bg11/bg12/bffffffeg124/eg23/eg56/bg226/"]

/-- Packed bitset 45 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask45 : Nat := sunMask% [
  "feg11/eg26/eg56/effefffffeg125/eeg17/efffffffeffeefffffffbg39/effffaeffffeefffeg31/ag5",
  "7/efefffffbfffefeg217/eg14/eeg17/effffeffeffeg12/eg35/efeffefffffeffeffeffffffffeg29/e",
  "g53/effeg128/effeg89/eg126/ag17/eg61/bfefag41/afffffffffefeg45/efffbfffbfffffeg141/efe",
  "fffffffffeg11/bfbg33/efffffefeg547/effeffefffffefffag22/eg14/afffag35/efffffag131/eg17",
  "/bg11/eg61/effeg11/ebg21/bffffffeg26/bfbg19/efaffaefffffeg125/eg15/bfag21/bg17/bg29/ef",
  "eg109/effeg92/affeeg222/"]

/-- Packed bitset 46 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask46 : Nat := sunMask% [
  "g109/dfffdg25/dfffdfffffffdg15/dg47/dg119/efffffbg13/dfffafffdg29/dfffffdg17/efefdffff",
  "fffefeg217/dfffdg11/dg17/effffeffcffeg48/efcffeffffffeg10/effeg29/eg29/bg14/bffffffffe",
  "ffeg128/effeg23/eg65/eg11/efffffedg27/effffffbffffffeg39/eeg24/bg13/bg37/dg27/bfeg41/d",
  "fafffffffdfcg29/dg21/dfffffffefeg125/bg15/cfcg15/dbffffdfdfffffffffdg23/cfffffcfffffdg",
  "543/dfffdfffffffeffe8g37/afffag35/ef8g21/dg19/dfdfdfffdfffffdfffffdfffffdg45/dfdg18/ed",
  "g17/9g52/bg35/eag77/efaffag125/eeffffeg18/ag69/efeg139/8g11/dg53/affeg223/"]

/-- Packed bitset 47 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask47 : Nat := sunMask% [
  "g139/bg17/bffbffbg32/bg11/bg456/eg17/efffffffeg11/eg39/eg11/eg10/effeffeg26/eg11/ag17/",
  "bg14/bg158/bg86/eeffffeg35/bffffffeg65/bg13/bg65/bg107/bg153/eg16/bg35/bffffffag43/bff",
  "fbg59/bg455/efeffeeg37/afffeg35/eg151/bfffbg59/bfbg23/efffag77/effffbffffffeg118/eefff",
  "feeg17/ag52/bg11/bffffffeg124/eg14/ag65/bg226/"]

/-- Packed bitset 48 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask48 : Nat := sunMask% [
  "g11/dg19/dffffffffbg11/ag17/e5g13/dffbffffffffcffeffdffa9fdfdf5feffeg28/cf5fcffedfffeg",
  "11/efffffff7g17/dfffefffefdeffdfeedfcffedg10/e4g13/cfffefffff6f8fffdfffffffbfffdfcffef",
  "ffffe5g13/dfffffffffefeffaffdffacfdfff7fffffefff7fbg13/9fdfafffcfefffffffff7bffffffafd",
  "f4f6fffcfffbfdbg18/ef9ffbff9fcbeg111/7efffffeffefeeg14/bfffffff6ag10/7bg10/7fffffeefff",
  "ffbg10/7fffffffffef7effffffffcfff5g11/dg17/effffecfcffeg12/efdfffdffffeg24/efcffeffdff",
  "ecfcfeeffeffeffeg26/bff8ffffffffeg10/efffffefffbffbg11/bffffffffeffeg14/dg23/bfffffffd",
  "g11/dbffbfdfffffdfffffdg23/dg12/bg14/efff7g23/6fdfffdfffffffefffefefffefffffdg17/dffff",
  "fefcfffffffffcfffffffcffeffeffe4g13/ag11/8ffafffffaffafffefffff4ffffe5fbg15/dfffffffcg",
  "17/dfffffeffe8g13/afcg18/effffffffdfdeefffdfdg13/dffbdfffffef8fcag14/dfffcg23/afff7f6f",
  "9fff5fffffffbfefafffffffffefdfffdfffffffffdfffffffcfff9fcfffbfefefffffffdfffdfffff9g13",
  "/bfdfffff7fffbg15/9fdfffffffff5g21/dfffdf7fffffffffcfefffffffffefffag13/8fcfefffffcfff",
  "ffffffdbffbfdf9fffdfffffdfdg13/dfffdfffcfffffdbff9fdg150/afffffbfffffag23/bg23/efffffe",
  "g218/effe7fffffffffeebg13/ag19/7effafefbg13/bg23/bfeaffffeabfeffedfeffecfefff0g13/efff",
  "fffffeffafff5fffffffafffafeffecg23/dfffffefafffffbffeag33/efffffee6fffff7fffeeffffefef",
  "efeeg28/efffffeefffffeeg16/e4g13/eg15/7ffffeffffffcg28/bdg10/bfffffbafeffeffffffdffffe",
  "8g22/bcffffafffffeffffffffeffedfffffdfbg21/efaffaffffffefff7fffdg23/dfdfffff5fffdfffff",
  "ff5fffffffffdfdg29/dfffdfdfffdfffffff6edfdfffcfff6e8g13/dfffag15/eaffffffdfdffedfffeef",
  "ffffbg12/dfffffffdf7fffdfef8fff5fdfdfffcfefef4g13/cfcfffffcf4fdfff5fff4fffffefefdf5f5f",
  "ffdf5fffdg19/efef4fffdfcfcfeg39/df8ffedffffeffffffffdfffffffffdg25/8ffeg223/"]

/-- Packed bitset 49 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask49 : Nat := sunMask% [
  "g11/dg73/dg11/cfffffffffdfdfff5feg35/dfffdg49/efffffdg21/4g17/efffffff8fffdg11/dg25/df",
  "ffffffffeffffbfffffbdfdfff7g29/afffeg11/7bffffffeg35/ef9fffff9febg218/cfff5g11/dg17/ef",
  "ffffffcg15/eg35/efcg11/cfefffefffffeg29/8g25/eg18/bffffffffeg233/dfffffffffdg25/dffbff",
  "fffbg44/dg17/dfffffefff8g15/eg51/dg11/afeg15/dfffeg23/afff7fff9fff7fffffffffefag25/dff",
  "fffffefff9fffffffefffffffffdfffdg31/bg15/9g37/dg27/bg17/eg16/bffffff9g25/dfffffffeffff",
  "ffbg440/eg15/bg33/7fffffefbg13/bg23/bfffffffebbfefffdfffffffefff0g25/bfff5g11/bg35/efa",
  "fffffbfffbg57/efeg33/efffffeg25/4g70/bg11/bffffffbg268/bg206/9fffdg49/ag226/"]

/-- Packed bitset 50 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask50 : Nat := sunMask% [
  "g85/dg11/cfffffdg45/7g55/efffffdg21/7g23/7f9g17/dg23/dg14/bffdg39/afffffefffffffff7bg2",
  "0/bg21/efbffbffbfeg123/eg37/7g11/7g23/7g63/dg53/dg11/cg11/eg29/cg44/bffffffffeg62/bg20",
  "6/9ffbfffffbg20/bg23/dg23/efffag15/eg27/dg23/dfffffffffefcfeg159/bg17/dg35/df7ffffffff",
  "fdg33/efffffeg43/dfffffffeg447/eg15/bg33/7g21/bg23/bfffffffefbfeg11/efff2g25/bg11/eg39",
  "/efafffffbfffbg33/efffffff6g17/eg33/efffffeg267/dg17/dg35/dg62/bffffffffdg35/dfffffdg1",
  "55/8g17/dg35/8g226/"]

/-- Packed bitset 51 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask51 : Nat := sunMask% [
  "g31/dg65/cfffffffffbfdfdg35/dg57/efdg39/dg11/dg17/dg41/dfffffdfffffffffeg19/bfdfafffcf",
  "eg17/efdfdg11/dg19/ef9fffffbfeg219/eg33/efffffffcg15/efdg33/efcg11/cg11/eg29/cg29/bg23",
  "/eg41/bfffffffdg11/dg41/dg135/efffeg13/bg11/cg11/efffefffffeg31/cg23/eg17/efcg27/dfdg3",
  "3/8fcg49/eg17/eg33/cfffffcfffffeg35/dg27/dg31/dfffdg11/cg11/eg17/efefefffffeg51/cfffff",
  "dg441/eg13/eg39/eg17/bg23/bfffffffefbfeg11/efffeg25/eg11/efffeg35/efafffffbfffbg215/bg",
  "97/bg43/dg59/dfffffdg127/efffefeg13/cfcfffffcfefffffffffcfffffffefdg33/efefcfffffeg45/",
  "dg53/8g226/"]

/-- Packed bitset 52 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask52 : Nat := sunMask% [
  "g11/dg19/dg20/ag35/bffffffffcffefffffa9fdffffffffeg32/dffeg53/efffffedfcffeg11/eg14/cg",
  "11/cg17/cffeg35/afffffbffdfffffffffefffffbg13/bfdfafffcfeg19/dfcfffffdfffffdg19/ef9fff",
  "ffbfefeg217/eg15/dg17/effffedfcffeg12/efdfffdg29/efcffeffffffcg13/eg29/effffffffeg20/b",
  "g14/bffffffffeffeg233/effeffedg25/cffffffffbffefffefffffcg31/cg26/ebg13/bfcg18/effffff",
  "ffdfdeffffdg27/bfeeg18/eg23/efffffeg17/eg33/cfffffdfffffefeg125/bg13/bfcfefffffeffffff",
  "fffdbffffffdfffffffffdg23/cfffffdfffffdg543/effedfffffffefff8g37/efffefeffeg32/afffffb",
  "g128/ecg70/bg18/bfeffeffffffdffffebg23/cg10/eg12/dg29/efaffag118/eeffffffefffeeg18/ag1",
  "5/eag52/efag149/dfdg17/dg35/affeg223/"]

/-- Packed bitset 53 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask53 : Nat := sunMask% [
  "g146/dcffffdceffffcg11/eg22/dfffffddfffffcefffdfeg15/9feg14/effffffffeffeffffffbg10/ef",
  "feg27/dfffffffaffb9fbg140/ddg11/bfffffbg22/bbg11/dg16/bg126/dg17/dffeffdfeffcdfeg14/dg",
  "35/cffeffddfeeffffffffdffffeg17/cdg10/e9fffffffeg11/effffffffag12/bfbfffdffffeffeffdg1",
  "2/dfffffdg24/dg11/dbg23/bg16/dfffffffffddfbg14/eg26/eg20/effeg32/effffffffeg17/eeg14/9",
  "fbfffdg11/bfbffffffeffffeeffffffffbg11/9fbfffdg11/dg16/effeg14/afcbg16/deffffffffdfdef",
  "fffdg18/bfffddg46/beg10/dcg29/eg17/cfffffcffffbg124/ebg16/ebebefffffefffffffffebg40/ef",
  "effffffffbfbg124/eg17/cbffffefffffdbffffeeg10/dg12/bg16/cfffffdffffffeg12/eg19/efffeff",
  "fffeg17/eg13/ebg20/effffffffbg125/beg16/bffbffffeg11/effeg17/ebeeg23/afffbfabg13/ebfee",
  "g13/ddg10/c9g10/efffefcffeg21/9fffffdffff8fffffbbffaffffffffdg30/dffffddfffffdffffffff",
  "fdfdg39/ddg47/beffffbg22/bg12/bfbffffffffafeeffbffbbffffffffdfffffffeg14/dffffffdfffff",
  "9fbfffbfeffffffffeffeg32/8ffag15/dg77/dg35/beeg15/bfbg16/eag46/eg16/dffffffffeg13/cfef",
  "fffdefefffffffffefffffffeg32/dffefeg51/efdg53/8ffeg223/"]

/-- Packed bitset 54 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask54 : Nat := sunMask% [
  "g146/deffffddeffffcg34/dfffffdffffffdefffffeg465/dffefffffffcdfeg50/cffeffdg12/dffffeg",
  "29/edfffffffeg20/bg14/bfffdffffeffeg15/dg42/dbg40/dg12/bg14/eg26/eg56/effffffffeg17/eg",
  "15/dg19/bffffffeg32/dg31/eg16/cg18/eg39/ddg47/eg11/dg47/cfffffdg147/efefeg15/ebg40/eg1",
  "2/bg161/eg23/bg29/eg338/eg18/dg10/edg10/efffeg32/dffffafffffbg12/dg30/dffffddfffffdg14",
  "4/bffffffffeffefffffbbffffffffdfffffffeg21/dfffffdfffffffeg44/affag131/eg34/eag46/eg15",
  "9/dg53/affeg223/"]

/-- Packed bitset 55 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask55 : Nat := sunMask% [
  "g147/dg11/eg11/eg35/cg111/bg360/dg10/cdg16/dg35/cfffffdg17/eg29/edg28/bg18/dffffeg24/d",
  "g24/dg11/dg41/dg154/dfffffdg47/dfffffdg28/eg17/efcg27/dfdg28/ddg47/eg59/cfffffcg129/eg",
  "17/efefeg15/eg41/eg241/eg19/efffeg23/eg171/eg39/eg69/eg14/dg10/edg10/efffeg32/dffffaff",
  "fffbfffbg39/dffffdffffffdfffffffffdfdg141/efefffffffbg38/dfffffdg16/eg35/ag96/dg36/eg3",
  "5/eg47/eg25/eg13/cfeffffdg12/efffffffeg32/dffefeg53/dg53/8g226/"]

/-- Packed bitset 56 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask56 : Nat := sunMask% [
  "g159/eg11/eg35/eg111/bg185/bg29/bg126/dg17/dfffffdffffcdg16/dg35/cfffffdg17/eg17/cdg11",
  "/9g28/bg18/dffffefffffdg43/dg11/dg41/dg27/eg47/eg35/eg42/9fffffdg11/bg41/dg48/cg27/dfd",
  "g28/ddg46/beg11/dg47/cfffffcffffbg125/bg16/ebefeg57/eg10/bg144/cg11/dfffffeg11/dg29/cf",
  "ffffdg19/eg19/efffeg38/bg20/effffffffbg233/bg28/e9g10/eg36/dffffaffffffbffeg39/dffffdd",
  "fffffdfffffffffdfdg88/bfffffbg22/bg23/afefffbg35/dffffffdfffff9g16/eg35/ag150/bg18/eg4",
  "7/eg100/dffefeg53/dg53/cg226/"]

/-- Packed bitset 57 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask57 : Nat := sunMask% [
  "g159/cg40/ddg12/eg447/dg17/dg10/cdfeg50/cffeffdg17/eg17/cdg11/dfffffffeg20/ag18/dffffe",
  "ffeffdg55/dbg23/bg16/dg12/bg14/eg92/eg33/dfffffdg53/dg31/eg16/dg17/deg39/ddg47/eg11/dg",
  "29/eg17/efffffcg147/efefeg15/ebg40/efeg10/bg161/eg23/bg29/eg12/eg19/efffeg37/eg263/eff",
  "eg14/dg11/cdg10/eg36/dffff8fffffbg43/dffffddfffffdg153/afffffbfffbg44/dfffffffeg44/aff",
  "ag131/eg34/eag46/eg100/dffffeg53/dg53/affeg223/"]

/-- Packed bitset 58 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask58 : Nat := sunMask% [
  "g111/df9ffddecffffeg15/9cfcffdefdffddecfffcbffffdbg10/dfdffdcg10/bdbfffddg10/9fa8g139/",
  "8ddffffddfffcdcfff9feg17/dffffdcg16/defff9dffffbg221/ddffdffffeffedfeg18/efffffdfcdfef",
  "fdffffffffeg12/dg25/dfffffddffdffdfb9ffffecfeg17/cdffcffdffdffdffff9ffafffffeg12/dfabg",
  "11/bfbfffdff9ffdffffdfffeffddffffddeg20/8fcffffffeffffffffbfcbffffdbg14/afeag16/cfffff",
  "ffffbdfag14/ebg25/eg11/eg53/eg10/defffffeg15/bdfffffcfffffcfeffbeafffffbg15/bg12/dbfff",
  "fdfdg13/dfdbbffdfefffffeg14/9fffdfffffffdfdfffdfdeg16/dg17/dffffddg47/cfffffefffdddfdf",
  "fbdfffbfeg16/dcg11/dfffffffffd9dfffbbg115/bbffffffffbg16/abefag13/bfebffeg32/bffffefaf",
  "ffffffbbfbffdffffffddfdg19/dddf9ffdffdfdfffdfdg21/dffddg11/dfffffffbffddffffdff9g113/b",
  "fffffeg19/efefefffefefffffffbfefffffeg15/eg12/bffffffffbfbbffffbbg220/dfffdfffffcfebfe",
  "g14/ddg10/cdffdfdfffffaffeg27/bfffffdffff99ffff9bg11/ddfdg27/dfdffddfdfdfdg46/ddfffddf",
  "fffffff9g25/bfff9g13/bffeg42/9fbfffffbfff9fdffb9g25/9bff9fffffdffffffffbfeg18/dg25/9ff",
  "bg119/bbffffeeffffeg15/bffag15/eafffffbg15/beag21/bfbffffffag124/eg14/9fffffffffcfdfff",
  "dfdffffffffag12/dffffbg11/bffffffffbffbg223/"]

/-- Packed bitset 59 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask59 : Nat := sunMask% [
  "g111/dfdg29/dg15/dg17/dfdfffdg17/dg153/dfffffffdfffdfffffdg19/dfffffdg17/efffdg227/ddg",
  "40/cdffffdg21/dg25/dg12/dfb9ffffedfeg17/edffdffdffdffdg28/bg14/bfffdff9fffffffdg229/dg",
  "35/cg41/dfffffffdg13/dfdfbffdg22/9g17/dfdg17/dg17/dffffddg53/eg11/dg23/dg11/dfffffffff",
  "dfdg120/bbg29/eg52/bffffffeg13/dffffffddfdg23/bffdffdg29/dffddg11/dg10/ddfffffffdg433/",
  "dfffdfffffffeffeg15/dg10/ddffdfdfffffag36/dfffffdg17/ddfdg27/dfdffddfdfdfdg46/ddfffdff",
  "fffffff9g25/bfff9g59/9fbfffffffffdffffbg36/dg58/bg119/bbffffeeffffeg18/ag71/eg124/eg24",
  "/eg55/bg226/"]

/-- Packed bitset 60 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask60 : Nat := sunMask% [
  "g141/cfdffdeffffddeffffdg23/dg16/dg13/edg139/9fdffffddg29/dfffffdg16/dffff9fffffbg234/",
  "dg20/efffffdfcdfeg24/dg25/dfffffdfffdg13/eg30/dg28/bg14/bfffdg10/dg125/eg26/eg65/eg17/",
  "eg35/bg42/dg28/eg14/bfffdg15/dg17/dg22/ddg47/cfffffefffdfdg51/dfdg147/afefeg16/bg40/ef",
  "eg10/bg33/ddf9ffdg32/dfffdg23/dfffffff9g445/effeg14/ddg10/ddg10/ag36/dffff9fffffbg12/d",
  "ffdg27/dfdffddfffffdg51/dg39/9g59/9fbfffffbfffbg41/dg29/dg25/bffbg126/effffeg18/ag71/a",
  "g139/dfffffffffcfdg27/dg25/bg226/"]

/-- Packed bitset 61 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask61 : Nat := sunMask% [
  "g143/dg10/effffcg17/dfdfffcg16/ddg10/dfedg139/bfffffffdfffffefffffeg17/dfffffcg21/bfff",
  "ffbg255/efffffffcdg26/dg47/dfeg17/cdffdffdffdffdfffffffeg20/ag14/bfffdffdfffffffdg12/d",
  "g22/9g19/dbg23/bg16/dfffffffffbdfbg14/eg189/dg20/dfffffffeg14/dfffdg15/deg16/dg22/ddg5",
  "8/ddg29/eg23/dg147/efffeg15/eg41/efeg20/dffdg23/bffdffdfffffdg23/dfffdg28/dff9g119/eg2",
  "3/eg37/eg263/effeg14/dg11/cdffdfffffffeg36/dffffbfffffbg12/dffdg27/dfdffddfdfffdg153/b",
  "fffffbg45/dg10/eg18/dg25/bffbg131/eg34/eag22/eg156/eg14/dfffffffffdfdfffdg23/dg25/bg22",
  "6/"]

/-- Packed bitset 62 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask62 : Nat := sunMask% [
  "g140/9ffdg22/bg10/dfdfffdg16/ddg153/ag37/dfffffcg21/bfffffbg233/eg35/dg21/dg47/dfeg17/",
  "cdffdffdffdg16/eg12/dfabg11/bfbfffdffdfffffffdg12/dg22/8ffffffffeg32/affag16/effffffff",
  "fbdfag118/dg22/bg17/bg44/dg20/dg22/dfffdg13/dg19/dg17/dffffddg64/bg24/cg11/dg10/9dffff",
  "bg142/efffeg19/eg37/efeg20/ddfdg26/dffdfffffffdg21/dfffdg11/dg10/dfffffdffdg119/eg23/e",
  "g37/eg263/ebfeg14/dg17/dfffffeffeg33/dffffb9ffffbbg11/ddfdg29/dfffffffdg48/dg58/bg45/b",
  "fbfffffbfffbg31/9bffbfffffdffffffffbg49/bg189/bg157/eg24/cg16/eg12/dffffbg11/bg11/bg22",
  "3/"]

/-- Packed bitset 63 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask63 : Nat := sunMask% [
  "g108/d9f99dfbbfbfd9b99dffbbbfdfbb9dffffffddffddfdfdfdf9b9ffffbbbfffffffddfddddffdddfff",
  "fffdbb99ddfb99fffb99dfdfdddbfbbbfffafafffffffffeeeeefaaaaffffffefefeeffeeeeafaafag12/b",
  "faafaefaaaaafafaaffabaaffaababfbbbbffffffbbfbbbc8af8888a8a8ffa889cfffc8fffffffceccedce",
  "eec88a8f8g12/8aa8f8cfa88888afa8bbaf88ffb89ef9b9d9f8b8ccdddfdfcfafcff88f8fff9f9fffffbff",
  "fffffccdfcfdcdfefccefffebafafffffffcaafdfcf8f8fcccfcfcdaf8fefafbfffffffc8dfcg110/99df9",
  "ffffff888cf8ffccfdg18/dcccfd88aff9aeaffaffffff88acf8dfddffeeeffe89bdf88f8cf89d9dffaabe",
  "fa9d9f99c88f88888f8fffba88ff88a8ffffffccccfcdcdcfd8faff8aaaaaaffffff98afd8eaaafaaaafaa",
  "f9a9898f8a98bbbbbb88dcc8999fd9cc8f88eaafaaffafafdf9f99ffffffcccfcedddffd8caffcafafaaff",
  "ffff88afd8ca9f88a88f888daf888f9f98999fb9889fcc99bdffeaag11/ab8fcfff8fffffffddfddffffff",
  "f9ce9ffaaabafffffffc8b9dfffffffa8af8f8fa98f8fe99f99b99faafbff9ff99bcfff889f88f8ff8888c",
  "f8888ffffffcfccccdfccffafa8f8afaeaaffffffafeadfcf8c888f8f888ff9888f8a99ffddddffffff9b9",
  "d9bdb8f8b9b8f8bff888bcf88abg12/dffcef8ba9fbg12/8ba8dbcb888baf8f8bcffdef8f889b9b999b8b9",
  "fcf999ddfcdffcccdccccff8cc8cf8cc8ffffffefeeeeffefee89acf8g12/8dacd8ef8cc89dcfd8ffadccf",
  "fffff999dd98d9cc8g108/9bf999f8af8988a888fff88acfa988g18/cefff8aaabafffffff99b9f9ffffff",
  "88ef8c89a9888fa8da99b9d9ccfcedbbbbfff88ff8ffffffff88f8cf88f8ffffffeccefcdccffc88a8f8aa",
  "aafbffffff88aaf8eeccfc8f8ffafba9ff8f98f8d999f9f898f8g108/9999fbc88ffa8a88f8ff88facf88f",
  "8ffffffddddfffcccfc88a8f8aaaafbffffff99bdf9eafafa8caff899b9f9afaafa9999f9ffffff999fffc",
  "8cf8faaafafff8f8fdfff9fffffffcccfffdccfefccefffaeafafffffff88afdfeaafafaabfafc9af8fff8",
  "f9fbbbfbff89fdffddfdffccfcffeccfffffeefffcccffffffffccccffccceffdecfffefeeffffffffcecd",
  "ffefccfffcfcffdedcfffccdffddddffcdccf99f9d9c89fc888a8c8ff88f8cfc8c8ffffffccccccdcccfc8",
  "8e8f8afabeaffffff88a8dccaa8c9888fc8d9a9c8cf88d89999f99d99df99f9ffc88f88ffffffff8888cfa",
  "8f8ffffffccccecdcdcec88a8fcg12/eabafaefaaaa8f8f8889e9888f9898dbd9998c98cf99fdd9ffcff98",
  "8cc9dffccd9cfcdb9g12/dcccfd9cecf9g12/ccedd9cecc9988dfb98dedb98fec999bddf988ddd9f9b99df",
  "9afa8f8a9f8ffaf88ffb988fffffffdfdddfdedfcf9a9fafbbbbbfffffff8a9d8feabaafffffff9a988ffa",
  "998ffbf9df8bddcg108/99b9d9caafcfcfe9c8fff8c8ffa9ccg18/cfecfcbbbbffffffffa8a8d8faf8c88f",
  "afc889a9c8cfecdc99b9d988b8e8g108/9d999feaafae88888eff999fefaaaeffffffcccdcedccdee8ca8f",
  "eeeeeeeffffffcaa8dfca888eca8f9e89a98edfdddff9999fa898ce999999d9ff99988f88ff888fcf8888f",
  "fffffdccccddcccef88a8f8bbbbbfffffff88a8fcdb9999888f8889a9888f889a9999d9889fc8999b99c88",
  "fc88888f8ffeccccf8888fffffffcccecddddfd88a8fag12/88f8d8ea8a88f88f8a89b98fffccdc999f998",
  "c98c8"]

/-- Packed bitset 64 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask64 : Nat := sunMask% [
  "g108/d9f99dfbbfbfd9b99dffbbbfdfbb9dffffffddffddddfdfdf9b9fffbbbbfffffffddfddddffdddfff",
  "fffdbb99ddfb99fffb99dfdfdddbfbbbfffafafffffffffeeeeefaaaaffffffefefeeffeeeeafaafag12/b",
  "faafaefaaaaafafaaffabaaffaababfbbbbffffffbbfbbbc8af8888a8a8ffa889cfff88ffffffdceccedce",
  "eec88a8f8g12/8aa8f8cfa88888afa89baf88ffb89af9b999f8b8c8dddfdfcfaf8ff88f8fff9f9fffffbff",
  "fffffccdfcfdcdfefccefffebafafffffffcaafdfcf8f8fcccfcfc9af8fefafbfffffffc89fcg110/99df9",
  "ffffff888cf8ffccfdg18/dcccfd88aff9aaaffaffffff88acf8dfddffeeeffe89bdf88f8cf8999dffaabe",
  "fa999f99c88f88888f8fffba88ff88a8ffffffccccfcdcdcfd8faff8aaaaaaffffff98afd8eaaafaaaafaa",
  "f9a9898f8a98bbbbbb8898c8999f99c88f88aaafaaffafabdf9f99ffffffcccfcedddffd88aff8afafaaff",
  "ffff88afd8ca9f88888f8889af888f9f98999fb9889fc899b9ffeaag11/ab8fcfff8fffffffddfddffffff",
  "f98a9ffaaabafffffff88b9dfffffff88af8f8fa98f8fa99f99b99faabbff9ff99bcfff889f88f8ff8888c",
  "f8888ffffffcfccccdfccff8fa8f8afaaaaffffff8faadfcf88888f8f888ff9888f8a99ffddddffffff9b9",
  "99bdb8f8b9b8f8bff888bcf88abg12/dffcef8ba9fbg12/8ba8dbcb888b8b8f8bcffdef8f889b9b999b8b9",
  "fcf999ddfcdffcccdccccff8cc8cf8cc8ffffffefeeeeffefee89acf8g12/89acd8cf8cc8998fd8ffadc8f",
  "fffff999dd9899cc8g108/99f999f8af8988a888fff88acfa988g18/8afff8aaabafffffff99b9f9ffffff",
  "88af8889a9888fa89a99b999ccfcedbbbbfbf88ff8ffffffff88f8cf88f8ffffffcccefcdccffc88a8f8aa",
  "aafbffffff88aaf8ceccfc8f8ffafba9ff8f98f89999f9f898f8g108/9999fbc88ffa8a88f8ff88facf88f",
  "8ffffffddddfffcccfc88a8f8aaaafbffffff99b9f9eafafa88aff899b9f9afaafa9999f9ffffff999fffc",
  "88f8faaafafff8f8fdfff9fffffffcccfffdccfefccefffaaafafffffff88afdfeaafafaabfaf89af8fff8",
  "f9fbbbfbff89fdffddfdffccfcffeccfffffeefffcccffffffffccccffccceffdecfffefeeffffffffcecd",
  "ffefccfffcfcffdedcfffccdffddddffcdccf99f9d9c89fc888a8c8ff88f8cf88c8ffffffccccccdcccfc8",
  "8a8f8afabeaffffff88a8d8caa8c9888fc899a9c88f88d89999f99999df99f9ffc88f88ffffffff8888cfa",
  "8f8ffffffccccecdcdcec88a8f8g12/aabafaefaaaa8f8f8889a9888f98989b99998898cf99fd99ffcff98",
  "8cc99ffcc99cfcdb9g12/dcccfd98ecf9g12/88edd9cacc9988dfb989edb98fec999bddf988ddd9f9b999f",
  "9afa8f8a9f8ffaf88ffb988fffffffdfdddfdedfcf9a9fafbbbbbfffffff8a9d8faabaafffffff9a988ffa",
  "998ffbf99f8b9d8g108/99b9d9c8afcf8fa9c8ffb8c8ffa9c8g18/cfecfcbbbbfbffffff88a8d8faf8c88f",
  "afc889a9c8cfecdc99b9d988b8e8g108/99999feaafae88888eff999fefaaaeffffffcccdcedccdee88a8f",
  "eeeeeeeffffff8aa8dfca888e8a8f9e89a98edfdddff9999f8898ce999999d9ff99988f88ff888fcf8888f",
  "fffffdccccddcccef88a8f8bbbbbbffffff88a8f8db9999888f8889a9888f889a999999889fc8999b99c88",
  "f888888f8ffeccccf8888fffffffcccecddddfd88a8fag12/88f8d8ca8a88f88f8a89b98fffccdc999f998",
  "898c8"]

/-- Packed bitset 65 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask65 : Nat := sunMask% [
  "g226/ag13/efffabg16/eeg23/affffaaafffaeg10/bag19/efffffffffeg19/eg41/eg15/eg18/efffeff",
  "bffefffffbfffffbg17/eg29/bfeeffefffffffeg240/bffaffbffefffffaeffffag26/bg11/bfffefbfff",
  "effffaeg11/efbffbfffffeg115/eag13/bafefffag25/affbffffffffeafbffffffffaaffafafffffafff",
  "bfbbfbbg17/bffffbfffffbfbffffbg48/bg11/bg25/bffffbbfffbffffffeffffbg36/affffbg12/effff",
  "faffffbbbg22/eg16/bg36/ag10/bbg17/bbfffbg136/aaefffaag24/effbg20/efffeebfffffeffffefff",
  "bfbffffeg38/efffffeg11/eg10/bafffffeg11/bffffbffffffbfbg123/afffffbfffeg11/eg17/efffff",
  "ffeg17/afffefefffffbfffffffffefbg232/eeffffabfbfefffffeeffffeffffffeeg16/effbfffffffff",
  "bfbfffbffffaffffffbffffeffffeg132/abg10/eg41/eeg10/baffffefffffeg27/effffbfafffffaffff",
  "eag17/eg25/effeag11/bfffffag11/eg331/bffaffbfffeg10/beg10/efffffeg20/bfffffbffaffbffbf",
  "fffffefffffffbfbbffffffeg10/bfbfffeafffbbfefffaafffffffeg16/bffbffffffffaffffeffffffae",
  "ffaebffffbaffffabffbfbffffeeg108/"]

/-- Packed bitset 66 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask66 : Nat := sunMask% [
  "g240/eg22/eg23/affffffag16/eg133/bg64/eeg10/eg456/bg13/bafefffbg25/ag11/eg11/aaffafaff",
  "fffefffbfbbfbg18/bffffbfffffbffffffbg86/bg16/eg41/bffffbg24/bbg22/eg53/ag11/bg18/bfffb",
  "g136/abffffbg53/eg16/bfbg43/eg28/bg18/bffffbffffffbg455/bfbfefffffeg13/eg29/bfbg15/bff",
  "fffffffeg132/eg11/eg41/eeg11/affffefffffeg32/bfafffffag65/bfffffag11/eg331/bffbffbg14/",
  "bg11/efffffeg20/bg11/bffbffffffeg17/eg10/bffffffafffbffffffbffffffffeg51/bfffffafffbfb",
  "ffffeeg108/"]

/-- Packed bitset 67 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask67 : Nat := sunMask% [
  "g226/bg35/eeg23/affffbfafffag11/bag49/eg41/eg15/eg90/eeg10/eg243/bfffffefffffbg77/bg16",
  "9/eg11/eg11/eeffefefffffeg196/bg23/bfbg76/ag11/bg18/bfffbg136/bag30/eg23/efffeg23/eg67",
  "/bg18/bffffbffffffbfbg452/affffefffffeg12/eeg16/eg12/bfbfffbffffaffffffbfffffffffeg132",
  "/bg66/affffeg40/afffffag71/ag11/eg334/bg29/eg26/bffffffffbffbffbffffffefffffffbfbbg17/",
  "bfbffffafffbbg14/eg40/afffffbffffbaffffabffbfbffffeeg108/"]

/-- Packed bitset 68 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask68 : Nat := sunMask% [
  "g262/eeg23/affffaaffffbg11/beg29/eg77/eg346/bfffffefffffbg48/eg10/bg12/effffbg122/eg59",
  "/eg165/bg53/bg113/bg233/eg49/efffffeg23/afffffeg11/bg13/bg133/eg55/efffeg253/effffffff",
  "fefffffeg61/bfffffffffeg199/bg38/effffffafffffag23/eg25/effeag17/eg11/eg341/eg22/eg35/",
  "bfffffbffffffeg28/bffffffaffffbg48/eg10/bffffffbg16/eeg108/"]

/-- Packed bitset 69 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask69 : Nat := sunMask% [
  "g263/eg23/afffffebg16/eg126/efffeffbffefffffbg23/eg29/bfeeffefffffffeg455/eg15/eg31/eg",
  "11/eeg10/eeffefeg202/bg12/eg11/bg23/eg53/ag11/bg17/bg173/eg23/efffeeg61/efffffeg22/bef",
  "ffffeg11/bffffbffffffffbg129/bg33/efffffffeg17/efffefefffffbfffffffffeg241/bfffefffffe",
  "g13/eg35/bg11/bfffffffffeg186/eeg11/effffeg33/effffffafffffag23/eg25/effeeg11/bfffffag",
  "11/eg334/ag29/efffffeg35/bffffffeg17/eg10/bfbfffeag36/bg11/affffeffffffafffbebffffbbff",
  "fffbfffffffffeeg108/"]

/-- Packed bitset 70 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask70 : Nat := sunMask% [
  "g115/bffbg11/bg65/bfffffbfffffbg43/efffefffffeeg18/bffbfaffffbbbfffbbfffbaaffffbabffbb",
  "bg12/eefffebffffafffbfbg13/efffffeg39/bg11/efffffbg336/efffafafffefffffbg13/eg17/abg10",
  "/bbfffffbffffbfffbfffffafafffbfbbffbg136/bbg31/effbffffffffeafbfffffffffbffbfeffbafeff",
  "fbffbfbbg19/bffffffffbg32/bg11/bffbffffffffbfffbfbffbbg36/bfffbfbg47/bg11/bg11/bfbfbfb",
  "g12/eg16/eg23/eg18/affffafffffbbffffbg13/bfffbfffffeg118/bg43/effbffffffffbffbfbffffff",
  "bfffbffffbbaaffffag19/afffag11/ag12/effffffeg10/eeg10/aafbfaffffffbffffbfffbffaffffafb",
  "fbfbfffffeg331/effeg35/effffffffeg11/eg20/eg25/eeffeeafffeeg18/eeffeg16/bfeg18/bbfffff",
  "ffbeeeffffeg131/bg11/bg42/eefffbffffbfbbffbbafffbbffffbbfbfffbg16/aafffffafffffag43/af",
  "bfafffbbbg17/effffbffffffeg115/bffefefffeag36/bbfbffffffffabfbfefbfbfbfffffbaffbebffff",
  "ffbbfffbfffffeg124/eg20/effeg26/afbfffffbbffbffbffffbaefffffffbfbbg14/bffbbbffffaffffb",
  "g20/effefffffffbbg10/aafffeg12/afffaaafffbabbfffbffffeeg108/"]

/-- Packed bitset 71 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask71 : Nat := sunMask% [
  "g262/eeg23/affffbbbfffbg11/babffbbg44/eg57/eg346/bfffffefffffbg32/bg11/bfffffbg20/bffb",
  "ffbg136/bbg31/effbffffffffeafbg14/efffffefffbg34/bg47/bg55/bfffbfbg47/bg23/bfbfffbg72/",
  "affffbfffffbbg18/bfffbg124/bg43/effbffffffffbffbfbg17/baffffag78/bbfffbg18/bffffbfbfbf",
  "bg444/eeffffaffffeg18/eeg19/bg20/bg11/effffeg199/bffffeg12/bg20/bffffffafffffag51/bbbg",
  "17/effffbffffffeg340/eg23/eg26/bfbffffffbffbffbffffffefffffffbfbbg17/bfbffffaffffbg23/",
  "eg37/affffaafffbabffffbffffeeg108/"]

/-- Packed bitset 72 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask72 : Nat := sunMask% [
  "g208/bg53/eeg18/bg10/bg11/bfffffabfffbg102/eg342/efffffafffeg19/eg17/abg10/bbg22/bffff",
  "fbbffbg169/effbfffffffffbfbg50/bg41/bg11/bffbg14/bg40/bg79/bfffbg12/eg40/eg18/bg10/bg1",
  "9/bfffbfffffeg165/bffffffffbffbg19/bfffffag78/bg23/bffffbg382/eg67/eeg28/efffeg18/eg35",
  "/eg204/bg12/bg27/ag57/bfbg17/effffbffffffeg120/efffeg49/eg40/eg124/eg23/eg26/bfbfffffb",
  "g21/bg226/"]

/-- Packed bitset 73 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask73 : Nat := sunMask% [
  "g196/bg11/bg122/eg434/efffffeg38/bg17/bg14/bffffffffbffbg172/bg29/bg107/bbg36/bg79/bg8",
  "7/bg19/bg175/bg30/bbfffffag19/efffeg75/bfffffffafbfffffffffeg439/effeeffffeeg77/eg209/",
  "bfffffbfbg27/ag58/bbg17/effffbffffffeg340/eg23/eg35/bg11/bffffffffbffbg223/"]

/-- Packed bitset 74 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask74 : Nat := sunMask% [
  "g256/efffffeeg23/affffbbffffbffffffbffffbeg19/efffefffffefffbg73/eg346/afffffefffffbg3",
  "2/bg11/bfffffbffffffffbg11/bffbffbg182/eg109/bg12/bg42/bfffbg75/bg87/bg19/bg175/bg11/b",
  "g19/bfffffeg19/eg35/eg23/ag29/bfbg447/efffefffffeg39/bg37/eg199/bg17/bg20/affffffaffff",
  "fag52/bbg17/effffbffffffeg340/eg23/eg28/bffffffbfffffbg35/bbfffffaffffbg48/eg17/bffffb",
  "ag10/eeg108/"]

/-- Packed bitset 75 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask75 : Nat := sunMask% [
  "g112/ddffbfbfffffddg33/bfffffbbg12/dffffddffffffffbb9dffbbg161/dfffcfefffcf8g17/dfffff",
  "cg21/dfbfffdfag327/ddfddffffa8fcffcg21/dffdffdffdffbffffaffeffffffffdffddfabffafffffff",
  "9bf99fffff8fbffbffddffeffdfdfff9faffebg23/dfeffddffffeg17/dffdffabfaffffffffdbf9fff9ff",
  "ffddffffbbfeg40/ddg10/dg59/dffffffecffbffdg21/ccefffcffffbfffffffag28/9bdffbffdfffdg11",
  "/ddfffdfabffdfcbg27/dfffff9g17/ddg16/dffffdcg15/dddfffffffffddfcdg21/efffffffff9bdg15/",
  "dffdfff9cc9fffffffffdddfffffffd9ddfffbefbg194/bfbbfffefefffffffffeg10/dffdg26/dffdfddf",
  "fdfbf9g19/dffddfdfffffffbf9fffffbffffdfffffd9fdg110/ddffffdffeffdffcg20/ddfffdddfdffff",
  "fffffeg15/efefefffffffdfdfdfffffffddg226/dfdddffdfecfcbfccg25/cdefdfcfcfffffbeffffffff",
  "dfdg15/9f9ddffd8fefddffffd99dfffffffffdffdg27/dfdffddfdfdfdg33/dfdddffffffffddfffddddf",
  "fdffddfffff9fdffddg25/dfffdfcg27/9g11/9fffff9fbfffff9fff9fdffdfffbffffebffbg23/dfffffd",
  "ffbg16/dffdg29/9fffbfddg109/dfdfdg10/dg34/dg15/dfdddfffdg21/dfddffffdg126/ceg21/dcefff",
  "dfffffcfffffeeg10/dfffffd9g10/dbffffdfffffbbg223/"]

/-- Packed bitset 76 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask76 : Nat := sunMask% [
  "g367/eg55/bg342/abffffeg38/bg17/bfffbg10/bbfffffbfbffbg233/eeg28/eg46/bbg36/bg106/eg60",
  "/bg226/bffffffeg99/bg139/efffffeg55/efffeg257/efefffeg39/bg29/bfffffffeg131/bg77/bffff",
  "fbg25/efffbg82/bg348/eg22/eg35/bg11/bg235/"]

/-- Packed bitset 77 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask77 : Nat := sunMask% [
  "g375/bg390/effeffeg38/ag17/ag14/bffffffbfbffbg233/eeg75/bbg431/bffffffeg99/bfffffbg459",
  "/effeg78/eg215/bfbg23/eg86/bg347/eg59/bg11/bg11/bg223/"]

/-- Packed bitset 78 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask78 : Nat := sunMask% [
  "g159/bfffffbbg34/bg171/dg25/dg21/dg345/dfcg24/dffdg13/bffeg14/abg11/bfbffffff9fbffbffd",
  "g12/dg29/dg34/affag20/ddffffbffeg120/cg75/bfffffffdg20/dfffffffeg70/dg70/bg24/dg11/dff",
  "fffffffd9dffffbffbg203/eg20/dffdg29/dg33/dg11/9fffffbffffdffffffffdg119/eg61/eg263/cbg",
  "34/dg42/dfffffdfffffbg11/dffdg29/dfffffffdg48/ddfffddg14/dg83/9fbfffffbfff9g41/dg58/bg",
  "347/eg24/eg16/eg16/dbg10/dbg11/bg223/"]

/-- Packed bitset 79 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask79 : Nat := sunMask% [
  "g1090/eeg28/eg17/eg28/bbg29/abffffebg106/eg32/bbg47/bg203/bfbffffffeg61/bfbg33/bfbg201",
  "/efffeg260/bg42/bg27/bfbg139/bg83/bg25/efffbg82/bg371/eg17/eg17/bg11/bg235/"]

/-- Packed bitset 80 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask80 : Nat := sunMask% [
  "g341/efffbg21/efffefefbfeg25/eg15/efffbg18/effebfffffffbg23/effeffffffbfag15/bfaffeffe",
  "fffbfbfffbg469/eg35/effffffffeg11/effeg35/efffbfffffbffbg26/bffaffbfeg15/bfaaffbffefff",
  "bbbg28/affbffebfffbeg23/eg20/bfffbg10/ag45/bg28/bbffbg14/bg29/bg170/bffffbg23/beffbbbf",
  "fffffeg49/efffffefffffafbg15/efffffeg11/bfbg11/bg129/abffeffbg22/efffefffffffbbg10/bbf",
  "fffefffefebffffbbg31/affbffefffffag23/eg29/afffffag11/bfffffbg128/afffefffffeg19/effff",
  "fffffeg25/efffffbfbfffffffefffbg16/bg40/bg17/bbffbfffffbffbffffffffbg41/bg19/effffffff",
  "fbg23/bfeg15/bg22/affabffaffbfbbg23/effbg16/abffafebfaefffffffbbbbbfffffeffbfbffffffeg",
  "334/bffffffeg22/efffffeeg10/eg23/bfffffbg29/bffeffeag31/efffaffffbg12/efffffffeffaefff",
  "fbbg16/eeg108/"]

/-- Packed bitset 81 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask81 : Nat := sunMask% [
  "g442/eg11/bg35/eg17/bffeffeg479/eg44/eg11/effeg35/eg47/eg17/ag41/bffbg53/bfffbg85/bfff",
  "bg244/beg11/eg49/eg11/bfbg15/eg17/bg143/bfffeg55/efffefefffffbg251/bfffefffffeg29/eg31",
  "/bfffffffffeg199/eg38/effffffafffffbg49/effeeg11/bfffffeg11/eg334/bg29/eg41/bg35/bffff",
  "feag31/efffeg17/efffffffeffaefffffbg16/eeg108/"]

/-- Packed bitset 82 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask82 : Nat := sunMask% [
  "g341/eg77/efffbg615/eg50/eg65/aefffffffffbbg36/bg49/bg338/bffffbbffffffeg55/eg29/eg11/",
  "bfbg145/eg55/efffeg259/efffeg67/bfbfffffffeg238/affefffag29/eg25/effaefffffffbffbbffff",
  "feffffbffffffeg341/eg22/eg41/bg35/bffeffeag53/eg10/bfffffbbg16/eeg108/"]

/-- Packed bitset 83 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask83 : Nat := sunMask% [
  "g1090/eg47/eg28/bbbg28/afffffebg139/bg48/bg203/bfbg68/bfbg33/bfbg201/efffeg331/bfbffff",
  "fffeg197/bg17/bg22/effeg458/eg17/eg265/"]

/-- Packed bitset 84 in the quad geo3r07neg y certificate. -/
noncomputable def certificateQuadGeo3R07NegYMask84 : Nat := sunMask% [
  "g1030/effffffffeg50/eg47/eg28/bbg29/bffbg53/bg89/bfffbg244/bfffffbg68/bfbg33/bfbg183/b",
  "g11/bfffffefffefffffffbg32/afffffeg65/bg17/bg128/bg39/eg31/bfbfffffffefffbg57/bg17/bff",
  "fbfffffbg11/bg71/bg23/bfeg15/bg22/effeg59/effeg395/eg41/bg35/bffeffebg31/efffeg17/efff",
  "ffffeffbfffffbbg16/eeg108/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R07NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R07NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R07NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R07NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R07NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R07NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R07NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R07NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R07NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R07NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R07NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R07NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R07NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R07NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R07NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R07NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R07NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R07NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R07NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R07NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R07NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R07NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R07NegYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R07NegYMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R07NegYMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R07NegYMask25
private noncomputable def m25 : Nat := (sunMask% ["g3240/"])
private noncomputable def m26 : Nat := certificateQuadGeo3R07NegYMask26
private noncomputable def m27 : Nat := certificateQuadGeo3R07NegYMask27
private noncomputable def m28 : Nat := certificateQuadGeo3R07NegYMask28
private noncomputable def m29 : Nat := (sunMask% ["g3240/"])
private noncomputable def m30 : Nat := (sunMask% ["g3240/"])
private noncomputable def m31 : Nat := certificateQuadGeo3R07NegYMask29
private noncomputable def m32 : Nat := certificateQuadGeo3R07NegYMask30
private noncomputable def m33 : Nat := certificateQuadGeo3R07NegYMask31
private noncomputable def m34 : Nat := certificateQuadGeo3R07NegYMask32
private noncomputable def m35 : Nat := certificateQuadGeo3R07NegYMask33
private noncomputable def m36 : Nat := certificateQuadGeo3R07NegYMask34
private noncomputable def m37 : Nat := certificateQuadGeo3R07NegYMask35
private noncomputable def m38 : Nat := certificateQuadGeo3R07NegYMask36
private noncomputable def m39 : Nat := certificateQuadGeo3R07NegYMask37
private noncomputable def m40 : Nat := certificateQuadGeo3R07NegYMask38
private noncomputable def m41 : Nat := certificateQuadGeo3R07NegYMask39
private noncomputable def m42 : Nat := certificateQuadGeo3R07NegYMask40
private noncomputable def m43 : Nat := certificateQuadGeo3R07NegYMask41
private noncomputable def m43c0 : Nat := certificateQuadGeo3R07NegYMask42
private noncomputable def m44 : Nat := certificateQuadGeo3R07NegYMask43
private noncomputable def m45 : Nat := certificateQuadGeo3R07NegYMask44
private noncomputable def m46 : Nat := certificateQuadGeo3R07NegYMask45
private noncomputable def m47 : Nat := certificateQuadGeo3R07NegYMask46
private noncomputable def m48 : Nat := certificateQuadGeo3R07NegYMask47
private noncomputable def m49 : Nat := certificateQuadGeo3R07NegYMask48
private noncomputable def m50 : Nat := certificateQuadGeo3R07NegYMask49
private noncomputable def m51 : Nat := certificateQuadGeo3R07NegYMask50
private noncomputable def m52 : Nat := certificateQuadGeo3R07NegYMask51
private noncomputable def m53 : Nat := certificateQuadGeo3R07NegYMask52
private noncomputable def m54 : Nat := certificateQuadGeo3R07NegYMask53
private noncomputable def m55 : Nat := certificateQuadGeo3R07NegYMask54
private noncomputable def m56 : Nat := certificateQuadGeo3R07NegYMask55
private noncomputable def m57 : Nat := certificateQuadGeo3R07NegYMask56
private noncomputable def m58 : Nat := certificateQuadGeo3R07NegYMask57
private noncomputable def m59 : Nat := certificateQuadGeo3R07NegYMask58
private noncomputable def m60 : Nat := certificateQuadGeo3R07NegYMask59
private noncomputable def m61 : Nat := certificateQuadGeo3R07NegYMask60
private noncomputable def m62 : Nat := certificateQuadGeo3R07NegYMask61
private noncomputable def m63 : Nat := certificateQuadGeo3R07NegYMask62
private noncomputable def m64 : Nat := certificateQuadGeo3R07NegYMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo3R07NegYMask64
private noncomputable def m65 : Nat := certificateQuadGeo3R07NegYMask65
private noncomputable def m66 : Nat := certificateQuadGeo3R07NegYMask66
private noncomputable def m67 : Nat := certificateQuadGeo3R07NegYMask67
private noncomputable def m68 : Nat := certificateQuadGeo3R07NegYMask68
private noncomputable def m69 : Nat := certificateQuadGeo3R07NegYMask69
private noncomputable def m70 : Nat := certificateQuadGeo3R07NegYMask70
private noncomputable def m71 : Nat := certificateQuadGeo3R07NegYMask71
private noncomputable def m72 : Nat := certificateQuadGeo3R07NegYMask72
private noncomputable def m73 : Nat := certificateQuadGeo3R07NegYMask73
private noncomputable def m74 : Nat := certificateQuadGeo3R07NegYMask74
private noncomputable def m75 : Nat := certificateQuadGeo3R07NegYMask75
private noncomputable def m76 : Nat := certificateQuadGeo3R07NegYMask76
private noncomputable def m77 : Nat := certificateQuadGeo3R07NegYMask77
private noncomputable def m78 : Nat := certificateQuadGeo3R07NegYMask78
private noncomputable def m79 : Nat := certificateQuadGeo3R07NegYMask79
private noncomputable def m80 : Nat := certificateQuadGeo3R07NegYMask80
private noncomputable def m81 : Nat := certificateQuadGeo3R07NegYMask81
private noncomputable def m82 : Nat := certificateQuadGeo3R07NegYMask82
private noncomputable def m83 : Nat := certificateQuadGeo3R07NegYMask83
private noncomputable def m84 : Nat := certificateQuadGeo3R07NegYMask84

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [12, 74550, 47079, 8141, 49889, 32236, 94355, 84761, 154045, 80361, 165450, 70110, 75903, 20557,
    27376, 59072, 212483, 213923, 25776, 192675, 45701, 51167, 82736, 264, 8344, 28495, 70143,
    81917, 102558, 74577, 240408, 95825, 79600, 431, 20367, 35207, 31753, 26016, 207702, 102343,
    95181, 217467, 51918, 403, 70320, 118539, 70273, 102383, 258829, 35614, 82825, 82800, 85186,
    135841, 52089, 173673, 204544, 136212, 123771, 85145, 150940, 217070, 222339, 231193, 163176,
    217047, 49512, 141257, 100354, 203298, 85599, 204134, 194180, 237487, 1607, 71698, 197209,
    31831, 39636, 110404, 70607, 82458, 1683, 145002, 95983, 168362, 48532, 145358, 156429,
    207810, 283142, 174839, 205900, 122032, 95140, 151121, 154804, 59887, 107520, 48604, 119788,
    76089, 9317, 118216, 27697, 207298, 168772, 96049, 28894, 246013, 33266, 50023, 35893, 9114,
    198667, 22189, 221577, 85421, 9941, 39901, 39552, 39691, 70701, 1618, 49532, 93364, 93397,
    976, 95213, 85337, 212080, 47631, 84865, 235740, 11791, 71908, 59592, 179012, 157719, 1749,
    243975, 121454, 76270, 251897, 1264, 244799, 47411, 33762, 83417, 141444, 60807, 308512,
    246210, 100488, 60585, 146770, 25902, 129723, 147493, 3415, 122318, 50988, 290795, 110723,
    229116, 157797, 122430, 61118, 259580, 21530, 137164, 138504, 272217, 3169, 257665, 85637,
    259514, 29221, 110633, 11124, 71271, 189309, 189322, 231277, 53692, 62060, 180455, 208495,
    86889, 135879, 163464, 141598, 50238, 261608, 55999, 248836, 80767, 147571, 104801, 131711,
    259616, 137266, 50267, 257001, 96610, 232502, 138998, 111767, 40935, 61750, 117413, 146457,
    34363, 263219, 128393, 37692, 40345, 97546, 158741, 83323, 96824, 198911, 26452, 211326,
    207002, 211329, 110886, 266727, 121429, 75326, 129912, 11911, 93607, 116512, 11330, 122551,
    172421, 208454, 92861, 172048, 222748, 184190, 214349, 29335, 86905, 86922, 107801, 37436,
    112301, 136965, 78073, 105121, 124924, 143167, 219695, 179134, 87273, 36233, 62373, 4047,
    124931, 40744, 168510, 163707, 13378, 131674, 4153, 206432, 51022, 2870, 83800, 179163, 62650,
    22739, 219493, 139032, 151697, 40985, 96693, 62821, 168880, 158140, 183768, 111927, 105379,
    213629, 83330, 306285, 118370, 286274, 208399, 97721, 213387, 34411, 41838, 83893, 83940,
    112694, 41165, 26995, 5146, 146028, 11077, 224456, 62076, 222416, 208179, 96986, 81969, 54693,
    11365, 237073, 142696, 199528, 80664, 163455, 37007, 93633, 169601, 180967, 229597, 48872,
    48886, 219667, 163900, 212629, 62244, 102946, 193330, 189821, 63276, 40669, 183756, 208574,
    80745, 123670, 138769, 308157, 13508, 146468, 155053, 259689, 237010, 222991, 112652, 93778,
    248763, 4444, 218564, 259644, 104951, 11573, 41792, 112058, 261694, 272409, 64135, 97794,
    109023, 164065, 223115, 97830, 223535, 244049, 105615, 278244, 132262, 143876, 175979, 64586,
    194502, 30916, 98169, 137429, 269536, 42102, 208938, 5351, 327814, 244867, 98266, 236248,
    14631, 264013, 200322, 289188, 327228, 106006, 261947, 137481, 328692, 98378, 318172, 220059,
    108192, 264115, 274517, 139560, 98484, 200428, 106206, 236273, 325421, 235802, 125312, 65361,
    32147, 257461, 159645, 84236, 176398, 297983, 283267, 14944, 65577, 65589, 242552, 310468,
    322872, 176442, 223231, 5752, 159925, 256977, 318897, 271953, 174206, 191905, 193725, 272639,
    46592, 191969, 271811, 322882, 170157, 5965, 302814, 276026, 209306, 170173, 194732, 322093,
    305361, 223004, 200833, 174260, 236006, 56220, 289295, 324301]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [125672, 273596, 186704, 259763, 160389, 242791, 6368, 43193, 204394, 66592, 193639, 6454,
    259849, 259859, 15799, 304663, 238369, 43441, 318520, 157133, 295938, 289980, 187114, 192366,
    180832, 279213, 299406, 197307, 262233, 292082, 195227, 173049, 120981, 311561, 282076,
    160699, 149045, 170625, 226576, 242961, 321442, 187322, 136478, 305544, 84511, 231629, 113958,
    184707, 247155, 325601, 323063, 114091, 307177, 140743, 184330, 140809, 325018, 117765,
    223248, 184781, 261329, 195615, 134310, 255204, 260115, 135704, 114364, 164892, 279842,
    223779, 317746, 201734, 212792, 211605, 291575, 57751, 89882, 260637, 222825, 121586, 17069,
    304830, 288721, 50601, 255309, 201775, 315074, 68060, 68072, 289575, 74025, 260180, 210170,
    119538, 260211, 149485, 223310, 284057, 302642, 164940, 89936, 291624, 276578, 265175, 149653,
    312660, 90023, 187826, 46701, 294219, 166384, 48239, 265191, 253020, 189616, 243392, 324859,
    280164, 288552, 279883, 255652, 260288, 157312, 174554, 260313, 260329, 271840, 7935, 180553,
    164965, 195884, 7958, 156091, 301469, 121246]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [51548, 20129, 38700, 8126, 20105, 31659, 35554, 25438, 20162, 85103, 115798, 115851, 25478,
    184935, 20350, 8260, 39177, 26313, 65, 20635, 184393, 8409, 35146, 49484, 79828, 92322,
    145138, 212075, 25586, 39218, 20867, 48039, 108763, 35550, 561, 104131, 59271, 175172, 173,
    47964, 32343, 52044, 31675, 256034, 8725, 20588, 29088, 36505, 25881, 9424, 277499, 70195,
    198537, 102901, 102722, 253256, 116080, 49551, 168071, 240184, 48095, 185617, 181853, 9777,
    36751, 39885, 3460, 189177, 192764, 102825, 53123, 9134, 82251, 22167, 84838, 52905, 33581,
    32411, 9603, 1088, 269244, 219590, 87058, 178980, 36565, 21679, 116328, 8991, 118171, 151084,
    50169, 173801, 108811, 154856, 144094, 86141, 77884, 189729, 11018, 92576, 29249, 186000,
    50856, 182082, 163604, 172497, 158351, 207020, 138870, 48556, 59829, 39570, 9056, 166080,
    39864, 39547, 1358, 27594, 27716, 28610, 20858, 203244, 80831, 60681, 72422, 71253, 166613,
    143778, 173729, 110458, 229476, 211216, 173922, 169236, 212118, 207852, 61080, 174872, 40515,
    110520, 84991, 72008, 72713, 169586, 37396, 12061, 124658, 105060, 75501, 180299, 86514,
    53863, 185390, 119221, 83689, 103278, 80938, 41419, 107863, 214477, 107891, 219507, 124804,
    86638, 40966, 163738, 93770, 112468, 62763, 104202, 122220, 199756, 123473, 77769, 97669,
    41525, 146580, 116742, 83916, 4681, 139086, 199433, 55690, 37168, 231845, 142346, 241016,
    261746, 73175, 87536, 310608, 319824, 159839, 144785, 289249, 125539, 321862, 254977, 67506,
    113851, 238701, 228634, 260476, 206287, 44126, 142647, 44723, 255687, 57999, 31387, 258533,
    321093]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [8173, 69937, 38856, 8495, 76718, 27292, 25515, 47167, 391, 214087, 53558, 266584, 51898, 35224,
    115973, 94461, 25674, 151092, 204624, 211141, 8839, 35950, 183684, 152044, 172343, 95360,
    158333, 105396, 14048, 59253, 121696, 150880, 22149, 144456, 9088, 52821, 70737, 33996,
    223605, 118692, 31855, 94664, 119182, 34121, 199097, 86653, 76069, 87360, 13703, 200051,
    105695, 214736, 229031, 114382, 174535, 324590]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [20147, 47103, 38856, 59098, 27292, 51896, 59039, 142195, 277989, 25674, 241848, 35224, 115973,
    8839, 70339, 283505, 204624, 214087, 53558, 198544, 94461, 150880, 22149, 35950, 50132,
    129608, 28957, 36200, 266584, 59253, 121696, 151092, 25641, 9088, 52821, 70737, 1909, 223605,
    173813, 212103, 163490, 152044, 163822, 228388, 95360, 41366, 212548, 86653, 76069, 87360,
    23719, 139838, 67800, 171024, 174535, 90222]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [35095, 35871, 47103, 69937, 228171, 28406, 81936, 47607, 20277, 50132, 8189, 51898, 20511,
    25674, 70339, 214087, 59253, 150880, 35950, 20837, 28625, 36200, 120404, 152044, 23719, 59992,
    129608, 1909, 34121, 158333, 311601, 13703, 105695, 161172, 67800, 135639, 114382, 275434,
    171024, 174535, 324590, 90222, 68567]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [35095, 8173, 69937, 228171, 20524, 25515, 8189, 391, 214087, 69933, 20277, 70339, 211141,
    224078, 144456, 141231, 32894, 36200, 183684, 158333, 231886, 151166, 31855, 172343, 95360,
    86653, 311601, 235600, 13703, 14048, 175861, 200051, 105695, 191902, 275434, 187815, 157294,
    245749, 174535, 57875, 324590, 68567]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [35095, 35107, 20105, 25266, 25438, 47103, 228171, 20162, 25586, 142195, 26313, 20277, 204104,
    203181, 118932, 20350, 35146, 47964, 20448, 184393, 79830, 20292, 59244, 20604, 277989, 32343,
    118191, 70339, 59271, 48489, 8690, 256034, 52044, 80476, 82201, 36505, 25674, 33607, 48039,
    9554, 59253, 35224, 51896, 198537, 47146, 104131, 29088, 27716, 50132, 52328, 9440, 36200,
    49551, 102722, 25641, 35950, 82251, 46220, 77029, 129608, 28468, 145138, 224135, 192760,
    48556, 102901, 240184, 28957, 72422, 269244, 173801, 1909, 151250, 169229, 173947, 231903,
    59829, 116330, 26054, 173773, 8991, 50169, 269249, 145740, 92505, 173729, 86141, 27806,
    168292, 145642, 49553, 166080, 48057, 1448, 9176, 20837, 52738, 85374, 151084, 76849, 1652,
    80831, 155093, 94200, 71253, 223605, 143778, 274040, 221648, 212118, 3460, 136315, 40525,
    3520, 163822, 186000, 182271, 94664, 136782, 214477, 86638, 48318, 41525, 246187, 87360, 3007,
    23719, 12951, 59992, 76838, 102352, 145408, 145471, 145624, 84838, 28610, 39518, 20858, 22205,
    197012, 60521, 166613, 80579, 305201, 240983, 199062, 213667, 206077, 260660, 3496, 199179,
    182082, 199780, 246380, 82507, 32862, 103175, 185157, 12012, 72713, 169586, 12061, 105060,
    93141, 213686, 35712, 105100, 172529, 158351, 119221, 83689, 93501, 37548, 2694, 276530,
    286381, 4018, 244760, 40721, 145013, 131946, 111088, 72832, 225025, 79905, 4331, 182313,
    219507, 143489, 112450, 163742, 156468, 105359, 93770, 83306, 207736, 141661, 61825, 122220,
    46166, 93811, 79472, 55585, 199385, 4586, 103066, 87154, 257185, 116750, 139086, 199433,
    322398, 323773, 261746, 186196, 82700, 268807, 276089, 208835, 189994, 98085, 205240, 200238,
    105900, 293108, 319800, 14831, 299344, 225678, 65549, 159780, 155532, 305321, 220148, 98772,
    302768, 240660, 133087, 289249, 133933, 161068, 215378, 209873, 255113, 238701, 166027,
    217621, 212725, 67800, 67834, 220780, 229077, 313006, 211578, 137756, 275301, 89627, 283347,
    202097, 114893, 322946, 90222, 306501, 273170, 58000, 187941, 258533]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [20129, 20147, 85103, 115851, 39177, 31659, 184935, 237458, 8260, 59039, 166073, 51711, 20635,
    39218, 27360, 47309, 219216, 150880, 173, 79926, 219254, 31675, 20588, 49484, 189177, 283505,
    144451, 45958, 1670, 181853, 75501, 22824, 81936, 198544, 178980, 94501, 120364, 22149,
    206501, 48095, 116080, 76165, 61237, 92513, 311384, 244801, 152044, 61080, 37396, 180299,
    41366, 37028, 175338, 163942, 109502, 142346, 14154, 5692, 139596, 273792, 328367, 144785,
    315523, 297293, 223316, 174535, 215808]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [51548, 20147, 85103, 51711, 95892, 59039, 28397, 28428, 273874, 8523, 150880, 31675, 79676,
    81936, 283505, 154776, 120364, 21679, 116799, 137202, 75501, 72784, 22824, 252512, 60103,
    94501, 121691, 22149, 144451, 102825, 45958, 21274, 1670, 204624, 167164, 181969, 131255,
    280379, 109439, 92513, 86152, 151894, 152044, 169252, 110695, 138367, 61500, 169557, 33821,
    53801, 41366, 103361, 13425, 193700, 71574, 111908, 48711, 179196, 13643, 55567, 142346,
    103613, 293041, 182385, 319482, 208907, 327709, 261897, 98244, 98864, 144785, 284600, 212755,
    297293, 223316, 174535, 215808]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [51548, 20147, 92292, 28406, 28397, 28428, 65, 116008, 8523, 273874, 8189, 163309, 150880,
    28625, 252455, 39218, 81936, 79676, 120364, 10053, 21679, 280379, 75501, 22824, 85180, 283505,
    154776, 79335, 144451, 1184, 28744, 131255, 92513, 120404, 152044, 110695, 138367, 285095,
    53801, 100879, 107677, 83713, 46338, 13425, 111908, 55567, 152685, 105466, 214615, 103613,
    315415, 225349, 317489, 327709, 261897, 290859, 323997, 274054, 297293, 223316, 174535]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [51548, 20129, 92292, 35871, 85103, 39177, 25478, 31659, 184935, 115798, 108763, 8260, 173657,
    8189, 65, 51711, 20635, 28406, 197463, 31675, 173, 189177, 150880, 92322, 39218, 79676, 85180,
    53123, 28625, 120404, 152044, 87058, 20588, 81936, 39570, 168071, 48095, 181853, 144094,
    61080, 85970, 33821, 175338, 78111, 119242, 111908, 21632, 55623, 142346, 266797, 105695,
    184699, 44009, 212755, 297293, 174535]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [35095, 51548, 92292, 25266, 69937, 228171, 25438, 47103, 35871, 20162, 69933, 115798, 65,
    28406, 20277, 193, 20350, 20588, 51642, 8189, 173, 35146, 20448, 115985, 102564, 39218, 48493,
    85180, 70339, 108763, 76671, 20292, 81936, 168718, 79676, 173657, 32343, 25674, 51898, 48358,
    45990, 82201, 51686, 85152, 36505, 102722, 52328, 36372, 104131, 49553, 9134, 50132, 76838,
    39840, 39862, 28625, 36200, 192760, 10053, 1257, 20837, 82251, 46220, 60277, 1909, 151250,
    92505, 8523, 60380, 165700, 53123, 154816, 9022, 76849, 94200, 71253, 263722, 173729, 120404,
    174876, 131335, 281569, 72628, 136782, 83713, 131504, 86638, 41525, 23719, 231903, 1418,
    145642, 1143, 94593, 1184, 72422, 221612, 40436, 185771, 274040, 86162, 54403, 240983, 241913,
    110520, 4860, 112090, 31854, 94587, 82507, 12012, 172472, 124658, 93469, 103278, 192851,
    136809, 189056, 40721, 143493, 40966, 21625, 12656, 105359, 249944, 71572, 111908, 174745,
    276067, 105430, 122220, 152685, 105466, 146639, 120856, 135494, 315723, 300471, 305277,
    105695, 290859, 237174, 35361, 301250, 305321, 274054, 220148, 240660, 133087, 268709, 184699,
    266477, 185557, 166027, 44009, 38320, 90222, 24806]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [8126, 20129, 31659, 25478, 26313, 20105, 25586, 142195, 184935, 79830, 138003, 20604, 48039,
    59253, 59244, 561, 198537, 245960, 116330, 48095, 129608, 49551, 29088, 145138, 240184, 80831,
    3460, 189914, 87058, 28468, 224078, 48556, 39570, 9056, 9176, 168071, 269244, 144094, 143778,
    212118, 182082, 75436, 246380, 105060, 188466, 53863, 175338, 107863, 78111, 214477, 146601,
    5098, 3007, 13703, 116742, 142346, 232634, 98688, 161172, 212724, 67800, 89627, 44723]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [79830, 28397, 20105, 142195, 118191, 59253, 273874, 48039, 20604, 32252, 198537, 59244, 116008,
    116330, 80517, 129608, 3520, 49551, 28468, 70658, 1448, 35950, 240184, 20858, 80831, 269244,
    166613, 143778, 27806, 3460, 260668, 239937, 145138, 77371, 154776, 48556, 1427, 9056, 9180,
    48523, 84838, 1652, 22205, 288968, 212118, 206077, 285095, 246380, 185157, 84995, 105060,
    23469, 286381, 175338, 214477, 4018, 206701, 3007, 214615, 208770, 186537, 106347, 87928,
    225819, 186592, 237434, 217621, 212725, 67800, 229077, 313006, 211576, 89627, 197435]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [28283, 8126, 20129, 27250, 20198, 138003, 142195, 32252, 118191, 245960, 561, 75109, 168445,
    70658, 52472, 59705, 9180, 39807, 20890, 236929, 237493, 155146, 138029, 239937, 63582,
    116008, 20387, 77371, 21251, 48523, 168071, 145556, 231972, 168149, 155093, 96299, 85690,
    144094, 11797, 110753, 84995, 277304, 188466, 211385, 143813, 172107, 286381, 175338, 181027,
    260504, 175591, 146601, 206701, 98688, 106347, 109714, 106549, 67800, 266508, 149722, 215780]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [8126, 20129, 31659, 20198, 25478, 27306, 28314, 184935, 138003, 20604, 8385, 145138, 48039,
    198537, 20387, 245960, 754, 48095, 93332, 49551, 29088, 59705, 20890, 206782, 189914, 138029,
    87058, 121837, 63582, 32252, 39570, 9056, 21251, 168071, 231972, 9871, 188973, 168149, 144094,
    143778, 84995, 105060, 188466, 175338, 172616, 175591, 146601, 206701, 231533, 232634, 98688,
    78477, 109714, 161172, 212724, 89627, 44723, 261237, 215780]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [35095, 51548, 20129, 8126, 20105, 31659, 35554, 228171, 69937, 25438, 20162, 115798, 184935,
    69933, 20524, 65, 25478, 231886, 20350, 47607, 8189, 145138, 20604, 39218, 108763, 230867,
    20277, 70339, 138003, 198537, 32343, 561, 173, 20588, 48039, 48358, 173700, 110115, 8409,
    29088, 36200, 20867, 32730, 231903, 77109, 49553, 28625, 48095, 93332, 36372, 49551, 224078,
    9871, 214083, 145378, 9056, 9134, 168071, 269244, 222715, 29249, 206782, 32845, 192760, 39570,
    165700, 39864, 21251, 53123, 82251, 22167, 173801, 83095, 29160, 144094, 151250, 151166,
    86141, 189729, 165839, 120404, 240983, 74779, 131335, 189914, 199654, 119221, 86638, 87058,
    311601, 71572, 87385, 60380, 101683, 22945, 39840, 151084, 60681, 72422, 71253, 108830,
    263722, 182009, 241913, 174872, 110520, 75436, 112090, 31854, 96385, 157937, 23385, 34121,
    182112, 37396, 23443, 105060, 75501, 180299, 229289, 188466, 158333, 185390, 83689, 103278,
    175338, 12591, 143493, 40966, 21625, 112468, 172616, 249944, 194379, 276067, 175587, 121837,
    77769, 146580, 146601, 152685, 105466, 13703, 120856, 30628, 30645, 158840, 85012, 231845,
    23753, 175861, 32592, 199892, 261746, 73175, 105695, 182406, 155460, 98688, 301250, 159940,
    109715, 113851, 252970, 228634, 212724, 206287, 135639, 122260, 309659, 89627, 255219, 44172,
    35377, 275434, 149623, 187815, 90040, 157294, 57855, 324590, 44723, 215780, 240399, 68567]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [8173, 20198, 115851, 85103, 27306, 25515, 26313, 35146, 49484, 245631, 25586, 92725, 28954,
    79828, 21679, 102722, 1300, 141231, 32894, 1092, 80831, 145705, 211141, 35550, 104131, 52044,
    59829, 1175, 118171, 277499, 9603, 83126, 154856, 211235, 46042, 72713, 86514, 80938, 214477,
    180477, 107891, 62763, 207020, 41525, 235600, 55585, 152660, 138870, 139086, 75587, 241016,
    200051, 310608, 125539, 238701, 270373]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [25266, 35871, 115851, 92322, 26313, 35146, 79676, 47103, 28406, 49484, 25586, 81936, 50132,
    79830, 116328, 35550, 51898, 36505, 25674, 52044, 102722, 20837, 185617, 277499, 80831,
    154856, 3460, 136782, 41525, 23719, 104131, 85152, 48556, 59829, 240184, 9603, 1088, 173729,
    274040, 212118, 207852, 211235, 72008, 53863, 107863, 214477, 107891, 111908, 139086, 142346,
    125539, 238701, 90222]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [25266, 20198, 35871, 27306, 25515, 26305, 47103, 245631, 69986, 20448, 8440, 25674, 51898,
    20387, 245960, 102722, 1300, 1579, 20890, 231972, 28954, 145705, 63582, 137820, 20837, 1092,
    60277, 41186, 274040, 86162, 182271, 136782, 78111, 22894, 231533, 242313, 269457, 240660,
    126604, 238701, 261237]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [20198, 198462, 27306, 35146, 26313, 28511, 245631, 49484, 69986, 21015, 35550, 8533, 96255,
    91321, 60162, 189868, 28954, 228196, 1300, 198674, 1092, 138344, 219507, 211141, 137820,
    20837, 118171, 141231, 204631, 10833, 41186, 217220, 46042, 111472, 80938, 78111, 180477,
    22894, 235600, 152646, 3007, 75591, 231533, 132941, 319157, 217383, 270373, 255687]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [35095, 51548, 25266, 47079, 118148, 92361, 35146, 28495, 82201, 20292, 20448, 28397, 45701,
    70110, 75901, 142195, 20524, 212483, 75911, 76703, 51686, 59214, 20226, 45772, 70118, 95181,
    95822, 70273, 118191, 94170, 8523, 51896, 306326, 273874, 47273, 70339, 28468, 8737, 261472,
    36505, 39333, 144174, 181820, 85247, 123765, 9180, 21274, 52821, 22189, 76849, 116768, 93397,
    94593, 212094, 52838, 39552, 59592, 976, 35667, 224135, 59992, 154776, 157610, 180366, 76984,
    145581, 85474, 79268, 150998, 252455, 36200, 36578, 96023, 261493, 21489, 21679, 48523, 46220,
    28610, 163309, 145358, 70614, 80245, 196985, 9277, 163321, 1257, 1143, 107567, 230701, 104510,
    28970, 198798, 102352, 283454, 51458, 74870, 103073, 9636, 9650, 33198, 144451, 1184, 1607,
    50023, 49532, 145556, 76971, 1618, 244799, 131127, 104210, 198634, 21543, 198667, 175218,
    280379, 157717, 21731, 151250, 60585, 131295, 144502, 173947, 232051, 53594, 107634, 61577,
    157667, 10780, 71209, 122324, 22205, 197012, 155093, 208010, 223395, 155125, 246210, 4784,
    181940, 165740, 120404, 41220, 208053, 240983, 110695, 3460, 213667, 260668, 32847, 2462,
    29574, 48812, 180274, 119805, 71939, 96233, 152218, 22474, 196358, 180777, 23295, 36937,
    93544, 192830, 172135, 72422, 60484, 3156, 94200, 261628, 181969, 173729, 86162, 100637,
    169236, 122408, 249399, 61500, 261507, 110931, 154972, 110957, 151292, 11928, 11330, 219720,
    172472, 54823, 182143, 93633, 169601, 109536, 34259, 3830, 295006, 72778, 185386, 212646,
    172107, 93501, 86579, 102990, 37507, 48152, 53939, 286381, 40671, 13336, 168510, 72213, 46430,
    71574, 86716, 223626, 158741, 157014, 26982, 71178, 61825, 246321, 77349, 179206, 79472,
    101016, 37774, 112029, 22942, 146639, 22112, 41585, 5140, 258735, 219307, 92505, 261635, 4860,
    72628, 172025, 22457, 219590, 30268, 199780, 172361, 13048, 129933, 78014, 82507, 13105,
    32862, 278091, 213578, 97010, 72020, 71149, 204789, 83587, 142283, 124658, 229389, 116604,
    12089, 100879, 97196, 104756, 169402, 259589, 103253, 62244, 105121, 111551, 147058, 55274,
    77586, 261600, 124931, 124764, 259606, 107703, 172577, 63486, 281611, 213609, 40985, 224943,
    12656, 62791, 111927, 41039, 41057, 307579, 93511, 62851, 62876, 46164, 12805, 41525, 280497,
    183790, 41792, 23719, 97753, 323971, 96919, 119087, 22510, 163833, 120710, 316869, 245445,
    228967, 48872, 86922, 29375, 103244, 63804, 86514, 4018, 249519, 105359, 197610, 213631,
    105430, 208371, 207020, 211971, 103066, 116750, 62989, 63696, 46526, 261674, 261706, 229634,
    257009, 311496, 132145, 297611, 323773, 139251, 328978, 186196, 223852, 175958, 276091,
    225302, 105830, 225349, 242385, 274336, 263262, 307879, 261833, 64571, 159365, 327709, 235136,
    182444, 263905, 214821, 64742, 261897, 194567, 85034, 292580, 64968, 320247, 182507, 186537,
    65549, 283614, 23992, 326272, 98659, 302313, 297843, 301250, 98715, 65695, 301288, 220148,
    174155, 235234, 155558, 322050, 154249, 172813, 264211, 49182, 5752, 302768, 30979, 318897,
    271953, 272606, 65948, 186592, 284600, 42674, 80066, 245033, 278577, 161068, 161087, 215373,
    184699, 113909, 322542, 161213, 185557, 262421, 238697, 265899, 166027, 267425, 285624,
    262457, 7185, 195483, 206287, 67800, 307177, 327550, 140780, 229077, 212755, 211576, 184330,
    126788, 260885, 50514, 283410, 180876, 48205, 322561, 281106, 258369, 213040, 185480, 262524,
    216731, 142054, 89882, 136520, 89931, 260906, 46661, 49240, 262613]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [136529, 262652, 90077, 44680, 38320, 44722, 114893, 78802, 273170, 281517, 260382, 269191,
    259380, 156068, 245308, 262697, 101270, 247450, 178025, 101286, 328336, 287036, 183127,
    262755, 288088, 221152, 253796, 120188, 99129, 202423, 171421, 179960, 300137, 299522, 328992,
    90521, 316729, 299024, 178090, 213810, 262821, 262844, 18472, 262906, 34919, 18573, 310340,
    171517, 298818, 180751, 18595, 215982, 38526, 173382, 183279, 305897, 162485, 167895, 188882,
    196056, 248203, 257364, 247649, 295556, 18947, 107194, 253161, 234680, 210937, 285793, 296779,
    210967, 253231, 210981, 247844, 156259, 107316, 207680, 268161, 255975, 298882, 19849, 45506,
    108725, 211029, 171742, 234799, 81864, 79136, 20056, 298380, 33181]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [12, 20147, 92292, 74548, 154045, 228171, 8189, 84761, 20105, 20350, 204104, 47103, 184393,
    258829, 59072, 222339, 27292, 20557, 109785, 85186, 35614, 59039, 25784, 27376, 32343, 213933,
    240408, 79600, 52044, 95825, 47146, 82804, 70320, 277989, 25674, 283505, 79173, 79302, 207702,
    102343, 95953, 79830, 28428, 120418, 77029, 35950, 52738, 31753, 214122, 231903, 35224,
    145138, 9669, 79335, 813, 119788, 36373, 59253, 51904, 102383, 118216, 141259, 165706, 129608,
    28957, 222691, 47237, 95140, 120364, 96244, 76838, 35893, 96049, 168362, 156429, 283142,
    131255, 3169, 109439, 141171, 121691, 9317, 54252, 48057, 39691, 1448, 50132, 145624, 240184,
    28744, 95983, 102580, 85397, 50169, 173801, 272217, 221612, 198911, 60103, 102722, 166080,
    173773, 100417, 27697, 20837, 85374, 212519, 1654, 205900, 80831, 60702, 279286, 71770,
    223605, 80579, 151894, 3415, 40525, 138367, 157797, 3520, 199179, 214196, 102946, 55077,
    208553, 11499, 143489, 22824, 48318, 147388, 108647, 208399, 87360, 3007, 87154, 76089, 92405,
    92532, 1427, 9056, 25641, 116799, 151231, 9114, 168818, 70962, 39518, 20858, 168158, 124579,
    1909, 179012, 71253, 243975, 92513, 26452, 274040, 11658, 290795, 212118, 112116, 138418,
    172048, 199520, 222748, 208495, 107776, 105054, 105100, 199630, 172529, 72097, 189821, 53961,
    83713, 189056, 244760, 87280, 147571, 13425, 174938, 169116, 263219, 151705, 154406, 156468,
    33003, 62821, 49065, 188377, 48711, 208239, 122220, 93811, 136283, 55567, 55585, 97721, 4586,
    34411, 290335, 97794, 296963, 322398, 261746, 208733, 34471, 208770, 103613, 225240, 166820,
    143876, 315415, 105766, 14298, 159121, 208813, 208835, 182385, 263276, 164213, 293108, 319800,
    214864, 323997, 236238, 244905, 190077, 309512, 225772, 176440, 204212, 98772, 225819, 250228,
    233198, 323191, 191969, 200762, 323063, 67832, 209952, 220780, 247260, 114267, 205600, 137756,
    213033, 260115, 44205, 17441, 265175, 243392, 283355, 223316, 324581, 322946, 306501, 156091,
    320381, 301469]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [36319, 189179, 25438, 32236, 51711, 85145, 150880, 49551, 8476, 145454, 228210, 118539, 22149,
    110731, 235742, 206077, 82917, 154804, 152044, 169252, 27806, 199062, 182052, 158351, 141598,
    63837, 214477, 252512, 286274, 13643, 257185, 318990, 317729, 255204, 253020, 282232, 245591,
    260329, 271650]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [8082]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [36319, 47, 8366, 48358, 115993, 20187, 36633, 560, 91170, 116046, 39218, 79676, 32441, 145454,
    65, 123137, 137820, 169252, 123923, 129453, 83703, 175329, 199751, 252526, 158480, 255204,
    212778, 260333]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [36319, 47, 8366, 48358, 115993, 25438, 20277, 36633, 85145, 32236, 49551, 39218, 79676, 145454,
    65, 154804, 152044, 27806, 206077, 1856, 129453, 203628, 199751, 286274, 257185, 215500,
    255204, 260329]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [36319, 12, 47, 20147, 92292, 27307, 184393, 20187, 20160, 58975, 74548, 204104, 48358, 79173,
    272306, 27292, 217046, 115985, 283509, 51557, 109785, 27376, 47146, 102343, 95825, 32441,
    47237, 36633, 116046, 214165, 119788, 32252, 28897, 91170, 120364, 96244, 118216, 1402, 21250,
    28744, 85863, 169252, 40525, 189314, 123923, 60103, 178980, 77371, 79335, 102722, 54252, 1062,
    9000, 1448, 52419, 211210, 145624, 240184, 96049, 70962, 39518, 212118, 77238, 199179, 214196,
    72097, 166783, 128353, 53982, 129453, 119917, 83703, 175329, 97341, 13425, 111982, 13593,
    257294, 55515, 199751, 2943, 252512, 108647, 208399, 111992, 232549, 91753, 71647, 41581,
    212211, 209952, 220780, 263148, 114267, 263340, 16991, 260115, 212778, 187601, 262537, 89899,
    260333, 324581, 289631, 286963]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat := [8082]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [8082]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [228171, 154, 277973, 28283, 746, 222689, 27250, 65, 109880, 20714, 45737, 165706, 168442,
    115928, 51839, 957, 147562, 48642, 212161, 181028, 217683, 56073, 107753, 47896]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [228171, 154, 8366, 28283, 277973, 79600, 746, 222691, 27250, 65, 20714, 165706, 9602, 115930,
    51839, 28957, 157797, 181028, 206701, 56073, 299460]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [92292, 28283, 217017, 74538, 20147, 39158, 27250, 65, 58975, 228171, 27307, 32252, 32270,
    70046, 94355, 272306, 79173, 32669, 154, 20346, 20636, 20187, 193, 123610, 70143, 91126,
    91166, 48358, 115993, 28376, 27292, 100215, 45737, 213524, 277973, 84763, 95825, 74716, 79302,
    269031, 36373, 82804, 32877, 115928, 36633, 229181, 31753, 39218, 79676, 277989, 283218,
    47237, 28839, 52365, 21250, 1448, 240127, 35958, 279988, 9283, 31787, 32441, 96244, 54252,
    100417, 27732, 256874, 75109, 27536, 107474, 102637, 81936, 9668, 60380, 39842, 1062, 52721,
    212517, 957, 128989, 116046, 60103, 123137, 102722, 46185, 116799, 20839, 50140, 168771,
    70962, 28744, 33200, 214164, 222689, 76796, 21084, 156434, 72524, 40515, 77371, 217675, 59829,
    247965, 138216, 121691, 9000, 27597, 145693, 156419, 263664, 124128, 75167, 71249, 131255,
    173498, 107627, 280427, 2229, 212118, 33716, 22439, 111249, 27861, 33744, 104968, 3861,
    144529, 147562, 129453, 48642, 181028, 13425, 4961, 248750, 232281, 168880, 252526, 71647,
    56073, 269332, 92532, 137820, 145454, 39807, 28871, 145649, 3169, 167281, 151401, 240138,
    50960, 230460, 95528, 265534, 61422, 151468, 271888, 138367, 123923, 11186, 10651, 75421,
    34066, 185791, 172369, 219457, 214210, 185153, 222748, 97083, 107780, 116551, 242034, 169347,
    136824, 188448, 86040, 265392, 77286, 175460, 48911, 208520, 277349, 166783, 128353, 72829,
    112322, 212165, 83713, 22636, 259075, 13532, 147643, 130014, 263214, 263702, 111835, 174938,
    26974, 263223, 128466, 46439, 97594, 12742, 55515, 111204, 63582, 62922, 208608, 72356,
    232549, 91753, 158480, 3035, 4693, 302989, 208735, 139243, 281379, 326664, 263832, 251947,
    179354, 189997, 30910, 263276, 248907, 165905, 300260, 263967, 98266, 65451, 225762, 303706,
    292641, 253285, 274609, 193602, 301766, 212211, 201611, 137756, 57599, 324668, 212778, 57660,
    262575, 263356, 265259, 243275, 306114, 57855, 324581, 325293, 162182, 313166, 19830, 171725,
    183541, 107402]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [36319, 12, 47, 204104, 184393, 51557, 8366, 91170, 27376, 79600, 283505, 217046, 120364,
    118216, 157797, 20160, 96049, 151561, 206701, 79743, 299460, 114267, 289631, 286963]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [36319, 47, 204104, 51557, 109767, 100253, 20160, 184392, 51711, 91170, 168442, 27376, 283509,
    207933, 234883, 47116, 142854, 59253, 217046, 1418, 110115, 273758, 129155, 40257, 206325,
    20714, 51839, 93351, 151185, 171895, 62112, 2497, 163900, 107753, 67721, 114267, 16991,
    243462, 213251, 262737, 115204, 156395, 20031]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [204276, 47, 228146, 20160, 8147, 51711, 100253, 69933, 234883, 109767, 8505, 222161, 47192, 48,
    20223, 95804, 217036, 143023, 51713, 217046, 8366, 228187, 82264, 168365, 9587, 83396, 40257,
    184928, 95879, 138155, 52397, 35619, 107502, 151185, 221612, 61237, 171952, 287096, 151561,
    62112, 112159, 105009, 163900, 46143, 87306, 208755, 67721, 134280, 90463, 262737, 115204]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [12, 228146, 69933, 8147, 204104, 8366, 95804, 184928, 49504, 47103, 20588, 213933, 8507, 51713,
    116008, 25674, 157596, 91170, 50755, 104524, 120329, 157797, 32236, 224048, 107502, 239915,
    171952, 245976, 35619, 71698, 48532, 9587, 83396, 74882, 83150, 83452, 221612, 32000, 287096,
    228331, 163900, 40257, 46143, 23619, 63924, 83825, 96803, 100695, 83358, 73042, 158847,
    225102, 205272, 236466, 236248, 42389, 262577, 265175, 17738]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [12, 92292, 27250, 65, 228171, 154045, 8189, 145159, 32252, 84761, 184393, 154, 47103, 94355,
    8366, 213933, 59072, 27376, 32441, 258829, 240408, 79600, 59413, 27292, 70143, 35614, 48358,
    32343, 115993, 116008, 49504, 207702, 82804, 85152, 25674, 193, 85180, 91166, 79302, 70320,
    79676, 142182, 123137, 96049, 80517, 129608, 279479, 33266, 28625, 33200, 52328, 75109, 27536,
    141171, 81936, 39218, 102383, 76838, 54254, 165700, 283142, 910, 110404, 163287, 52397, 60380,
    173773, 39840, 212519, 50132, 156429, 271210, 1062, 100417, 83417, 263722, 3169, 221612,
    198911, 265534, 157797, 231903, 70658, 102722, 48057, 20837, 39807, 28894, 71698, 119788,
    205900, 124579, 1909, 179012, 85690, 154870, 185771, 120452, 131335, 129146, 230736, 224456,
    185406, 116512, 129453, 221781, 63924, 21625, 93778, 83358, 208399, 206701, 76089, 39518,
    137164, 71253, 243975, 194227, 104635, 61422, 110731, 271888, 281569, 219605, 208454, 138418,
    172048, 199528, 12012, 222748, 80664, 105054, 229597, 32084, 55125, 53961, 103332, 212165,
    219695, 83713, 232454, 185812, 259075, 87280, 147571, 13425, 263702, 143489, 154406, 40966,
    49025, 246144, 62821, 183768, 96803, 207736, 122220, 147388, 239937, 72312, 34411, 3087,
    225102, 304321, 284272, 64135, 305277, 103613, 105695, 263832, 174974, 219794, 278244, 261811,
    179354, 143876, 105766, 94785, 263276, 164213, 64673, 42102, 263967, 236248, 137481, 42389,
    172748, 246526, 225772, 322872, 305321, 106347, 103699, 109714, 314443, 46611, 271811, 268705,
    184902, 177422, 182714, 262383, 237434, 212211, 134310, 270200, 17396, 243275, 195821, 247325,
    243349, 265191, 253020, 260329, 324581, 271854, 164965, 195884, 114997, 301469, 286963]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [28283, 74550, 20147, 25438, 204104, 20105, 35871, 20588, 20557, 95825, 36373, 277989, 163176,
    79830, 85145, 207810, 32236, 214122, 59253, 48039, 35950, 100354, 224221, 36633, 145138,
    95140, 48493, 184438, 120364, 10053, 9317, 118216, 1448, 95983, 3415, 48556, 116799, 70701,
    154804, 240184, 28744, 85421, 85397, 131255, 1856, 48318, 286274, 51918, 151121, 192760,
    96244, 85337, 47631, 9114, 20858, 48532, 212118, 27806, 123909, 80502, 246380, 86889, 277349,
    103278, 102946, 189821, 63276, 189056, 244764, 40721, 40744, 263219, 27941, 222991, 172637,
    97721, 152685, 105466, 3007, 87154, 208770, 197687, 240616, 194502, 244867, 261947, 307808,
    192961, 225819, 323191, 191969, 106496, 160143, 323063, 260115, 265175]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [47, 28283, 20147, 74550, 204104, 20636, 272306, 277989, 20187, 95825, 20557, 36373, 91170,
    28376, 79173, 214122, 59253, 36633, 47237, 51918, 115930, 120364, 9317, 95983, 74716, 96244,
    9669, 118216, 240184, 28744, 82966, 75167, 124011, 77286, 252526, 73042, 1448, 116799, 35950,
    279286, 131255, 151894, 32000, 212118, 123923, 1856, 185157, 97083, 107776, 175460, 208520,
    277349, 3861, 189821, 147562, 131694, 4961, 93811, 62887, 55585, 87154, 71647, 56073, 4693,
    208733, 225240, 166820, 319800, 236476, 250228, 5982, 160129, 260115, 212778, 320381]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [28283, 58975, 32270, 8147, 20162, 8379, 91126, 8507, 20187, 95804, 20588, 45737, 35871, 20346,
    95825, 102564, 36372, 115930, 277499, 47237, 36633, 32236, 272306, 143462, 1448, 102713,
    184438, 59705, 116799, 28871, 145693, 28744, 48532, 131255, 228331, 232281, 158847, 269340,
    51713, 198708, 92532, 9688, 52472, 263664, 107520, 82966, 116046, 131088, 124128, 75167,
    240138, 32000, 287096, 95528, 11186, 194110, 104968, 185153, 97083, 103208, 208520, 277349,
    163900, 3861, 97594, 235594, 63582, 73042, 269321, 71647, 56073, 251947, 321219, 253285,
    301766, 160129, 212778, 265175]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [28283, 74550, 69937, 115798, 20162, 20557, 8379, 91126, 45737, 35871, 20187, 20588, 95825,
    36372, 108763, 245960, 20350, 102564, 115930, 48493, 165788, 36631, 39901, 100354, 207810,
    168445, 32236, 51918, 9317, 154804, 95983, 20890, 3415, 192760, 10053, 118216, 59705, 53123,
    48532, 1856, 286274, 63582, 158847, 151121, 85337, 92532, 52472, 47631, 9134, 9114, 107520,
    131088, 75167, 96299, 76176, 124011, 3245, 156873, 32000, 235740, 11791, 138029, 163900,
    211385, 143813, 103278, 102946, 40744, 175591, 269321, 208400, 71647, 269340, 269439, 197687,
    240616, 194502, 244867, 261947, 287725, 170157, 106549, 266469, 323063, 265175]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [204272, 28283, 92292, 8141, 74538, 69933, 8147, 32236, 32270, 74568, 118148, 70046, 45691,
    32700, 25784, 8507, 81917, 102558, 20346, 28389, 91126, 224048, 95804, 28406, 8366, 8379,
    51713, 115930, 36631, 45737, 82264, 427, 115896, 75911, 100215, 33455, 76703, 81936, 32441,
    224070, 39218, 8409, 70154, 26016, 91166, 20790, 236921, 33525, 173657, 49504, 25674, 213524,
    122029, 237468, 8587, 85222, 123610, 229171, 108747, 218103, 47170, 59992, 8602, 92532, 1268,
    47631, 145649, 137820, 198682, 20839, 25757, 120433, 154776, 52472, 198779, 28610, 165788,
    31940, 59818, 70719, 39807, 71698, 60131, 33202, 130389, 191160, 104528, 212519, 277499,
    131088, 38798, 138216, 198708, 198667, 180366, 48532, 52328, 205995, 59960, 245976, 245992,
    163321, 60380, 85520, 52836, 156419, 116046, 214164, 108893, 110057, 156839, 52459, 154816,
    75881, 52397, 9668, 22945, 1607, 59705, 145556, 76965, 168899, 235740, 3484, 219362, 71249,
    3245, 217236, 156873, 10305, 166203, 10936, 2047, 61941, 61393, 110723, 156756, 46056, 231457,
    86846, 165530, 243941, 281569, 61500, 166674, 175290, 128275, 30268, 112159, 212165, 189961,
    175503, 12360, 249812, 269063, 213722, 119921, 213734, 225074, 186122, 244780, 13510, 124145,
    75167, 74882, 22218, 181969, 263722, 165714, 3169, 151401, 124018, 311384, 104635, 257665,
    53180, 10994, 197043, 221714, 26015, 156727, 168956, 261068, 33359, 120454, 85863, 204164,
    136091, 11791, 157797, 2355, 123923, 151561, 204745, 118292, 110957, 146214, 10234, 27854,
    71955, 23279, 112090, 219457, 11953, 29702, 229578, 96419, 124328, 175651, 208520, 109544,
    172529, 211385, 13311, 129443, 55255, 232441, 3994, 185812, 259075, 13923, 107891, 61633,
    123651, 225025, 63391, 152382, 51018, 158669, 179028, 224852, 151672, 199357, 147642, 33023,
    235561, 92507, 72547, 173729, 145748, 77446, 244591, 26480, 146028, 60599, 53294, 236125,
    53342, 248249, 13025, 146859, 168292, 156947, 22439, 241389, 23181, 116482, 268333, 27861,
    103175, 97083, 214349, 169402, 163900, 182154, 32084, 2760, 13378, 37610, 83236, 96625,
    193489, 224875, 222457, 204948, 263702, 49025, 83825, 145868, 224952, 146489, 152552, 86698,
    175744, 156815, 235594, 156481, 105377, 213631, 93806, 145926, 105426, 48711, 229475, 124071,
    61281, 211329, 11842, 112301, 103244, 259589, 72087, 86566, 213597, 55077, 29385, 163949,
    63495, 154133, 260504, 147224, 86676, 62793, 71572, 272409, 291914, 241037, 321908, 326664,
    312434, 73129, 105695, 14239, 263834, 251947, 64461, 87668, 300580, 105813, 232697, 159146,
    318804, 239582, 263845, 309302, 318835, 94785, 293076, 248905, 276152, 269524, 248001, 276394,
    263919, 287207, 237162, 263951, 293140, 152787, 263967, 303035, 98266, 263973, 236248, 263990,
    264009, 132625, 137481, 139428, 225540, 159547, 106074, 317880, 194607, 311518, 181207,
    264096, 65258, 281744, 257214, 256365, 290244, 236692, 196515, 32147, 108277, 148141, 23889,
    264169, 42389, 87865, 164376, 292691, 302313, 322872, 176440, 132844, 42547, 242584, 176462,
    209213, 188644, 190789, 299686, 164507, 117469, 242598, 24181, 194764, 212195, 34595, 259721,
    324300, 229010, 305380, 310988, 133223, 170306, 283684, 73556, 276804, 160315, 164549, 319866,
    137647, 6382, 240741, 264300, 27996, 274839, 317801, 6580, 235855, 236358, 264309, 15906,
    302059, 264348, 295634, 180512, 212702, 274973, 155575, 329021, 198259, 160555, 240355,
    317211, 286792, 264426, 265758, 264432, 16090, 311057, 271357, 160565, 264490, 263290, 262233,
    302436]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [244969, 129202, 153324, 126282, 126316, 247010, 43813, 286842, 245033, 135814, 33108, 126579,
    327051, 16573, 57004, 183900, 182784, 182821, 76465, 296310, 260477, 325600, 279161, 89306,
    265948, 305586, 309659, 140739, 140780, 67905, 137722, 317687, 323083, 264538, 324668, 322561,
    7538, 167643, 220826, 57688, 287310, 179765, 243166, 307265, 89897, 236442, 222827, 260154,
    238869, 304054, 264645, 265492, 136499, 68092, 320326, 134497, 237389, 321074, 236023, 322146,
    221066, 306114, 265175, 255527, 149736, 255559, 238948, 178006, 278837, 17996, 58131, 287009,
    103790, 306407, 92204, 303520, 287036, 18159, 162182, 313166, 192385, 299024, 167796, 251474,
    101924, 259188, 18446, 18555, 184256, 300387, 252093, 305897, 18733, 264950, 167116, 149960,
    122974, 264966, 99389, 99430, 264981, 188122, 293831, 50711, 222896, 45092, 90784, 263032,
    18947, 265007, 265013, 265024, 81791, 69311, 162664, 276476, 265081, 45245, 19230, 265094,
    121357, 284564, 265109, 234628, 181493, 310402, 127818, 320710, 178532, 244383]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [51548, 12, 27250, 25266, 20162, 94355, 65, 20198, 84761, 8189, 35146, 224020, 47103, 115798,
    154045, 228171, 213933, 20588, 32252, 20646, 102564, 116008, 70026, 76928, 36372, 118191,
    8523, 207702, 51898, 35871, 70143, 85, 82804, 82201, 20448, 135841, 48358, 154, 306326,
    175172, 85152, 193, 39547, 85420, 21305, 231972, 33266, 165700, 60162, 263664, 75109, 120329,
    33198, 1015, 9180, 1184, 22189, 154346, 123137, 39552, 53123, 283454, 192830, 172135, 131355,
    96299, 221612, 80431, 120662, 138273, 129146, 316869, 208560, 40744, 77371, 70658, 94593,
    212080, 39840, 74851, 131127, 104210, 219238, 168149, 219307, 102713, 138385, 124011, 110458,
    37189, 110481, 27781, 259554, 110671, 30058, 53470, 61422, 249407, 145848, 216342, 103167,
    222738, 71149, 116551, 277942, 228967, 55266, 62821, 112586, 96803, 50023, 54254, 76849,
    137164, 280379, 185771, 165740, 32000, 173830, 1797, 261580, 135419, 3361, 143803, 248788,
    169268, 213667, 163833, 120710, 199528, 172472, 86452, 223682, 29335, 93633, 103208, 13241,
    143813, 102946, 63924, 34363, 263223, 276067, 97623, 314626, 290769, 306715, 244867, 108314,
    155558, 309531, 303093, 170325, 112857, 129530, 181261, 299750, 128539, 186940, 229850, 50406,
    43337, 288844, 88626, 153206, 220510, 88769, 260826, 265162, 264501, 282066, 316264, 126351,
    177422, 309456, 184699, 237434, 277417, 262465, 161372, 277143, 195615, 275357, 266500,
    244536]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [35095, 20129, 35590, 138003, 47079, 45701, 69937, 70110, 75903, 28495, 129784, 245074, 51642,
    236929, 51458, 51686, 95983, 20890, 157610, 205900, 192760, 154804, 85599, 59887, 50960,
    185406, 169321, 212483, 231903, 151121, 1062, 21251, 168071, 28625, 150998, 151250, 22510,
    138029, 124658, 116604, 188466, 3830, 103278, 261600, 12530, 265596, 12656, 152619, 269439,
    105703, 240616, 287725, 308248, 321968, 286889]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [35095, 35554, 20187, 75901, 184928, 47079, 45701, 129784, 28495, 143462, 245074, 51642, 157610,
    51458, 51686, 205900, 28744, 268538, 287096, 221781, 232281, 168272, 116799, 145693, 28625,
    27536, 145956, 83396, 151250, 242104, 95528, 77219, 228331, 194110, 131609, 185406, 11928,
    12012, 124658, 3830, 172107, 185922, 3861, 12656, 49087, 152594, 12742, 103613, 223852,
    105842, 164213, 236466, 282883, 251144, 321968, 286889]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [35554, 20187, 69956, 32208, 198462, 91138, 51728, 138003, 102383, 184928, 51795, 92692, 190757,
    137063, 230851, 184051, 219215, 143462, 240053, 76762, 20890, 110290, 85337, 21251, 990,
    59741, 116243, 145693, 95983, 32411, 27536, 124062, 230422, 224422, 86894, 30306, 232281,
    1128, 27691, 91337, 46220, 21043, 145956, 232198, 204968, 242104, 86808, 40018, 287096, 95528,
    77219, 208053, 61465, 185406, 194052, 188466, 3861, 53939, 49087, 152594, 163769, 97872,
    293041, 105842, 236466, 282883, 320094, 56113, 229764, 235820, 15733, 88670, 143344, 286028,
    279763, 38253, 234115]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [35095, 32208, 20129, 35590, 69956, 35554, 138003, 198462, 70111, 80404, 245074, 91138, 102383,
    82796, 166598, 95983, 20890, 189868, 236929, 154804, 85599, 28954, 219215, 231903, 1128,
    21251, 91337, 168071, 28625, 151250, 232198, 95528, 61465, 254093, 169321, 188466, 103278,
    224647, 12530, 221781, 105336, 265596, 97872, 237139, 105842, 251144]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [51548, 39158, 32208, 27250, 20187, 94355, 91138, 84763, 92692, 32252, 272306, 70026, 228171,
    51896, 193, 129784, 32669, 59115, 70143, 28468, 203208, 79216, 116008, 118191, 184928, 268,
    31787, 95869, 100253, 190757, 95843, 79198, 82804, 306326, 168662, 135841, 154, 38863, 32877,
    240080, 872, 143462, 245074, 144174, 181820, 85420, 60215, 240127, 121735, 163309, 168365,
    129821, 21305, 283454, 212317, 51865, 240053, 77371, 21250, 107502, 22189, 145693, 157610,
    263664, 75109, 27536, 36582, 39552, 59592, 116799, 151185, 46220, 70962, 21043, 241331,
    277942, 33198, 9963, 54254, 52707, 116346, 145460, 990, 9180, 59741, 131127, 76849, 76796,
    224230, 29160, 142251, 124062, 240138, 276482, 188289, 103167, 316869, 299015, 4961, 23619,
    123137, 70668, 25960, 27691, 1062, 104210, 192830, 172135, 166636, 280379, 83150, 181993,
    124011, 165740, 107627, 212103, 146046, 310452, 85798, 110621, 95528, 222390, 61427, 129146,
    33744, 278000, 22545, 23383, 222738, 30306, 93637, 37445, 46143, 232281, 112590, 154791,
    35619, 9688, 30015, 1184, 145956, 83396, 129342, 60807, 185832, 146707, 83452, 77859, 143781,
    242104, 302955, 230422, 77916, 136227, 29508, 261555, 1797, 27781, 122072, 135419, 260755,
    248788, 172233, 287096, 77219, 208053, 61422, 212118, 94541, 145848, 110900, 257623, 231006,
    154972, 11834, 91283, 34066, 221732, 147536, 185406, 216342, 214308, 138927, 185153, 62112,
    105009, 163444, 107780, 71149, 116551, 228967, 223682, 29335, 93469, 117097, 112243, 183726,
    131659, 97196, 277349, 261546, 237623, 34259, 103253, 3830, 34282, 185926, 3861, 2666, 72829,
    111537, 112322, 144533, 40257, 53939, 147562, 232423, 87278, 107677, 83713, 131892, 261600,
    13532, 152498, 263223, 105359, 263478, 259689, 166135, 97579, 97594, 49087, 152594, 152619,
    12742, 184612, 108059, 100695, 219520, 311496, 30779, 208755, 236213, 313938, 142374, 144764,
    242385, 105842, 240611, 14423, 285366, 191592, 326183, 98223, 317070, 307743, 237184, 236899,
    236466, 282883, 64968, 236261, 327228, 87899, 225762, 204238, 88165, 320094, 117476, 15478,
    303093, 262028, 244135, 229764, 304637, 56356, 236338, 43166, 32637, 6531, 324509, 236729,
    88626, 43762, 279763, 126223, 38064, 160714, 316264, 184699, 164818, 237434, 126734, 278638,
    119409, 134166, 75715, 57196, 262473, 38253, 187778, 263634, 243501, 175097, 262732, 189649,
    328336, 90463, 115121, 262751, 171421, 99152, 300137, 38469, 230636, 321999, 99556]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [228146, 38700, 20162, 25266, 45701, 213933, 35146, 58975, 20198, 74716, 20223, 95825, 35871,
    75901, 277991, 185648, 175172, 212483, 47103, 8523, 65, 82201, 76762, 28744, 20448, 51761,
    224135, 212080, 168771, 104524, 130482, 9587, 120329, 131255, 85152, 49532, 1618, 219307,
    216276, 96299, 221612, 157717, 4784, 32000, 37189, 120662, 96165, 107634, 23295, 194110,
    95233, 11928, 124658, 119187, 116604, 55274, 124931, 130014, 263214, 112445, 63924, 12656,
    86064, 97623, 223852, 306715, 98659, 301288, 301766, 153206, 148859, 263526, 134000, 265907,
    262577, 328992]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [228146, 81891, 38700, 20160, 48, 45701, 58975, 20223, 125, 219215, 217036, 20636, 95825, 51711,
    75901, 74716, 109767, 217046, 35146, 82201, 27307, 150911, 143023, 8523, 277991, 51795, 20448,
    212483, 234883, 20524, 47192, 60031, 104524, 9587, 101700, 151831, 96380, 112206, 154182,
    60103, 224135, 116216, 92815, 49532, 212094, 39842, 217983, 168771, 76762, 1618, 28744, 1992,
    221612, 22356, 116880, 118273, 55768, 163514, 23295, 234945, 124658, 136119, 181028, 80948,
    124931, 137290, 41481, 240595, 223852, 306715, 98659, 301766, 254942, 164714, 67721, 67738,
    121128, 296792]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [20095, 81891, 12, 125, 219215, 20223, 76928, 35545, 217036, 277991, 288311, 25718, 20198,
    234893, 184051, 74716, 49570, 39618, 51728, 95825, 108563, 95129, 224135, 20882, 271071,
    20646, 100347, 151831, 224422, 197001, 169314, 154182, 143023, 59059, 47192, 1128, 70681,
    212080, 141232, 52745, 76762, 1502, 28744, 96299, 232198, 232083, 204968, 54285, 213486,
    265538, 22356, 112206, 93722, 2749, 156993, 112445, 30580, 86064, 86100, 139294, 223854,
    278220, 306715, 233106, 280793, 24291, 6484, 316205, 88617, 264448, 88670, 196716, 114768,
    149776]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [12, 20162, 35554, 76928, 20223, 20198, 115798, 35871, 51728, 65, 59250, 85, 125, 47103, 8523,
    35146, 219215, 230851, 108563, 25718, 51795, 184051, 92339, 85152, 76762, 20882, 104524,
    60162, 71055, 82201, 234893, 20646, 212080, 283144, 9587, 120329, 168149, 141446, 96299,
    224422, 138273, 22356, 234949, 86894, 13241, 163769, 110290, 1128, 70681, 91337, 189008,
    137164, 207164, 219307, 39919, 1701, 107574, 60823, 35308, 221612, 185771, 232198, 204968,
    32000, 37189, 156941, 30058, 75436, 104729, 62172, 119187, 111511, 12232, 30561, 130014,
    263214, 112445, 63924, 86064, 86100, 139294, 103613, 223854, 290769, 293041, 244619, 241448,
    225980, 265654, 181261, 308723, 24291, 88670, 143344, 196716, 67721, 252333]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [12, 81891, 69892, 27250, 207110, 32208, 51554, 20187, 20198, 92692, 198462, 125, 129784,
    115798, 27306, 76928, 91138, 8252, 85, 51795, 70026, 76748, 115907, 219215, 136958, 234893,
    203208, 184928, 51728, 102383, 28468, 249, 8313, 79198, 20646, 20735, 38863, 118191, 462,
    59115, 230851, 223959, 25718, 51896, 190757, 95129, 306322, 39433, 236549, 70143, 184051,
    74716, 95178, 77109, 76984, 36372, 231186, 143462, 1108, 163299, 168365, 79347, 193, 59250,
    107502, 277480, 8533, 288311, 145613, 1128, 168272, 39552, 52745, 20890, 283454, 52145, 76721,
    108563, 240053, 110290, 151177, 141232, 21251, 145460, 70957, 277664, 52795, 145370, 70681,
    27691, 151185, 203239, 180794, 75109, 100457, 142251, 171959, 124062, 116839, 4860, 60004,
    70668, 217213, 1062, 21136, 91337, 48523, 46220, 76762, 83396, 3142, 166636, 129342, 60823,
    96299, 77859, 232083, 230422, 40018, 23031, 75322, 30058, 77219, 94541, 145848, 129146, 93637,
    2497, 244000, 13241, 37445, 237763, 112590, 32730, 33294, 123137, 120363, 9528, 154791, 1139,
    9688, 54254, 92456, 91310, 52707, 212080, 59741, 253529, 137164, 93544, 207164, 39919, 91385,
    60502, 131799, 280379, 35308, 185832, 22982, 143781, 124011, 232198, 204968, 10901, 10981,
    11710, 212103, 54285, 213486, 276482, 232015, 55755, 156941, 61389, 239414, 208053, 146101,
    129912, 234949, 103167, 30306, 2516, 13217, 112243, 183718, 131657, 111511, 37019, 261546,
    237623, 2648, 34282, 102946, 191474, 3861, 124385, 55266, 166785, 237745, 22688, 143171,
    147123, 217719, 175710, 232518, 152489, 83264, 61728, 13532, 30563, 22768, 23619, 63924,
    156468, 72266, 259691, 71161, 62827, 232281, 152590, 152594, 152619, 12742, 139294, 223854,
    266811, 248856, 75637, 244619, 105842, 306715, 261861, 285366, 98223, 317070, 237198, 292903,
    236466, 236261, 87899, 225762, 233116, 235820, 6454, 236374, 236729, 194037, 148700, 274100,
    6839, 278485, 143559, 143344, 279763, 237434, 126734, 67721, 75715, 262473, 38253, 283040,
    234025, 277235, 234090, 188755, 187778, 149652, 243339, 304111]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [35107, 25266, 20162, 35554, 69956, 31787, 94355, 32252, 154, 223017, 76781, 131127, 121735,
    27536, 35871, 84763, 154037, 107453, 60162, 21305, 104549, 75436, 20448, 116008, 144406, 9215,
    77371, 9963, 35893, 1184, 36705, 219307, 145740, 86808, 77916, 37189, 27781, 198061, 53470,
    61422, 185406, 185922, 13343, 78197, 142310, 229440, 111190, 208755, 326183, 43166, 294043,
    275787]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, -8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [20095, 35107, 31787, 27341, 123595, 272306, 223017, 32252, 84763, 59138, 121735, 20223, 217036,
    20868, 131127, 27536, 20953, 82782, 21305, 35545, 277991, 52125, 9215, 77371, 9517, 100347,
    36705, 77916, 197077, 27781, 122072, 191063, 185406, 142310, 229440, 111190, 309890, 43166]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, -8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [20095, 35554, 74517, 27341, 123595, 82782, 223017, 231955, 231878, 471, 121735, 84763, 107453,
    217036, 59138, 76781, 39781, 20448, 20953, 59550, 60162, 35545, 183658, 20868, 9215, 205881,
    100347, 52884, 192707, 1462, 36705, 86808, 77916, 27781, 198061, 185406, 211303, 142310,
    97426, 154762, 309890, 177247, 160680, 17329, 285084]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, -8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [35107, 25266, 35554, 69956, 74517, 27341, 31787, 123595, 154, 223017, 32252, 231878, 234905,
    107453, 60470, 39781, 154045, 20953, 51926, 116008, 60162, 21305, 54361, 75436, 20448, 144406,
    9215, 1015, 52884, 45977, 28625, 28954, 36705, 104549, 157685, 223400, 86808, 37189, 60950,
    286539, 198061, 224448, 13343, 142310, 193504, 229440, 97426, 154762, 236238, 297794, 266500]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, -8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [12, 69892, 27250, 32208, 25266, 35554, 20162, 69956, 20198, 35590, 154045, 198462, 47103,
    32252, 115798, 138003, 107453, 51728, 115907, 85, 129784, 70026, 231878, 35871, 8313, 70111,
    27306, 91138, 102383, 76928, 230851, 76748, 223959, 20646, 219215, 36372, 92339, 116008,
    20367, 118183, 20735, 59434, 154, 80404, 39433, 306322, 190757, 196341, 31831, 277480, 184051,
    33489, 110290, 1104, 166598, 28954, 79347, 142658, 75109, 20448, 76721, 231903, 1128, 145460,
    21043, 203239, 110043, 8908, 60470, 85337, 207724, 230393, 60004, 21251, 45977, 116243, 95983,
    20890, 231972, 180794, 96299, 3187, 40018, 75322, 75436, 93620, 1015, 123137, 70668, 94593,
    53123, 91337, 60162, 104549, 157685, 3140, 100457, 60500, 181993, 143781, 145740, 198904,
    204968, 224422, 75281, 21884, 173830, 173904, 110671, 30058, 77219, 61465, 222738, 169321,
    30306, 93637, 244000, 111511, 208560, 13343, 40744, 236609, 62673, 105336, 86064, 62821,
    49065, 232281, 154762, 242235, 112590, 9528, 1143, 102720, 92456, 212080, 35893, 168071,
    189868, 168149, 214180, 39919, 91385, 131799, 185832, 223400, 178993, 124011, 185771, 232198,
    171959, 86808, 37189, 156941, 198061, 53470, 249407, 46290, 111330, 11923, 31859, 29690,
    36154, 194052, 172472, 71149, 228967, 230483, 183718, 188466, 237623, 13241, 191474, 3861,
    224647, 158588, 30475, 3958, 55266, 236067, 239493, 78197, 239512, 21988, 146411, 147605,
    83788, 2852, 175710, 229440, 132066, 104847, 223097, 193273, 12518, 49087, 41082, 163769,
    223534, 232611, 223946, 105842, 14361, 298001, 237174, 289167, 237184, 304530, 88184, 122684,
    285465, 66426, 299750, 186940, 15733, 229850, 43337, 233517, 236374, 294043, 265728, 6723,
    233543, 233604, 197311, 297794, 78593, 76486, 233890, 262473, 291762, 234025, 142085, 277235,
    195696, 17329, 234115, 266500, 243337, 44612]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [65, 35107, 94355, 224020, 8189, 20588, 70143, 179, 213546, 20488, 84761, 92979, 207702, 33806,
    33266, 51926, 82796, 223017, 96009, 33573, 9776, 21305, 283454, 154346, 237050, 116211, 47226,
    165700, 39547, 39552, 1184, 76760, 263664, 20922, 242028, 248788, 129146, 223692, 221781,
    165450, 82201, 92384, 74851, 27594, 85599, 32411, 236929, 221612, 138385, 151250, 109428,
    124062, 230422, 146743, 261580, 54361, 154674, 287096, 71302, 145848, 93119, 254093, 12530,
    237139, 42102, 268885, 164534, 112857, 312537, 320841, 244645, 286030, 250833, 237434, 244536,
    171063]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, -8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [207110, 35107, 65, 94355, 224020, 92692, 51898, 51795, 70143, 28468, 84761, 8252, 231186,
    184928, 240053, 223017, 190989, 253529, 131127, 283454, 11067, 259554, 234893, 104132, 39552,
    76762, 168365, 263664, 21305, 124062, 212103, 129146, 82201, 193, 165700, 27691, 46220,
    280379, 221612, 138385, 242104, 230422, 55755, 287096, 208053, 61422, 169268, 145848, 93119,
    46143, 142310, 40901, 182218, 30561, 320094, 190822, 265654, 112857, 235820, 43166, 24291,
    278485, 279763, 113789, 237434, 262577, 171063, 153608]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, -8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [207110, 35107, 92692, 179, 70143, 203208, 28468, 143022, 27341, 8252, 231186, 74716, 20488,
    25708, 234893, 193, 184928, 51926, 240053, 168365, 249, 108563, 190989, 116211, 96011, 110403,
    283454, 242028, 237050, 9215, 39552, 76760, 253529, 157622, 263664, 9803, 54361, 129146,
    95178, 104132, 95869, 33294, 9514, 102407, 50926, 27691, 27594, 52745, 46220, 28625, 21305,
    36705, 280379, 124062, 230420, 154674, 287096, 76254, 206524, 145848, 93119, 37019, 230496,
    46143, 97426, 182218, 156468, 81154, 237139, 49145, 112857, 235820, 24291, 244644, 226632,
    188755, 171063]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, -8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [28296, 207110, 224020, 179, 143022, 20588, 123743, 109785, 51704, 92979, 20488, 231186, 20565,
    25708, 92384, 25839, 249, 49551, 51926, 190989, 116211, 47226, 253529, 96009, 241839, 70487,
    237050, 74716, 82796, 165700, 85599, 76760, 9803, 118981, 54361, 129155, 171929, 165450,
    33266, 205883, 27594, 36705, 72498, 3206, 151250, 109428, 230420, 146743, 30037, 154674,
    287096, 48634, 206524, 230496, 46143, 229414, 2845, 138998, 97426, 12530, 81154, 237139,
    268885, 112857, 235820, 320841, 226632, 89386, 262577, 34819, 164956]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, -8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [12, 25266, 8126, 20162, 35871, 47103, 115798, 20198, 198462, 35590, 138003, 165450, 154037,
    27306, 8344, 20588, 8385, 92979, 20277, 193, 20350, 25478, 47607, 69986, 70118, 36372, 32730,
    76721, 231903, 82796, 95140, 94170, 47146, 224078, 102383, 102564, 48493, 142163, 8908, 33525,
    20735, 29088, 20790, 115985, 70339, 173673, 245960, 35600, 108763, 217070, 48436, 171827,
    217047, 48358, 212517, 70658, 168071, 85599, 33573, 32411, 74811, 85337, 95983, 20890, 231972,
    236929, 221520, 33198, 1143, 101683, 46185, 39901, 165700, 39840, 137820, 35893, 39636,
    213546, 204631, 243881, 52836, 198682, 104210, 165788, 9415, 196341, 36751, 48604, 116046,
    39862, 21251, 27594, 8961, 96049, 28625, 277480, 205900, 36200, 168445, 47631, 20837, 80517,
    156429, 191160, 28897, 192760, 212080, 60162, 108893, 1257, 53123, 151378, 154838, 263722,
    146743, 135419, 53470, 168149, 131799, 32488, 181969, 223605, 3206, 155146, 110458, 131197,
    221724, 156727, 21884, 33806, 198061, 173920, 110671, 72614, 95529, 94628, 48634, 169268,
    124579, 165714, 72532, 144094, 151250, 311384, 182009, 235713, 40010, 51194, 2062, 221706,
    26001, 26502, 29237, 116407, 248788, 120404, 85863, 206765, 249399, 235740, 23089, 10502,
    189914, 40394, 60925, 41186, 11701, 21869, 10333, 29221, 265514, 223981, 168161, 77483,
    261082, 241913, 237062, 11797, 234937, 260783, 11206, 111330, 166723, 128429, 71511, 182112,
    23443, 135434, 72097, 34300, 103278, 166782, 193330, 124926, 181027, 12288, 131892, 232565,
    180477, 13927, 56002, 61728, 143493, 296866, 97501, 171929, 276067, 147320, 96824, 111982,
    141661, 117436, 147374, 4484, 37129, 118370, 286274, 147698, 181940, 116441, 50856, 75436,
    131609, 138029, 84995, 254093, 96436, 102941, 222643, 103208, 244014, 234982, 143813, 80706,
    102946, 117172, 103294, 128361, 29862, 72142, 116642, 29385, 143167, 236143, 80737, 83747,
    4069, 243920, 78197, 158407, 146384, 21988, 232479, 193489, 2858, 102157, 151672, 308157,
    4357, 130802, 83268, 175365, 222459, 2898, 12530, 265596, 12591, 263223, 12616, 154133, 97521,
    86064, 172616, 49065, 83848, 41093, 174002, 158474, 175591, 63582, 22067, 55623, 120856,
    112692, 249716, 102202, 83365, 135494, 26291, 31854, 93620, 32862, 138636, 105100, 188466,
    237623, 13241, 163900, 47500, 236146, 244764, 12360, 147127, 51037, 179163, 107730, 204948,
    13508, 12518, 260504, 61825, 116704, 49100, 63664, 12882, 112052, 30697, 320743, 175861,
    214582, 109023, 296963, 324200, 253580, 232611, 208737, 329026, 141799, 143218, 242313,
    299812, 105695, 87563, 237139, 105751, 276089, 14511, 193524, 263951, 237174, 237198, 306813,
    313978, 292708, 264009, 264029, 179428, 289920, 159547, 290905, 317880, 42160, 301891, 147927,
    225606, 157050, 49160, 108192, 303878, 274517, 148086, 23872, 14831, 139598, 125312, 314016,
    257461, 98683, 268867, 42503, 301250, 326295, 78477, 269568, 84263, 271967, 109714, 31014,
    235894, 174206, 174222, 170157, 276026, 179569, 170173, 112762, 279554, 15398, 216606, 235318,
    265621, 209352, 242693, 160281, 252868, 246666, 24258, 265669, 284897, 230558, 135556, 300731,
    196600, 92015, 233385, 268907, 42775, 278337, 307486, 192043, 264229, 267166, 261197, 179638,
    140076, 122742, 93203, 140093, 320841, 84396, 6408, 229850, 259849, 244645, 281492, 294043,
    282717, 265712, 143976, 24349, 264348, 213015, 317977, 66883, 187139, 155604, 265744, 16090,
    173003, 43599, 263290, 195207, 262235, 43661, 277581, 258212, 307048, 43737, 282066, 209762]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [246996, 263524, 257135, 117613, 43890, 302084, 126431, 261126, 7031, 28173, 7053, 298773,
    94952, 265814, 252957, 265830, 271612, 190167, 245033, 177422, 308248, 260463, 113821, 226640,
    126604, 183852, 184699, 180340, 262404, 89145, 265891, 243046, 267439, 260477, 114009, 322718,
    265907, 212724, 89436, 16913, 238826, 307204, 278728, 291762, 187529, 283884, 195615, 283410,
    50554, 307265, 57779, 260154, 220857, 244730, 264609, 206884, 304830, 204413, 255309, 260171,
    234069, 195696, 119556, 311974, 17329, 265987, 262545, 245103, 285083, 262577, 243279, 308001,
    46661, 187815, 270361, 17456, 305729, 149642, 266500, 154303, 17490, 247374, 265191, 149722,
    255527, 244528, 256324, 255559, 34819, 316850, 261462, 260313, 266025, 271830, 81695, 44723,
    17678, 271840, 164965, 68456, 7940, 195884, 266053, 24806, 234263]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [35095, 51548, 20129, 47079, 228171, 65, 25438, 69933, 32236, 69937, 59072, 8189, 123743, 75903,
    115838, 28495, 51636, 35562, 184935, 228196, 33266, 45772, 8440, 70143, 207702, 153979, 76657,
    173, 150940, 166598, 79268, 192675, 85186, 85421, 189868, 70607, 79172, 203160, 39218, 110404,
    60276, 32343, 154804, 48095, 207810, 407, 174729, 110322, 47236, 231886, 213933, 245631,
    49512, 47411, 93332, 505, 28954, 110343, 29558, 20648, 35249, 179014, 151166, 50960, 206782,
    145679, 1264, 49532, 9134, 151080, 1693, 76965, 218685, 151871, 138399, 71302, 54403, 240983,
    32845, 96947, 122551, 86624, 62749, 62821, 204203, 94718, 60380, 39570, 3092, 198779, 33762,
    96276, 157757, 46290, 119128, 268550, 116512, 112116, 172421, 55849, 219461, 31859, 172048,
    237789, 142550, 83616, 48872, 62198, 136965, 185386, 37473, 12246, 97321, 219695, 36173,
    183756, 77615, 4956, 21625, 63954, 96693, 71572, 168880, 249828, 51041, 123473, 146580,
    152646, 4589, 83940, 75591, 231533, 64135, 232604, 223535, 14177, 200047, 97893, 245817,
    225219, 84041, 276128, 312473, 185538, 73342, 322872, 98715, 286300, 176512, 258029, 236858,
    113958, 217383, 57099, 233840, 275333, 324664, 260115, 211605, 35377, 17428, 149623, 57855,
    324590, 255687, 286946, 215780]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [27266, 31659, 25776, 28314, 145138, 94355, 50755, 28511, 70273, 25586, 222339, 189194, 21015,
    20604, 39930, 258780, 20867, 151561, 86905, 266461, 87058, 208376, 96255, 49553, 39547, 1092,
    269244, 71253, 199528, 184027, 128393, 4511, 208399, 268800, 105615, 144336, 194502, 65640,
    197334, 288628, 299977, 89627, 284086, 260329]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [27250, 38863, 94355, 28314, 84761, 20387, 59184, 70273, 213524, 70110, 51898, 80386, 20448,
    20604, 224100, 189194, 49553, 20867, 168718, 96255, 102722, 30058, 86905, 86922, 163323,
    93364, 96299, 171959, 86162, 258780, 53692, 199528, 230483, 257179, 128393, 266461, 87058,
    63555, 122220, 192908, 4511, 208399, 105615, 269457, 194502, 184746, 265175]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [204272, 27250, 85092, 38863, 213524, 168699, 32252, 25839, 59184, 32795, 91138, 20448, 109785,
    491, 52328, 224100, 153995, 189194, 52472, 145556, 156839, 39930, 86367, 168716, 245976,
    59838, 163323, 92532, 102720, 91337, 1618, 33202, 3140, 96299, 3187, 40436, 178993, 30058,
    204164, 294561, 13162, 230483, 257179, 132145, 194502, 309957, 184869, 288628, 184746]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [27250, 27266, 38863, 28511, 50755, 25839, 51554, 80386, 168699, 32795, 91138, 20448, 491,
    253918, 59838, 258780, 20867, 189194, 168716, 96255, 26054, 52470, 224520, 39930, 151561,
    86367, 124168, 71249, 40436, 171959, 30058, 212610, 184027, 257179, 128393, 122220, 4511,
    208399, 105615, 144336, 300316, 65640, 65830, 288628, 184746, 17440, 243337, 306473, 266262]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [35095, 51548, 20129, 47079, 27250, 228171, 65, 85092, 69933, 84761, 94355, 32236, 8189, 69937,
    32252, 8379, 76928, 75903, 51898, 92339, 70143, 33266, 76671, 192675, 207702, 20387, 224100,
    25674, 213524, 189868, 20448, 85186, 32343, 52328, 49532, 213933, 39218, 491, 49512, 52472,
    145556, 20646, 163321, 154804, 207810, 107520, 237493, 8523, 76838, 32795, 206782, 60380,
    1418, 1268, 94593, 1579, 154816, 33202, 154346, 96299, 50960, 30058, 245976, 123137, 92532,
    93397, 9180, 156839, 48532, 221612, 40436, 86162, 204164, 54403, 37259, 62821, 122220, 4510,
    206701, 23719, 1683, 84939, 96986, 219457, 199528, 37361, 219633, 163464, 93633, 169601,
    230483, 122119, 185386, 37487, 286381, 188360, 4956, 21625, 96693, 248763, 96803, 63555,
    11579, 4517, 34411, 30645, 231533, 300471, 34440, 105615, 278215, 194502, 322872, 176440,
    103692, 209300, 106549, 126579, 243029, 301719, 305586, 184746, 47850, 266390, 187546, 324668,
    201734, 265175, 260288, 44714, 294395, 215780]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [115838, 28495, 70110, 8440, 123743, 51642, 173, 59072, 110404, 35562, 184935, 49553, 47411,
    47236, 245631, 166598, 407, 1015, 28954, 60276, 231193, 141257, 102722, 9134, 1618, 48095,
    240983, 122551, 231886, 168718, 39570, 93364, 976, 219322, 157757, 103126, 116512, 48872,
    86922, 12246, 136809, 219695, 86624, 208399, 269457, 98688, 238697, 260115, 324590, 261237]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [8147, 28283, 115838, 92292, 28495, 35146, 70110, 118148, 32270, 173, 8507, 51686, 33470,
    218103, 82201, 258829, 50132, 51642, 91126, 59072, 110404, 1015, 47411, 9134, 1618, 45990,
    150998, 118183, 45737, 976, 283454, 165740, 120710, 219695, 12656, 62876, 269439, 125435,
    318897, 323757, 133087, 308841, 197341]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [204272, 8147, 69956, 129784, 28283, 92292, 115838, 85, 32270, 118148, 91138, 35562, 8507,
    123743, 80404, 218103, 91126, 118183, 184445, 1015, 166598, 28954, 3245, 231886, 85520, 39547,
    91337, 131088, 138385, 136091, 134253, 264536]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [204272, 28495, 115838, 38863, 228196, 110404, 173, 35562, 32270, 91138, 123743, 184935, 25839,
    47411, 245631, 166598, 60276, 403, 28954, 79172, 91126, 21349, 168731, 151871, 39930, 245123,
    231886, 153995, 168716, 102720, 76965, 138399, 71302, 136091, 240983, 229353, 31859, 29690,
    32034, 12246, 219695, 257179, 86624, 63954, 288628, 260115]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [204272, 69892, 27250, 92292, 28283, 8147, 69933, 69937, 35554, 32236, 228171, 129784, 32252,
    69956, 32700, 219215, 85, 20448, 109785, 91138, 8507, 32270, 8313, 8379, 70154, 76928, 25839,
    115838, 70111, 80404, 38863, 92339, 20648, 427, 91126, 123743, 51864, 116008, 92532, 1268,
    205883, 231886, 223959, 231955, 102558, 20488, 207702, 118559, 49512, 213524, 1104, 163321,
    91337, 20367, 306322, 245976, 1128, 166598, 110043, 59992, 230393, 31831, 10936, 60470, 50926,
    76965, 203239, 189868, 52328, 180794, 154346, 13000, 102720, 198771, 145556, 33202, 70487,
    3140, 3187, 77917, 40018, 10994, 50960, 94610, 71302, 46143, 2768, 184445, 92384, 1015,
    123137, 9514, 94593, 145449, 116243, 71698, 28954, 96299, 168899, 37189, 75281, 199166,
    173904, 75322, 30058, 204164, 136091, 206782, 61465, 2355, 228330, 245123, 230483, 144660,
    230496, 145033, 240950, 193273, 242088, 62687, 105336, 33023, 154762, 93806, 124145, 223400,
    143781, 178993, 171959, 86808, 173830, 242028, 145839, 119128, 179269, 31859, 223692, 119188,
    137327, 63162, 131657, 109544, 124684, 55077, 124354, 193487, 22596, 63295, 55266, 208560,
    4165, 2845, 225025, 213720, 179028, 186122, 34363, 266458, 80793, 62821, 147271, 235561,
    235594, 245499, 48711, 223534, 290769, 232697, 159146, 236652, 289167, 304947, 322872, 15353,
    299686, 242598, 122684, 170212, 268885, 310746, 180663, 139924, 125744, 286233, 6081, 6104,
    306904, 295272, 56438, 137601, 266442, 6328, 125913, 186940, 280825, 226252, 281970, 235855,
    197311, 153206, 297149, 78593, 43813, 89390, 233900, 184746, 323083, 134253, 142085, 134406,
    304054, 291184, 234115, 17583]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [35095, 51548, 20129, 65, 47079, 8189, 70143, 184935, 96009, 33266, 25674, 207810, 213933,
    76671, 403, 39930, 145679, 221612, 37259, 96955, 96986, 242150, 29849]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, -8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [35095, 51548, 20129, 65, 8189, 118148, 70143, 107453, 8523, 96009, 94355, 224020, 230851,
    184051, 118183, 80389, 213933, 39218, 33266, 218103, 76760, 47226, 1184, 221612, 138385,
    231465, 189961, 156815, 105842, 149736]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, -8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [8141, 28296, 207110, 20129, 59015, 230851, 107453, 118148, 70026, 20565, 184051, 76738, 115907,
    51704, 51926, 118183, 79347, 231186, 59434, 51728, 47226, 39807, 76760, 96009, 21043, 257648,
    229260, 143022, 59073, 190989, 59838, 70838, 230420, 156815, 153995, 218103, 39433, 110290,
    60004, 9668, 45977, 39919, 224422, 204987, 30037, 156941, 231465, 229578, 183718, 242150,
    103250, 189961, 61633, 242195, 147605, 147168, 221781, 41082, 105842, 242405, 259872, 272738,
    149736]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, -8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [35095, 27266, 20129, 65, 184935, 8189, 8780, 59434, 70838, 257648, 229260, 28296, 230851,
    213933, 76671, 59073, 80389, 39930, 145679, 76760, 39919, 3225, 231465, 242150, 29849, 242195,
    269156, 249077]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, -8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [35095, 204272, 69892, 20129, 27250, 27266, 228171, 65, 69933, 69956, 8189, 69937, 115838,
    184935, 32270, 38863, 219215, 76928, 51636, 123743, 228196, 35562, 92339, 25839, 207702,
    76657, 35550, 70181, 50743, 20488, 168699, 79268, 431, 166598, 85474, 189868, 266596, 110043,
    180794, 79172, 168731, 20448, 39218, 306322, 49512, 128989, 60276, 91138, 407, 245617, 189194,
    33202, 231886, 50926, 154346, 213933, 489, 1268, 32795, 28954, 222689, 153995, 26054, 52470,
    94593, 110376, 154804, 135315, 204164, 54403, 245976, 1104, 168832, 9514, 59838, 47333,
    102720, 35249, 49532, 8928, 128304, 76965, 151871, 40436, 151166, 190706, 29495, 39930, 30058,
    83546, 71302, 291321, 84959, 174876, 2355, 32845, 35335, 48872, 184027, 59992, 91337, 96276,
    167176, 22989, 178993, 171959, 206609, 61066, 206782, 151561, 229539, 86367, 222416, 96955,
    112116, 31859, 237789, 142550, 32034, 83616, 37473, 29849, 147041, 33871, 2768, 77615, 4956,
    257179, 51168, 240459, 185410, 154402, 27905, 62749, 71574, 33019, 219412, 147271, 249828,
    93806, 231533, 64135, 232604, 242288, 125062, 223534, 290769, 225219, 87714, 317365, 304947,
    169929, 200549, 314906, 113958, 89369, 249077, 226864, 184746, 293614, 68052, 290474, 168320,
    323496, 243315, 17440, 121920, 90006, 243337, 306473, 264847]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [51548, 28296, 32236, 51554, 20867, 28495, 25438, 173, 85186, 47411, 813, 110404, 110322, 39333,
    110343, 198779, 93397, 151080, 236052, 49995, 2007, 61224, 50960, 37207, 46290, 2322, 111472,
    242055, 230496, 86624, 105615, 84041]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, -8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [51548, 47079, 85092, 92292, 32236, 32252, 70143, 33266, 8379, 109785, 47411, 213524, 110404,
    52328, 96299, 3187, 138399, 91126, 51864, 145556, 50960, 29690, 230496, 266458, 168880,
    245499, 322872, 314981]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, -8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [20550, 8157, 32252, 32236, 28296, 92292, 85092, 109785, 8379, 32700, 51554, 205883, 230393,
    28397, 229260, 49444, 70111, 8780, 129784, 213524, 1128, 145556, 46241, 3225, 50960, 61465,
    230496, 63295, 285967, 245497, 232697, 314981]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, -8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [51548, 28296, 20550, 32252, 92292, 51554, 20867, 8780, 70111, 198567, 230393, 35128, 116018,
    39333, 813, 245499, 59170, 39317, 21368, 205883, 93397, 145556, 236052, 46241, 84855, 3225,
    37207, 2322, 29690, 230496, 63295, 86624, 199681, 96686, 95028, 314981]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, -8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R07.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (3,3,5) (7,-8,7) (1,0,1) R07.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (3,3,5) (7,-8,5) (1,0,1) R07.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (3,3,5) (5,-8,5) (1,0,1) R07.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (3,3,5) (5,-8,7) (1,0,1) R07.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-4,3) (1,0,1) R07.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (3,3,5) (7,-8,3) (1,0,1) R07.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (3,3,5) (7,-8,1) (1,0,1) R07.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (3,3,5) (5,-8,1) (1,0,1) R07.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (3,3,5) (5,-8,3) (1,0,1) R07.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-4,1) (1,0,1) R07.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-8,3) (1,0,1) R07.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-8,1) (1,0,1) R07.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-8,1) (1,0,1) R07.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-8,3) (1,0,1) R07.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-4,1) (1,0,1) R07.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-8,7) (1,0,1) R07.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-8,5) (1,0,1) R07.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-8,5) (1,0,1) R07.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-8,7) (1,0,1) R07.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-4,3) (1,0,1) R07.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (3,3,5) (7,-8,-1) (1,0,1) R07.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (3,3,5) (7,-8,-3) (1,0,1) R07.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (3,3,5) (5,-8,-3) (1,0,1) R07.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (3,3,5) (5,-8,-1) (1,0,1) R07.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-4,-1) (1,0,1) R07.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (3,3,5) (7,-8,-5) (1,0,1) R07.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (3,3,5) (7,-8,-7) (1,0,1) R07.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (3,3,5) (5,-8,-7) (1,0,1) R07.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (3,3,5) (5,-8,-5) (1,0,1) R07.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-4,-3) (1,0,1) R07.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-8,-5) (1,0,1) R07.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-8,-7) (1,0,1) R07.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-8,-7) (1,0,1) R07.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-8,-5) (1,0,1) R07.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-4,-3) (1,0,1) R07.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-8,-1) (1,0,1) R07.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-8,-3) (1,0,1) R07.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-8,-3) (1,0,1) R07.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-8,-1) (1,0,1) R07.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-4,-1) (1,0,1) R07.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-2,-1) (1,0,1) R07.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-8,-1) (1,0,1) R07.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-8,-3) (1,0,1) R07.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-8,-3) (1,0,1) R07.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-8,-1) (1,0,1) R07.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-4,-1) (1,0,1) R07.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-8,-5) (1,0,1) R07.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-8,-7) (1,0,1) R07.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-8,-7) (1,0,1) R07.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-8,-5) (1,0,1) R07.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-4,-3) (1,0,1) R07.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,-8,-5) (1,0,1) R07.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,-8,-7) (1,0,1) R07.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,-8,-7) (1,0,1) R07.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,-8,-5) (1,0,1) R07.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-4,-3) (1,0,1) R07.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,-8,-1) (1,0,1) R07.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,-8,-3) (1,0,1) R07.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,-8,-3) (1,0,1) R07.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,-8,-1) (1,0,1) R07.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-4,-1) (1,0,1) R07.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-2,-1) (1,0,1) R07.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-8,7) (1,0,1) R07.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-8,5) (1,0,1) R07.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-8,5) (1,0,1) R07.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-8,7) (1,0,1) R07.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-4,3) (1,0,1) R07.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-8,3) (1,0,1) R07.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-8,1) (1,0,1) R07.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-8,1) (1,0,1) R07.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-8,3) (1,0,1) R07.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-4,1) (1,0,1) R07.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,-8,3) (1,0,1) R07.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,-8,1) (1,0,1) R07.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,-8,1) (1,0,1) R07.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,-8,3) (1,0,1) R07.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-4,1) (1,0,1) R07.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,-8,7) (1,0,1) R07.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,-8,5) (1,0,1) R07.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,-8,5) (1,0,1) R07.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,-8,7) (1,0,1) R07.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-4,3) (1,0,1) R07.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (3,3,5) (0,-1,0) (1,0,1) R07.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (3,3,5) (0,-1,0) (1,0,1) R07.union 0 :=
  done0

end Sun273568.Quad.Geo3.R07.NegY
