/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R07Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R07.NegY
/-- Packed bitset 0 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask0 : Nat := sunMask% [
  "edecfcffffffedfcfceeccecffffffedcffcfcecececfcfcecccecffffffeffffceeeffeeeeeefefceecec",
  "dcfcfdfcecffffffeccdececccfeecccece9a8ebfdd9b9a9c9b9efeeeg14/defedfddceda9ceabbf9bbba9",
  "8fa9a9aaadabaaafadf8ada998b9bff9a9ffffffa989e9f998bba98aa9ebafaabfbbbbabaefaefeeeeffff",
  "ffabaafaffeeeeefffeebbaeaabfbbbbefefeeabaaaaabaaefefaaaaabbababfffaaffffffababeaabaeba",
  "fffaebffecfdfffffdececfdeceeffffffffefecfcffffffecfcfceeecfcffffffeceffcfdfdfdeeeeffed",
  "ecfcfcfcfcfffcfcffffffeffffcececffececfceab8fcfdb9fda888ffefeefeffffffa998fcfdfdfdffff",
  "ffe88cfcbf9bffaf8ffeaf88feafaaffbc88fcaabafeb9f8fcffffffbbbffffca8fea8f8feeaaaaaffbbbf",
  "bbbbbbeeeeeeffffffabbefafeeeeeeefffeaabeaebfbbfbefafaaaaaaaaffffffaeafaaaabababbfaaaff",
  "ffffbaabfaaeeabaaaeaaaffffffbdf9f9a8f8f8ecfcecffffffa9f8fffcfceefdfffdecfeecbffffbaaff",
  "eff8fae8aafaefacf8ecf8fcf8b9f8e8ffffffa8f9e8b8fcfab8f8e8efafacbdb9bdaf88bcedceefffffff",
  "bbaafefdecfcedddecad8cbcbfbfbfab8faced88acffffffad8caea998bcbdf9acffffffedcdffa988beff",
  "fffff8acf8fd9df9fcacf8fccefcfffffff99dfdfdfdfdfcdcfcfc8cf8fffffff88ff9faaefefabeffffff",
  "fff89cf8f9fcf8fffffffc8dfcf88cfaff8ff8e8b8abfdfdffb999bbeeeeffffffffaf88fbffeeeffcdcef",
  "a88fabffdfffa8cfebffffffbaaaafec8cebf8b8bbg12/af8ffba888bbb99dbbfff9b9fffdfdbfb9f9fffd",
  "fdffffffbfbff9fffdfdfffffdbffdbbffbbbbfffffdbfbff9ffbbbfbff9b9bfbdb9bff9b9ffffffbfb9f9",
  "bfbfbbffffffecfcfcfdddfdeeccfcfdddffffffffedccfcfceefcecdffceccefcffdfffecfffcecccfcee",
  "eeffecccfcecdcfffdfcfcffffffeefffefcccffecccfcefefefbfbfbfafafbfffefffffffffafbfffffef",
  "efefffefabafafbfbfbfabafafefefefabffafafafafabbfbfffffefffffffabffffabafbfabafefe8ffff",
  "bd9ff9b89ff8eccffcffffffbb8ff8fceffcfcdffcb9dff9bf9ffbffffffa88ff8aaafffaecff8bafff8b9",
  "fff8ffffffa8cff8a88fffa88fffefaaa8ffdffdbffab8efceecffffffaf8ff8ffeeecffdffdaf8ea8ffdf",
  "ffbf9fb9af8aa8ffffffffcaa8af9ababffaa8ffffffaf8be8afabbaaffaa9f9b9b9bd99fdb9f9f9fdddfd",
  "ffffffb9b9f9fdfdfdffddfdf9fdbfffdfffb99fbfb999b9ffffffbd99b9bb9db9bbfbbbfffffff999f9ff",
  "ffffb999b9efa8a9ffffffbf99f9efcfefffffffafeafaffececefddeeffaeaabf9bbbef8fa8afc8a8bfbb",
  "bfffc8a8af98b8bff8b8ffffffaf89e8afc8fabf88aag241/cececbd99b9a888bceeeeeeffffffabaafaff",
  "ffffecdceca88ca8ff9fbfa88faab999b9aaaaafbdf8a8aaffbfbff8a8ffffffeeefeeffffffa888a8f8ac",
  "faffffffa8b8feececfeffffffa9befafcecfffcfcfeececfefffffba8fffaa8a8fabfbbg11/cfef9f8faf",
  "ffffff9bbfba8a8ffa8f8faffffffbf99fdecccfcecccecffffffaf89f8fcedececdeecaaaeaaff9fbba88",
  "fa8a8cca8ffffffafc8a8a898f9b9f8aaffffffa88fe8f8a8baa89af8ffffffbdf9bdacf8fdecfcedfffff",
  "fadf8fdfffcefecfcedeaffffbffbbfa8ffada8f8adfefaafaff8bda8f8bfb9ffadffffffa8ffefa8f8bfe",
  "8f8adfeefeeffffffffeefefeeeeg10/efefeeefefefeeefeeeeefffffffeefeefefeeefeeeeffeeeeefff",
  "efefffefefffffffeeffefffffffeeeeeedeeeffd9ffda99abcedcefdffffffed8ff8fdeeefeddeecad8ea",
  "8bffbbbe9afa8a9aaa8abfeafad8aa8a9dab8g12/a98be9afcbffb98aa8e9ffe8fffffffdfffcedcfecfff",
  "fffa98ffffdefefeddfeca98fe9bffffba9ffecbf8fe8afafefaf8fe8bbfffaf9ffeaffffffeb8fe8b99ff",
  "fa98fefe8afa9fdbfbdaaafbbecefedffffffa99ff9fcefedecdfeda89fa9bf9fbbffffffa88fe9ffffffe",
  "ccfeda99fb9fdffefffffffa88fe9ffffffa88ffdf8f8f8bdf9f9b8f8f8fcfcfcffffffbbfff8fcfcfcfcf",
  "cfcb8fcf8fffbfff8fff8b8f8f8fafafffcfcffbff8f8bff9f8ffffffb8f9f8b8f8fbbffaf8ffffffbd99b",
  "9a889b8eccdecffffffa9c9f8fcededecdfeca88fa8bf9bbbaaafaaa999a8baabbfbc8fa8a899bfb9f9aaf",
  "fffffa8f9e8a889baa889a8e8a9ffbd99ffecccffffccffffffffa988fffcecffeefeffac8effbf9bffa88",
  "fffa888ffffffffac88fff898ffb9f8ffffffffa8a9ffa88fffa889ff"]

/-- Packed bitset 1 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask1 : Nat := sunMask% [
  "edecfcffffffedfcfcecccecffffffedcffcfcecececfcfcecccecffffffeffffceeeffeeeeeefefccecec",
  "dcfcfdfcecffffffeccdececccfeecccece9a8a9fd99b9a989b9efeeeg14/defedfddceda98ca9bf9bbba9",
  "8fa9a988a9abaaafadf8a9a998b9bff9a9ffffffa989e9f998bba988a9ebabaabfbbbbabaafaefeeeeffff",
  "ffabaafaffeeeeefffeeabaeaabfbbbbefefeeabaaaaabaaafafaaaaabbababbffaaffffffababeaabaaba",
  "fbfaabffecfdfffffdececfdececffffffffedecfcffffffecfcfcececfcffffffeceffcfdfdfdeeeeffed",
  "ecfcfcfcfcfdfcfcffffffeffdfcececffececfce8b8fcbd99fda888ffefeefeffffffa998fcfdfdfdffff",
  "ffa88cfcbf9bffaf8ffcaf88fcafaaffac88fcaabafeb9f8fcffffffbbbffff888fea8f8fceaaaaabfbbbb",
  "bbbbbbeeeeeeffffffabbafafeeeeeeefffeaabeaabfbbfbafafaaaaaaaaffffffaeafaaaabababbfaaaff",
  "ffffbaabfaaaaabaaaaaaaffffffbdf9f9a8f8f8ecfcecffffffa9f8fffcfcecfdfdfdecfcecbffffbaaff",
  "eff8f8e8aafaefacf8e8f8f8f8b9f8e8ffffffa8f9e8b8f8fab8f8e8efafacbd99bdaf88bcedccefffffff",
  "abaafefdecfcedddeca98cbcbf9fbfa98faca988acffffffad88aca998bcb9f9acffffffedcdfda988beff",
  "fffff8acf8fd9df9f88cf8fcccfcfffffff99df9fdfdfdfcdcfcf88cf8fffffff88ff9faaefafabeffffff",
  "fff89cf8f9fcf8fffffff88df8f88cfaff8ff8e8b8abfdddffb999bbeeeeffffffffaf88fbffeceffcdcef",
  "a88fabffdfffa88fabffffffaaaaafac88abf898bbg12/af8ffba888bbb999bbffb9b9fffdfdbfb9f9fffd",
  "fdffffffbfbff9fffdfdfffffdbffdb9bfbbbbfffffdbfbff9ffbbbfbff9b9bfb9b9bff9b9ffffffbfb9f9",
  "bfbfbbffffffecfcfcfdddfdecccfcfdddffffffffedccfcfcecfcecdffcecccfcffdfffecfffcecccfcee",
  "eeffecccfcecdcfffdfcfcffffffeefffefcccffecccfcefefefbfbfbfafafbfefefffffffffafbfffffef",
  "efefffefabafafbfbfbfabafafefefefabffafafafafabbfbfffffefffffffabffffabafbfabafafe8ffff",
  "bd9ff9a89ff8eccffcffffffa98ff8fceffcecdffcb99ff9bf9ffbffffffa88ff8aaafffac8ff8b8fff8b9",
  "fff8ffffffa88ff8a88fffa88fffefaaa8ffdffdaffab8efceecffffffaf8ff8ffeeecffdffdaf8ea8ffdf",
  "ffbf9fb9af8aa8ffffffaf8aa8af9ab8bffaa8ffffffaf8be8af8bbaaffaa9f9b9b9bd99f9b9f9f9fdddfd",
  "ffffffb999f9fdfdfdfdddfdb9fdb9ffdfffb99fbfb999b9ffffffbd99b9b999b9bbfbbbfffffff999f9ff",
  "ffffb999b9efa8a9ffffffbf99f9efcfefffffffafaafaffececefddecffaeaabf9bbbaf8fa8af88a8bfbb",
  "bfff88a8af98b8bff8b8ffffffaf89e8af88fabf88a8g240/ecececbd99b9a888b8eeeeeeffffffabaafaf",
  "fffffecdceca88ca8bf9fbba88fa8b999b9aaaaafbdf8a8aabfbfbff8a8ffffffeeefeeffffffa888a8f8a",
  "8faffffffa8b8faececfeffffffa9b8fafcecfffcfcfeececfebfbffba8fffaa8a8fabbbbg11/cfeb9f8fa",
  "ffffffb9b9fba8a8ffa8f8faffffffbf99f9ecccfcecccecffffffaf89f8fcedececdcecaaaeaaff9fbba8",
  "8fa8a888a8ffffffaf88a8a898f9b9f8a8ffffffa88fe8f888baa898f8ffffffbdf9bda8f8fdecfcedffff",
  "ffa9f8fdfffcefecfcedaaffffbffbbfa8ffada8f8adfafaafaff8bda8f8bdb9ffadffffffa8ffeda8f8bf",
  "a8f8adfeefeeffffffffeefefeeeeg10/efefeeefefefeeefeeeeefffffffeefeefefeeefeeeeffeeeeeff",
  "fefefffefefffffffeeffefffffffeeeeeedeeeffd9bf9a99ab8edcefdffffffa98ff8fdeeefeddeeca98e",
  "a8bffbbba98fa8a98aa8abfaafad8aa8a99ab8g12/a98be9af8bbfb98aa8e9ffe8ffffffedfffcedcfecff",
  "ffffa98ffffdefefeddfeca98fe9bffffba9ffe8af8fe8afafefad8fe8bbbffaf9ffe8ffffffa98fe8b99f",
  "ffa98fefe8afa9fd9fb9aaafbbeccfedffffffa99ff9fcefedecdfeda89fa9bf9fbbffffffa88fa9ffffff",
  "eccfeda99fb9fdffefffffffa88fe9ffffffa88ff9f8f8f8bdf9f9b8f8f8fcfcfcffffffb9fff8fcfcfcfc",
  "fcfcb8fcf8fffbffb8fff8b8f8f8bafafffcfcffbff8f8bff9f8ffffffb8f9f8b8f8fbbff8f8ffffffbd99",
  "b9a889b8eccdecffffffa989f8fcededecdfeca88fa8bf9bbbaaafaaa999a8aaabbfbc89a8a899bfb9f9a8",
  "ffffffa8f9e8a889baa889a8e8a9ffbd99ffecccffefccffffffffa988fffcecffeefeffa88cffbf9bffa8",
  "8fffa888ffffffffac88fff898ffb9f8ffffffffa889ffa88fffa889ff"]

/-- Packed bitset 2 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask2 : Nat := sunMask% [
  "fffffeg16/ecg17/dfffffffdg15/cfffffeffffeg12/efdffeg23/eefffffffdg41/dg17/dg27/dg23/de",
  "ffffefffbbg22/bfeg16/bfbffbbfeffffeafffag23/aeffffffaffbffbfffbeg91/dfffffffffdg23/dfb",
  "fbg14/effffefffffffbfbfefffffdfffffff9ffffbffbffffffffaffffeeg18/dfffdffffffbbfffffcfb",
  "ffaffbffeffbfbg12/efffeg18/eg15/bffefffffabffaag22/aaffffffbbfbffeeffffaffbfeg72/bg16/",
  "bfffffbffffffbffbffffffffbffffdeffffffdg10/eg16/eg13/dg17/dfffdg19/dfffcffffffeg10/eg1",
  "61/bffffefffffffbbffbfffffffeg15/bffffffffafbfbg12/afffffaffbbfbg62/bg62/eefffeg29/eg2",
  "4/eefffeeeg16/eefffffffffeffffffeg11/effffeffffffbg41/bfffffbg11/eg17/ebg16/abffffag25",
  "7/bg28/dfffffdg18/bfffffbffff9g17/bg24/bg38/bg24/bfefffffffffafbfffbg10/bffffffbffffff",
  "faffbffafffffbg366/bfffbg25/bfffbg24/bg11/bg22/bfffffffbfbffbffbffbffbg171/bffffbffbbf",
  "acffffe8ffadg19/dffedffffffb9fffffafbbfeffbeffeffeeg16/eg12/eg53/eg28/efefffeg13/eg12/",
  "dfff8g13/dffbffffffffdfff9f9ffecfbffafffffffeffffag12/edg10/bfffeffbfffeg25/dg17/bg11/",
  "dfffcfffffdg17/efdfffefffffffbg142/bffbg13/efffffffbg16/bffffffffbfffffffabbfffag15/bf",
  "ffffffbg12/bbfbffbffffeg10/bg11/eg10/bf8ffffedg10/bffffbbbfffffaffffeag15/bg17/bfffffb",
  "baffffedg67/eg17/eg34/"]

/-- Packed bitset 3 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask3 : Nat := sunMask% [
  "g23/dg17/dg23/dg61/dg121/bg47/bg36/eg110/dfffffffffdg23/dfffbg14/effffeg11/efffffdg15/",
  "bffffffffafffffeg22/dg15/bffag62/bffefffffabfffbg22/aag12/eeffffaffffeg138/eg261/eg19/",
  "eg24/eg22/eg68/bg97/eg30/eeg17/efffffffffeg23/eg66/eg17/eg23/ag257/bg28/dfffffdg18/bff",
  "fffbg22/bg24/bg63/bfeg11/bg21/bg13/afffffbg663/bfaeg32/edg13/affbg42/eg102/eg16/8g25/d",
  "fff9f9fffdfbg15/eg31/bg63/cg23/efffffeg175/bg25/bfffffffabffffbg23/bg13/bfbffbffffeg10",
  "/bg30/dg23/afffffbg15/bg99/eg17/eg34/"]

/-- Packed bitset 4 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask4 : Nat := sunMask% [
  "fffffeg17/dg17/dg23/cg10/eg12/effffeg23/eeg95/dg24/efffffffffbg22/bg23/bbfeg33/affffff",
  "fbffbffbfffbg92/dfffffffffdg23/dfbfbg14/effffefffffffbfbfefffffdg15/bg14/eg30/bfffffcf",
  "bffeffbg20/eg38/bffeg33/ag13/eeffffag77/bg32/bffffffffbfffffeg17/eg83/eg177/eg19/eg24/",
  "eg22/eg68/bg63/efffeg29/eg31/eg27/eg23/eg84/ebg17/bffffag286/dfffffdg18/bfffffbg47/bg4",
  "86/bg29/bg40/bg32/bffbffbffbg185/ag30/dffefffffffb9fffffag11/effeeg29/eg84/efffeg13/eg",
  "16/eg31/bfffffbffafffffffeffffeg12/eg18/bfffeg59/cfffffdg17/efffffefffffffbg159/efffff",
  "ffbg25/bfffffffebg41/bbfbffbffffeg40/edg23/eg121/eg17/eg34/"]

/-- Packed bitset 5 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask5 : Nat := sunMask% [
  "fffffeg59/eg10/eg12/effffeg23/eeg120/efffffffffbg22/bg18/bffffbbfeg33/afffffffaffbffbf",
  "ffbg128/bfbg27/bfbg15/bfffffffbg45/bfffffffbfffffbffeffbg14/efffeg34/bffeg33/ag13/eeff",
  "fffffbg122/eg17/eg83/eg172/bffffeg19/eg15/bffffffffafffbg18/affbbfbg62/bg63/efffeg89/e",
  "g23/effffffbg77/ebg17/bffffag257/bg53/bg28/bg24/bg486/bg29/bfffbg24/bg11/bg22/bfffffff",
  "bfbffbffbffbffbg179/bbfag41/bbfffffafbbfeffbfffeffeeg16/eg12/eg53/eg151/bfffeg43/bg15/",
  "eg23/efffffefffffffbg142/bg16/efffffffbg16/bffffffffbfffffffag29/bg12/bbfbffbffffeg10/",
  "bg11/eg10/bfag16/bg12/ag39/bg12/eg121/"]

/-- Packed bitset 6 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask6 : Nat := sunMask% [
  "g249/bg42/bffffbbg11/ag23/ag17/bg128/bg29/bfffeg13/bg16/effffeeg41/eg62/bffefffffefffe",
  "eg22/aag12/eefffffffffeg120/eg34/eg239/bffffefffffffbbffbfffffffeg24/afffbg18/affbbfbg",
  "125/eeg33/eg30/eeg27/eg18/eg11/bg59/eg17/eg23/ag257/bg53/bfffffbffffbg17/bg24/bg65/eff",
  "fffffffeg37/eg668/bbfag33/eg14/afbbffffffffeffeeg29/eg53/eg30/eg34/ag16/bg12/bfbffeefb",
  "g15/eg28/effbg47/bg15/eg23/efffffeg175/bg16/bffffffffbfffffffabffffbg23/bg13/bfbffbfff",
  "feg35/ag16/bffffbbbfffffafffffbg168/"]

/-- Packed bitset 7 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask7 : Nat := sunMask% [
  "ffeefeg36/effefefffeffffffffeffffeg21/efefffeefffffffefeffeefeeffffefeeg18/eg21/effffe",
  "effffebg12/bbbg10/bffbbfabfaffffffabffffffabfffffbfabbffffffefffffbfffbg19/afeafffffff",
  "fefffeffffeaffffbbfefefffbfefffafefffffffbfffffffbfffafffffffafebffaffebffffeg122/eafa",
  "feg12/efeffeffffffebfafeg15/efffffbg14/efefffffffffeafafefbg11/bfffffeebfffffafeefeag1",
  "4/efeg21/effffefffffffffbffefeffeffeg15/aafabefffefeffffffbaebfeaefabffffbg20/efffefff",
  "ffffaffefffffeeefffffffffeeg18/bafffffbffffffffefefffeeefffffffffbfefffefffffafaeg17/e",
  "g23/effffffffeg32/effeg14/effffffffefffffffffbfffbg14/effefffffffbg30/effbfffffffag11/",
  "bfffefbfffafffffffeg12/efffeafaabg12/efefffffffffafeffbfffeeffffeg14/efefffffffffbfefb",
  "ffffffffafag20/afeabffffffbffffbg53/bg17/bg11/bg36/eg26/eefffffefefffffefffeg13/efeeg2",
  "4/efefffffffefffeffefffffeffeffffffbg13/efffffffffbfffffffffefefffffffffafffffbfffefff",
  "ffefffabffbfbfffffabffbg14/bffffafffffffeffffbffffbg11/efefffffffffbbeffafffffeg17/bff",
  "ffffbaeffbeaefffbffffffefffebbfffbffffffaeefffabefffffefffefefaag12/efefeeffffffafeffa",
  "fffeeeg24/bfeffbg12/affafeg18/afebfbfffaeffffbfbg27/bg26/bfffffbffffbffffffbffbffbffff",
  "fbg28/bg370/bfffffffffefeg22/eeeffffefffffffffeffafffffbffffbg17/aeffffffffeffeg13/aef",
  "fag12/effffeffffffabg27/bbffffbffffffbg16/efbfffag12/bfeffffffffag142/efffffffbffbffff",
  "ffffeffeeg10/bffaffffffafffffeffffbffffffafaffbbffefffffffaafffffafafffffaeg21/efeg10/",
  "efefffefffffefeg14/eg10/eeg12/efefffefeg20/eefeeffeeg13/eg16/ag16/bfffffbffffffbfbffff",
  "ebffbfbffbbbafffbeg12/efffffaffbfffffafffbfffag14/effeg35/bfffffeffeg14/bfbfffefbfffaf",
  "ffffffbfffeffffffffeg129/bg16/effffffbbfffffffffefffffffffefffffbfffffffabafffffag10/b",
  "ffefffffffag11/ebafafbfffbfag20/efeg17/efffffeeffffefffffffffeffeg19/effffffffeeffffff",
  "fefffefeefffffefeg43/effeg14/efeffffeg17/efefffffeffffffffeeg16/"]

/-- Packed bitset 8 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask8 : Nat := sunMask% [
  "ffeffeg59/eg23/effffeg21/efeeg120/efffffffffbg19/bfebg23/bbfefffffffeg13/bfffffffbfffa",
  "fffffffbffbffeg131/eefbfeg27/bfeg21/bg14/eg36/efffffffbfeg18/eg38/bffefefffffeg33/bbfb",
  "ffeeg40/bg41/bg32/bg14/eg17/eg83/eg18/bg21/efffffffbg41/ag15/efffffeg42/eg11/afeffffff",
  "feg19/efefffffffffbfffbffffffffafbg20/eg69/bg17/bg48/eg26/eg34/eeg26/eg23/effffffbg23/",
  "bg37/efffffffffbfffffabg17/bffffefffffffeg21/eg11/bbfffffffffeg43/efffebg11/afffffefff",
  "ffffeg156/bg26/bfffffbg11/bffbffbfffffbg399/bg51/effeg10/bg44/aeg27/abg40/bg16/efffffe",
  "g174/bg29/affffffafffffeffffbg11/bfffefffffffbbfffffeg45/eg26/eg10/eg42/efffefffeg13/e",
  "g16/eg22/bffffffffbfffffbffbfbfffbfeffffeg12/eg18/bfffeg59/effeg20/efffffefffffffbg159",
  "/effffffbbg25/bfffffffebbg51/eg40/eg24/eg52/eg63/effffeg17/eg34/"]

/-- Packed bitset 9 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask9 : Nat := sunMask% [
  "fffefeg36/effefeg12/effffeg23/efffeg24/eeg18/eg21/eg37/bg24/bg16/efffffbfffbg19/bffag2",
  "3/bbfeg11/eg17/bg14/bg11/eg122/eefefeg27/efeg36/eg36/efffffffefeeffag14/eg23/eg14/bffe",
  "g32/efffffffffbfbffeefeg26/efffefffffffaffeffffffeeg30/eg16/efffeg11/bfffffefffffafeeg",
  "17/eg23/eg150/eg15/eg60/afffffffffeffffeg14/eg50/eg66/bg66/eg27/eg13/eg78/bg23/bffffff",
  "fffefeg29/efffffbfffffag18/bg34/eg22/eg30/eeg15/ebg17/eg11/efffeeg24/ag10/eg42/bg23/ef",
  "fffffffaeffffbg29/bg26/bg17/bffbffbfffffbg399/bg11/eg22/efeg17/eg55/ag58/bg28/eg29/eg1",
  "42/efffffffbg29/bg12/effffbg11/bg12/bfffffefeg43/efffffffffefeg25/eg45/efffeeg13/eg39/",
  "bg19/bffbg26/effffffffafffbfffeg59/eg23/eg13/bg142/bg16/effffffbbfffffffffeg15/bffffff",
  "fefffffffeg35/efefffffbg24/eg17/eg77/eg43/effeg14/eg32/eg26/"]

/-- Packed bitset 10 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask10 : Nat := sunMask% [
  "g45/efefffeg37/efffeffffffffeffffeeffeffffffeeg18/eg21/efffffeg31/bfffffag17/abg16/eff",
  "fffbfffbg19/affag12/effffeaffffbbg31/bg11/affbffeg251/effag14/eg23/eg14/bg44/bafbffeef",
  "eg26/efffeg49/eg16/efffeg11/bfefffefffffafeeg17/eg23/effffffffeg50/eg137/eafbag25/afff",
  "ffffffeffffeg26/bg38/eg12/bg53/bg29/bg36/eg27/eg13/efffeg51/efffeg11/effffffbg23/bg11/",
  "eg35/bfffffag18/bffffeg12/bg16/eg22/eg36/bg10/ebbg10/aeffffeg11/efffaeg24/affffefffffe",
  "g42/bffbg20/effffffffaeffffbg29/bg26/bg17/bfffffbfffffbg399/bg11/eg22/effffffeg68/afff",
  "eg12/effffeffffffabg28/bg11/bg16/efbg178/bg11/eg17/bg12/eg16/bbg17/eg32/eg12/effffffff",
  "fefeg25/eg15/efffeg23/efefffeeg13/eg16/eg16/bfffffbg13/ebffffbffbg20/eg14/afffbfffeg83",
  "/efbg11/bfffeg138/bg16/effffffbbg19/efffffbg15/ag35/efefffffbfeg40/efffffeeffffeg50/ef",
  "ffeg10/eg43/effeg47/eg26/"]

/-- Packed bitset 11 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask11 : Nat := sunMask% [
  "fffffeg41/eg41/effffeg23/eeg120/efffffffffbg19/bffbg18/bffffbbg31/bfffafffffffaffbffaf",
  "ffbg128/bfbg27/bfbg23/bg27/bfbfffbg11/bfffffffbfffffbffeffbg14/eg23/eg14/bg44/bafbffae",
  "fbfffffbg32/bg74/bg14/eg17/eg23/eg59/eg155/eg11/affffbffffeg31/bfffbffffffffafbg20/bff",
  "bbg83/bg48/eg41/eg47/efffffffeg15/effffffbg23/bg11/eg41/ebg17/bffffag161/affffafffffeg",
  "45/bg20/affbfffffbeg34/bg26/bg29/bg399/bg11/eg24/eg28/bg17/eeg25/bg28/bbg27/bbffffbfff",
  "fffbg18/bfffbg12/bg161/bg11/eg14/bffbg12/eg11/effffbbg10/bbfffffafbfffffbg24/eg12/eg11",
  "/eg25/eg15/eg29/eg121/bfffag53/bg29/efbfffefffffffbg142/bg16/effffffbbg25/bfffffffbfff",
  "ffffbg21/bg12/bbfbfffffffeg22/eg17/effffffeg55/efffffeffffffffeg43/eg42/eg16/eeg16/"]

/-- Packed bitset 12 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask12 : Nat := sunMask% [
  "fffefeffffffeffefeg12/eg14/efeeefeeeg18/effeefffffefeffffefffffeffffffeeffffeffefefffe",
  "eefffffbffffbffbffbbg40/bbg18/bfffbfbfffbbg12/bbfffffbffbfbfffbbefffeebfffbbfffefafffe",
  "eeffffffabfag15/bfeaafffbbbg12/abfeefefffafffffffbffffaffffffabfbffabfebeg18/eefeg14/e",
  "ffeffffffffeffefeeefefeg19/efeffeffffeg11/eg21/efefbfbfffffffffbfbg15/bfbg15/bfffffffb",
  "g33/bg11/bfffffffbfffffbffeffafffffffffbfbffeffeg15/efeffefffffeafefffffbg20/eeffffag1",
  "7/bafbffaefaffbffbg122/efffag13/effefffffffffbfaffffffffefffeffffebfffffbfffffbg13/eff",
  "fffbfffbfbg11/efffffbbfbbg127/eafbaffffffffbfbbfeffeffffffffaffafffffeeffffeeg25/bafee",
  "g31/bafabfbfffbffffbbg10/bg14/bg17/bfffbffffbbg19/bfffbfbfffbg16/bffbfffbfffffffeefffe",
  "fffffffefefeg15/effffffffeffffefefefeg18/eeffffeffffeg11/effffffeefffffffeffeffeffefff",
  "ffbfffffeg17/bg11/efffffabg28/afffffag18/bffffabg130/efffeefffffffffafag12/affffffffee",
  "effffffafffbaffffffbfffbbg16/aaaffffabffffag12/bffbfefffaaffffbfbbg26/bg26/bg17/bffffb",
  "bffffbfffffbg18/bffffbg370/bffbfabffffeeg22/efffbfeeffffffffbffbffffffffbfeefffffbffff",
  "fbg32/afefafffffffafafeeffefeffffffabfffffefefffffeffeefefffffffbbbfffbffffffbg16/efbf",
  "ffafffffffbfbffbafaffbffbfbg132/eefafffffeffffffffaffbfffffeffeffeffeafffffffbbfbbffbf",
  "fffffffefeffefffbfbfffffbbg10/bbfffffafbbfeffeg19/efffeeg10/efffffefefffefeg25/efefffe",
  "ffeeg11/eg21/efeg121/bffeag11/eg12/ebg10/effffeg11/bbbg10/bfffffbfffffbffffafffffeffff",
  "ffebg10/afffeg122/bfbffbffffbfafafafffefeffffffbbg16/bffefefffbfffffffbfffffffafefffef",
  "fffbffffabffffafffffffbfbffbafaffbffafaffffffbfffbbeefffeg15/bfffeffefefffeebfffbbffff",
  "bfffffbbffffffbfffffbeffaabfffbffffffaffffffaefbffbefbbeefffeg121/"]

/-- Packed bitset 13 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask13 : Nat := sunMask% [
  "fffffeg41/eg24/eg16/eg12/eeffffeffffeffffeeg120/efffefbfffbg19/affbg18/affffbbg31/bg11",
  "/affbffafffbg128/bg29/bg17/bg41/bg11/bg16/effbg14/eg18/effffeg14/bg44/bafbffaefbg128/e",
  "g17/eg23/eg59/eg137/eafbag13/eg11/ag77/bffbbfffffbfffffbg83/bg36/eg41/eg47/efffffffeg2",
  "2/bg23/bg11/effffffbg34/eg18/bffffabg160/ag10/eg42/effffag23/eg12/bg26/bg26/bg28/bg29/",
  "bg370/bg11/eg29/eg68/afffag12/eg11/abfffffeg21/bbffffbffffffbg16/efbfffafffffffbfbffba",
  "fbfffffbfbg150/ag11/eg15/bfbg29/bbg10/bbfffffafbbg29/eg24/eg25/eg45/eg121/bfffag53/bg2",
  "9/afffffefffffffbg142/bg16/effffffbbg25/bfffffffbg29/bg12/bbfbfffffffag47/eg55/efffffe",
  "fffeffffeg121/"]

/-- Packed bitset 14 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask14 : Nat := sunMask% [
  "g45/efefffeg20/eg16/efffffeffffffeeffffeffefefffeeeg58/bbg18/bfffffbg17/bbfffffbffbfff",
  "ffffefffefbfffbg11/efffffffabfag17/eaffffbbg31/bg11/abfbffabffbg37/effeg61/eg21/efeg12",
  "0/effag14/eg18/efeffeg14/bg26/ag17/bafbffaefafffffbg122/eg17/eg12/bfaffffffffeffffffff",
  "eg32/bfffffbg11/eg137/eefbag25/affbffffffeg31/bg35/bafbg66/bg66/eg27/eg13/efffeg51/eff",
  "fffffefffffeffffffffbg23/bg11/eg35/bfffffag18/bffffabg130/efffeeg24/affffffffeeeg10/be",
  "g30/affffeg18/bffbfefffaeffffbfbbg26/bg26/bg17/bfffffbg34/bg370/bg11/eg22/effffffeg68/",
  "afffag12/effffeffffffabfffffeg21/bbffffbffffffbg16/efbfffafffffffbffffbafffffffffbg150",
  "/bg11/eg15/bfbg12/eg10/bfffffbbg17/bffbg29/eg10/efffffefffffefeg25/eg21/eg21/efeg121/b",
  "fffag53/bg29/efffffefffffffbg142/bg16/effffffbbg19/efffffbfffffffbfffffffag21/ag12/baf",
  "afffffbfag37/effefffffeeg55/eg14/eg121/"]

/-- Packed bitset 15 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask15 : Nat := sunMask% [
  "g12/effffeg12/eg16/eeeffeg19/eg29/eeffffeffffeffffeeg13/bffbg41/bg53/bg13/bfffbbfffffb",
  "ffffeeffffffaffbg15/bffafffffbg14/bg16/bffffbffffffabffffafffbg19/eeg16/eg11/effffeg71",
  "/eg378/eg14/bffffffffefffeg11/bfffffbg23/bg13/efffffbffbbg140/bffbg13/effbg12/eg26/ag3",
  "7/bg116/bg60/eg53/eg22/bfffffeg17/bg11/efffffebg53/bffffag148/ag12/ag17/afffbg36/bbfff",
  "fbg17/eg12/bg26/bg26/bg22/bfffffbfffffbg23/bg370/bffbffbfffffeg26/bffeg11/bg23/bg44/bf",
  "fffeg11/ag17/eefffffffffbbffffbffffffbg22/bfffffffbffffbg10/bg132/eeg16/bg11/eg15/bfbf",
  "ffbg47/bg24/effffeg18/efffffeg25/eg45/eg162/effffeg11/bbg28/bg28/eg127/bffffffafffefff",
  "ffeffffffbg17/bg24/eg29/bffffbffbfffffffeg12/eefffeg24/efffeeg54/eeg14/eg121/"]

/-- Packed bitset 16 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask16 : Nat := sunMask% [
  "g30/eg16/eeeffeg49/eeffffefffffffffeeg130/bg11/efffffffaffbg18/afffffbg31/bffffbffffff",
  "affbffafffbeg19/eg33/efeg69/eg378/eg23/eg59/eg150/bffffeg11/affbg77/bg60/bg59/bg56/eg2",
  "3/eg29/eg22/bg23/bg11/efffffebg53/bffffag161/ag10/effffffafffbfffffffbfffbbg23/bg23/eg",
  "12/bg26/bg26/bg28/bfffffbg18/bffffbg493/bffffeg11/ag17/eefffffffffbg12/bg22/bfffffffbf",
  "fffbffbffbffffbg133/eg16/ag11/eg15/bfbbffbg37/bbffffffffbg29/eg24/eg25/eg45/eg150/eg11",
  "/effffeg11/bbbg10/bg16/bg24/ag138/bfffffffffeg79/bfbfffffbfffffffeg33/bg12/eeffffbffff",
  "fbfffffbbg22/bg14/efbffffffbfffffeg121/"]

/-- Packed bitset 17 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask17 : Nat := sunMask% [
  "effffeg16/eeg18/eefffeeeffeeg13/efffeefffefffffffeefffeffffefffffffeeg14/eeg120/efffee",
  "fffbbg11/eg10/bfffffffeeffffeffffaefffbbg11/eg19/bfffaaffffffaffbffbfffbeg19/eg29/efff",
  "efeg35/efffffffffeg23/efbg11/bffffeg30/ag22/eg11/eafffffbg11/bg10/efffffeffbfafffbfffb",
  "ffbfefffeeg13/efffeeffffeefffeefffbffffffbbfeffeeg12/eaffbfffffeeffffffbafbffeefffeg12",
  "6/effffeg12/eg23/effffeag36/bfffebffffeffffffeg10/eg127/bfbbg13/eg24/effffeeffefffffff",
  "bbg14/effffffffag22/aefbbfbffffffffbbg47/bffffbg30/bg31/eefffeg36/eefffefefffeg13/efff",
  "feg22/effffffeeg10/eg11/bg35/effffffbg58/ag147/bfefffeeg17/effffffafffbeffffffbfffbbff",
  "ffeg13/efffbag12/affbfffffffeg12/bffbg23/bg26/bbg23/bfffbfbfffbfffffffbfbffffffffbffff",
  "bg22/eg19/eg27/eg31/efffffeg372/bfffafffffffbffffeg18/efffffefffeeefffeffffffbffffffef",
  "ffebg18/bfffafffffffbfbffaafbffbffffbg133/eg28/eeg14/bfbbffbffeg16/eaffbg13/bbffffaafb",
  "bfeg27/eg14/efffffefffeffffeg14/effeeg46/eeeg12/bffbg25/effffeffffbffffffffbffbbffffee",
  "fbffeffffffffbffbag12/ebg14/eaebfffag12/eg30/bfffffffffbfbfffffffffeg17/afbfffaffffffe",
  "bg10/eg131/bffbfffbg34/bffffefffbfffffffbg24/bffffbffffffbbfbffbbfbffbffffafffffffffbb",
  "g11/eefffffffffbfffffffffefffefaffaefffffffbffbbfffffffbg11/bffbg14/bfbffffffbeffffeeg",
  "120/"]

/-- Packed bitset 18 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask18 : Nat := sunMask% [
  "g244/effffbg23/bg18/affffbbg11/eg23/bg17/bg128/bg47/ag22/eg41/eg245/eg112/eg175/effeff",
  "fffffbg48/efbbfbg125/eeg47/eg17/eg27/eg30/bg101/eg257/bg53/bg53/bg75/eg37/eg671/bfffff",
  "feg43/bffeg42/eg29/effeg47/efeg51/bg12/bffffeefbg44/effbg47/bfffffffffbg35/bg192/bffff",
  "ffffbg37/bg13/bfbffbffffeg33/bg18/ag11/bbg174/"]

/-- Packed bitset 19 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask19 : Nat := sunMask% [
  "fffffeg42/eg22/eefffeg12/effffefffffffeg16/eg124/eefffbbg22/bg18/affffbbg11/eg23/aefff",
  "fffaffbffbfffbeg127/bg47/bg35/bfffffbg11/bg16/effbg14/eg18/eg10/effffffffbg44/bafbffeg",
  "131/eg17/eg29/eg53/eg138/bfbg81/ag22/affbbfbg62/bg62/eg48/eg17/eg27/effffffeeg10/eg11/",
  "bg42/bg58/ag257/bg53/bg28/bg24/bffffbg481/bfffbg54/bg11/bg18/bfffbfffffffbfbffbbfbffbf",
  "fffbg178/bfbffffffeg34/bbfffffafbbfeg27/eg96/eg121/bfffeg43/bfffffffffbg11/eg17/afbfff",
  "efffffffbg142/bffbg38/bffffffffbfffffffbg29/bg12/bbfbffbffffag10/bg22/bg18/ag12/bg39/b",
  "fffffffeffffeg121/"]

/-- Packed bitset 20 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask20 : Nat := sunMask% [
  "g244/eefffbg23/bffffffffeffffeffffafffffbg11/eg19/bffffbffffffaffbffffffbg20/eg29/efff",
  "efeg69/efbg11/bg35/ag22/eg18/bg11/bg497/bfbbg38/efffffeffeg23/eg32/efbbfbffffffffbbg47",
  "/bg68/eg41/efffffeg17/eg58/bg42/bg58/eg172/effffffbfffbfffffffbfffbbffffeg42/eg12/bg53",
  "/bg34/bg18/bffffbg481/bfffag37/efffefeg17/eg27/bfffffffbfffffafbfffffffbg133/eg28/eeg1",
  "6/bbfffffeg34/bbg59/efffeg19/effeg47/eg121/ebfffag43/bfffffffffbfbg52/eg138/bg89/bfbff",
  "fbfbfffffffefffffffffbg23/bg13/efeffag11/bbg39/bffffffbefffffeg120/"]

/-- Packed bitset 21 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask21 : Nat := sunMask% [
  "g245/efffbg23/bffffffffeg52/bg37/eg29/efffffeg69/efbg11/bg35/ag22/eg18/bg273/eg235/bfb",
  "g39/efffffeffeffffffffbg47/efbbfbffffffffbg48/bg67/eg41/eg83/bg42/bg58/eg172/eg22/bbff",
  "ffeg55/bg54/bg29/bg22/bg47/eg27/eg37/eg372/bfffeg43/eg17/eg41/afbg141/eg28/eeg17/bffff",
  "feg40/eg78/effeg47/efeg41/efffffffffbg12/bffffeg47/efeg48/bfffffffffbfbg29/bg161/bg81/",
  "bg13/bfbfffffffag33/bg18/ag11/bbg53/eg120/"]

/-- Packed bitset 22 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask22 : Nat := sunMask% [
  "f7f77767ff7766f767eeffef7fff776eff6766f76766f7676effe7fff76766f777ffffff77fff766f767ef",
  "ffefe7f7f766f76766ffe767f767f6f767ffffff66ff7662ff2ae6fff633ff3f6efff62fff6623ffaa6eff",
  "767fff3226ff22ffffff33fff323ff62effffea3fff32fff2222ffa7b3ff33ffffff6ef66e2aff32fff222",
  "fefeee2aff2a2afa622ff2663af2622af2223ff2226efe66fffffffbfff32bf262affaaaaff2f32af2f2aa",
  "ffae2aff2bfef6663ff7223fff3362f62277f77f66ffa22afea6aaffee22f6222af622bffffa2ef6f2ffff",
  "ffbbfffb66f7f6bffeaaa3f6f326f62322ffa6aafeaaf2f6e262f2f277ffffe2f2f2ffffff62fff2effaf2",
  "62f2f6ffffff6afafa7ff2f266f2ffffffff73fff3f6f6f6effefae3f3f362f2f662fff762faf6fffaf22a",
  "f2b36fff776af2236ef76f2aff23ffffff3af267faf2fb2ef2af3ff2233ef323ffffff3bfff36ef767affa",
  "abfff7f73bf3333affaf2af22bfbf373ffffffefff3266fa2666ff666fff6fffffff62fae662fa326efaf6",
  "fffaaa66ff22ffffff73fff362fa62fffaaae3fafb62fa22e2ffa6f2fa26f2faf2affaafbaffffeafeefee",
  "feefaaffaffafaafffffffabfaafaafaafbfffafaefaafffffffbbffffeefeffbffbbfabfbffaafaafaaff",
  "efaafaaffafbef3ff3b3faffb2faf2a27ff7f72affa6fafaa32af2e62af6e36af2b2ffffff2ef2a2ffffff",
  "3bfff32af6e2effeeeabf3f32af2a22affa62af2a2faf2e222fa2222fff2f3fb33ffffff3bff332afa222f",
  "fa6622faa2fafa227ffe6666ff66ffffff33fffff2ff6afffffff3faff22fa23ffffff32fa26f2ff6233ff",
  "3733ff3373ff37ffffff77ff7f3bff37ffffffbbfffb3bff3f3fff3337ff33ffffff33fff33bff73bfffbb",
  "b3fff333ff3333ffb73bff73f3ffff63f32262ffff62f623ffffff6fffa36afa2f72f26762f2227ef6677f",
  "f22266f322ffffff73fff3ffffffefffaae3f3ff62f22262ffae6ff222f2f26262f22f32ff3f72f2fff7f7",
  "7f66ff6f3ffa2f22f26f22ff3f2af2ff7ff66ffef22fffffffb3ffff22f2ffaffaafabfaff22f32ffaffaf",
  "22f22ff6f26f2af2262aff36fefa3a6ef6662aff222afa322af2762af22a3bf3333ff3f3g12/3bfff32ff6",
  "6afffefeabfff33ff3332affa62af22ffaf66222f2a263ff7272fa22ffffff22ff222afa2222f266bbfbbb",
  "2af2227ff6666ff6e6ffffff33fff366f666affafaabfafbf2f22226ffa622f2f2f2f26237f3333fff337f",
  "f3b3ffffff37ff33fffb3f37f3773ffb333fff733ff33737f333ffffff37fff7bffbfbbffbbbbffbfb37f3",
  "73b7ffb737f373f7ff73fffeeeeefffeeefeeeeefeeeg13/efeeeeeffeeeefeeeffffeefffeeeg12/eefee",
  "eefffeeeffeffffffffeeffeeeefeeefefeeef2f3f6f2ff37f2f336fff776f6ff76fbfb36fff776f2ff36f",
  "afbb6fff336g13/3fff7g11/ef3f3f7f2f337f2ffb6fafbbef2fb7623ffff67fffff3ffff67ffff2bffff3",
  "bffff63ffff23ffff2bffff3fffff27g11/3ffff23ffffafffffe3ffff3bffff23ffff27g10/62f32362ff",
  "3363f22366f66762ff23ffffff62f267eafaab6af323ffffff66f223fffffffbfffb73f373g12/62f22b66",
  "ffe7fffffffafafbf2ff22fffffffaffaa66ff766fff662aff26a2ffe62affa26aff623fff2226ff62ffff",
  "ff37fff3e6ff66bfffaaf3fff322ff2222ffb632ff26f6ff622ff326f6ff32eefeee66f6e6ffffff2eff32",
  "2ef266ffffff2ef22afff2f32ff222fffffff7fff326f2e2affaaaf7f2f326f626a6ffa6fffffff7f773af",
  "fa22eefffee2fa22eefe6ee2ff2fbbfb33a2fa66a2fa22fffffffffb22b6fa22ffffffb7fff3a2fa62affa",
  "faa3faffaffa22f2ffa6e2fa22f6faef33f3fb32fffaf6f36a66f66e22ffaaaafaaa22f67e2af22a6af2aa",
  "ffffff2ff32effffff73fffb22f26affffffa3f6fb22f22a2fffae66f66ef2f2fa33f222a3ff32f7fa2267",
  "f66f23ff2ffffe66abfaeeabfffb3bf3333ff622affaabffffffbbfffb23f272ffffaaa3f2fb23ff2263ff",
  "a623f26ff3f2f2f2f262ffffff62fa26ffffff6afff23ffb332ef36f22ffa2ffffff3ff3f326f222ffffff",
  "37fff333ff73bffaaaa3f2f722f22222ffa62ef2f2f2f2e233fb3323ff32eafaab66fe6662ffa22afa2226",
  "fa6633fb336afa26ffffff6ffff2ffffff33fff366fe66fffaafe7fef722fb2222ffa7fffa22f3fbf332ff",
  "6222ff7262f262e6f66f22ff623aff622ffa66ffffffaaf26ffff27626fa62ffffff33fff367f66fffffff",
  "a7f2f322f26f2afff62af2f2f2f272ffffffeefffe66f66666f66766ff666ffeef66f66eefffeefef666g1",
  "8/77fff7fefeeefffeeee7f6f766f66e66ffe7f7f777f6f6662aff2bffffffe2f22a7ff66e33fffb6afa3a",
  "22f26ee6f66effffffbff22f2ef22affffff3bfffb2af26aaffaaaa3f2ff2afa3af3ffaefffffff3f37b"]

/-- Packed bitset 23 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask23 : Nat := sunMask% [
  "f7f77766ff7766f767eeffef77ff776eff6766f76766f7676ef767fff76766f777ffffff77fff766f767ef",
  "ffefe7f7f766f76766ffe766f767f6f767ffffff66ff7662ff2266fff633ff3f6efff62fff6622ff226eff",
  "763fff3226ff22ffffff33fff322ff62effffea3fff32fff2222ffa733ff33ffffff6ef6662aff32fff222",
  "fefeee2aff222afa222ff2662af2222af2223ff2226ef666fffffffbfff32af262affaaaaff2f32af2f2aa",
  "ffae2aff23fef6662ff6223fff3362f62277f77f22ff222afe22aafeee22f6222af622bffffa26f6f2ffff",
  "ffbbfffb66f6f6affeaaa3f6f322f62322ffa6aafeaaf2f66262f2f277ffff62f2f2ffffff62fff26ffaf2",
  "62f2f6ffffff6af2f27ff2f266f2ffffffff73fff3f6f6f6effafae3f2f362f2f262fff762f2f2fff2f22a",
  "f2336eff776af2236ef6672aff23ffffff2af267faf2f32af22f3ff2232ef223ffffff3bfff36ef667affa",
  "abeff6f73bf3332affa72af223fbf373ffffff6fff3262fa2266fe666fff6fffffff62fa6662fa326afaf2",
  "fffaaa66ff22ffffff73fff362fa62fffaaae3faf362fa2262ffa6f2fa22f2faf2affaafaaffbfeafaafee",
  "feefaaffaffafaafffffffaafaafaafaafbfffafaefaafffffffbbffffeefeffbffbbfabfaffaafaafaaff",
  "afaafaaffafbef3ff3b3faffb2faf2a27ff7f72affa2fafaa32af2e62af2a32af2b2ffffff2ef2a2ffffff",
  "3bfff32af2e2effeeeabf2f32af2a22affa62af2a2faf2e222fa2222fff2f3fb33ffffff33ff332afa222f",
  "fa6622fa22fafa227ffe6666fe66ffffff33fffff2ff62fffffff3faff22fa23ffffff22fa22f2ff6233ff",
  "3333ff3373ff33ffffff77ff7f3bff33ffffffbbffbb3bff3f3fff3337ff33ffffff33fff333ff73bfffbb",
  "b3fff333ff3333ffb733ff33f3ffff62f22262ffff62f223ffffff6fff236afa2f62f26762f2226ef6677f",
  "f22266f222ffffff73fff3ffffffefffaae3f3ff62f22262ffa66ff222f2f26222f22f22ff3f62f2fff7f7",
  "7f66ff6f2ffa2f22f26f22ff3f2af2ff7ff66ff6f22fffffff33ffff22f2ffaffaafabfaff22f32ff2ffaf",
  "22f22ff2f26f2af2222aff32faf2326ef6662aff222afa322af2762af2223bf3333ff3f3g12/3bfff32ff2",
  "62effefeabfff33bf3332affa62af22ffaf26222f22222ff3262f222ffffff22ff222afa2222f266bbfbbb",
  "2af2227ff6666ff666ffffff33fff366f666affafaabfafbf2f22222ffa622f2f2f2f26237f33337ff3377",
  "f333ffffff37ff33fffb3f37f37737f3333fff333ff33337f333ffffff37fff3bffbfbbffbbbbffbfb37f3",
  "3337ffb737f333f7ff73fffeeeeefffeeefeeeeefeeeg12/eefeeeeefeeeeefeeefffeeefffeeeg12/eefe",
  "eeeffeeeeffeffffffffeeffeeeefeeefefeeef2f3f6f2ff37f2f336fff776f6ff76fafb36fff776f2ff36",
  "faf336fff336g13/3fff7g11/ef3f3f7f2f337f2ffb6fafbbef2f37623ffff67fffff3ffff67ffff23ffff",
  "3bffff23ffff23ffff2bffff3fffff27g11/3ffff23ffffafffffa3ffff33ffff23ffff23g10/62f22362f",
  "f3362f22366f66762ff23ffffff62f267eafaab6af223ffffff66f223fffffffbfffb73f373g12/62f2236",
  "6ffe7fffffffafafbf2ff22ffffffeaffaa66ff766fff662aff2222ff6622ff222aff223fff2226ff22fff",
  "fff33fff366ff66afffaaf3fff322ff2222ffb622ff22f2ff622ff222f6ff32eefeee66f666ffffff2eff3",
  "226f266ffffff2ef222fff2f32ff222fffffff7fff326f262affaaaf7f2f326f22226ffa6fffffff7f373a",
  "ffa22eefffee2fa22e6fe66a2ff2fbbfb33a2fa66a2fa22fffffffffa22a6fa22ffffffb3fff3a2fa62aff",
  "afaa3faffaffa22f2ffa6a2fa22f2fa6f33f3fb22fffaf2f22a66f66e22ff2aaafaaa22f27e22f22a2af22",
  "affffff2ff22affffff33fffb22f26affffffa3f2fb22f22a2fffae66f66ef2f2fa23f22223ff32f3f2226",
  "7f66f23ff2ffffe66abfaeeabfffb3bf3333ff222affaabffffffbbfffb23f272ffffaaa3f2f323ff2223f",
  "fa623f22ff3f2f2f2f222ffffff62f222ffffff22fff23ffb3322f26f22ff22ffffff3ff3f326f222fffff",
  "f33fff333ff73affaaaa3f2f322f22222ffa622f2f2f2f26233fb3322ff32eafaab66fe6622ff222afa222",
  "2fa6633fb332afa22ffffff2ffff2ffffff33fff366fe66fffaafe7fef722fb2222ffa7fffa22f3fbf322f",
  "f6222ff7262f26266f66f22ff622aff622ff266ffffff2af26ffff27226f262ffffff33fff366f66ffffff",
  "fa3f2f322f26f22fff622f2f2f2f272ffffffeefffe66f66666f66766ff666efe6f66f666eeffeefef666g",
  "18/77fff7eefeeefffeeee7f6f766f66666ffe7f7f777f6f66622ff2bffffff62f22a6ff66e33fffb2afa3",
  "a22f26e66f66effffff3ff22f26f22affffff33fffb22f26aaffaaaa3f2ff22f23af2ffaefffffff3f37b"]

/-- Packed bitset 24 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask24 : Nat := sunMask% [
  "g30/eg11/efffeg41/eg19/efffefffffeg19/eg27/eg25/bbffffbg24/bg16/eefeefbfffbffffffffeff",
  "efffffffeffeg12/effffeaffffbbg14/bg16/bg33/eg28/efeg57/eg14/eefefffffeffeefefeg27/efeg",
  "17/eg30/effffeg18/eefefffffefffefabg13/eeg25/efffffebffffbfffffbg20/affbbg14/bffffeefe",
  "g26/efffeeg23/efffefeg19/bg13/beefffefffffffffbfffefffeeffffafeefffffbg11/eeffeg19/eff",
  "eeffffeffffffffbffbg27/bg11/bg20/bfffffbg41/beg19/bg15/eg28/efeafaag28/eg11/eeg64/eeff",
  "fffefffffbg53/bg29/bg36/eg27/eg11/efefffeg55/efffefffffeffffffffbg26/effffffffefffffff",
  "feg20/bbffffbfffffafffafbffeg23/eefeag16/eefffeg48/bbg15/ebbg11/bfffeeg10/eeffbaeg24/e",
  "ffffeg16/aeg30/affffebffag14/effffffffaeffffbg56/bg17/bfffffbfffffbffbg147/efffeg29/eg",
  "71/efeg11/bg71/bffffbfffffbg45/bffffffffeffeg22/eefffffeg10/bg57/bffbg13/eefffeg22/eff",
  "fffefffffbfbg27/eefbg17/effefffffeeefffaeg24/effffeg15/eaeffffffbg17/bfffffaffffffffeg",
  "13/eg12/eg18/effeg19/effeeg16/bg14/bfffffaffbffbbfafffffffffbfffffefeeffffbg37/effffff",
  "fffefeg45/eg13/efffffffffefefffeefffffbfffffffeg33/bfffffbg19/bffbffffffaeg18/efffffff",
  "fafffafffeg40/eg41/aefbg11/bg22/bg23/eg41/bbg29/bg22/bg11/eeg15/eg21/bfffffbffffffffbb",
  "g33/eeffefffffbfeg19/effeg23/eefffeeeg35/efffeg26/eg41/effeg47/eg26/"]

/-- Packed bitset 25 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask25 : Nat := sunMask% [
  "g198/bg24/bg73/bg32/bg326/bg26/bffbbg14/bg103/bg15/bg13/bg62/bffbg300/bg83/bg157/bg71/",
  "bfffffbfffbg121/bbg32/bg79/bfffffbffbg23/bg62/bg17/bfffffbfffffbffbg396/bg52/bg57/bffb",
  "g55/bg30/bg211/bg14/bg11/bbfbfffffffffbg13/bg132/bg67/bffbffffffbg28/bg248/bg50/bfffff",
  "bg53/bg242/"]

/-- Packed bitset 26 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask26 : Nat := sunMask% [
  "g198/bg98/bg32/bg326/bg29/bg158/bg357/bg313/bfffffbg125/bg113/bfffffbffbg23/bg440/bfff",
  "ffbg45/bg169/bg119/bg17/bfffffbg119/bffbffbffbg392/bg119/bg50/bg59/bg242/"]

/-- Packed bitset 27 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask27 : Nat := sunMask% [
  "g198/bg47/bfffbg41/bffffbg32/bg326/bg26/bffbg119/bg29/bffffffffbg237/bg119/bg241/bg65/",
  "bfffffbfffffbg107/bg17/bg33/bg47/bg31/bfffffbffbg23/bg62/bg17/bfffffbffffffffbg396/bg1",
  "13/bg53/bfbg269/bffbg23/bg488/bg50/bg59/bg242/"]

/-- Packed bitset 28 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask28 : Nat := sunMask% [
  "g136/bg73/bfffffbfffbg34/bbg61/bffbffffffffbffbfffffbg264/bg11/bg37/bffbg29/bbfffffffb",
  "ffbbg145/bg53/bffbg35/bbg16/bffffffbfffffbg205/bg27/bfffffbg244/bg47/bg14/bfffffbffbg2",
  "9/bg98/bffbg104/bffffffffbffffffbg16/bg416/bg23/bfffffbg39/bfffffbffffbbg46/bg17/bg17/",
  "bbg79/bg23/bg11/bg27/bfffffbg46/bffbffbg17/bffbg11/bfffbg34/bg47/bg14/bfffffbffbffbffb",
  "ffbffbbg143/bfffffbg43/bg38/bffbfffbg16/bg56/bfffffbg17/bg11/bfffffbfffbg145/bffffffff",
  "bg41/bffbffbg53/bg242/"]

/-- Packed bitset 29 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask29 : Nat := sunMask% [
  "g318/bg285/bg82/bbg157/bg110/bg252/bg307/bfffffbffbg686/bg23/bfffffbg39/bg199/bg119/bg",
  "50/bg71/bfffffbg200/bg62/bg56/bg35/bg155/bg353/"]

/-- Packed bitset 30 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask30 : Nat := sunMask% [
  "g136/bg118/bbg61/bffbffffffffbffbg323/bg29/bg158/bg671/bfffffbg713/bfffffbg45/bffffbbg",
  "163/bg23/bg39/bfffffbg49/bg23/bg50/bg71/bfffffbg326/bg29/bg155/bg353/"]

/-- Packed bitset 31 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask31 : Nat := sunMask% [
  "ffffff7ffff77ff7g15/effeffeffef7ff7eg11/ef7eg17/effeg12/77ef7f77effff7ff7f7fff7f7g16/a",
  "g19/bfffefffffeffefffeg10/efffffffbffff7bfffeeffffffbfffffffffe6g11/7g12/3afff6ffffaff",
  "efffeg16/efffffff3bfff7ffffff7effeffffffffbfff7bbffefffffffbffff7fefff6ffffff7g10/7g12",
  "/7ff7bg17/efbbffefffffff3bfff7ffffff3g22/ebfffbfffffff7ffee7bfffa6fffffffff6g137/2g33/",
  "eg11/eg10/bbg13/bg11/7ffbffffffef6g18/b77fffbg25/7fffff7ffff7g19/bg14/bg14/bfff7fffff7",
  "fbg10/bafffffffeeffeg26/effeffefbffffffeffag14/efeffffffffbbfffffefeeffeffeffffffffafb",
  "eg127/7effffffffbg14/effffbfffff7ffffffag10/7eg10/7ffffffag11/bffff7g11/7efffffeg64/7g",
  "12/bg17/bfff77ffff7g11/7g13/afffffffeag14/efefffafeeffffffffeg11/effaffffffffbg17/bfff",
  "ffffffefaffaffffefefefeeffffffffbfffffff2g20/bbfbffffffffbbg28/bffaffbffbg29/2ffffffff",
  "bbfffffffag20/bbfbffffffef7bfff7g18/3bfff7fffeeg13/7ff7f73affe77ef6fffafff7fffffffbfff",
  "eg19/efeffbffefffffffffefffefffeg14/bbfffffffefebffffffbfbfffefffebfffbefefffefbfafeg1",
  "36/eg32/effeeg49/efffffffffeg163/bg10/bbffffbg18/bffffbbffffbffffffbg35/affb77ffaaffef",
  "fe7g13/afeefffffff7ffff7ffffff7g12/bfffffbfbg14/7ef6ef7efff7fffffffafag21/eg16/bfffff7",
  "fffeffbffe7bfffef3effeg14/effefbg11/7effe63ffff6fefffffeffe6g11/6g11/7fffffffeffffbfff",
  "efffffff3effeeffffff3fffeg19/bg10/77efee6feffeg12/7g15/aaffeg16/bffeefffffeg10/bfffeff",
  "ag14/efaeebffbffbffbfffffeeefefffeg138/bbfffffffaefffffeg13/bbfaffffffffbbffffbfffefbf",
  "ffeg13/bbfbffffffffbffbffffffeffbffeffffffffbf2g38/bfffef7g11/bfffff3effafffffff7g15/b",
  "fbfffff7effef3effaf7effffffffefffffff7ffff6fffag15/efefffffeffffffff7efff6g18/7ffff7g1",
  "9/efff67efff7fffef6g12/bbffff7ffffffeg11/effffbfffeffffffffaffeg11/efffffff3bfff7ffffe",
  "fffffffbffff77effef3efff6fffffffafff7g12/7ff6effffff7fffffffffeeffefeefffffeffffff7g18",
  "/7ffff7fefefeg12/7ef6ee7effeffff7g23/2ffffffeffffffffefeffbffbfffff7efffffffbffeef3fff",
  "bfffffff3bffffbafaefbffbbfbbfbff7g23/"]

/-- Packed bitset 32 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask32 : Nat := sunMask% [
  "g136/bg119/bg61/bg11/bg284/bg71/bg120/bg37/bg110/bg497/bg62/bffbffbffbg29/bg206/bfffff",
  "fffbg23/bg440/bfffffbg45/bffffbbg64/bg98/bg119/bg23/bg50/bg41/bg26/bffbffbffbg326/bg27",
  "/bg157/bg353/"]

/-- Packed bitset 33 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask33 : Nat := sunMask% [
  "g11/7g83/7g15/7g121/7g12/bg71/bg368/bg23/7g121/7g12/bg57/bg52/bg560/bfffffbffbg140/7ff",
  "7g542/bg23/bfffffbg286/7g11/7g36/bg23/bg10/7g88/bg19/bffbffbffbg263/bg44/7g11/bfffffbf",
  "ffbg25/bg17/7g137/bg83/bffff7g11/7g35/7g216/"]

/-- Packed bitset 34 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask34 : Nat := sunMask% [
  "g11/7g83/7fffff7g11/7g107/7g11/7g17/7g83/7fffff7g101/effffbg17/befffffffffeg209/bg11/7",
  "g11/6g19/7g95/7fffff7g70/bg16/eg35/bg337/7g17/7g39/eg77/efeg225/7f7fffffffff7g19/eg21/",
  "eg47/efeg17/efffffeg245/eg285/eg41/bg17/7g17/ag109/6g11/eg11/6g83/7g88/bg16/afefffbfff",
  "ffbfffffefeg255/eg66/bg23/bg246/7g264/"]

/-- Packed bitset 35 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask35 : Nat := sunMask% [
  "g79/eg17/efffffeg142/bbg15/eg54/bg11/bffffffefffeg55/bg22/bg22/ebfffbg10/eg17/eg209/bg",
  "14/bffffffefeg134/bbg46/bfffffffffbg14/efeffffffffbbfffffefefffeg11/afbg153/eg77/effff",
  "feg131/bg23/efefffbg53/bg11/afffffffefeg13/bg29/bfbg38/bffaffbffbg29/affffffffbbg94/bb",
  "g11/bg11/bg25/eg47/efebffffffbfbfffffffeg13/bfag489/bffbg26/afeg41/bg117/eg29/efffffef",
  "ffeg31/eg28/bg23/bg12/efffefeg80/bg14/efffeg17/eg312/bfffffbfffbg23/bg13/bg50/eg67/eff",
  "fffffffefeg12/bbg23/eg58/bg12/eg11/ag244/"]

/-- Packed bitset 36 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask36 : Nat := sunMask% [
  "g12/eeg16/eeffeffffffffeffffeeffeg25/eeffeg19/eeffffefffeffeffeg13/ebffbaeffffeg12/eff",
  "feeffffeeefffffffffbbg12/bbfffbabffeefffffffbfffbffffffabffffffffbbg12/bbffbbfffebafff",
  "eeeffffffeeffeg14/affaafffbfbg13/bffffabfaefffffffbffafbffffffaaffffaeffag19/eefefeg13",
  "/efeefeeffeeeefeeeg30/eefffefffffffffeg21/efeeg134/bfbffeg18/efafffefeffaefffffffbffbg",
  "12/bffffeefffffffbg14/baffffaefafffbfbg14/eeg22/eeffeeffffffeefffeg19/bg28/eafffffffff",
  "efafffeffffffbbffffeffeffeffefffffffffafaafffffffeffeeffeffffffffbfffffbg13/eefeffbfff",
  "bfbbg10/eeg11/bfbg135/bfbbg16/bbfefffeeeeffeeg24/bbg34/befbfefeffeeg72/bg35/bg24/efeg1",
  "5/efefffefefffefffefeg53/efffffffefefefeffffffffbbfffffffeg14/bfffffebffffefffffabg22/",
  "bbffffaffeffbg18/bg13/effffffffbbfffffefffaeffffeg12/eefffffefffffbfffbfffffbg12/bbfff",
  "beffffeffffffbbfffbffffffaaffffaffffffafffag11/bfffffag12/afffffeffafeffffffafffbag23/",
  "bfffefebffbfbbffafbg12/affafafffaffffffffbg26/bfffffbg17/bffbffffbffffffbfffffbffffbbf",
  "fffbfffbfbffffffbfffffbffbfffffffbg253/bg23/bg10/bbg23/bffffbbffffbg17/bbffffbg18/bffb",
  "bebfabfeffeeg19/eefeffeaffbbg10/bbfffffffbfffbfbfbfbg18/eeg29/affbaeffffeffffffaaffafe",
  "fffeffeffeeefffefffffbbbffffbffffffbffffbg10/bbfbfffbffffffbbffffbefffffefffag10/bbeef",
  "efeg12/aeffbffffbeeffffffaeffaafffbfbbfffbbg12/aefaeabffbfbfffafbffffffaeg15/bg12/eeff",
  "fefffffeffffffbfffffeefffeeefffeg10/bfbfffbg13/eefffebfffffbg21/bg13/bbfffffefffaefffe",
  "fffffffbafaffeffefeeefefefbffbbg10/bffffffffbfffbaafeeafffffffbfefbffffffag12/afafag15",
  "/efffffeeg10/eefeffeeg37/eg14/effffffffeg14/eg14/eefebeg15/bffeefbefeefffefffffffffbfb",
  "bfffbbg12/bffffbbffbbbfffeffffffffeeg13/aefffffffbbfffbfafffbfffffefffffffefffffefffef",
  "ffffffafffeg18/bbfffbg24/bag22/bbfffbfafafafffeefffffffbaffffeffaeeffffffeaffeffffbfff",
  "ffffbffffffbbfffbeffeeg12/bffffffbfffffaefafafafbfag12/eefefeg15/eeffefeeeefffeeg31/ef",
  "efeg18/eeg11/efeeg121/"]

/-- Packed bitset 37 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask37 : Nat := sunMask% [
  "g12/eg89/eeffffefffffffffeg14/bffbg41/bg13/bbffffbg23/bbg22/bfffbffffebfffffefffffffeg",
  "21/affffbg15/bg16/bg11/aag28/eeg19/efffefffeg51/eg23/eg135/bffffeg18/eg19/bg29/bg14/ba",
  "ffffeffeg20/eg27/eeg11/eg19/bg29/bfffffffffefffffeffffffbg11/eg23/efffeg37/bfffbfbg11/",
  "eg150/bffbg23/efffffeg25/bbg44/eg134/efeg17/efffefffffffffeg55/efffffffefffffeffffffff",
  "bffffffffeg14/bg11/eg29/bbffffbfffffbg32/eg20/effffeg48/bbg16/bbg10/aaffffeg28/eg12/ag",
  "21/beg30/bfffffbffag14/effffefffag35/bg26/bg17/bfffffbffffffffbffffffffbg387/bffffebff",
  "fffeg22/eg57/eg34/effffeffffffabffffffffefffffefffffefffffbfbg30/bg11/bg15/eg150/bg11/",
  "eg17/bg23/bfffffbg46/effffeg18/efffefeg45/eg23/efeg137/eg70/bg44/bg23/eg65/bg22/bfffff",
  "fafefeg12/bbfffffffffeg15/bg14/bbg37/efefffbfeg13/efffeg19/effefffffeeg55/eg136/"]

/-- Packed bitset 38 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask38 : Nat := sunMask% [
  "g12/eg89/efffffeg23/efffbfeffffeg16/eeffffeeg24/bfffffbg23/bg23/bfffbffffebg40/bg23/bf",
  "fffffffbffbg38/effeg24/eeg75/eg137/bg41/bg29/bg14/bfffffeffeg134/bffffffffeg26/efffeg2",
  "35/eg212/eg17/eg77/efffffeg17/eg26/eg29/bfffffbfffffbg32/eg20/effffeg48/bg29/afffffeg1",
  "0/eg30/eg10/eg11/eg30/bfffffbffbg14/effffefffag440/bfffffbg45/bffffabfffffeg79/eg35/eg",
  "21/efffffeg13/bg41/bg16/eg30/efffffffffeeg10/eefffbffbg23/bffbg14/eg29/eg29/eg41/bffff",
  "fbg70/eeffffeg71/eg15/eg24/eg61/eg14/eg14/eg29/eg17/bg17/bfffffffffbg13/eg23/bg65/bg29",
  "/bg23/bg65/bg29/bg29/effeg17/effffffefefffeeg54/eg137/"]

/-- Packed bitset 39 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask39 : Nat := sunMask% [
  "g30/efffeg13/eeffeg26/effeg19/eeffffeg27/bg42/bg12/bbg52/bbffbfffffbffffffeg25/bg23/bf",
  "ffffbffefffffffbg63/efeg46/eg33/eg135/bfbffeg29/aeg37/bg14/bffffffffefffffbg50/eeg52/e",
  "efffffffffefefffeffffffbbg23/efeffffffffefffeffeg14/bg14/effffbfffbfbbg11/eg11/bfbg135",
  "/bg22/efffffffffeg25/bg42/eg155/efeg15/eg53/efffffffefeg13/bg28/ebffffefffffabg34/bg32",
  "/effffffffbg42/bg22/bbg28/bbg11/bfffbg11/bg18/eg52/ebffffbbffbfbg12/effefefffag489/bff",
  "bffffbbfffffeg25/eeg14/bg14/bg22/eeg29/bffffeg11/eeffeg11/efffffeffffffbbg28/bg13/bg11",
  "/efffag30/eeg16/eeffeg49/eeg52/efffffeg21/bg14/effffbfffffbg285/bg25/eg16/bbfffbg19/bf",
  "ffbbg12/eg15/eg127/bbfffbg19/eg17/affeg19/bbffffffffeg12/bg17/efafffbg240/"]

/-- Packed bitset 40 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask40 : Nat := sunMask% [
  "g30/efffeg13/eeffeg29/eg19/eeffffeg24/bffbbg40/bbg13/bfffbg13/bg11/bffffffffbbg12/bbff",
  "bbffffbbfffffeffffffefffeg14/affaffffffbg13/bfffffbffefffffffbffffbffffffaaffffafffbg4",
  "1/effffffeeffeeg36/eg33/eg135/bfbffeg20/affffffffaeg29/efffffffbg14/baffffaffafffbfbg1",
  "40/effefffffffffbfaafffffffefffeg11/bfffffbg19/bfffbg13/eg14/bg135/bg32/eg25/bbg34/bff",
  "ffffeffeg109/bg44/eg15/eg53/efffffffefffefefffffffffbg22/bffffffbffffefffffabg22/bbg10",
  "/bg18/bg13/eg139/bg12/ag52/ebffbfbbffbfbg12/affafafffag489/bffbffbfbbffffeeg22/efffeg1",
  "4/bg38/eg29/bffffeg11/abffeg11/efefffeffffffbbffffbffffffbg22/bfffffffbffffbg10/bg41/e",
  "ffffffeeffeg26/effeeg18/eeg46/bg11/eg15/bfffffbg19/bg27/bg25/efffeg18/eeg36/effeeg18/e",
  "g179/eg16/bbfffbg19/bfffbbg12/eg15/eg127/bbfffbfbfffbg12/bbg33/bffffffbbfffbg17/bg12/b",
  "ffffffafffbg34/efffffffefffeg32/efffeg18/eeg136/"]

/-- Packed bitset 41 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask41 : Nat := sunMask% [
  "fffffffcff64fdff31fdff75feff23fdff6ffcfff8g13/cff21fcff2ffcffb0feff26fcff60fffffffdfff",
  "1feff22fcffa8fdff30ffff71fffffffa2222fd1f39ff6f6ff84f2ffffffff80cf2f9602ffffffff84f21f",
  "f1d2ff800a0fa2222fff064ff7373f911ffff1f22fffffff81030ff862ffffffff88f24f91f35fccffcff4",
  "f25f9ff3fff0ff4g13/8ff25f81f2ff80fa6faaf26fa0f6fff5f35f91ff5f9ff35f80fa4f80f3ffa0f24g1",
  "3/99fbbff5f77f84f23f8ffaff808f2fa622g14/8166ffffffff80022fc4062fffffffd51f3fc88abff0fa",
  "2f81232fb2623fffffff99f3df99f31fddf75f9df3fffffbffffffff9df7ffffffff9df31f99f3ff9ffb1f",
  "fdf75f99ff1ffbf3bf99ff1fb9f31f9ffb3f99fbdfb9f31g13/91f3ffc4f6ffc4f6ff8f12ffffcfff84f2f",
  "fffffff8cf2ff8142ff888aff8002ff8206fff913ff91ffff8013ffa2fbff8107ffa052fffffffffef66fd",
  "5ff5fffffffdff65fcff6ffe6ffefcff6ffffffffe4f67fcdf6ffccfe4fc6fe4fd5f75ff5f75fd5ff5fe6f",
  "66fcfff6fccff4fe4f64fffffff8f8a8f99fb9fccfecffcfa9faf8aff888f8f8f8affffffff8cfa9f89caf",
  "fcf8a8f888a8fcccecff99b9fbbbfbf888f8fcffecf988b8fa8ca8fffffff9c8affdbfbffccfeffaffaff8",
  "f8aff999fff8cfeffffffffccfafffdcbffaaaaff888affd99ffff99bff999ffff88aff88faffffffffafe",
  "affffffff80fe5f91ff1fdfff5f84fe1f8ffffff1ff0f8cfeffffffff84ffffc5feffa0fe0f80ff0f80fe0",
  "ff9ff1fffffffc4fe5f80fe0f88ff0fa4fe0g13/b1f35fc4f66f8ff27faf02ffe08f4f8f02g14/8fc2ff80",
  "1ecf904a4f81074fff175f917f5f8c8acf88faef80074fa0424fffffff800a0f91fbffc4fe4fa4fa3f8f0a",
  "ff9f9f1fb71bg14/814aff810a0fc1fa4ffffffff11b1f911f1f810a0f80fe0ff08b0fb15f5fffffff900f",
  "0f91ff1fd4ff4f9fff5fffffff908f2f9c8g21/988fcf900f0f910f0ff11f3f999f9f911f1f90ff1fb22ff",
  "fb2cf3fffffff91175f95f71fd5f75f97f7g14/9517fffffffff5f71f9557ff915f1f91173ff1171ff5575",
  "fffffffb9571f91ff1f999f9fb1571fffffff8a8b8f9bff9fdfffdf8eff9f8fcfffffffff8efbffffffffa",
  "efb9fffffff8a8b8f8a8b8f8a8f8ffb9f9f9b9f9f8a9faf8ffb8f8a8b8g13/80024g13/84ff1f8f02ff888",
  "f8f8506ffffffff84ff3f8142ffd44f6fcf466f80460ff1531f999f9ff1022f80fa0f8003ffb9cacffffff",
  "ff8aafff9fbfffcfefffdfbffff8afff88ffffc8afffffffffdfbfffbeafffe8afff98efff99ffffb9bfff",
  "b9ffff88afff8fffff98bfff9dbffffffffaa232fddf75ffcff4f8ff31faf03ff999f1f8cc3ffffffff8cf",
  "35fffffffba2b2f88432faa272fffffff9f9f9f880f0f99fb1f89830fb8430g127/828a1f93f31fc6f64ff",
  "fffffcf46ff82cf0fae8ag14/8bcaff820aff82068fb2060ff31f1f931f1fbf333f82fa0f93131faa42fff",
  "fffff8f060f99f71fcff65fccf6ffaf26ff888f8f8c06ffffffff9cf61f8946ff880e0f880f4f98060ffb9",
  "71fd91f1f99171f88fe0f898f0fe8460fffffffcccfcfd5f75g13/cff6ffd5df5ffcfeffffffffe6f67fc5",
  "46ffc44e4fc5464fc4464ff5575ff55f5fc5564fe6fe6ffffffff55f5g13/d1fb1fc4f64fa4f21fff02ff8",
  "28f0f94f2fffffffff5f31f9153ffc00a0fffffff80060fff531fffffffa0020fffffff81031g20/5f75fc",
  "6f66f84fa3f8f3fff81bf0fc476ffffffffa6f23ff173ffa03a0fd6764fa2762ff1b7ff913f1fc4764f80f",
  "a0g19/d557ffd5f7fffdfffff7f7ffffffffd5dfffd557fffffffff5f7ffdddfffd5dfffd557ffdf57fff5",
  "d7ffd57ffff777ffd5ffffd557fffd5fffffffff900a0f91f31ffffffff6f21f9f02ff908f0f94g10/95ff",
  "3f9142fff00a0f90034fb00e4ff1131fd5df5f900f0f90ff2fd083fff0420fffffff80030fbbfbbfc4f74f",
  "a4f35fcf47ff8f8f8fa623ffffffff8fff9fffffff800f0f81830f81074ffffffff31fff80030f8ffb0f80",
  "074g13/9ff31f9ffb1fcff64faff21f8ff2ffffffff8ff2ffffffff8ff21f8ff2ff9ffb9f8ff20f9ff60ff",
  "ff31f9fff1f8ff21f8fff0f8ff31faff21g240/"]

/-- Packed bitset 42 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask42 : Nat := sunMask% [
  "fffffffcff20fdff31fdff75feff23fdff2ffcfff0g13/cff21fcff2ffcffb0feff22fcff60fffffffdfff",
  "1feff22fcffa0fdff30ffff31fffffffa2222f91f31ff6f6ff84f2ffffffff808f0f9402ffffffff84f21f",
  "f152ff800a0fa2222fff060ff3333f911ffff1f22fffffff81030ff042ffffffff80f24f91f35fccffcff4",
  "f25f9ff3fff0ff4g13/8ff25f81f2ff80fa4fa2f26f80f6fff1f35f91ff5f9ff35f80fa4f80f3ffa0f24g1",
  "3/99fbbfd5f77f84f23f8ffaff808f2fa622g14/8142ffffffff80022f80062fffffff911f3f888abff0fa",
  "2f81032fb2623fffffff99f31f99f31fddf75f9df3fffffbffffffff9df3ffffffff9df31f99f3ff9ffb1f",
  "fdf75f99ff1ffbf33f99ff1f99f31f9ffb3f99fb9fb9f31g13/91f3ffc4f6ffc4f6ff8f12ffffcfff84f2f",
  "fffffff84f2ff8142ff888aff8002ff8006fff113ff91ffff8013ffa2fbff8103ffa052fffffffff6f66fd",
  "5ff5fffffffdff65fcff6ffe6ff6fcff6ffffffffc4f65fc5f6ffc4fe4fc4f64fd5f75ff5f75fd5ff5fe6f",
  "66fcfff6fc4ff4fe4f64fffffff8f8a8f99fb9fccfecffcfa9f8f8aff888f8f8f8affffffff8cfa9f89caf",
  "f8f8a8f888a8fcccecff99b9fbbbfbf888f8fcffecf988b8fa8ca8fffffff988aff99fbffccfeffaffaff8",
  "f8aff999fff8cfaffffffff8cfafff9cbffaaaaff888aff999ffff99bff999ffff88aff88faffffffffafe",
  "affffffff80fe1f91ff1fdfff5f84fe1f8ffffff1ff0f8cfeffffffff84ffffc5feff80fe0f80ff0f80fe0",
  "ff1ff1fffffffc4fe5f80fe0f80ff0fa0fe0g13/91f35fc4f64f8ff25f8f02ff808f4f8f02g14/8f42ff80",
  "1a4f90024f81074fff135f911f5f888acf88faef80034fa0424fffffff800a0f91fbffc4fe4f84fa1f8f0a",
  "ff9f9f1f951bg14/814aff810a0f81fa0ffffffff11b1f911f1f810a0f80fa0ff00b0fb15b1fffffff900f",
  "0f91ff1fd4ff4f9fff1fffffff908f0f9c8g21/988f8f900f0f910f0ff11f3f999f9f911f1f90ff1fb22ff",
  "fb04f3fffffff91171f91f71fd5f75f95f7g14/9517fffffffff5f71f9157ff911f1f91171ff1171ff5575",
  "fffffff91171f91ff1f999f9fb1571fffffff8a8b8f9bfb9fdfffdf8eff9f8f8bffffffff8efbffffffff8",
  "efb9fffffff8a8b8f8a8b8f8a8f8ffb9b9f9b9f9f8a9faf8ffb8f8a8b8g13/80020g13/84ff1f8f02ff888",
  "f8f8502ffffffff84ff1f8142ffd44f4fcf464f80060ff1131f999f9ff1022f80fa0f8003ffb9ca8ffffff",
  "ff88afff9fbfffcfefffdfbffff8afff88ffffc8afffffffffdfbfffbeafff88afff98afff99ffff99bfff",
  "99ffff88afff8fffff98bfff9dbffffffffaa232fddf75ffcff4f8ff31f8f03ff999f1f8c03ffffffff8cf",
  "31fffffffba2b2f88032faa272fffffff9f9f9f880f0f99fb1f89030fb8430g127/82021f93f31fc6f64ff",
  "fffffcf46ff828f0f8e8ag14/8bcaff820aff82020f92060ff31f1f931f1fbf333f82fa0f93131fa242fff",
  "fffff8f060f99f71fcff65fccf6ffaf26ff888f8f8c06ffffffff9cf61f8946ff880e0f880f0f98060ff91",
  "71f991f1f99171f88fe0f890f0fa8460fffffffcccfcfd5f75g13/cff6ffd5df5ffcfeffffffffe6f67fc5",
  "46ffc44e4fc5464fc4464ff5575fd55f5fc5564fe6fe6ffffffff55f5g13/91f31fc4f64f84f21fff02ff8",
  "08f0f94f2fffffffff5f31f9153ff800a0fffffff80060fff131fffffff80020fffffff81031g20/5f75fc",
  "4f64f84f21f8f3fff81bf0fc476ffffffffa6f23ff173ff803a0fd4764fa2362ff133ff913f1fc4764f80f",
  "a0g19/d557ffd5f7fffdfffff7f7ffffffffd5dfffd557ffffffffd5f7ffdddfffd55fffd557ffdf57fff5",
  "57ffd55ffff777ffd5ffffd557fff55fffffffff90020f91f31ffffffff4f21f9f02ff908f0f94g10/95ff",
  "1f9142fff00a0f90030f90060ff1131fd55f5f900f0f90ff2f9003fff0420fffffff80030fbbfbbfc4f74f",
  "84f31fcf47ff8f8f8fa623ffffffff8fff9fffffff800b0f81030f81070ffffffff11fff80030f8ffb0f80",
  "030g13/9ff31f9ff31fcff64f8ff21f8ff2ffffffff8ff2ffffffff8ff21f8ff2ff9ffb9f8ff20f9ff60ff",
  "ff31f9fff1f8ff21f8fff0f8ff31faff21g240/"]

/-- Packed bitset 43 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask43 : Nat := sunMask% [
  "fffffffdfffffffffdfdfffdfffffffdffeffdfff9g19/dffbg14/effeg12/dfeffeefeffafffffb8fffff",
  "9g13/dffb9g19/9fffbfdg14/bbg13/bfffffffffdfffffbf9g20/b9g13/9ffbfffffbdfdg11/9g29/dg11",
  "/afffffaffefffffbdf9fffffdfffdf8ffafffffbg20/dfffbg13/dfffffdfafafffeg15/dg11/df8fffdf",
  "ffafffffffdf9fbfdfcg17/efbg253/dfffdg23/efdg17/dg11/eg15/dfdfffdfeffeefcfffffffffefeff",
  "fcfffffff9ffbffffffffdg11/affaffffffffcg14/bff9ffbg14/cffefffffbffbfffffefffffcffeffff",
  "fbffaffeg128/9fffff9g17/ag11/cg17/dg11/8g23/dg17/effeg18/dfdffeefffffffeffaffff8fcfcfc",
  "g15/dg11/dfcfffcfffcfffdfdfdfffdfdfcecfeffaffff9feg13/9fffbg19/9f8fffdfdfdg19/9g11/dg1",
  "7/9f9fbfdfcfef9fffffff8f8fbfdfffffffff9fffbf9fff9fdfffdg13/bfafafdg29/dfcfffffff8g15/d",
  "fdf9fffffffafffffcfbg131/bfffff9g65/8fff9f9fff9f9fffdfeffffbffff8b8g13/9g23/8f8affff8f",
  "cfcfcg15/bffbffffffffefffffffffafffdb9fdf9f9fffceef8ffbffffafffbffecg367/9ffbff9ffbfff",
  "ffeg10/cfff9fffffefcg27/cf8fffbfffffff9g15/effeg20/bfffbf9fff9fdffedfffffffaffefffffff",
  "fdg15/bf9g11/9fffff9fff9fffff9fdfff9fdfffff9g11/efff8fffffffdg29/dfdfdg37/dfffdfffdfff",
  "ffdfdfdfdfdg15/dg15/dfffdfdg17/9fff8fdg14/bbf9ffbg14/affeffffff9g10/ecg10/bbg28/efffff",
  "fffafbfffffbf8feg20/bg14/affeafffffffbfbf9ffffedffffag143/bbfdffb9g15/ceffdf9f9fdg15/b",
  "fdffbffffffffdf8g11/9b9fdfdfdfdfcfffdfffffff8fffffcecg127/9fffff9fffdfdffecfffffffag11",
  "/cg17/9g11/8fffffdffeeg11/dfeffedf9g11/afffdg240/"]

/-- Packed bitset 44 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask44 : Nat := sunMask% [
  "g34/eg44/effeg20/eg32/bg41/bg14/bg17/bg20/bg14/bffbfffffbg56/bfffffbffeg20/bffffffffbg",
  "24/bg23/eg41/eg11/bg23/bg394/ag23/bg20/effffffffbg14/effffffffbfffffeg128/bfffffbg29/e",
  "g29/ag41/effeg35/bffffbg87/bg53/bg41/bfffffffbfbfbg11/bfffffffffbg19/bfffeg41/ag19/bg1",
  "5/bg131/bfffffbg65/efffffbfffffbg17/eg45/bg49/bfffffbg391/bffbffbffbfffffeg14/bfffffeg",
  "29/efffffbg23/eg23/bfffbfbg20/eg24/bfbg17/bfffbfffffbfffffbfffffffbg15/bg157/bg20/bbfb",
  "ffbg14/afffffffffbg22/bbg45/bfefeg20/bg14/affeafffffffbfffbg160/bg17/effffbg19/bffffbg",
  "23/bbg28/eg128/bfffffbffffffffeg38/bg11/effffffffeg32/ag244/"]

/-- Packed bitset 45 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask45 : Nat := sunMask% [
  "g34/eg44/effeg14/effeffeffffffffbbg133/bffbg71/eg120/eg15/eg17/eg339/effeefefffffffffe",
  "fefffefffffffbg23/affag26/bffbg14/effffffffbffbfffffefffffeg14/eg164/eg71/effeg35/bg76",
  "/bg15/bg23/bfeg27/bg29/bfffffffffefbfffffffafafbg11/bg29/bfeg43/ag33/efbg131/bg71/efff",
  "bfbfffbfbfffffefffffffffafbg637/effeg24/bfbg17/bfffbfffffbg13/bg11/efffag184/bg14/efff",
  "ffffffbg11/eg10/bbg28/eg16/bg24/bg14/bfffbfffffffbfffbffffeg178/bg19/bffffbg22/bbbg21/",
  "afffffeeeg127/bg23/ag29/bg20/eg17/eg14/ag244/"]

/-- Packed bitset 46 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask46 : Nat := sunMask% [
  "g163/dg39/dg29/dg157/dg61/dfffdfcg17/efbg301/dg33/dfefffefefffffffffefefffcg31/affag44",
  "/effefffffbffffffffeffffffffefffffbffaffeg128/bg23/ag11/cg53/dg17/effeg23/eeg10/bffffe",
  "g49/dfffffdfffeecffffaffffffeg13/bg23/9fdg27/bg31/dfffffefff9fffffffcfbfbg11/bfffbffff",
  "fffdg63/ag15/dfdfffffffffefffffefbg131/bg77/9fffdf9fffdfeffffbffffeb9g613/bg11/dffedg1",
  "9/dg15/bf9g21/9fffff9fffffbfdfffff9g11/efff8g37/dfdfdg45/dg11/dfdg15/dg43/dg17/bg19/ef",
  "feffffff9g10/edg11/bg47/dg41/bg11/9ffffedffffag144/bg22/eg24/bg28/bbg21/efffffeeeg127/",
  "bg14/ecfffffffag11/cg17/9g20/eeg11/dfeffedfdg11/afffdg240/"]

/-- Packed bitset 47 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask47 : Nat := sunMask% [
  "g157/bg20/bg53/bg528/eg61/efffffffffefefffeg31/affaffffffffeg14/bg20/effffffffbg14/eff",
  "efffffbfffffeg128/bg35/eg71/effeg23/eeg10/bffffffeg64/effffffeg13/bfffbg49/bg33/bfffff",
  "ffbg11/bg11/bfffbg71/bg19/bg15/bg131/bg77/bg16/bffffffeg13/bg53/bg33/bfffffffbg503/bg1",
  "4/eg38/bg17/bg23/bg11/efffeg179/bfbg17/afffffffffbg23/bg37/afffffffffeg37/bfffbg11/bg1",
  "0/ag143/bg23/eg24/bffffbg23/bbg28/eeg127/bg14/eefffffffag11/eg17/bg20/eg20/bg11/ag244/"]

/-- Packed bitset 48 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask48 : Nat := sunMask% [
  "fffffffeffe7fffffffdfff5g10/eg20/cffe9fcg17/effeg12/5feffe7ffffbffdffb1fffffdg37/eg17/",
  "cfffdg21/ce5fffff7fdfdfffffff7fffffffdfef5fffeeffffffffeffb6fffffffdfffcg37/cg17/effef",
  "fffffdf9fff7fdfff5g49/9ffbg10/7g33/dfff7fffffffdf5fffdfcffffffb6fffffffffefbg142/effff",
  "ffffbffbg20/afffffag25/7bffffffffef7ffffffbffef6fffeg14/e6g43/effeffcg21/7fffff7fdfffd",
  "feffe6fefff6fffff6feffecfffffffag23/afeaffffffffeg11/8fffffag17/cfeefffffbffbfffffcfff",
  "fffffeffffebffaffeg11/bg20/bffbg56/bg11/bffbffffffffbg11/efff7g19/eg11/eg53/dfff5fffff",
  "ffefff6fefffcg19/dffe6g10/affefffffeg17/9g21/4fffffdf9fff5fdffecfaffaefdfff4g13/affeg2",
  "0/8fcbg26/eg26/b9f9fdfffcfcfef8ffeffffcbafffdfdfffffffbfff2fffffffdfff5g13/bfeg39/dfcf",
  "4fff7g11/df5fffff5fff6fffffefbfffffffbg53/bg19/5fdfff7f5fffffffff5f5fbfffffdfdfbfbfff9",
  "fffffffbfffag19/8fcfffffffffeg35/dfcfcfffff9f9fdf9fcfdfefeffbcfdfef9g136/ag89/eg266/af",
  "fabg25/afefffeg17/bg19/7f7g15/7g15/afefffffffffeffeg11/eg32/bffe9fag20/e5fffff1g11/5fb",
  "fff4fefffffefff8g11/eg19/eg23/effeg30/7fffff7fefff6feffe7g49/eg21/dg19/effe6fffff1g10/",
  "e4g11/1g28/eeg13/efffffeg11/affebg19/effeefffffffbfff9feffedfbffacg91/df5g21/dfffffdfd",
  "fffffdg13/ag22/effffeg15/dfffbfdg25/7b9fdfffdfdfffdfdfffffdfefffffee8g11/7fffffffdfff4",
  "fffffffdfcg59/5fffffff4fcfff6fcf4f4g13/bfff3fffffffdffeffffffffaffeffffffffeg11/afffdf",
  "ag17/dffe4g11/1fcffe5fcfffffefffbfaffe9g240/"]

/-- Packed bitset 49 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask49 : Nat := sunMask% [
  "g11/7g47/dfdg17/eg15/5fefff7g11/5g65/dg23/dfffff7g11/7g11/5g17/7fffffffdfffcg37/dg27/d",
  "fffff7fdfff5g49/dg13/7g33/dg11/dfffffdfeg17/eg253/7g49/dg29/dfffdfffffffefffffffff6fef",
  "ffcfffffffbg23/eg11/eg35/cfefffffffffbfffffcg17/ag327/dfffffffdfff5fdfffdffffbffffff7g",
  "13/bg23/cfeg57/9fffffcfffef8fffffffefefffffdfffffffbfff7fffffffdfff7g13/bfeg41/efefff7",
  "g13/7g15/efbfffffffbg75/dfffffdg11/dfbg11/bfff9fffffffbfffbg19/dfeg45/dfefcfffffbf9fff",
  "9fdfffeffffbffffffdg523/bfefffeg55/7g79/9g23/dfffff1g25/efff8g89/7fffff7fffff6feg95/ef",
  "ffefffff1g11/4g319/dg26/bffdg11/dg143/bfff7g19/eg27/dg19/dfffeg11/5fcfff5fcg11/afffdg2",
  "40/"]

/-- Packed bitset 50 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask50 : Nat := sunMask% [
  "fffffffefff7g67/eg15/7feg11/dfff7g95/7g11/7fffffffdfff7g17/7g49/dg103/7g60/b6fffffffff",
  "eg209/7bg10/7ffffffbffef7g19/7g49/dg29/dg15/7fffff7g13/ag25/efffffffffeg17/eg17/cfefff",
  "ffffffbfffffcg17/ag14/bg92/bffbg224/9fff7fdfffffbfffffffff7g13/ag23/cfeg27/eg27/bf9fff",
  "ffcfefff8fffffffefeg213/7f7fffffffff7f7fbg27/eg67/dfefefffffffdfffffdfffefffffefdg527/",
  "bfefffeg55/7g15/afeg61/bfeg27/3g17/6fefffffefffag11/eg19/eg57/7fffff7fffffffeg95/efffe",
  "fffffbg11/eg319/dg26/bg14/dfffffdg137/bfff3g19/eg47/dfffeg11/3fcfff7fcg11/afffbg240/"]

/-- Packed bitset 51 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask51 : Nat := sunMask% [
  "fffffffeg11/dg59/eg77/eg17/dg25/dg57/dg131/dg47/dg11/dfdfffdfdfffffffefffffffffeg253/e",
  "g79/dfffffefffefefffefffffefefffefffffffag35/eg11/bg23/cg11/bfffffcg17/ag95/bg171/eg13",
  "/efffffeg47/dfffffdfffefafffefffffeg13/ag23/cfcg57/9fdfffcfcfff8fffffffcg19/eg69/cfeg1",
  "5/dg17/eg83/dg17/dg11/dg19/eg21/dfffffffffeg35/dfcfefffffffdfdfffcfdfefffffeg531/efffe",
  "g17/bg53/afeg57/bfffbfbg27/bg17/efffffffefffag199/efffefffffbg11/eg109/bg11/bg97/dg35/",
  "dg141/dfffefffffffdfcg59/dfffffffffdfffefffdg15/bg23/eg23/bfffffbg17/dfffeg13/cfffffdg",
  "11/ag244/"]

/-- Packed bitset 52 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask52 : Nat := sunMask% [
  "g19/dfffdg10/eg26/dg17/effeg12/dg10/bfffffb9fffffdg55/dfffdg22/edfffffffdg21/dffffeg20",
  "/dg41/dg20/effffffff9g59/9g47/dg11/dfdfffdfcg17/eg303/dg29/dfffdfefffefefffffffffefeff",
  "ecfffffffbg26/affffffffeg11/dg23/cffeffffffffbfffffcg281/dffeeg19/eg17/dg27/dfdfffdfdf",
  "ffcfeffaffffffcg13/bg23/9fcg57/9fdfffdfcfff9ffeffffcfbg29/dg57/efeg15/dfdfffffffffefff",
  "ffeg129/bfffbg21/cg47/efcfffff9fbfdf9fffdfeffffbffffef9g628/eg36/9fbg21/dfffff9g11/dfb",
  "g11/efff8g199/effeffffff9g11/cg11/bg97/bfffdfefffdfbffag144/bg22/eg24/bg28/bbg21/effff",
  "feeag127/bg14/effffffffag11/eg15/dfbg17/dffecg11/dfcfffdfdg11/afffdg240/"]

/-- Packed bitset 53 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask53 : Nat := sunMask% [
  "g146/dfeg16/dg10/dg35/ddg23/eeg21/dfffffffaffbg29/b9ffffbbg17/dffffbg11/e9fag158/9dg16",
  "/ddg10/bg30/bfffffdg10/9g11/bbg148/dffeffeg29/ddffffdg29/effeefefffffffffefeffeeg28/ag",
  "14/8ffbffffffff9g11/dg18/9fbffbfffffcg14/bffabg23/dffffbfffffbg11/dg23/bg18/dffff9ddg2",
  "4/bg32/eg11/eg53/effefffffeffffffffeg26/eeffffafffffffffbg53/dfffffffeeff9faffffffeffb",
  "feeg25/bfffff9fcfffffffffbffbg22/dfbg14/ddbff9ddfbfcfcfff8ffeffffcbbg50/dcg22/bdg23/df",
  "ffffdffff9ffffffeffffbeg147/efffbfffefffffffffeg23/bbffbg14/bffbfbfffbfefffefafffbfffe",
  "bbg148/eg10/cfffffeg59/ceg10/cfffffdbg24/efefffffaffffffbffffag23/bbffbg19/bfffbffffff",
  "fbfffbfffffafbbffag157/bbefffafebg20/bbg17/bffbfffffbg16/bbfabeg21/dffeffcdfeg14/9g17/",
  "9fffffffffbg14/bffbfffffbfdfffff89febfffffffebfeag44/dg22/dfdg16/ddg29/dg30/abfffffffb",
  "bffffbffbg12/bfbbfffffbffbg17/bfffffffeffeeg11/bg43/bbffffddg22/bbg22/9fffffcffeff89g3",
  "5/dg83/dg54/eg28/bg17/bfbg22/efffffeag20/ddffefefffffdg71/dg38/eefaffeffag11/cg11/bfff",
  "ff9fffff9g23/bfffffcffeffdg11/affeg241/"]

/-- Packed bitset 54 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask54 : Nat := sunMask% [
  "g176/dg35/ddg23/eeg512/eg29/ddffffdg29/effeefefffffffffefeffeeg43/affbffffffff9g11/dg1",
  "8/dg10/cg14/bg27/dg10/bg35/bg18/dfffffddg57/eg11/eg71/eg26/eeg68/dfffffffeeffffeffffff",
  "eg37/dfcg12/bg22/dfbg20/ddfffffefffdffeffffcbbg75/dg29/dffffdffffffefffffeg155/effffff",
  "fffeg23/bfffbg17/bfffffbfefffffefffffffebbg226/eg401/eg20/bg17/bfffffffffbg17/bg14/dg1",
  "0/efffag67/dfdg16/dg30/dg48/bg24/bg17/bg10/eeg11/bg73/bg29/effeffedg223/bg22/efffffeeg",
  "143/eefffffffag11/eg11/bfffff9fffff9g29/cffeffdg11/affeg241/"]

/-- Packed bitset 55 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask55 : Nat := sunMask% [
  "g307/bg443/eg29/dfffffdg29/efffffeg59/eg11/9g11/dg23/bfffffcg17/bg24/dg10/bg35/bg23/9d",
  "dg238/dg58/dfcg52/dffffdddfffcfcfffefffffffcg107/dffffdffffffeg161/efffffffffeg23/bg21",
  "/bfbfffbfefffefafffbfffeg279/eg11/eg23/bg23/bfffbfffffffbfffbfffffefbfffbg159/efffeg23",
  "/bg47/bg65/bg27/bg13/bdffbg11/bg67/dg18/dg30/dg91/bfffffffefffeg85/bg23/bfffffefffffad",
  "g35/dg83/dg54/eg71/eg27/ddffefffffffdg71/dg47/ag23/bfffff9g29/bfffffcfffffdg11/bg244/"]

/-- Packed bitset 56 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask56 : Nat := sunMask% [
  "g301/bfffffbg275/dg11/bg155/eg29/ddffffdg29/efffffeg59/bg23/dg29/cg53/bg60/ddg57/eg11/",
  "eg53/eg60/bg53/dg60/cg35/dg16/dfffffddfffffefffdfffffffcfbg51/eg22/bdg23/dfffffdffffdf",
  "fffffeg161/eg33/bbg17/bffbfffffbfefffffefffffffefbg159/cfffffeg59/cg11/cg31/efffffffag",
  "11/ag23/bbg26/bg17/afffffbg283/bg17/bg27/bg13/edg14/bg67/dfdg16/dg30/dg45/bg18/bfffffb",
  "g20/bfffffffefffeg11/bg73/bbg28/efffffcdg35/dg185/bg52/dfffefffffffdg71/dg47/eg29/dg35",
  "/cfffffdg256/"]

/-- Packed bitset 57 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask57 : Nat := sunMask% [
  "g146/dfeg16/dg10/dg35/ddg531/dffeffeg29/ddffffdg29/efffffeg44/ag14/9ffbg20/dg29/cg14/b",
  "g32/bfffffbg11/dg48/ddg57/eg11/eg168/dg60/cg12/bg24/bg20/dffbfffefffdffeffffcbbg50/dcg",
  "53/dffffdffffffeg153/efffbfffeg33/bfffbg17/bfffffffefffffefffffffebbg148/eg77/eg42/efe",
  "fffffag11/ag23/bfffbg41/afffffbg259/dffeffcdfeg14/9g17/9fffffffffbg17/bfffffffdfffffdd",
  "g14/bg67/dg18/ddg29/dg31/bg13/bg15/bg11/bg17/bg23/bg50/dg22/bg29/effeffedg223/bg22/eg2",
  "7/dfffefefffffdg71/dg39/efafffffag11/cg11/bfffff9g35/cffeffdg11/bg244/"]

/-- Packed bitset 58 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask58 : Nat := sunMask% [
  "g142/efffdfefffffffffbffefffdg10/dfbdffffffffbca8g17/bffddg17/cb8fffeeg146/9dffffcffff",
  "ffdefffag17/bg30/ddfffdfcg11/efffbfeg267/dffeffefffffffffefdg17/ddffffcffecg14/dffdffd",
  "ffdfefffffefffffffffefeffecg26/dfa9faffbffddffdf9g11/9ffb9fffffffcfffcg14/9fbdfffffffa",
  "ffffffffefffffbbg25/ddfeffbffaff8fefffbddfffcg11/dg11/afeg18/bfffddg23/eeg26/bfffffag1",
  "1/ag11/bg11/bbg37/eg11/eg23/eeg14/bcfcfffcg22/bdfcg15/dfdfffffffffdg11/cfcffbceeg20/df",
  "fdfbfffffffebffffffffbg17/bfffff9fca9g20/ddf9fffefffddfeffffcb9fbg23/dfffff9fffdg14/dc",
  "g21/9fcfdg27/dfffddffffffeffffbefbg145/afffffffefffffffffag23/abebbg14/bffbfffffffefff",
  "ffefffffffebbg31/9dffdf9ffffffddfdf9dg16/bfffffdfdg22/ddf9fffdfffdg13/dg145/efefffffbf",
  "efffbbffffafeg21/bbefag25/bg15/affbefag259/dffedfcdfeffffffff9fffff9dg16/9fffff8ffecg1",
  "4/bffdffdffdf9fffffddffffffffcfefffcg37/dddfdffdg16/ddffffdfdfdg14/ddfdffddfdfffdg17/d",
  "g24/edffffebfffffffbfffdfbg15/9fbfffffefff9g17/9g10/eg12/9g31/afffbf8fffff9bffdfdg14/b",
  "bfffffffbbfb9g23/9fcffeffcffeg161/abfffeg25/bffbfffffbfaag14/bfbbfffffffffeg11/efffffe",
  "eeg142/ecfafffff8ffbffffffff8g11/9ffbdf9fffff9ffbdg16/bdfffffdfaffeffdg11/affedg240/"]

/-- Packed bitset 59 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask59 : Nat := sunMask% [
  "g165/dg12/bg52/dbdg165/eg57/dfcg17/eg285/dg17/ddg23/dffdfffffdfefffffefffffffffefefffe",
  "g31/affbffffffff9g11/bffbg27/dfbffffffffeffffffffefffffbg158/eg11/ag74/eg24/eg15/cfdg4",
  "7/dfffffffffdg13/eg49/bg17/bg33/bfffefffddffffffcg27/dg25/cg53/dfffdfffffffefffffefbg2",
  "09/bg21/eg39/dffffffddfdf9dg16/bg33/9fffdfffdg515/dffedg13/9fffff9dg16/dg27/dfffffdfdf",
  "ffffddg10/efffeg37/dddfdg19/ddg23/dffdfffffdfffdg63/bg15/bfbg27/9g61/afffffffffdg16/bb",
  "g35/9feffefffffeg192/bg28/bbg27/eeg143/eefffffffag11/ag11/bfffffbg35/eg17/eg244/"]

/-- Packed bitset 60 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask60 : Nat := sunMask% [
  "g142/eg22/dg10/dffdg32/ddg19/dfffeeg152/dffffffdeg21/bg30/ddfffdfcg15/bfeg303/ddffffdf",
  "ffdg14/dffdffdffdfefffffefffffffffefeffecg31/affbffffffff9g11/9ffbffffffffdg18/dfbffff",
  "ffffeg14/bg158/eg11/eg74/eg23/eeg47/dg17/dg23/cg39/ebffffffffbg17/bfffffdfdbbg20/ddf9f",
  "ffefffddfeffffcb9fbg23/dg24/dcg21/dfdfdg27/dffffdffffffefffffefbg163/ag23/bffbbg17/bff",
  "fffffefffffefffffffebbg45/dfdffdg24/dg22/ddf9fffdg17/dg501/dffedg19/9g17/9fffffffffdg1",
  "7/dfffffffdfffffddg10/efffeg37/dddfdg25/dfdfdg14/ddg29/dg39/bfffdfbg15/9fbfffffffff9g1",
  "7/9g10/eg12/bg64/bbfffffffbffbbg23/9feffeffeg169/eg25/bg10/bbg16/bbg21/efffffeeeg142/e",
  "cfffffffag11/8g11/bfffdf9fffff9fffdg17/dfffffdfeffeffdg11/affedg240/"]

/-- Packed bitset 61 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask61 : Nat := sunMask% [
  "g146/dfeg16/dg10/dffdg32/dg20/dg151/bg13/eg21/bg37/eg285/dfffffeg29/ddg23/dffdg13/efff",
  "ffffffeg32/dfa9fafffffddffdf9g14/bg29/bffffffffeg14/bbg26/dffffbffbffbg11/dg48/dg58/eg",
  "11/eg62/eg36/eg65/dg23/cg39/eg36/bbg20/dff9fffefffdffeffffcb9g50/dcg53/dffffdffffffeg1",
  "53/efffffffeg63/efffffeg42/dffdffffffffddfdg50/dff9fffdg163/efefffffbg11/ag23/bfffbg41",
  "/afffffbg259/dffedfcdfeg14/bdg16/9g27/dfffffffdg15/cg43/dddfdg19/dg24/dfffffdffdg61/bf",
  "ffffbg17/bg95/bg20/bbfffffffbffbbg23/dfeffeffeg206/bg17/bg10/eg163/cfafffffag11/8g11/b",
  "fffdf9g27/dfffffdfeffeffdg11/bg244/"]

/-- Packed bitset 62 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask62 : Nat := sunMask% [
  "g146/dg18/dg10/dfbdffffffffbg43/bdg151/bg13/efffbg17/bg37/eg11/eg279/efffffffffefdg17/",
  "ddg23/dffdg13/efffffffffeg32/dfa9feffbffddffdf9g14/bffffffffeg18/9fbdfffffffeg14/bg26/",
  "ddffffbffaffcfffffbdffffcg23/eg83/eg11/eg62/eg52/cfdg26/bg20/dfffffffffdg13/effbg72/eg",
  "25/9fffefffdfffffffcfdg25/dfffff9fffdg14/dcg23/eg33/ddffffffeffffbffbg145/eg41/efeg27/",
  "efffffeg41/ddffdffffffffddfdfddg50/dfffdfffdg161/eg17/efeg23/eg43/eg265/dffeffcdfeg14/",
  "bdg16/dfffffaffeg15/bffdfffffdf9g15/cg43/dddfdg19/dg24/dffdfffffdfffdg49/bg13/bg15/bfb",
  "fffffeg21/bg61/dg11/dg14/bbfffffffbbfbg24/dfcffeffcg204/bg17/bg175/eg11/bg24/dg28/bdff",
  "fffdg264/"]

/-- Packed bitset 63 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask63 : Nat := sunMask% [
  "g120/dbb99dd9bbbdfbbbbfdff99fd9bdfdfffffffbfbffd9b9bdfbfbbffbbfbfdfffddddfdfdd9b9dff9f",
  "fbdd9bffdf9bf9dffffffd9b99fdbf99dd9bdbdefaeaaffbbbfefeaabafeaafffffffafaaaabfbbfbafaaa",
  "abfaaafffbfbfbfbfbfffeeefafaeefffafaabfbffbbfbfbbffffffafbaafafbaaeffffffdfb99998abb8e",
  "aaaaafee88899b9998fa888abaafa88afe888a89ffbbfbb99bf99dcfeccfffffff8ff8c99bf9999bf99g12",
  "/aaf88f89aca8ca9f9fd88fbfeaafafcccf8fc88f8fc88f8fd9bfffc88fafc88f8ffbbfbfd99f9ffeefefc",
  "ccfcff88f8ffbbfbfd9df9fffffffd89f9fca9f8ff8af8g127/98fdfafaaefa8cfcffddddfdccccfcbbaef",
  "a888ef8fffffffbbfffdd9fffdcccfcfaeefff98ff8b9dff99f9ff9ffffff889eff8a9cfc888cf8da8888d",
  "cfffceeeeee8cca888a8a88aaaaaaf9aff88889a888c88ffbbfbbffffffdccccc88c8cffccfcef99f99g12",
  "/c8f8cf9b999daaaeaaca8f88989fbceaafaa8ccfa8a88f8a888f8899bff9cccfec888fcfffffff999f99f",
  "eeffe9a8fcffccfccffffff9dff99ffffffa8bf8faaff8c88ff89ceb98fb9a9bfeaabaface98fc8b98faea",
  "baf89f9ff98a9afccedeffbbfbf99bfdfffffff88e9cffcefcff9bf9ff9bf9g14/ab99f98af8fdf88af9f8",
  "9b8efaaae8fccc88f88889f9f998fa8f88f8ca8afa88fffbffb9fff9bdfdcfc8f8fcfffffff9fff9f9f9fd",
  "9ffffffff988f8f9f8c8f8c88cb898b9b89bbefaaabafeaabffffff8f888b9bbbfb8bacab9b8f8ffbbfbf9",
  "b9f9bdffccfcfcceffb9f9b9b9f9bdf9f9bffffff8b98cfffffff8b8c8fcbccc8999df9fbfeeacdccca89f",
  "cc8998ec8abaefa898ce8c98ccffbfffbffffffddccdc8f8dcfff8fc8ffffff9d9fd9fffffff99cdf8bfcc",
  "c998cc9g120/cae98898a9b8eaaaaa8ce88888a8cc8aaf88fbaafaffffff8aa89ffbbfbb9fbf99dceccdg1",
  "2/9fbf9999bf99ffffff88f88fdffeccfcecccca98f89f89f8fffffffcc8ff88c8fa8888f88fa8f8988ff8",
  "8f9afffbbffb9b9ff9dcdcfe8c88ffffaffabbbffbf99ff9ffffff8898ffffffff88ccfag120/db88f89aa",
  "9faeaaafa8ce8f8cccffcf988f889f8f8f888f8888afffbbffbbbfffbdcccfc8988fff88ff899fff9999ff",
  "fffffff8898ffaabafef9ccf8df8f8f988fbfeaafaf8ccf8f888f8f8c8f8fabafffa88faf999f9ffbbfbf9",
  "9ff9fdccfcf899fcff88f8fb99f9f999f9fffffffa89f8f8abf8f88cf8ffecfcffdcdffffeeeffeeeeffcc",
  "ccffccccffdfffffccceffccccffffffffddffffcccdffccccffcdfcffddg16/cdccffedccffeeeefcb8cc",
  "898f9f8fbbbfb8ce8cf8888ef88c8c889acf98888e8ccdccfffbffb99ffd9dccccc9999fff99fc899bfd99",
  "d9fd9ffffff899fcf9a98fc88fce8da88af9889bceaaaaa8cc888888888b9999989a8f8ffffffaaaaaffbb",
  "ffb999f99fccccc8f98fff88f8899df99ff9f99ffffff889a9ffffffff99f99faeebbd8cdb9eeeebb8ccc9",
  "988cf9988ccd989ecf988ccb9fffffffbffbb99df9fdcccddfffffff8cf9d99ff9999df99ffffff88dc9fa",
  "ffebf99dd99fffffff8a9bafaabaafeebbafaabaaf8b9c8f9f9f8f8a9a8f8b98ffbbfbbf9bf9bfcedccfce",
  "dcff8af8af9ff9ff9bf99fffffff8bf8ffefdffffad88g120/caa8caffa9fcefaaeb8cecc888a9c888a8cf",
  "b9b9ffa9f8e888a8cffbbffbbbbfffdcefcc88a8dffaafef99bfd999bfdbfffffff8b8ffffffffaabeeag1",
  "20/ca888e9889bfeaaaaeccc8cebaabae888f8e9fb9ffa888ae8c888ffbbfbf999fbfdcccceccccdff88f8",
  "f9d9f9f999f9fffffff9999ff8a988f889c8ecfc8889889b8eaaaabfffbbb8f8c98f8cf889db9f989f8a8e",
  "aafaffbbfbbd99fb9dccccc88a8cffaffaa99dfbg13/88989f9b988c888c88cb98c8988bb8eeeeee8ed88a",
  "88f888f88898ffffffa888a8f8888fffbfbf999f99dccecd89ffcffccfcf999f99999f99ffffff89988f8a",
  "988cccccee"]

/-- Packed bitset 64 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask64 : Nat := sunMask% [
  "g120/dbb99dd9b9bdfbbbbfddf99dd9b9fdfffffffbfbffd9b9bdfbfbbffbbfbfdfffddddfdfdd9b9dff9f",
  "f9dd9bffdd9bf9dffffffd9b99fdbf99dd9bd9defaaaabfbbbbefaaabafeaafffffffafaaaabfbbfbafaaa",
  "abfaaafffbfbfbfbfbbffeeefafaaefffafaabfbfbbbfbfbbffffffafbaafafbaaeffffbfdbb99998a9b8e",
  "aaaaafce88899b9998fa888abaafa88afa888a89ffbbfbb99bf99dcfcccfffffff8ff8899bf9999bf99g12",
  "/8af88f89ac88ca9f9fd88fbfeaafafcccf8fc88f8fc88f8fd9bfffc88fafc88f8ffbbfbfd99f9ffeefefc",
  "ccfcff88f8ffbbfbfd99f9fffffffd89f9fca9f8ff88f8g127/98fdf8faaefa8cfcffddddfdccccfcbbaef",
  "a888cf8fffffffbbfff999fffdcccfcfaaefff98ff8999ff9999ff9ffffff889cff8a9cfc888cf8da8888d",
  "cfffceeeeee8cc888888888aaaaaaf9aff88889a888888ffbbfbbffffffdccccc8888cffccfcef99f99g12",
  "/88f88f9b999daaaeaaca8f88989fb8eaafaa8ccf88888f8a888f8899bff9cccfec888f8fffffff999f99f",
  "eeffe988fcffccfccffffff99ff99ffffff889f8f8aff8c88ff89cab98f99a9bfeaabaf8ce98f88b98faaa",
  "baf89f9ff98a9afccedcffbbfbf99bf9fffffff88a9cffcefcff9bf9ff9bf9g14/ab99f98ad8fdf888f9f8",
  "9b8efaaaa8fc8888f88889f9f998fa8f88f88a88f888fffbfbb9fff9bdfdcfc8f8fcfffffff9fff9f9f9f9",
  "9ffffffff988f8f9f8c8f8c88cb898b9b89bbefaaabafeaabffffff8f888b9bb9fb8b88ab9b8f8ffbbfbf9",
  "b9f9bdffccfcfcccffb9f9b9b9f9b9b9f9bffffff8b988fffffff8b8c8fcb8cc8999df9fbfeea8dccca89f",
  "cc8998cc8abaefa898ce8898ccffbfffbffffffddccdc8f8dcfff8fc8ffffff999fd9fffffff99cdf8bfcc",
  "c998cc9g120/caa98898a9b8eaaaaa8ce88888a88888af88fbaafaffffff88a89ffbbfbb9fbf99dceccdg1",
  "2/9fbf9999bf99ffffff88f88fdffcccfcecccca98f89f89f8fffffffcc8ff8888fa8888f88fa8f8988ff8",
  "8f98fffbbffb999ff9dcdcfe8888ffffaffabbbffbf99ff9ffffff8898ffffffff888cfag120/db88f8988",
  "9f8eaaafa8cc8f8cccffcf988f889f8f8f888f88888fffbbffbbbfffbdcccfc8988fff88ff899fff9999ff",
  "fffffff8898ffaabafef98cf8df8f8f988fbfeaafaf8ccf8f888f8f888f8fabafff888faf999f9ffbbfbf9",
  "9ff9fdccfcf899fcff88f8f999f9f999f9fffffff889f8f8a9f8f888f8ffecfcffdcdffffeeeffeeeeffcc",
  "ccffccccffdfffffccceffccccffffffffddfdffcccdffccccffcdfcffddfdg14/cdccffedccffeeeefcb8",
  "8c898f9f8fbbbfb8cc8cf8888cf8888c889a8f98888e8ccdccffbbffb99ffd9dccccc9999dff99fc8999fd",
  "9999fd9ffffff899fcf9a98fc88fcc8da888f9889b8eaaaaa8cc88888888899999989a8f8ffffffaaaaaff",
  "bbffb999f99fccccc8f98fff88f88999f99ff9f99ffffff88989ffffffff99d99faeebb98cdb9eaeebb8cc",
  "c9988cf9988cc9989ecf988ccb9fffffffbffbb99df9bdcccddfffffff8cf9999df9999df99ffffff88dc9",
  "faffebf99dd99fffffff8a9b8faabaafeebbafaabaaf8b988f9f9f8f8a9a8f8b98ffbbfbbf9bf9bfcedccf",
  "cedcff8af8af9ff9ff9bf99fffffff8bf8ffefdffffad88g120/caa8c8ffa9f8efaaeb8ce8c888a9c888a8",
  "cf99b9ff89f8e888a8cffbbffbbbbfffdcefcc88a8dffaafef99bfd999bfdbfffffff8b8ffffffffaabeea",
  "g120/ca888e9889bfeaaaae8cc88ebaabae888f8e9fb9ff8888ae88888ffbbfbf999f9fdcccceccccdff88",
  "f8f999f9f999f9fffffff9999ff8a988f889c8ecf88889889b8eaaaabbffbbb8f8898f88f8899b9f989f8a",
  "8aaafaffbbfbb999f99dccccc8888cffaffaa999f9g13/88989f9b988c888c88cb98889889b8eeeeee8cd8",
  "8a88f888f88898ffffff8888a8f8888ffbbfbf999f99dccccd89ffcffccfcf999f99999f99ffffff89988f",
  "8a988cccccce"]

/-- Packed bitset 65 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask65 : Nat := sunMask% [
  "g244/eefffbfffffffbg15/bbbffffffaffffbbfffafffffbg11/efafffeg13/bfffbbffffffaffbaffffb",
  "bg18/efeg29/eg75/efbfffffafffffbffbg25/eafffffaffeffbffbffbffbffeffefefffeg14/bffbffff",
  "ffffbffbfffffbffeg248/aeg28/bffffffffbfffffbffaffbffbg11/eg35/effbffbffffffeg124/bg28/",
  "bbffffffffafffffeffefffffffbbg11/bfbeg32/afbbfbfffffffffbg10/bbg17/bbg11/bffffbffffffb",
  "ffffbbg39/bg14/effffbg27/bffffffffaffffbbbg10/bbfffbffffffeg53/bbfffbfffffbg17/befffff",
  "bbfffbfbfffffffffbg12/eg17/bffffbg12/ebfffffffffbg136/bag16/bbfffffeffffffafffbfffffff",
  "bfffbbffffeg31/affbaffffffeg12/bffbg23/bffffffffbaffffbffffffbffffbbfffffeg35/afbfffff",
  "fffbeg125/bfffffafffefag27/efafffffbfffffbfffffbfffffeg23/bg11/afffffefffeg246/ebfffeb",
  "bfbfffffbg20/effffffaffffeeg17/efffffbfbg26/ebfffffafbfeg138/eeg28/aeg11/bffffbbfffffe",
  "g34/bfffffeg18/eg25/bfbfffffffefffbffffeffffffbfffffbfeffeg24/bfffffffeg15/bg361/bffbf",
  "fffffffbfbbeg16/bffffffffbffffffffaffbffbffbffbfffffeg20/bffbffffffffbfbfffbfbfffffffe",
  "ffffffbefbfaeefbbg17/bbffffffaffffbeeffag11/bbffffffaffbeg25/bffbbfffffbeeefffeg120/"]

/-- Packed bitset 66 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask66 : Nat := sunMask% [
  "g245/eg27/bffffffffaffffbg47/bffffffaffbg147/bg28/eefffffag22/eg18/bg551/efffffeffefff",
  "fffffbg11/bg37/bbfbg20/bbg35/bg52/bg14/eg32/bffffffffbffffbbbg11/bfffbffffffeg53/bg35/",
  "bffffbfbfffffffffbg48/eg10/bg161/effffffbfffbg11/bbffffeg31/bffbag19/bg35/bg18/bfffffe",
  "g46/bg486/bfffefffbfffffbg27/efffffeg17/eg43/bg141/eg28/aeg17/bfffffeg34/bfffffeg44/bg",
  "13/bg19/effeg24/bg23/bg373/bfbbg35/affffffffbffbg29/bg10/bfffffbfffffffeg15/bbg30/bfef",
  "fag11/bbg39/bbg12/eg120/"]

/-- Packed bitset 67 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask67 : Nat := sunMask% [
  "g244/eefffbg23/bffffffffafffffbfffafffffbg31/bffffbffffffaffbafffffbg20/eg29/eg75/efbf",
  "ffffefffffbg28/eafffffag11/bg10/eg18/bg11/bg260/ag47/bfffffbg11/eg35/eg176/efffffeffeg",
  "23/eg47/bg10/bbg35/bg52/bg19/bg27/bg15/bg11/bfffbg60/bg35/bbfffffbfffffffffbg48/eg10/b",
  "g161/effffffafffbfffffffbfffbbffffeg31/affbaffffffeg12/bffbg23/bffffffffbbg16/bbg41/bf",
  "bffffffffbg486/bfffebffbfffffbg27/affffeeg17/efffffffbg27/bfffffffbg141/eg28/aeg16/bbf",
  "ffffeg34/bg24/eg25/bfffffffffeg23/effeg24/bfffffffeg15/bg373/bfbbg26/bffffffffafffffbf",
  "fbffbfffffeg32/bfbfffffbfffffffeffffffbefbfffefbbg25/efffffeeffag11/bbffffffaffbg26/bf",
  "fbbfffffbefffffeg120/"]

/-- Packed bitset 68 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask68 : Nat := sunMask% [
  "g244/eefffbfffffffbg15/bbg17/bfffffbg17/eg18/bg10/affffbbg20/eg29/eg75/eg364/aeg28/bg1",
  "7/bfffffbg47/efffffbffffffeg163/eg32/eg47/bg11/bg17/bg17/bg72/bg27/bg15/bg11/bfffbg61/",
  "bfffbfffffbg25/bfffffbg69/bg137/ag16/bffffffeg10/bg11/bbg40/bffffffeg15/bg23/bffffffff",
  "fag11/bfffffbfffffeg35/ag179/eg23/eg35/efffffffffeg247/bfffefbfbfffffbg27/ag23/efffffb",
  "fbg27/bfffffffbfeg139/eg29/eg11/bfffffbfffffeg85/bg25/bfffffffeffeg24/bfffffffeg15/bg3",
  "64/bg11/beg16/bg17/bg11/bg46/bfffffffeg11/bfeffbg17/bg17/bg11/bbg49/efffeg120/"]

/-- Packed bitset 69 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask69 : Nat := sunMask% [
  "g245/eg27/bfbffffffaffffbg47/bg15/bg141/bg28/eafffffbffffffffbg13/eg18/bg20/bffeg620/b",
  "g17/bg17/bg11/bg88/bffffffffbffffbbbg11/bfffbffffffeg82/befffffbbfffbfbfffffffffbg30/b",
  "ffffbg12/eg10/bg136/bg17/bbfffffeffffffbfffbg11/bbg40/eg19/bffbg23/bffffffffbg18/bg52/",
  "bg126/bg11/bg27/efafffffbfffffbfffffbg51/eg247/bfffefffbfffffbg27/ag31/bg35/bfeg139/eg",
  "28/aeg11/bfffffbg91/bfbg11/bg11/bg35/bg23/bg376/bg17/bg17/bg11/bg46/bfffffffeffffffbff",
  "ffffeffbg17/bbffffffeffffbffffbg11/bbg48/eefffeg120/"]

/-- Packed bitset 70 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask70 : Nat := sunMask% [
  "g121/bffbffffffffbffbg26/bffbffffffffbffbg14/bfffffbffbffffffffbg20/bffbffffffffeefffb",
  "bffffffbffffefffffffaffbag16/bafffffbfbg11/afffefffffaffffffbbffffbffffffaffbafaffbbeg",
  "11/bffffffeefbfbg12/affbfffffffeaefffeaefbffffffffbffffbg17/effffffbffffbg18/affffag36",
  "4/afffffffefffffeg15/afffffffabffaffbffaffbffbg11/eg11/efffffbg13/ebffefbfffbfffffeg12",
  "5/bffbfbbffafbbfefffefffffffeffbbffffffffaffaffeffeg19/eaffeg11/bg22/bfffaffefffffbg11",
  "/bg13/bfffbfffffffbfffbfbffbbg19/bg15/bg16/bffbg12/bfffbfbfbfbfffbg17/bfffffffffbfffff",
  "bg11/bfffbg29/bfffffffbfbg14/ebffffbbfffbfffffaeffffeffffffbg10/eabfffeebg21/eag10/ag1",
  "9/bffffaffffebffffbg120/efffbabffbbbfffffag12/afffbffffffeffffffafffbfffffbfbfffbbg23/",
  "bbffffbffffffaffbbffffffeffffffeafffabffbg23/bfffffffebafffefffbfffbffffbbfffbffffffee",
  "fffffffffafffffbfffffbffffffbafbffffffffaffffeg382/eg11/effffffffeffeffeffeg20/effeg26",
  "/effeg13/ebffeebbfbfffbfbffefffefffffffaffbeffffffffaffeeeeffeg14/effeebbfbfffbg10/bg1",
  "2/bffffbffbffbbg125/affbbfbffbbeefffbeg11/ag11/aaffbffffffffbffbbfbffbffeg11/affbfffff",
  "fbg18/bfffbg14/bfbbffffffeg15/beffffffefefffefbfbbg11/bffeffeefefffffaffaafffffffbfffb",
  "fffffffeffag133/ebffeafffbfffffffbeg11/bffbefffffffeffffefbfbeffbfffbbbffffffffeebbfbf",
  "ffbfffffffffbg13/bg10/abffeeg121/bffbfbbfbbffafbbeffffeeffffffbfffaffffffffaffaebffbaf",
  "fbffbffbffbffeffeefefffffaffafffffbfbg12/bfbffbffbbfbafffeffffbbbbffbbeaffbbg16/afffff",
  "ffabffaefbffbffbffbffbffbbffffffaaffeffaffaaffffbg13/aaffbfbfffbfeeffeeg120/"]

/-- Packed bitset 71 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask71 : Nat := sunMask% [
  "g244/eeffffbg19/affbag17/afffffbg13/afffeg13/bffffbffffffaffbafffffbg20/eg29/eg75/eg36",
  "4/ag29/ag17/bfffffbg11/eg17/bg17/efffffbg131/bg25/effbbffffffffefffffeffeg20/bffeg11/b",
  "g22/bg12/bg29/bg17/bg35/bg16/bg19/bfffffffffbg17/bg15/bg11/bfffbg60/bffffbg18/bg18/bg5",
  "8/eg10/bg126/bfffbbg18/afffbffffffeffffffafffbfffffffbfffbbg23/bg12/affbbffffffeg12/bg",
  "26/bg26/bbg27/bfffffbfffffffbfbffffffffbg486/bfffebffffffbfbg14/ag12/effffeeg17/effffb",
  "ffbg27/bfffffffbffbg138/eg16/ag11/eeg17/bfffffeg62/bg22/beffffffffefffffbffbg11/bffeff",
  "eg20/bfffbfffffffeffbg374/bffbffffffffbffbg17/bg17/afffffbffbffbfffffeg17/bg14/bfbffff",
  "fbfffffffeffffffbfffbbfeffbg17/afffffffefffffffffbg11/bbffffffbeffeg25/aeffbfffffbfeff",
  "ffeg120/"]

/-- Packed bitset 72 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask72 : Nat := sunMask% [
  "g133/bffbg41/bg32/bg20/bg17/bffffffbg12/bg21/afffffbg23/effffffbbffffbffffffafffffafff",
  "bg20/eg27/eg41/eg408/efffffeg15/afffffffefffefffffefffffbg29/bg13/efffffbfffbfffffeg13",
  "4/afbg14/effbg12/effeffeg20/ag37/bg38/bfffbg13/bfffbg55/bg18/bfffbfffbg17/bg27/bfffbg2",
  "9/bg31/bfffbfffffag12/bg10/eeffffffbg22/ag10/ag19/bffffaffffefffffbg131/bfffffag12/aff",
  "fbg13/bfffbg36/bbffffbffffffeg10/eg39/bg26/bffffbg17/bfffffbfffffbffffffbg11/bg387/eg2",
  "9/eg74/bfffffbffffeg11/afffeg11/efefffeg19/bffffffbg23/bffffbfffffbg137/eeg16/bg11/eg1",
  "5/bffbffbg47/bg14/bffbffffffeg15/bfffffffefffffffbffbg11/bg14/affeafffffffbfffbg162/eg",
  "15/efffffffeg71/efffeg128/bfffffafbfeffffeeffffffbg17/bfffeffffffffbg11/effffffffeffff",
  "fffbg12/bffffbffbfffefffeg240/"]

/-- Packed bitset 73 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask73 : Nat := sunMask% [
  "g136/bg41/bg53/bg140/eg29/eg470/affffffffbg11/bffbg29/bg17/efffffbg134/bfffffag19/bfff",
  "ffffffag29/ag37/bg24/bg17/bg92/bfffbg21/bfffffffffbg17/bfffbg29/bg31/bfffbfffffbg25/bg",
  "39/bg19/bg15/bg131/bfffffag16/bg54/bg16/bffffffeg39/bfffffffefag11/bfffffbfffbfffffffe",
  "g15/bfffffbfffffffag15/eg487/bfffffbffffffffeg11/effffffffbg23/effeffbfffffbg23/bg143/",
  "bfffbfefffbg25/bg15/bfbfffffeg11/afffffffffbg47/eg15/bfffffffeg25/effeffffffffbfffbg11",
  "/bg10/ag383/bffaffbeffffeeg10/bffffffffag11/bffbffbg11/efffffbffeg20/bfffffffbfffeg244",
  "/"]

/-- Packed bitset 74 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask74 : Nat := sunMask% [
  "g244/eefffbfffffffbg15/bbg41/eg18/bg10/affffbbg20/eg19/bfffffffefeg440/ag29/affffffffb",
  "g11/bffbg44/bffefffffbg140/effffffffeg20/eg32/eg47/bg11/bg17/bg90/bg27/bg27/bfffbg55/b",
  "fffffbfffbfffffbg25/bg75/bg129/bfbfffffag16/bffffffeg64/bffffffeg15/bg23/bfffffffffag1",
  "1/bfffffbg11/eg29/ag497/bfffefbfbfffbg29/ag23/efffffbfbg27/bfffffffbg141/eg47/bfffffeg",
  "86/effffffefeg23/effeg24/bfffffffeffbg377/bg11/beg16/ag23/bfffffbg46/bfffffffeg11/bfef",
  "fbg17/ag29/bbfffffffeffeg35/bffefffeg120/"]

/-- Packed bitset 75 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask75 : Nat := sunMask% [
  "g136/bg12/dfffffffffbfffffbg12/bg15/bbdfffffffffbfffffbffdg15/b9dffbg136/eg11/dfffffff",
  "bfffffafffeg23/dg43/afffffeg378/effcfffcffdf89feffaffdfffdf8dg10/bffbffffffffcfffffcdf",
  "cffffffff99fb9g13/8ffcfffff9ffebffag13/ebfaffcdfeff9ffcffcffcffbbffffcg18/bf9ffefffffa",
  "dfcg38/eg17/effeffefdcfffffdffeffeffffffffefdg18/dg11/eg11/dg22/dg24/befffdfeg10/9ffff",
  "8fcg22/9ffffdffffffcg11/dfffbffdg17/effbefeg16/afffffeg11/bg26/bdf9bfffcefffdfeg18/bg3",
  "7/bffebfddfdff9ffd9fdfffffbbefff9dcg21/dfcdfff9fcg26/9dffffffeefffbefbg134/bfbag16/bff",
  "ffefeg17/bfffffffffeg16/bffbg16/bffffefeg31/9dffffffbfffff9fdf9dg10/bfffffbfffffdddfff",
  "dfdfffffffffbfffffffffdfffffff9g155/cfdfcfcdffdfdfffffdfdfdfcfcg23/efffdddg27/cdffffff",
  "efefffefeg253/bbg10/8dfeffcffcff9bcfff8dg16/dffdffcdccff999fffffffffdbffdffbffdfffffff",
  "9dfdffff8fcfefefeg19/dddddg13/dfdfdg19/ddfdffddddfffdg10/ddffdfffffdfffffffddg28/efffb",
  "g11/bfcffdffffffff9g15/bf9ffdffcg17/bfffbg13/cffdg29/effffffffafffbfcffcffffffdfdg11/b",
  "ffbbfffffffeffcg24/9fffffff8ff9g154/dfdfffffffdffdg32/dfffffdfdfffffffffdffddg13/dg152",
  "/aefffdceg10/8ffff9fffffcg18/bg11/dg11/bg22/8cffffeg242/"]

/-- Packed bitset 76 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask76 : Nat := sunMask% [
  "g373/eg19/bfffffffffeg470/affffffffbg11/bffbg17/eg26/bffefffffbffffffbg133/effffffffeg",
  "20/eg32/eg59/befffffeg10/bffffbg36/eg36/eg67/bfffbg67/bfffbg19/bfffffbg32/eg42/bg137/a",
  "g16/bg71/bffffffeg39/bfffffbfffbg11/bfffffbg41/bg159/eg19/eg59/efffffffffeg259/bg23/bf",
  "ffffag23/efffffbfbg27/bfffffffbfeg139/efffbg25/bg15/bfbfffffeg86/eg20/bffbbfffffffeffe",
  "g24/bfffffffeffbg389/beg16/ag29/bg46/bg248/"]

/-- Packed bitset 77 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask77 : Nat := sunMask% [
  "g178/bg53/bg166/bfffeg67/bg402/affffffffbg11/bffbffffffffeg20/bbg13/effefffffbg170/eg9",
  "9/eg15/bfeg71/eg67/bfffbg29/bg67/bg59/bg15/bg154/bg54/bg23/eg39/bfffffbfffbg11/bfffffb",
  "g41/bg533/bfffffbg23/effeg32/bfffffffffeg169/bg15/bfbfffffeg21/bg88/bbfffffffeffeg24/b",
  "fffffffeffbg395/eeg10/affffbg48/bg22/bg248/"]

/-- Packed bitset 78 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask78 : Nat := sunMask% [
  "g165/bg12/bg15/bg36/bbdg151/dg17/eg455/dffffffdfadfeffaffdfffdf9g14/bg15/dfefffffffffd",
  "ffdg13/cffefffffbg26/dfffffbffeffcffeffbfffffcg30/dfeg74/eg11/efdg113/9fdg71/efffffeg2",
  "2/eg11/bg27/dg11/dfeg18/bg43/dfffff9fffdg14/ddg28/9feg26/ddg11/bffbg265/9dffffffbfffff",
  "9fdf9dg30/dg19/dfffffffdg161/eg17/eg69/eg271/cdg10/9fffffbdg16/dg12/dg10/dfffdffbffdg1",
  "7/cfffffeg37/dfdfdg19/ddg32/dg67/bg15/bfbg83/afffffcfffffffffdfdg14/bbg35/9fffffffcg41",
  "0/ag76/bg248/"]

/-- Packed bitset 79 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask79 : Nat := sunMask% [
  "g373/eg29/eg689/effefffffeg53/eg59/beg21/bg36/eg36/efffffeg22/eg11/bg41/eg56/bffebffff",
  "fffbfffbg13/bg30/bfeg35/effffffbg154/bffffffeg17/bg85/bfffffffbfffffbfffbg11/bg209/eg1",
  "7/eg69/eg259/bg11/ag11/bfffffbg29/bfbg16/bg18/bfeg139/efffbg11/bg13/bg15/bfbg41/eg32/e",
  "ffffffffafffbffffeg23/bbg35/bfffffffeg392/ag17/ag76/beg247/"]

/-- Packed bitset 80 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask80 : Nat := sunMask% [
  "g373/eg19/bfffffffefefffffffbg67/effbfbffffffffbbfbffffffffbffbfffffeffffffffag11/bffb",
  "ffbbfbg11/eg17/bffffffffeffffffffbffebg496/effeg59/eg47/affffbfbffffaeffffffffbffbffbf",
  "bbfffbffffbffffffbbffffffbffffbbg10/eg36/efffffaffffabg27/babg13/bg11/bffbbg10/eg56/bf",
  "ffbfffffffbfffbffbffbfbbffffbbg71/bffbg124/bbffffffffbfbag16/bffffbfeg10/bffffffbffbfb",
  "bg63/bg15/bfffffffbfffffbfffag11/bfffffbg13/bg27/eg137/bg11/bbg22/bfffffag17/bg11/bg18",
  "/bg10/efffffffffeg10/bffbg26/affbfffffbfffffbfffffbg17/bg38/bg128/bfffefbfbg15/bg11/bf",
  "ffffag29/bfbg35/bfeg31/bfffbffbffffbg17/bfffbfbbg29/bffbg25/afffbfffffffefffbfffffffbf",
  "ffbfffffbfffffffeg15/bfbg41/eg15/bg25/bbfbbffbbebfbfbfefbbffffffbbffbffbbg34/bbfffffff",
  "eg15/bg364/bg11/aeg16/ag16/bbg11/bg29/bg16/beg11/aafffffffeffabg10/bbffffabg16/bg11/bb",
  "g10/eg38/efffeg120/"]

/-- Packed bitset 81 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask81 : Nat := sunMask% [
  "g493/bg11/bffbg14/ag14/bffbffbg47/bg616/bffffffag17/bg16/bbg11/bg88/bbbg13/bg14/bg72/b",
  "fffffffbfffbfffffbfbfffffbg75/bg136/beg16/bffffbfeg10/bg11/bg64/bg15/bfffffffbfffffbff",
  "fag11/bfffffbg179/bg11/bg23/bfffffag17/bg51/eg247/bfffefbfbg15/bg11/bfffffag29/bfbg35/",
  "bfeg139/eg11/bg35/bg87/bfffbfbfffbg11/bfffffffbg35/bg23/bg376/ag17/bg16/bbg11/bg46/beg",
  "20/effabg10/bbffffbbg16/bg11/bbg49/efffeg120/"]

/-- Packed bitset 82 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask82 : Nat := sunMask% [
  "g373/eg19/bfffffffefeg689/effeg59/eg47/ag11/aeg16/bffffbg36/eg36/efffffefffffbg55/bfff",
  "bg71/bg19/bfffffbg75/bg136/bag16/bffffbfeg22/bbg87/bfffffbfffag11/bfffffbg41/eg179/eg5",
  "9/efffffffffeg247/bfffeg31/bfffffag29/bfbg35/bfeg127/ag11/eg47/bg92/eg20/bffbbg35/bfff",
  "ffffeg380/bg11/aeg16/ag29/bg46/beg20/effabg16/ag29/bbg49/efffeg120/"]

/-- Packed bitset 83 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask83 : Nat := sunMask% [
  "g1093/effeg59/eg59/aeg11/bffffbbfffbg36/eg36/efffffag34/abg40/eg56/bfffbfffffffbfffbff",
  "bffbfbbffffbg75/bg134/bfbg17/bffffbfeg20/bg82/bfffffffbfffffbfffbg11/bg227/eg59/efffff",
  "ffffeg251/eg19/bg11/bfffffag29/bfbg35/bfeg127/eg11/efffbg11/bfffffbg23/bfbg41/eg15/bg3",
  "4/eg68/eg392/ag17/ag29/bg46/beg247/"]

/-- Packed bitset 84 in the quad geo6r07neg y certificate. -/
noncomputable def certificateQuadGeo6R07NegYMask84 : Nat := sunMask% [
  "g1216/ag17/bg29/bg89/bbg28/bg68/bfffbfffffffbfffbfffffbfbfffffbg75/bg136/bg17/bffffbfe",
  "g103/bfffffffbfffffffffbg11/bg19/bg165/bg11/bg23/bfffffag17/bg51/eg40/bg77/bg128/bfffe",
  "g19/bg11/bfffffag29/bfbg35/bfeg31/bfffbg25/bfffbfbg59/afffbfffffffefffbg11/bfffffbg23/",
  "bfbg57/bg496/ag17/bg29/bg29/bg16/beg20/effabg10/bbffffbbg28/bbg49/efffeg120/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R07NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R07NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R07NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R07NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R07NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R07NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R07NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R07NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R07NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R07NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R07NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R07NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R07NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R07NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R07NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R07NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R07NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R07NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R07NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R07NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R07NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R07NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R07NegYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R07NegYMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R07NegYMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R07NegYMask25
private noncomputable def m25 : Nat := (sunMask% ["g3600/"])
private noncomputable def m26 : Nat := certificateQuadGeo6R07NegYMask26
private noncomputable def m27 : Nat := certificateQuadGeo6R07NegYMask27
private noncomputable def m28 : Nat := certificateQuadGeo6R07NegYMask28
private noncomputable def m29 : Nat := (sunMask% ["g3600/"])
private noncomputable def m30 : Nat := (sunMask% ["g3600/"])
private noncomputable def m31 : Nat := certificateQuadGeo6R07NegYMask29
private noncomputable def m32 : Nat := certificateQuadGeo6R07NegYMask30
private noncomputable def m33 : Nat := certificateQuadGeo6R07NegYMask31
private noncomputable def m34 : Nat := certificateQuadGeo6R07NegYMask32
private noncomputable def m35 : Nat := certificateQuadGeo6R07NegYMask33
private noncomputable def m36 : Nat := certificateQuadGeo6R07NegYMask34
private noncomputable def m37 : Nat := certificateQuadGeo6R07NegYMask35
private noncomputable def m38 : Nat := certificateQuadGeo6R07NegYMask36
private noncomputable def m39 : Nat := certificateQuadGeo6R07NegYMask37
private noncomputable def m40 : Nat := certificateQuadGeo6R07NegYMask38
private noncomputable def m41 : Nat := certificateQuadGeo6R07NegYMask39
private noncomputable def m42 : Nat := certificateQuadGeo6R07NegYMask40
private noncomputable def m43 : Nat := certificateQuadGeo6R07NegYMask41
private noncomputable def m43c0 : Nat := certificateQuadGeo6R07NegYMask42
private noncomputable def m44 : Nat := certificateQuadGeo6R07NegYMask43
private noncomputable def m45 : Nat := certificateQuadGeo6R07NegYMask44
private noncomputable def m46 : Nat := certificateQuadGeo6R07NegYMask45
private noncomputable def m47 : Nat := certificateQuadGeo6R07NegYMask46
private noncomputable def m48 : Nat := certificateQuadGeo6R07NegYMask47
private noncomputable def m49 : Nat := certificateQuadGeo6R07NegYMask48
private noncomputable def m50 : Nat := certificateQuadGeo6R07NegYMask49
private noncomputable def m51 : Nat := certificateQuadGeo6R07NegYMask50
private noncomputable def m52 : Nat := certificateQuadGeo6R07NegYMask51
private noncomputable def m53 : Nat := certificateQuadGeo6R07NegYMask52
private noncomputable def m54 : Nat := certificateQuadGeo6R07NegYMask53
private noncomputable def m55 : Nat := certificateQuadGeo6R07NegYMask54
private noncomputable def m56 : Nat := certificateQuadGeo6R07NegYMask55
private noncomputable def m57 : Nat := certificateQuadGeo6R07NegYMask56
private noncomputable def m58 : Nat := certificateQuadGeo6R07NegYMask57
private noncomputable def m59 : Nat := certificateQuadGeo6R07NegYMask58
private noncomputable def m60 : Nat := certificateQuadGeo6R07NegYMask59
private noncomputable def m61 : Nat := certificateQuadGeo6R07NegYMask60
private noncomputable def m62 : Nat := certificateQuadGeo6R07NegYMask61
private noncomputable def m63 : Nat := certificateQuadGeo6R07NegYMask62
private noncomputable def m64 : Nat := certificateQuadGeo6R07NegYMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo6R07NegYMask64
private noncomputable def m65 : Nat := certificateQuadGeo6R07NegYMask65
private noncomputable def m66 : Nat := certificateQuadGeo6R07NegYMask66
private noncomputable def m67 : Nat := certificateQuadGeo6R07NegYMask67
private noncomputable def m68 : Nat := certificateQuadGeo6R07NegYMask68
private noncomputable def m69 : Nat := certificateQuadGeo6R07NegYMask69
private noncomputable def m70 : Nat := certificateQuadGeo6R07NegYMask70
private noncomputable def m71 : Nat := certificateQuadGeo6R07NegYMask71
private noncomputable def m72 : Nat := certificateQuadGeo6R07NegYMask72
private noncomputable def m73 : Nat := certificateQuadGeo6R07NegYMask73
private noncomputable def m74 : Nat := certificateQuadGeo6R07NegYMask74
private noncomputable def m75 : Nat := certificateQuadGeo6R07NegYMask75
private noncomputable def m76 : Nat := certificateQuadGeo6R07NegYMask76
private noncomputable def m77 : Nat := certificateQuadGeo6R07NegYMask77
private noncomputable def m78 : Nat := certificateQuadGeo6R07NegYMask78
private noncomputable def m79 : Nat := certificateQuadGeo6R07NegYMask79
private noncomputable def m80 : Nat := certificateQuadGeo6R07NegYMask80
private noncomputable def m81 : Nat := certificateQuadGeo6R07NegYMask81
private noncomputable def m82 : Nat := certificateQuadGeo6R07NegYMask82
private noncomputable def m83 : Nat := certificateQuadGeo6R07NegYMask83
private noncomputable def m84 : Nat := certificateQuadGeo6R07NegYMask84

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [12, 9117, 52897, 27463, 22278, 34172, 102355, 164250, 80350, 246907, 80237, 126997, 9194,
    75630, 82095, 22653, 29952, 63264, 231395, 219421, 75793, 54351, 89200, 232, 9384, 22863,
    127239, 40879, 33641, 28016, 225686, 261608, 104145, 85872, 303, 22607, 37255, 111543, 111535,
    103437, 235931, 55070, 387, 75776, 130027, 75745, 251505, 41075, 51094, 23018, 50988, 83171,
    137168, 134051, 86824, 41013, 131649, 86289, 54356, 183159, 63894, 214975, 31191, 257043, 514,
    31273, 134590, 76222, 164010, 104335, 184874, 267341, 211764, 258527, 103396, 38568, 1305,
    145527, 240185, 219522, 50964, 164510, 175437, 64239, 309302, 117808, 103421, 214249, 33687,
    41332, 120212, 191335, 109666, 225906, 76175, 51052, 131148, 223612, 134640, 35346, 49580,
    35572, 91693, 63762, 40450, 164646, 48352, 120627, 37893, 24288, 114343, 56094, 80392, 38918,
    23839, 197349, 251602, 10848, 84078, 80813, 224316, 241168, 83538, 64040, 92078, 131106,
    80610, 243124, 238031, 77291, 184676, 285155, 92173, 173772, 241569, 261863, 322988, 147299,
    226208, 51845, 272982, 57005, 265376, 10015, 28765, 160558, 89606, 11468, 253158, 219757,
    93549, 138365, 101458, 242226, 294863, 4366, 242255, 24366, 28864, 56715, 23985, 172850,
    77297, 84135, 241262, 54083, 165343, 2474, 77342, 121305, 170701, 65897, 2600, 92770, 173435,
    35766, 120854, 31730, 12376, 297395, 226521, 38786, 236193, 155743, 153309, 166105, 28214,
    225103, 282998, 166130, 247362, 175686, 54621, 57018, 241616, 156564, 159219, 189056, 105213,
    115127, 238302, 118293, 43506, 119241, 114668, 48622, 68073, 283116, 219852, 165766, 51568,
    35412, 122599, 83982, 82686, 183662, 165042, 172841, 165019, 247173, 242116, 12535, 250493,
    66655, 14241, 226847, 114460, 159133, 77528, 121633, 156158, 241315, 130525, 189105, 286905,
    14525, 195463, 38045, 32410, 223685, 203162, 183334, 222472, 231516, 67951, 58957, 215879,
    241350, 156252, 138660, 165653, 262340, 36080, 223451, 3002, 39563, 209373, 123026, 115329,
    42732, 166411, 49733, 122469, 275133, 89819, 121833, 135320, 121864, 231835, 88775, 152248,
    32498, 41920, 173932, 198067, 84317, 339816, 170822, 81510, 215924, 165831, 177147, 34408,
    122717, 106631, 156468, 123250, 189178, 115471, 211409, 265296, 90340, 68846, 57522, 66385,
    15082, 213760, 226975, 115593, 57551, 24163, 276452, 241193, 232972, 13127, 152783, 12561,
    283077, 222372, 188721, 241296, 293888, 114513, 4384, 186208, 84221, 161681, 80721, 133758,
    67739, 67773, 57374, 122305, 3742, 226596, 191924, 144790, 138564, 25638, 267623, 115300,
    209335, 51528, 3883, 42539, 225024, 209144, 58504, 106285, 36389, 165709, 283100, 4695,
    123023, 67022, 3020, 3046, 232185, 24751, 156428, 215947, 200966, 222067, 200435, 24883,
    106762, 112969, 15046, 84384, 58592, 173657, 156006, 68469, 202736, 271240, 58673, 24242,
    115008, 106858, 236127, 242399, 106887, 203894, 160747, 278891, 160778, 296741, 320277,
    106978, 78909, 311949, 265449, 303970, 238524, 205743, 349357, 235566, 340635, 148511, 111741,
    242160, 309611, 241797, 69498, 222757, 186454, 148578, 5104, 340739, 342051, 237396, 44036,
    322052, 148638, 285558, 363153, 224112, 343917, 343096, 238596, 178154, 167159, 216548,
    207890, 318596, 52874, 216619, 204251, 221925, 227424, 16434, 209850, 159992, 359729, 291284,
    139737, 334441, 116634, 216718, 224230, 214001, 116695, 212260, 344246, 244468, 94585, 263888,
    263963, 70476, 342143, 91273, 295404, 149322, 162873, 90706, 306524, 54209, 44645, 5745,
    358705]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [79095, 227886, 44668, 363071, 334295, 357008, 139949, 94874, 197088, 331312, 244628, 52881,
    326650, 326662, 117043, 305080, 232201, 178682, 95034, 283174, 319975, 304180, 309890, 326007,
    222864, 283199, 313663, 264082, 186868, 303438, 264148, 129762, 71031, 230153, 45210, 193401,
    231067, 257508, 353752, 149754, 6634, 17604, 283331, 342494, 222937, 259450, 230200, 71607,
    335362, 295593, 341271, 312740, 268446, 283350, 270689, 225379, 178934, 283365, 123913,
    289607, 130641, 299902, 172018, 305431, 157779, 283397, 214559, 140524, 209921, 358019,
    344555, 283430, 145151, 191321, 283449, 283465, 45831, 217616, 145182, 283498, 45866, 239226,
    45881, 72312, 72323, 337199, 163862, 233875, 145452, 304991, 323806, 264341, 60421, 189637,
    124789, 72693, 136402, 283670, 294820, 362837, 228803, 334940, 249905, 311585, 72784, 283711,
    326135, 286115, 200558, 241434, 345217, 290355, 283797, 158413, 8165, 8205, 232460, 241644,
    224150, 348834, 283814, 158445, 61353, 332418, 241887, 161523, 344641, 254916, 283846, 283861,
    8462, 73060, 323892, 322555, 355154, 46755, 46781, 135763, 144196, 73137, 125433, 245713,
    130750, 218158, 283910, 214778, 205043, 347031, 141390, 218206, 229133, 362086, 302327,
    283989, 284507, 205112, 232317, 150939, 49192, 47009, 278929, 19869, 125732, 125750, 145303,
    280948, 330868, 158728, 240947, 284010, 218398, 284058, 284079, 284080, 73596, 284115, 37799,
    158776, 305988, 350856, 351295, 245988, 284140, 213214, 194432, 314262, 73663, 256823, 47304,
    347341, 175052, 260236]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [54780, 22321, 40284, 257015, 40258, 75394, 27486, 37554, 127019, 126982, 22338, 30948, 81,
    202231, 48186, 34206, 224846, 22779, 201529, 28105, 52556, 9401, 127046, 30977, 40918, 91454,
    164290, 222133, 99554, 75558, 22828, 63399, 27698, 23203, 113779, 86260, 40946, 184, 22948,
    9945, 175, 119929, 136145, 91537, 197677, 275752, 109567, 31088, 120159, 38527, 75667, 225670,
    230668, 170044, 56176, 35677, 303387, 129403, 188631, 101413, 27897, 34491, 11009, 10755,
    172719, 136208, 160939, 219548, 10336, 127584, 960, 214905, 50231, 63618, 120726, 127707,
    50303, 287112, 85867, 28054, 49893, 55601, 243060, 215141, 10207, 100949, 248900, 152020,
    10214, 153582, 170389, 41229, 173364, 261832, 203859, 24026, 134926, 86320, 28118, 100860,
    221776, 23371, 113795, 50277, 242213, 136897, 76126, 104467, 23282, 203601, 215258, 191658,
    226327, 303266, 164936, 76943, 39276, 78182, 131986, 25503, 289241, 234927, 200912, 147539,
    98906, 100053, 90334, 115534, 92491, 35049, 94071, 154431, 220373, 28704, 88866, 55723, 98576,
    171015, 55993, 41323, 89563, 91932, 82226, 41401, 170518, 64783, 92028, 64811, 114180, 226229,
    85449, 164888, 302188, 309687, 165284, 279800, 101156, 134216, 81168, 24378, 57652, 25154,
    147251, 162528, 282979, 258728, 102935, 242316, 153004, 242320, 176824, 181690, 185635,
    232813, 128231, 206436, 13186, 293628, 58075, 106018, 247506, 98878, 12602, 58142, 152940,
    121654, 143212, 105382, 67778, 211081, 88711, 154179, 43838, 101314, 166382, 94215, 58528,
    37465, 93241, 203709, 211693, 12806, 24767, 225935, 317287, 191771, 238246, 114906, 113905,
    39727, 24956, 132196, 121903, 154436, 249543, 296453, 192472, 327592, 207703, 233101, 177832,
    222698, 103047, 212045, 227701, 216822, 220589, 291447, 157258, 295048, 184006, 59194, 186861,
    239129, 232262, 244958, 332143, 124282, 355134, 152485, 327443, 158337, 124979, 349871, 8114,
    295911, 125214, 8336, 252174, 145794, 290124, 325166, 237715, 282726]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [35268, 29835, 48195, 9149, 31027, 27931, 40328, 75457, 83102, 9503, 375, 9801, 10166, 9205,
    63381, 318455, 35708, 98399, 48160, 55002, 267320, 90957, 23046, 111128, 76497, 272834, 2674,
    10045, 112097, 222192, 112564, 37320, 158903, 275265, 1117, 77166, 50932, 252664, 104950,
    112257, 42043, 2299, 256909, 11609, 188783, 284180, 93675, 112585, 226676, 156443, 67363,
    52140, 3111, 276367, 159657, 292147, 194354, 218374]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [22307, 29835, 49471, 31027, 160451, 40328, 63210, 9801, 219512, 55000, 63381, 144696, 267320,
    90957, 10166, 88416, 77166, 76497, 263240, 38152, 197937, 27577, 37234, 1117, 111128, 112097,
    31645, 222192, 30354, 136760, 33520, 37320, 158903, 80489, 50932, 23046, 10045, 323547,
    114232, 171085, 12264, 11609, 284180, 284323, 58162, 3778, 161824, 153015, 156443, 15018,
    77070, 89903, 43023, 78810, 159657, 94424, 227605, 237455, 223098, 194354, 218374]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [37175, 82041, 37839, 49471, 75457, 31062, 88416, 63381, 144696, 90957, 119868, 55002, 120422,
    272834, 197937, 2674, 27577, 37234, 80489, 31617, 38152, 114232, 200983, 136760, 22703,
    158903, 23046, 23858, 112257, 115109, 32603, 94424, 227605, 60585]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [37175, 35268, 27453, 9149, 22508, 27931, 375, 242830, 10166, 34910, 75457, 13027, 98399,
    119868, 90957, 77166, 23046, 112097, 272834, 75453, 9205, 158903, 50841, 10045, 38152, 154111,
    200983, 48160, 37234, 1117, 23858, 51721, 77969, 112257, 188783, 251674, 112585, 290892,
    163527, 102760, 128469, 52140, 3111, 276367, 32603, 296470, 94424, 227605, 292147, 194354,
    218374]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [37175, 37187, 257015, 27486, 49471, 22569, 22338, 160451, 27698, 114052, 184, 232090, 201529,
    28105, 222133, 9217, 48186, 222125, 63381, 30977, 31027, 91470, 214917, 63399, 281744, 86262,
    51081, 9801, 219512, 152982, 129423, 188599, 55278, 91454, 243003, 170044, 129395, 37234,
    27577, 40918, 27722, 90957, 10288, 55000, 63420, 230668, 10674, 38152, 109567, 31088, 164290,
    50231, 158903, 54005, 86892, 144696, 55304, 31645, 75558, 49594, 113779, 159313, 164667,
    83557, 35623, 252543, 37320, 2136, 28054, 215141, 91849, 152020, 214905, 31108, 1013, 82315,
    55631, 230892, 54586, 114232, 237293, 80489, 51107, 10207, 10214, 41401, 137590, 92028,
    183211, 191658, 43108, 173364, 309687, 165284, 210056, 203859, 76943, 231446, 11686, 231743,
    24026, 103913, 80778, 171015, 120422, 248900, 1244, 41327, 89563, 136897, 111128, 226229,
    215222, 92572, 92593, 311880, 184659, 176453, 185899, 164957, 39222, 230019, 39276, 131986,
    147539, 211081, 54149, 94215, 230106, 93241, 100053, 225935, 175477, 153015, 115534, 35049,
    136760, 15018, 15542, 113004, 50043, 86320, 51299, 28135, 101094, 243060, 49654, 104459,
    64488, 1219, 1275, 23282, 49973, 41530, 161286, 349946, 232046, 120694, 23777, 241264, 138023,
    66590, 129597, 258728, 247415, 78182, 188985, 57984, 181690, 25503, 289241, 306177, 153484,
    13186, 227007, 25575, 247506, 185969, 115109, 152940, 121654, 58162, 177307, 58190, 122207,
    192298, 14390, 51914, 42461, 248926, 58215, 279832, 52603, 92388, 147984, 67778, 83884, 87533,
    238121, 226448, 177539, 243636, 132075, 210218, 42550, 66954, 303769, 171446, 128502, 171467,
    209356, 131865, 224215, 83962, 232952, 209214, 203701, 309720, 161824, 90334, 13958, 114950,
    176712, 133836, 154431, 89874, 77070, 24956, 94126, 25959, 185829, 78810, 49012, 154436,
    159692, 94261, 154487, 327592, 184945, 94374, 340449, 139130, 306283, 335527, 203986, 233097,
    181957, 209439, 115976, 222745, 273078, 329204, 212075, 69607, 49043, 181979, 244292, 44227,
    174096, 343927, 257735, 167254, 225954, 16599, 178361, 342916, 149359, 220589, 326635, 107758,
    332382, 304429, 103257, 200495, 245363, 264320, 355134, 235341, 248274, 362942, 72914, 287136,
    29576, 204950, 242540, 8336, 187601, 303211, 358323]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [22321, 22307, 127019, 22432, 75394, 22779, 202231, 9301, 29835, 34206, 235655, 225668, 101413,
    172719, 56176, 22828, 163396, 9708, 160937, 40946, 267320, 222192, 77951, 31309, 49893,
    112097, 50303, 197677, 237910, 175, 88416, 52556, 29856, 120726, 136208, 55601, 41200, 112094,
    224197, 85542, 127584, 28832, 222527, 63618, 160589, 77166, 28118, 50932, 215178, 113795,
    76126, 10045, 248707, 82369, 80603, 64811, 114180, 323547, 164888, 302188, 11207, 102935,
    226890, 154179, 3778, 68053, 147654, 211693, 84329, 24767, 113905, 94071, 89903, 43023, 24198,
    296453, 329923, 263745, 119402, 186541, 237455, 178632, 8114, 306906, 282726]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [54780, 22307, 22432, 29835, 82041, 103804, 48229, 27653, 111272, 75593, 296680, 30972, 34206,
    225668, 56176, 151919, 136881, 172719, 101413, 9467, 222192, 175, 31430, 112069, 31329, 30194,
    88416, 63618, 77166, 51291, 85867, 160937, 1145, 41200, 112094, 276269, 11155, 147034, 51663,
    31807, 80400, 50932, 101393, 104961, 101111, 32189, 76126, 56054, 82369, 154082, 232646,
    114180, 323547, 89619, 309676, 42052, 51246, 226380, 92996, 226890, 3778, 210651, 159557,
    36101, 105792, 94071, 25022, 24198, 14167, 329923, 265819, 336507, 361945, 223845, 263651,
    167706, 157241, 178632, 282583, 306906]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [54780, 22307, 22432, 31062, 82041, 48229, 163215, 111272, 75593, 296680, 30972, 81, 127320,
    40946, 136881, 9467, 101413, 98388, 104775, 234842, 31430, 31309, 49893, 31329, 104541, 30194,
    31617, 88416, 1374, 55601, 181373, 275111, 11155, 109904, 76908, 134926, 51663, 28118, 80400,
    50932, 101393, 56054, 80603, 31827, 89619, 164888, 302188, 173357, 56884, 122133, 32000, 3778,
    42513, 58972, 159557, 25022, 14167, 43962, 361945, 263651, 285583, 70068, 167706, 44733,
    282583, 284797, 155048]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [22321, 54780, 126982, 37839, 202231, 82041, 81, 163215, 31062, 22779, 99554, 40258, 34206,
    101413, 56176, 22828, 40946, 91537, 1317, 151919, 9945, 30948, 49893, 30194, 31617, 197677,
    88416, 236167, 120726, 55601, 82226, 50303, 64811, 11155, 121370, 175, 85836, 63618, 76126,
    214375, 114180, 3251, 89619, 164888, 302188, 154179, 166382, 211693, 25022, 296453, 361945,
    167706, 178632, 196469, 60585, 356787, 351762, 8114, 33179, 282726]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [37175, 54780, 82041, 27486, 75457, 49471, 37839, 126982, 75453, 22338, 163215, 81, 31062,
    22828, 88416, 119868, 34207, 230858, 75595, 48186, 48229, 119929, 119912, 51085, 40946, 85836,
    111876, 257829, 111852, 27577, 197618, 22948, 55002, 90957, 38324, 55304, 64645, 38152,
    129395, 113779, 252543, 9467, 120013, 120422, 236167, 98599, 31617, 48342, 159313, 134926,
    100816, 152020, 30204, 134616, 102427, 184659, 191658, 114232, 252422, 56880, 88866, 2136,
    101094, 49893, 136897, 91849, 80603, 185847, 112363, 164888, 302188, 173357, 165284, 237293,
    51823, 54435, 284415, 86320, 80489, 55617, 113795, 1244, 37588, 127707, 54586, 137590, 11424,
    64811, 311112, 43139, 243437, 231446, 243449, 39276, 249092, 56989, 195426, 15271, 93309,
    115534, 132570, 92491, 35049, 136760, 122816, 57589, 284590, 225853, 51299, 103913, 104459,
    242213, 31827, 3251, 89619, 160958, 335218, 215222, 211298, 101480, 161624, 132334, 251674,
    66061, 58741, 190147, 252997, 114430, 122133, 12653, 177307, 14390, 250498, 42461, 248926,
    232837, 42483, 52603, 58828, 247587, 83884, 238121, 132075, 313350, 122372, 29253, 32480,
    105670, 327538, 156458, 112930, 226714, 290487, 115548, 67376, 68886, 201008, 94126, 121903,
    185829, 135373, 170971, 247667, 112506, 49012, 154436, 273042, 184945, 209439, 223839, 43962,
    287444, 328374, 238623, 207879, 44227, 70068, 16599, 154682, 328027, 352533, 362921, 149359,
    227841, 167706, 186647, 82846, 17086, 44733, 107758, 149480, 44766, 332382, 81778, 254057,
    145279, 269005, 353312, 72914, 358219, 172218, 135810, 187780, 155048, 205843, 61849, 27042]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [22321, 257015, 40258, 160451, 202231, 28105, 114052, 232090, 63381, 27698, 9945, 222133,
    242830, 31088, 86262, 256862, 243003, 170044, 144696, 30977, 151919, 63178, 31108, 83300,
    164667, 1317, 109567, 63420, 164290, 50231, 55601, 82226, 50303, 65819, 203859, 230019, 24026,
    289241, 100053, 225935, 75558, 214905, 103503, 80304, 120726, 28135, 101413, 100860, 23858,
    248900, 10214, 41401, 114180, 92572, 112257, 120990, 66590, 129597, 258728, 25503, 25575,
    247506, 289258, 279832, 287320, 154179, 166382, 94215, 114950, 39727, 296453, 342916, 326635,
    179260, 351766, 125177]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [257015, 160451, 22569, 9217, 232090, 114052, 34188, 91470, 63381, 222125, 214905, 129423,
    86262, 127320, 31430, 55278, 98388, 50231, 170044, 86853, 144696, 30977, 31108, 230664, 80400,
    164667, 55601, 93581, 109567, 164290, 104775, 50932, 170531, 155655, 76908, 203859, 230019,
    24026, 225935, 75558, 63420, 1013, 120726, 28135, 248900, 10214, 56054, 226047, 41401, 54005,
    30336, 92572, 176453, 57787, 11686, 129597, 258728, 181690, 25458, 306177, 147529, 25575,
    247506, 51914, 210689, 58215, 279832, 42513, 243636, 32064, 114950, 227106, 329187, 273078,
    329204, 342916, 326635, 248193, 311610, 331106]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [22321, 27438, 22374, 160451, 22569, 50794, 34188, 105, 232090, 9945, 27904, 222132, 23104,
    31430, 252628, 91487, 50900, 98388, 54907, 83114, 170044, 258177, 63182, 22611, 230664, 1203,
    23858, 258533, 127320, 129423, 276146, 104775, 3225, 23722, 155655, 53080, 65819, 129597,
    174006, 23598, 83330, 56054, 226047, 35362, 82501, 184861, 170531, 11474, 92572, 161286,
    176453, 2014, 257589, 57787, 11686, 120990, 190206, 83689, 237300, 240836, 289258, 51914,
    210689, 58215, 66291, 225792, 300246, 347645, 177756, 353412, 351766, 312452, 347079, 288387,
    284992, 310328]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [22321, 27438, 40258, 22374, 202231, 119848, 50794, 34188, 105, 164290, 222132, 9281, 27904,
    9945, 52735, 214905, 206029, 91487, 252628, 98388, 83114, 82100, 22611, 63182, 31088, 50231,
    287225, 23858, 100788, 226536, 75558, 127320, 276146, 230664, 160924, 3225, 164667, 55601,
    818, 50303, 10383, 65819, 225935, 109567, 83300, 120726, 23658, 100860, 23598, 63827, 23722,
    64761, 170531, 53080, 170682, 131947, 57787, 120990, 240836, 247506, 289258, 232638, 210703,
    110148, 2825, 102242, 90214, 101314, 225792, 202734, 39727, 68938, 273078, 186692, 351766,
    347079, 310328, 282726]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [37175, 54780, 22321, 40258, 37554, 27486, 75457, 91360, 126982, 22338, 163215, 202231, 75453,
    22508, 81, 224846, 82100, 230858, 34206, 119848, 48186, 22828, 164290, 40946, 214905, 52735,
    219512, 9945, 63178, 48160, 119868, 50303, 119929, 91487, 109567, 91454, 9401, 34842, 262242,
    22948, 90957, 129403, 151919, 31088, 188631, 236167, 230668, 100788, 1317, 252543, 242830,
    120013, 103503, 120726, 164667, 31617, 190020, 120307, 38152, 23203, 38324, 50231, 83300,
    28054, 231442, 75558, 83317, 63877, 3225, 49893, 55601, 23858, 63827, 127707, 91743, 82226,
    10383, 87122, 311880, 314642, 65819, 287112, 2672, 284858, 232426, 24026, 134926, 80489,
    56150, 113795, 100949, 38931, 170389, 80603, 64811, 154111, 302188, 191658, 261832, 131947,
    284415, 289241, 81379, 67778, 132135, 115534, 92491, 32603, 86320, 28118, 80304, 88866, 55993,
    242213, 153582, 41401, 64783, 203843, 51721, 226292, 183211, 156552, 114180, 3251, 311112,
    51406, 112257, 164888, 42043, 53080, 11556, 165284, 252422, 28938, 120990, 249092, 56989,
    251674, 25503, 58741, 184160, 232813, 128227, 293628, 106018, 240836, 115083, 147850, 247506,
    289258, 42483, 66887, 102760, 101314, 166382, 94215, 203709, 211693, 225935, 105670, 284864,
    327538, 93309, 284890, 77718, 287352, 225792, 68886, 24912, 276367, 113905, 39727, 94126,
    297525, 285053, 121899, 58656, 170963, 159773, 296470, 205712, 69112, 328680, 238439, 342284,
    356594, 209439, 227605, 167509, 301717, 352533, 227841, 220589, 291447, 227863, 329405, 17086,
    107698, 118717, 309886, 152485, 309330, 351766, 353505, 125177, 286300, 282726]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [22374, 30935, 35268, 75394, 9149, 27931, 127019, 27453, 257015, 170044, 82115, 34910, 222133,
    136145, 27698, 52556, 91537, 172719, 56190, 99957, 31642, 98399, 86260, 158937, 50841, 51652,
    10044, 170518, 964, 170805, 28105, 76753, 23658, 98576, 303387, 10755, 197000, 184659, 131986,
    102937, 258745, 243534, 290892, 163527, 128469, 58528, 35049, 202730, 154436, 207703, 156904,
    117066, 179260, 179507, 285068]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [75394, 127019, 37839, 99554, 88416, 257015, 31062, 85836, 52556, 222133, 49471, 27698, 55002,
    113779, 86262, 136208, 203601, 136145, 170044, 101413, 243060, 120422, 10755, 960, 203859,
    30977, 28105, 173357, 114232, 35049, 175, 63618, 98576, 136897, 170518, 303387, 184659,
    272834, 39276, 78182, 163527, 163101, 279832, 287320, 58528, 100053, 156458, 49008, 154436,
    94424, 103047, 297984, 227701, 342916, 326635, 295048, 117066, 196469, 179260, 315727]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [22374, 30935, 27931, 37839, 27453, 105, 222132, 9432, 82115, 22611, 206029, 49471, 64645,
    129380, 83114, 55002, 113779, 158937, 2136, 252628, 31642, 964, 276146, 50841, 160924, 23722,
    243437, 39276, 170805, 75595, 105077, 136897, 10044, 222199, 64761, 165148, 184659, 226536,
    90214, 101389, 192371, 165896, 35049, 202734, 53257, 138983, 156904, 149359, 94835, 117066,
    358219, 347079, 8783]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [22374, 30935, 35268, 214798, 27453, 31087, 137162, 105, 222133, 82115, 153143, 52556, 129380,
    172731, 158937, 64210, 83114, 9541, 206316, 31642, 98399, 136145, 246948, 276146, 63628,
    51652, 964, 66590, 131986, 290892, 170805, 33562, 28105, 160589, 76753, 98576, 100961, 10044,
    222199, 64761, 11424, 165148, 184659, 271165, 243534, 163527, 58528, 257389, 192371, 148220,
    165896, 202734, 53257, 106847, 138983, 34597, 156904, 149359, 94835, 6017, 117066, 196469,
    179507, 179603, 358219, 347079, 8783]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [37175, 54780, 82041, 158849, 126997, 48146, 75593, 54907, 143036, 27577, 40879, 232090, 75630,
    82093, 160451, 22508, 231395, 82215, 83151, 98388, 222125, 48229, 75702, 103437, 48316,
    104142, 75745, 129423, 109578, 9467, 55000, 31108, 51102, 143044, 278673, 302053, 170044,
    281736, 63469, 257829, 104183, 296680, 230664, 31430, 137207, 188599, 242942, 318932, 111075,
    38610, 181373, 250797, 176314, 196366, 85380, 86709, 80502, 275111, 38152, 10397, 234872,
    1244, 51020, 83432, 164621, 164510, 91714, 170134, 214089, 104311, 285125, 215134, 22977,
    34456, 98599, 164646, 54594, 38570, 55963, 40450, 1219, 23858, 76662, 111598, 10610, 104541,
    152020, 54005, 309630, 10820, 31690, 10848, 91849, 219929, 83538, 64040, 80489, 101111, 63779,
    51068, 51160, 76127, 30194, 188687, 188698, 1305, 104459, 56054, 1013, 77951, 252671, 101393,
    27742, 111554, 112094, 50932, 75892, 242213, 28135, 56161, 129466, 91932, 170531, 159055,
    99727, 185847, 138365, 65174, 101458, 161286, 176453, 42052, 42075, 242241, 65721, 237293,
    210056, 2035, 40356, 279751, 284415, 236237, 65000, 114333, 11912, 42340, 28564, 30264,
    252729, 133667, 235785, 24067, 77450, 49975, 77229, 197778, 109900, 137630, 335218, 311880,
    232606, 189928, 117966, 336808, 104649, 65897, 231446, 39222, 128086, 175684, 2592, 11686,
    161624, 230019, 39268, 241569, 322978, 147299, 57832, 56884, 293851, 163232, 165394, 247415,
    78182, 188985, 104846, 166234, 285184, 240361, 12018, 325559, 236892, 83852, 243201, 137590,
    89619, 51189, 224069, 89655, 215306, 161731, 76908, 120694, 68480, 191828, 243449, 241264,
    28997, 226380, 181494, 145830, 131106, 129615, 49692, 11859, 56594, 192121, 175698, 57942,
    284515, 247173, 12535, 177252, 122889, 147529, 115109, 67703, 152140, 32314, 43286, 14390,
    68504, 101718, 190274, 51983, 14567, 32000, 251628, 81442, 105411, 42513, 132044, 240421,
    25690, 220203, 68036, 115313, 177633, 200420, 221501, 32480, 175620, 207308, 92438, 323399,
    106631, 288991, 43692, 285235, 92467, 265296, 236794, 59060, 136760, 323068, 211452, 113004,
    39125, 198124, 114981, 82301, 67598, 112506, 106858, 54632, 285155, 78151, 188805, 56496,
    170731, 134952, 185555, 121561, 198166, 284327, 25458, 147820, 163555, 14241, 57217, 130066,
    89688, 153612, 114460, 105173, 185969, 58123, 295128, 36245, 58142, 58162, 177307, 122207,
    110041, 250498, 42461, 105312, 226561, 250519, 110069, 209301, 176598, 266111, 315207, 92388,
    15420, 58375, 68530, 131412, 216185, 83884, 175739, 54149, 88743, 58447, 94192, 50468, 28305,
    3883, 67972, 3892, 68005, 119241, 152167, 190318, 173944, 191771, 170907, 32541, 123239,
    215947, 175830, 231225, 285226, 189178, 50021, 112930, 24883, 25891, 211409, 13958, 181629,
    39649, 248806, 122805, 4755, 3104, 130573, 161330, 33819, 174006, 173659, 156006, 43772,
    25959, 185829, 135373, 77896, 53531, 293222, 28691, 77911, 247667, 137601, 200872, 181662,
    15181, 66700, 156158, 156174, 189105, 92322, 85473, 247556, 42471, 58215, 232837, 243620,
    58504, 29279, 30278, 331892, 138815, 105792, 137918, 303859, 226975, 195539, 77815, 57576,
    25975, 170971, 181901, 118481, 49008, 318254, 160731, 227044, 192423, 330360, 159719, 197024,
    291044, 327592, 354987, 227106, 69202, 94374, 265818, 159839, 115818, 306283, 349332, 318535,
    285370, 216304, 227184, 69361, 119324, 15796, 241797, 362990, 275949, 307638, 115976, 222745,
    107141, 148578, 279950, 116032, 157018, 94534, 233171, 37761, 190475, 210282, 90575, 107203,
    263651]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [306318, 285558, 285583, 237411, 257127, 88789, 261000, 346216, 308935, 118557, 266859, 356013,
    346228, 178082, 224112, 69860, 266322, 116352, 357044, 110549, 359223, 236139, 44227, 70091,
    16637, 346586, 287613, 291364, 253944, 116788, 193119, 253997, 348693, 193137, 342113, 360162,
    360984, 186609, 342380, 342916, 149359, 167706, 90706, 357170, 306520, 70563, 54209, 44645,
    5759, 157241, 149443, 17082, 167761, 161424, 90723, 333583, 107739, 107758, 331312, 81778,
    326648, 297245, 244653, 228009, 319220, 44791, 282583, 217010, 314998, 103257, 200495, 187391,
    152958, 140859, 196469, 286026, 359547, 335753, 72650, 72667, 18686, 235341, 286074, 150461,
    187531, 83003, 283686, 293414, 317757, 286092, 212887, 153523, 286115, 286134, 269023, 330322,
    79611, 60863, 214309, 245610, 271979, 361973, 283764, 346356, 239313, 254844, 81894, 96537,
    314206, 217954, 354513, 235877, 228883, 286202, 280797, 200605, 254874, 218036, 241465,
    330049, 125264, 286249, 286265, 150894, 353185, 286272, 290052, 286316, 252146, 150907,
    305681, 47009, 278929, 179970, 125767, 267292, 358928, 172409, 286421, 239609, 282890, 49246,
    284986, 237493, 292559, 303227, 317900, 169269, 53819, 97320, 301849, 360766, 255191, 27038,
    237005, 8952, 169314, 187842, 213242, 277607, 286437, 144086, 340658, 182725, 99411, 276045,
    255218, 229340, 200624, 99437, 130886, 129814, 199388, 188034, 231351, 199401, 203063, 239766,
    199415, 327847, 230944, 351476, 359753, 108140, 142049, 286559, 200641, 321275, 344196,
    229513, 74343, 108222, 360950, 108238, 231619, 328499, 196702, 232344, 34097, 97731, 180564,
    250903, 20840, 200679, 21001, 282353, 108469, 126257, 231014, 286577, 356241, 318129, 334196,
    272184, 199659, 356232, 108616, 246483, 211615, 286623, 85129, 286624, 347935, 328160, 21759,
    175187, 255752, 109119, 343674, 349803, 99477, 225982, 286714, 277898, 195040, 286757, 286783,
    219249, 293563, 113570, 221308, 47903, 353688, 339672, 240086, 336075, 47965, 270270, 62834,
    169856, 185040, 360854, 188501, 325491, 126850, 344336, 363413, 342031, 347952, 195237, 75328,
    358962, 343719, 310767, 363350]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [12, 22307, 27459, 257015, 22276, 40787, 22569, 163215, 246907, 22432, 29878, 80237, 80350,
    129395, 164250, 9217, 27653, 48186, 114052, 49471, 201529, 225668, 41075, 152982, 22653,
    23018, 183157, 127239, 111272, 41013, 30977, 158901, 214975, 63264, 100697, 29952, 41067,
    119833, 104145, 90957, 30972, 49594, 63381, 85430, 75776, 261608, 85872, 86262, 111543, 41401,
    54586, 877, 241155, 49621, 158883, 33641, 38325, 225686, 28052, 104335, 184874, 144696,
    223612, 131698, 252543, 111535, 103396, 31807, 80400, 120627, 63979, 219658, 104241, 83557,
    102824, 232506, 164290, 51291, 38918, 120422, 131148, 77212, 155655, 114232, 100587, 2580,
    57005, 55056, 159313, 134590, 10011, 23839, 32189, 112069, 31329, 1501, 111988, 31645, 64754,
    275325, 35864, 160958, 184659, 41530, 43108, 309676, 164957, 92173, 247377, 197821, 84221,
    232905, 37410, 183334, 309533, 114668, 86320, 2136, 225853, 55950, 103913, 1145, 51107,
    104961, 91677, 22842, 64488, 230892, 111128, 1275, 35572, 170366, 309302, 91877, 81077,
    160558, 226243, 42031, 203859, 76943, 261845, 51246, 173772, 11709, 261863, 306086, 231743,
    129597, 83689, 51845, 272982, 241616, 131986, 251675, 242315, 135108, 284220, 25575, 231477,
    130525, 238302, 135184, 105310, 81408, 33972, 51922, 80721, 279832, 93104, 144790, 147984,
    145982, 338077, 3778, 249489, 210651, 195374, 43520, 115284, 132075, 232767, 36389, 159557,
    138660, 42849, 161824, 177091, 106584, 177125, 198067, 123188, 35049, 114950, 106793, 176712,
    15082, 276440, 24956, 121875, 50043, 68469, 271240, 4785, 24198, 24242, 78810, 14167, 82489,
    242399, 159692, 243940, 160747, 94261, 273042, 184945, 238524, 43920, 69498, 5104, 329204,
    44036, 322052, 309209, 207878, 225954, 210662, 337885, 320842, 149276, 326633, 171967, 186713,
    335622, 332382, 72914, 232460, 204950, 284797, 242540, 232317, 292420, 288372, 218339, 88096,
    37799, 97272, 350856, 284140]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [38271, 50686, 29835, 27486, 50829, 55157, 34172, 9484, 130027, 89709, 56176, 109567, 82369,
    82432, 170701, 247362, 56494, 67778, 110175, 3858, 25783, 15542, 138349, 150939]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [9058]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [38271, 47, 9262, 22363, 50686, 219411, 76011, 50829, 55157, 81, 85836, 34233, 89709, 40946,
    98434, 77161, 89529, 1314, 127582, 66574, 57787, 143232, 94126, 159650, 305152, 155048]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [38271, 47, 9262, 27486, 219411, 55157, 81, 85836, 34172, 109567, 40946, 55617, 111579, 247362,
    57787, 92770, 56494, 222461, 110175, 68886, 15542, 94126, 155048, 158776]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [38271, 12, 47, 22307, 22440, 29878, 246907, 80237, 22278, 22363, 201529, 129395, 22336, 63135,
    54805, 204, 55157, 50686, 30977, 27653, 76011, 41013, 114052, 50829, 29952, 119833, 104145,
    34233, 49621, 34188, 49594, 111543, 127582, 232549, 31361, 131148, 98434, 38377, 56231, 28052,
    89529, 89402, 55796, 109707, 89709, 66574, 146983, 134977, 155903, 77161, 159313, 77179,
    64154, 22840, 248708, 1314, 77369, 57787, 51246, 306086, 12376, 272982, 84221, 3742, 185781,
    338077, 232905, 3778, 165571, 224093, 90254, 37418, 249489, 267603, 210651, 221838, 3858,
    115284, 195484, 258859, 14014, 207320, 138328, 114950, 221505, 106793, 39686, 12887, 121875,
    128635, 50043, 24242, 159650, 81884, 245678, 217993, 204950, 20115, 73563, 236726, 305152,
    213214]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat := [9058]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [9058]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [154, 155144, 34437, 127288, 48265, 714, 81, 119976, 22794, 183520, 989, 241153, 55023, 64012,
    120628, 51106, 184858, 200314, 243489, 78373, 154899, 264496, 97222]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [81, 154, 219411, 9262, 85836, 127290, 22794, 714, 55023, 90957, 134590, 51107, 54586, 10754,
    241155, 223612, 94126, 187780, 97222, 350856]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [235625, 40774, 22307, 80218, 27438, 22276, 81, 63135, 154, 34188, 246907, 102355, 22440, 29878,
    22363, 22780, 22410, 27904, 131330, 204, 9235, 219411, 91399, 100664, 144818, 119855, 34765,
    91465, 113770, 48265, 109527, 127288, 104145, 55240, 85836, 152982, 85430, 230858, 40946,
    252573, 105, 98462, 38325, 31191, 80252, 50829, 76011, 35360, 38377, 242697, 261455, 175427,
    287232, 49621, 104225, 184132, 10307, 112029, 34233, 252555, 23580, 1114, 51684, 55712,
    130274, 175410, 88416, 33595, 114162, 309378, 989, 279050, 31575, 33641, 77161, 24263, 99701,
    37952, 109968, 144013, 241153, 82501, 131600, 305892, 117842, 1374, 64154, 89529, 56231,
    48397, 91677, 104493, 183520, 63979, 1275, 1501, 55885, 226047, 127582, 232548, 37974, 64782,
    275325, 30336, 35892, 102427, 119108, 65633, 102824, 290929, 184590, 31807, 80400, 88866,
    127540, 89327, 226163, 55796, 109707, 1464, 32189, 112069, 31333, 236618, 127471, 41251,
    127706, 80813, 83612, 80638, 102579, 196988, 11499, 155655, 155854, 114289, 266055, 173357,
    232683, 206221, 2016, 81263, 170701, 198157, 162724, 247377, 290644, 197821, 314500, 25283,
    66581, 83689, 155903, 272982, 136232, 121525, 114393, 241226, 135108, 242112, 111649, 289249,
    242349, 279816, 311087, 93802, 231796, 3778, 145009, 161828, 256943, 247633, 285204, 34419,
    224306, 120726, 55913, 103913, 104961, 80781, 100861, 24288, 49582, 111966, 164684, 86871,
    54053, 219597, 109642, 144861, 23468, 35572, 117874, 88692, 165149, 76879, 104999, 261801,
    2298, 102834, 170682, 57787, 51246, 190206, 129587, 183590, 12374, 43188, 185311, 29074,
    100334, 98849, 305011, 207407, 156125, 153199, 37684, 243787, 115217, 303750, 176912, 118263,
    240296, 3706, 105450, 90254, 58852, 249489, 210651, 177540, 252937, 261509, 14707, 81486,
    14875, 177091, 32498, 78631, 51629, 305913, 105668, 84372, 122693, 192053, 93337, 270225,
    87667, 138328, 221505, 201008, 121875, 237335, 94126, 166665, 128635, 53017, 202644, 59132,
    84039, 25045, 159650, 148335, 356263, 156703, 303910, 251197, 273042, 52167, 304005, 94446,
    227222, 186335, 286931, 328753, 285483, 223839, 43962, 107165, 212045, 116054, 32677, 341712,
    189264, 190454, 341074, 322052, 257256, 349892, 362032, 238596, 307717, 182115, 227507,
    273255, 356869, 291389, 100151, 186544, 119539, 342863, 16879, 60875, 152962, 304512, 361598,
    237707, 199130, 321090, 287073, 254880, 46592, 248348, 339950, 286995, 162296, 347077, 310295,
    133078, 176111, 277533, 284106, 305152, 97222, 155048, 324280, 213224, 61842, 141852, 319118,
    345334, 230450, 318407, 330164, 213441, 246768, 181256, 22014]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [38271, 12, 47, 80237, 201529, 9262, 54805, 27653, 50686, 30977, 114052, 90957, 129395, 22336,
    29952, 98434, 85872, 159313, 248708, 23282, 89709, 243437, 31565, 67773, 114950, 106793,
    84384, 12885, 204950, 187780]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [38271, 47, 257020, 54850, 29834, 50686, 80237, 27653, 134806, 164277, 201528, 54805, 120307,
    22336, 129395, 224037, 161254, 49484, 63381, 22794, 129896, 202553, 23282, 184858, 29952,
    55023, 159313, 64012, 51663, 51291, 260707, 120628, 1124, 89402, 51106, 11117, 248708, 300126,
    200314, 66574, 306086, 53145, 57984, 161655, 226405, 221838, 115284, 78758, 106793, 14124,
    154899, 204950, 329638, 255513]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [47, 221764, 246882, 257020, 29834, 22336, 75453, 9123, 134806, 64, 50686, 9262, 235644, 161551,
    88728, 57641, 83114, 104108, 54913, 246939, 83300, 31446, 184877, 10739, 198190, 104775,
    260707, 83330, 98541, 134929, 1507, 11117, 232653, 89460, 92044, 156032, 272466, 164898,
    104686, 101177, 57984, 66775, 34596, 178053, 69686]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [12, 246882, 29834, 257020, 75453, 50686, 9262, 164473, 9123, 163215, 80350, 127320, 34172,
    197618, 34207, 104108, 129395, 54913, 53939, 159313, 63889, 176348, 50964, 114124, 49471,
    242768, 22828, 202224, 98541, 261259, 232653, 89460, 92044, 302188, 83114, 104775, 260707,
    2136, 225853, 38918, 101094, 82351, 83330, 63987, 10739, 131689, 155694, 243437, 132334,
    181675, 165800, 34596, 69662, 135810]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [12, 27463, 27438, 22276, 81, 163215, 246907, 27904, 34188, 49471, 80350, 9262, 102355, 129395,
    201529, 63264, 164250, 164311, 29952, 204, 230858, 514, 127320, 41075, 225686, 34233, 197618,
    164473, 34207, 261608, 85872, 85430, 237859, 85836, 75776, 219411, 40946, 111535, 90957,
    175437, 55304, 305255, 223612, 158883, 88416, 86320, 80400, 734, 120212, 252543, 35346,
    120422, 84078, 31617, 131148, 131600, 159313, 10015, 88866, 101094, 104961, 136897, 35360,
    86853, 144696, 82501, 98462, 134926, 28052, 63762, 1464, 31329, 309302, 184663, 155655,
    102824, 31807, 89529, 100816, 117874, 181335, 30336, 102427, 238031, 191658, 173357, 184676,
    83689, 287097, 184590, 48352, 2136, 225853, 38918, 48397, 23839, 1485, 38603, 37952, 83645,
    31827, 160558, 114232, 170701, 243437, 57787, 51246, 190206, 35766, 120852, 129597, 188951,
    272982, 241616, 132334, 15271, 243540, 210689, 14587, 37410, 138666, 14707, 156458, 192053,
    123250, 115471, 121903, 4785, 77161, 104775, 120726, 51299, 100861, 24288, 111579, 230882,
    161242, 170682, 164957, 50454, 128111, 92195, 92798, 135108, 242112, 78247, 237300, 203244,
    297709, 58088, 241296, 253019, 13282, 237784, 81408, 257605, 84221, 115217, 222461, 52603,
    13432, 247587, 67773, 3742, 249489, 215879, 267509, 81486, 106584, 51629, 222067, 66385,
    115548, 284613, 68886, 84384, 148232, 94126, 67500, 57589, 68469, 202644, 271240, 284646,
    284582, 347645, 48946, 52144, 323268, 154436, 356263, 273042, 154526, 177813, 285483, 69498,
    223839, 43962, 186454, 116054, 242734, 329204, 44036, 349892, 238596, 307717, 346513, 225954,
    337885, 100151, 119539, 355082, 79095, 44733, 297578, 353848, 335622, 118717, 332382, 304991,
    124789, 362837, 311593, 319655, 363424, 353144, 358219, 232460, 280770, 288263, 284797,
    279527, 231889, 344641, 162296, 125786, 125806, 284058, 284992, 187780, 305152, 155048,
    229276, 125979, 350856, 353332, 324280, 213224, 27042]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [22307, 22569, 27486, 22432, 9217, 48186, 114052, 251505, 22653, 136881, 152982, 127239, 22828,
    23018, 37839, 34172, 104145, 214975, 86262, 50794, 30977, 38325, 51085, 41067, 23104, 63979,
    88688, 104335, 100697, 232506, 63381, 55070, 164290, 103396, 1275, 109666, 50964, 243053,
    119912, 31191, 134616, 91693, 91877, 28857, 80853, 92770, 183334, 80237, 38377, 50231, 134590,
    91677, 114343, 89563, 83330, 98531, 10214, 225906, 117808, 31645, 77212, 176446, 211298,
    92173, 173772, 261863, 306086, 156564, 152783, 25575, 135184, 279832, 88525, 3778, 210651,
    159557, 106331, 177091, 198067, 15018, 202736, 58673, 78810, 14167, 184945, 106978, 265449,
    322052, 343917, 343096, 263945, 263963, 70476, 291446, 72914, 150939, 135810, 293162, 284079,
    37799, 284140]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [47, 22307, 22569, 22432, 29878, 114052, 136881, 251505, 119855, 22363, 105, 127239, 22780,
    30977, 127290, 22653, 104145, 104225, 38325, 98434, 41067, 50829, 76011, 232506, 55070, 63979,
    104335, 89286, 63381, 31191, 1114, 23898, 127471, 127582, 11121, 2580, 80252, 38377, 134590,
    127540, 51684, 64154, 51107, 91677, 99701, 32189, 112069, 1275, 49621, 80638, 156026, 119108,
    261801, 146894, 2298, 197821, 12376, 93045, 289249, 135184, 105310, 144790, 3778, 210651,
    261509, 32573, 106793, 39686, 121875, 128635, 67551, 128666, 14167, 159650, 148335, 162777,
    184945, 106978, 227235, 210913, 5104, 189264, 223845, 322052, 163763, 362299, 332611, 79148,
    346273, 217993, 218005, 277533, 284106, 37799]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [102342, 63135, 9275, 22432, 22338, 50900, 9123, 29878, 22363, 104108, 22828, 37839, 34172,
    152982, 222132, 119912, 144818, 63182, 127290, 113770, 119855, 104145, 276146, 137198, 50794,
    105, 100664, 104225, 50829, 51684, 91465, 54913, 76011, 64154, 130274, 83330, 287232, 117808,
    303387, 266055, 83114, 111876, 38324, 31191, 55712, 63979, 114162, 127582, 232653, 80638,
    119108, 290644, 256943, 38377, 48265, 80781, 91677, 55796, 144861, 50964, 89286, 146832,
    49621, 211298, 155854, 302188, 188941, 80682, 66581, 105980, 66061, 190147, 90159, 153199,
    289249, 84183, 118263, 210651, 261509, 177091, 198067, 111365, 173995, 105760, 225195, 14996,
    121875, 128635, 53017, 202736, 67551, 159650, 148335, 304005, 238553, 189264, 287699, 163763,
    79126, 362299, 79148, 339950, 347077, 288387, 277438, 47178, 135810, 284079]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [102342, 126982, 9275, 22653, 22338, 50900, 22363, 75457, 251505, 34172, 119912, 22828, 111852,
    37839, 23018, 113770, 127290, 63182, 104145, 222132, 276146, 105, 50794, 111876, 51085,
    183180, 127582, 38324, 55070, 38375, 48265, 1114, 83330, 104335, 225906, 31191, 41094, 109666,
    117808, 146832, 184861, 80603, 80638, 257589, 80682, 66581, 56989, 153004, 93309, 83114, 3225,
    51107, 251612, 114343, 23722, 50964, 302188, 11520, 92173, 226208, 66061, 190147, 25536,
    93045, 105310, 88525, 4628, 261509, 243713, 339816, 111365, 81510, 58592, 121875, 202736,
    159650, 148335, 106978, 320650, 189264, 343917, 291324, 94585, 79126, 360677, 294820, 347077,
    288387, 135810, 284079, 284140]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [221760, 29834, 27438, 9117, 80218, 75453, 9123, 34172, 105, 27904, 102342, 126997, 100664,
    113770, 230858, 54907, 83114, 143036, 145403, 63182, 91465, 52728, 9262, 9275, 54913, 242768,
    104108, 31062, 299, 127192, 82215, 109527, 35503, 83151, 88416, 48229, 127290, 38375, 48265,
    88728, 28016, 75593, 40946, 9401, 75738, 242822, 34233, 98462, 153107, 31191, 31430, 197257,
    241971, 129908, 257338, 104183, 104203, 242697, 240168, 287225, 134592, 100861, 37619, 127706,
    37952, 109968, 184132, 10011, 55961, 23371, 145509, 207016, 223579, 40424, 114128, 184590,
    41094, 77161, 82185, 50964, 175427, 117999, 303387, 127582, 232548, 146832, 40494, 104775,
    55712, 196366, 35362, 34500, 55304, 55419, 234872, 49580, 3225, 64154, 55913, 104459, 104493,
    111579, 86867, 83330, 257067, 64355, 83300, 82316, 55951, 87371, 111554, 98541, 35568, 1507,
    91932, 117874, 38603, 131777, 1464, 219929, 76127, 38918, 113795, 164684, 183180, 1203, 55832,
    23468, 22886, 197778, 232653, 89460, 92044, 165365, 56870, 173772, 261897, 32189, 137935,
    243228, 261816, 1736, 261801, 92633, 287251, 302188, 117973, 42075, 56694, 303630, 89514,
    92717, 164216, 209198, 103533, 170701, 243437, 243449, 282979, 197982, 31756, 87060, 30442,
    101177, 222283, 81358, 132313, 284180, 13127, 78247, 15288, 93045, 266951, 128426, 25690,
    58980, 4628, 261509, 156312, 165764, 278724, 106500, 64782, 80638, 64819, 159056, 35892,
    34365, 154210, 114222, 242236, 103892, 114232, 206221, 136647, 1853, 323026, 257583, 183261,
    146591, 170621, 77297, 252988, 144931, 53314, 128078, 131905, 121309, 166130, 173395, 103844,
    39222, 56899, 188951, 134632, 129615, 185555, 105068, 11912, 260822, 184197, 25359, 30264,
    325559, 236892, 87249, 12557, 237300, 283077, 66061, 58741, 15271, 138451, 263365, 106046,
    164062, 295128, 163329, 196819, 250517, 122957, 235118, 339103, 14587, 247570, 165611, 39525,
    112763, 152167, 93947, 121737, 29187, 121749, 106378, 257638, 53189, 122448, 147400, 115349,
    66217, 249438, 145712, 266118, 257648, 90310, 147724, 241004, 221501, 32498, 265433, 68264,
    207308, 111365, 191771, 173963, 12826, 92436, 106631, 211624, 123241, 13924, 105724, 13941,
    104999, 266055, 189928, 133702, 65300, 171106, 172850, 257075, 128011, 127638, 173751, 209173,
    81231, 39276, 316216, 11801, 136232, 129998, 109841, 263338, 127521, 12481, 242349, 247556,
    66775, 37684, 3615, 118204, 226911, 58235, 58998, 287276, 135308, 165754, 4025, 28598, 130557,
    129693, 249417, 129545, 200400, 232952, 67131, 297726, 156384, 190304, 165827, 166482, 84350,
    115434, 165071, 287363, 175830, 77740, 50021, 51189, 207072, 235044, 163232, 52812, 243177,
    42353, 121193, 36214, 241209, 58172, 286905, 243542, 257605, 243787, 231772, 281805, 39465,
    186245, 155334, 42510, 226446, 37717, 287315, 114554, 67097, 81486, 215924, 105741, 300151,
    148335, 159665, 273028, 203894, 203910, 343051, 106916, 197024, 291044, 320650, 197300,
    177794, 274917, 340255, 285455, 355619, 214449, 309611, 338156, 191419, 242734, 139491, 84453,
    69662, 257256, 256415, 314909, 181984, 183085, 294925, 287498, 44256, 107315, 16271, 174096,
    287507, 52878, 319351, 182011, 16340, 256471, 256962, 154608, 212207, 280049, 220434, 273182,
    5425, 212209, 107406, 148963, 70204, 149051, 287583, 291324, 287597, 16637, 287605, 149113,
    244468, 287628, 16819, 294110, 287644, 70401, 361445, 253997, 287699, 116845, 342863, 204332,
    193176, 186758, 79182, 32858, 240578, 186787, 254113, 59278, 258437, 195726, 244727]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [320221, 299650, 95082, 59318, 232388, 79265, 189408, 285739, 254197, 17324, 17368, 354860,
    299721, 193269, 231065, 328610, 17536, 257776, 143619, 279183, 287891, 283378, 167893, 134715,
    17833, 211258, 315560, 128834, 144778, 330658, 356701, 140454, 167987, 346027, 7260, 214555,
    18039, 82935, 124148, 26515, 283465, 168140, 288047, 348107, 288080, 153686, 343290, 124192,
    288096, 140693, 288118, 288133, 288157, 288169, 353481, 288185, 305482, 18118, 290536, 228616,
    228711, 317715, 201843, 187391, 251023, 309660, 304991, 96069, 360677, 136842, 124759, 18586,
    179321, 141039, 293392, 311593, 317757, 18780, 72812, 350802, 179411, 232117, 79578, 269009,
    83014, 346096, 231275, 217912, 359149, 96394, 315754, 7878, 345217, 343376, 96447, 363453,
    361973, 202957, 363424, 230313, 358219, 199008, 96601, 154961, 352327, 232460, 288261, 284797,
    199081, 288282, 201924, 280820, 287073, 330710, 96792, 168793, 274105, 323179, 324386, 258474,
    213078, 218158, 283898, 168918, 213093, 288309, 286265, 353185, 252144, 347077, 351527,
    287018, 141535, 354577, 176084, 19869, 277469, 286366, 240947, 284011, 47178, 107802, 300212,
    135844, 33281, 151206, 62253, 230958, 230471, 99442, 20714, 33366, 180564, 348510, 246372,
    246384, 111424, 175069, 62532, 288687, 288688, 86767, 288713, 47447, 21144, 214232, 47486,
    288748, 201448, 278344, 288764, 30832, 292817, 47605, 262958, 224776, 288796, 267238, 288815,
    288826, 288847, 342956, 343649, 111795, 255680, 360961]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [54780, 12, 82041, 22276, 22338, 102355, 22374, 81, 148, 126982, 34188, 80350, 49471, 34207,
    50794, 22863, 163215, 119912, 246907, 225686, 55002, 22742, 98388, 129423, 164250, 38324,
    111876, 37839, 144238, 22828, 27577, 83520, 127320, 252596, 35346, 276146, 55231, 9467,
    197618, 230664, 134064, 23177, 252628, 82501, 131689, 309630, 219411, 224316, 89529, 172826,
    159313, 134926, 88866, 91692, 287232, 77951, 103913, 101094, 64210, 38570, 56150, 251612,
    23839, 51136, 104541, 188673, 226047, 237878, 251730, 242112, 90159, 252997, 241296, 165655,
    82678, 211830, 24288, 51068, 91047, 241193, 242213, 127471, 160558, 76879, 185847, 2235,
    211298, 288954, 170606, 137449, 285155, 290644, 241569, 258735, 133741, 226194, 93655, 153199,
    232638, 83884, 220203, 173869, 138666, 32480, 41920, 51629, 192053, 243736, 226959, 225792,
    112930, 50932, 252671, 100816, 30204, 56054, 31827, 335218, 253158, 238031, 271165, 191658,
    176453, 104649, 101156, 166039, 131889, 24366, 25136, 2338, 146934, 251531, 171143, 207201,
    252807, 120958, 2472, 207239, 170682, 171243, 57787, 175684, 35766, 251674, 153004, 128204,
    13282, 122207, 43286, 248974, 250498, 295160, 222461, 226426, 240296, 247587, 67773, 138564,
    215879, 175620, 105649, 307507, 170907, 156458, 156468, 115471, 122797, 333558, 227184,
    177813, 286918, 235552, 116054, 16007, 300730, 16735, 311139, 328027, 208183, 134342, 356016,
    348562, 339380, 340935, 252440, 319019, 235258, 149650, 348408, 232262, 333275, 204707, 45866,
    289102, 172184, 308835, 72650, 311580, 79558, 158397, 346356, 361598, 81894, 150890, 254993,
    288387]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [37175, 22321, 27463, 91487, 129395, 82095, 75630, 242942, 75457, 119929, 231395, 258177,
    170134, 119868, 222125, 252543, 162348, 64239, 65819, 28425, 223612, 80603, 56989, 243713,
    86320, 80392, 23658, 83728, 1244, 104335, 23722, 176314, 31617, 54594, 11686, 120990, 241616,
    25458, 14241, 36245, 32314, 232837, 58362, 38045, 165865, 288991, 222067, 352863, 233171,
    309483, 83003, 294820, 265875, 205778, 353312, 162296, 79798, 49192, 278929]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [37175, 22363, 50686, 82093, 257020, 144818, 37554, 129395, 202224, 28744, 131600, 92059, 50829,
    31807, 51684, 64040, 176314, 31617, 54594, 161286, 243713, 50006, 123250, 104225, 162348,
    80400, 1244, 223612, 230906, 198157, 162724, 11686, 28997, 287097, 272982, 135108, 105980,
    25458, 14241, 36245, 32314, 14390, 232837, 226589, 118263, 58362, 257897, 148026, 58852,
    177089, 165800, 29279, 165865, 34596, 233171, 266322, 253983, 187465, 265875, 205778, 60651,
    228883, 237707, 96781, 162296, 337349]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [22363, 257020, 50686, 214798, 75476, 34144, 54928, 37554, 242795, 111535, 202224, 33520, 63485,
    263182, 242943, 153991, 30986, 23731, 63889, 32161, 134929, 112069, 92059, 104225, 117805,
    50829, 28425, 173196, 28744, 23722, 131600, 39192, 89769, 56989, 177089, 13801, 165865,
    130274, 109724, 23687, 104335, 34491, 185865, 170546, 166009, 185488, 159208, 343845, 299538,
    198157, 28997, 25458, 186185, 32314, 58362, 148026, 253094, 24855, 146059, 87350, 15501,
    34596, 69071, 244061, 352863, 266322, 253983, 344928, 240611, 32872, 276007, 233542, 6454,
    339886, 71547, 26495, 144370, 162296]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [37175, 22321, 34144, 27463, 75476, 257020, 214798, 50686, 37554, 75631, 86772, 206316, 242943,
    242795, 252543, 111535, 112069, 258177, 31642, 92059, 28704, 32161, 28425, 89564, 173196,
    65819, 56989, 243713, 123250, 10115, 83728, 55969, 1049, 183862, 31617, 170546, 222510,
    147156, 14241, 42835, 42948, 287398, 352863, 253983, 265875, 337278]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [54780, 50686, 82041, 40774, 34144, 22276, 257020, 22363, 102355, 144818, 34188, 33520, 154,
    219411, 82069, 30986, 246907, 91354, 134806, 55000, 27577, 31108, 63227, 219464, 129423,
    127320, 237859, 85344, 236, 252596, 188599, 63889, 202224, 34765, 33595, 131330, 197618,
    226088, 230664, 50829, 85326, 40335, 83284, 88866, 51684, 48397, 134199, 104225, 260707,
    80489, 130274, 101094, 287232, 64535, 82501, 262659, 55049, 224306, 134926, 89529, 109707,
    176314, 91692, 680, 23177, 38614, 231053, 38570, 77951, 50932, 80781, 91047, 188687, 226047,
    23731, 242112, 51291, 28135, 63779, 242213, 112069, 104541, 11117, 55885, 56054, 184877,
    261455, 309630, 83612, 185847, 335218, 198190, 105980, 36245, 153199, 186185, 177350, 145988,
    120628, 101393, 37889, 109724, 55796, 54053, 82351, 81041, 28744, 129466, 30204, 23687,
    131600, 159099, 111109, 248935, 155247, 131889, 210100, 293937, 144878, 288954, 171143,
    166728, 287097, 305011, 25458, 92908, 289249, 32314, 58362, 257897, 148026, 138632, 138644,
    177089, 13801, 256943, 278008, 305913, 24855, 256375, 320268, 77179, 104957, 230892, 1442,
    109642, 134929, 55692, 144861, 114162, 63987, 104467, 30336, 76879, 11499, 176453, 104649,
    166009, 25136, 299524, 146934, 11596, 308641, 159208, 92103, 188923, 120954, 2016, 197905,
    230906, 231446, 198157, 171243, 162724, 134239, 241569, 159117, 258735, 191848, 165449,
    340977, 64966, 39283, 11286, 12422, 29094, 13150, 252997, 156158, 92322, 43286, 14390, 93727,
    4406, 115190, 250498, 118210, 303750, 226426, 240296, 231796, 58447, 196839, 152225, 308888,
    175620, 307507, 171609, 170907, 77682, 87350, 331892, 226959, 110288, 240261, 34596, 319280,
    279120, 333558, 303910, 69067, 177813, 177833, 69361, 227222, 274933, 275949, 157018, 32677,
    330415, 116094, 210282, 178053, 266322, 69895, 26133, 216747, 337885, 174210, 182143, 79000,
    16708, 311139, 356869, 44464, 208183, 111419, 186569, 16879, 360984, 149556, 17186, 160117,
    348562, 340935, 344928, 339886, 284683, 239129, 326732, 26495, 228484, 349525, 162190, 153402,
    272747, 335753, 187465, 144370, 124929, 310635, 158393, 81894, 103268, 162296, 290052, 150907,
    20056, 289017, 276045, 229340, 345334, 252496, 200624, 74140, 129089, 37074]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [246882, 22338, 40284, 63135, 22374, 22399, 34207, 40879, 80350, 22410, 29878, 22432, 50794,
    80252, 163215, 82093, 170044, 81, 54961, 104145, 114124, 9467, 276146, 159313, 89327, 103913,
    236618, 31446, 145698, 252628, 37839, 231395, 31807, 131689, 128204, 29279, 49471, 252555,
    80400, 225853, 56231, 1124, 1244, 11520, 101156, 152036, 131823, 173457, 12018, 135108, 58852,
    163638, 161828, 253094, 198067, 51629, 50006, 29322, 15501, 322052, 59194, 326007, 305097,
    319019, 319495, 145429, 205778, 331081]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [88371, 246882, 40284, 22336, 64, 40879, 29878, 63135, 22399, 22410, 22440, 22780, 82093,
    170044, 161551, 80252, 235644, 170065, 170271, 104145, 31446, 114124, 31575, 9467, 57641,
    154157, 231395, 224962, 38579, 230683, 22508, 252555, 24263, 28119, 80400, 56109, 89327,
    56231, 1124, 10840, 1244, 236618, 64040, 248708, 10739, 137630, 164898, 93590, 152036, 101016,
    12203, 121487, 12018, 135108, 111649, 181675, 32351, 105450, 83977, 161828, 42876, 177125,
    198067, 105668, 29322, 288991, 278855, 176700, 322052, 87773, 69686, 91201, 116814, 328886,
    319495]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [12, 22271, 88371, 50794, 22374, 22399, 163215, 164250, 161551, 63251, 80252, 29878, 83520,
    54928, 103385, 22440, 235644, 118883, 120032, 296431, 104145, 22742, 31446, 52562, 252628,
    154157, 23714, 41346, 206080, 93590, 275219, 28119, 31807, 36127, 164700, 38579, 10190, 28425,
    1244, 173196, 31827, 185865, 51788, 135108, 66655, 106211, 83977, 161828, 14875, 198067,
    29322, 85976, 278855, 176700, 15501, 100427, 263625, 322052, 69686, 220484, 186544, 116814,
    315393, 6454, 168180, 145429, 46960, 317035]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [12, 80350, 22338, 126982, 22374, 164250, 37554, 34207, 54928, 22399, 81, 163215, 50794, 226014,
    37839, 83520, 9467, 63378, 118883, 276146, 134064, 114124, 76079, 252628, 22742, 134581,
    103913, 241193, 64210, 131689, 92059, 99635, 63557, 23714, 206080, 10739, 176700, 49471,
    80400, 127348, 38579, 10190, 28425, 51068, 173196, 31827, 2235, 185865, 211298, 170546,
    101156, 131823, 251674, 135108, 90159, 13282, 78304, 50006, 278855, 15501, 227184, 116054,
    352863, 253983, 240611, 32872, 6454, 338275, 353139, 331081]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [12, 88371, 50686, 40258, 75412, 34144, 257020, 22363, 22374, 54802, 50694, 154, 22452, 80350,
    82069, 50794, 126982, 214798, 33520, 163215, 235655, 144818, 54928, 111535, 127238, 202224,
    164250, 127107, 217, 40335, 219464, 63227, 9353, 85326, 31108, 22742, 118883, 197580, 31027,
    129423, 334, 30986, 252596, 144393, 236757, 55000, 146669, 170153, 50829, 197618, 80252,
    276146, 219543, 303600, 252636, 103385, 83520, 34842, 83317, 242679, 134926, 260711, 51183,
    303368, 82501, 103434, 83153, 9541, 36127, 164700, 83432, 309630, 55313, 196746, 219421,
    28425, 55633, 188687, 257845, 127348, 56150, 28744, 23687, 86035, 38324, 57641, 101084,
    127396, 104957, 1049, 51136, 91047, 81041, 173196, 112069, 232154, 11117, 23722, 184877,
    65174, 66480, 117966, 89769, 185488, 159208, 236630, 166728, 77337, 152106, 302589, 242112,
    92323, 176893, 66904, 106361, 42732, 165028, 156655, 256955, 165043, 172840, 278863, 176700,
    106661, 63378, 51291, 160924, 77179, 120628, 28381, 234842, 76790, 100816, 63787, 230882,
    82351, 134929, 55692, 31827, 176453, 166009, 307388, 211350, 343845, 188923, 289145, 90989,
    155549, 36166, 2016, 162724, 134239, 188799, 2693, 34966, 91987, 153775, 42181, 185550,
    235689, 66655, 176859, 153199, 43286, 251083, 4406, 115190, 58798, 240296, 92387, 148026,
    13544, 175751, 215879, 260917, 138632, 129659, 13638, 29203, 173582, 67022, 156578, 130121,
    138730, 119786, 122493, 83977, 82678, 173932, 339798, 170907, 77682, 323399, 226959, 15501,
    100427, 34596, 197057, 87705, 352863, 263625, 287444, 257242, 224112, 69827, 317528, 69895,
    313390, 220484, 253983, 208183, 111419, 186569, 36635, 6454, 38241, 254374, 182386, 172018,
    167948, 182411, 357415, 259642, 183719, 322008, 26495, 349525, 153402, 124291, 283509, 72592,
    234019, 280703, 60615, 144370, 124929, 18836, 310635, 271979, 86219, 254934, 229050, 218165,
    46869, 283925, 162296, 292420, 317035, 297450, 331755]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [37187, 22276, 102355, 37554, 91354, 75476, 242795, 143, 33595, 22338, 34188, 134199, 230664,
    103913, 131600, 37839, 134581, 64210, 23177, 38545, 160558, 76879, 39192, 104225, 83284,
    275219, 89529, 104467, 211298, 25136, 198164, 105980, 25458, 85487, 78304, 175620, 253465,
    177813, 235552, 187465]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, -8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [22271, 37187, 22276, 164229, 91354, 33595, 246907, 34188, 22440, 129391, 89246, 134199, 22399,
    184, 23204, 275219, 23177, 38545, 23001, 63298, 104225, 83284, 120432, 235644, 77951, 89529,
    154157, 56231, 1244, 170358, 131600, 28875, 25136, 51227, 241569, 287097, 105980, 25458,
    106211, 111301, 274774, 79000, 160210, 187465, 286387]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, -8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [22271, 22276, 37554, 143, 164229, 91354, 242795, 89246, 41038, 129391, 200154, 134199, 23204,
    23001, 343, 63298, 83284, 275219, 56231, 64210, 38545, 39192, 175440, 235644, 134581, 120432,
    1427, 1244, 88927, 63821, 252643, 138380, 25136, 159117, 105980, 25458, 43833, 2870, 253205,
    223716, 243670, 111301, 78554, 118139, 77633, 42948, 110288, 253465, 274774, 94648, 316912,
    187465, 306874, 145469, 19884]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, -8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [37187, 164229, 75476, 37554, 34188, 242795, 143, 33595, 55078, 22808, 23036, 230664, 103913,
    23177, 38545, 37839, 23204, 275219, 120432, 31617, 64210, 31642, 160558, 76879, 39192, 175440,
    23001, 134581, 89529, 63821, 138380, 25136, 261276, 127745, 222510, 2580, 105980, 176835,
    3691, 118256, 68590, 253205, 88544, 118139, 77633, 175620, 42948, 235552, 244061, 94648,
    145469, 19884]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, -8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [12, 50686, 40258, 230802, 75412, 257020, 34144, 22374, 37554, 75476, 22338, 34188, 126982,
    214798, 49471, 143, 50794, 22808, 54928, 163215, 127107, 222157, 111535, 37839, 235655, 34207,
    151919, 242795, 75631, 9353, 164250, 38324, 22742, 129415, 242679, 127320, 196953, 236757,
    242943, 30986, 170153, 83520, 99635, 146669, 22607, 230664, 219543, 197618, 9728, 134581,
    173196, 213685, 303368, 252628, 219421, 86772, 276146, 10115, 103913, 206316, 31642, 82501,
    83153, 23687, 64210, 23731, 146732, 36127, 89529, 56150, 28425, 55633, 134929, 33687, 77179,
    91047, 250441, 104335, 23722, 120379, 196746, 86035, 161042, 252543, 100816, 112069, 183862,
    160558, 65071, 164020, 76879, 203322, 183031, 211298, 117966, 39192, 261276, 252807, 159208,
    173740, 243311, 299538, 3495, 302589, 241296, 186058, 3691, 14603, 58798, 14614, 42732, 66247,
    82658, 83977, 13801, 175620, 105649, 146059, 243736, 87350, 278855, 42948, 106661, 80392,
    225853, 23658, 252671, 1049, 76442, 37588, 31827, 138380, 100976, 170546, 77289, 166009,
    248935, 131889, 2338, 211350, 145391, 162719, 147101, 41467, 36166, 76955, 222510, 163480,
    188799, 165019, 153775, 258735, 165420, 251674, 176843, 89677, 176859, 32344, 4406, 115190,
    243564, 161681, 122236, 148297, 57431, 138868, 215879, 175782, 223449, 230125, 67018, 156578,
    138730, 122493, 77633, 42835, 82678, 253094, 156468, 15501, 34596, 250852, 205712, 257669,
    177813, 244061, 352863, 69895, 278088, 253983, 208183, 111419, 193137, 84571, 167615, 134342,
    184006, 70845, 356042, 345074, 233540, 6454, 301011, 348408, 254354, 182411, 26495, 333275,
    286818, 124291, 26578, 308835, 254611, 72650, 360632, 234019, 351963, 312411, 141087, 85794,
    353139, 254934, 125338, 229050, 125475, 150890, 187647, 317035, 153860, 289190, 297450]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [22278, 91360, 127064, 50694, 81, 102355, 37187, 144238, 665, 54379, 22828, 119929, 236167,
    23177, 225686, 11008, 154, 35346, 117805, 151949, 224316, 242213, 35669, 34491, 309630,
    119868, 63485, 89564, 31617, 287232, 23306, 172826, 242112, 38045, 106285, 9301, 55078, 89228,
    22728, 88866, 51020, 104541, 258177, 297395, 101156, 25198, 65823, 226536, 147156, 241616,
    185635, 110012, 148026, 32480, 256375, 156458, 122764, 227184, 235552, 265468, 356016, 19944]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, -8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [22276, 50694, 37187, 81, 102355, 31108, 113780, 202224, 55002, 23177, 40335, 309630, 154,
    63485, 89769, 224316, 76790, 81041, 242213, 28744, 188673, 287232, 185488, 242112, 66904,
    156655, 88866, 127348, 51020, 104541, 184877, 2326, 101156, 343845, 188923, 153199, 176893,
    240296, 148026, 152146, 138666, 130123, 133782, 177089, 170907, 156458, 235552, 252440,
    295499, 312230, 254181, 276007, 167948, 153402, 153425, 336605, 255087]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, -8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [127064, 50694, 164229, 37187, 31108, 161550, 113780, 119929, 202224, 54379, 219464, 217, 40335,
    118883, 23177, 120211, 38545, 154, 80252, 309630, 22728, 63485, 55692, 51183, 31617, 11035,
    127238, 103434, 226155, 127396, 81041, 28744, 232154, 188687, 83432, 287232, 185488, 110012,
    66904, 175440, 119868, 55078, 243081, 88866, 127348, 57641, 120433, 51020, 184877, 176358,
    297395, 98554, 195323, 343845, 188923, 166728, 53352, 185633, 176893, 118256, 92387, 138632,
    25743, 88544, 12786, 156655, 77682, 66340, 323399, 252440, 254181, 276007, 167948, 153402,
    150132, 283509, 338285, 310635, 145469, 255087]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, -8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [127064, 164229, 27951, 129380, 119833, 161550, 665, 246918, 22828, 54379, 119929, 40335,
    137151, 35346, 38545, 217, 117805, 236167, 164457, 80252, 109567, 51183, 31617, 11035, 170134,
    119868, 89228, 22728, 226155, 81041, 110012, 38045, 106285, 175440, 156458, 55078, 151949,
    243081, 127348, 127396, 222026, 120433, 51152, 51020, 34302, 89564, 188673, 263199, 76295,
    258177, 155223, 146894, 42053, 98554, 82615, 226536, 78173, 176893, 135201, 66904, 83922,
    25743, 265418, 12786, 221628, 122764, 285229, 352846, 265468, 344055, 356016, 254181, 233609,
    167948, 150132, 338285, 146639, 46865, 301287, 153425, 145469]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, -8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [12, 27463, 22338, 37839, 49471, 126982, 22374, 214798, 105, 27904, 163215, 164250, 144238,
    75532, 91360, 9281, 9384, 22828, 34207, 22863, 222132, 63178, 119912, 50900, 111535, 83153,
    252543, 89228, 109578, 49594, 242830, 103396, 75702, 38324, 34842, 119929, 119868, 219421,
    31088, 51085, 111876, 63501, 163396, 86303, 206923, 10133, 144844, 90957, 257825, 41013,
    276146, 219512, 88853, 153251, 83114, 63469, 183240, 185072, 76099, 236167, 120013, 287225,
    235672, 51020, 34302, 240208, 10711, 213685, 303368, 41332, 232138, 51052, 127582, 31361,
    234872, 28704, 207016, 23858, 175437, 35669, 38527, 252628, 258177, 38152, 184861, 86320,
    80489, 225853, 100860, 251612, 23598, 55820, 91743, 164646, 80392, 247064, 104335, 183180,
    86853, 64210, 34491, 223612, 32161, 31617, 120726, 23658, 222026, 28425, 89581, 23722, 222199,
    265289, 56150, 55969, 113795, 35568, 38603, 76222, 197778, 11520, 309554, 173357, 53080,
    101480, 283020, 165343, 76921, 56989, 275325, 11424, 253158, 170546, 176391, 65744, 101156,
    77311, 185269, 241262, 145391, 42126, 249075, 2014, 65819, 284858, 153775, 188805, 31730,
    133731, 51152, 64761, 31827, 93556, 112257, 164888, 211298, 271165, 219988, 76696, 247314,
    172850, 41435, 207201, 31708, 121933, 147232, 66530, 176478, 137449, 131905, 247339, 299538,
    120958, 162719, 36162, 2474, 35937, 2033, 28508, 50352, 243451, 120990, 134178, 120854, 28536,
    145830, 77951, 302188, 242236, 146934, 251531, 238057, 56870, 25283, 105213, 263365, 289258,
    274497, 152941, 112637, 316770, 38045, 90214, 171350, 38052, 88757, 14677, 175782, 66954,
    93931, 119241, 138666, 223449, 121737, 220243, 105577, 232939, 266118, 147724, 68813, 282510,
    242047, 284890, 122764, 92448, 122797, 249148, 4211, 202734, 300246, 136760, 115548, 181872,
    129709, 77091, 29413, 284582, 289221, 114995, 201739, 82528, 294849, 196269, 232779, 282979,
    203740, 12561, 176835, 159219, 58741, 122052, 105148, 190147, 189056, 114460, 232638, 230077,
    243542, 247556, 66775, 58214, 15366, 161695, 185732, 223429, 138868, 225024, 173869, 165653,
    109952, 263381, 166885, 303768, 68106, 135308, 177018, 253301, 257638, 144727, 68127, 145581,
    42732, 119767, 147400, 166425, 265418, 207511, 278620, 114756, 12764, 241004, 170805, 175679,
    78644, 211826, 51629, 93286, 32541, 92436, 243736, 106716, 68826, 93384, 3094, 132570, 165896,
    39649, 68886, 122813, 213760, 113905, 201416, 210896, 293933, 251674, 138036, 14241, 128227,
    25536, 130076, 122907, 58075, 240836, 186058, 135201, 51983, 105505, 3002, 156293, 253240,
    287276, 106361, 165766, 43601, 24104, 253334, 213815, 303412, 114738, 12826, 42948, 225792,
    90340, 220358, 159665, 159692, 203894, 332965, 205712, 341050, 139204, 177756, 353412, 227174,
    303960, 177891, 4905, 15733, 349357, 334357, 34050, 355619, 253621, 191392, 209439, 345789,
    116032, 192613, 352863, 190491, 216494, 343917, 198497, 209474, 207879, 44227, 211521, 212174,
    259265, 257424, 220434, 207957, 359377, 162002, 5517, 163756, 16449, 53610, 330468, 118577,
    16533, 107485, 227496, 16579, 214001, 116695, 149051, 291324, 315344, 26133, 346586, 79000,
    149105, 320798, 186520, 16800, 202828, 116788, 94624, 193137, 342113, 107603, 238778, 149276,
    301717, 94732, 107641, 220561, 362921, 149359, 227841, 247772, 259325, 17086, 357008, 53621,
    171967, 295462, 107758, 356432, 297241, 186734, 113343, 217006, 94896, 191296, 329435, 6017,
    59157, 184006, 319975, 289312, 222872, 95082, 206293, 186861, 146083, 289372, 232218, 289382,
    233540]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [59434, 29499, 163841, 289404, 182325, 339976, 290498, 44818, 189464, 71208, 131244, 267098,
    291778, 178825, 146141, 189477, 228109, 213912, 294254, 149700, 59754, 300985, 193401, 266233,
    339886, 71533, 210016, 71582, 208514, 341559, 289526, 335362, 295595, 279447, 210416, 283348,
    284922, 323672, 276898, 329504, 326059, 321691, 289571, 134715, 353105, 300467, 330658,
    358434, 145748, 288005, 18073, 286958, 295686, 72183, 174554, 327353, 245048, 290536, 72299,
    95757, 228625, 335278, 289717, 95826, 132940, 289769, 313476, 275717, 262450, 297590, 233834,
    60171, 347476, 153518, 60179, 18388, 18439, 252012, 309483, 228758, 60439, 312411, 283686,
    265875, 249907, 351630, 234043, 326135, 346110, 330322, 46332, 353312, 290359, 351766, 198933,
    358314, 315031, 158397, 72967, 201435, 304563, 236667, 199100, 361165, 19262, 308219, 254908,
    289978, 8387, 19330, 283846, 283861, 168773, 306833, 361294, 292272, 46734, 179801, 134763,
    315831, 258310, 130726, 290038, 141390, 229075, 313269, 347586, 73326, 294573, 26862, 347079,
    288372, 79798, 19764, 310295, 350679, 336351, 205153, 320347, 301340, 252174, 97065, 40609,
    19944, 240947, 331106, 288474, 169175, 294591, 205843, 34093, 141761, 310328, 176137, 126032,
    362143, 169369, 155443, 282726]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [37175, 54780, 22321, 22278, 27453, 40258, 75453, 81, 27486, 34172, 80237, 30935, 63264, 75457,
    127166, 202231, 137151, 151919, 91487, 224846, 82095, 35346, 37562, 246948, 172731, 225686,
    48316, 9432, 196946, 151949, 37219, 318455, 514, 33562, 119885, 137162, 50303, 225906, 206316,
    64644, 129380, 425, 230668, 120212, 85380, 120231, 49620, 31191, 183159, 553, 31642, 191289,
    100788, 120498, 188631, 82115, 38931, 1305, 1317, 41401, 76175, 391, 22744, 105077, 10287,
    1294, 219577, 164667, 183862, 80603, 314642, 272982, 40946, 76753, 3225, 38918, 23839, 23371,
    91049, 120400, 10044, 127707, 56094, 82226, 51721, 165148, 226292, 64811, 154111, 11556,
    241653, 165284, 261832, 252422, 173772, 226536, 241583, 2672, 137758, 51847, 284415, 39727,
    68469, 83300, 224316, 10015, 88866, 63877, 1029, 104493, 89564, 76442, 242213, 241168, 80610,
    89606, 67600, 243141, 65263, 76710, 170701, 219788, 28938, 38967, 290655, 151970, 260764,
    51908, 32344, 226596, 102242, 14707, 114794, 253126, 123207, 192371, 24883, 211409, 92491,
    112969, 248806, 53257, 32603, 285053, 202736, 67562, 166686, 138983, 305032, 115762, 332980,
    81658, 265449, 15688, 205743, 198729, 101957, 291460, 94845, 254057, 136385, 319618, 334949,
    141085, 39905, 284959, 344641, 150704, 205114, 290373, 292460, 332763, 293481, 361038, 218398,
    8783, 284079]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [102355, 29842, 31087, 75745, 164290, 230858, 50794, 50223, 170127, 80346, 119848, 127239,
    153143, 53939, 40879, 48186, 27698, 23203, 63628, 22948, 214975, 964, 75558, 98399, 136145,
    51652, 55601, 23511, 251505, 82100, 49893, 51058, 76653, 184663, 247362, 35766, 154296,
    155562, 24026, 242112, 13186, 163527, 251683, 118217, 119259, 41920, 165042, 42916, 165084,
    67495, 121899, 34597, 253983, 204358, 358219, 8205, 213052, 278929]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [102355, 40335, 75745, 230858, 127239, 50794, 22611, 152849, 119848, 40879, 75558, 75630,
    214975, 55601, 75595, 48186, 251505, 82100, 23203, 55002, 63360, 247362, 24026, 49893, 51058,
    30336, 160558, 184663, 131947, 35766, 242112, 13187, 143212, 4498, 41920, 165042, 43707,
    106858, 69502, 358219, 8205, 278929, 256823, 296070]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [221760, 34188, 40335, 30959, 119833, 27951, 80350, 113764, 230858, 50794, 23337, 411, 63360,
    75595, 51652, 35362, 55304, 89529, 203230, 1049, 164684, 85573, 287251, 81146, 35766, 251683,
    122236, 4498, 118217, 253983, 305527, 358219, 280866, 308225]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [129, 29842, 30959, 40335, 82034, 31087, 80346, 27951, 119848, 50794, 153143, 23203, 53939,
    214971, 203230, 54802, 50223, 75558, 75595, 98399, 82100, 411, 63628, 51652, 55601, 154296,
    42916, 258493, 49893, 1049, 76653, 30336, 28812, 81146, 257360, 261863, 56520, 118217, 119259,
    42835, 186108, 121899, 34597, 253983, 209555, 162895, 204358, 320440, 252117, 280866, 308225,
    278929, 245875, 256823, 296070]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [37175, 54780, 22321, 22278, 75453, 81, 102355, 34172, 34188, 80237, 75457, 9275, 126997, 83520,
    82095, 230858, 35346, 91487, 99635, 80350, 22611, 50794, 225686, 55002, 119885, 152853, 38390,
    40946, 197618, 9945, 514, 553, 225906, 117808, 206316, 172826, 230664, 75595, 35362, 50964,
    251505, 9467, 258533, 411, 22742, 104775, 1464, 55304, 31191, 23839, 80603, 197982, 41094,
    77161, 88866, 3225, 51058, 37952, 109968, 154111, 102427, 340403, 165284, 314642, 252422,
    243437, 159313, 89529, 55961, 101094, 23371, 164684, 120400, 23877, 30204, 226047, 54586,
    160558, 2235, 335218, 282539, 184663, 173772, 226536, 35766, 196807, 56899, 284415, 15271,
    185658, 42835, 133793, 297525, 67500, 57589, 68469, 185829, 135375, 83300, 224316, 38918,
    252671, 103913, 87371, 104493, 86867, 37588, 170531, 30336, 185847, 311112, 2027, 28938,
    39268, 242112, 13187, 114430, 122133, 13282, 163329, 237784, 210703, 261907, 250498, 42461,
    42483, 4498, 52603, 58828, 247587, 67773, 226596, 249478, 177497, 132075, 68631, 14707,
    243713, 66291, 41920, 191763, 93309, 300151, 211409, 121875, 121903, 25002, 170963, 67562,
    181901, 166686, 265449, 227184, 223839, 242734, 94585, 227665, 298054, 291460, 353447, 52881,
    203502, 308835, 228711, 72650, 286038, 311593, 269009, 337278, 259968, 358219, 308225, 344641,
    150890, 96965, 254993, 293481, 135810, 284079, 350856]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [40258, 246907, 127166, 27453, 63264, 137151, 75630, 202231, 37562, 119848, 27577, 214975,
    82115, 48186, 137162, 64644, 151919, 183159, 100788, 31642, 206029, 129380, 40879, 391, 1317,
    50303, 120212, 249168, 82100, 49620, 56969, 9432, 105077, 164667, 49893, 1305, 56094, 82226,
    183862, 165148, 63877, 1029, 91049, 241168, 10044, 242255, 170701, 219788, 162730, 241569,
    2672, 173450, 272982, 57018, 226847, 247506, 132017, 3742, 185397, 92491, 112969, 39727,
    32603, 205743, 69498, 116054, 339311, 101957, 44668, 94845, 278496, 291472, 141085, 8205,
    241887, 280866, 278929, 361038, 284080]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [9123, 27438, 246907, 127166, 82041, 63264, 75630, 309630, 27577, 129395, 111852, 113770, 54907,
    40879, 29913, 183159, 100788, 129415, 31430, 151949, 120212, 146832, 98388, 1203, 48342,
    48265, 56054, 127707, 170134, 80610, 266055, 104649, 83689, 339816, 174006, 105077, 55617,
    91049, 98599, 1244, 83330, 155655, 176453, 197927, 170701, 57787, 175684, 241569, 272982,
    241616, 237300, 232837, 14587, 226426, 287315, 3742, 32480, 111365, 92491, 35049, 248802,
    58592, 39727, 32603, 273028, 43962, 116054, 233171, 287605, 287628, 100151, 79126, 332382,
    346356, 81894, 278929, 319707, 133176]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [221760, 9123, 27438, 29834, 75476, 127166, 151919, 86772, 37562, 27577, 242679, 183862, 137151,
    54907, 52728, 31642, 113764, 146832, 129380, 129415, 31430, 151949, 92059, 318455, 83728,
    120433, 1203, 92223, 98388, 242795, 105077, 50932, 1029, 1049, 91047, 83330, 56054, 170701,
    222510, 122236, 14587, 261509, 82658, 32480, 166482, 148335, 287398, 116054, 287613, 253983,
    361445, 208179, 141085, 359149, 335026, 81894, 342576]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [221760, 40258, 29834, 40335, 127166, 27951, 151919, 202231, 30935, 113764, 37562, 137151,
    64644, 33562, 246948, 23337, 183862, 185131, 52728, 387, 56094, 129380, 249168, 1317, 120212,
    31642, 173450, 55048, 1203, 1305, 82226, 42037, 242795, 151949, 63877, 105077, 164667, 1029,
    120433, 1049, 91049, 10287, 10044, 127707, 80610, 165148, 226292, 266055, 219788, 2672,
    151970, 92223, 122236, 287315, 166482, 273028, 205743, 339311, 361445, 319616, 141085, 305527,
    260006, 292460, 332763, 361038]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [221760, 75412, 27430, 230802, 29834, 40258, 75453, 9123, 34172, 75457, 34188, 37554, 54379,
    75476, 9275, 40335, 127166, 119833, 113764, 230858, 54907, 27951, 126993, 143026, 129380,
    99635, 137151, 9353, 299, 75595, 249168, 52728, 145403, 242679, 83520, 75631, 86772, 151919,
    242795, 75738, 22744, 225686, 50794, 127320, 55048, 22728, 242943, 196746, 41068, 665, 151949,
    120379, 240168, 146732, 257338, 164457, 36127, 35362, 33687, 219543, 31642, 172826, 22607,
    241981, 129908, 1049, 206316, 76295, 235655, 117805, 134828, 103913, 41200, 252643, 55304,
    105077, 252671, 1029, 120433, 219929, 250441, 183862, 197982, 49529, 82316, 89529, 1203,
    89564, 91932, 56692, 12181, 164216, 1865, 147101, 25198, 51908, 32344, 14614, 67996, 41094,
    83300, 55712, 3225, 55951, 100816, 164684, 1060, 37588, 243124, 287251, 117966, 81146, 252807,
    222510, 133726, 295137, 302589, 122236, 34564, 3691, 14603, 51993, 247587, 215879, 106285,
    173963, 156458, 106661, 105724, 77161, 76753, 87371, 50277, 76442, 30204, 103456, 160558,
    104626, 183261, 128078, 25224, 173772, 314501, 226536, 56899, 151970, 251770, 110012, 241296,
    163329, 210703, 119152, 232824, 84223, 250320, 243564, 143373, 132422, 257626, 128426, 177497,
    253205, 138891, 106306, 42668, 136277, 53197, 32448, 230125, 122448, 13699, 138730, 293913,
    67097, 293988, 121855, 82658, 166482, 78683, 156468, 221628, 238258, 300151, 115471, 257669,
    81658, 205743, 32677, 340738, 32704, 314909, 339311, 294110, 253983, 361445, 84571, 332572,
    356016, 356042, 256589, 359607, 354860, 193269, 271552, 274846, 132706, 254297, 351027,
    258006, 363213, 264212, 45151, 328610, 257193, 182411, 348107, 91304, 286818, 150221, 141085,
    217912, 359149, 146639, 344327, 86223, 266381, 228948, 158639, 128964, 213167, 332763, 284011]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [37175, 22321, 54780, 81, 22278, 30935, 202231, 35346, 225906, 514, 91487, 91450, 387, 31191,
    104361, 80603, 42037, 224316, 88866, 63877, 112241, 83330, 64811, 35766, 42545, 138899,
    305032, 352846, 242734, 286038, 358219, 96965]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, -8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [37175, 257020, 22321, 54780, 22278, 50686, 81, 102355, 91487, 35346, 48229, 9467, 134581,
    31191, 197618, 80603, 129415, 224316, 104775, 91047, 83330, 173196, 112069, 104361, 138380,
    117973, 170701, 35766, 251083, 92350, 14587, 261509, 242734, 208183, 353139, 96965, 317035]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, -8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [9117, 82034, 257020, 22321, 127107, 221444, 48223, 129, 246918, 54928, 129415, 30986, 91465,
    197618, 258387, 134581, 23731, 9301, 63265, 112069, 78076, 161550, 55078, 31191, 226155,
    173196, 249276, 86035, 136649, 134238, 42545, 146059, 243081, 104775, 83330, 23468, 1507,
    76406, 64819, 138380, 42037, 117973, 42053, 248935, 209173, 35749, 163232, 89677, 66061,
    295128, 39465, 177529, 287287, 129537, 66247, 308877, 83977, 175440, 305032, 352846, 240500,
    242734, 208183, 118635, 254328, 17679, 244949, 150132, 330710, 125338, 363185, 277441, 317035,
    153860]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, -8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [37175, 29842, 22321, 81, 202231, 30935, 82034, 129, 91487, 221479, 246918, 30986, 63265, 91450,
    173196, 76406, 249276, 80603, 134238, 243081, 112241, 42037, 137758, 36260, 42545, 253410,
    53486, 66247, 263102, 67196, 305032, 352846, 242734, 329809, 208179, 209555, 353139, 277441,
    317035]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, -8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [37175, 221760, 75412, 22321, 40258, 75453, 29842, 81, 75476, 129, 30935, 40335, 75457, 127166,
    202231, 82034, 9178, 127, 126993, 30959, 249168, 91487, 80350, 151919, 113764, 50794, 27951,
    246948, 99635, 303, 22728, 225686, 290772, 37562, 242943, 151949, 196746, 33562, 52728, 76085,
    120379, 119885, 137151, 53927, 185131, 172826, 37219, 164427, 206316, 83520, 27969, 242853,
    10287, 85380, 31642, 144013, 151955, 64644, 242795, 241981, 40946, 409, 188631, 35362, 241153,
    1049, 183862, 91714, 235655, 391, 553, 51652, 127470, 219577, 222510, 92223, 50999, 89529,
    112241, 164684, 104493, 55832, 127707, 1294, 145527, 82226, 41401, 80603, 81146, 11556,
    165284, 314642, 28938, 128111, 2672, 260764, 56464, 137758, 56518, 51908, 83300, 243081,
    88866, 105077, 3225, 1029, 222232, 63931, 23383, 89564, 10044, 109968, 80610, 51721, 226292,
    101450, 155700, 224330, 65263, 78016, 261832, 252422, 290655, 226536, 151970, 151995, 223409,
    132271, 51833, 252329, 251770, 34994, 32344, 118217, 143373, 3691, 14614, 67971, 132079,
    42545, 138891, 138899, 4013, 136277, 287287, 32448, 13699, 293913, 66274, 42835, 166482,
    123207, 238241, 78683, 192371, 106740, 138983, 305032, 349313, 352846, 265449, 267003, 205743,
    94450, 242730, 329809, 253983, 209555, 354460, 150437, 141085, 363272, 125019, 295878, 213003,
    39905, 271997, 218077, 19477, 174831, 317848, 292304, 294465, 73245, 164184, 179868, 302327,
    252182, 292460, 332763, 248420, 361038, 125879]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [54780, 34172, 40905, 23203, 27486, 54802, 120212, 98399, 50223, 196946, 257540, 120498, 120231,
    75595, 38931, 1305, 56094, 231691, 56161, 65028, 38975, 226859, 36260, 3849, 171623, 115762,
    320440, 252117, 245875, 293481]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, -8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [54780, 34188, 22278, 29834, 34172, 230858, 119833, 35346, 230802, 9275, 1305, 120212, 55304,
    75595, 55048, 1317, 41094, 203230, 91049, 64811, 173772, 35766, 56899, 156458, 273028, 115762,
    361445, 228948, 293481]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, -8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [34188, 9133, 22646, 169956, 9275, 34172, 29834, 119833, 230802, 54802, 257540, 249276, 134238,
    40905, 75631, 35766, 75595, 129908, 250441, 173772, 77002, 36260, 155953, 253410, 106661,
    250357, 361445, 228948, 277441]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, -8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [54780, 34188, 22646, 29834, 40905, 23203, 230802, 54802, 196946, 98399, 50223, 63346, 257540,
    38931, 1305, 75631, 155091, 231691, 76428, 56161, 250441, 38975, 42194, 226859, 36260, 155953,
    171623, 106661, 250357, 320440, 228948, 277441]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, -8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R07.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (3,3,5) (7,-8,7) (1,0,1) R07.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (3,3,5) (7,-8,5) (1,0,1) R07.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (3,3,5) (5,-8,5) (1,0,1) R07.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (3,3,5) (5,-8,7) (1,0,1) R07.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-4,3) (1,0,1) R07.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (3,3,5) (7,-8,3) (1,0,1) R07.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (3,3,5) (7,-8,1) (1,0,1) R07.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (3,3,5) (5,-8,1) (1,0,1) R07.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (3,3,5) (5,-8,3) (1,0,1) R07.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-4,1) (1,0,1) R07.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-8,3) (1,0,1) R07.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-8,1) (1,0,1) R07.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-8,1) (1,0,1) R07.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-8,3) (1,0,1) R07.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-4,1) (1,0,1) R07.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-8,7) (1,0,1) R07.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-8,5) (1,0,1) R07.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-8,5) (1,0,1) R07.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-8,7) (1,0,1) R07.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-4,3) (1,0,1) R07.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (3,3,5) (7,-8,-1) (1,0,1) R07.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (3,3,5) (7,-8,-3) (1,0,1) R07.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (3,3,5) (5,-8,-3) (1,0,1) R07.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (3,3,5) (5,-8,-1) (1,0,1) R07.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-4,-1) (1,0,1) R07.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (3,3,5) (7,-8,-5) (1,0,1) R07.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (3,3,5) (7,-8,-7) (1,0,1) R07.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (3,3,5) (5,-8,-7) (1,0,1) R07.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (3,3,5) (5,-8,-5) (1,0,1) R07.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-4,-3) (1,0,1) R07.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-8,-5) (1,0,1) R07.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-8,-7) (1,0,1) R07.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-8,-7) (1,0,1) R07.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-8,-5) (1,0,1) R07.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-4,-3) (1,0,1) R07.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-8,-1) (1,0,1) R07.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-8,-3) (1,0,1) R07.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-8,-3) (1,0,1) R07.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-8,-1) (1,0,1) R07.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-4,-1) (1,0,1) R07.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-2,-1) (1,0,1) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-8,-1) (1,0,1) R07.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-8,-3) (1,0,1) R07.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-8,-3) (1,0,1) R07.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-8,-1) (1,0,1) R07.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-4,-1) (1,0,1) R07.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-8,-5) (1,0,1) R07.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-8,-7) (1,0,1) R07.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-8,-7) (1,0,1) R07.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-8,-5) (1,0,1) R07.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-4,-3) (1,0,1) R07.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,-8,-5) (1,0,1) R07.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,-8,-7) (1,0,1) R07.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,-8,-7) (1,0,1) R07.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,-8,-5) (1,0,1) R07.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-4,-3) (1,0,1) R07.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,-8,-1) (1,0,1) R07.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,-8,-3) (1,0,1) R07.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,-8,-3) (1,0,1) R07.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,-8,-1) (1,0,1) R07.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-4,-1) (1,0,1) R07.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-2,-1) (1,0,1) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-8,7) (1,0,1) R07.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-8,5) (1,0,1) R07.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-8,5) (1,0,1) R07.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-8,7) (1,0,1) R07.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-4,3) (1,0,1) R07.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-8,3) (1,0,1) R07.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-8,1) (1,0,1) R07.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-8,1) (1,0,1) R07.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-8,3) (1,0,1) R07.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-4,1) (1,0,1) R07.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,-8,3) (1,0,1) R07.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,-8,1) (1,0,1) R07.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,-8,1) (1,0,1) R07.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,-8,3) (1,0,1) R07.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-4,1) (1,0,1) R07.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,-8,7) (1,0,1) R07.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,-8,5) (1,0,1) R07.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,-8,5) (1,0,1) R07.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,-8,7) (1,0,1) R07.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-4,3) (1,0,1) R07.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (3,3,5) (0,-1,0) (1,0,1) R07.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (3,3,5) (0,-1,0) (1,0,1) R07.union 0 :=
  done0

end Sun273568.Quad.Geo6.R07.NegY
