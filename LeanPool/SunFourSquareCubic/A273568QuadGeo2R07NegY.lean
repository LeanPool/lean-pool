/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R07Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R07.NegY
/-- Packed bitset 0 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask0 : Nat := sunMask% [
  "f9f8bde9f8bdf9f8ecf9fcecfffcbfefffacfbf8affdfcecffffffebfafffbfaaee9f8bffdf9bfe9f8bcf9",
  "f8fcf9fcaeffffffeffdedbf8cbfef8cffbf9dffafacafbf8cbfffffffff8caffffdg17/ebfef8cbfbf9db",
  "fafacafbf8cffbf8cafffffffaffceg10/8b8fdffeebcfabff8fcbfbff8bcbaf9affffcecffffffbafafff",
  "bfaaafdfcfeb9f9b9b8f8a8b8faf8bafeaaffffffbffcfabc88fdeca9fcffffffececfeeffcffffffffae9",
  "ffffcccfcffffffaffffefefffeaeaafebd99fdbdd9fdae8afcbc8cfeffffffafacfcbf8fb9ffffffad8fe",
  "8ffffffa88fbfffffffaa8faffccffcffffffabfffafbffeaa88fbafddffdf88fa8accff9f88faeffffffa",
  "fffeg13/b999fdbfb9b9b99dbfbf99bbbbd9bffdddfdffffffbbfffbffffbbff99fbbbfbbfbbbfbbb999f9",
  "g14/bffbbe9ff9ee8ff8af8ff8beaff8af8fffaf8ff8fefffffecffdffffffaefffbfefffaaefffabffff9",
  "eecffcbf9ff9be8ffaffffffff8ff8f988fde988b8a988f8ededecedccg15/dccecffffffabfafafbfbfaa",
  "988babb9fbda988a8bb88f8b98faeg13/9bdf9e8acf8a9acf8ffffffb9bdffafacfefffdfffcfcfcffffff",
  "aafefafafefab8adfebffff9a8fcf8aaaefab8acfbffffffafacf9bfa8b9ef88bfaf8ce8afa8a8ff8cbfff",
  "ffffaf8fafffccfeffffffbffbfbfffaaaaffcbabf99b9ef8ca8af88fag12/affcefb8cfb9f898fdb998ff",
  "bca8f8b88cbfffaababf89bffcccfcffffffbafafafafabab888babf99b9b888b8ffffffb88cg10/ccfefe",
  "eefffbfbbbbbbbfbbaabaaffffffafeeafaabaafffeeeeffffffeafafafafaaaaaaabefbbbbbffffffaaaa",
  "fafeeeeeg12/b99cbbf9afbaa988eaa9b9aab99dbfaf88aaab88affddceeffffffabfafaffffffabaababb",
  "dffbb999bff999fbbfafbaffffffaf8ceabfaaffef88ffaf8cefafa8efafccffaf88ffafafefffccefffff",
  "ffaffbfffffaefbfd9ffbf99ffbf8fefaf88ffbf8cefffffffaf8cefbf88b9ef88baaf8fecafa8a8af8cbf",
  "af88a8ef98ffffccecfffffffffafaffffbaafa8babff9b9ffffffafaafag12/bf9ff9bf8cb9ffffffff88",
  "f8fca8f8ffffffbf88b8becabffefeffffffffbefafffefabffc88baffffffbc88b8bc88f8fcccfeg24/ad",
  "88e8a8a8e8e8dcbfaf88a8aac8affcccecffffffbbfffbfffaabb8a9bab9bdb9a888f8efccfcb8bcaaffff",
  "ffaf8ce8g111/effeaaabfab88efacacafa88cbfbff9bfaa88affdffefffffffbffafffafbafa9c8bfbb99",
  "bfe888ffa8f8ffb8acafffffffaf8ceffcccfdffffffedccfcecededefccffffdceceecceffcfcfdffffff",
  "eefefefeffeeecfffefdddfdecdcececccfcfccceeffffffefccecffeeffecccfcedccececececfdfdffef",
  "cceceeccfffeccecffffffeefefefefeeeeeeefefffffffdddfdecccfcg12/efccecb888b9eaf8b8edccef",
  "b9b9b9ffffffef88a8aa8cafffccecffffffeefefeffffffa888babf99b9a898b8a888f8g12/afaeeabaae",
  "bbe8acbca9cce8a8bca8bd9fbfbf9db9aeacaffcccecffffffeafefafffeaef88fbab99db9a8fca8a9acf8",
  "b88faaffffffaf8ef9ffffffeaeaf8a9c8fffcecfca8fcffbfc8f9aac8fffeeeffffffffaefafafafafag1",
  "2/aaeafaacc8f8fdccfeffffffefccfe"]

/-- Packed bitset 1 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask1 : Nat := sunMask% [
  "f9f8bde9f8bdf9f8ecf9f8ecfffcbfefffacfbf8affdfcecffffffebfafffbfaaee9f8bff9f9bfe9f8bcf9",
  "f8fcf9fcaeffffffeffdedbf8cbfef8cffbf9dffafacafbf8cbfffffffff8caffffdg17/ebfaf8cbfbf9db",
  "fafacafbf8cffbf8cafffffffaffceg10/8b8fdffeeb8fabfb8fcbfbff8bcbaf9affffcecffffffbafafff",
  "bfaaafdfcfeb9f9b9b8f8a8b8faf8bafeaaffffffbffcfabc88fdeca9fcffffffececfeeffcffffffffae9",
  "ffffcccfcffffffaffffefefffeaeaafebd99fdbd99fdae8afcbc8cfeffffffafacfcbf8fb9ffffffa98fe",
  "8ffffffa88fbfffffffaa8faffccffcffffffabfffafbffeaa88fbafddffdf88fa8a88ff9b88faeffffffa",
  "fffeg13/b999fdbfb9b9b99dbfbf99bbbb99bffdddfdffffffbbfffbfbffbbff99fbbbfbbfbbbfbbb999f9",
  "g12/bfbffbbe9ff9ee8ff8af8ff8beaff8af8fffaf8ff8fefffffecffdffffffaefffbfefffaaefffabfff",
  "f9eecffcbf9ff9be8ffaffffffff8ff8f988fde988b8a988f8ededecedccg15/dccecffffffabfafafbfbf",
  "aa988babb9fbda988a8bb88f8b98faeg13/9bdf9e8acf8a9acf8ffffffb9bdffafacfefffdfffcfcfcffff",
  "ffaafefafafefab8adfebfbff9a8fcf8aaaefab8acfbffffffafacf9bfa8b9ef88bfaf88e8afa8a8ff8cbf",
  "ffffffaf8fafffccfeffffffbffbfbfffaaaaffcbabf99b9af8ca8af88fag12/affcefb88fb9f898fdb998",
  "ffb8a8f8b88cbfffaababf89bffcccfcffffffbafafafafabab888babf99b9b888b8ffffffb88cg10/ccfe",
  "feeefffbfbbbbbbbfbbaabaaffffffafaeafaabaafffeeeeffffffaafafafafaaaaaaabefbbbbbffffffaa",
  "aafafeeeeeg12/b998bbf9afbaa988eaa9b9aab99dbfaf88aaab88affddceeffffffabfafaffffffabaaba",
  "bb9ffbb999bff999fbbbafbaffffffaf8ceabfaaffef88ffaf88efafa8efaf8cffaf88ffafafefffccefff",
  "ffffaffbfffffaefbf99ffbf99ffbf8fefaf88ffbf8cefffffffaf8cefbf88b9ef88baaf8fecafa8a8af8c",
  "bfaf88a8af98ffffccecfffffffffafaffffbaafa8babff9b9ffffffafaafag12/bf9ff9bf88b9ffffffbf",
  "88f8fca8f8ffffffbf88b8be8abffefeffffffffbefafffefabfbc88baffffffbc88b8bc88f8fcccfeg24/",
  "a988e8a8a8e8a89cbfaf88a8aa88affcccecffffffbbfffbfffaabb8a9bab9bdb9a888f8efccfcb8bcaaff",
  "ffffaf8ce8g111/effeaaabfab88efa8a8afa88cbfbff9bfaa88affdffefffffffbffafffafbafa988bfbb",
  "99bfa888ffa8f8ffb8acafffffffaf8ceffcccfdffffffedccfcecededefccffffdceceecceffcfcfdffff",
  "ffeefefefeffeeecfffefdddfdecdcececccfcfccceeffffffefccecffeeffecccfcedccececececfdfdff",
  "efcceceeccfffeccecffffffeefefefefeeeeeeefefffffffdddfdecccfcg12/efccecb888b9eaf8b8edcc",
  "efb9b9b9ffffffaf88a8aa8cafffccecffffffeefefeffffffa888babf99b9a898b8a888f8g12/afaeeaba",
  "aebbe8acbca98ce8a8bca8b99fbfbf9db9aaacaffcccecffffffaafefafffeaef88fbab99db9a8fca8a9ac",
  "f8b88faaffffffaf8ef9ffffffeaeaf8a9c8fffcecfca8fcffbfc8f9aac8fffeeeffffffffaafafafafafa",
  "g12/aaeafaa8c8f8fdccfeffffffefccfe"]

/-- Packed bitset 2 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask2 : Nat := sunMask% [
  "fffffdg37/dg21/eeg18/dfffeg17/dg130/bg24/dfffffffffbfffffbbbg12/bffbfffffffbbffffbffff",
  "ffbffffbfffbfdg17/eg13/efffffffffdg33/bfdfeg21/cbffff9ffffffaffff9g18/aeffeg18/bffffeb",
  "g17/9acg35/bfbffbfffbbbg12/bg21/bfffffbg12/bbfffbbbg21/bfffff9g17/ag23/dg17/bg17/dffff",
  "fbg17/8g113/9ffffffaffff8ffffffbg18/efffcg11/bfafffabag10/bbfffdaefffag12/bffff9bffffb",
  "ffffffafffeag18/efffeg42/baffffag23/9ffffffbffffffdfffbg12/bfffbffdg15/bfbffbbfdg10/bf",
  "fff9ffffffbg141/efeg17/ebffbffdffeg19/ebg11/9fbfff9ffffffffbg11/eg121/afffefag45/bfag1",
  "7/bg17/bg10/dfffffffffbf8fdfffag13/efffffeg17/efbbg14/dfbf9g11/eg31/bfffbg13/bffbffeff",
  "eg12/bfffbabg15/bfbefffffffffbbg133/bffffffffbfffffbffffffffbffbg44/eg35/dfffcg67/cfff",
  "eg17/cg18/efffeg24/dg18/eg16/dfffffeg30/eg23/eeg28/eeg17/efffeg17/eg120/edfffffdg16/ee",
  "g23/eg33/eg11/e"]

/-- Packed bitset 3 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask3 : Nat := sunMask% [
  "g327/bg19/eg13/eg43/bfffeg21/efffffbffffffaffffbg18/eeg27/bg17/beeg37/bffbfffbbbg34/bf",
  "ffffbg41/bfffff9g41/dg17/bg23/bg131/9ffffffbffff9ffffffbg22/cg13/bfffafbg16/affffag12/",
  "bffffbfffffbffffffaffffag18/efffeg43/affffag37/dg23/dg23/dg166/eg17/efffbfffffeg19/eg1",
  "4/bg12/bg11/eg121/afffffeg45/bfeg46/dg11/9fffffbg39/bg63/bfffbg13/bffbffeg15/bfffbabg1",
  "5/bfbefffffffffbbg133/bffffffffbg62/eg177/dg72/eg23/eeg28/eeg161/dg22/eeg23/eg46/"]

/-- Packed bitset 4 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask4 : Nat := sunMask% [
  "g43/dg22/eg18/dg152/bg24/dfffffffffbfffffbbg13/bffbffffffffbg11/bffffffffbfdg17/eg13/e",
  "fffffffffdg33/bfffeg59/effeg23/eg56/bffffffffbg14/bg93/eg23/dg173/dg11/dg29/cg13/bfffe",
  "fbg10/bfffffaffffeg12/bg22/eg22/eg43/bffffeg61/dg23/dg166/eg27/eg19/eg14/bg12/bg133/ef",
  "ffefeg45/bfeg46/dg11/cfffffeg39/bg63/bg23/effeg16/bag16/bffefffffffffbg134/bffffffffbg",
  "62/eg148/eg101/eg23/eeg28/eeg17/eg142/edg23/eg23/eg46/"]

/-- Packed bitset 5 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask5 : Nat := sunMask% [
  "g65/eeg22/eg183/bfffffbbbg12/bg10/bbffffbg35/eg13/eg47/eg21/eg12/bffffbg18/aeffeg18/bf",
  "fffebg18/ag41/bfffbbg35/bfffffbg65/ag41/bg23/bg17/eg120/affffag25/efffeg13/afffabbg16/",
  "aefffag30/affffag18/efffeg43/affffag252/eg27/eg19/eg27/bg11/eg121/afffffeg45/bfag17/bg",
  "40/bfffffbg39/bbg66/bg13/bffbffeffeg12/bfffbabg17/bg10/bbg133/bffffffffbg14/bffbg44/eg",
  "107/efffeg17/eg22/eg66/eg30/eg23/eeg28/eeg39/eg145/eg23/eg33/eg11/e"]

/-- Packed bitset 6 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask6 : Nat := sunMask% [
  "g65/eeg22/eg257/eg13/eg47/eg21/eg12/affffbg18/efffeg23/ebg18/eg41/bfffbbg41/bg19/bg45/",
  "bg41/bg23/bg17/eg120/affffag29/eg13/bfffabbg16/affffag30/affffag18/efffeg42/baffffag30",
  "/bg10/bg12/bfffbg37/bffffbffffffbg143/eg17/efffbfffffeg19/eg27/bg11/eg121/afffffeg45/b",
  "fag17/bg38/bfffffffbg39/bbg18/bg43/bfffbg13/bffbffeg20/abg17/bg145/bffffffffbfffffbfff",
  "fffffbffbg44/eg107/eg44/eg66/eg30/eg23/eg29/eeg39/eg144/eeg23/eg45/e"]

/-- Packed bitset 7 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask7 : Nat := sunMask% [
  "g22/eg11/effffeg14/effeg11/effffffffeg153/eebfffbffeg11/efbeffffeeefffffffefag11/effbf",
  "fbfbbffffffffefabffeaaffffffbffeg20/efeffeg12/aeg16/effffefffffffeeaffbfffffbfffffaeea",
  "g14/bfeeffffeg14/afffffffeefbffffffffeefag18/bg10/bffffffffeeffbffeffbffffbg138/bffeff",
  "ag35/bg17/bg11/bffeg11/efffffefffffffffefeg30/eeg10/efeffffffffeaffbfffffffefefbfeafaf",
  "fefeeg24/afeffag14/eefffffffffefefefffffffbfffbfffffffbffffbffffbaaffffaeeefabfeg17/ee",
  "ffffffffafefeaafeffaffffbfffffffefefag34/bffefffefafeffag246/bfefeeaffffeg22/eeffffffe",
  "bfefefffffffbeabfffffffbbfffffffbffbfffbfffffffbfffffffefffffffffefefffffefffefefffffe",
  "fffffeg15/eg25/efffeg19/effffffeffffffffafffefffefbbffffffffefeg10/eeg12/bffffffffefff",
  "bg34/bfffeg13/afffffafffffffffabffffafffffeg11/eg11/abg16/afafffefeg28/effbffeg10/abfb",
  "bfbbffefeeffffffffbg16/bbffffafffffefffffbffeag133/afefefbfefafeeeffffffbbfaeefffffffe",
  "g21/efbfbffbffffffffaeffffffefefffffffbfeffffeeeg33/eeeg17/eg21/efffffefffeg15/effffee",
  "g10/efeeffefeeffffffffeeeffffffffefeeeg19/eeeg15/efeg16/eeeffeeeg10/efeg15/eaffaaeeag1",
  "3/eefefeg18/bbffffaefag14/bfeeebg120/efefffffefffeeffffffeefffeeeg46/eefeffeg11/eeff"]

/-- Packed bitset 8 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask8 : Nat := sunMask% [
  "g238/bg34/bg20/bg11/bg40/eg13/eg47/eg24/eg14/eg19/eefag53/bg141/effeg80/eg154/efffeg19",
  "/bg10/bfffffaefffebg19/eg13/eeg22/ag43/bffffeg250/efag27/eg21/ebffffffffbg11/bg11/bfff",
  "ffffefffffffffefffffffefffefffffffefffffeg45/eg19/eg15/efffeg15/eg35/eg56/efffffeg10/b",
  "g54/eg37/bg13/bfffffffffeffeg37/efffffffffag143/bffefffffffbbg50/eg111/eg38/efefffffff",
  "ffefeg105/efffeeeg45/eeg18/eg123/efffffffefffeeg11/eeg50/eg14/efff"]

/-- Packed bitset 9 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask9 : Nat := sunMask% [
  "g234/bfffbg22/efeg21/effffffffbffffffffefebg35/effffeg12/aeg16/effffeg12/bfffffbfffffa",
  "efag14/bffeg19/eg19/effag53/bg241/eg32/eeg22/effbg11/bffafeffffeg56/eg28/bfffffbfffffa",
  "efeffbg33/eeg10/bg11/ag34/bffffffffbffffeg250/eeaffffeg22/eeffffffeffffeg18/bg23/bg17/",
  "eg41/eg29/eg35/efffffffffbg88/eg13/efffffefffffffffabg10/eg23/ag17/bfefffeg33/bg13/aff",
  "fffffffefeeffffffffbg16/bbffffbfffffefffffbfffbg133/efffffbfffbg11/bfeg35/bg11/bg17/bg",
  "94/eg21/eg18/eefffffffffeeg52/eg21/efeg29/eg20/eeg268/"]

/-- Packed bitset 10 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask10 : Nat := sunMask% [
  "g34/effffeg14/effeg11/eg162/eg29/eg31/bg11/bfffag50/eg21/efffffffffag15/efag17/eg19/ef",
  "ffffffeffbffffffffeffag29/bffffffffeg14/bg241/eg32/eeg10/eg11/affbfffffffffeffffefefff",
  "feeg24/eg20/efffffffffeg28/bfffffaeffffaeffffbg29/efffeeg10/bfffffffefffag34/bffefffeg",
  "257/eg29/efffffffeg23/bg11/bg29/eg41/eg29/eg26/effffffffeg98/eg13/eg15/abffffafffffeg1",
  "1/eg11/abg16/afefffefeg45/abffffffffefeeffffffffbg16/bbffffafffffefffffbfffbg133/eg21/",
  "bfeg33/bfbg11/bg26/eg35/eg45/efffeg15/efffffeg12/eeg25/efeeeg21/eg17/eg17/eeffeg31/ag2",
  "1/efefeg24/bffbg236/"]

/-- Packed bitset 11 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask11 : Nat := sunMask% [
  "g294/bg10/bbffffbg49/eg47/eg39/ag19/effeg18/bg23/bg221/bg64/eg22/bg19/efffffeg24/affff",
  "ag25/efffeg11/bfffffffbg16/aefffabg29/afffeag18/efffag43/affffag250/eg29/eg20/bg10/bg1",
  "1/bfffbg25/eg11/eg59/eg35/afffeg108/ag16/bg54/efffffeg45/bfffbffbffeffeg37/efffffffffb",
  "g154/bbg158/efffeg64/eeg96/eeg286/"]

/-- Packed bitset 12 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask12 : Nat := sunMask% [
  "ffffffeg10/eg12/effffefffeg14/effeffffffffeffeg25/eg10/eg125/eg17/bfffffeg36/bbfffffbf",
  "fffbbfffbbg19/eg29/efffffefefeg11/efffffffefag35/efeg17/afffffffeg11/effeffffffeg11/bf",
  "ffffffeg11/efffafffffbg30/bbg11/bffffbfffbbfbg16/bbfffbg13/bffffbbfffbg30/efffffaffffa",
  "g12/affffeg18/bg22/beffffebffffbbffffbg11/effffffefffffeg11/eg20/eeeffffffabfafaffffff",
  "abfafffbfffffbffefbffffeg24/eeffffaffffag12/affefffffffffefefeg18/bbfffffffffbffffffae",
  "fffabg20/effefffffafffeag10/bfffffffefffeffffefeg18/effefffffbffefffefaffffag15/eeg13/",
  "bbg11/bffbffffbbbfffbg14/bbfbfbg15/bfbbbfffbffffffbg18/efeffffffffbbfffbg12/effeffeafa",
  "g14/eafafaffffffaafafffbfbfbffffffaefffafffffeg24/bfffeeg12/afffbeg10/eeffffffabg10/ab",
  "g10/bbg10/bfffbeg18/efffffag11/efffffaffaffefffeffffeefffffffag11/bffbfffffbffbfffefag",
  "26/effffffffafffeg11/bfeffbfbg21/afbffffffaffafffffbfbffffffaffffbg21/eg13/ag12/bffaba",
  "fefafffeg10/befag11/afffffffffefffefefffeg34/eag15/abafbfbfffefeeefffffffbfffbfffffffe",
  "fffffbfffbfafffafffffefffffbg126/efffffeg11/efffffbffbbfeffbg26/affbfffffbffffffffefff",
  "ffbfffbg16/eg29/efefffeg17/efefffffffeg11/efffefefffeg15/efefffeffefffffefffeeg27/eeeg",
  "18/effeg19/eg15/eeefefefffeffffeg20/bbafffffffffefffffffffefefeg19/efffag21/efeg216/"]

/-- Packed bitset 13 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask13 : Nat := sunMask% [
  "g54/eg11/eg165/eg61/bg10/bbfffbbg49/eg21/efffffffefbg37/eg17/bg19/effeg18/bg19/effffff",
  "fffbg138/affffbg36/bg23/efffffbffffbbg16/eg24/eg21/eg19/affbg12/efbg35/affffag25/efffe",
  "g18/bbg16/affffabg29/afffeag18/efffeg37/efffefaffffag250/eg29/efffffffebg10/ebg11/bg14",
  "/bg133/afffeg49/ag17/bg40/bg107/ag19/bfffffeffeefffffffbfffbg19/afffbfffffefffffbg189/",
  "bg24/bg72/eg29/eg17/eg46/eeg18/eg22/eg16/eeg12/eg42/eg268/"]

/-- Packed bitset 14 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask14 : Nat := sunMask% [
  "g30/effffefffeg14/effeg11/eg36/eg125/eg23/eg36/bbfffffbffffbbfffbbg49/eg21/efffffffffa",
  "g35/efeg17/afffffffeg11/effeg18/bg19/efffffffffbg138/bffffbg36/bg22/bffffffbffffbbffff",
  "bg11/eg12/eg32/eeg22/ag12/effffffeg30/eg17/affefffffffffefeg20/bg17/afffffbg29/affffeg",
  "18/eg38/bffeg26/eg230/bfffeeg12/effffeg10/eeffffffebg10/ag11/bbg10/bffffeg24/ag17/ag23",
  "/ag11/bg11/bfffffag26/effffffffbg20/bfbg21/bfbffffffbffeg41/eg13/ag15/abafffag17/eg11/",
  "ag19/eg34/eag15/abafbfbfffeffeefffffffbfffbg13/bfffffafffbfffffefffffbg132/eg17/bffbbf",
  "effbg26/affffffffbffffffffefffffbfffbg16/eg35/eg17/efeg19/efffffefffeg15/efefffeg12/ee",
  "g27/eeeg21/eg19/eg15/eeeg33/bfag21/efeg264/"]

/-- Packed bitset 15 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask15 : Nat := sunMask% [
  "ffffffeg10/eg214/eg23/eg36/bffffffbffffbg25/eg29/efffffffffeg11/efffffffefbg37/eg17/eg",
  "22/eg18/bfffffffeg21/bg30/bg41/bffffbg60/bffffbg36/bg22/bffffffbffffbg24/eg39/efffffff",
  "fbfbfffffffffbfbfffbg40/eeffffeg30/eg22/bbg16/ag29/efffffaffffag18/eg10/eg18/effffffff",
  "bg152/bffffbg41/bffffffbffbfffffffbffffffbffffbg30/bfffeeg28/eeffffffebg10/ag23/bffffe",
  "g24/bg23/efffeg13/ag11/bffbg14/eg35/bg44/bffffffffbffbfffffffbffffffbffffbg75/bg66/eag",
  "28/eeg11/bg29/efffffbg195/bg91/efffffffeg21/eg17/eg46/eeg41/eg16/eefffffffeg51/eg264/"]

/-- Packed bitset 16 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask16 : Nat := sunMask% [
  "g66/eg165/eg61/bg10/bbfffbbg49/efffffefffeg11/efffffffefbg37/eg40/eg18/bg19/efffffffff",
  "bg30/bbg41/bfffbg18/bbfffbg36/affffbg36/bg23/efffffbffffbg64/eeffffffbbfbffffffffaffbf",
  "ffffffffbffefbg35/affffag25/efffeg18/bbg16/affffag30/affffag18/eg29/eg11/efffffaffffag",
  "46/bg25/bbfbg20/bbfffbffffffbg141/eeg28/eeffffffebg10/ebg26/beg132/bfffeg11/bg37/bg17/",
  "bg40/bg36/bffbg66/eag29/eg35/bfffffefffffbg189/bg24/bg72/eg29/eg17/eg46/eeg18/eg22/eg1",
  "6/eeg12/eg42/eg268/"]

/-- Packed bitset 17 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask17 : Nat := sunMask% [
  "g23/eg41/eeg22/efffffeg24/bfffffbfffffffffbg11/ag23/bfeg15/afffffffbfffbg11/eg132/eg13",
  "/efffffefffeg21/bfeg13/eg21/eg12/bffffbg18/afffeg13/afffffffffebg18/affffbg30/bfffffbf",
  "ffbbffffbg26/bfffffffffbfffffbg48/affffabffffbeg29/ag10/bg12/efffffbffffbg17/eg22/eeeg",
  "21/eeffffffaffbfffffbffaffbfaffffffbfffafffffffbfffbeg24/affffag25/efffeffffffaafffffa",
  "fffabbg16/aefffag30/afffeafffbaeg12/afffag16/bg13/bffffffefffefaffffag30/bffbffbffffbf",
  "fffbfffffffbfffbffeg10/bffbfffefffffefffeffffffbfffbbffffffbg16/eg121/bffeafffbfaffffb",
  "fffffffebffafffffeeffffffebg10/ebfbfafffffffbffbffbfffbffffbag11/eg120/afffefffffeffff",
  "fbg35/bfag17/ag38/bfbfffbfbg30/bffbg20/bfffbbg40/eefffbfag13/bffbffefffefffffffbg11/ef",
  "ffefffffffafffbg10/bbg133/bffffffffbg14/bffbg20/bffbg60/eg37/eg29/efffeg17/eg22/eg24/e",
  "g41/eg16/eeg12/eg23/eg10/efffffffeg10/eefffeg167/eeg11/eeg16/eefffffeg33/eg11/e"]

/-- Packed bitset 18 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask18 : Nat := sunMask% [
  "g23/eg41/eeg22/eg36/bg21/eg65/eg132/eg13/eg47/eg21/eg12/bffffbg18/efffeg23/ebg60/bfffb",
  "bg31/bfffffffffbg60/bffffbg41/bg18/bffffbg17/eg120/affffag25/efffeffffffeafffffafffbbb",
  "g16/aefffag30/affffag18/efffeg43/affffag36/bffffbg37/efffffeg10/bfffbfffffffbg161/efff",
  "efffffefffffffeg11/eg15/bg11/bg133/bg51/bfbg17/bg38/bfffffbfbg54/bfffbg48/eg19/efffeg1",
  "81/bg224/eg66/eg16/eeg12/eg23/eg18/eg10/eeg184/eg70/e"]

/-- Packed bitset 19 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask19 : Nat := sunMask% [
  "g66/eg81/eg25/eg15/efffffffbfffbg11/eg132/eg13/eg47/eg21/eg12/bffffbg18/afffeg13/eg29/",
  "ag41/bfffbbg31/bg64/affffbbffffbg54/efffffbffffbg17/eg120/affffag25/efffefffffffbg10/b",
  "bg16/aefffag30/afffeag18/afffeg37/efffefaffffag61/eg23/eg39/eg124/effffbg24/efffffffeb",
  "g10/ebg11/bg14/bg133/afffeg49/ag17/ag38/bfbfffbfbg101/efffbfag13/bfffffefffefffffffbg2",
  "3/afffbg10/bbg142/bg102/eg67/efffeg17/eg22/eg24/eg41/eg16/eeg12/eg23/eg18/eg10/eeg256/"]

/-- Packed bitset 20 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask20 : Nat := sunMask% [
  "g23/eg42/eg53/bg15/bg53/afffffffbfffbg11/eg132/eg13/efffffefffeg23/eg35/eg12/bffffbg18",
  "/efffeg13/ag29/bffffbg30/bg10/bg31/bg15/bg48/affffafffffbg30/ag23/efffffbffffbg17/eg47",
  "/effffffbffbffffffffaffbfaffffffbg41/affffag25/efffeg18/bbg16/affffag30/afffeafffbeeg1",
  "2/efffeg16/bg13/bg10/efaffffag41/bg19/eg10/bffbfffffffffefffeffffffbfffbfffffffbg141/e",
  "afffffeg22/eeffffffebg10/ebfffeg17/bffffbag132/bg53/bg17/bg44/bfbg30/bffbg20/bfffbg68/",
  "efffeg19/efffefffffffag374/eg24/eg41/eg16/eeg12/eg34/efffffffeg10/eeg256/"]

/-- Packed bitset 21 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask21 : Nat := sunMask% [
  "g23/eg41/eeg22/efffffeg40/bg35/bg17/ag11/bg11/eg132/eg13/efffffefffeg59/eg12/bffffbg18",
  "/efffeg13/ag29/bg35/bg10/bg31/bfffffffffbg54/affffbfffffbeg29/ag10/bg12/efffffbffffbg1",
  "7/eg120/affffag25/efffeffffffaafffffafffbbbg16/affffag30/affffaffffaeg12/efffeg41/efaf",
  "fffag72/bffffffefffffeg14/bfffffffbg138/bfffbfffffbg12/efffefffffefffffffebg10/ebg17/b",
  "fffbffffbbg184/bg58/bfffffbfbg30/bffbg20/bfffbg48/eg19/efffeg19/eg209/bffbg173/eg24/eg",
  "41/eg16/eeg12/eg23/eg18/eg10/eeg256/"]

/-- Packed bitset 22 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask22 : Nat := sunMask% [
  "ffffff66fef7e6ff6666f76f7fff666fff6666f67666f666ffffff6ff666ffffff7ffeef66f6fff6f666ff",
  "ffffe6f666feffeefff666g108/32fa22fefeff76ff6f33fa2a77ff223ffa2a3afa6232fa26g18/3ffa3fb",
  "afafb33fbff32fef2b2fb22feffeeb3fe2f3ff333f6f6f722ff2222f722ffffff6ffe6622ff22affaaefff",
  "fff23f262ffffff2ffa2f23fff322f26222f2f2f3f3fffaffaa33f622f2f223f6f6f7f2ff22f2ffaaf2ff2",
  "6fffe6ffaf722fff226fffffff2f662fffffffffa2ff2f2f3f6f662f2f2f2fbffbbfaffaffbfeaf66f6666",
  "6f6f7b7fff726fa3a76ff222ffa2226f2f266f666ffffff26f262g12/26f2f766f66626f2f2feffaafeffe",
  "a27f622g108/2fff2f6ff6ff6fff6f6ff66fffff2f6ffe6f2ff22f2ff2afffffffafff6g10/a2f2ff2ffff",
  "f26f2ff2ffaff22g13/2ff32ff6f6ff66ffef22f22f76ff2fffffff67f66f23f22g19/3ffb3f26f2ff22f2",
  "ef22ffffa2f32fffffag13/6ef6f722ff2622f2f273ff332ffa22a2f6222ff226ffffff32f262ffffff2ff",
  "f2f22f2ff66f666ffffffe6f6f6faffaa23f622b7f333f7f7f737ffb3ffffff77ff333ffb3337f37337f33",
  "fffffff37f3f3ffffff3ffb3f3ff3f337ff73bffbfbb7fb3bffffffb7f73366f66777f7f72aff3326f223f",
  "fffff2fff2faafaebg12/22f263ffffff2ffa2f22f2f7ffffff22f2f3a2f223faffab2ff6f32fff2efffff",
  "faaffaef2ff26f2ff262fff36ffffff2fff26ffffff62fff6ffffff2fff2f66fff7aaffef33fff7a2ff26f",
  "afffe33ff3f66f76f66f6ff22ff232af22f7eff23affaf322f223aafaafffffff23f263ffffff2ffa2fabf",
  "afb22fa6322f2f3aaf223fbffab23f7a32ffa23ffffff2fff33fffa237ffff32ffbf36ffe6f3fff37fffff",
  "ffffa63ffffff2ffa6f2ffff32ffb732ffaf3affa2bffffaf2ffe2322f22effffff32ff2e22f22efaffae2",
  "ffa2eaafaae62f22efffffffefaeeffffff2ffa2f22ffff26f26e22f2fea2f22efefffeffffff22f22a66f",
  "6ff22ff2ab3ff3b76ff6eaffaaa23f23a22f22effffff22f36bfffffffffe2f22f2ff32f2fa22f2fag13/7",
  "f6fef6f6e6f6f6f7f6fff7f6f7e6ffffeefffefef6f6f6f6ffe6fffffff6f6e6g13/efefff6f6e6f6f6f6f",
  "ef6e6feffeef7fff72fff226ff6f7afffaf6ff66f7fff222ffa222ff2222ff226ffffff2ff262ffffff2ff",
  "f2faff2f32ff2f22ffaf2aff222ffffaa6ff66223f626eeg17/6ff26ffffff22f23633f3b7ffffff23f266",
  "ffffff2ffa2f22f2f722f266a2f2f6aafafefaffae33f7b7f6f666fef6f7f6ff66fef666ffff76fffe66fe",
  "feeefefeeefffffff6f666fffffffffe6ffefefff6ff66fff6fef7f666fffffff7f66622ff2266f6ff22ff",
  "e2abfaaa76ff223ffa2222f622g12/2ff2f6g18/22f26a33f3ffa2f222faffaeffffff22f62a66ffff22ff",
  "2a22f62a72ff2a2fff2a66f63a22f62effffff22f66affffff2fff2f22f6fb22f66b22f7fea2f6aaffffff",
  "73f73b2fff22e6fff722ff22eeffee7aff2f2fff3233ff3322ff26ffffff22ff62g10/2f22fff3f2ff6232",
  "fff2a3ff22faffaf27ff32"]

/-- Packed bitset 23 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask23 : Nat := sunMask% [
  "g17/eg16/eeeefeg14/effeeefffffffffeeffffffffefeeeg169/efaeffefeeeg21/ebg10/bfffefefeff",
  "fbag49/bag17/bfafefffffffffaffbbffffbafafebefag17/effffffeg12/efffffffeffbffffffffeffa",
  "g14/effeg10/bbffffffffeffeffffffeffffbg241/eg15/bfffffffaffag18/eg10/eefbffffffffaefbf",
  "fag32/efffeffffffffeg20/eg25/bfffffaafaefaeffffbfffag29/aeg10/bfffffffbffebg16/eg14/bf",
  "fffffffeeg22/eg111/efeeffffffffbffbg13/afffafaafeeg29/affbg19/eg11/effffffeg11/eeg17/e",
  "g10/eeg22/effffffffbg29/eg10/ebg11/eg10/bag16/eg23/bfffffaeffffbg20/eefffffffefffbg13/",
  "affbg23/beg10/ag14/affeg36/bg16/bbffffbg29/bbg16/bg36/eeg15/aaefffffffeffeefffffffbg17",
  "/bffffbafafeeffffeg138/eg17/bfffffeg35/bg11/bg60/eg47/efffeg21/eeg11/eeg15/eeefffffffe",
  "feeeg21/eeffffffffeffeefffeg17/eeffeffeg31/bbffbg13/effefeg18/bbffffbffbfffffbg134/ebf",
  "fbffffffffaffbfafffffbbfffffffffeffffffeafffeg19/afffebefffebfffbg13/"]

/-- Packed bitset 24 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask24 : Nat := sunMask% [
  "g297/bg62/bg20/bg11/bffffffffbffbffbffbg60/bg29/bg23/bg265/bg35/bg11/bffbg98/bg11/bfff",
  "bg29/bg11/bg11/bg188/bffbg13/bfffbfbbg32/bg283/bffbg90/bg16/bbg34/bbg70/bbg38/bffffbff",
  "bg164/bg41/bg11/bg275/bbffbg43/bffbg141/bg70/bg23/"]

/-- Packed bitset 25 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask25 : Nat := sunMask% [
  "g360/bg20/bg11/bffffffffbffbfffffbg60/bg28/bg24/bg257/bfffffffbg44/bg116/bg249/bg17/bf",
  "bg257/bfffffbfffffbg50/bg23/bg11/bg14/bg164/bbg46/bg164/bg53/bg326/bg144/bg11/bfbfffff",
  "bg47/bfffffbg17/"]

/-- Packed bitset 26 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask26 : Nat := sunMask% [
  "g381/bg11/bg17/bg48/bg11/bg53/bg265/bffbg146/bfffffbfffffbg53/bg195/bg13/bfffbfbg257/b",
  "fffffbfffffbg33/bg16/bg23/bg83/bbffffbg29/bg71/bbg43/bg167/bg53/bg323/bffbg236/"]

/-- Packed bitset 27 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask27 : Nat := sunMask% [
  "g220/bg160/bg11/bg11/bffbffbg23/bbg11/bg52/bg24/bg271/bfffbg37/bg116/bg71/bg174/bg17/b",
  "g19/bg47/bg225/bg25/bffbffffffffbfffbg10/bg11/bffffffffbffbffbg134/bbg28/bbfffffffbfff",
  "bfffffffbg26/bg164/bg11/bg41/bg27/bg23/bg17/bg34/bfffffbfffffbg176/bffbg29/bg24/bg11/b",
  "g11/bfffffbg77/bg11/bg11/bg13/bg41/bfffffbg17/"]

/-- Packed bitset 28 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask28 : Nat := sunMask% [
  "g501/bg296/bg158/bg246/bg37/bg302/bg23/bg11/bg179/bg12/bg323/bg46/bg209/bg36/bg133/bg4",
  "1/bg23/"]

/-- Packed bitset 29 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask29 : Nat := sunMask% [
  "g381/bg11/bg17/bg89/bg455/bg246/bg37/bg302/bg23/bg11/bg179/bg12/bg547/bffbg29/bg170/bg",
  "41/bfffffbg17/"]

/-- Packed bitset 30 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask30 : Nat := sunMask% [
  "g13/efff6g12/7ffff6fffffffefff6g11/effffff7g28/6fefffeg118/effffffffeg27/efeffe6g63/7f",
  "7g30/7ffff7bg11/bffbffffffff3ffbg14/7bf3g23/eeffffffffeffeg22/7e7fffff6fffffffafefefff",
  "ffffffaeffbfff7fffffffff7g12/effbfefffffffffeg22/7g41/7g27/eeg126/7fffeg19/7ff6ffbg26/",
  "eef7g11/7ff7g27/effffffffeg49/3ffbff7g12/bfffffff3efffffeg40/afefff7fffffff6fffffffffe",
  "feg33/6f6g15/7g26/3ffbff7g17/bffbffffffff3ffbg14/bffbffbffbg12/bffef7e7ffffff3effbg23/",
  "eg13/bbfbg11/bff7bfff7g15/7f7fbffbg11/effffffffeffaeg17/6g10/a6fffffffafffeg17/7ffffff",
  "fbg15/efbffbffff7ffffffff3ffff7g18/7ff7f7bg11/bg18/bg11/bf3ffbffff7fffffffbg21/7g15/bf",
  "7ffffffbfffbg10/bffffffffbffaeffffff7ffffffbfffffbffaafffffeffffeeg112/eeg11/eeg18/7ff",
  "6feffffaefffffffffbg11/eef7g11/7ff3g21/ef6fffffffffeg19/efefff6fefeffeeg39/7fffff7eeff",
  "ffeeg18/bg20/afefff6feg15/affffffff3g17/7g16/efffefffff6e7feg28/7ff7fffbffb7ffffffbffa",
  "feffffff3ffaef7ffff7ffffffbbf7ffbffafefeffafffffbffef6eg12/7g15/ef6fffeeefeffeeg21/eeg",
  "16/7fffff7e6fffffffffeeg13/bfffeeg66/7bf3fffff6e6fbfffefffffffefeefffffffbeffbeg12/bff",
  "ffefffffebag10/bffffeffffffbfffeffbg10/bbfffffffeeefffffffbffbfffffe7feffff7effeg13/3f",
  "fff67ffff7beffeefffffffafffeg10/ef7bfff7ffffff3bffffbffff6g10/bf"]

/-- Packed bitset 31 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask31 : Nat := sunMask% [
  "g366/bg14/bg11/bg17/bg89/bg455/bg246/bg37/bg45/bg23/bg133/bg11/bg35/bg50/bffffffffbg14",
  "/bg11/bg14/bfffffbffbbg167/bg202/bg23/bg134/bfffffbffbg209/bg170/bg41/bfffffbg17/"]

/-- Packed bitset 32 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask32 : Nat := sunMask% [
  "g263/7g102/bg44/bg67/7g21/bfffffff7fffffffff7g92/7g155/7g29/bg29/7g11/7ff7g92/7g20/3g6",
  "1/7g45/7g138/bg37/bg22/7g15/7ffffffbg23/bg18/7g11/7g29/7g155/7g15/bf7ffffffbfffbg22/bf",
  "ffffff7ffffffbfffffbffbbg193/7g11/7ff7g113/7g47/bg50/7g69/b7g24/7ffff7ffffffbfffffbg20",
  "9/7g39/bg13/bg11/bg11/bg29/bg35/7g28/7bg29/7ffff7ffffff3g23/"]

/-- Packed bitset 33 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask33 : Nat := sunMask% [
  "g263/7g147/bg67/6g11/eg17/7fffffffff7g17/eg305/7g113/3g47/ag13/7g45/6feg197/7g46/beg17",
  "/7g11/6g11/eg17/7g23/eg23/7g23/7g99/bg12/bg46/bg11/eg127/eg23/efffffeg39/7g53/eg53/7ff",
  "fff7g169/7g11/eg17/7g233/efffffeg222/"]

/-- Packed bitset 34 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask34 : Nat := sunMask% [
  "g229/eg151/bg29/bg33/eg45/eg149/eg183/eg45/eg85/bg61/eg45/efeg133/eg41/bg13/bfffbg23/b",
  "g27/eg17/eg10/befffffffbfffeg41/efbffbg55/bg18/bg13/bffbg12/bg37/bffffffffbfffbg10/bg1",
  "1/ag14/bfffffbffbg139/eg21/effffffbefffffffffbg11/eg39/efefffffffffeg19/efefffefffefff",
  "eg53/eg45/eg17/bg47/efffffefffeg46/bffeg26/bfffffbffffffeg11/efeg35/efffefffeg21/eg25/",
  "efffffffffeg14/bg82/efffffeg156/bg30/bg10/bg21/bf"]

/-- Packed bitset 35 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask35 : Nat := sunMask% [
  "ffffffeffffffefffeg12/effffefefeg14/effefefffffffffeeg11/eefffffffffeeeffffeeffffeg110",
  "/effeffffffffeffeg13/bffffbfaffeg32/bfffbbbffffbffffbg25/eg29/afffffffefefffffffbfafef",
  "ffffffffafffffffbfafefafefafefbfffffefffffffefeffffeffefffffeffeag22/eg14/efffag10/eff",
  "ffffffeffeefffffbg10/ag19/bg17/bffffbg18/bffffbg34/bbfffffbg126/eg17/effefffffaeffffee",
  "g22/aeg10/eeg32/effffeeffeg19/effeg26/bffbfffffbfffafeefafffffbbfbefffffeg13/efffffaff",
  "ffeg18/effffffffefefffffffffeffffffffaffffffffbffeffeg19/bfffefeg109/effefffffffbafffb",
  "g18/eafbeg14/bfffbffffffbffbeffbfbg18/effbffbbg10/efffffffafffeeg12/affffeg10/eeffffff",
  "ebg10/ag11/bbg10/bffffeg13/effefeeffffaafffbg12/affaffeaffeffffeefffffffabfffbffffffbf",
  "fbfffbfbfbaafeebaefafbbffaebfbffeg10/eefffffffbg20/bfbg21/bffffffffbffaeffffffbffffffb",
  "fffffbffbffffffafffffeg115/eefffffaffeag12/affafafbfbfffeffeeffffffaafffbfffffffffeeff",
  "bfbffbafefaeffefeg19/efefffefffffeg19/efefefefffeffeeg31/efeeefffefefffeeefeffeeg12/ef",
  "ffffag17/affaffeffag17/affffffffaffffffffbffffffffaffag17/efffffeg32/ebfag14/affafeg13",
  "/bfbffeafeffaefafebbfbfffefffefffffffefeeffffffffeffeeg15/efefffffffefeeeg21/eefffffff",
  "feffeefffefffffeeefffffffffeeefeffffeeffffbg41/bffafeg18/aafefabffbfffffefefaffbeg120/",
  "eeffffaag16/bffffafbfffffefffeffffffaefffag13/bfffbfafffabefffabbfffafefffffffffe"]

/-- Packed bitset 36 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask36 : Nat := sunMask% [
  "g17/eg12/effffefefeg14/effefefffffffffeeg158/effeg20/effeg104/efffffffefeg11/effffffff",
  "fag15/efag17/eg15/efffeg22/eg14/eg280/eg26/bg29/aeg49/eeg70/afffffbbg28/affffeg18/eg68",
  "/eg111/eg10/bbg22/eaffeg14/bg14/effbg20/eg29/eeg17/eg10/eefffffffbg39/eg24/ag17/ag23/a",
  "g29/afffffbg20/effffffffbg20/bg23/bg11/aeg13/bg147/eeg15/afefffbffffffeeffffffbg29/eff",
  "ffeg138/eg17/bfffffeg47/eg26/eg35/eg17/efeg25/efffeg21/efffffffffeffeeg25/efeeeg21/eeg",
  "16/eg17/eeffeg55/efeg264/"]

/-- Packed bitset 37 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask37 : Nat := sunMask% [
  "g17/eg12/effffeg18/effffeg311/efffffffffafefffffffffag17/ag17/effffffeg11/eeg22/eg295/",
  "eg26/eg29/eeg53/eg73/bfffeg49/eg10/efffffffffeg162/efffffffbg23/efffeg53/eg17/eg11/eeg",
  "17/eg10/eeg72/bg23/eg17/bg29/afffffbg50/bg23/bg11/aeg13/bg147/eeg17/efffbffffffeefffff",
  "feg29/effefeg21/eg29/efefffeffffffeeg39/efefffffeg24/ag17/bfffffeg47/eg77/effffeg29/eg",
  "21/eeg28/efeg10/eeg21/eeg16/eg17/eeg58/eg29/bg140/eg17/bffffeg18/effffeg24/bffffebffff",
  "eg12/"]

/-- Packed bitset 38 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask38 : Nat := sunMask% [
  "g220/effffffffeg21/bg37/bfffbg11/bg87/bg17/bg24/effefffffeffeg23/eg18/ag10/eg18/bg246/",
  "eg17/eg38/eeg44/effffffffeg19/effeg26/bg77/eg10/eg53/bfffffeg109/effeffffffffeg22/efff",
  "eg14/bfffbg13/bg38/eg11/eeg17/eg10/eefffffffbg53/eg10/eeg16/efffffeg17/bbfffbg13/bg13/",
  "bfbbg50/bfbg21/bffffffffbffaeffffffbffffffbfffffbfffffffffefffffeg115/efffffffffeag12/",
  "effffafffbffffffeeffffffeffffbfffffffffeeg38/efefffffffffeg19/efffffefffeffeeg45/efeff",
  "ffeeg12/efffffag23/effag17/bffffffffag38/efffffeg50/affeg26/bfffffbffffffeg11/efeeg12/",
  "eg25/effeeg21/eeg34/eefffffffefffffbg80/efefffffeg222/"]

/-- Packed bitset 39 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask39 : Nat := sunMask% [
  "ffffffeffffffefffeg12/effffefffeg14/effefefffffffffeeg22/efeg10/eg110/effeffffffffeffe",
  "g13/bffffbg41/bffffffbffffbg87/bfffffffbfffffffffbg24/effefffffefffeg22/eg18/bg10/eg18",
  "/bg246/eg26/bfffffeeg22/aeg44/effffeg53/bg17/ag35/bg23/effffffffefeg18/affffffffbg29/e",
  "g111/effeg31/effbg15/bfffbfffffffffbeffbfbg36/efffffffefffeeg12/affffeg10/eeffffffebg1",
  "0/ag23/bffffeg16/efffffffeg17/affaffefffeg13/bg20/bffffffffeffaffbg20/eefffffffbg20/bf",
  "bg21/bffffffffbffaeffffffbffffffbg144/effeag12/effffafffbfffeffeefffffffbfffbfffffffff",
  "eeffbfbffffffffeffefeg132/efffffeg23/effbg26/ag17/eg26/eg53/efeg29/eg21/eeg12/eg25/efe",
  "eeg21/eeg16/eg17/eeefffffffeg49/eg266/"]

/-- Packed bitset 40 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask40 : Nat := sunMask% [
  "fffffffff56cfcf664fffffffcf46ffcfcfcfff464fcff64fdf57ffefcecfcf4e4fffceffef464fffffffd",
  "fd7dfffef6fcf464fcf4e4ff2326fe676efe2266fffffffabfafffffffff6226fa2726fa22fffafaaffef6",
  "e6ff2f26fe6fe6ffffffff333fff2af6fffffffa222ffe0820ff4d6cfe2a62fffffffa182fff8affff08f0",
  "fb1d71fe4cfffffffffefdecff7d75fa08f2ffffffff1f39fffffffa0c20faf920fd99f9fdddfdfd1371ff",
  "fffffff37ff99ff9ff1171ff777bfd31fffbfbfdfffffffff171g13/d1179fffffffd5575f9b9f9fc0062f",
  "c456ffef666fffffffc106fffffffff206fff2f62ff226ffffefaffffffff32e2fe4466ffffffff157bfff",
  "ffffc046ffffffffc0f20fd557dfd5b71fffffff8102ffaaabaff20a0fc4464f8002ffafaaafeffe6ff202",
  "0fa0020fffffffdf1f9ff08f0fa2622f80222g109/c022ffe677ffc026g14/888bfffffffff44eff8002ff",
  "bffbffff4efff202ffb113ffffffffd557fff0ffff8042ffc446fffa038fee57cffe67cfffffffab03ffff",
  "fffffa038faa4b8fffffffbf9fffef6feffa038fff238ffffffffb939ffa8f9fbbf39faa078fff02fffd56",
  "fff9f71ffffffff1f2fff9ab8ff112fff1420ff32fffff9b9fff4f4ff3f20ff1021g14/7cf4ff1420ff302",
  "0g109/c1128fd5f7dfcf76cfffffff811afffffffff4128f8f528ff89affaf9a8fcf5ecff2128fa0928fff",
  "ffffd99b9ff4df8f865f8fffffffd4464fffffffd866cfffffffd146ff9fcbcff14fcf90424fd042ffffea",
  "cfdf6efff2435fb0424fffffffd153dff0cf4f94424f91435fe2226fc656cfcc675fffffffc102ff888fff",
  "f2022fffffff8442ffaf8a8fcf4e4ff20f0fa88acfffffffd9139ff0ff0f80c20f80020ff88a8ffffffff8",
  "afcffffffff98afffaabaff88acff8ca9ffffaffffbafffffecfff8a8ff88a8ffffffff99fdff88f8ff8ce",
  "8ffccecfc8aa8fffffffc8ae8ffffffff9cafffffffffccecfaafaaf999bffaf8a8fefeeeffa8e8fa98a8f",
  "ffffffd99b9ff8cf8ff8ca8f888a8fe2222fc457dfcf262fffffffe546ff88fb8ff0020f84f20f8f02ffaf",
  "8affcf4e4ffa020faf024fffffffd13f9fffffffc0c20f82060fcf028fff76efef262fffffffff0affcf8b",
  "8fff4e4feff22fcf02ffef8a8fcfce4fff230fff0f0fffffffdf57dfff8f0fdf420fcf930fcf022fc456ef",
  "c8aeafffffffc142ffcffbafff0affc0422fc9faffef8aafcf4e6ff2022g13/d99fbff98fafc0422fc0026",
  "fc00f1fccffdfc03f1ffffffff30g10/02f1fa05f1f888fffaf8f9fdf5f5ffaaf9fa22f3fffffffd1ff9ff",
  "28f1fc04fff888f9fe6222fff76eff22f2ffffffff333ffeaabaff22f2ffffffff226ffefeeefef6e6fff2",
  "22fe36f2ffffffff333fff2af2ff2632fe222afffffffe45fcfef2f5fffffff8103ff88fbcffacbeffffff",
  "fa043ffffffffcf5f6ff2034fb0034g14/4cf4fa8cfcf8003effffffffddeefc0276g13/888faff0062f91",
  "5f3fffffffaffeafff4e6ff2162fa04e2fffffffd11ffff4cf6f8ff72f8006afdf9f1fdfdfdfdf371g13/b",
  "fbbbfff131fdff31fffffffbf9b9fdf7f7fff9f1fbf131fffffffff13bfff9f1fbf733fdf575"]

/-- Packed bitset 41 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask41 : Nat := sunMask% [
  "fffffffff56cfcf664fffffffcf46ffcfcfcfff464fcff64fdf57ffefcecfcf4e4fff46ffef464fffffffd",
  "f57dfffef6fcf464fcf464ff2326fe676efe2266fffffffabfafffffffff6226fa2726fa22fffafaaffef6",
  "e6ff2f26fe6f66ffffffff333fff2af6fffffffa222ffe0820ff4d6cfe2a62fffffffa182fff8affff08f0",
  "fb1d71fe4cfffffffffefde4ff7d75fa08f2ffffffff1f39fffffffa0c20faf920fd99f9fdddfdfd1371ff",
  "fffffff37ff99ff9ff1171ff7773f9317ffbfbfdfffffffff171g13/d1179fffffffd5575f9b9f9fc0062f",
  "c456ffef666fffffffc106fffffffff206fff2f62ff226ffffefaffffffff3262fe4466ffffffff157bfff",
  "ffffc046ffffffffc0f20fd557dfd5371fffffff8102ffaaabaff2020fc4464f8002ffafaaafeffe6ff202",
  "0fa0020fffffffdf1f9ff08f0fa2622f80222g109/c022ffe677ffc026g14/888bfffffffff446ff8002ff",
  "bffbffff4efff202ffb113ffffffffd557fff0ffff8042ffc446fffa038fee57cffe67cfffffffab03ffff",
  "fffffa038faa438fffffffbf9fffef6feffa038fff238ffffffffb139ffa8f9fbbf39faa078fff02fff556",
  "fff1f71ffffffff1f2fff9ab8ff112fff1420ff32fffff9b9fff4f4ff3f20ff1021g14/7cf4ff1420ff302",
  "0g109/c1128fd5f7dfcf76cfffffff8112fffffffff4128f8f528ff89affaf9a8fcf5ecff2128fa0128fff",
  "ffffd99b9ff4df8f865f8fffffffd4464fffffffd0664fffffff9146ff9fcbcff14f4f90424f9042ffbfea",
  "cfdf6efff2435fb0424fffffffd153dff0cf4f94424f91435fe2226fc656cfc4675fffffff8102ff888fff",
  "f2022fffffff8442ffaf8a8fcf4e4ff20f0fa88acfffffffd1139ff0ff0f80420f80020ff88a8ffffffff8",
  "afcffffffff98afffaabaff88acff8ca9ffffaffffbafffffecfff8a8ff88a8ffffffff99fdff88f8ff8ce",
  "8ffccecfc8aa8fffffffc8ae8ffffffff9cafffffffffccecfaafaaf999bffaf8a8fefeeeffa8e8fa98a8f",
  "ffffffd99b9ff8cf8ff8ca8f888a8fe2222fc457dfcf262fffffffe546ff88fb8ff0020f84f20f8f02ffaf",
  "8affcf4e4ff2020faf024fffffffd13f9fffffff80420f82060fcf020fff76efef262fffffffff02ffcf8b",
  "8fff464feff22fcf02ffef8a8fcf4e4fff230fff0f0fffffffdf57dfff8f0fdf420fcf130fcf022fc456ef",
  "c8aeafffffffc142ffcffbafff02ffc0422fc9faffef8aafcf4e6ff2022g13/d99fbff98fafc0422fc0026",
  "fc00f1fc4ffdfc03f1ffffffff30g10/02f1fa05f1f888fffaf8f9fdf5f5ffaaf9fa22f3fffffffd1ff9ff",
  "28f1f804fff888f9fe6222fff76eff22f2ffffffff333ffeaabaff22f2ffffffff226ffefeeefef6e6fff2",
  "22fe36f2ffffffff333fff2af2ff2632fe2222fffffffe457cfef275fffffff8103ff88fbcffacbeffffff",
  "fa043ffffffffcf5f6ff2034fb0034g14/4cf4fa8cfcf80036ffffffffddeefc0276g13/888faff0062f91",
  "5f3fffffffaffeafff4e6ff2162fa0462fffffffd11ffff4cf6f8ff72f80062fdf1f1fdfdfdfdf371g13/b",
  "fbbbfff131f9ff31fffffffbf9b9fdf7f7fff1f1fbf131fffffffff13bfff9f1fbf733fdf575"]

/-- Packed bitset 42 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask42 : Nat := sunMask% [
  "g10/effeffeeg13/cfcfcfffefffeffecfdfdfffffcfcfffffffffdfffffdfffffffffdfdfffffefefcfce",
  "cfdfcecg109/effedffffedfeffebg55/bg15/bg10/e9g11/dfdfffdg27/bfffffffffdf9fffbfffdfffff",
  "ffffbg15/dfbfbfffffffdfdfffdfdfdffffeffefffffeffeeg22/efffffeeg11/ag29/bg19/dfffdfdfff",
  "dfdfffdg13/bfbfbfff9fffdfdfdfbfbbffbfffbfffffffff9fffbg23/bfffbg121/efffffeffeg14/af8g",
  "11/ceffbfbbffbg13/9fffbf9g11/dfffffffffefcaffffceffffefffeg31/eg29/bfffffbg17/efffbg13",
  "/cg13/dg15/af9fffdfffffcfeg27/9g23/cf8fffcfcg111/dedfffffdffffedg21/9fffffdfdfffffffff",
  "9f9fffffffff9fffff9g17/dfag13/dffeg11/eeg13/bfffefffffffdffeeffffbg32/dfffffffffeffffa",
  "efdfffffeffeffffffdfefffdg13/af8ffffffeg10/dfffaf9f8g13/bf9g11/9fbfffffafafce9fffffdff",
  "fcedg11/eg15/afafffffffffdfdffffbffffbg11/bg25/effffeaffffeefffffdfffffffdfff9g21/dfff",
  "ffffff9f9bffbf9f9fffffffff9fffbf9fffffffffdfdfffffdffffffb9g17/dfcffeag13/8fff8fff8fff",
  "cffecfdffbffaf8g11/dfffbf9fffffffffdfbfbfffffffcfca8fdfcfcg111/cefffffeeffffeag17/afff",
  "8g12/bffff8fafffffffff9g17/dfffff8fafffceafffceefdfcfdfefffdfefffbg27/dfdfbfffffff8fbf",
  "ffffffffbfffffbfffffffffdfffbfff8fbfefefffdfcfdfefeeg28/bg17/bg17/bg17/bbffffafeffffbf",
  "fffeeeg17/dg17/eg16/bg42/efffffcg222/"]

/-- Packed bitset 43 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask43 : Nat := sunMask% [
  "g13/effeeg17/eg23/eg35/eg10/eeg121/effeg130/bg15/bg31/bg27/efffffeffeeg22/efffffeeg11/",
  "ag83/bg19/bfffbg13/bg23/bfffbg121/eg38/effffffffbg17/bg32/effffffffeg89/bg43/bfbg11/eg",
  "27/bg25/bfffffeg147/bg19/bg35/bg28/eeg17/eg10/eeg93/bffffffeg14/bfffag27/bfffffffffbg2",
  "7/eg15/bfag21/bg37/eg29/bg37/bfbfbg13/bfbg25/bg22/eag17/afffbffffffeefffffffffbg17/bg3",
  "05/bg17/bg127/eg10/eeg324/"]

/-- Packed bitset 44 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask44 : Nat := sunMask% [
  "g217/effeffffffffeg59/bg121/bg24/effefffffeffeg23/efffffeeg11/ag107/bg41/bg159/eeg52/e",
  "fffffeeffffffffeg67/bg65/afbfffffffffefeg53/bfffffeg112/eg34/bg17/bfbg15/bg48/eeg17/eg",
  "10/eeg61/effeffffffffeg19/ag21/bfffag13/bfbg11/bfffffffefffeg25/eg15/bfag21/bg37/effff",
  "efffffeg125/eag17/afffaffffffeefffffffffbg17/bg143/eg35/eg17/bg41/efffffefffffefffeg49",
  "/eg35/efffefefffffffffefeg29/bg53/bfffffbfefffffffffeeg96/efffffeg222/"]

/-- Packed bitset 45 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask45 : Nat := sunMask% [
  "g226/effeffeg56/bg26/eg12/dfffffdg47/dg45/dfdg13/effeg23/efffffeg12/ag59/dg27/dg15/bff",
  "fbg13/bg23/bg134/eg29/effffffffbg17/bg23/effafffffeg126/dg15/efffffdfffffcg29/dg29/cfc",
  "g111/dfdfffffdfffffdg21/dfffffdg11/dg11/dfffffdg17/dfeg13/dg14/eeg13/bfffefffffffdffef",
  "ffffbg47/bffdg15/dfefffdg13/afcffffffeg10/dfffafdf8g39/dfffffffdg33/eg79/dg11/9g34/bff",
  "ffdf9g13/bfdg43/dffffeag17/8fffcffffffeg10/cg11/dg149/dg35/dg12/bffffdg41/dfffffdfffff",
  "ffdfffffdg33/dg11/cg35/cfffefefffdfdfdg88/bffffffeffffbffffeeg96/eg228/"]

/-- Packed bitset 46 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask46 : Nat := sunMask% [
  "g10/efffffeeg13/efffeg23/eg35/eg130/effeffebg145/bg65/effeeg22/efffffeeg11/ag79/bfffbg",
  "19/bfffbg13/bg23/bg149/eg14/effffffffbg17/bg26/bg104/bg45/bg11/eg59/eg203/ag28/eeg13/b",
  "fffeg10/eeffffbg42/eg43/ag23/afffag65/eg17/ag59/eg61/bffbg20/bg26/bg23/eag17/ag10/eeg5",
  "2/bg132/bg17/bg16/bg68/eg189/eg10/eg36/eg59/eg228/"]

/-- Packed bitset 47 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask47 : Nat := sunMask% [
  "g111/7f7ffffeefffffeg28/affff6fffffeg13/7g16/bffffefefffffffffeaffeffe7ffffeffeg33/7g1",
  "3/effeffffff7fbg14/bg22/dfdfdfffffff7f5g23/5fffffffff7fffffffdfffffffffdg15/df7fdfffff",
  "ffff7fffdfdfdfff6e7ffffeffef6eg22/4efffffe7fff6effffefafffffffffeeffffdg11/7fffffffffe",
  "f4fffffffffdfff5fdfffdfffff5g21/cfcfffffffffcaffafefefffffffffee5fbfdg21/af6aff9ffbag1",
  "11/7fffefffffff6eg14/efdg21/bfffffff5fffffceffbfdbg10/7fffffffffef4affffceffff7fffeg31",
  "/7g21/ef7g39/bg21/5g15/efag11/7fffeg11/efcfffff5fffdg17/dg11/dfag121/efffcg21/dbcfbffb",
  "dfffffffbfdfffeffedfffdedfbfdbg16/dfefafdg11/5g11/eeeg13/9fefefffffffbffa7fffeaffffefe",
  "fff6fffffffffbfdbg10/7fffffcfffff4fff9fffffef6e7feffecfef6f5g21/6f6fffffffff4effafcf8f",
  "ef6ecfffffffbg13/7fffffffefffcfffbfffdg33/eg12/bfffffag16/cefffffbg16/cg11/ceg112/6eff",
  "ffffdfff6eeg21/4fcffffedfffffffffcg11/cfdfffdg11/7fdfffffffffcfffffffffcf4ffffffeefef6",
  "eg16/cfefff6f4feffe7fff7fffefcfcfcfff4fffff5fffdfffffffffdf7fffffefffdf4effdfffffcf5ef",
  "fdffeefefeeg14/cfffafff4fffeffafffffaffffdfffcffeeffffeg28/4effdfdeffcf4f5fcfffdfff7f3",
  "g21/7fffefff5fffcfffffcfbfff5f5fffefdg13/dfffdfffcfffefefffdfdf9fef6g13/6g13/efefefff6",
  "f6fffffffff6g12/e6fffeeg17/bffffffefff7bffffeag66/6g29/eg125/dg11/dg13/bfffbffffbdfdff",
  "bdg11/bg13/bg14/bffffffffbffbffdffff"]

/-- Packed bitset 48 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask48 : Nat := sunMask% [
  "g229/eg99/dfdg43/7g33/df7g11/7fffdfffdg13/eg33/7g11/ag53/5fdfffdfffff7g21/eg11/eg51/df",
  "ffbg177/eg17/7g11/6fffffefffff7fffeg117/dg15/efag11/7g59/bg121/eg81/eg29/eg17/efffffff",
  "bffb7ffffbffffffeg43/9fffffef6fffefffffefff5g33/6fffffff8g13/bg13/7fffffffefffefffbg50",
  "/bfffffbg16/eg149/6g13/eg21/6fffffffdg21/eg17/7g21/cf6fffffffefeg19/efffff6fffefffffff",
  "7fffefefeg25/df7fffffefffdf6fffdg15/eg23/afff6g59/6fffffffffdf6f5fefffdg35/5fffefffffe",
  "g11/eg15/dfffffffefffffffffdfffdfef6g13/6g21/eg11/6g17/eg18/bffffffeffffbffffebg96/eg1",
  "55/bg10/bdg11/bg13/bg14/bg14/dffff"]

/-- Packed bitset 49 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask49 : Nat := sunMask% [
  "g229/eg47/eg97/7g33/df7g11/7fffdg17/eg37/6fffffffefffffffffeg17/7fffffffffef6g59/eg51/",
  "dfffbg171/7fffffeg17/7g17/eg143/efeg27/efeg41/bg121/eg27/eg31/bg21/efag27/eg17/eg16/bf",
  "fffffeg13/bg29/9fffffefffffffffefefff7g23/6fffffffff6fffffffefef6fefffffffbg21/effffff",
  "fbg50/bfffffbg16/eg23/eg11/eg127/eg23/eg27/eg17/7g11/efffffffffcg11/eg29/efffffff7fffe",
  "g29/df7fffffefffdfefffdg15/eg53/eg33/7fffffffffdg49/eg11/7f7g19/dfffffffefffffffffdfff",
  "ffeg31/efefffffefffffffff6g13/6fffeg25/efff7bffffeg67/7g29/eg228/"]

/-- Packed bitset 50 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask50 : Nat := sunMask% [
  "g159/eg69/eg47/eg49/dg99/dfdg15/eg45/eg37/eg49/cfeg33/dg27/dfffbg139/efdg29/dg33/effff",
  "fffcg143/eg29/eg11/dg17/dg11/dfbg121/eg25/dg33/bfdg49/eg13/bfffeg37/bg29/9fffffeffffff",
  "fffefefeg23/efefffffffffcfffefffefefefefffffffbg29/bg37/eg71/cg125/efeg21/cfeg57/cffff",
  "fffffcfdfffffffffefeg23/efffeg11/efffffeg13/dg17/efffdfcfffdfffffcfffffffffefefeg15/cg",
  "11/eg17/dfffeg33/dfffdfdfffcg49/cg11/dg29/cfffffffffdfdfffeg31/efefffffefffffffffeg13/",
  "eg29/efffffffffeg97/eg228/"]

/-- Packed bitset 51 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask51 : Nat := sunMask% [
  "g217/effefffffeffeg47/effeffffffffbg39/dg35/dg17/dfffffffffdg33/dfdfdg13/eg26/eg11/eff",
  "ffffeg59/dg27/cfcg13/eg17/bg29/9fffag123/eeg14/efdg29/dfffffdfffbfdg21/efdaffffceg126/",
  "dg15/eg29/efdfffffffffdg29/dfbg147/dfdffffbg17/edfffdfffffdg17/dfeg15/dg11/eeeg13/9fef",
  "eg10/effffeag10/eg29/cfffffcfff9fffffefffffffffcfefefdg23/efffffffffcfffefffefefefcfff",
  "ffffbg25/dfffbfffdg33/eg12/bfffffag16/dg23/cg11/ceg112/eeffffffdfffeeeg21/cfcffffeg22/",
  "dg29/dfffffffffcfcffffffeffefeeg16/cfffffefffeffeffffffffefffdfcfffdfffffffffdg17/efff",
  "dfceffdfffffffdg48/bg46/dfffffdfffdfffdfffffdg39/cg11/dfdg27/cfffefefffdfdfdfefeg27/ef",
  "efefffefefffffffffeg12/eeg22/bffffffeffffbffffeag66/eg29/eg228/"]

/-- Packed bitset 52 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask52 : Nat := sunMask% [
  "g152/bfafffbeg34/bfbffffeg10/bfag14/ebeeg22/effffbg16/effeffffffffafeg10/bg10/afeag15/",
  "dfffffdg23/dg11/bg18/dg16/9g29/dffffefffeg32/bfeffffffeg16/efffffffff9g60/ceeg13/effff",
  "feffeefffffffeg30/9feeg122/bg17/dfbg10/dg17/dfffffdfffbbfbg22/dg124/dg23/deg11/cffffbg",
  "12/eg29/dg10/bffbg124/eeg21/dfffdfdag14/dfdeffffdfffbffbg16/dfeg27/eeeg13/9febefffffff",
  "ffeeg16/efffffffffbfeag22/caff9g15/efefeg23/cfefffffffffcfffefffefefefefffffffafeg23/d",
  "fffbg19/eg17/ebfffffffff9dbfffffag16/dffffbg11/bg17/dfeg14/effeeg25/effafffbfbffefffeg",
  "14/bebg16/efeg10/eeffffffffdffffffeeeg14/dfffffdceeffdfeg16/deffffdg16/dg12/dg21/efeeg",
  "16/cbbfffefffeffaffffebffefffffeffeg28/efffdfcaffdffbbffffffffdfffffdg16/dffbg10/dbfff",
  "ffbffffffffdfdg22/dg12/dbffdg49/dfffffcg11/dg11/eg17/dfffefefffdg35/ebebefffefefffffff",
  "fbefffffffffeffeefffffffebeg10/bffffffffefffebfffffag33/9ffeg14/bg14/effffffffbg17/dff",
  "eg11/eg31/b9g10/d9dg17/dg10/bg11/9fffffddg122/"]

/-- Packed bitset 53 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask53 : Nat := sunMask% [
  "g154/effffeg36/bg17/ag14/effeg56/bg26/eg21/dg23/dg47/dg29/dffffeg38/effffffeg26/dg60/e",
  "feg13/eg51/eg140/dg40/bffbg147/dg23/deg11/dg47/dg13/bg147/dfffffdg30/bg16/dfeg28/eg14/",
  "9fefeg10/eg52/cbff9g55/dg47/dfffbg164/bg23/bg39/dfffffffeg15/dfffffdcfeffdfeg39/dg12/d",
  "g130/dg16/dg13/dffffffbg46/dfffdg49/dfffffcg41/dfffefefffdg35/efefefffefefffffffffeg43",
  "/effffbfffffag33/dg59/dffeg11/eg216/"]

/-- Packed bitset 54 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask54 : Nat := sunMask% [
  "g201/eg27/eg47/eg60/dg23/dg47/dg34/eg45/eg26/dg60/dg21/efffeg182/dg215/deg29/eg29/dg13",
  "9/eg21/dg33/bg49/eg15/9fefeg27/efffffffffbg25/cfff9g15/efefeg23/dg11/cfffefffefefefeff",
  "fffffbg25/dfffbg125/efffeg25/eg11/efffeg63/efeg14/dfffffddffffdg41/dg12/dg21/efeg17/df",
  "ffffffffefffffffefffefffffeg31/efffdfcfffdg18/dg16/dg29/dfdg35/dfffdg55/cg11/dg29/dfff",
  "ffefffdg35/efefeg15/efffffffffefffeg29/efffeg40/dg59/dffeg43/bdg30/dg22/dfffffddg122/"]

/-- Packed bitset 55 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask55 : Nat := sunMask% [
  "g152/bfffffbg71/bg58/bg23/bg24/dg23/dg82/eg36/bg112/efffffeg42/bffeg122/bg17/dg215/deg",
  "11/dg17/eg29/dg161/dfffffdg17/dg29/dfeg43/9fefeg27/eg35/efffbg43/dg11/dg47/dfffbg125/e",
  "g41/eg18/bg18/efeg44/dfffffddffffdg18/dg35/dg130/dg16/dg13/dg15/dfdg35/dfffdg49/dfffff",
  "cg11/dg29/dfffffeg39/ebefeg14/befffffffffeg12/bg20/efffeg40/9g32/effffffffbg17/dffeg11",
  "/eg31/b9g30/dg10/bg17/ddg122/"]

/-- Packed bitset 56 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask56 : Nat := sunMask% [
  "g154/eg59/ag14/eg59/bfeg21/afebg21/dg23/dg82/eg38/eg110/eg17/eg32/eeg181/bffbg171/deg1",
  "1/cg47/dg161/dfffffdeg46/dfeg28/eg14/9fefeg63/eaffbg55/dg47/dfffbg164/bg23/bg47/eg15/d",
  "fffffddffffdfeg52/dg147/dg13/dffffffbg46/dbffdg49/dfffffeg23/eg23/eg39/efefeg15/eg21/e",
  "feg19/efffebfffffeg33/dffeg56/dffeg11/eg31/bdg59/ddg122/"]

/-- Packed bitset 57 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask57 : Nat := sunMask% [
  "fffffffffdecffffeg14/cfcfcfffeeefeffeffdfdfffffeeg10/dfffefceg10/dfffffefefdfdfffdffec",
  "ffffbfffffeg32/effefffbefffefeeg14/eg14/bg17/afffffbbffffeffebfeg16/efffffeg34/beg21/b",
  "bfbg10/df9fffdfdffdg17/dffdffdffdffffffffbdfffbg30/bg11/ddfffbbff9ffdffbffdffffeffeg23",
  "/efffffeeffbfeg21/dfefffffffffbg11/9g17/dffdffdg16/bbffbffffffffddfdfffffffbg13/dfdfbb",
  "g12/dfffffffffbbffff99ffbg110/dg41/dfeffffffffbffbg14/b9fbg23/bg10/dfdfffdfcg27/dfdfff",
  "efcfffffffbfdg11/dfdfffeg10/bffffffcfdfbbg17/dfefffdg17/defefffdeffffcfcg23/dffddeg22/",
  "dbfffffa8g111/dfdfffffdg27/dfdfffdecfffdeffffdbg10/dfdfffdbg10/dfffffdf8g13/dfffdfffff",
  "fffdfeg14/9fffcffdffcg16/ag33/dffcf9dfbff9dfbdfffffffffdg21/9fdg17/dfffbfdg17/dg11/dg1",
  "1/dfff9fffdfffdg28/beg11/eg23/dffffbg11/bdg22/dfb9ffffffffdg34/9bdbffbfdg11/dfdff9dbg1",
  "5/ddf9ffbfbff9dfb9ffffffffdffdffffeg15/9ff8ffdcecffdfecfffffffffcg11/dfdg14/bg11/9dbg1",
  "18/dbbfffdffff9g20/bffffffffddffffbfbffffdbg10/dg17/dffffddffff9dg13/dffdffdfeg24/dffd",
  "ffddfdfffefffffcg13/dfffeg21/dg41/efefeg15/efffefeeg14/efeg19/eg10/eg12/dfeg17/a9ffeg1",
  "3/bbfbg21/9fbg15/dffcfb9fffff9fbeg216/"]

/-- Packed bitset 58 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask58 : Nat := sunMask% [
  "fffffffffdg21/cfffcfffffefefffffdg19/dfffffdg11/dfffffefefdfdfffdfffcg10/eg32/effeffff",
  "ffffeg50/efffffbfffffeffeffeg100/dg28/dg12/dfffbg43/dg10/dffbfffffffeffeg23/effffffeg2",
  "6/dg23/dg17/dfffffdg16/bfffbffffffffddfffffffffbg13/dfffbg23/bg120/dg41/dfeffffffffbg1",
  "7/bdg25/bg52/eg47/efffbg18/dfffffdg24/dfffffcfeg23/dffddg23/dfffffffcg111/dfdfffffdg27",
  "/dfffffdecg21/dfdfffdg11/dfffffdf8g13/dfffdg10/eg14/9fffcffdffcg53/cfffffffdg13/dg21/b",
  "g23/bg19/dg11/dg11/dg11/dg65/dg40/dfbdffffffffdg34/9fdg17/dfdg20/ddfdg23/dffffeg15/dff",
  "8ffdcfcffdfecfffffffffeg11/dfdg26/ddbg118/dfbfffdffffdg20/bg33/dg17/dffffddffffddg13/d",
  "fffffffeg24/dffdffddfdfffffffffeg13/dg91/efeg37/eg10/eg36/eg59/eg228/"]

/-- Packed bitset 59 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask59 : Nat := sunMask% [
  "g154/eg41/bg17/ag14/effeg102/dg26/dffdg65/dg13/effeg29/eg69/dffdg43/bg17/bg197/bg17/bg",
  "131/bg18/dg24/eg11/cg25/dfffdg23/dfffffff9g119/dg27/dfdfffdeg22/dfdfffdg17/df8g28/eg14",
  "/9fffeg64/bff9g37/dg17/dfffbg19/dg23/dfffbfffdg33/eg35/dg52/dg37/bffbg19/dg40/dffdffff",
  "eg15/dffdffdcfcffdfeg22/dfdg27/dg130/dg37/bg46/dg16/dffdg26/dffdffddg25/dg67/efefeg59/",
  "eg10/eg33/dg59/dffcg11/eg216/"]

/-- Packed bitset 60 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask60 : Nat := sunMask% [
  "g154/effffeg54/eg14/eg61/eg21/bffbg18/dffdg23/dffdg61/bfff9ffffffffdffffeg38/eg23/eg42",
  "/dg19/bfffbg19/bg17/bg197/bg17/bffbg70/dg57/bg18/dfffffdg17/dg12/cg25/dfffdg31/dg147/d",
  "fffffdeg22/dg23/dfag28/eg14/9fffcffdffdg50/dffcffffbffbdg54/dfffbg19/dg23/dfffbg73/dg9",
  "0/bg23/bg42/dffffeg15/dffdffddffffdfedg21/dfdg27/dg161/dffffffbg46/dg16/dffffeg24/dffd",
  "ffddfdfffeg19/dfffeg63/efffeg15/efffeg17/efeg19/eg10/eg36/eg40/bg18/eg228/"]

/-- Packed bitset 61 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask61 : Nat := sunMask% [
  "fffffffffdfcg19/cfffcg13/dg19/dg23/efefffffffdfffcg106/eg14/ebg82/bbg18/dffffdg23/dg47",
  "/bg12/dfffbbffbg13/eg36/bg25/eg21/bg40/bbffbg19/bg17/bbg23/bfffffbg166/bffbg14/bbg108/",
  "eg10/bg10/bg18/dfffffdg17/dg42/dg23/dfffffffdg166/bg10/dg17/dfffffdfbg28/eg14/9fffcffd",
  "ffcg16/ag36/cfbdfbfffffbg178/dg17/dg34/dg34/9bg18/dfdffbfbg15/ddfdfffffff9dfbdg11/dfff",
  "feg21/dfecg15/eg11/dfdg14/bg11/9dbg150/bg22/bg39/dg22/eg24/dffdg15/eg13/dfffeg63/efffe",
  "g19/efeeg14/efeg19/eg10/eg32/bfffeg38/bfbg18/effbg225/"]

/-- Packed bitset 62 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask62 : Nat := sunMask% [
  "fdddddcccfcceefeeeffccccg12/cceffedcccffddfffdeeeeefffffffceecdcdffdfdffffffcdedceefcc",
  "fcdfddfdccdccc9d999bef9f8a8c9988ffbbaadf9f88ffffffccddccdcfdecafb9f8g12/8cb9d8ce9988cc",
  "ff888df9988f9999ffffffaefbead99fbfcf8fa9a88fabffafa9cfcfefffffffdddfffdcfffdb9bff9g12/",
  "9dbff9cf9fa9888fa9abafab8f8fb9999fb9ccfffdfb9bdbfa8f8afef98affccceg13/ecfcefecceefaa8f",
  "afbafaafffffffaabfafa8c8afecf8affab8affffffff999bfbb8caf999dbf8efdbfa89caff99caff89cbf",
  "fffffffcdcefccdeef8b9faffaffafffffff8f9dafbc9ceff8fcff9f9dbff99fef999dbf899eaf9ffbbd99",
  "fbb99999bff99fbdf99fbffffffddddffdfdfff9df9fbbbfbbbffffff99b9dbdb9f9f999f9b99b99bfffff",
  "f99b99bfbbbfbd999f9c89fc8888888ff8989cf8898ffffffcccccddcccecf9a8f8aaaaaffffffff8fad8c",
  "af8a8888f8889afc8cfccfcffffff8898c8b99999c8af88g10/8ccffcccg12/dcccec99b9fbbbbbbffffff",
  "f88a8d8db99d9888f8a89e9c8ffffff99fb9988b8d8fbbbfbeaaffaabfafaffaafaffbbg15/eeefeaabafa",
  "g12/bbbbfbeaaafaffffffabbffaeffefebbbffbfabffb9fd99bcfcfa88fcf88ffc88cdfd99fffffffcfdc",
  "cddfccfcffffffaffaabffffff8fe8d8efc888cfcfcc8ff988efeaba9ff999cff8c89db999c8ff98f88888",
  "ff8888cf8889ffffffcccccffcececdcfcfcaaaaaaffffffccecdcca88ca888f88fbabef8ff8999999f9ee",
  "feefdd9999dc8fb88cf888ff8888cf8f8cffffffccccdcdcccecffffffbfbbbbffffff8ea8dcce8c889c8f",
  "888da988ff88b89df9998c98d8999f99ffffff888f88ff8f88cf8f88ffffffcecfdcdccfec88afffaaafff",
  "ffffffeaaffaca8f89fffffff9af88af8f98999f999dffd99bfbb9d9fff999fd99fffa98effaaaffffffcc",
  "ffdcdcfceccffcfcaafaaaffffff88fad8eefdcc88ff88c9f9f8fffffffbf99dffffff9fb999ffaf8a8ff8",
  "88ffa8a8cfa988ffffffcffcfcdfecee8fa8f8afaaaaffffff9ff9d9cfa8888faf888fadc88fe8989fbfd9",
  "9fb9d9bf9999ffffffd99999fff999df99bfffffffddddddg12/bbbbbbffffffddfddddb99d999bf99ddff",
  "dddf9d999999999999ddffffffff8f88fc8a88ffaaaaff8898fffffffdddfdfcccecf8b9f8g13/eecdcfaf",
  "c88fa8f88ffa988ff9d99f99999f898e999f9b9c8fff88af8aafff8a8cffcecffffffccfcefdefcecaafaf",
  "aaafaafffffff88fffacaffac88ffecf9fbb88ff8bf99f9b999f9f9df99d9ff9f99ff9d99ffdddddfd999f",
  "fffffdfddddffffff9fbff9g12/9fb9dfffbbbbffffff9fb9fd9f99999f999fdfddddddddddc88f8fccccd",
  "cff8f88ff999fffffffdccfccdcccec88aaf8aaaabaffffff8ab8d8ce88a8888f8c89a988ffffff9d999f8",
  "8d8c9ffffffefefeeffffffffeeeeg12/efeeeeffefeeefeefeefeeeeffffffefeefeefeeeg11/eeffeefe",
  "ffffffeffeeebbbfbbfaffaaefffeeffbfbbffbg16/eefeeabaffaeeefeeffffffaabfffebafabaeafabab",
  "ffafafafbabbbffbfffffff99999f88f88f8f888ffaaabffaaaafffffffcccccffddfdf8a9f9faaabaffff",
  "fff9a8d8fa8888f8fff8f9adf8ffa898f999f9f898c8g108/"]

/-- Packed bitset 63 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask63 : Nat := sunMask% [
  "fdddddcccfcceefeeeffccccg12/cceffedcccffddfffdeeeeefffffffceecdcdffdfdffffffcdedceefcc",
  "fcdfddfdccdccc9d999bcf9f8a8c9988ffbbaadf9f88ffffffccddccdcfdecafb9f8g12/8cb9d8ce99888c",
  "ff888db9988f9999ffffffaefbea999fbfcf8fa9a88fabffafa9cfcfefffffffdddfffdcfffdb9bff9g12/",
  "99bff9cf9fa9888fa9abafab8f8fb9999fb9ccfffdfb9b9bfa8f8afaf98affccceg13/ecfcefecceefaa8f",
  "afbafaafffffffaabfafa888afa8f8affab8afffffffb999bfbb8caf999dbf8afdbfa89caff99caff89cbf",
  "fffffffcdcefccdeef8b9faffabfafffffff8f9dafb89caff8fcff9f9dbff99faf999dbf899eaf9ffbbd99",
  "fbb99999bff99fbdf99fbffffffddddffdfdfff99f9fbbbbbbbffffff99b9dbdb9f9b999f9b99b99bfffff",
  "f99b99bfbbbfb9999f9c89f88888888ff8989cf8898ffffffcccccddcccecf9a8f8aaaaaffffffff8fad8c",
  "af8a8888f8889af88cfccfcffffff8898c8999999c8af88g10/88cffcccg12/dcccec99b9fbbbbbbbfffff",
  "f88a8d8db9999888f8a89a988ffffff99fb9988b8d8fbbbfbeaaffaabfafaffaafaffbbfbg13/eeefeaaba",
  "fag12/bbbbfbeaaafaffffffabbffaeffefebbbffbfabffb9fd99bcfcfa88fcf88ffc888dfd99fffffffcf",
  "dccddfccfcffffffaffaabffffff8fe8d8efc888cfcfcc8ff988afeaba9ff9998ff8c899b999c8ff98f888",
  "88ff8888cf8889ffffffcccccffcececdcfcfcaaaaaaffffffccecdcca888a888f88fbabaf8ff8999999f9",
  "eefeef9d9999dc8fb88cf888ff8888cf8f88ffffffccccdcdcccecffffffbfbbbbffffff8ea8d8ce88889c",
  "8f888da988ff88b89db9998c98d8999f99ffffff888f88ff8f88cf8f88ffffffcecfdcdccfec88afffaaaf",
  "ffffffffaaaffaca8f89fffffff9af88af8f98999f9999ffd99bfbb9d9fff999f999fffa98effaaaffffff",
  "ccffdcdcfceccffcfcaafaaaffffff88fad8eefdcc88ff8889f9f8fffffffbf999ffffff9fb999ffaf8a8f",
  "f888ffa8a8cfa988ffffffcffcfcdfecee8fa8f8afaaaaffffff9ff9d9cfa8888faf888fa9888fa8989fbf",
  "999fb9d99f9999ffffff999999fff999df99bfffffffddddddg12/bbbbbbffffffddfddddb999999bf99dd",
  "ffdd9f99999999999999d9ffffffff8f88f88a88ffaaaaff8898fffffffdddfdfcccecf8b9f8g13/eecdcf",
  "af888fa8f88ffa988ff9999f99999f898e999f9b9c8fff88af8aafff8a8cffcecffffffccfcefdefcecaaf",
  "afaaafaafffffff88fffacaffa888ffa8f9fbb88ff8bf99f9b999f9f99f9999df9f99ff9999ffdddddf999",
  "9ffffffdfddddffffff9fbff9g12/9fb9dfffbbbbffffff9fb9f99f99999f999fdfddddddddddc88f8fccc",
  "cdcff8f88ff999fffffffdccfccdcccec88aaf8aaaabaffffff8ab8d8ca88a8888f8889a988ffffff99999",
  "f8898c9ffffffefefeeffffffffeeeeg12/efeeeeffefeeefeefeefeeeeffffffefeefeefeeeg11/eeffee",
  "feffffffeffeeebbbfbbfaffaaefffeeffbfbbffbg16/eefeeabaffaeeefeeffffffaabfffebafabaaafab",
  "abffafafafbabbbffbfffffff99999f88f88f8f888ffaaabffaaaafffffffcccccffddfdf8a9f9faaabaff",
  "fffff9a8d8fa8888f8fff8f9a9f8ffa898f999f9f898c8g108/"]

/-- Packed bitset 64 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask64 : Nat := sunMask% [
  "ffffffefffffeffffefffffeg42/eg28/eg34/baffffaag16/eeg18/effffaffffaaffffaefffffbbfffbb",
  "g10/eeg151/effeefffffffbg11/afbfefaffaeffffbg16/bbfffffeeg15/bebffffeffffffbg10/eg32/b",
  "ffefffffeffbfffbfffffffbfffbg18/bbfffffffffbg30/bbg17/bffbg19/bbffbg13/efffffaffbfafff",
  "bfbeg29/affbg19/aeffffebffffbg17/effffffeag15/eeg22/effffffbbfbffffffffaafbfafbfffbaaf",
  "ffeg12/bbfbfffffffeg12/abfffag25/efffeg18/bbfffffffffeffffffaffffaeg23/efffafafffeafff",
  "baeffffbfffffffefffeffffffeffffffbffbffffffffafffffffffbbffffffaffffaffffffbfffbbg13/a",
  "fffffbfbeg23/effeffefffffffbafbfffffffffefffefafffffaffaffbffffbg27/bfbffbfffffbbg31/b",
  "ffbffffffffbffbg14/bg36/bffeaffffaeefffeeffffffeefffffefffeffffffeag10/eafffaffffabfff",
  "ffffbfffbefffbafbffbbg124/bg17/bg47/bg46/bfffffbg32/bffbg20/bfffbg16/bbg29/eafffffag13",
  "/efffeg19/efffefaffaafafffefffffefffffffbfbbbg124/bffffffbg11/bg39/bffffffbbg17/bfffbg",
  "122/efffeg11/eg23/eeffffffeg11/efffffffffeg12/eg16/eefffffffeffffeffffeffffbbg19/efffe",
  "fffffffeg10/aag14/bg13/bbfffbg43/eg29/bfffffafffffafffffbg11/bg118/"]

/-- Packed bitset 65 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask65 : Nat := sunMask% [
  "g23/eg42/eg28/eg34/bfffffbg53/afffffffbfffbg11/eg152/effeeg23/eg10/bg41/ebg22/eg56/bff",
  "fbg18/bg10/bg31/bg40/bbffbg19/bffbfbfffbfbeg29/ag23/efffffbffffbg17/eg23/eeg29/bg23/ag",
  "17/bg23/abfffag25/efffeg18/bbg16/affffag28/bfafffeafffbaeg12/efffeffffffeg36/affffafff",
  "fffbfffbbg13/bfffffffbg38/bg12/efffefffffffag10/bg148/eg12/eefffffefffefffffffbg11/bff",
  "fbg13/bfffbffffbbg130/bg112/bfffffbg32/bg23/bfffbg16/bbg30/eg19/efffeg19/efffeg154/bg2",
  "27/eg24/eg41/eg16/eeg12/eg30/efffefffffffeg10/eeg77/eg29/bg11/afffffbg130/"]

/-- Packed bitset 66 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask66 : Nat := sunMask% [
  "g23/eg42/eg28/eg34/bg59/afffffffbfffbg11/eg152/efffeg23/eg27/bfffffffeg16/ebg22/eg48/b",
  "g11/bg18/bg10/bg31/bg17/bffbg19/bbg22/affffbfffffbg30/ag23/efffffbffffbg41/eg23/efffff",
  "fbbg10/affbfafbffffabg16/bbg22/affffag25/efffeg18/bbg16/affffag28/bfafffeafffbbeg12/ef",
  "ffeffffffeg18/afffffffffbfffffffaffffaffffffbfffbbg49/eg10/bg12/efffefbfffffaffbffffff",
  "fbg141/eafffffeg12/eefffffefffeffffffeeg10/eafffeg13/bfffbefffbag196/bg52/bg32/bg23/bf",
  "ffbg17/bg54/eg23/eg17/eg136/bg58/bffffffbg22/bg163/eg41/eg16/eeg12/efffffffffbbg23/eff",
  "fffffeg10/eeg28/bbfffbg43/eg29/bfffffbfffffafffffbg130/"]

/-- Packed bitset 67 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask67 : Nat := sunMask% [
  "g17/eg77/eg34/bag22/eeg23/affffaaffffbg11/bbg10/eeg154/eefffffffbg11/afbfefbg32/eeg40/",
  "eg35/eg54/bg31/bg17/bffbg146/eg15/eg23/efffffffbg11/afbfafbfffbfbg19/bfffffffeg17/ag29",
  "/eg19/bfffffffffeg11/ag28/afffffeafffbbg17/effffffeg28/bg12/ag10/bg14/effffffffeg23/ef",
  "feg11/bg11/efffffafffffbfffffbg44/bg108/eg13/efffffefffeg47/eg249/bg60/bg72/eg23/effff",
  "aag11/eg10/bg125/bg252/eg28/eg12/eg16/eeg17/effffbbg43/ag77/eg29/bfffffafffffbfffffbg1",
  "30/"]

/-- Packed bitset 68 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask68 : Nat := sunMask% [
  "ffffffeg59/eg28/eg34/bg23/eg43/bfffbg11/eg155/eeg23/eg53/bg22/eg35/eg43/bg10/bg31/bg17",
  "/bffbg19/bg142/eg23/effffffbbg17/bffffbag16/bg10/eg12/abfffag48/bbfffffffffeffffffafff",
  "fag24/efffffafffeafffbeeg16/effffffeg18/afffffffffbfffffffeffffaffffffbfffbg23/eg23/ef",
  "ffffefffffffbg12/efffffafffffag10/bg148/eg12/eefffffefffeg178/bg65/bg52/bg32/bg23/bfff",
  "bg48/eg23/eg23/effffeeg148/bg211/eg15/eg24/effffffeg34/eg16/eeg12/effffeffffbbg31/eg10",
  "/aag28/bg48/eg35/efffffeg136/"]

/-- Packed bitset 69 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask69 : Nat := sunMask% [
  "ffffffefffeeefffeefffffeg13/eg28/effffeg18/effffeg18/efffeag10/bag16/efffffeeg18/affff",
  "affffbbffffbbafffbaafffbbg10/eeffffffefffabefffebg59/bbfffbbefffffafffbbbffffbg13/affa",
  "ag25/effeffeffeefffffffbfffafffffffafbfeffffbbffffbbfffbbbg16/eefffffffeffffffffeeffff",
  "fag16/effffffeg11/afffffffefffag17/bg11/bg13/bffbbbg41/bbfffbffffffbbfffbfbffbfbbffbbg",
  "12/bbfffbg120/eaffaag31/effeeffffffbbfbffffffffaafbfafbfbfbbbffbbbfffefffffffbbfbbbg12",
  "/eefffeaffffafffffag19/efffeg18/bbfffbfffffbffffffaffffaeffffffbfffbg12/efffafafffeaff",
  "fbbg13/efffeffffffeffffffbffbfbffffffaffffafffbbfffffffafffaaffffffbfffbbffffeeg115/ef",
  "ffebffffbfffbbag12/eefffffeffeefffffffffbfbffffffaefbfeffffbbfffffbaffbaaffffbag24/aff",
  "feaffffbeg12/efffffffffeeffffffag11/ebfffag18/afffbeg19/bfffbbffffbfffbfag12/eefffffef",
  "feeffffffbafffaffffffbbfbfbg12/effbfffffffffbfbg18/eebffffefffbbag30/bffbffffffffbffbf",
  "ffffbbbffffffbfffeabffffabffffbg27/bbg31/bbfbg15/bfbffbbffbg14/bffbg23/eag28/eeg23/eff",
  "ffbbfffffbfffbeafffffbfffbbbg124/bbfffffbg51/bfffffbbbg16/bbfffbg25/efffffag23/effffff",
  "bffbfaffffffbafbfafffbfbbbffffbffbfaffffffbffbg14/efffeeg11/eg22/eeffffffeffffeffffffe",
  "ffffeg16/eefffffeg10/eefffffffaffbaeffffeffffbbg23/efffffffefffeg23/bg12/bbfffbg222/"]

/-- Packed bitset 70 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask70 : Nat := sunMask% [
  "ffffffefffffeffffefffffeg42/eg28/eg34/bg17/eg25/efffffffffbfffffbfffffffafffbg11/eg146",
  "/efffffefffeg19/efbfeg35/eg16/eg23/eg48/bg11/bg18/bg41/bbg15/bfbffbg19/bbg124/eeg39/ef",
  "fffffbbfbffffffffaafbfafbffffbbffffbg11/bbg22/affffag25/efffeg18/bbg16/affffafffffffbf",
  "ffbg12/efffbfafffeafffbbg13/efffeffffffeg18/affffafffbbfffffffaffffaffffffbfffbbffffeg",
  "121/bffffbfffbbbg33/bffffffffbffbffffffbbffffffbg39/eeffffbeg23/effffffeg11/ebfffeg18/",
  "efffbeg142/bbg52/bbg11/bg39/bbg31/bffbg20/bfffbg17/bg54/eg23/effffbbg11/efffffbfffbbbg",
  "124/bg58/bfffffbbg17/bffffbg122/eg39/eeg41/eg16/eeg10/bfefffffffffbbg31/eg40/bbfffbg22",
  "2/"]

/-- Packed bitset 71 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask71 : Nat := sunMask% [
  "ffffffefffffeffffeg48/eg28/eg136/eg60/bg99/bfffffffbg37/effffffffeeg22/effffffeg11/ag2",
  "9/bg30/bg41/bbfffbg13/bg22/bbfffbg120/eeg38/efffffffbbfbfffffffffbfbfffbfbg38/eeffffef",
  "fffeg25/efffeg18/bbfffffffffbffffffbffffbfffffffbfffbg12/efffffbffffbg18/eg10/eg18/aff",
  "ffffffbg20/bffffbfffffeg144/eg20/bfbfffffffffbfffffffbffffffbffffbg30/afffeeg28/eeffff",
  "ffag11/eg23/bffffeg48/eg17/bg11/bffbg50/bffffeg39/bffffffffbffbfffffffbffffffbffffbbff",
  "ffefffffbg63/bg17/bg24/bg23/eag28/eeg47/bffffbbg183/bg97/eg143/eg10/eefffffffeffffeg42",
  "/efffeg36/bbfffbg222/"]

/-- Packed bitset 72 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask72 : Nat := sunMask% [
  "g17/eg77/eg130/efffffebg59/bg85/bg31/bbbg25/effffffffeg23/eg48/bg73/bg17/bffbg20/bg125",
  "/eg38/effffffffbg17/bg26/bg24/eg29/eg41/bfffffffbg20/effffffbg22/effffffeg52/bfffffeeg",
  "119/eg34/eefffffffffbg18/bbfffffffffbbbfffffag58/eeg47/eg137/eg71/bfffffag69/bg15/bg26",
  "/bg23/eag28/eeg39/bfbfffffbffffbg132/bg293/eg10/eeg97/bg226/"]

/-- Packed bitset 73 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask73 : Nat := sunMask% [
  "g11/efffffefffffeg71/eg23/bg10/bag22/eeg23/affffbbffffbg11/bbg10/eeg118/bbg43/bg11/bfb",
  "ffffffbbg11/bg58/eg122/bg17/bffbg146/efffeg35/efffffffbg11/afbfafbfffbfbg17/bfbg25/aff",
  "fffag23/eg19/bg21/bfffffffbg20/affffffbffffbg17/effffffefffffffffbg18/bg12/bg10/bg136/",
  "bbbg33/bg11/bffffffbbg52/beg23/eg46/beg131/efffffeg71/bfffffag33/bbg34/bg24/bg71/eeg23",
  "/eg17/bfffffbffffbg125/bg65/bg17/bg131/eeg34/eeg47/eg10/eeg11/bfffffeffffbbg73/bg226/"]

/-- Packed bitset 74 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask74 : Nat := sunMask% [
  "ffdffdffdffcfffffeg25/eddfffdg19/dfffffdfdg15/efefffdfffddcfffdfddfffffeag27/dfffcfdee",
  "fff9g21/effcefffffffdfddffffdfbfffffffffbeag116/bfbbfffffbg20/dfdfffddffffb9fffbg30/bb",
  "9bfffffffffddffbb9dbffdfdg35/cffeffffffbg23/dfcg21/9g17/9ffbffdfdbg26/dg10/bfbg11/dfff",
  "bbg23/b9fffbbbfbg109/ddffffffffeg32/dffcf9bbfffbg11/dfffffb9ffbfffffffdg11/9fbffffbbf8",
  "g17/ag27/efeg25/ebefefffffffbbffbfffefffbg12/dddfffdfafffdff9g20/ddcfffdefcfffffffffbb",
  "g10/ddfffdddg10/bbbfffffffffd9ffffcccg110/ddfffffffag26/dcffffdceefffffffffbbg10/dffff",
  "dcaafffffffff9bbffd8fbg13/dffddg32/dfdcfdffecg44/dffcf9df9ffdffddg111/dfdffbffbfffffdg",
  "21/dfdg27/dfdffbefdffffffffbdf9fffff9ffbfffffb9fbffddddfffffffd9ffdg39/bbffffffffdfddd",
  "fbbg10/dffddff9dfdfffffffbfbg10/bfb9ffffeag20/ddfdffdfecffb9g17/dfdg14/b9b9ff9ffbff9db",
  "fff99e9g112/ddffbfb9ff9fd9g52/dg18/dff9fffff9fdfffffddffddfdfffffffcdffdg20/dffdffffff",
  "fefefffffeg13/dfefeeffffffffdfdfdfffffffdddg65/eeg16/eg17/efefffffffffeeeg11/bfffffeg3",
  "1/bbffffeg18/bfbbg17/efbbg225/"]

/-- Packed bitset 75 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask75 : Nat := sunMask% [
  "g11/efffffeg77/eg22/eag31/effeeg25/effeeg17/bg10/eeg118/bbfffffbg37/bg31/bfbg58/eg35/e",
  "g42/bg43/bg17/bg153/eg35/efffffffbg17/bfffbg19/bfbfffffffeg17/ag59/eg11/bg28/affffffbg",
  "22/effffffefffffffffbg29/bbbg10/bg203/bffffffbg59/eg47/efbg207/bfffffbg69/bg66/eag28/e",
  "eg39/bfbfffffbffffbg125/bbfffffbg293/eg10/eeg11/bfffffeg77/efbg226/"]

/-- Packed bitset 76 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask76 : Nat := sunMask% [
  "g11/eg83/eg22/eg32/effeffffbg21/effeg29/eg160/bfffbg31/bg60/eg35/eg86/bg17/bg191/bfbff",
  "fbg17/bg23/bg57/eg29/eg19/bg20/eg29/effffffeg52/bfffffeeg119/eg34/eefffffffffbg18/aeff",
  "fffffffbfffffbfbg107/efbffbg280/bg66/eg29/eeg47/bffffbg236/eg59/eg129/eg10/eeg49/bg26/",
  "bg18/efbg226/"]

/-- Packed bitset 77 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask77 : Nat := sunMask% [
  "g11/cg37/dg25/dg19/efffffffdg55/bg21/eg32/eg147/dg11/bbfffbg30/bbg11/dfffbbffbg40/efff",
  "ffffffbg25/eg21/bg23/dg40/bfbg15/bbg23/bfffffbffbg157/bbbfffbg17/bbg22/bg84/bg11/bg29/",
  "dfffffdg25/eg34/dg30/eg120/eg45/bbg28/9fffff9fbg50/dffdg50/dffcf9dg204/dg33/ddg42/bg16",
  "/bg17/ddfdg23/dffffeg21/dffdg44/bfffffdfffff9dbfff9fedg119/dg80/dfffff9ffffffffdg13/cd",
  "g23/dffdg31/eg13/dfffffffffdg68/eg36/eg10/eg50/bbg23/bfbg18/effbg225/"]

/-- Packed bitset 78 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask78 : Nat := sunMask% [
  "g11/eg83/eg22/eag39/bg21/efffeg17/bg10/eeg116/bfbbfffffbg32/bbfffbg30/bbg60/eg35/eg21/",
  "bg17/bffffffffbg37/bg17/bbg190/bbffffbg17/bbg22/bfbg85/eg40/eg29/eg16/bbg28/bbg11/bfff",
  "ffeg120/ag45/bbg18/efffffffffbfffffffbg107/efbg126/bg65/bg23/bg66/bbg15/bg49/ebg69/bbf",
  "fffffbffffbfffffeg119/bbfffffbg74/bg218/eg10/eeg49/bbg23/bfbg18/effbg225/"]

/-- Packed bitset 79 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask79 : Nat := sunMask% [
  "g13/efffeg49/eg27/eg22/ag11/bag13/efffffeffeefffffag17/afeffaafeffaeg10/bbg10/eeg121/e",
  "ffeag28/eeffbffafbffeffffffffabffafbbffbffffffffbbfbg16/eeg14/bfffffffebg16/effefffffb",
  "bbfbg19/bffeg21/bfffffffeg14/bfffbffbffbg31/bg17/bbg164/eg23/efbbffbfbbg10/bbffafbbffb",
  "fbbffeg15/bg21/bfffaffbbfag25/abffag13/bbfffffbffefffffffbbffbfffffeg22/afffffeffffbg1",
  "8/eg17/ag17/bg10/bbfffffbffffbbg17/bfffffeg23/eg17/ag28/bg18/efffffffffbg11/bfbg33/bfb",
  "fffffffffbg13/bfffbfffffbfbg33/bfeeg13/efffffefffeg44/bffeffbg125/bffffffffbg32/bffbff",
  "bg17/bffbffbfffffbffbfffffbffbg30/bbg33/bfbg15/bfffffffbg41/eaffffaag22/eeg23/eg10/aef",
  "ffbfbg10/bfffffeg119/bfffbffbg35/bg14/bg23/bfbbg142/eg17/efffffeeg47/eg10/eeg16/eeffff",
  "bbg25/bfffaffffeffffffffag14/bg11/bag20/bg11/bbfbg13/eg11/ebbffffbg11/bffffefffafefffe",
  "ffbfffffbffbffbffffffffeg108/"]

/-- Packed bitset 80 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask80 : Nat := sunMask% [
  "g17/eg77/eg49/eg33/efeffaeg28/eeg124/eeg35/efbg15/eg34/eeg23/bg16/effffffffbfffbg19/bf",
  "feg44/bfffffffffbg31/bg17/bg165/eg25/bfffbfbg17/bfffbfbfffeg15/bg21/bfffafffbg31/eg13/",
  "bfffffffffeg11/bfffffeg28/effffbg18/eg35/bg23/bg23/eg41/eg71/bg59/bg47/eg14/eg307/bg60",
  "/bg47/eeg47/eg154/bg227/eg17/eg65/eeg17/effffbbg25/bfffag13/ag256/"]

/-- Packed bitset 81 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask81 : Nat := sunMask% [
  "g13/efffeg77/eg58/eeg23/afeffaaffffbg11/bbg10/eeg125/bg37/bg11/bfffffbfffbfffffffffbfb",
  "g58/eg32/bffeg86/bg17/bg189/efffffffbg15/efbfffbfbg19/bg25/ag49/bfffffffffefffffffbfff",
  "bg28/ag29/eg35/bg11/bg11/bg17/bfffffeg70/bg102/bg72/eg47/eg197/bg11/bfffffbg94/bg96/eg",
  "15/bfbg10/bg125/bg83/bg167/eeg58/eeg17/eg76/bag228/"]

/-- Packed bitset 82 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask82 : Nat := sunMask% [
  "g13/eg81/eg22/eg62/effbag17/bg10/eeg125/bg32/bffffbg17/bbffbffffffffbbfbg58/eg32/bffeg",
  "21/bfffffffeg18/bg37/bg17/bbg190/bbffffbbg16/bfffbfbbg18/bg85/eg70/eg17/bg17/bg10/bbg1",
  "0/bbg23/eg70/bg18/efffffffffbg47/bfbg27/bg245/bffffffffbg38/bg17/bffbffbffffffffbfffff",
  "bffbg65/bfbg15/bg50/bg53/eg15/bfbg10/bfffffeg119/bffffffbg74/bg163/eg54/eg10/eeg16/eg3",
  "2/bffffffffeg36/ag228/"]

/-- Packed bitset 83 in the quad geo2r07neg y certificate. -/
noncomputable def certificateQuadGeo2R07NegYMask83 : Nat := sunMask% [
  "g13/eg81/eg22/bg60/efefffeg28/eeg125/bg35/bfbg11/bfffbfbfffbfffffffffbfbg58/eg32/bffeg",
  "29/eg14/bg41/bg17/bg191/bfffbfbg17/bfffbfbg19/bg21/bfffbg35/eg13/bfffffffffeg11/bg58/e",
  "g46/bbg10/bbg23/eg41/eg28/bg102/bg258/bg35/bg23/bg11/bfffffbg191/eg154/bg245/eg65/eeg1",
  "6/eg32/bfffaffffeffffffffbg14/bg241/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R07NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R07NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R07NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R07NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R07NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R07NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R07NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R07NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R07NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R07NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R07NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R07NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R07NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R07NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R07NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R07NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R07NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R07NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R07NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R07NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R07NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R07NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R07NegYMask22
private noncomputable def m23 : Nat := certificateQuadGeo2R07NegYMask23
private noncomputable def m24 : Nat := certificateQuadGeo2R07NegYMask24
private noncomputable def m25 : Nat := (sunMask% ["g2592/"])
private noncomputable def m26 : Nat := certificateQuadGeo2R07NegYMask25
private noncomputable def m27 : Nat := certificateQuadGeo2R07NegYMask26
private noncomputable def m28 : Nat := certificateQuadGeo2R07NegYMask27
private noncomputable def m29 : Nat := (sunMask% ["g2592/"])
private noncomputable def m30 : Nat := (sunMask% ["g2592/"])
private noncomputable def m31 : Nat := certificateQuadGeo2R07NegYMask28
private noncomputable def m32 : Nat := certificateQuadGeo2R07NegYMask29
private noncomputable def m33 : Nat := certificateQuadGeo2R07NegYMask30
private noncomputable def m34 : Nat := certificateQuadGeo2R07NegYMask31
private noncomputable def m35 : Nat := certificateQuadGeo2R07NegYMask32
private noncomputable def m36 : Nat := certificateQuadGeo2R07NegYMask33
private noncomputable def m37 : Nat := certificateQuadGeo2R07NegYMask34
private noncomputable def m38 : Nat := certificateQuadGeo2R07NegYMask35
private noncomputable def m39 : Nat := certificateQuadGeo2R07NegYMask36
private noncomputable def m40 : Nat := certificateQuadGeo2R07NegYMask37
private noncomputable def m41 : Nat := certificateQuadGeo2R07NegYMask38
private noncomputable def m42 : Nat := certificateQuadGeo2R07NegYMask39
private noncomputable def m43 : Nat := certificateQuadGeo2R07NegYMask40
private noncomputable def m43c0 : Nat := certificateQuadGeo2R07NegYMask41
private noncomputable def m44 : Nat := certificateQuadGeo2R07NegYMask42
private noncomputable def m45 : Nat := certificateQuadGeo2R07NegYMask43
private noncomputable def m46 : Nat := certificateQuadGeo2R07NegYMask44
private noncomputable def m47 : Nat := certificateQuadGeo2R07NegYMask45
private noncomputable def m48 : Nat := certificateQuadGeo2R07NegYMask46
private noncomputable def m49 : Nat := certificateQuadGeo2R07NegYMask47
private noncomputable def m50 : Nat := certificateQuadGeo2R07NegYMask48
private noncomputable def m51 : Nat := certificateQuadGeo2R07NegYMask49
private noncomputable def m52 : Nat := certificateQuadGeo2R07NegYMask50
private noncomputable def m53 : Nat := certificateQuadGeo2R07NegYMask51
private noncomputable def m54 : Nat := certificateQuadGeo2R07NegYMask52
private noncomputable def m55 : Nat := certificateQuadGeo2R07NegYMask53
private noncomputable def m56 : Nat := certificateQuadGeo2R07NegYMask54
private noncomputable def m57 : Nat := certificateQuadGeo2R07NegYMask55
private noncomputable def m58 : Nat := certificateQuadGeo2R07NegYMask56
private noncomputable def m59 : Nat := certificateQuadGeo2R07NegYMask57
private noncomputable def m60 : Nat := certificateQuadGeo2R07NegYMask58
private noncomputable def m61 : Nat := certificateQuadGeo2R07NegYMask59
private noncomputable def m62 : Nat := certificateQuadGeo2R07NegYMask60
private noncomputable def m63 : Nat := certificateQuadGeo2R07NegYMask61
private noncomputable def m64 : Nat := certificateQuadGeo2R07NegYMask62
private noncomputable def m64c0 : Nat := certificateQuadGeo2R07NegYMask63
private noncomputable def m65 : Nat := certificateQuadGeo2R07NegYMask64
private noncomputable def m66 : Nat := certificateQuadGeo2R07NegYMask65
private noncomputable def m67 : Nat := certificateQuadGeo2R07NegYMask66
private noncomputable def m68 : Nat := certificateQuadGeo2R07NegYMask67
private noncomputable def m69 : Nat := certificateQuadGeo2R07NegYMask68
private noncomputable def m70 : Nat := certificateQuadGeo2R07NegYMask69
private noncomputable def m71 : Nat := certificateQuadGeo2R07NegYMask70
private noncomputable def m72 : Nat := certificateQuadGeo2R07NegYMask71
private noncomputable def m73 : Nat := certificateQuadGeo2R07NegYMask72
private noncomputable def m74 : Nat := certificateQuadGeo2R07NegYMask73
private noncomputable def m75 : Nat := certificateQuadGeo2R07NegYMask74
private noncomputable def m76 : Nat := certificateQuadGeo2R07NegYMask75
private noncomputable def m77 : Nat := certificateQuadGeo2R07NegYMask76
private noncomputable def m78 : Nat := certificateQuadGeo2R07NegYMask77
private noncomputable def m79 : Nat := certificateQuadGeo2R07NegYMask78
private noncomputable def m80 : Nat := certificateQuadGeo2R07NegYMask79
private noncomputable def m81 : Nat := certificateQuadGeo2R07NegYMask80
private noncomputable def m82 : Nat := certificateQuadGeo2R07NegYMask81
private noncomputable def m83 : Nat := certificateQuadGeo2R07NegYMask82
private noncomputable def m84 : Nat := certificateQuadGeo2R07NegYMask83

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [12, 63766, 39799, 6861, 42305, 95798, 72377, 126893, 68969, 135850, 28168, 44203, 44217,
    176243, 22688, 158467, 38517, 43920, 17179, 72666, 359, 43439, 25167, 59231, 63921, 70317,
    86142, 167808, 29469, 63819, 40524, 78321, 65008, 31470, 140246, 33995, 41113, 34001, 210797,
    31374, 70969, 141257, 167840, 70928, 112945, 44521, 102107, 72825, 124956, 179150, 184259,
    189097, 134088, 72802, 113300, 179111, 42024, 40450, 120868, 96057, 164189, 86033, 41145,
    98972, 184654, 168821, 1168, 22763, 233201, 194720, 51205, 211161, 1000, 114284, 60315, 41020,
    180748, 207076, 211180, 932, 167244, 41079, 172785, 7759, 51483, 30963, 91702, 78347, 118253,
    78753, 51184, 97983, 112931, 60203, 19570, 91849, 164221, 81658, 34335, 72900, 22982, 140329,
    970, 38725, 25929, 81492, 51235, 45610, 59972, 64271, 68408, 7462, 96117, 59708, 51024, 65325,
    121739, 114259, 147718, 125604, 120886, 81666, 118768, 51650, 180257, 102699, 101996, 18568,
    183061, 68614, 170452, 52491, 10835, 109049, 86374, 42556, 159449, 51666, 71120, 182367,
    162303, 173718, 170220, 70849, 28917, 121203, 170301, 73509, 176807, 38960, 38788, 142136,
    129448, 163737, 141750, 77954, 51944, 183746, 64385, 77181, 176695, 157432, 45306, 10885,
    26436, 206445, 200726, 102368, 2943, 92035, 53504, 60928, 34671, 164548, 100798, 10913, 46098,
    73835, 174531, 149410, 32277, 3290, 141966, 182432, 164980, 115586, 74317, 234849, 211221,
    218637, 66535, 69623, 53019, 105985, 185178, 200140, 85084, 173197, 87974, 119036, 138240,
    99337, 92049, 210908, 212321, 114494, 115681, 61629, 174019, 130001, 213168, 3151, 93203,
    203495, 20207, 53778, 79045, 19359, 30081, 90007, 109356, 67007, 32595, 150560, 10308, 43986,
    39942, 10380, 61919, 218404, 175900, 85091, 221377, 200243, 52359, 211237, 136366, 108566,
    108131, 175978, 185053, 19496, 93365, 73694, 99741, 82507, 229460, 99531, 125834, 81097, 3630,
    170671, 155919, 108090, 113863, 73797, 121309, 140457, 85721, 182415, 9434, 73841, 72502,
    102800, 179260, 179746, 66918, 102828, 26751, 35482, 11882, 184291, 42683, 183300, 179542,
    3329, 121474, 3387, 173112, 157470, 248994, 19529, 152107, 79494, 121679, 82111, 10735, 10775,
    92524, 109549, 91038, 130158, 140389, 146450, 211328, 246338, 52396, 82625, 96946, 103082,
    79092, 71736, 264359, 170785, 204119, 85156, 209629, 193092, 255441, 220671, 152210, 134963,
    198992, 103283, 54816, 256768, 138628, 262957, 193109, 170952, 69700, 204219, 146471, 261106,
    88481, 12592, 136410, 236720, 213462, 55076, 207566, 122470, 213525, 223641, 142626, 152439,
    235747, 193299, 199134, 177178, 242423, 261945, 119262, 217582, 169859, 181273, 36349, 20611,
    116318, 12896, 231392, 83123, 103567, 68226, 91139, 221577, 228319, 12975, 249477, 138862,
    184108, 79182, 129050, 181341, 256740, 210234, 236780, 171216, 36543, 126174, 62495, 67283,
    83471, 260924, 231430, 195889, 244875, 70508, 233347, 258980, 211359, 116462, 118890, 250868,
    265259, 229181, 96982, 251223, 176531, 178706, 250087, 257899, 106173, 107870, 13925, 196039,
    186248, 234205, 211428, 211443, 211459, 165802, 122869, 44080, 232506, 224577, 239942, 204621,
    21282, 211535, 155548, 211539, 113560, 247949, 176019, 108416, 79352, 140789, 75257, 247953,
    217169, 244356, 211590, 111234, 48725, 80377, 206993, 147156, 62862, 245363, 220385, 148537,
    171801, 260260, 256429, 206369, 94396, 174790, 111329, 216800, 233051, 6019, 106980, 257995,
    246758, 123655, 208194, 184362, 213857, 106249]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [119302, 174188, 94627, 144429, 166334, 200509, 249719, 249747, 94734, 136229, 244718, 57155,
    104802, 176373, 197259, 94797, 123857, 98613, 200514, 230193, 132684, 163354, 210535, 211980,
    265268, 68543, 113691, 100097, 201110, 212028, 212035, 172119, 15471, 260308, 248027, 208436,
    191604, 247437, 212074, 212081, 129170, 21699, 179655, 259272, 166499, 105086]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [44108, 16849, 33532, 100709, 16825, 6830, 27931, 22393, 25037, 72639, 22350, 33961, 168387,
    16942, 22502, 7053, 68781, 30922, 42334, 17157, 212797, 6996, 22608, 59235, 141796, 173963,
    120502, 28647, 44508, 79690, 156438, 59424, 63976, 27947, 253, 31230, 40428, 561, 208754,
    31817, 81422, 164230, 100971, 120685, 64107, 155305, 59368, 65335, 7701, 134134, 176624,
    95892, 45015, 87437, 65057, 59868, 175823, 81335, 33750, 149929, 129259, 85675, 164120, 59388,
    17100, 29535, 81477, 7664, 1140, 184426, 51380, 71065, 207352, 32002, 150289, 73300, 180551,
    78740, 18895, 65153, 100165, 18307, 86052, 17579, 192263, 59987, 1106, 7793, 91647, 29478,
    90875, 31887, 68454, 29537, 65388, 114312, 1449, 218592, 125191, 163700, 120951, 201875,
    107712, 51801, 28540, 219200, 74199, 20076, 178372, 66471, 164888, 121599, 176297, 152120,
    10761, 101944, 170063, 72753, 1191, 69019, 45201, 45258, 43498, 59649, 25959, 41196, 115338,
    2763, 38668, 117629, 114352, 61476, 38982, 134270, 46531, 8586, 23337, 53541, 92204, 149373,
    26122, 81785, 155502, 52632, 137630, 32499, 26147, 115399, 11147, 142377, 11161, 2369, 96647,
    151225, 134594, 26762, 121033, 73659, 182470, 10502, 118826, 159169, 93432, 102968, 112449,
    93455, 102997, 47681, 125868, 157511, 84785, 183087, 88473, 219532, 23662, 122764, 167567,
    171632, 165979, 56700, 220446, 177788, 27527, 220770, 166294, 123698, 75790, 210480, 181845,
    124035, 117509, 95049]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [97484, 17218, 127328, 79709, 70995, 67995, 59337, 51149, 70656, 172725, 1077, 95861, 24044,
    68810, 95989, 102180, 7591, 117562, 7873, 8162, 24272, 78780, 127787, 175056, 46749, 39839,
    217304, 7113, 1311, 45088, 119682, 1256, 22874, 28670, 149882, 99437, 32457, 19169, 45942,
    46757, 86662, 164764, 172963, 156635, 74102, 26950, 54247, 11726, 141138, 185432, 260171,
    238925, 83521, 112699, 212719]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [16867, 17218, 127328, 79709, 67995, 127410, 59337, 225605, 229761, 51149, 828, 70656, 95861,
    65194, 72969, 50383, 24044, 1066, 170074, 124912, 7591, 8162, 127787, 188676, 217304, 1132,
    1256, 25452, 164032, 22874, 59475, 28670, 72994, 64184, 99437, 175056, 19169, 46757, 164764,
    78980, 2414, 172963, 156635, 26950, 54247, 238925, 245613, 128095, 260799, 112699, 212711]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [30839, 17218, 6877, 187323, 70995, 16917, 127328, 172725, 1077, 68810, 174481, 95989, 170074,
    59475, 40279, 105815, 96004, 1311, 119682, 174442, 72994, 19618, 175056, 32457, 40032, 86662,
    172963, 74102, 141138, 128095, 260799, 83521, 5024, 173360, 212719]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [30839, 97484, 187323, 70995, 6877, 189694, 16917, 127328, 51149, 172725, 67995, 1077, 170443,
    40532, 68810, 95989, 59475, 105815, 96004, 1311, 119682, 72994, 1416, 149882, 99437, 19169,
    2461, 24795, 74102, 11726, 141138, 260171, 128095, 13224, 83521, 137201, 212719]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [30839, 30867, 16825, 22274, 100709, 25037, 68781, 187323, 17290, 59424, 17218, 167688, 30922,
    7043, 42334, 16917, 40428, 17008, 167165, 98116, 16942, 189636, 28647, 44357, 44508, 17452,
    7570, 16996, 63947, 208754, 124984, 59931, 107649, 170072, 225605, 70601, 29580, 59368, 31817,
    147562, 100971, 107595, 472, 127410, 17332, 70715, 7169, 29537, 8319, 64107, 59337, 90705,
    206405, 32002, 95952, 170063, 193598, 112375, 29478, 81477, 7206, 1273, 17668, 192276, 89802,
    73300, 17100, 78740, 18887, 18307, 23168, 59649, 22874, 71082, 18440, 117707, 25959, 115338,
    125189, 164364, 134270, 72753, 18232, 45201, 149929, 45258, 174442, 59475, 189215, 89759,
    51931, 19626, 164281, 167873, 66695, 197767, 79922, 212304, 66365, 46531, 125285, 45444,
    66828, 129666, 66471, 99029, 146988, 53932, 73659, 73719, 102997, 100193, 125868, 65153,
    17579, 38902, 45068, 160018, 1140, 60078, 126910, 103023, 1830, 41196, 38668, 134654, 68470,
    175056, 32457, 23337, 19910, 129647, 46757, 26122, 98778, 60545, 74199, 70374, 225297, 71474,
    185300, 78851, 26762, 3775, 106054, 174710, 10176, 74285, 71578, 66565, 160477, 52291, 52304,
    61983, 10424, 106004, 142232, 167892, 121033, 67050, 121599, 176297, 26950, 54247, 93432,
    78383, 232866, 101871, 255938, 12163, 170828, 236424, 183087, 152226, 198126, 244517, 202135,
    155933, 69719, 251794, 122425, 151333, 214901, 130745, 213536, 214941, 20560, 55294, 214976,
    39442, 254951, 128095, 248792, 135198, 220921, 122764, 83404, 260799, 103687, 122833, 106896,
    237708, 210296, 254529, 190839, 149561, 111262, 220446, 48889, 242529, 241314, 111405, 104500,
    37434, 132250, 173360, 41706, 148689, 220770, 166294, 123698, 75731, 205116, 124035, 161715,
    191677]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [16849, 16867, 178294, 27931, 72639, 33961, 168385, 212797, 180720, 22608, 183740, 39997, 27947,
    253, 1066, 65335, 229761, 176624, 81422, 59868, 155305, 7061, 120502, 1191, 7664, 136281,
    85675, 65194, 40777, 44351, 6996, 127328, 59235, 1132, 128624, 28013, 120685, 65388, 127787,
    50383, 180764, 192263, 44990, 60026, 195314, 124912, 102163, 64184, 164404, 170431, 147877,
    172908, 137630, 142377, 46955, 129685, 151225, 178372, 134594, 103043, 204060, 42397, 156635,
    159169, 47681, 83092, 219532, 177788, 27527, 171950]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [44108, 16867, 6843, 72639, 168385, 44351, 81396, 229761, 40777, 27947, 25085, 1132, 81422,
    59868, 65194, 50383, 63863, 135888, 31905, 59235, 1066, 184461, 119537, 113621, 180764, 65939,
    66281, 1191, 7664, 65335, 128624, 222450, 124912, 156606, 18299, 65388, 79869, 119981, 29124,
    38894, 45232, 44927, 59801, 64184, 127787, 160385, 134255, 172908, 136085, 188676, 86652,
    11004, 46955, 129685, 151225, 164774, 134594, 72537, 11560, 156635, 257880, 78518, 142584,
    207501, 143084, 137649, 177788, 172063]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [44108, 16867, 77892, 6843, 385, 22608, 41245, 229761, 6877, 25085, 135888, 1066, 176624, 63863,
    31905, 59235, 31334, 124912, 87437, 81422, 184461, 113621, 222450, 102163, 18299, 79869,
    207095, 147883, 66281, 120850, 120752, 59801, 72700, 85675, 134255, 2369, 129685, 134594,
    92430, 72537, 11560, 73632, 159169, 10710, 71691, 257880, 77580, 78518, 4542, 55224, 143080,
    137649, 192819, 172063]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [44108, 16849, 77892, 27931, 33961, 168387, 72639, 212797, 22608, 6843, 27947, 253, 90875,
    176624, 6877, 44351, 155305, 22502, 120502, 141241, 85675, 59868, 68454, 120685, 6996, 31905,
    68810, 95989, 1191, 87437, 81422, 180551, 147877, 17157, 135888, 385, 59235, 34348, 129259,
    124912, 65388, 24613, 149373, 155502, 46955, 134594, 159169, 157511, 77580, 212220, 177788,
    27527, 171950]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [30839, 44108, 77892, 22274, 100709, 6843, 187323, 68781, 253, 30922, 59424, 7043, 17008, 273,
    6877, 16917, 44282, 16942, 105815, 22608, 31905, 63947, 96017, 135888, 385, 59235, 40902,
    72672, 70601, 72700, 65807, 16996, 90875, 28647, 31817, 44326, 141241, 59475, 70715, 59368,
    120752, 176624, 120502, 68810, 95989, 7169, 137742, 100971, 41245, 22874, 206405, 147554,
    32002, 81422, 72994, 472, 78742, 60038, 900, 45258, 170074, 29478, 85669, 170267, 197767,
    73300, 207095, 120951, 46531, 45444, 59782, 174481, 86052, 23168, 59987, 112375, 59649, 68454,
    71086, 164364, 66349, 175056, 134270, 38801, 46566, 60545, 10710, 73719, 95952, 65153, 101944,
    200698, 18307, 174442, 45270, 60078, 79869, 137959, 117707, 119356, 1830, 51931, 19626, 38668,
    137987, 38982, 32459, 66365, 120971, 23337, 129647, 26122, 74199, 225297, 138150, 155502,
    88064, 151173, 185300, 212489, 84977, 129681, 96647, 26762, 136907, 114332, 151582, 121040,
    67050, 18759, 99706, 159169, 10573, 176297, 62081, 54333, 12163, 241420, 236424, 198126,
    77580, 264923, 202135, 181098, 55135, 199097, 4542, 190577, 213536, 242051, 83185, 143080,
    122764, 192819, 185934, 39462, 190839, 232446, 236102, 56767, 173360, 148693, 41759, 124035,
    175425, 141588, 255209]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [6830, 16849, 25037, 22350, 17218, 27931, 16825, 17290, 70995, 212797, 17452, 156438, 125285,
    561, 87437, 180551, 17157, 17332, 201944, 184426, 29537, 125191, 115027, 168387, 22502, 17100,
    113620, 18895, 72753, 17579, 45015, 45201, 81477, 34348, 1140, 164230, 25959, 89759, 41196,
    24613, 219200, 19308, 81211, 86652, 71474, 2369, 134594, 73632, 93432, 10761, 232866, 257880,
    152226, 27527, 166294]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [25037, 17218, 17290, 16825, 25085, 63863, 17452, 84400, 44357, 127410, 31334, 25318, 125285,
    29580, 38902, 222450, 189893, 125191, 17332, 17203, 17100, 113621, 45201, 98156, 17668, 29163,
    51774, 86101, 72753, 50862, 149929, 1140, 59801, 89759, 147883, 174608, 79797, 98778, 70374,
    71474, 152027, 129666, 154761, 69562, 23498, 174710, 221394, 85871, 53216, 54247, 10761,
    152226, 78518, 214901, 251011, 157792, 103687, 210296, 111262, 243930, 27512, 6163, 166294,
    223295]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [6830, 16849, 25003, 38539, 17218, 212787, 23970, 70995, 63863, 87399, 184637, 80696, 31334,
    561, 248510, 84400, 17203, 7957, 25318, 128635, 201944, 29620, 17668, 45773, 86101, 232866,
    115027, 113620, 42236, 72753, 72919, 86470, 149929, 34348, 25332, 126910, 149993, 71097,
    64430, 147883, 151942, 24613, 79797, 19748, 175141, 152027, 105913, 23498, 174710, 41492,
    53216, 128868, 20406, 148007, 157792, 210296, 243930, 6158, 181865, 139744, 223295]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [6830, 16849, 25037, 22350, 27931, 25114, 70995, 212797, 24026, 84400, 87399, 17452, 156438,
    22502, 128635, 25318, 17157, 80710, 201944, 29620, 184426, 29537, 189893, 115027, 78659,
    113620, 72753, 68843, 17579, 45015, 120799, 72919, 45201, 96213, 34348, 1140, 89759, 73313,
    64430, 24613, 19748, 19308, 81211, 73621, 73632, 10489, 20406, 127504, 213082, 243295, 94240,
    150707, 56744, 206951, 49197]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [30839, 44108, 16849, 100709, 6830, 16825, 97484, 25037, 27931, 187323, 22350, 168387, 6913,
    7053, 189694, 42334, 6877, 70995, 105815, 16942, 22608, 22502, 17452, 17157, 28647, 40902,
    40279, 59475, 253, 51160, 16917, 78659, 70715, 212797, 561, 156438, 472, 120502, 17332, 45015,
    188771, 95989, 96004, 34348, 115027, 1077, 59987, 18245, 90875, 184426, 85675, 120951, 170443,
    68810, 200879, 174481, 119682, 68454, 29537, 72994, 150289, 180551, 134270, 201879, 100165,
    95892, 17579, 1106, 7793, 91647, 73258, 89759, 64185, 19618, 114312, 73300, 45773, 32459,
    141930, 24613, 8586, 28540, 61599, 66471, 164888, 35603, 20406, 138593, 10761, 113620, 18895,
    101944, 170063, 86052, 193598, 69019, 29535, 45201, 149929, 112375, 7664, 1140, 79869, 38924,
    1449, 197767, 43602, 87701, 149291, 84530, 38982, 41253, 38801, 25837, 60545, 81785, 52632,
    137628, 26666, 115399, 11147, 28213, 151225, 115564, 74031, 73632, 121572, 10523, 53239,
    24795, 159169, 152120, 74102, 125845, 2573, 127504, 185076, 26984, 157511, 263850, 142463,
    261644, 241449, 214841, 224182, 260171, 77580, 235902, 262540, 128095, 135198, 122764, 4868,
    192817, 5024, 48810, 112700, 173360, 27527, 118161, 80545, 183444, 123698, 75790, 210480,
    181845, 124035, 220044, 212719]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [22393, 24026, 7061, 31423, 30922, 30860, 72639, 108753, 127328, 44508, 65335, 129259, 172725,
    51356, 31230, 81335, 38564, 33750, 201695, 125191, 99437, 72753, 44857, 81477, 59649, 1256,
    73107, 73039, 207352, 1416, 117694, 41196, 192276, 151142, 115338, 218592, 38668, 51801,
    65449, 86091, 96647, 69579, 53435, 213082, 20475, 27014, 103191, 217655, 185934, 137201,
    183938, 166294, 15569]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [22393, 22274, 17218, 6843, 30922, 72672, 87437, 65335, 44508, 100971, 170074, 31817, 31230,
    31905, 89802, 125191, 175056, 72753, 81477, 59649, 22874, 1830, 41196, 115338, 38668, 46531,
    149373, 32499, 96647, 69579, 134594, 67050, 176297, 152226, 69719, 185934, 166294, 43347,
    95049, 15569]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [22274, 24026, 6843, 30860, 108753, 64977, 59154, 120752, 7227, 201695, 17008, 135888, 40532,
    60038, 68843, 170074, 73107, 201944, 31905, 72753, 120799, 41245, 81477, 59649, 96213, 98138,
    1273, 22874, 71082, 117694, 1830, 189893, 38668, 51799, 65449, 190090, 52269, 46253, 176297,
    213066, 53435, 213082, 27014, 200748, 80395, 80453, 137201, 148655]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [22393, 24026, 6843, 30922, 31423, 59272, 30860, 87437, 172725, 59154, 31230, 81335, 68843,
    18033, 201944, 201695, 207352, 108753, 98138, 25447, 73107, 73039, 117694, 2716, 115338,
    197799, 176470, 51799, 65449, 149373, 190090, 52269, 226459, 39240, 213066, 53435, 213082,
    27014, 103191, 152226, 217655, 137201, 153936, 15569]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [30839, 44108, 22274, 39799, 29124, 68781, 97492, 77913, 59424, 44203, 145442, 7043, 30922,
    25167, 70601, 16996, 17008, 25085, 38517, 63947, 44326, 63863, 80694, 50510, 31905, 40524,
    17332, 16882, 68788, 135888, 17203, 22418, 147516, 72847, 7393, 213120, 31817, 34277, 39849,
    247334, 222450, 59475, 119678, 102101, 33685, 59801, 40543, 1000, 38894, 50862, 900, 84444,
    174409, 113621, 206405, 51057, 118253, 25332, 100971, 29697, 248510, 25616, 31334, 174442,
    73062, 7759, 23168, 120752, 170072, 98156, 17647, 932, 170207, 95952, 160018, 60078, 155779,
    30898, 96117, 25452, 51483, 7169, 25901, 44927, 18183, 22822, 96061, 96234, 119356, 66695,
    127757, 164364, 179862, 80874, 125606, 81562, 170484, 174684, 40663, 45270, 8640, 25749,
    117707, 184461, 1830, 51931, 81513, 1914, 45728, 32457, 180933, 164548, 121294, 129448, 65449,
    163737, 138560, 198738, 52186, 39021, 46633, 97594, 121361, 174460, 182270, 121923, 99259,
    46712, 87762, 46076, 89849, 8970, 189886, 71086, 9001, 10835, 19626, 119981, 206280, 102699,
    188334, 46468, 8570, 45890, 127854, 138094, 147718, 79797, 60507, 213237, 19859, 129551,
    51618, 19910, 65251, 115383, 11160, 129685, 61757, 69562, 99029, 92430, 96725, 40109, 136130,
    164980, 173089, 168471, 130207, 71578, 53216, 129729, 260810, 99710, 88255, 93030, 109181,
    2563, 73719, 74122, 79479, 86101, 170671, 100193, 12090, 61273, 66365, 87722, 46098, 129617,
    101101, 11820, 66828, 74199, 225297, 174019, 147895, 26617, 129988, 32499, 78086, 11004,
    26645, 32513, 53698, 216072, 46874, 52694, 53716, 213172, 3151, 174572, 192424, 32563, 85004,
    98354, 168056, 23498, 174710, 221394, 23517, 208859, 43684, 52913, 54096, 128996, 11560,
    54181, 128868, 60690, 236663, 82501, 121637, 73703, 53365, 47229, 71691, 148007, 119941,
    122245, 25695, 140457, 176409, 52632, 138416, 179213, 146680, 68866, 74253, 53748, 119758,
    3278, 19351, 24689, 115594, 213286, 32665, 52359, 12069, 46366, 101871, 109192, 103147,
    213328, 229858, 74580, 152276, 116054, 54892, 150396, 199048, 109741, 213379, 202135, 210932,
    200264, 54947, 181083, 148087, 78518, 12496, 257081, 148115, 142584, 213411, 213455, 256187,
    169143, 159860, 213536, 179296, 152453, 259732, 242051, 213599, 250484, 249477, 13061, 160700,
    207727, 203721, 193154, 210234, 171233, 202235, 199199, 13258, 110197, 244449, 143080, 126149,
    220921, 91183, 157792, 210274, 79220, 87546, 216606, 148461, 243930, 80363, 206993, 177691,
    194170, 27512, 260260, 163319, 258789, 48891, 173338, 148615, 104500, 41655, 171887, 41706,
    49046, 49064, 114891, 174879, 213871, 248882, 200835, 240685, 37531, 181811, 23797, 57315,
    15402, 128361, 57377, 113691, 225406, 244100, 132797, 205116, 132827, 33167, 49154, 247635,
    223295, 240776, 154986, 128466, 213888, 213919, 251334, 213930, 205999, 213936, 213977,
    245166, 49563, 105159, 214021, 148833, 214032, 105183, 230932, 264808, 173491, 140084, 141641,
    76208, 140992, 91221, 214080, 205967, 263645, 196635, 214138, 166705, 252210, 16115, 209815,
    90547, 203074, 209280, 201655, 150896, 214245, 237518, 253315, 223800, 124551, 145295, 214275,
    187678, 27883, 235265, 50053, 91476, 89628, 162205, 178249, 58992, 255907, 264206, 230651,
    244794, 59074]
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -2, -1) (1, 0, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [12, 16867, 77892, 100709, 63764, 70994, 28168, 126893, 187323, 72377, 16825, 28448, 6877,
    44217, 17218, 16942, 167688, 64060, 44357, 29580, 17290, 72802, 59291, 34001, 210797, 22874,
    176253, 24044, 184259, 229761, 50383, 22696, 31374, 44508, 67973, 65008, 70932, 147562,
    189820, 98972, 225605, 66041, 156606, 17100, 17050, 51118, 1066, 91802, 28647, 155112, 18299,
    167808, 60203, 118265, 102163, 32002, 89759, 472, 127410, 59368, 170267, 197767, 119537,
    86033, 45201, 112375, 45258, 184654, 72900, 180748, 65194, 170153, 8319, 86374, 42556, 168020,
    180764, 183231, 59972, 72753, 18307, 68408, 31490, 18232, 2682, 149929, 1335, 164221, 30963,
    1168, 120886, 41196, 214463, 125189, 38960, 101996, 18568, 172908, 80965, 82281, 92689,
    154761, 26762, 53778, 24737, 39271, 78740, 65153, 65939, 170063, 41145, 120850, 91853, 45068,
    29478, 81658, 59649, 81666, 164281, 159449, 64385, 79922, 99437, 175056, 134255, 134270,
    38788, 46531, 188676, 170452, 46757, 26122, 174517, 81200, 138150, 74214, 174531, 130001,
    165008, 78104, 138491, 114525, 87901, 164774, 136907, 11921, 3775, 3329, 85871, 72537, 221377,
    151582, 73632, 127720, 61203, 34926, 158594, 176297, 73463, 10735, 232866, 125869, 246338,
    241420, 205614, 236424, 231340, 177030, 77604, 85244, 4325, 236502, 151333, 200328, 214901,
    213567, 36543, 110246, 137649, 126174, 67283, 231430, 103687, 219625, 210296, 88882, 104483,
    111405, 104532, 177830, 163223, 175242, 174133, 43205, 166294, 260562, 172063, 137275, 244466]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [31759, 124912, 59931, 44351, 155307, 140246, 78321, 7963, 34572, 172793, 72666, 164189, 22920,
    1214, 7664, 97983, 60928, 92153, 68614, 164575, 142136, 105913, 200962, 10176, 64568, 54247,
    78383, 4051, 264594, 63374, 63386, 161715]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [6786]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [31759, 47, 44129, 96025, 84400, 385, 40902, 41245, 147883, 29203, 164189, 7957, 22920, 560,
    95855, 97983, 140443, 29997, 102539, 44051, 54263, 35706, 179910, 206172, 238065, 111682,
    175439]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [31759, 47, 6843, 16917, 96025, 40902, 84400, 22608, 385, 41245, 147883, 72666, 164189, 7957,
    22920, 95855, 142136, 92721, 54247, 212242, 6163, 111682, 175439]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [31759, 12, 16867, 47, 24027, 77892, 17218, 22351, 44129, 17290, 40902, 24044, 96017, 63764,
    167688, 229765, 67973, 221314, 179110, 64060, 63855, 59291, 17050, 102163, 68135, 385, 18299,
    84400, 29203, 95855, 170153, 146806, 164191, 60203, 91802, 22920, 44988, 101996, 18568, 9777,
    76999, 42236, 170063, 118265, 17579, 2682, 120850, 149929, 96213, 1168, 210908, 180874, 99437,
    73342, 92114, 140443, 29997, 108611, 102539, 82281, 212404, 195527, 11848, 154761, 26728,
    134773, 47588, 120086, 3329, 69615, 93286, 53958, 26950, 86792, 73463, 44051, 113489, 54263,
    41593, 82122, 232866, 165078, 39271, 35706, 166152, 177830, 163223, 179910, 238065, 257345,
    6650]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat := [6786]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [6786]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [187323, 25003, 23970, 234, 195341, 44415, 66134, 120684, 3719, 225589, 64077, 31356, 147883,
    46535, 68126, 52109, 149351, 174830, 56996, 94520, 236941, 113700]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [25003, 23970, 100709, 187323, 44217, 234, 225589, 44415, 31356, 120684, 195341, 147883, 46531,
    60997, 52109, 149351, 174830, 113700, 206172]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [25003, 77892, 33942, 179081, 63754, 16867, 23970, 44129, 59198, 24027, 187323, 67973, 28414,
    28893, 221314, 273, 234, 16938, 28446, 188, 24044, 40902, 96025, 72379, 59231, 218951, 64060,
    101962, 25151, 76870, 225589, 70932, 187725, 84400, 87397, 59291, 29203, 17050, 17290, 65016,
    25064, 385, 175796, 24075, 225605, 42236, 60038, 41245, 91802, 164225, 162778, 175017, 97524,
    118265, 51198, 68454, 120684, 29517, 80817, 33649, 41222, 7957, 66134, 45153, 119683, 1182,
    34335, 29677, 8319, 23156, 1095, 80750, 136266, 24331, 25909, 95855, 8287, 170267, 155457,
    180544, 38952, 101996, 180764, 64267, 170063, 31356, 45258, 1224, 164221, 60029, 146806,
    197558, 202014, 184471, 77155, 69449, 154685, 73342, 61016, 149351, 29997, 8920, 184817,
    101648, 73408, 9966, 174531, 175120, 193238, 102539, 152027, 195527, 11916, 201788, 114440,
    67083, 44051, 18832, 93073, 78740, 91853, 103026, 78830, 200880, 227402, 214463, 193637,
    64385, 137985, 45751, 180874, 214394, 101647, 147883, 46535, 92114, 23430, 39034, 80911,
    89776, 19878, 180282, 179874, 230407, 20142, 11072, 26666, 78104, 92689, 2374, 52807, 47045,
    106049, 47588, 39052, 114332, 162988, 121986, 93286, 53958, 164851, 151582, 67050, 127720,
    202054, 34926, 93016, 106815, 102612, 32716, 53336, 138240, 42115, 86792, 2609, 85772, 82122,
    112576, 92524, 125869, 237064, 30254, 233003, 130412, 249421, 231340, 256813, 214490, 85234,
    214499, 155956, 136389, 253023, 214901, 152424, 190560, 227578, 215119, 142972, 148321, 13311,
    261697, 174790, 166154, 56996, 163223, 94520, 173388, 144555, 215436, 231126, 157019, 240273,
    179910, 113700, 206172, 257345, 216999, 175439, 88950, 186847, 163901, 49599, 15832, 112002,
    41959, 239183]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [31759, 12, 47, 17218, 100709, 167688, 229761, 472, 179110, 170153, 155329, 44357, 2682, 44988,
    98972, 18568, 31700, 46554, 60997, 3329, 165078, 174830]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [31759, 47, 22351, 167688, 91495, 192211, 44351, 84333, 170045, 179110, 39778, 25041, 81335,
    229765, 8417, 6959, 22805, 44988, 125031, 2682, 91648, 170155, 60935, 18568, 155329, 46554,
    24646, 46142, 61674, 10735, 165078, 91038, 30560, 236941, 215797, 111824, 22196]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [167716, 47, 187298, 39778, 44351, 192211, 25041, 91495, 100709, 115115, 72411, 81383, 84333,
    59300, 22805, 39864, 179110, 44235, 167812, 81335, 65370, 31422, 6959, 472, 96042, 182929,
    176624, 52868, 7145, 51096, 40310, 156602, 125031, 17774, 223873, 46554, 134323, 46142,
    130000, 47446, 47090, 130345, 207463, 265213]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [12, 187298, 100709, 39820, 25041, 59300, 22874, 176253, 167688, 72666, 472, 98972, 125031,
    32002, 167812, 22805, 40310, 112343, 42016, 28677, 180748, 184675, 207095, 52868, 7147, 22530,
    2682, 86470, 149929, 114284, 44988, 25709, 41350, 51314, 18440, 223873, 52401, 8525, 168016,
    60935, 18568, 60997, 163758, 134323, 130001, 47446, 184291, 30081, 41492, 53239, 219234,
    236933, 68543, 129170]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [12, 77892, 100709, 44129, 23970, 28168, 187323, 126893, 72377, 6877, 17218, 176253, 234,
    167808, 22608, 59231, 385, 64060, 273, 65016, 210797, 40902, 96025, 24044, 72666, 22874,
    72700, 84400, 50629, 31374, 118310, 70932, 72672, 42016, 66041, 117549, 162778, 25318, 7957,
    98972, 85669, 32002, 472, 60038, 118265, 28647, 72994, 38952, 101996, 41245, 1168, 176624,
    180748, 197767, 42236, 18307, 141812, 112375, 77954, 170267, 168020, 101647, 18568, 46531,
    78742, 134420, 19570, 18208, 174481, 86033, 149929, 112343, 45258, 1224, 164221, 25929, 51184,
    95855, 197558, 18440, 223873, 117694, 81666, 200880, 227402, 73300, 225136, 147883, 81820,
    174531, 130001, 152027, 30081, 114332, 141966, 202033, 183593, 54263, 129770, 82122, 232866,
    125869, 65153, 31356, 141204, 125098, 25961, 64385, 137985, 174608, 183061, 68614, 79974,
    26082, 46757, 155344, 174517, 175141, 138150, 84955, 117853, 11882, 136907, 184291, 99626,
    79045, 3329, 41492, 85871, 182432, 30178, 119045, 11541, 60598, 67050, 34926, 20406, 176297,
    119036, 53336, 138240, 121679, 92524, 54333, 246338, 71736, 30254, 241420, 205614, 157595,
    252285, 192691, 181098, 77631, 88481, 213429, 214901, 142964, 74751, 222584, 247079, 251011,
    248792, 245807, 235956, 148321, 126174, 223907, 192819, 110290, 244875, 210296, 88882, 203595,
    144233, 68764, 212236, 171801, 56845, 132338, 175242, 215436, 68543, 15475, 129170, 175439]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [25003, 16867, 6843, 63766, 95798, 16825, 44217, 167688, 44357, 78321, 87397, 134088, 59291,
    150470, 147562, 17290, 18299, 29580, 59368, 59972, 72753, 225605, 172785, 33995, 17050,
    164189, 60203, 68810, 45201, 184654, 170153, 97983, 8319, 41196, 214463, 42556, 1494, 207095,
    38788, 67007, 39271, 183231, 72900, 120886, 164281, 86374, 51944, 159449, 180257, 38982,
    170452, 26122, 26762, 175996, 236424, 122425, 151333, 36543, 103687, 255209]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [47, 25003, 16867, 63766, 167688, 44357, 44217, 25064, 59291, 67973, 147562, 17290, 221314,
    29580, 24075, 225605, 156606, 18299, 59972, 164225, 17050, 164189, 60203, 1335, 184654,
    170153, 97983, 146806, 120684, 41196, 42556, 180544, 193637, 38788, 121986, 44051, 72753,
    72900, 193449, 120886, 78830, 164281, 214463, 202014, 149998, 149351, 170452, 29997, 101648,
    26122, 86647, 182415, 2374, 93286, 39271, 237064, 236424, 54811, 82830, 85234, 214499, 155956,
    253023, 13352, 160736, 36702, 179910, 113700, 257345]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [25003, 6843, 28414, 25041, 76870, 28446, 17290, 59291, 87397, 150470, 7147, 221314, 29580,
    22530, 66134, 125031, 16938, 119184, 163758, 134323, 17050, 59972, 68810, 80750, 18232, 28677,
    193574, 170153, 97983, 146806, 120684, 202014, 1494, 207095, 193637, 71097, 38982, 61016,
    2345, 52868, 121986, 93073, 1095, 40310, 119014, 59719, 51314, 193449, 121718, 78830, 52401,
    214463, 2789, 29997, 19748, 66407, 101648, 179456, 192560, 2374, 136660, 73921, 11916, 93286,
    53239, 202050, 26913, 93016, 42115, 86792, 67083, 44051, 18832, 237064, 239871, 85234, 214499,
    155956, 227578, 215119, 148338, 160736, 261697, 176357, 231126]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [25003, 6843, 63766, 95798, 28446, 44217, 76870, 17290, 78321, 29469, 90875, 147554, 59368,
    97983, 134323, 16942, 164189, 59972, 60203, 68810, 80750, 86470, 184654, 120868, 120684,
    86374, 42556, 1494, 207095, 193637, 38982, 38788, 11916, 121986, 93073, 33995, 50530, 60029,
    201944, 172785, 8319, 120886, 51944, 180257, 71097, 2789, 64430, 38801, 170452, 163758, 19748,
    10917, 86647, 2374, 136660, 26762, 47090, 67007, 73975, 52868, 53239, 26913, 18832, 236424,
    264923, 194929, 36543, 160736, 232446, 172119, 139744, 255209, 21722]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [167712, 25003, 77892, 6861, 63754, 39820, 29124, 28414, 63784, 97492, 59198, 38491, 28908,
    22696, 59300, 28446, 7053, 70317, 7147, 86142, 16938, 25077, 76870, 154, 68328, 7084, 22465,
    44235, 80696, 472, 169953, 43439, 40524, 65016, 179847, 39874, 90907, 72870, 42016, 7370,
    141241, 22874, 175796, 100733, 101962, 187715, 7819, 45610, 65153, 50530, 195324, 194697,
    50862, 86470, 60329, 60029, 29445, 17430, 64279, 18345, 43451, 1127, 189729, 1224, 44927,
    91849, 188671, 96213, 28677, 180174, 187360, 30898, 1095, 59821, 162778, 25946, 180748, 60082,
    100971, 73039, 59738, 40543, 7957, 68810, 114284, 98156, 85669, 233201, 236651, 65024, 8287,
    18208, 31334, 38894, 96234, 60078, 68454, 79752, 66134, 164120, 44692, 60147, 170059, 18033,
    38725, 96061, 64309, 210084, 42400, 44857, 28721, 107595, 45270, 32002, 91647, 115327, 69417,
    1908, 121718, 81690, 41208, 34947, 102699, 8525, 43624, 170291, 125500, 61456, 2178, 92049,
    210910, 45751, 213225, 46482, 68614, 24625, 8570, 8586, 138094, 97563, 19778, 182270, 151534,
    129537, 159796, 73408, 224417, 221398, 212505, 183318, 3410, 96858, 82401, 187869, 26853,
    19422, 85737, 163425, 20365, 90099, 142232, 248994, 51944, 89802, 18985, 71120, 193637, 73747,
    192495, 9126, 179793, 100801, 121226, 125476, 121863, 179743, 108885, 164696, 101643, 69449,
    179862, 52073, 147883, 183061, 193484, 60997, 114474, 163758, 79797, 52142, 18603, 188828,
    214805, 213151, 69484, 184799, 151732, 179874, 101101, 107301, 117813, 242765, 175141, 81804,
    46142, 69512, 82219, 47446, 69542, 3160, 26676, 64483, 35432, 26705, 102828, 81867, 2374,
    74269, 11916, 53778, 47090, 44029, 39052, 136130, 31011, 85857, 82389, 202033, 52868, 121986,
    61795, 190329, 137639, 175900, 92942, 173197, 185206, 54128, 10535, 73694, 142020, 121772,
    1585, 91977, 155370, 19064, 175923, 3700, 38952, 134323, 19748, 168047, 32139, 105852, 86460,
    134688, 86662, 32279, 147756, 100430, 35377, 71491, 136660, 152052, 40083, 53811, 3310, 90007,
    179542, 68144, 23507, 68164, 96828, 97609, 29271, 213286, 53938, 10341, 197783, 42744, 226420,
    211233, 108566, 35586, 88220, 122122, 236663, 99741, 106815, 53336, 1996, 155479, 28137,
    46757, 73577, 193234, 98785, 216919, 61144, 187947, 151039, 165039, 195527, 105913, 136931,
    121033, 151582, 53239, 128868, 26913, 102612, 119036, 109181, 247688, 264367, 220866, 134932,
    115966, 88399, 213347, 188342, 197015, 74593, 214841, 109669, 193782, 54892, 252285, 148051,
    214490, 181098, 188383, 86838, 254864, 258878, 232820, 263660, 194842, 214901, 55135, 213527,
    190560, 130775, 69771, 67192, 225781, 68688, 232355, 160621, 215008, 193318, 156369, 242439,
    229631, 215119, 215120, 185788, 215139, 218772, 262555, 110182, 194929, 148321, 200366,
    100332, 80125, 113531, 265288, 64724, 99100, 249932, 233389, 165701, 243512, 106157, 240516,
    175389, 48231, 236225, 99863, 48259, 5327, 48301, 160945, 158034, 106573, 191024, 168556,
    244633, 227752, 196072, 211428, 158768, 183633, 253466, 256920, 143850, 204637, 158132,
    256199, 56354, 108409, 184346, 183413, 193549, 253220, 30442, 211588, 131830, 148461, 111263,
    243930, 263493, 68764, 250446, 151657, 171799, 113282, 231110, 153495, 261697, 56902, 28291,
    117209, 235051, 132251, 188149, 188515, 215352, 215370, 173388, 211769, 150205, 114891,
    215397, 211821, 213857, 222273, 217230, 100935, 6263, 244886, 211904, 135537, 137471, 120303,
    183692, 107017, 215417, 181794]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [215436, 199653, 172056, 63348, 195001, 240273, 132797, 212012, 166526, 251684, 63435, 85943,
    261758, 243133, 87131, 63517, 214070, 148865, 250333, 144902, 76208, 215551, 85970, 91221,
    172324, 149755, 215580, 251572, 174229, 205967, 133469, 203048, 198165, 83854, 111844, 233803,
    85456, 145004, 264719, 98716, 49998, 199944, 83932, 85987, 235496, 187046, 84008, 256128,
    146348]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [12, 44108, 95798, 23970, 22274, 100709, 6843, 72377, 68781, 6877, 187323, 30922, 28168, 176253,
    70995, 184548, 126893, 17008, 85, 59178, 135888, 59231, 59495, 31905, 385, 22805, 76899,
    72666, 70601, 22530, 141796, 40902, 70932, 234, 112945, 72672, 247334, 273, 63863, 84400,
    140329, 124931, 78655, 119184, 118263, 174481, 40310, 31356, 45258, 164221, 176624, 187348,
    7759, 19570, 64271, 188652, 1182, 22757, 192246, 51198, 125098, 170267, 207095, 71097, 137987,
    66349, 73921, 141966, 33995, 80750, 120752, 112375, 9001, 119981, 136587, 227402, 51683,
    42434, 60444, 2069, 174293, 140362, 38982, 179213, 197612, 184291, 20189, 23498, 52843,
    164808, 73975, 201788, 30178, 67050, 91319, 95952, 22951, 112343, 128635, 60338, 200880,
    176695, 45300, 160357, 200726, 100977, 2121, 51523, 77056, 38960, 64430, 66365, 134270, 8879,
    164548, 19910, 26082, 138150, 26645, 118480, 2345, 185131, 210098, 19341, 160436, 92430,
    121474, 67007, 54181, 12021, 18759, 176297, 99529, 138240, 121637, 147462, 229138, 264763,
    157595, 213383, 264923, 202135, 185574, 122470, 242051, 142964, 143080, 29306, 103733, 209406,
    229181, 107413, 106173, 192891, 48368, 123176, 214617, 203595, 27512, 260260, 149629, 224909,
    242645, 175242, 97195, 248882, 75833, 157023, 23836]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [30839, 16849, 31254, 39799, 115027, 167808, 107144, 38517, 201250, 44203, 87399, 6913, 155779,
    197767, 44326, 22822, 200690, 34348, 146806, 72994, 120886, 151942, 78742, 134420, 164189,
    101944, 42236, 174442, 25929, 17647, 97983, 149993, 180257, 188334, 18568, 38801, 163737,
    25695, 101648, 81820, 32513, 216072, 114332, 41492, 127703, 193154, 111224, 6158, 75730]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [30839, 25041, 39799, 167808, 107144, 44129, 38517, 87397, 201250, 64060, 17332, 22822, 134420,
    119014, 86254, 125031, 248510, 78740, 23156, 42236, 91648, 174442, 146806, 25695, 216072,
    100536, 25167, 44326, 59801, 17647, 155779, 72994, 25749, 52401, 18568, 194220, 188677, 66407,
    101648, 81820, 11004, 3069, 35356, 11858, 11882, 215971, 114332, 164980, 93286, 128996,
    202050, 88327, 30254, 239871, 12496, 85234, 263060, 214499, 152353, 155952, 136389, 256187,
    213536, 227578, 193154, 111224]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [28368, 25041, 76850, 115027, 6913, 87397, 44451, 188291, 188723, 78196, 180719, 17154, 149843,
    78740, 22822, 119014, 72475, 320, 197509, 151897, 44216, 24331, 91648, 34333, 156709, 86254,
    189187, 71065, 134392, 215971, 65265, 42236, 120841, 200690, 7770, 7636, 25551, 84622, 59803,
    59719, 25749, 180257, 43647, 129851, 26014, 91990, 112394, 162944, 151942, 121012, 66407,
    101648, 81820, 130000, 78086, 11004, 190204, 20211, 66985, 26215, 68178, 93286, 100536,
    128996, 202050, 78496, 151960, 239871, 190400, 183902, 249054, 5296, 260060, 132031, 94415,
    57377]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [30839, 28368, 16849, 31254, 115027, 6913, 76850, 87399, 201250, 44216, 180719, 197767, 44203,
    320, 200698, 25551, 34348, 25338, 126908, 79943, 78740, 51484, 134420, 59719, 120886, 149993,
    180257, 151942, 38801, 66403, 115489, 134392, 127703, 195072, 175995, 119427, 239267, 231127,
    139700]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [44108, 28368, 33942, 23970, 44129, 25041, 100709, 76850, 59178, 72379, 107144, 221314, 187323,
    78196, 273, 59231, 63863, 87397, 28893, 17154, 22805, 68788, 385, 84400, 22530, 31422, 147516,
    145442, 81347, 70932, 197509, 247334, 84333, 197536, 140329, 81373, 156709, 201250, 234,
    31468, 112945, 119678, 107181, 189187, 18245, 119014, 86254, 59495, 24541, 41350, 124931,
    51198, 65374, 78740, 180764, 164256, 7636, 24331, 91648, 137686, 22999, 78641, 95855, 25616,
    8218, 23156, 80750, 25393, 45258, 170072, 1343, 176624, 59719, 51314, 29517, 17774, 183029,
    42236, 64267, 174485, 44905, 40310, 188652, 164221, 192246, 187348, 125098, 170267, 52401,
    137985, 134392, 115566, 164808, 118263, 120816, 59803, 8663, 135978, 136587, 51683, 42434,
    43647, 180874, 8630, 9816, 129934, 26140, 230407, 130000, 78086, 77314, 175120, 11004, 179213,
    53698, 210098, 11160, 253387, 215971, 174710, 96756, 81965, 164980, 3875, 93286, 155216,
    100536, 201788, 70472, 113621, 120752, 41245, 25749, 189886, 9001, 200880, 1877, 119981,
    227402, 214449, 202014, 184471, 23028, 1954, 194061, 68356, 91998, 175577, 172868, 2103,
    174289, 52470, 72480, 73342, 92114, 45890, 149351, 91915, 206506, 61514, 137887, 175553,
    137482, 76963, 39034, 89853, 66407, 88060, 101648, 151166, 167954, 81820, 142174, 183287,
    79662, 35356, 2345, 185131, 46910, 52239, 10036, 79837, 46915, 47504, 53730, 74253, 11858,
    47564, 52807, 26204, 215861, 119758, 47041, 23498, 24689, 90949, 74317, 128996, 35165, 67050,
    202050, 78496, 32716, 88255, 93030, 138240, 121637, 259345, 130369, 254844, 74659, 210155,
    213383, 264923, 12496, 85234, 263060, 214499, 152353, 265213, 155952, 136397, 213507, 227578,
    163458, 236512, 71859, 183902, 255381, 85913, 211359, 113975, 205736, 209406, 229181, 188403,
    188423, 114817, 169943, 5296, 175788, 234147, 193903, 215989, 56107, 193929, 75209, 103934,
    176553, 104105, 56457, 104269, 260060, 72136, 27516, 260260, 149629, 75833, 68543, 227849,
    147234, 235394, 15832, 105183, 95299, 259451]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [33532, 187298, 22274, 176253, 68781, 17008, 72666, 30922, 135888, 31905, 38517, 51096, 70601,
    17332, 136266, 184637, 141796, 155779, 43928, 64060, 41222, 1182, 225607, 72672, 248510,
    207095, 146680, 141966, 95952, 22822, 119184, 25901, 22951, 900, 112343, 45153, 174442, 41020,
    151792, 8319, 80817, 71394, 34714, 162946, 66365, 46712, 241010, 184817, 180282, 192560,
    20128, 113402, 11072, 216072, 10071, 184291, 125680, 73921, 114332, 73975, 130207, 71578,
    18759, 42115, 256187, 213536, 13037, 142964, 193154, 143080, 247128, 181417, 248635, 214617,
    161247, 242645, 214032, 21735]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [33532, 187298, 70291, 91495, 44351, 17008, 68781, 6843, 31905, 72411, 135888, 125, 180719,
    192211, 39864, 44451, 51096, 70601, 38517, 30922, 64060, 17332, 136266, 900, 174442, 225607,
    179110, 248510, 46554, 92783, 118806, 24027, 95952, 96040, 25901, 22953, 119683, 1182, 34335,
    155779, 8319, 175017, 117668, 151897, 115306, 184878, 136299, 136575, 66695, 180544, 121012,
    46712, 223590, 241010, 20128, 216072, 61133, 3112, 10071, 125680, 96774, 127720, 42115,
    200990, 227542, 213536, 13037, 143080, 132031, 205670, 21748]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [12, 16815, 70291, 192221, 31225, 135888, 125, 180719, 72666, 6843, 72411, 39864, 149843, 63820,
    119184, 51096, 70336, 44216, 60204, 108812, 1027, 136266, 25551, 102179, 22550, 248510, 92783,
    95952, 101969, 200698, 7770, 22951, 128635, 34333, 225607, 8319, 117668, 151897, 184878,
    136299, 136575, 51523, 121012, 138150, 20128, 125680, 170576, 109365, 175341, 68178, 130207,
    93342, 18759, 42115, 260692, 200990, 227542, 209365, 199210, 216080, 246286, 176581, 132031]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [12, 6913, 6843, 192221, 85, 68781, 180719, 72666, 125, 30922, 76899, 51096, 17819, 70601,
    31905, 25551, 184228, 188723, 44451, 149843, 70336, 44216, 34333, 46554, 20128, 68178, 95952,
    119184, 200698, 19570, 7770, 22951, 31356, 102179, 128635, 1182, 72672, 34605, 151897, 136575,
    65398, 69438, 162944, 66365, 121012, 138150, 9949, 11072, 66925, 26753, 52843, 141966, 18759,
    86830, 260692, 185574, 12549, 4390, 242051, 142964, 143080, 48368, 132031, 242645]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [12, 169382, 70291, 28368, 59108, 23970, 25041, 107144, 85, 125, 24026, 6913, 65836, 39900,
    6843, 6988, 78196, 114174, 76850, 59178, 44451, 87397, 192221, 178289, 70579, 44216, 22409,
    180719, 22805, 31422, 22530, 197509, 84400, 59356, 59231, 149843, 188723, 273, 247330, 156709,
    119014, 34137, 22462, 234023, 17819, 17154, 72666, 70632, 31468, 91648, 184228, 65895, 63863,
    25551, 24331, 22550, 86254, 72928, 120688, 63820, 78220, 180764, 51096, 1335, 164221, 189090,
    51198, 141831, 64271, 29217, 120774, 7636, 70336, 176638, 59719, 95854, 107279, 25434, 183029,
    119184, 60204, 65939, 188648, 84622, 170072, 128635, 25215, 124931, 78655, 42364, 180874,
    78740, 18183, 42236, 7770, 164256, 81470, 24541, 129361, 17375, 71065, 187348, 192238, 248510,
    34605, 151897, 170267, 1877, 119981, 43602, 42434, 172868, 19087, 2103, 45377, 66349, 121012,
    138465, 215971, 81967, 107802, 121530, 26865, 201788, 90768, 70472, 95952, 51484, 200698,
    60038, 118263, 17976, 80750, 44905, 25898, 25561, 102179, 192246, 125098, 8663, 136575,
    200880, 227402, 202014, 184471, 136806, 51683, 43647, 45300, 129851, 194061, 128909, 91998,
    2850, 77056, 125547, 162944, 72480, 194220, 46554, 189952, 29997, 91915, 66407, 9400, 138150,
    136785, 194739, 192559, 183287, 2345, 61133, 185131, 52239, 46915, 47508, 66925, 74253, 26753,
    20211, 151052, 23498, 52843, 19359, 190265, 96752, 73955, 164976, 35832, 53933, 172961,
    127890, 26823, 125349, 20330, 61918, 2510, 173141, 169025, 87974, 54127, 155216, 100536,
    128996, 60590, 67050, 18759, 65265, 78496, 130369, 260692, 165166, 261218, 210155, 190473,
    264923, 109745, 181131, 199085, 171032, 142964, 20740, 169943, 239371, 234147, 193903, 215989,
    231095, 193929, 103934, 175405, 97047, 56459, 176583, 227149, 192927, 104259, 216574, 132031,
    242645, 67626, 97216, 238784, 211921, 163263, 186613]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [30867, 22274, 95798, 72379, 70995, 100709, 187, 126885, 234, 119830, 89677, 17008, 320, 385,
    76899, 172804, 65981, 183705, 188291, 112394, 30178, 9001, 222533, 136587, 23028, 8834,
    151942, 81820, 11160, 141966, 54465, 254844, 190400, 213383, 12496, 239688, 113564, 149629,
    224909]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, -8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [16815, 30867, 72379, 23997, 221314, 101931, 31225, 23156, 225607, 72411, 120841, 108812, 50723,
    183705, 22999, 385, 1027, 18245, 136266, 183212, 8319, 184878, 117805, 23028, 53522, 81820,
    142298, 175120, 92783, 90945, 127621, 54465, 74317, 93342, 227542]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, -8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [16815, 187, 63733, 28448, 72379, 23997, 101931, 89677, 31225, 17008, 50723, 76899, 91864,
    70726, 188291, 189686, 50513, 17185, 1027, 65981, 183705, 50654, 43811, 101969, 172804, 18366,
    17592, 44653, 43939, 8178, 135960, 195465, 8834, 53522, 151942, 8535, 195478, 92114, 52202,
    81820, 54465, 93342, 12243, 157956, 181585, 192965]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, -8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [30867, 22274, 95798, 70995, 23997, 187, 63733, 101931, 126893, 234, 119830, 89677, 17008,
    172804, 320, 50723, 76899, 91864, 87423, 183705, 59867, 43811, 188291, 189686, 46393, 137812,
    207360, 195465, 60444, 8834, 53522, 151942, 47072, 141966, 54465, 90087, 93342, 248802,
    157956, 153226, 181585, 75548]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, -8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [12, 28368, 59108, 23970, 22274, 95798, 100709, 31254, 115027, 6843, 85, 107144, 126893, 59178,
    89677, 24026, 65836, 6913, 28166, 22409, 187, 76850, 188723, 189686, 87397, 70995, 135888,
    44203, 44216, 59356, 180719, 17154, 22805, 76899, 320, 72666, 22462, 29601, 149843, 7340,
    156709, 17008, 247330, 34137, 183214, 234, 17375, 188291, 51184, 31905, 192238, 26392, 78740,
    95952, 180764, 172804, 87423, 50746, 78655, 71065, 63820, 33995, 19570, 64271, 7770, 120774,
    25551, 34348, 34333, 60750, 84622, 25215, 72475, 120688, 41180, 79943, 121280, 51484, 183029,
    60204, 200698, 25877, 80750, 40310, 112375, 24541, 22757, 59803, 176638, 113598, 192246,
    193438, 42556, 51683, 1581, 28917, 200726, 60444, 8834, 2121, 72480, 66349, 125604, 20076,
    89968, 190204, 47074, 23498, 164808, 92899, 127703, 100887, 65265, 119184, 60038, 26376, 7169,
    44905, 25561, 102179, 222533, 85850, 200880, 78406, 202014, 43602, 180257, 136806, 112394,
    19087, 174289, 38982, 151942, 194220, 1735, 121012, 189952, 29997, 91915, 66403, 178427,
    115489, 194739, 146678, 184280, 84970, 147771, 47508, 20211, 200965, 92430, 73955, 141966,
    164976, 109008, 151196, 68178, 26823, 217112, 121530, 163382, 87974, 71316, 39194, 185218,
    200243, 60590, 90768, 54181, 18759, 86595, 175995, 151960, 99529, 260692, 262594, 264923,
    185574, 199085, 20740, 203725, 107415, 249054, 153092, 106173, 191008, 231095, 48346, 165768,
    153226, 239688, 113564, 248303, 199379, 144064, 123176, 104259, 149629, 265118, 257995,
    166382, 195190, 94690, 211921, 163263, 231127, 75833]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [30867, 6877, 59495, 72377, 59231, 63976, 259, 135850, 184548, 78659, 22530, 7873, 70601, 84400,
    134420, 78275, 183705, 31887, 63863, 31356, 25929, 124931, 25338, 207095, 127525, 157249,
    197612, 385, 113620, 120752, 72919, 188652, 164221, 1182, 43811, 119981, 71401, 176695, 42434,
    45300, 2050, 19146, 187432, 84882, 107058, 127879, 43979, 61938, 93318, 30178, 195072, 229138,
    256810, 213383, 229181, 143521, 99901, 48368, 225134, 14200, 263121, 253920, 94415, 224909,
    189336, 226054]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, -8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [25041, 30867, 169382, 44451, 192221, 72377, 59495, 59231, 6988, 184548, 84400, 22530, 197509,
    157037, 70601, 120841, 183705, 140329, 273, 65895, 107279, 31422, 78196, 385, 31468, 42236,
    25898, 31356, 24331, 91648, 164221, 189090, 70336, 86254, 124931, 59719, 127525, 26014,
    180874, 54127, 201788, 178289, 63863, 51096, 120752, 188652, 18366, 170074, 1182, 170267,
    119981, 184471, 42434, 43647, 129851, 2103, 162944, 45377, 68126, 101648, 81820, 179213,
    183287, 26215, 173141, 61938, 26865, 30178, 78496, 213383, 109745, 263121, 216574, 132031,
    94415, 224909, 70102]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, -8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [25041, 30867, 169382, 70579, 192221, 23997, 63976, 59231, 63863, 259, 6988, 84400, 22530,
    197509, 31950, 273, 97829, 81373, 31468, 157037, 86254, 107279, 31422, 113620, 42236, 46393,
    25898, 188648, 1335, 164221, 189090, 22524, 70336, 54127, 178289, 78196, 25434, 51096, 120752,
    18366, 59867, 51280, 124931, 25338, 119981, 184471, 43647, 129851, 2103, 53530, 45377, 19146,
    68126, 8535, 187432, 101128, 140465, 228027, 183287, 66925, 26753, 190265, 10208, 61918,
    173141, 90087, 93318, 201788, 195072, 229181, 193878, 239371, 14200, 181585, 216574, 132031,
    177773]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, -8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [25016, 169382, 22350, 59495, 63976, 44344, 259, 84400, 78659, 167786, 184548, 73151, 135850,
    17349, 157037, 31950, 7873, 78275, 28036, 113620, 22524, 141831, 8178, 25434, 46393, 25898,
    25929, 70336, 25338, 1860, 176695, 8535, 385, 59411, 42236, 174485, 8266, 8436, 17976, 120752,
    72919, 18366, 164129, 164211, 189090, 43811, 31887, 9118, 157249, 162944, 53530, 45377, 19146,
    68126, 187432, 25851, 147913, 3774, 224161, 39089, 43979, 20330, 90087, 93318, 54127, 195072,
    53250, 183593, 134906, 193125, 109745, 262541, 194921, 48115, 246222, 225134, 14200, 97047,
    263121, 181585, 216574, 177773, 254029, 144486, 107633, 219924, 231549]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, -8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [12, 22274, 6830, 6843, 31254, 115027, 135850, 126885, 24026, 63976, 154, 59495, 6913, 70995,
    28166, 44203, 7053, 78275, 16917, 273, 16942, 22502, 40279, 59154, 7084, 59356, 63855, 105815,
    63947, 22608, 135888, 385, 40514, 65016, 33995, 22805, 31905, 140291, 179111, 40902, 90875,
    179150, 34348, 118227, 201944, 7340, 29445, 17375, 40932, 17430, 96017, 59475, 141257, 31360,
    68843, 31887, 60082, 7873, 59782, 101944, 60038, 188652, 96226, 176638, 26392, 18266, 44877,
    34381, 28937, 43451, 114284, 183214, 200698, 141750, 160018, 189820, 71065, 68454, 120502,
    170059, 86052, 120799, 120752, 22951, 1361, 22757, 43811, 184637, 64271, 38894, 173990, 96061,
    41170, 113620, 18307, 95989, 81690, 1860, 200880, 189893, 108024, 46400, 140362, 66349, 23044,
    195500, 41245, 128635, 189886, 19626, 78406, 18987, 115327, 73300, 42556, 71120, 119206,
    206280, 149993, 176695, 45281, 10849, 19042, 170301, 53504, 45773, 24613, 120951, 38788,
    38801, 45845, 170452, 31356, 120886, 71082, 121739, 169043, 73313, 60377, 182367, 71097,
    206445, 35251, 45340, 77227, 169056, 189934, 66736, 72480, 187837, 64430, 151942, 134270,
    8879, 142140, 65449, 100798, 79869, 117694, 41208, 102479, 114259, 91961, 32459, 65238, 23337,
    88060, 101116, 228027, 98785, 183164, 87860, 151052, 24693, 92835, 3869, 216303, 29271, 19396,
    105987, 187865, 39942, 216310, 28583, 90099, 180986, 71306, 142242, 91319, 119026, 47640,
    151288, 121679, 122373, 127981, 213082, 200726, 179874, 9857, 66828, 217428, 81211, 129934,
    19981, 68398, 138150, 155502, 20076, 9949, 20093, 52664, 119728, 20120, 107058, 61653, 54390,
    216919, 192424, 203495, 170523, 96647, 52269, 10136, 211289, 71278, 201747, 20189, 145568,
    52843, 67007, 212505, 73971, 141958, 164976, 127879, 97609, 3410, 224161, 92899, 66565, 40118,
    200140, 142333, 61979, 101743, 106006, 129704, 87974, 114201, 221377, 127703, 53239, 100883,
    138224, 20406, 26943, 99529, 216330, 54227, 82093, 11798, 92551, 4142, 176409, 85721, 20096,
    46839, 73841, 193234, 11111, 117764, 197814, 165039, 84977, 11161, 26732, 40083, 200965,
    92430, 233246, 29722, 69621, 217112, 61762, 160477, 98222, 197783, 159149, 20341, 35564,
    218404, 163425, 88202, 121040, 230850, 183593, 96383, 99746, 112441, 82639, 93137, 115819,
    103097, 27014, 79092, 237448, 242243, 240971, 70807, 230428, 205614, 115946, 206364, 12306,
    82726, 207480, 257475, 241449, 197015, 103311, 263180, 118562, 214869, 202113, 265157, 262594,
    138740, 119427, 88471, 264923, 27088, 245220, 118601, 261106, 109793, 12525, 185574, 200309,
    207548, 213494, 248721, 207586, 160556, 149966, 152464, 218750, 12834, 90302, 83032, 217582,
    265297, 237118, 222367, 190630, 20611, 83092, 116332, 194893, 142899, 195093, 215120, 20740,
    245277, 210234, 152580, 160713, 194929, 122764, 85921, 159508, 116374, 70498, 232446, 110317,
    201020, 229537, 179823, 216361, 189289, 119456, 139192, 216374, 165692, 178706, 250087,
    216393, 248408, 228366, 5102, 102025, 222869, 181447, 110537, 216166, 256834, 110613, 201050,
    213696, 157935, 222935, 67340, 186108, 77725, 264222, 239384, 106173, 143541, 201402, 257325,
    196029, 227710, 14025, 110795, 48382, 196072, 209442, 211430, 14051, 158768, 239031, 67405,
    262449, 43050, 235372, 252635, 116854, 207975, 206139, 263121, 161027, 199379, 216483, 216499,
    259627, 135376, 176565, 111028, 144064, 181659, 32933, 165979, 111095, 75366, 37305, 75396,
    5628, 208087, 212880, 37348, 14530]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [14552, 123621, 68910, 100228, 204855, 111224, 48725, 201061, 178818, 14665, 216613, 206993,
    229206, 147156, 56744, 186434, 219792, 48810, 218856, 261697, 106210, 14880, 230836, 68501,
    261865, 150756, 216675, 254029, 156994, 189336, 72186, 48969, 215350, 150790, 175242, 123663,
    6158, 148693, 114891, 75790, 94627, 155703, 6263, 100254, 171985, 94690, 249745, 97210,
    197217, 191465, 168659, 107633, 215436, 216236, 41759, 128712, 157023, 40709, 57398, 172119,
    124053, 127267, 196352, 70129, 139739, 139744, 15508, 154092, 105086, 239492, 6780, 257239,
    57645]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [30839, 44108, 16849, 95798, 39799, 30860, 187323, 22350, 97484, 6877, 38539, 108753, 44276,
    50435, 25167, 59231, 70715, 189694, 7153, 41113, 67972, 201695, 42024, 124956, 253, 64977,
    22982, 65793, 158467, 17157, 72802, 184426, 167144, 59272, 33598, 25215, 28647, 176253, 97892,
    31470, 164189, 200879, 25447, 85669, 25338, 211180, 72994, 41079, 78659, 212797, 19570, 45015,
    73107, 100413, 29537, 156438, 1704, 119184, 95982, 68810, 174481, 1077, 23172, 59987, 1168,
    84801, 97983, 118768, 8863, 78726, 18887, 40532, 80718, 8436, 72919, 112375, 164129, 68015,
    120868, 81492, 91702, 109049, 89759, 1843, 157234, 81735, 92094, 176470, 51799, 99373, 26552,
    164707, 25851, 218623, 77311, 149410, 3151, 12012, 211237, 114440, 106815, 125845, 60203,
    86033, 43498, 81658, 96117, 98138, 73258, 126910, 206494, 222533, 10845, 51944, 29948, 197767,
    190009, 38960, 101996, 18570, 34671, 213100, 212321, 52632, 137628, 26666, 115399, 217446,
    73621, 86718, 66918, 190090, 146953, 28213, 43683, 10502, 88220, 99706, 93365, 203929, 53336,
    10710, 39240, 213066, 138593, 155919, 157511, 264367, 263850, 62135, 115879, 241412, 142442,
    204119, 245197, 178527, 254762, 103448, 235902, 148354, 192817, 188698, 262695, 131898, 62848,
    80453, 260260, 149629, 174790, 216800, 14961, 118161, 6019, 106982, 236152, 101429, 184362,
    181845, 15471, 37765, 212078]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [27931, 63819, 25037, 25114, 168387, 31423, 17332, 31985, 155322, 22688, 33768, 51235, 134420,
    17452, 103034, 51335, 8266, 1140, 184259, 51459, 172785, 189215, 250050, 150921, 101647,
    66471, 35603, 10761, 72666, 100165, 40450, 96004, 1311, 193598, 45220, 60315, 121108, 2716,
    183746, 141930, 197799, 25837, 130001, 198896, 151225, 92782, 46253, 99683, 121572, 152120,
    74102, 53435, 127504, 224182, 170952, 217655, 27527, 112741, 220044]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [23970, 72377, 25037, 25114, 63819, 31423, 34001, 184596, 68994, 155322, 17008, 175796, 51235,
    87399, 134420, 17452, 32002, 172785, 1140, 137742, 29620, 78347, 51459, 60951, 35603, 17179,
    100165, 40450, 96004, 193598, 7227, 121108, 64185, 66365, 46489, 216889, 130001, 118480,
    92665, 66471, 160436, 92782, 46253, 99683, 10489, 121572, 185053, 53435, 127504, 224182,
    170952, 80395, 172056, 220044]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [167712, 23970, 29124, 72628, 137723, 76850, 87399, 184596, 155322, 17008, 44905, 33768, 102162,
    126811, 175796, 51459, 18466, 320, 167786, 72654, 25434, 26376, 8266, 50862, 7227, 137740,
    101643, 59446, 9623, 121798, 164315, 19146, 45806, 185004, 66365, 183061, 19748, 225297,
    32504, 118480, 92665, 198896, 200122, 175213, 214825, 10156, 86595, 128868, 9576, 224182,
    189305, 247592, 172056]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [29124, 23970, 63819, 25037, 31423, 31985, 137723, 1100, 44905, 76850, 87399, 33768, 68994,
    155322, 102162, 105835, 17008, 207342, 167786, 51335, 25434, 26376, 8266, 22930, 50862, 1140,
    137740, 17655, 51457, 172785, 189215, 250050, 101643, 198896, 81887, 35603, 59446, 100165,
    40450, 96004, 1311, 2716, 9623, 28738, 164315, 45806, 185004, 183061, 46489, 25837, 60545,
    149391, 32504, 118480, 92665, 66471, 214825, 92782, 46253, 121572, 86595, 128874, 74102,
    53435, 127504, 85133, 138655, 199019, 224182, 140586, 217655, 189305, 148644, 172056, 206951,
    264097, 220044]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [30839, 44108, 16849, 95798, 29124, 39820, 100709, 39799, 187323, 23970, 72377, 72628, 6877,
    59231, 184596, 42024, 472, 176253, 17008, 158467, 72802, 22874, 28647, 175796, 25338, 65807,
    72666, 87399, 164189, 25215, 51160, 25318, 72994, 78726, 212787, 134420, 119184, 19570, 68810,
    26376, 7169, 7227, 120868, 180748, 32002, 99485, 31470, 174481, 86033, 23168, 1182, 85669,
    97983, 1830, 77954, 180257, 101643, 195378, 66365, 65153, 72919, 112375, 1273, 25929, 51184,
    126910, 180773, 68614, 40032, 216889, 151204, 19308, 175141, 32279, 67050, 78742, 45610,
    18208, 112343, 68015, 51944, 197767, 202014, 121798, 38960, 38982, 96156, 19748, 108100,
    225297, 53621, 52619, 118480, 84955, 212489, 117853, 3112, 92665, 3151, 26676, 66918, 105913,
    10156, 160436, 146988, 100508, 114332, 30178, 10459, 211237, 10502, 185053, 18759, 99706,
    53336, 195365, 4045, 10710, 155919, 92524, 117959, 264367, 213319, 77580, 126174, 192819,
    160750, 189305, 62829, 208135, 80453, 171801, 260260, 180190, 149629, 182697, 194548, 106982,
    236152, 184362, 244229, 172056, 139769, 129168, 49370]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [22350, 30860, 97484, 38539, 44282, 63819, 189694, 25167, 34001, 59272, 189097, 201695, 108753,
    64977, 137742, 184426, 29537, 41079, 253, 167808, 73107, 156438, 46467, 45015, 168821, 84801,
    100971, 211180, 172785, 64185, 101996, 46531, 125845, 78659, 60203, 100165, 970, 170074,
    81492, 91702, 207076, 206494, 170267, 81735, 18568, 99373, 10913, 88064, 137628, 130001,
    86718, 92782, 79045, 136366, 88220, 9574, 71676, 10775, 157511, 204119, 260171, 170952,
    148354, 48695, 188698, 262695, 225467, 131898, 80381, 62848, 212078]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [77892, 68781, 25003, 97492, 28414, 30922, 44217, 28446, 44282, 70601, 44326, 78321, 84400,
    7147, 253, 29469, 76899, 210797, 179847, 167808, 80696, 17203, 29406, 41079, 46531, 25167,
    7957, 31334, 1127, 900, 118253, 172785, 193637, 188334, 134323, 79797, 18832, 86101, 76870,
    50530, 50862, 86470, 170074, 174442, 17647, 100971, 170267, 101996, 18568, 147883, 163758,
    163737, 101101, 26122, 130001, 216072, 136907, 23498, 136366, 88220, 4031, 82548, 10775,
    148007, 170671, 193092, 203595, 243930, 68764, 75833, 181865]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [167712, 77892, 107144, 97492, 25003, 85, 68781, 28414, 189694, 22350, 28446, 76850, 44216,
    150477, 7147, 80696, 76899, 33768, 179847, 320, 78659, 31334, 50530, 7770, 1095, 1127, 84801,
    28677, 184426, 193637, 136806, 51683, 76870, 7957, 66134, 40310, 50862, 45270, 194220, 134323,
    79797, 115489, 197612, 147412, 136130, 54128, 195072, 86603, 88220, 88399, 86838, 178846,
    131898, 75833]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [167712, 22350, 30860, 28414, 28446, 97484, 38539, 76850, 189694, 201695, 67972, 64977, 25167,
    137740, 184426, 51459, 41079, 253, 320, 44905, 73107, 33768, 29537, 78659, 167786, 18887,
    7770, 45015, 84801, 81492, 193637, 81735, 101996, 46467, 8863, 25851, 53662, 76870, 25434,
    8266, 50862, 91702, 126811, 164315, 19146, 45806, 99373, 134323, 120416, 107301, 137628,
    86718, 190090, 10120, 136130, 52883, 86595, 88220, 9576, 142442, 82777, 225467, 178846,
    131898, 62848, 247592, 231549]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [167712, 77892, 25003, 100709, 23970, 29124, 39820, 59108, 95798, 22350, 97484, 187323, 107144,
    28446, 44216, 85, 28908, 17008, 28414, 76850, 180719, 320, 72666, 87397, 7147, 189694, 64977,
    76899, 167786, 59411, 33768, 31950, 76870, 78659, 172804, 60750, 45610, 65153, 25434, 174481,
    7770, 25215, 86142, 26376, 1095, 42024, 170110, 117578, 188291, 150477, 206414, 101683,
    192246, 18345, 97855, 184426, 85669, 51380, 32002, 127525, 95952, 19570, 120774, 84622, 28677,
    158917, 192238, 8200, 157249, 61449, 119184, 50530, 112375, 102179, 84801, 247330, 175796,
    25338, 1843, 1585, 10869, 192495, 101643, 147883, 19146, 32279, 73921, 31011, 18208, 68810,
    8266, 8436, 72919, 25551, 50862, 25929, 72475, 180748, 100971, 120688, 51944, 218593, 180257,
    193637, 164315, 51683, 89817, 28917, 8834, 125526, 28137, 53530, 38954, 194220, 46482, 19748,
    120416, 140373, 115489, 190082, 147412, 85857, 217480, 88220, 164129, 1466, 202014, 43602,
    136806, 1996, 60444, 112394, 125476, 183261, 164696, 38982, 134323, 108100, 19308, 225301,
    25851, 107301, 84882, 73408, 118480, 2345, 69542, 102807, 92721, 10120, 10156, 73909, 3310,
    44029, 136130, 130216, 26823, 39089, 43979, 190125, 137647, 98825, 248994, 71316, 39194,
    200243, 24770, 195072, 18759, 86595, 151960, 134906, 264359, 198960, 118369, 256810, 109808,
    55135, 4542, 171041, 190564, 203725, 262555, 83341, 29304, 13642, 20908, 200376, 32829,
    222900, 143474, 98455, 48182, 175389, 244828, 100601, 256199, 239688, 14200, 14222, 113564,
    123176, 107879, 178846, 131898, 171801, 149629, 161478, 106982, 247592, 236152, 227780,
    166382, 191506, 107017, 231549, 128359, 172056, 195001]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [30839, 44108, 16849, 6877, 39799, 59231, 30860, 72654, 17645, 18887, 23168, 120868, 34476,
    72994, 213100, 176253, 95982, 126811, 22874, 102162, 41079, 73258, 197767, 216889, 149391,
    86718, 211237, 99706, 225467, 260260, 180190, 182699, 181674]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, -8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [30839, 44108, 16849, 6877, 97492, 89677, 188723, 63820, 59231, 80696, 31334, 87423, 68997,
    179847, 184548, 176253, 149843, 17154, 472, 66134, 40310, 8287, 72994, 197767, 26647, 147756,
    184280, 185329, 164808, 90768, 211233, 99706]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, -8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [25016, 6861, 169382, 97492, 16849, 89677, 50327, 65826, 188723, 59178, 68328, 44344, 149843,
    17154, 80696, 63820, 46393, 8178, 157037, 34137, 78553, 22462, 43439, 38545, 31334, 40310,
    189090, 17349, 179847, 78655, 72893, 72989, 41079, 90087, 472, 51484, 66134, 50746, 107097,
    43625, 9118, 189952, 66403, 187432, 53705, 61705, 147756, 184280, 84970, 147771, 185329,
    26852, 163382, 54127, 229106, 130435, 153092, 48115, 165768, 97047, 181585, 181668]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, -8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [30839, 6877, 16849, 25016, 221, 188723, 188316, 30860, 7500, 80696, 17154, 78553, 120868,
    68997, 72994, 176253, 65807, 38545, 66134, 27973, 7232, 34476, 64309, 102162, 41079, 38960,
    213100, 107759, 136124, 121495, 42277, 164638, 105969, 90087, 197584, 229106, 199008, 201457,
    264970, 181674, 129135]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, -8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [30839, 167712, 59108, 16849, 29124, 187323, 30860, 23970, 95798, 22350, 97484, 6877, 44276,
    28414, 180719, 33598, 189694, 24109, 78553, 320, 59446, 7153, 76850, 31230, 17008, 87399,
    67972, 42024, 64977, 201681, 184426, 65793, 155322, 137723, 206414, 188316, 40879, 59411,
    76899, 167296, 105835, 176253, 172804, 33768, 247330, 192238, 78659, 44905, 34476, 26376,
    174485, 23168, 7770, 25215, 126811, 25338, 41079, 72654, 78726, 25434, 200879, 8266, 45015,
    120774, 50862, 25447, 100413, 78348, 102162, 72994, 118768, 18466, 101643, 185004, 8863,
    167786, 40532, 68810, 96004, 68015, 120868, 29537, 89759, 157234, 164315, 38960, 19146, 46467,
    213100, 23487, 198896, 10120, 211237, 121084, 18887, 95982, 18208, 25551, 164129, 7232, 84801,
    126910, 1843, 1466, 1897, 197767, 121798, 1704, 45806, 120416, 19295, 200105, 107301, 149391,
    137628, 53662, 32504, 175131, 47446, 117861, 69542, 217442, 200122, 136124, 86718, 175213,
    66918, 190090, 214825, 10156, 52859, 121495, 167388, 43683, 42277, 164638, 96866, 180906,
    194126, 190125, 101254, 24770, 86595, 128868, 203929, 134884, 103154, 243267, 254762, 235902,
    189305, 148461, 131898, 253914, 75470, 62848, 249160, 80453, 151656, 149629, 174786, 182699,
    264970, 161478, 148644, 112724, 247592, 101429, 129135, 98586, 119161, 211872, 137248, 132618,
    264574, 107017, 239474, 206704, 172056, 15471]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [44108, 25016, 100715, 31423, 17157, 34261, 211180, 65035, 22930, 34277, 253, 31985, 51457,
    164189, 65045, 73107, 72802, 87437, 85675, 2716, 45857, 77311, 81887, 121572, 25167, 59972,
    1100, 951, 73258, 51944, 28738, 81735, 10961, 86548, 26666, 92665, 30074, 10502, 178527,
    249874, 264258, 14961, 6019, 106982, 236152, 181845]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, -8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [44108, 77892, 39799, 28446, 72628, 59231, 50435, 76870, 73107, 7169, 175796, 51457, 182224,
    172907, 19570, 112375, 85669, 159432, 180748, 73258, 206494, 193637, 81735, 101996, 86548,
    26666, 92665, 3151, 30074, 146988, 10502, 99706, 61220, 264359, 178527, 208135, 171801,
    106982, 236152]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, -8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [77892, 100715, 25016, 107144, 28908, 28446, 221, 41988, 34261, 72628, 7500, 27973, 25085,
    76870, 65940, 68866, 81887, 178289, 38545, 175796, 120688, 64341, 51944, 9687, 193637, 19748,
    195403, 30074, 105969, 113453, 90087, 264359, 199008, 112639, 106982, 244886, 255608]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, -8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [44108, 77892, 25016, 100715, 28446, 31423, 34261, 22930, 7500, 34277, 65035, 31985, 27973,
    51457, 30888, 76870, 96066, 45857, 79634, 81887, 59972, 65940, 73107, 164071, 73258, 193637,
    81735, 195403, 10961, 86548, 193263, 30074, 264359, 178527, 199008, 210170, 62381, 86890,
    264258, 181845]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, -8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R07.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (3,3,5) (7,-8,7) (1,0,1) R07.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (3,3,5) (7,-8,5) (1,0,1) R07.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (3,3,5) (5,-8,5) (1,0,1) R07.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (3,3,5) (5,-8,7) (1,0,1) R07.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-4,3) (1,0,1) R07.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (3,3,5) (7,-8,3) (1,0,1) R07.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (3,3,5) (7,-8,1) (1,0,1) R07.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (3,3,5) (5,-8,1) (1,0,1) R07.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (3,3,5) (5,-8,3) (1,0,1) R07.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-4,1) (1,0,1) R07.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-8,3) (1,0,1) R07.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-8,1) (1,0,1) R07.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-8,1) (1,0,1) R07.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-8,3) (1,0,1) R07.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-4,1) (1,0,1) R07.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-8,7) (1,0,1) R07.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-8,5) (1,0,1) R07.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-8,5) (1,0,1) R07.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-8,7) (1,0,1) R07.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-4,3) (1,0,1) R07.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (3,3,5) (7,-8,-1) (1,0,1) R07.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (3,3,5) (7,-8,-3) (1,0,1) R07.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (3,3,5) (5,-8,-3) (1,0,1) R07.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (3,3,5) (5,-8,-1) (1,0,1) R07.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-4,-1) (1,0,1) R07.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (3,3,5) (7,-8,-5) (1,0,1) R07.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (3,3,5) (7,-8,-7) (1,0,1) R07.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (3,3,5) (5,-8,-7) (1,0,1) R07.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (3,3,5) (5,-8,-5) (1,0,1) R07.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-4,-3) (1,0,1) R07.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-8,-5) (1,0,1) R07.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-8,-7) (1,0,1) R07.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-8,-7) (1,0,1) R07.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-8,-5) (1,0,1) R07.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-4,-3) (1,0,1) R07.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-8,-1) (1,0,1) R07.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-8,-3) (1,0,1) R07.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-8,-3) (1,0,1) R07.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-8,-1) (1,0,1) R07.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-4,-1) (1,0,1) R07.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-2,-1) (1,0,1) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-8,-1) (1,0,1) R07.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-8,-3) (1,0,1) R07.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-8,-3) (1,0,1) R07.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-8,-1) (1,0,1) R07.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-4,-1) (1,0,1) R07.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-8,-5) (1,0,1) R07.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-8,-7) (1,0,1) R07.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-8,-7) (1,0,1) R07.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-8,-5) (1,0,1) R07.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-4,-3) (1,0,1) R07.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,-8,-5) (1,0,1) R07.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,-8,-7) (1,0,1) R07.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,-8,-7) (1,0,1) R07.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,-8,-5) (1,0,1) R07.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-4,-3) (1,0,1) R07.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,-8,-1) (1,0,1) R07.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,-8,-3) (1,0,1) R07.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,-8,-3) (1,0,1) R07.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,-8,-1) (1,0,1) R07.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-4,-1) (1,0,1) R07.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-2,-1) (1,0,1) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-8,7) (1,0,1) R07.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-8,5) (1,0,1) R07.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-8,5) (1,0,1) R07.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-8,7) (1,0,1) R07.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-4,3) (1,0,1) R07.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-8,3) (1,0,1) R07.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-8,1) (1,0,1) R07.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-8,1) (1,0,1) R07.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-8,3) (1,0,1) R07.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-4,1) (1,0,1) R07.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,-8,3) (1,0,1) R07.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,-8,1) (1,0,1) R07.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,-8,1) (1,0,1) R07.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,-8,3) (1,0,1) R07.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-4,1) (1,0,1) R07.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,-8,7) (1,0,1) R07.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,-8,5) (1,0,1) R07.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,-8,5) (1,0,1) R07.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,-8,7) (1,0,1) R07.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-4,3) (1,0,1) R07.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (3,3,5) (0,-1,0) (1,0,1) R07.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (3,3,5) (0,-1,0) (1,0,1) R07.union 0 :=
  done0

end Sun273568.Quad.Geo2.R07.NegY
