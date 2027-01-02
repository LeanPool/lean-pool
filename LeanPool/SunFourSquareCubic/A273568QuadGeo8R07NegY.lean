/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R07Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R07.NegY
/-- Packed bitset 0 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask0 : Nat := sunMask% [
  "edffefefccfffdfdfdecccfceccffefdddffeecffceddcfcedecfefffdecfccffceeefeeedcceeefccefef",
  "cceeffffffecceecffffffecccefeffcecffffffecccececccfcecccfce9f8afafccaffdfcefad88fdf98f",
  "a9bbbbbbff8ff9a988a9fbaff9bff8aff988f9abaabbefccefbf99ffafa8fbffffffa988a9fffffff988af",
  "edccefedfcedf9c8f9a98cb9a9c8f9fbfbbfafafafbbfaaaafaafeebafafbbbbbbafaffaabbaaafbbfffaf",
  "aaaaffffffabaaaaafaaaabfaaefafaaaabfabbaabaaafffffffabafafeffeeeefffeeabaaaaefeeeeaffa",
  "faedfcfcfffffffffcfcececfceceffcfdfffdeeeffcedfcfcececffeffcffffecfcfeeefefdfcfeffecff",
  "fffdfffcecfeececfcffffffedefffeeeefefceffeffffffefecfcecfefcffffffefcfffb8f8fcac88fcff",
  "fffff9f9ffae8fffadc8fcfdfffdaf88fcb888fceaaafea988feafc8ffaf88fcffffffa888fcg12/ecfcfc",
  "eccefcffffffb98cfea8c8fcffffbfafaeaffafaaaaeaafeeeefeebbbbbbaefffaabaaaaaaaffaafaafabf",
  "aabaaaafafababaaffffffffabbabfaababfaaag13/eeeefeeeeeeebbbbbbbaaeabffeafae9f8ecaffeefb",
  "8fcecaff8ffaaffe8b9f9f9bffff9a9f8e8e8fffebff9f9f8f9f9aafaeaa9f8ebaffaffeffcecbefafafff",
  "aeaffffffb8f8efeffcedecfcecbff8f8a8fdeaaaf8f9e9f8acefcfefb9f8fcbf99fda9cffcb999bfaf8ff",
  "ca988acffbffdaf88acbd88bdabafaead98afef88efafcfacbd88bca9c8acffffffa988affdececedccecb",
  "9f8acaf8caca9c8fcf9feffff8cfff8fcf9fd9dfdf88ff8ff9df9fe8ff8f98ff8f8aff8fffcfffaccfafaa",
  "efaf9ccfaffccffff8cfafc8cf8fc8cf8fffffffcccfffdccfcfcccfff88df8fffffffaeefae9f8bfaf9ca",
  "fbaf8abec88ffa88fabb99fbbae8ffbe98ffba8fcfbefcceff89fbbaaaafbffffffafaaffff98abffffffa",
  "888abffffffa8a8affdddfffddfffab88fba88cabaaeafbfffdfdbfbdbfbff9b9ffffffbfbfb9bfb9bffff",
  "ffdbfb9b9bfbdf9bff9b9bfb9f9bfbbfbbfbdbbfffdffbfb9b9bfb9g14/bfbbbffffdfdfffdfdbfb9b9bfb",
  "dbdbffbfbedfcfcffddfffcfcfcecccfcecdffcfdddfdffffffefeffeececfcfffffffcccfceeeefeedfcf",
  "eeffcffefdffcfcecfcfdccfcffffffecccffecccfcffffffecccfcecccfceceffcffffafffafffbbffafa",
  "g17/afafffafbfafabafffafffafffffffabafafabafafffafefafafafbfafbfbbffbfffffffebafafffff",
  "ffefefffffffffafafafabeffff9fffcffag10/c8ffca88fffb9dff9ae8ff8a9aff8ffffffaf9ff8b88ff8",
  "eafffaa98ffaaf8fffffcff8bf8ffaa89ff8g12/eecffcedcfffe88ff8a88ff8afcff8effaacaf8ebfbffa",
  "a8af8afcefcfefbfdbbfffdffdaf8ae8afeef8ffffffff9ab8afaebaafaababf9bffafabaabf8ab8bf9fbb",
  "ffffffaf8eafefceecfffffdafaaa8bf8fa8afcaf8ffffffbf9dbfb9f9b9bd99fdb99fb9b999b9bf9ff9fd",
  "ddfdb9fdf9ffddfdb999b9g14/99ffbf99b9bd99f9bb9db9ffffffb999ffffdffdfdddffb999b9fdddfdb9",
  "d9f9ffffffafaeafbff8faef89fdbf9fa8bf9bf9af8ff8af8fa8bfadf8efccecbfd9b9bfbbbbaf88aaaf88",
  "efaf88ecbf88b8afc8acffffffefccefffffffffdcecef98afaffca8afeafag288/e9f8bfbf9fbfb9fdf9a",
  "c88fea88fa8b999b9ae9ffaab98a8afacf8afb8a8b888b8aaaaaaa988aaafccefef98a8feeeffa888a8fff",
  "fffa88cafecdeedefdcecac88a8ecddfcaaeafbe9fffeffacffb8f8fface8feg12/aeaffaa9a8fea8acfaa",
  "fa8fabfaffaaaaafaafa8faafa8ffefa8febca8faa9affaffffffaaaeffeeeefeececfeaaa8fafdfdffa8e",
  "ffae9f8ecbfccafb8f8a8bd99fdaf8fa8bdf9f9eecfffb9f8afacacf8ef98acb999b9aaaeaab9f8aaaf88e",
  "fbfaaaabd8fb9efcfecffffffa8f8afecccecfcccecaf89afa88cbaa8caf8e9f8adfffeeffdfcedacf8fda",
  "affadffffffaefffdedfdeda8fcfdeffcedb9f9fdaafaafedfcefeffeefaff8adbff8bfacf8adffffffaaf",
  "8afecfcedecfcfda9f8adb8fdafaafafffffeeefffeeffefefeffeefefeeffefffffffefffeffeeeefeeef",
  "effefeefeeefefeeeeeffeeeeg14/eefefeeeeefffffffeeeefffeffeffeffefffffffeeeeefffefee9fba",
  "eaf9efff9faa8fdfffdf99ffbffffffaffffea99aa8f9aef8afaaa8b98ab9efeeeea98baaaf8aefaf8ae8b",
  "d8ab8a98af8ffffffb98aafedeeecefceecb98aa8a98ea8a9caf8ffffffff8feff9ffe8ad8ffca98fe8b9b",
  "ff9efcffcadafe8ffffffafafefffdffcafafeaffffffaf8fefaf8fe8bd8ff8b98feaffffffabafefedcfe",
  "cedcfefe9afe8b9afe8a9cff8e9ffffef8fafb8ffa9ac8ffda98fa9b99fbfae8ffbf98fafffffffafcfefb",
  "88fb9aaaffbb99fbbaf8fefaf8fa9fecfffb99fbfffffffa88fafeccfedeccffdaaffa9a8afa9aacffbf9f",
  "8fcbfffffb8f8f8bcf8fcffffffb9fbf9beg10/b8fdf8bff8f8b9f8fbbafaffb9f9fabffaffffffffbcf8f",
  "8g13/8f8fffdfdfdfffffffafafab9fdf9b8fff8f9f9bdffffffb8fbecac89fea98fa8b9f9bfaf8ffca98b",
  "a8b9bdf9ff89a8b8ebb8ababaaa989aabf89ffafabaafecffca889b8ffffffaaabffeccdfcffffffaf8fe8",
  "ffffffa8f9f8e9f8ffafccffbafaffbd99ffefcfffffffffaf9ffff988ffecefffef88ffffffffaaaaffa9",
  "88ffffc8ffff8fffbc8cffa888ffffffffa888ffeccfffefccffa8cfffb88cffa8c8ff"]

/-- Packed bitset 1 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask1 : Nat := sunMask% [
  "edffefefcceffdfdfdecccfceccfecfdddffeecffcedccecececfceffcecfccffceeefeeedcceeefccefef",
  "ccecffffffecccecffffffecccefeffcecffffffecccececccfcecccfce9f8afaf8caffdfcefad88fdf98f",
  "a9bbbbbbff8ff9a988a9f9aff9aff8afb988f9abaaabedccefbf99ffaf88f9ffffffa988a9fffffff988af",
  "edccefedfcedf988f9a98ca9a9c8f9fbfbbfafaeafbbfaaaafaafeabafafbbbbbbafaffaabaaaabbbfffaf",
  "aaaaffffffabaaaaabaaaaafaaefafaaaabfaabaabaaaaffffffabafafefeeeeefefeeabaaaaefeeeeabea",
  "faedfcfcfffffffffcfcececfceceffcfdfdfdeeeffcedecfcececffefecffffecfceeeefeedecfeefecff",
  "fffdfdfcecfcececfcffffffecefffeeeefeeceffcffffffefecfcececfcffffffefcfffb8f8fcac88fcff",
  "ffffb9f9ffae8fffa988fcfdfffdaf88fcb888fcaaaafea988feaf88ffaf88fcffffffa888fcg12/ecfcfc",
  "ecccfcffffffa88cfca8c8fcfbfbbfafaeafbafaaaaeaafeeeefeebbbbbbaefffaabaaaaaaaefaafaafabf",
  "aabaaaafafabaaaaffffffffaaaabeaabaafaaag13/eeeefeeeeeeebbbbbbaaaeaaffeafae9f8ecaffcefb",
  "8f8e8aff8ffa8ffe8b9f9f9bffff9a9f8e8a8fff8bff9f9b8f8f8aafaeaa9f8eaaff8efeffcecbefafafff",
  "aeaffffffa8f8efeffcececfcecaff8f8a8fce8a8f8f8e9f8acefcfefb9f8fcbd99fda98ffcb999bfaf8ff",
  "ca988acbfbffdaf88acb988bcabafaea988aeaf88efaf8facbd88bca988acffffffa988afedccecedcceca",
  "9f8acaf8caca9c8fcf9fcffff8cfff8fcf8fd9dfdf88ff8ff9df9fe8ff8f98ff8f8aff8fffcfff88cf8faa",
  "efaf98cfaff8cffff8cf8fc8cf8f88cf8fffffffcccfffcccfcfcccfff88cf8fffffffaeefae9f8afaf8ca",
  "fb8f8abac88ffa88fabb99fbbae8ffba98ffba8fcfbefccefb88fbbaaaafbffffffafaaefff88abffffffa",
  "888abffffffa888affdddfffddfffa888fba88cabaaeafbfffdfdbfbdbfbff9b9ffffffbfbfb9bfb9bffff",
  "ffdbfb9b9bfbdf9bfb9b9bfb9f9bfbbfbbfb9bbfffdffbfb9b9bfb9g14/bfb9bffffdfdfffdfdbfb9b9bfb",
  "db9bffbfbedfcfcffddfffcfcfcecccfceccffcfdddfdffffffefeefeececfcfffffffcccfceeeefeedfcf",
  "eeffcffefcffcfcccfcecccfcffffffecccffecccfcffffffecccfcecccfceccffcebffafffafffbbffafa",
  "g17/afafffabafafabafffafffafffffffabafafabafafffafefafafafbfafbfbbbfbfffffffabafafffff",
  "ffefefefffffffabafafabefffe9fffcff8g10/c8ffca88fffb99ff9ae8ff8a98ff8ffffffaf8ff8b88ff8",
  "aafffaa98ffaaf8fffff8ff8bf8ff8a88ff8g12/eccffceccfffa88ff8a88ff8afcff8effaacaf8eafbffa",
  "a8af8afcefcfefbf9bbfffdffdaf8aa8afaef8ffffffbf8ab8afaaaaafaaaabf9bffafaaaabf8ab8bf9fb9",
  "ffffffaf8aafefceecffdffdaf8aa8af8ea8afcaf8ffffffbf9dbfb9f9b9bd99fdb99fb9b999b9bf9ff9fd",
  "ddfdb9bdf9ffddfdb999b9g12/bf99ffbf99b9bd99f9b999b9ffffffb999fffdddfdfdddffb999b9fdddfd",
  "b9d9f9ffffffafaeafbff8a8af88fcaf8fa8bf99f9af8ff8af8fa8afacf8efccecbf99b9bfbbbbaf88aaaf",
  "88efaf88a8bf88b8af88a8ffffffefccefffffffefccecaf88afaffca8afeafag288/e9f8afbf9dbfb9f9b",
  "9ac88fca88fa8b999b9ae8ff8a988a8afacf8af88a8b888b8aaaaaaa988aaaf88efaf88a8feeefea888a8f",
  "fffffa888afecccecefcceca888a8ecccecaaeafae9fffeffacffb8f8ffaca8feg12/aeaffaa9a8faa8acf",
  "aafa8fabfaffaaaaafaafa8faafa8ffafa8fabca8faa8affaffffffaaaaffeeeefeececfea8a8fafdfdffa",
  "8effae9f8acaf8cafb8f8a8bd99fdaf8fa8b9f9b9eecfffa9f8afa8acf8af88a8b999b9aaaaaaa9f8aaaf8",
  "8efafaaaabc8fb8efcfecffffffa8f8afecccececccecaf88afa88ca8a8c8f8e9f8adeffceffcfcedacf8f",
  "da8ffadffffffaefffdedfceda8fcfdeffcedb9f9fdaafaafedfcefeffcefaff8adbff8bfa8f8adffffffa",
  "8f8afecfcedecfceda8f8ada8fcadaafafffffeeeffeeeffefefefeeefefeeffefffffffeeffeffeeeefee",
  "efeffefeefeeefefeeeeeffeeeeg13/eeefefeeeeefffffffeeeeffeeffefeeefefffffffeeeeefeeefee9",
  "faacaf8eafb9faa8fddffdb99ff9ffffffaffff8a98aa8f9aef8af8aa8b98ab8efeeeea98aaaaf8aefaf8a",
  "a8bd8ab8a98af8ffffffa98aafedceecedceeca98aa8a98ea8a9caf8ffffffff8fefb9ffe8ad8ffca98fe8",
  "b99ff9efcffca98fe8ffffffaf8feffdcffcabafeaffffffaf8fefaf8fe8bd8ff8a98fe8ffffffabafefed",
  "cfecedcfefa98fe8a98fe8a9cff8e9ffffaf8fafb8ffa9ac8ffda88fa9b99fbfae8ff9f98fafffffffaf8f",
  "afb88fb9aaaffbb99fbbaf8fefaf8fa9fccffdb99fbfffffffa88fafeccfedeccfeda8ffa9a88fa9a8cff9",
  "f9f8fcbffdffb8f8f8bcf8fcffffffb9f9f9beg10/b8fcf8bff8f8b8f8f8bafaffb9f8fabffaffffffffbc",
  "f8f8g12/b8f8fffdfdfdffffffbafafab9fdf9b8fff8f9f9bdffffffb8f9a8ac89fca88fa8b9f9bfae8ff8",
  "a989a8b9bdf9ff89a8b889b8aaabaaa989aaaf89efafabaafccffca889a8ffffffaaabffeccdfcffffffaf",
  "8fa8ffffffa8f9f8e9f8ffaf8cffbafaffbd99ffefcfffffffffae8ffff988ffecefffaf88ffffffffaaaa",
  "ffa988ffff88ffff8fffbc88ffa888ffffffffa888ffeccfffecccffa88fffa88cffa8c8ff"]

/-- Packed bitset 2 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask2 : Nat := sunMask% [
  "fdg15/dfffffffdg47/dg14/eg42/efffffffdfffcfdg23/dfffdg11/dg11/dg71/dg13/dfffdg12/bfffb",
  "ffffbfeeg11/effffeg12/afffbeg12/efffeg18/eefffag18/eg18/effffefffffdg17/dfdfffdg11/dg3",
  "1/dg17/dg64/bffbfdfffffcg13/eg15/daffffeg37/ag17/cfffceffffcg12/eefffcg15/bbbffffffeff",
  "fffbffbbffefffaffffffeeffffaffffabfffbg23/bffffffafffbag18/eefffeeg23/dffffffbffffdg11",
  "/9bffbfbfffffbg12/bffffbfffffbfffffffffbg49/dg17/dedfffeg18/edg27/dg18/edg10/eg10/eeg1",
  "8/dfffcg168/eg14/bbbffffffafffebfbffbbg12/eafffbfffffffbffbbg22/bfffffffeg12/bfbbg25/e",
  "g20/bg17/bg59/bg17/bg32/effffeg13/efffefeg22/eeg22/eg83/bg23/eg11/ebg22/eg24/bg11/bg33",
  "4/bffffbffffffbffff9g11/dg18/bffffbg18/bg16/bg54/bffbfffffbffffffeffffbffeg23/bfffbfff",
  "ffffeffbafffffffefffeffffbbg31/eg11/eg449/bffbfffffbg19/bfffffffbfffbbffffbg228/edfffd",
  "g15/bfdbffffdg19/eg10/b9fffdffffffefffefffffffafffaffffbbffefbfffffffffefbfffeffffffff",
  "fdg13/eg45/eg16/eeg35/efeffeffffffffeg51/9fffffdfffffbffffffeffffefffffffbfff8afffaffd",
  "ffb9ffffffeg11/afffeffdffb8fbfffbg10/bffffffeefffeg13/edg21/dfffffcfdfffdg79/bfffffdff",
  "feg11/efffffffdfffcg165/bffffffffbffbfbg12/bbg10/bbfffbfffffffbfbg35/bg37/dfffffffffbf",
  "ffffbfefffff9g11/cg16/bag15/bag11/affffffcg15/bg31/cg97/eg17/eg23/effff"]

/-- Packed bitset 3 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask3 : Nat := sunMask% [
  "g185/dg11/dg71/dg39/bg54/eg23/eg210/eg29/dfffffeg60/effffcg12/effffcg37/efffag12/effff",
  "eg35/bfffbag19/efffeeg258/eg215/eg71/eg41/eg38/bg59/bg69/efffefeg22/eg131/eg11/ebg22/e",
  "g24/bg11/bg363/dg42/bg92/bffeg35/effbafffffffefffeffffbbg43/eg749/bg36/dfffdffffffefff",
  "efffffffafffafffffbg20/efffffffffdg76/eeg37/effeffffffffeg63/bffffffeffffeg12/afffaffd",
  "fffdffffffeg11/afffefffffb9fbfffbg10/bg25/edg147/dg165/bffffffffbffffbg75/bg53/bfeffff",
  "fbg11/cg33/bbg34/bg31/cg97/eg17/eg23/effff"]

/-- Packed bitset 4 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask4 : Nat := sunMask% [
  "g17/dg127/dg39/dg83/dg34/bffffbg14/eg17/bg17/efffeg23/ag37/eg28/dg137/dfffffcg13/eg15/",
  "dfffffeg55/eg22/eefffcg15/bbg17/bffeg16/bg65/efffeg31/bg41/bg173/eg11/eg191/eg27/eg19/",
  "eg47/eg41/eg20/bg77/bg69/efffefeg130/bg35/ebg22/eg24/bg11/bg334/bg28/dg690/bffffffffbg",
  "27/bffffbg233/eg23/bg36/dfffdffffffefffefffffffafffeffffffffeg11/efffffefffffffffdg13/",
  "eg62/eeg37/eg11/eg70/eg17/bfffag13/eg11/afffeffffffefbg14/bg25/eg22/dg125/cg165/bg27/b",
  "g61/bg55/eg17/cg34/eg18/cg47/cg97/eg17/eg23/effff"]

/-- Packed bitset 5 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask5 : Nat := sunMask% [
  "g88/eg42/eg11/eg165/bg14/eg17/afffbg13/efffeg23/ag37/eg317/efffffffffbg19/ag44/bag19/e",
  "fffeg187/eg59/eg203/eg14/bbbffffffafffebfbffbbg12/eafffbg55/bfbbg25/eg20/bg77/bg55/eg1",
  "3/efffefeg23/eg106/bg35/ebg22/eg24/bg11/bg334/bg11/bffffbg71/bg630/bffffffffbg19/bffff",
  "fffbffffbffffbg228/eg23/bg47/eg11/bfffbffffbbffeg11/efbfffeg23/eg45/eg16/eeg37/eg11/eg",
  "297/eg11/eg11/eg165/bffffffffbffffbg75/bg53/bfefffffbg11/eg16/bbg15/bbg11/ag22/bg31/eg",
  "144/"]

/-- Packed bitset 6 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask6 : Nat := sunMask% [
  "g309/bg36/bg17/eg23/ag210/eg35/eg37/ag17/effffeffffeg12/eefffeg41/ag17/ebfffbg23/bffff",
  "ffbfffbag19/efffeeg162/effffeg66/eg11/eg203/eg23/afffebfbffbbg13/bfffbfffffffbffbbg22/",
  "bg20/bfbbg25/eg98/bg17/bg51/efffefeg22/eg23/eg119/ebg47/bg11/bg346/bffffbg30/bffffbg35",
  "/bg70/efffffffeg35/efffeg61/eg725/eg23/bg35/bbg10/efffefffffffbfffbffffbbg14/efffffeg8",
  "6/eg38/effeffffffffeg63/bffffffeffffeg12/afffafffffbbffffffeg11/bfffffffffbbfbfffbg10/",
  "bg25/eg28/eg107/eg177/bg13/bg24/bbfffbg45/bg53/bfefffffbg11/eg33/bbg11/ag54/eg144/"]

/-- Packed bitset 7 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask7 : Nat := sunMask% [
  "efffeg13/effffeg18/effeffefeffeg18/efeeeeefffffefeeffffffffeffeefffffffefefeg13/efeffe",
  "ffffffefeffeeffeeg11/efaffaffffffabg12/bffffbfbfffbbffaag25/bffefbfffffffbfaag10/bffff",
  "feffeffeeffbfafbffffffeffeg18/afffebffffeg11/efffbffabfffffffafeaeg13/efffefffefffefee",
  "ffffffffafffafffffffafefafffffffefffeg13/effeg159/efefeefeefeg14/efffffeefeffffffefeef",
  "eg12/efeafeffeg34/efefeg18/eeeffeg13/efabeeefefefefffeg11/eaffabeffffffaffafeg12/abeff",
  "eg10/bfffffbebffbbg16/efeefeefebbfbbfffffffffeffeffffefffffffbfffffaffeffffffeag12/bff",
  "bfbeffffebffbfbg12/affaefefffffeffeeffffafefffaeg16/effffffffbffefaffffffeffeg17/eg26/",
  "effeg38/effffffffeffeffeg20/effefffffeg11/eg27/eeffbffffffffeffaffeffefaeg22/beffeffff",
  "ffffeffbfffffafeg11/effffffefffffeffffaeffag12/eg12/efbabffffffffefabg11/befefffeafffb",
  "g26/effffffffbffffffaffabfffffffbffbbg13/bbfafbffffffeeeeg18/bg11/bg29/bg17/bg35/bg17/",
  "bg16/efffffffffefefefefffefefffeg14/effefeeefeg21/eg23/efffffffffeffffffeefefffffffeff",
  "feffffffffeg15/bfffafag23/bfffbfbbffffbfffag13/efefeg17/bffbffbfffffffefeg11/eg40/eeff",
  "efeeg11/effaffeffaffffffaffffag12/afeffeefefffffeffbfffffafag17/eeffeefeg24/eeg11/bbaf",
  "eafeg18/affaeaefeefag18/afeafeffffffafefaffffabfbfffbfffffffafefag25/efeeg14/bffbfbbff",
  "bfffffffbg18/bg40/bffffffbg11/bg20/bfbg461/bffffffffefeg12/afffabafffefafffbaag20/efff",
  "fffeaffffeffffffbfffffffffefaffffefffffefefffbfaffffffffeeg14/befffffeeffeg20/effefaef",
  "febg23/efffffffeffffffffag19/eeffeffffffbaeffeg156/effeeg10/eefaefaffffffeg13/efffefff",
  "feg20/effeefeffffffffeefffffffaefaffffffffaefbeffefeffeffeg14/eefeffffffeg21/effeg11/e",
  "ffeeeeg10/eeg33/efffefefffffffffeffeffffffeffeg18/efeefffeg10/aaag11/bg12/bffbbbfffffa",
  "affaag13/afffafefffffaffeebffffffbbfbffffffffbffbaffffeffeffeeg13/effeg19/bffffffffeff",
  "eg17/bg32/eg29/effffffffeffeffffbeffaffffffffeffeg159/afabefafeg25/afffbg18/bbfbfeg33/",
  "bg17/ag27/effeefeeffeffefeeffffffffeffeffefeeffffffffefeg15/efeeffffffffefeffffffefeg1",
  "1/eeffffeeg11/effeg11/eeg12/efeg28/efffeeffffefeg23/efffffeffffffefffefeg15/eefffeffff",
  "fefefffffffffefefff"]

/-- Packed bitset 8 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask8 : Nat := sunMask% [
  "g50/eg35/eg13/eg27/effeffffffffeg163/bffffbffffeg11/efffbffbbfffffffbfebg14/efffeg19/e",
  "fffag37/eg172/eg14/eg17/effeg15/bffffeg34/efffeg18/eeeffeg15/bbffffffffeg16/bffbbfffff",
  "ffbffbg14/bg15/bg31/eg35/bg29/bffbffffffffbffbg170/eg11/eg23/eg64/efffffffag47/eg11/eg",
  "17/efffeg27/bbfffffffffefag19/eag30/eg15/eg14/bbg25/eeeg61/bg53/bg50/efffefefffeg19/ee",
  "g105/bg29/bffffffbg22/efeg22/bg69/efeeg45/bfefffefefffffeffffffffefag17/eeffeefeg177/b",
  "ffbg601/efffbfffffffefffbbg21/eg19/bg11/bg18/eg24/bffffffefffeg25/aeffebg40/eg19/eeffe",
  "fffffffefffeg228/efffefefffffffffeffffffffeg11/efffffeffffeg18/eg30/effeg28/eeg37/eg11",
  "/eg12/eg37/bg25/bfffbfffffffbfffag13/eg11/afffeg23/bfffffffefffeg13/eg34/eg50/eg41/eff",
  "fffeg11/effeg165/bfeg48/bffbg35/bg55/eg17/eg34/eg18/eg35/eg11/eg80/efffffeg10/eg30/eg1",
  "5/"]

/-- Packed bitset 9 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask9 : Nat := sunMask% [
  "g18/effffeg18/effeffeg23/efffeeffffffeg15/efffffffeg22/eg30/bfffffffffeg13/bffffffbfff",
  "fbfffag25/bg75/bffffbg20/bffabfffffffbffag14/efffefffffffeffeffffffffag206/efefffefeg2",
  "1/eg11/efeg12/effffeg41/eg39/affeefefffeg19/ag11/ag14/ag47/effeg32/bfffffaffeffffffeg1",
  "3/bffbffefffffbffbg14/efffefefffffeffeeg10/aeg28/efeg27/eg26/effeg38/effffffffeffeg23/",
  "effefffffeg61/efag23/bg23/eg61/bbg11/ag19/eag46/affebfffffffbfffbg16/eg30/bg41/bg104/e",
  "fffefffffeg17/efffeg47/eg19/eg36/bfffbfag23/bfffbfbbffffffffag13/efffeg17/bffbffbfffff",
  "ffeg54/efffefeg21/eg11/eg12/bffffeg17/efag17/efffeeg41/affafeg21/eeeeffeg20/ag11/affff",
  "ffffabg17/bg43/bffbffbg29/bg59/bg495/eg22/efffffbaeg33/effffffbg11/bg10/efefffffeg24/b",
  "ffffffefffeg23/efaffffbg60/efffefffffffefffeg171/effaeffffffffeg22/eg20/efffefefffffff",
  "feefffffffaefeffffffffag11/eg52/eg15/efeg10/eeg33/efffefeg60/bg25/bffbbfffffffbffbag13",
  "/efffefffffffaffeeg19/bfffbfffffffeffeeg48/eg89/eg11/eg171/afefefafeg25/eg22/bbfffeg83",
  "/efefffeffffeeg16/eg29/eeg17/efeg17/eg15/eg27/eg32/eeg43/efffeg22/efffffeg17/"]

/-- Packed bitset 10 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask10 : Nat := sunMask% [
  "efffeg43/eg35/eg15/efffffffeg17/effffeg12/efffeg11/eg11/ag13/bffffffbffffbfffag25/bg75",
  "/affffbg20/bffabfffffffbffaeg13/efffefffffffeffeffffffffafffafffffffafffbg344/eg19/ag1",
  "1/ag14/bg23/bffbg17/effeffeffbbfbg18/eg16/effffffeg16/bg11/bg14/efffffefffffeffeeffffa",
  "fefffaeg16/eg11/efeg54/effeg47/effeg26/efffffeg174/ag11/ag19/eeg46/affabfffffffbfffbg1",
  "6/eg30/bg11/bg29/bg71/bg16/eg15/efffefefffeg17/efffeg47/eg19/eg36/bg29/bffffffbffffbg1",
  "7/eg24/bg65/efffefeg21/effffffeffffeg12/ag22/efag17/efffeeg68/aeeeffeg20/ag15/affffabg",
  "17/bg43/bg35/bg47/bg11/bg20/bg474/eg28/bbg29/bffffeg18/bffffefffffefffffbg26/bg10/eg23",
  "/efaffffbg60/efffeffffffbafffeg156/eg18/eg22/eg29/efffffeg29/bg11/eg27/eg24/eg15/eeeg1",
  "0/eeg33/efffefeg44/efffeg11/ag25/bffbbfffffffaffaag13/afffefefffffaffeefffffffbbfbffff",
  "ffffbfffbfffffffeffeeg48/eg89/efffffffbfffeg175/efafeg48/bbg86/effefffeffffeeg16/eeg10",
  "/eg29/effffffeg19/eg15/eg12/eg53/eg38/eg26/eg23/"]

/-- Packed bitset 11 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask11 : Nat := sunMask% [
  "g131/eg177/bg20/bffbbfffffffbffbg14/efffeg23/ag373/affbg11/bg14/bg47/eg35/bg16/bg12/bf",
  "fbfbffffffbffbfbg12/bg113/eg41/eg11/eg23/eg167/eg15/bbg10/ebg11/befffffeefffbg42/eg14/",
  "bbg89/bg17/bg35/bg50/efffefeg21/efffffeg102/bg29/bffffffbg22/eg24/bg206/bbg28/eeeffffa",
  "g18/ag11/afffbffffbbfffffbg11/bg43/bg16/bg18/bg555/eg12/efffbbefffffefffbbg29/ag11/bg1",
  "1/bg12/efffffeg24/bg36/bffffbg233/eg20/bg20/eg29/efffffeg32/bfffeg57/eg11/efffffeg10/e",
  "eg37/eg207/bg11/eg17/bg71/eg11/eg173/bfffbfeg48/bbg37/bg51/efffeg17/effffeg41/effffffe",
  "g19/eg28/eg53/eg60/effffefffffeg17/"]

/-- Packed bitset 12 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask12 : Nat := sunMask% [
  "efffeg14/efffefefffeg18/effefeffffeeffffffeeffeeffffffefffefefffeg10/eeeffffffefffffff",
  "fefeffffffeefffeg41/bg11/bbfffbbfbfffbffffbffbfffbbbffbfffffffbfffffbffffbg75/efeffffe",
  "fbbffbbaffffaabfaabffffffbffaaaffffffbbfaeaafffeefffag11/bfbfbffafffffffefffbffffeffff",
  "ffffabfabag12/effffeg13/efefeg12/efffffeffffeeefeg15/efefffffffeg13/efefffefefeffffffe",
  "ffffffefefefffffeg39/bfffffffffbg29/bfbfffbfbfffbg89/efeg14/afffffabfaffbffffffffag14/",
  "bg14/bffbffafffffbg15/efeffeffeffbbfbg188/bfffbfafffffabfaefffffffbffbbfffffffabffafaf",
  "ffafffffffefffefbffbfffbfaag16/effeffeffbbfabg157/effeg12/affffffffeffefbbffbfeg11/aeg",
  "11/bffbfaafaffffffffaffafffffbbg10/abfffffffbffbg44/bfffbg13/bfffbfffffffbfffbfffffffb",
  "ffbbfbg11/bfffbfffffffbfffffbffbg14/bffbbg13/bffbbg13/effefeg13/efefefefffeg12/effffee",
  "ffefeg12/eeffffefffffeffeffeffffffefefffffefeffffffeg17/eefefeg24/bg36/bffffbg11/effff",
  "ffbg10/afffffbffffffbg193/eeg11/abg10/efbfffbfffffffeffeeeeffefag18/affffebffbffaffbaf",
  "bffabaffffbbg10/bffffffeffffffaffabag24/bg16/bfffffbg12/bffffbffffffbffbfbg15/bg13/bff",
  "fffbffffffbffbg14/bffbfbg465/effffffeg14/bfaaffffefffffbbffbffbffffeag10/efffffaaffffe",
  "fffbfaag11/bffffefffffeeffffbbg13/effffeffffffbffffffffafeg17/bbbfffeeafefaaffafabffff",
  "baafbfaaffffeaffaffeffefffefefbfffffag13/efefeffffffbafbfag156/effeg15/efag20/efffffaf",
  "feffeffeffbbfbffeafabfefffffeffeffbffbbg19/bffbbffefeffeffeg41/efefefffeg11/efffeeefff",
  "efeffffeefffffffefefeg21/efefefefeg17/eg184/ebfffffeffffeabffffbeffffebffffbffffffag11",
  "/afffeeffffffafffefag15/eeffffffag10/effffefebfffag159/efeffffffbffffbfefafeffffffbbff",
  "fbg12/bbfffbbffffabbfbfbbafbffbbfffebffag29/bg48/effefbfeffffebbfffbfaffffeefffeefffff",
  "ffffbabbffbbbffffffafffbffffbffaffbabfefffefeffbaffffffaffbfffefffeg168/"]

/-- Packed bitset 13 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask13 : Nat := sunMask% [
  "eg24/eg22/effffeg30/eg16/eg24/eefffeg192/ag17/bffbag13/efffeg23/ag11/bg355/bfffffaffbg",
  "11/bg41/bg15/effffeg209/eg41/eg35/eg167/eg15/ag11/eg19/eeg38/bg22/bg90/bg17/bg35/bg36/",
  "eg13/efffefeg21/efffffeg102/bg36/bg47/bg206/bbg24/efffeeeffffag18/eg11/afffaffffbbbfff",
  "fbbg10/bg43/bg16/bg18/bg52/bg502/eg16/bag10/bbg29/ag10/bbg11/bg36/effffffbffffffffbfeg",
  "23/efafffebffbfbg24/eg10/bg19/efffefffffffefffeg156/eg18/efbg20/eg29/eg11/bfffbg23/bff",
  "eg69/efffffeg10/eeg37/efffeg203/bg11/bg11/efffffbg53/eg17/eg180/bffffbfffbfeg35/ag13/b",
  "g37/bg48/effefffeffffeg12/effffeg11/eg29/eg26/efffeg168/"]

/-- Packed bitset 14 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask14 : Nat := sunMask% [
  "efffeg43/eg29/eg20/eefffffffeg17/eefffeg41/bg11/bbffffbg30/bfffffbffffbg75/eg14/bfffff",
  "bffabfffffffbffag14/afffeg20/bffafffffffefffbg31/effffeg13/efefeg18/effffeeefeg25/eg15",
  "/efffefffeffffffeffffffefefeg187/efeg14/bffffffffag11/ag14/bg14/bfffffefffffbg15/efeff",
  "ffffffbbfbg194/bfffffaffaffffffffbffbg35/bfffbfag17/efffffefffbfag174/affffffffeffeg19",
  "/eeg28/bg20/bbfffffffbffbg48/bg59/bg35/bg17/bg16/efeg13/efefefefffeg17/efffeg47/efeg54",
  "/bg36/bffffbg42/bg193/eeg37/effeeeeffeg20/affffebffffffffbaffffabbffffbbg10/bffffffeff",
  "ffffaffabag24/bg16/bg18/bg46/bfffffbffffffbg17/bffbfbg472/eg16/aaffffefffffbg29/aaffff",
  "eg18/bffffefffffefffffbbg18/effffffbg10/eg23/efaffffbg23/ag16/bg19/efffeffffffbbfffbg1",
  "56/eg18/eg22/efffffbg23/efffffefffffffffbg19/bfffbg60/eg11/efffeeffffefffffffeg33/efff",
  "efefeg17/eg185/bg11/eg11/efffffbg53/eg17/efffffffbfffag173/bfefafeg30/bffffag12/bbfffe",
  "g33/bg48/effefffeffffeg12/effffeeg40/effffffefefffeg13/efffeg168/"]

/-- Packed bitset 15 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask15 : Nat := sunMask% [
  "efffeg20/eg22/eg29/efffeg17/eg25/eefffeg82/bg103/bfffbbffffffafffafffffffbffbfaffffffb",
  "ffbfbafffeefffbg18/ag43/effffeg13/efffeg18/efffffeeg27/eg23/eg13/efffeg486/bfffffbffff",
  "ffffbefffffffbg11/bfffbfafffag11/efbffbfffffbag25/bbffbg173/affffffffeffeg19/eeg19/bg1",
  "1/bg17/bbg10/bg44/bg17/bfffbfffffffbfffbfffffffbffbg14/bfffbg13/bffbg17/bbg17/bg32/eff",
  "fffeg101/eg28/bg36/bffffbg18/bg10/bfffffbg213/bg13/bfffbg13/eg23/affffebffbfffffbbfbff",
  "bbfffffbbg17/effffffafffbag24/bg16/bfffffbg12/bg52/bg24/bffffbg472/eg14/bfbag10/bg12/b",
  "g16/bag23/bg17/bg13/effffeffffffbg10/eg17/bfbfffffaffffbffffbffffffbffffbfffffeag22/ag",
  "13/efffeffffffbbfffbg156/eg41/eg11/eg15/bfefffffefffffffffbg80/efffeg16/eg12/eg41/eg17",
  "/eg184/ebg10/eabg11/bg11/ag11/bg11/bfffffbg15/eg23/effffffbg161/effffffbffffffefbfeg30",
  "/bffffefffffffffbffbbfffffffbg29/bg51/efffeg64/eg12/eg13/efffeg168/"]

/-- Packed bitset 16 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask16 : Nat := sunMask% [
  "eg24/eg22/effffeg34/eg37/eefffeg179/eg10/bbg18/bffbfag12/efffeeg15/bfbffffag48/eg13/ef",
  "ffeg23/eg29/eg528/bg12/bg10/bg17/eg17/bg29/efffffbbg176/affffffffeffefbbffffeg11/aeg11",
  "/bffbg23/bg11/bg10/bg66/bg11/bg10/bg18/bg16/bg17/bbg17/bg32/efffffeg130/bg36/bffffbg35",
  "/bg213/bg11/efbg17/eg23/effffeg10/afbfffbbffffbbg17/effffffafffbag24/bg16/bfffffbg12/b",
  "ffffbffffffbffbfbg35/bfffffffffbg14/bffffbg588/effffeg15/bfeg17/bfbfffeeefffebffbfbbff",
  "ffbg11/eg17/bg30/bbfffbg156/eg18/eg22/eg17/bbg10/eg15/bg26/eg53/eg20/eeg53/eg17/eg185/",
  "bfffffefffffbbfffffeg17/ag29/bg42/bfffbg161/eg15/bg37/efbg11/bg37/bg51/efbfefffffbg27/",
  "bfbfffbg24/ag11/bag13/efffeg168/"]

/-- Packed bitset 17 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask17 : Nat := sunMask% [
  "efffffeg18/eg22/efffffffffeeg24/efffeffffffffefffeg24/eefffeffffffeefffeg150/afffag12/",
  "eg10/bbaffffag12/affbaag12/effbaag22/ag18/eg18/eg10/eg13/efffefeg21/eg17/eg11/eg19/eg1",
  "7/efffefffffeg13/efffeffffffeg29/efffffeg11/eg29/eg12/bg17/effffeg17/eeg10/bfffbg13/ef",
  "ffeffbffbfafffffaffbaeaefffabffbfabffbbafffffffffbbbg10/bffffbfbfffbag14/efffeefffeeg1",
  "62/effffeg18/bbffffbg11/affffeg12/bg11/eg11/efffffbffffffbfffefffffffbfffffffffeg11/eg",
  "156/efffffafffaffffffffeffffaaffefbbffbfffffffeffffffeg11/affbg23/bg11/affffffffbfbbg2",
  "5/eg15/bg23/bg23/bg17/bg16/bg17/bbg31/effffeg13/efffefeg21/eeffffefffffffefffeffffffef",
  "fffeffffffeg101/affffffbffffbg35/bffffffbg11/bg184/eg21/efbg15/eeaffffag11/effffffeffb",
  "bfffffffafffafbffbbbffffbbg17/effffffeffffeffffffeffffeg24/bbfffbg11/bffffffbbfffbffff",
  "ffbbfbfbg31/bfffbfffffffffbg38/eg21/efffffffefffffffffeg25/efffefffffffefffeg11/eg25/e",
  "g11/eg437/effffeg15/bfeg12/affffafffffeeefffebffbfbbffffag18/eg10/bg24/efffffeefffefff",
  "fffeefffeg144/eg18/efbffbg17/eg17/bbfbffffffffeg11/bfffbfbffbbffeg11/bfffffeg23/eg14/e",
  "g14/eg15/effffeeg10/effefffeg10/eeg19/efffeg17/eg23/eeffffeeg22/bg11/eefffaaffffffefff",
  "aaffffbbffffffefffbag16/bbfbfffbg10/bffffffeefffeefffffeffffffeg28/eebfffbfffffbeffffe",
  "g42/eg24/bfffffffffeeg17/effffeg150/bg14/bffffffffbffffbbg20/bfbbbfffbfffffffbfbfbg33/",
  "bg31/eg19/efbfefbffebg11/efffbebfffffffffbbbg13/bfbag11/ag20/bfbg31/eg144/"]

/-- Packed bitset 18 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask18 : Nat := sunMask% [
  "g294/efffeg43/afffbg13/efffeg23/eg37/eg155/eg113/eg311/effffeg66/eg221/afffag13/ag24/e",
  "g11/bffbg23/bg11/effffffffbfbbg25/eg98/bg17/bg51/efffefeg22/effffefffffffefffeffffffeg",
  "120/bg40/bg18/bg346/bffffbg11/bg18/bffffbg84/eg21/efffffffeg35/efffeg49/eg11/eg725/eg2",
  "3/bg35/bbg10/eg11/bfffffbffbfffeg11/bg59/eg32/effefffeg35/eg42/efffffeg22/bg11/eg12/ef",
  "fffeffffbbffffffeg65/eg34/bg79/bg184/bg14/bg13/bbg22/bbbfffbg45/bg53/bfefffffbg11/eg46",
  "/bg54/eg144/"]

/-- Packed bitset 19 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask19 : Nat := sunMask% [
  "g48/eg35/efffeg12/eg24/effffeg162/efffeg12/eg30/affbbeg12/efffeg23/ag337/bg17/eg11/bg2",
  "0/bg41/bg15/effffeg239/eg11/eg203/efffffafffag13/afffeffbffbg14/eg38/bg22/bbg124/bg17/",
  "bg51/efffefeg22/effffefffffffefffeffffffeg120/bg40/bffffffbg358/bffffbg18/bg52/bg639/b",
  "g19/bg12/bffffbg228/eg20/bffbg47/eg11/bfffbfbffbbffeg17/eg69/eg16/effefffeg31/efffeg20",
  "9/efffffbg89/eg174/bg14/bffffffffbffffbbg20/bfbg13/bfbg35/bg53/bfeffffebg11/eg15/bbbg1",
  "5/bbg11/ag22/bg176/"]

/-- Packed bitset 20 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask20 : Nat := sunMask% [
  "g294/afffag23/bbg18/effbaag12/efffaag22/ag48/eg13/efffeg23/eg17/eg11/eg19/eg27/eg24/eg",
  "29/eg689/afffag13/aeg23/eg11/bffbg23/bg11/ag10/bbg65/bg23/bg17/bg16/bg17/bbg50/efffffe",
  "g35/eg131/bffffbg35/bffffffbg218/efbg22/bg11/effffffefffbg13/bfffbbffffbbg24/effffeg36",
  "/bffffbg11/bffffffbffffbffffffbffffbg35/bg618/eg20/bfeg17/afffffeeffffebffbfbbffffag29",
  "/bg192/eg23/bg17/eg17/bbg10/eg17/bg78/eg21/eg10/effefffeg10/eeg23/eg209/efffffbffffffe",
  "ffffeg267/bg39/bg11/bg89/efbfefffffbg11/eg15/bfbg28/bg199/"]

/-- Packed bitset 21 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask21 : Nat := sunMask% [
  "g294/eg28/bg18/effffag12/eg76/eg119/eg24/eg29/eg83/eg311/eg71/eg58/eg162/afffaffffffff",
  "effffaag23/eg11/bffbg23/bg11/effffffffbfbbg65/bg23/bg17/bg16/bg17/bbg54/eg24/effffeg11",
  "/eg127/bg40/bg225/efbg17/bffffbg11/eg10/bg13/bfffbbg35/eg36/bbg34/bbg118/eg89/eg470/bf",
  "eg12/affffeffffffeffffebg65/eg167/eg23/bg35/bbg10/eg17/bg18/bg59/eg32/effefffeg10/eg24",
  "/eg42/effffeg23/bg24/efffbeffffbbffffffeffffbg53/eg35/efbfffbg11/eg67/bg10/eg188/bg39/",
  "bfffbfffffffbfffbg87/bfefffffbg11/eg46/bg199/"]

/-- Packed bitset 22 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask22 : Nat := sunMask% [
  "66f76fffffff76ff7fe7f7e7f7f7776ef767ffffff6ff76f67g11/7f77766f76766ff6766f7676fff6f66f",
  "fef66f76ffff7f7efffe766f767f6f76f66f7f76ff76f66ff6766ff6effffff32ff2f22ff22f2ff22g12/3",
  "fff6fffffff22ff2377ff3322ff27ffffff22ff233fff2322ff2ffffffff6ffe62fff6222ff27f6ff66fff",
  "fff2aff2a3aff226ef66effffff7efa262af222fff2222ff222ffffff2ff23fffffff2af22a3ff3332afa3",
  "32aff662af2332ffef32aff2f2aff3afeffeeaffaaa2bff2eg12/6af62a2aff2266fe66ffffff32fe62aaf",
  "eaafff62226f6f2ffffff6fff6f22f62fffffff3ff733f3f62f22ff2622f6232ffe2322f62ff2f72efffff",
  "faffff222f6fef6f66f22f72226f62a22ff22g12/73fafa62f2f2f2f2f2g12/6ff6ff6ff2ff66f6f677f3f",
  "362f2f362fff6f2f2f36ffaf366f2fe62f2faf6f6f66ffaf36ff2f6f6f6f6fafbfaffffff62fff37ff777f",
  "fffff3afa636af623g21/22f6ef66faaf2237ff77fffffff2fff2ffff2272ffa232af22f3ffb3ffffee72f",
  "f2232af227fef6672af2232af62b3eff23feffeeffffff7afa22e2fa2ff6fe6e66fa22ffffffeffaaf62fa",
  "2f66fa2277fb3362fb2362ff276fff276ffa2362fa2e62fa2afffef67ffbb362fa26f7ff7ff2faf2f2feaa",
  "62ff22eefeefffffffbbfbbfaffabffefeffaefaffffffffaffaafaffaafbffbbfbfffbfeefeefbbffbfbf",
  "fbbffffaafaafaafaafaaffefeffffffffaafaeffefeefaafaafaafeafabffafeefeeeffffff3afaa22af2",
  "a2fff2a2aefaaafffffffffeef2af2af2ef2a23ff3b32af2b72affbf2af2f32ffaa32af2ae2ef2aafef6e6",
  "2ff2a62af2affef6f6ffffffaaf6afffffff66fe6ffffffff2faaa6ffe66fafaae27fe26g12/62fa2f22fa",
  "22b7fb3322fa23ffffffbafaab7fff7722fa2e23fa3af6fee62ffa2222fa26f6ff6722fa2226fe2a23ff62",
  "77ff77ffffff3bff3333ff33fbffbbb7ff3fffffff3fffff33ff3fb3ff33bfffbbf3ff333fff3777ff77ff",
  "ffff33ff3ff3ff3ff7fff7bfff3333ff37f7ff7737ff3333ff3f33ff3366f666ffffff72fa2262f22af3f2",
  "2266f222ffffff6fff2f6af22f62ff3f77f333eaffab62ff3e62f2a36fff2362f22ffff22af6f6e66ff2a6",
  "fbfaaefff66762f22266f66effffff66f66fffffffbafeaf2af22ff2f23ff6f22fffffff3ff33f3af62f22",
  "f32f37f3ff22f22f62ff2fffffff2ffb2f22ff2f22faaff6f6ef6ff22f32f22ff7f77ffafbaf66f6ffa3ff",
  "2feef66fffffff7afa222af222faf6222ef322ffffff2ff3affef66faafaaa7ff77f2ff2232aff263ff333",
  "fffa232af22efaf23ffef6f62fff22aafaaefef6f66af222ffffff6aff2266f66fffffff76ff662ff222f3",
  "f33f2ef322ffffff2ff22f66f22ff2f23f37f33326f22322fffe22f223affa2722f2ae22ff2af6ffe6fff7",
  "2f22f2aefef66622f22f22f62a62ff23fff777ffffff37fb3337fb33fffbfbf7f333ffffff3ff33f37f33f",
  "3ff33377f3333ff3f737ff3737f3b3ffff333ff33fbffbfbf7f7f73fff3337f73ff7fff737f33377ff7f37",
  "ffb3fefefefffffffffefffffffffefeeeeffefeffffffeffeefeeffefeefeeeffffffeefeefeeffeeeefe",
  "effffeefeefeeeeefeeffefeeeeffeeeg12/eeffefeefeeefffffff6f776fffffff2ff76f6f33ef2f33ef6",
  "ff36fffffffff33ff2f33ff3f337f7f33ffffb37f2ff36f3f337ffff37f2f3bef7f33ff7fff6fff776fff3",
  "36f7f777f2f736f6f77ff2ff3667g11/3ffff23fffff3ffff27g10/2ffffff7fffff7ffff37ffff27ffff3",
  "3ffff67ffffafffff27ffff23fffff7ffff2fffff67g10/23ffff23ffff23ffff66f677ffffff7bfb3367f",
  "667f6fa23g18/62fa2f62f22bfffbbbffff6773ffb762f223fffa2f62f22ffffffff6f6f76ff2f362f227f",
  "6f6f7f2faa362f62f62ff23feffeeffffff32ff2223ff22faffaa2eff22ffffff3fff2f66ff7f32ff3237f",
  "f332fff6326ff262eff232fff2322ff2g19/32ff2effff7f22ff2232ff3af2fff2eefeeeffffff36fa62a6",
  "f226f6f22626f222ffffff2ff62f26f2ff2ef2f237f333f6ff2326ff2626f2232ffa2366f62f26f22afff6",
  "e62ff22226f266f6f666ffffff2ef62a26ff23e7fe66fffffffefeeeaaff22f2ff22e7fe6fffffffafff2f",
  "affaafb3fb33b7fb37a2fa23a2ff2ee6fe67fffa23a2fa2ea2fefafefeeeaffa22a3fa26f6fe66aefafab3",
  "ff3bf2ff2266fe6g13/a3f62af6f22a2fff2affffff6ff22f22f22f26f22a3ff37b22f26bbbffbfaafeab6",
  "ffa2f22f22e22f6faf6f6ee2ff22e22f22ef6f76e22f22a22f6fa66ff6e67f666ffffff33fe2263f222f3f",
  "222g12/3ff33f27ff2f27fa2f37f3b323f223f3ff262ff2232ffa23ffffffb3f3fbf7f6e62fff2223f266f",
  "ff66f2bf32223f62a23fff266f666ffffffbafafafffffff2f2222ef222ffffff3ff33ffafaafa2f22377f",
  "77722f22fffffffaafaaf2ffaf3ffffff32f23af6f7e62ff22232f226f6f66f2af62222f62a22ff2266fee",
  "7ffffffbefaaa22fa22f3fe222eff22ffffff6fff2f22fa2fa2fa22bffbbb22fa6322ff2622fa232ffa236",
  "2fa3e22fa2afffee6affaaa32ff26f6fe6622fe2a2afeae32ffa2effeeeffffff33fa6a22f2eag24/66f76",
  "f32f2e237f37366f36322ffe6f6f2636fff67g18/2ff262fffffff6f66622f26222f66affffff67f667fff",
  "fff76fe6666f666fffe6666f666ffffff6ff66ffffffff6f66777f77766fe6766ff6666f6676ffe6766f66",
  "e66ff6ef6f6e66ff6f66ef66ef6f6f666f6f666f76f67ffff66f66effffff32fa2a76f76ff6f66e26f22af",
  "fffff2ff32f22ffaf22ff2a37f33f2af22b33ff3f22fa2b3fff2b22f2ae76f6eefefeeeaff22afffffff6f",
  "e6e23f22a22fefa2fff2a"]

/-- Packed bitset 23 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask23 : Nat := sunMask% [
  "66f767ffffff76ff6766f767f7f77766f767ffffff6ff76f66g11/7f77766f76766ff6766f7676fff6766f",
  "f6f66f76ffff7f76fff6766f767f6f76f66f7f76ff76f66ff6766ff66ffffff32ff2f22ff22f2ff22g12/2",
  "fff2fffffff22ff2237ff3322ff23ffffff22ff232fff2322ff2ffffffff6ffe62fff2222ff27f6ff66fff",
  "fff22ff2a22ff226ef666ffffff3afa222af222fff2222ef222ffffff2ff22fffffff2af2223ff3332af22",
  "32aff262af2232ffaf32aff2f2aff2afeffe6affaaa2aff26g12/2af62a2aff2266f666ffffff32fe22aaf",
  "eaafff62226f6f2ffffff6fff6f22f62fffffff37f733f2f62f22ff2622f6232ffe2322f62ff2f62afffff",
  "f2ffff222f6f6f6f66f22f62222f62a22ff22g12/72faf262f2f2f2f2f2g12/6ff6ff6ff2ff66f6f677f3f",
  "362f2f362fff6f2f2f36ffaf362f2fe62f2faf6f6f66ff2f36ff2f6f6f6f6fafafaffffff62fff37ff777f",
  "fffff3afa232af223g21/22f6ef66f2af2237ff777ffffff2fff27fff2232ffa232af22f3ff33ffef6e72f",
  "f2232af227fef6672af2232af62b2aff23feffeeffffff72fa2262fa2ff6fe6666fa22ffffffeffaaf62fa",
  "2f62fa2277fb3362fa2362ff276fff236ffa2362fa2e62fa2afffee67ffb3362fa26f7ff7ff2faf2f2fe2a",
  "62ff22eefeefffffffbbfbbfaffaaffefeffaefaffffffffaffaafaffaafbbfbbfbffbbfeefeefbbffbfbf",
  "fbbffffaafaafaafaafaaffefeffffffffaafaaffefeefaafaafaafeafaaffafeefeeeffffff3afaa22af2",
  "a2fff2a2aefaaafffffffffeef2af2af2af2a23ff3b32af2a32affaf2af2f32ffaa32af2ae2af2aafef6e6",
  "2ff2a22af2affef6f6ffffff2af6afffffff66fe6fffffff32fa226ffe66fafaaa26fa22g12/22fa2f22fa",
  "2237fb3322fa23ffffffaafaab7fff7722fa2e22fa2af6fee62ffa2222fa26f6fe6722fa2222fe2a22ff22",
  "77ff77ffffff33ff3333ff33fbffbb37ff3fffffff3fff3f33ff3f33ff33bfffbbf3ff333fff3777ff77ff",
  "ffff33ff3ff3ff3ff7fff73fff3333ff37f7ff7733ff3333ff3b33ff3366f666ffffff72fa2262f222f2f2",
  "2266f222ffffff6fff2f62f22f62ff2f77f333eaffab62ff2662f2236fff2362f22ffff22af6f6e66ff222",
  "fafaaefff66762f22266f66effffff66f66fffffffbafaaf22f22ff2f22ff6f22fffffff3ff33f22f22f22",
  "f22f37f3ff22f22f22ff2fffffff2ffa2f22ff2f22f22ff6f6ef2ff22f22f22ff7f77ffafaaf66f6ff22ff",
  "2f6ef66fffffff3afa222af222faf2222ef222ffffff2ff22ffef66faafaaa7ff77f2ff2232aff263ff333",
  "fffa232af22efaf22ffef6f62fff22aafaaefef6f62af222ffffff2aff2266f66fffffff76ff662ff222f3",
  "f33f26f222ffffff2ff22f22f22ff2f22f37f33322f22322fff622f2232ffa2322f22e22ff2af6ffe6fff2",
  "2f22f226f6f66622f22f22f62a22ff23fff777ffffff37fb3337f333fffbbbf7f333ffffff3ff33f37f33f",
  "3ff33337f33337f3f337ff3737f333ffff333ff33fbffbfbf7f7f73fff3337f33ff7f77737f33377ff7f37",
  "ff33eefefefffffffefeeffffffffefeeeeefefeffffffeffeefeeffefeefeeeffffffeefeefeeffeeeefe",
  "effffeefeefeeeeefeeffefeeeeffeeeg12/eefeefeefeeefffffff6f776fffffff2ff36f2f336f2f336f6",
  "ff36fffffffff33ff2f33ff3f337f7f33ffff337f2ff36f2f337ffff37f2f33ef3f33ff6fff6fff776fff3",
  "36f7f777f2f336f6f77ff2ff3667g10/33ffff23fffff3ffff27g10/2ffffff3fffff3ffff37ffff23ffff",
  "33ffff67ffff2fffff23ffff23fffff7ffff2fffff67g10/23ffff23ffff23ffff66f667ffffff73fb3366",
  "f667f2f223g18/62f22f62f223fffbbbffff6773ff3762f223fffa2f62f22ffffffff6f6f76ff2f362f227",
  "f6f6f7f2f22362f62b62ff23feffeeffffff32ff2222ff22faffaa26ff22ffffff2fff2f66ff6f22ff2237",
  "ff332fff2322ff2622ff232fff2322ff2g19/22ff26f6ff6f22ff2222ff2af2fff2eefeeeffffff36fa222",
  "6f222f6f22226f222ffffff2ff22f26f2ff26f2f237f333f6ff2326ff2626f2232ffa2326f22f26f22afff",
  "6e62ff22226f226f6f666ffffff26f62a26ff23e6fe66fffffffefeeea2ff22f2ff22e6fe6fffffffafff2",
  "faffa2fb3fb33b7fb33a2fa23a2ff26e6fe67fffa23a2fa2ea2fafafefeeeaffa22a2fa26f6fe66aafafab",
  "3ff3bf2ff2266f66eg12/22f22af2f22a2fff2affffff2ff22f22f22f22f22a37f33b22f22bbbffbfaafaa",
  "b2ffa2f22f22e22f2faf6f6ee2ff22a22f22ef6f66e22f22a22f6fa66ff6e67f666ffffff33fa2223f222f",
  "3f222g12/3ff33f23ff2f23f22f37f33323f223f3ff262ff2232ffa23ffffff33f3fbf7f6e62fff2223f22",
  "6fff66f23f22223f62a23fff266f666ffffffbafafafffffff2f22226f222ffffff3ff33ffafaaf22f2237",
  "7f77722f22fffffffaafaab2ffaf3ffffff22f22af6f6e62ff22222f226f6f66f22f22222f62a22ff2266f",
  "e66ffffffbafaaa22fa22f2fa2226ff22ffffff2fff2f22fa2f22fa22bffbbb22fa2322ff2622fa232ffa2",
  "322fa2e22fa2af6fee6affaaa22ff26f6fe6622fa2222fe2a22ff22effeeeffffff32fa6222f262g24/66f",
  "66f22f26237f37322f26322ff66f2f2636ffe67g18/2ff262fffffff6f66622f26222f66affffff66f666f",
  "fffff76fe6666f666fff66666f666ffffff6ff66ffffffff6f66777f77766f66766ff6666f6676ffe6766f",
  "66e66ff6ef6f6e66ff6f666f666f6f6f666f6f666f66f66ffff66f66effffff32fa2a66f66ef6f66e26f22",
  "affffff2ff22f22ff2f22ff2a37f33f22f22b33ff3f22f22b2fff2b22f22e66f66efefeee2ff22afffffff",
  "6f66e22f22a22f6fa2fff2a"]

/-- Packed bitset 24 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask24 : Nat := sunMask% [
  "efffeg37/efffeg19/efffefffffffefffffeg11/efffefffffffeg15/eg13/efffffefffeg11/efbbffff",
  "ffffag13/bg11/bfffafffffffabffafffffffafffffbfffffffffbg13/ag29/bfffbfeefeeffffffffefa",
  "affffafffffbag13/bffabfffffffbffaffffffffbbfebffbffefbaffffeffeffffffffaeg40/aeffffeef",
  "feefffffffefeeeg10/eg13/efffefeeffeg16/eefffffeefeffffeg12/efffeffffffeffffffefffefeff",
  "eg13/effffeg15/efefffefefeg31/efeffffffeefefffffffeg41/eg18/eeg17/efafffafeg23/abfffff",
  "ffbffag29/bbfffffbfbffbbfffffffag14/effaafabg14/effeefffffffffbfffffefffeffeeg15/bffea",
  "faeffffbffffffffefffeffbffefefffffeffefffffbfffffaeeg27/efeffffffeeg19/bbfbffag20/affa",
  "efffffffbffbbfffffffeeffeffbg14/affffbbfaeffag20/efeefaafaag11/bffefffefffffffeffeffbg",
  "26/effaffafffffaffffffffaffbffbfffffeffffffffefffffbffeffaeg19/efffeg18/eefefffffffffe",
  "fbag10/bag19/eeffag13/aafeefffffffbeg16/affabfffffffbg12/effefabfaffffffffag21/bg11/bg",
  "23/bfffffbg71/bg11/bffefefeg13/efefefffffeg21/eg47/efeg17/efffefffefefeg27/eag25/bfffb",
  "fbbffbfbfffag17/efffffffafffafffffbffbfebfffffffeg30/bg22/bafffefeg28/bffffeffffffafff",
  "fffbfffeg19/ag17/efffefefffefafffeg30/bffafeg21/aefeffabg25/bfffffaffaaffffbbfefffeeg1",
  "7/eg22/bg16/bffbffbfffffbg20/bffbg26/bg14/bg14/bg17/bffbg183/efffeg19/eg27/eg41/efffff",
  "ffefffeg30/bbg22/bg30/bg10/bg11/bbg28/bbg19/eg21/effeg28/bag20/efffffffbfffffbbg20/eff",
  "fffffefffefaag14/effeefffffffefffebbfffeg22/effeffffbfffbfffffffafffeffffffffeffffffff",
  "afffffbg20/efffeffffffbaffaeg25/effeefffffffeffeeg12/bffeafbffeffbg12/effffffffeeaffff",
  "fbffeag19/effffffefffefefeg14/aeffffeffeeg10/eefbafffffeffeg13/efffefaffaefbffbfffffff",
  "faafeeffbffeg10/aefffffffaefeffffffffag12/effeg14/afffffefeg19/efefffeg15/eg13/effffff",
  "fefeg27/efeg27/efefeg11/eefffeeg10/aeg24/bffbffffffafbffaefffffffbbffbfffffefbfffffaff",
  "aag19/bg14/eeg13/abffffffffeeg11/efffffffeffeeg37/ag11/ag20/beg13/efffefeffeffaffaefff",
  "ffffaffbeeeg11/effffbag22/efffffeeffffbg11/eefffffbffffafffffag11/eeg10/affffffefffffe",
  "ffffaeg10/baffffeffefefffffffffafebafafeg24/eeg16/eefffffbfffefeffffeg23/ag17/affag27/",
  "efeeefefffeffffeeg16/eg10/eeffffffffefeefffffeeg10/effffffffefffeg13/eg15/eg13/efeffff",
  "fffffefeg32/eeg16/effeffffffffeg18/eg10/eg14/effeffeffffffffefffff"]

/-- Packed bitset 25 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask25 : Nat := sunMask% [
  "g162/bg23/bg11/bfffbfffffffbbffbg13/bg74/bbffffbg20/bffbbfffffffbffbffffffffbfffbg25/b",
  "g41/bg308/bg29/bbfffffffbffbg29/bbfffffbfbffbbg25/bbfbbg58/bg11/bg35/bg65/bffbffbg20/b",
  "ffbffffffffbffbbg29/bffffbbfbfffbg25/bbfbbg62/bg17/bfffffbg85/bbg11/bg23/bg13/bbg28/bf",
  "ffbfffffffbg29/bg21/bg11/bg23/bg77/bg173/bg29/bfbbffbfffffbg35/bffbffbg38/bg22/bg35/bg",
  "42/bg64/bffbg23/bffffffbg31/bffbfffffbbg64/bffbg89/bg20/bg503/bbg70/bg68/bfffbfffffffb",
  "g21/bfffffbg31/bbffbg175/bg29/bg17/bg20/bffffffffbg11/bg30/bg190/bffbffffffbfbffbg29/b",
  "g20/bg29/bg167/bg35/bg18/bg10/bg23/bg17/bg11/bbg19/bffbffbg410/"]

/-- Packed bitset 26 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask26 : Nat := sunMask% [
  "g172/bg13/bg23/bfffbfffffffbfffffbg23/bg29/bfffbg17/bffffbfffffbbg13/bffbbg10/bfffffff",
  "fbfffbfffffffbg17/bg41/bg350/bg29/bffffffffbffbffffffffbg17/bffbg174/bfbffbg20/bffbg11",
  "/bg30/bfffffffbfffbg25/bffbbg11/bg211/bg11/bg17/bg11/bg17/bg11/bg21/bg11/bg101/bg11/bg",
  "307/bg143/bffbg23/bg32/bffffffffbbg505/bg65/bg188/bbg31/bg47/bg59/bg65/bg29/bfffffbfff",
  "bg49/bg23/bg29/bffffffffbffffffffbg20/bg20/bg423/bg61/bg59/bg29/bg17/bg11/bg23/bffbg86",
  "/bg17/bffbg302/"]

/-- Packed bitset 27 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask27 : Nat := sunMask% [
  "g172/bg13/bg11/bg11/bfffbfffffffbfffffbg75/bffffbg20/bffbbfffffffbffbffffffffbfffbffff",
  "fffbg17/bg380/bffffffffbffbg29/bffffffffbffbg26/bffbg59/bg11/bg35/bfffffbg65/bg20/bffb",
  "ffffffffbffbg30/bffffbbfbfffbg25/bffbbg173/bg11/bg37/bg11/bg17/bfffbfffffffbg51/bg11/b",
  "g101/bg199/bg11/bg29/bg248/bg32/bffffffffbbg103/bg59/bg20/bg503/bg29/bg41/bg68/bg11/bg",
  "21/bfffffbg31/bfffbg205/bg17/bg20/bg20/bg521/bg23/bfffffbg23/bg17/bg38/bg107/bg302/"]

/-- Packed bitset 28 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask28 : Nat := sunMask% [
  "g160/bg11/bg13/bg41/bg23/bfffffffffbg19/bfffbg22/bbffffbbg13/bfffbg19/bfffbg25/bg21/bg",
  "17/bfbg339/bg10/bg26/bffbbfffffffbffbbfffffffbfffffffffbfffffffbffbbfffffbfbg165/bfbff",
  "bbg19/bg14/bg29/bbfffffffbfffbg25/bffbbfffffbfbfffbg17/bg71/bg11/bg17/bg17/bg73/bg29/b",
  "g11/bg17/bg11/bg21/bfffffbfffffbg41/bg29/bg29/bfffffbg178/bg71/bg17/bg44/bffbg35/bffff",
  "ffffbg20/bg11/bg62/bffbbfffffbg22/bg32/bffbbfffffffbfffbg17/bg475/bg65/bg23/bg152/bg11",
  "/bbg31/bg47/bg95/bffbfffffbg20/bg35/bffbbg53/bg19/bfffbg19/bfffbfbffbfffffbffffffffbff",
  "fbg16/bbfffffffbg11/bg17/bfffffffffbfffffbg161/bg10/bbg13/bg14/bffffffffbfffbg16/bbfff",
  "ffffbffbffffffffbg27/bfbg47/bfffbg49/bfffbfffffffbg17/bfffbfffffbg169/bffbg86/bg17/bff",
  "bg302/"]

/-- Packed bitset 29 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask29 : Nat := sunMask% [
  "g262/bg23/bg23/bg19/bfffbg19/bfffbg47/bg19/bg339/bg10/bg41/bbg17/bg17/bfbg165/bfbffbbg",
  "64/bbg47/bfbfffbg211/bg41/bg17/bg11/bg21/bfffffbg47/bg65/bg178/bg71/bg17/bg83/bfffffff",
  "fbg20/bg78/bg65/bg11/bg17/bg475/bg89/bg164/bg206/bg117/bg28/bfffffbg12/bg16/bg48/bffff",
  "fbg187/bg14/bg29/bg11/bffffffffbg29/bg105/bfffffffbg17/bg179/bg107/bg305/"]

/-- Packed bitset 30 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask30 : Nat := sunMask% [
  "g186/bg65/bg29/bfffbg22/bfffffbg14/bfffbg19/bfffbg67/bg350/bg41/bffffffffbg29/bg165/bf",
  "bffbbg64/bbg37/bffbffffffffbfffbg211/bg41/bg17/bg11/bg455/bg47/bg99/bg65/bg505/bg89/bg",
  "164/bg32/bg47/bg125/bg39/bg53/bg52/bfffffbg29/bg386/bg57/bfffffffbg17/bg179/bg107/bg30",
  "5/"]

/-- Packed bitset 31 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask31 : Nat := sunMask% [
  "g13/efffffff7f7ffffff7effefffffff7ff7eg19/7fffe7ffffff7ff7f7ffffefffffff7ff7eg13/7ff7f",
  "7fef7fffff7ffffffeffffffffefffefffffffeffeffffffffeffeeg12/bfffeg12/7ffffbfbeffaffffff",
  "fbfffffbfffa7g18/bffffebeffbg19/bfffaf7eg14/e6g10/e6ffffeeffffff3fffbg13/7fffbfbeffbff",
  "bffe63bfff7fffff7ffffff7fffbeg11/e3bffag14/efffe3affaffffff6g10/efbbfffffff7f77ffefeff",
  "ffff7fffff7bffeg14/bf7affbfff6bff7f7fffff7g10/aeffffffbfffff7ffffefff6efbbffeefffeee3f",
  "ffa6g165/7g23/6fffffefffff2fffff7g17/7ffbg14/bfffffeffbfffffbbf6g11/6ffbafeffbeg20/bff",
  "bg26/bf7bfffffffff7ffffbg13/7g10/7ffffff7g11/7ffffffbffbg12/7fbffbffbffb7g16/bfbffbfff",
  "efefffefeg11/eeffffaffffffffbfffbg11/bfbffbfffffbbg10/eeffefefffffffffbfffffefeefbffae",
  "ffaffafbbffag146/eg11/effbf7ffffffaffff7g17/7eg10/bfffbf3g11/bbg20/bfffffff3g12/effffb",
  "bffffbeffff3bg20/b77bfff7fbg16/7ffffffbfffffffff7ffffbffbffb7ffffbf7ffff7g41/77fffffff",
  "ffbffbfffffeg17/bfbfffbfaeefefeeg11/affbfbg27/bfbffffffbg10/baefefeeefffffefbffaefffee",
  "ffffafeg33/7fffbf2fffffeg15/bf7ffffffffbff7ffbbg16/bffbg11/afffff6ffffffffbbf3fffff7g2",
  "1/eg11/effe7fbf3f7fef6e7feffeg10/7effff6effffaff7ff7ffbff3e7faffe73ff7f7fffaf7g15/7g17",
  "/7f77bf2f7ffffff7affe7feg11/effffbffbg20/bfffbffefaffffffffbffbbffffffffefffebbfbfffff",
  "abg11/bg13/baffbefefefeg13/effbg170/efffefffffeg10/effeffeg17/effeffeeg10/eg11/effefff",
  "ffffffeg16/effefffeg168/bg41/bfffffbg17/bg23/bg17/bbffffbbg10/7g16/77ff7f7fefeeg28/6ff",
  "fffbfffffffffbffbf7ff3f7g19/ef7ff7ff3ff7af2affef6f7fffaeffafefffafffffefffeg10/e63bfff",
  "7fbg16/3fffff7g11/3g12/effe6fffff7bfffeg25/3affeeffffff7fffe7fafffefafffefefffeg17/7fe",
  "feee7efeeg10/eef3ffefffffef63g15/ef3fffffbfffeg10/eefffffff7ffffefffeeefefeg15/effefff",
  "fffefffffffeffeefffffffefffefffeg12/efbffaeffffbffffffffbeffaffefffefffffffffaag19/bff",
  "ffefffffffefeeg11/bffeffaeg160/effbfffffbf6eg28/afffffffffbffefffffefbff3fffffag11/3ff",
  "fff6ffbffffffbf2fffff7efbbfbefbbfeefbbg17/eg16/7fffefffffff7g17/7fffff7eg10/bfffffbg11",
  "/7fffbfffffff3fffff7ffffffeffefbg18/efff7fffffffefffe7ffffffffeff7ffffeffffff7fffff7ff",
  "bfffffff6fffbff7ffbf7g24/7ffafffffefefffafefffffefefef67ffefffefefe7efff6fffffeg10/ee3",
  "bg28/7g10/6ffffff7effe7fbfffffffff7g24/7ffffefffffffeffee3bffeg18/7g12/7ff7f7ffffe6fff",
  "eeeg10/eg13/7ff7g24/e7g10/eefff6fe7ff6fe7ff6eeffffff7ff6fffeffff7ffffffeg14/af7ff7g20/",
  "bfffeg13/3ff3bffffffffbffbf3fffffffffafffffff7ff7effefeefbffbg11/eefbff2efbefeff7fffef"]

/-- Packed bitset 32 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask32 : Nat := sunMask% [
  "g186/bg35/bfffffbfffbg19/bfffffbg23/bfffbg43/bfffbg19/bfffbfffffffbg21/bg13/bg23/bg350",
  "/bg26/bg14/bffffffffbfffffbg23/bg21/bg29/bg113/bfbffbg54/bg11/bg37/bffbffffffffbfffbg2",
  "11/bg11/bg29/bg17/bg11/bg21/bg53/bfffffbg238/bg56/bffbg11/bg14/bffbg188/bffbg29/bg26/b",
  "ffffffffbbg11/bg493/bg47/bg17/bg23/bg17/bg93/bg34/bfffffbg11/bg32/bg23/bg149/bg29/bfff",
  "ffbg107/bffbfffffbffffffffbfffbg16/bg20/bg33/bg367/bfffffbg15/bfffffffbg17/bg179/bg107",
  "/bg305/"]

/-- Packed bitset 33 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask33 : Nat := sunMask% [
  "g42/7ff7g20/7ffff7g24/7ff7g132/b7g28/bg23/bg43/3fffbg17/bfbfffbg25/7fffbg13/3fffbg19/3",
  "fffbg334/7g11/3g26/bg14/bg14/bff7g14/bfffffbg21/bg29/bf7g10/7ffffbg24/7g18/7fffffffffb",
  "g17/bffffff7g16/bfbffbg42/bg11/bg10/bbg37/bfffffffffbg217/bg41/bg17/bfffffbfffffbg69/b",
  "fffffbfffffbg59/bg178/3g56/bffbg11/bfffff7ffffffffbff7g53/7f7g15/7fffff7fffffbff7fffff",
  "bffff7fffff7fffffffffbf7g15/7g84/bg17/bg23/bg11/bg17/bg523/bg41/bg23/bg28/7g39/7g18/bg",
  "28/7ff7ff3ff7g71/7fffff7g11/7g53/7g59/7g17/3g10/77g23/bg23/7g92/bffffffffbfffbg16/bg20",
  "/bg27/bfffffbg172/7g29/bg29/bg11/3fffff7g11/7g56/7g29/7fffff7g33/bg25/bg179/bg29/7g10/",
  "7ffffff7g41/7g17/3g46/7g30/7g28/7g15/7ff7fffff7g23/7g101/7ff7g38/7fffff"]

/-- Packed bitset 34 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask34 : Nat := sunMask% [
  "g71/7g11/7g119/7g101/7g11/7g16/bg17/bfffffbg12/7g58/bg34/efeg34/bffffffeg23/eg17/eg11/",
  "eg10/bg190/6g11/2g59/7g85/7g100/bffffbg11/eg11/efffffbg29/bfffffbbg10/efffffeg343/7g41",
  "/7ffffbfffffb7ffffbffffff7g87/afeg21/bg49/eg17/eg11/eg173/7fffffffff7f7g15/7g11/bg13/7",
  "fffffffff7fffffbg17/7g115/efffffffffeg31/eg203/eg413/7g39/6g18/bffff3f7g21/7fffff7g49/",
  "7g59/6g41/eg11/7g39/efffffeg23/ef6g39/eg73/efffeg43/eg64/bg172/7g29/eg23/7fffffeg11/7g",
  "17/7g385/7g11/7g348/"]

/-- Packed bitset 35 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask35 : Nat := sunMask% [
  "g13/eg17/eg89/eg195/efffffeffffffbfffbg19/beffbffbfffebbg20/bg13/bg23/bbffbg20/bg13/ef",
  "eg13/bg17/bffbffbfffebg21/beg21/effbffffeffffffbfffbg190/eg11/ag26/bg14/bfffffeffbffff",
  "fbffeg20/bg165/bffffbfffefffffffeg11/eg30/bg22/efffefeg17/effbg174/eg35/eg16/bg11/bg29",
  "/bg12/effffbg11/bbg74/bfffffbg96/eg19/bfbg27/bg19/bfefffffeg23/eg45/eg15/bg34/bffbg11/",
  "afffffeg95/bg15/bg13/bg51/bg46/bfffbffffbg25/ebbfbfffffabg11/bg13/bffffffffefeg16/bg60",
  "2/eg31/eg15/bffbffffbg21/eg11/efefffefeg15/bg23/bg57/eg37/eg23/bg29/efffffefeg14/bg29/",
  "bfffffbg32/efffefeg33/eg11/efffeg47/eg43/eg20/bg367/bfffffbg15/bfffffffbg17/bg52/eg15/",
  "bg17/bg29/afffffefefffag11/efeg37/bg47/efffffbg47/efffebg305/"]

/-- Packed bitset 36 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask36 : Nat := sunMask% [
  "eeffeffffffffeg28/efffeg19/eeffefffffffeeffeg17/efffffffeg12/efffffeg16/efffeeffffffbb",
  "ffeffbffffffffaag12/bfffefffffffaffffbffffffabffafffffffbbffebbfffabg16/eeafffffabffff",
  "ffffeeg12/bbffbfeefeeeg10/effefefbffffaabfffbbffffffaffabfffffffbffafaffffffbafbfbabff",
  "eeaafafbbffefbffffffaaffbbfefffefffaffabg22/aafffbeeffeeg10/eg11/eg13/efffefeeffeg17/e",
  "feffffefefeeg14/effeeg12/eefefefeffeg13/effffeg157/afffffafeg23/affffffffaffag14/ag11/",
  "bffbffffffffbffbfffffeffafffffabfaffffffffeefeg27/affeffafffffefffeg12/efffeg25/ebffef",
  "eg21/eefffffeffffffeafffeg11/effffffeafffeg13/bffbffffafffeffffbg11/affaefffffffbg17/b",
  "fffbg11/efffffffabfaaffefefffffffffbfbfffffeefaafabfffffffabffbg146/eg11/affaffffffffe",
  "ffaebfffbg13/eefbefaffbfeffffffaffbffffffffbefbg14/affbbfffffffaffbfffffffffeffefeefff",
  "effffffabfffeg12/bfffbg11/bfbfffbfffffffbg11/bg15/bfbfffbg31/bfffffbg11/bfffbfffffffbf",
  "ffbffefefeg13/efefefffffeg19/efeg27/eg19/efefefefeg11/efffffffefefeg24/bbfffffffeg27/b",
  "feffbg11/efffffebg10/bg11/abfefffffeffeffeg26/abfffffeg11/efffffafffag11/bg18/effffaff",
  "ffffeffffbabfffeg11/bg13/efffeffffffaafffefffffffafffag12/effeg26/bfffbfffffffaffabfef",
  "fafffffeg14/affffebffbfbfffabfffffffafffbbg12/affffefffefeaffabfffffffefffbbg12/bfffff",
  "fffbfbfffffbfffffbffffffbffbffbffbg29/bfbg12/bffffbffffffbfffffbg11/bffffbg313/bg28/bg",
  "23/bg17/bg11/bbg10/bg17/bbg10/bbffffeefeg17/efffeffeg28/bfbg10/effbffbfeafafbfffaag14/",
  "effffeffaffeafafffefefffafabbffffffeaffbffeffeeffffffbfffabfbfffag18/bfffaffeffffbffff",
  "bffffffafffebafffaeaeffebbfffeg26/efffeffffffbbffbbfffffffafffaeefeeeffffffbfffebfefaf",
  "efeffafbfffbbfffffffffeefbefaffeffefefffffffefffbafffafaffaefbffbabg15/eeeaffaffaffafe",
  "fefeeeg12/aeffbbeg12/efffffefffefeffbeg12/efffffbfffffbg11/aeffbfaffffeeeffffffffbg14/",
  "efffebfffffeffffefefffeg13/effbeeefeeg16/efefeffaebfffbbfffffffffaaffbfaffaffafaffffff",
  "fbfbffbbffbfbbfffbg12/aafefafefeeeaffaffaffffefeffefeafabaffffffeffffeefffeg11/eg37/ef",
  "feffffffffefffefffffefeffeeffffeeg16/eefffffffeffefffffeefeg11/eg17/befffbfffffffeffaa",
  "bfffbbffffffbffbffffffffaffafbffffffaefbafffffffbffbffbffbfbffffffbefabafefffeafffffbf",
  "fffffefeefaefefaffffffaeffbafeg10/befffbfefffaffffffbffffbg12/bbffffbg11/bafffbffffffb",
  "afffbbffffbg17/ebfffffbffffefefffebag10/bafffaeffeeeffffffbbffebfafafag30/bffffaffffff",
  "eefbefbbffeffefafbg24/affafffffffffefeeeaafag27/efffffefefeffffeeg12/effeeg10/eg14/eff",
  "fffeefeefffffefffffffeefffefefefeeffeffeefefefefeffeefefeffffffeg149/"]

/-- Packed bitset 37 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask37 : Nat := sunMask% [
  "eeffeg61/efffefffffffeg21/efffffffeg12/efffffeg44/bg13/bg11/bg11/bbffbfffffffbfffffbg7",
  "5/effffeffffffag13/bffabfffffffbffaffffffffbbfffffbffefbffffffffeffffffffafffbg43/eeff",
  "feg36/efffffeeg27/eg23/eg13/efefefeg179/efffffefeg23/ag11/ag29/bffffffffbffbg17/eg55/e",
  "g43/bffffeg21/eeg29/eg33/bg20/affaefffffffbg21/bg11/efffffffafffag22/effabfabg158/eg11",
  "/effag11/ag19/eeg16/ag11/bg17/afffbfffffffbg51/bg11/bg47/bg53/bg14/efefeg13/efefefffff",
  "eg21/eg47/efeg17/efffffffefefeg61/bffffbg29/bg14/eg63/efffeg30/effffeffffffeg10/eg37/e",
  "fffefffffffafffeg54/affaffeffeg25/ebffffffffbbfffffffbfffbg18/effffffaffabg34/bg26/bg4",
  "7/bg11/bg17/bg452/eg21/effeg28/bg12/eg16/bg27/efefffffefffefbbg17/eeg17/eg22/effeffffb",
  "g11/afffeg17/eg26/efffeffffffbbffbg157/eg18/efffffeg16/efffffbfffffbg11/eeg40/bg12/eg4",
  "7/efffeg15/eeffffefffffffeg39/efeg214/eeg70/beg22/effffffeg13/eg11/efffffeg34/bg11/bag",
  "10/bfffffbg23/bg12/effffbeg19/efeg13/efafeg30/bffffefffffffefffffbg55/ag27/efffffefffe",
  "ffffeeg16/eg41/eg12/eg13/efffeg11/eg156/"]

/-- Packed bitset 38 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask38 : Nat := sunMask% [
  "g42/efffeg19/efffefffffffeg21/efffffffeg35/effffeg10/eg11/eeg12/bfffeg19/afffafffffffb",
  "fffffbg21/eeafffffeg23/bfffbg17/effffeffffffeg13/bfffbg19/bfffffffffefbffffffffeg12/bg",
  "37/bg10/eg10/eg25/efffefeg21/effffffeg22/eeg12/effffeffffeg13/effffeg165/eg23/efffffff",
  "feffag29/bg11/bfffffeffafffffeg11/effeg174/bffffag23/eeg29/bg19/efffeffffeg17/eefaffaf",
  "fffffffafffbg193/eg17/ag11/bg17/eg11/bg17/eg11/ag21/bg53/bfffffbg65/bffffffeg15/efefff",
  "ffeg21/eg49/efffefeg11/efffffffffefeg78/eg17/bg14/efffffeg61/eg30/effffeffffffeg10/eg5",
  "3/eg57/effeffeg25/ebffffffffabfffffffefffbg18/effffffbffaffffffffefffbg499/bg17/bg23/b",
  "g17/bg17/eg27/eg47/bg37/effffffffefffffag19/eg10/effffffeg42/afffefffffeeg10/eg30/efff",
  "fffbg33/eg11/eg16/eefbffeg24/afafffffbffbag16/eeeeg10/efffeg18/bfeg41/efffffbg17/ag41/",
  "bg35/eg22/effffeeg15/eefffffffeffffeg39/efefffeeeeg17/effefeffffffeffffeeg15/eg37/effe",
  "g18/eg10/eg17/eg18/eg13/eg47/bg23/eg11/bfffffbg15/bfffffffag15/efag83/bg11/bg29/bg17/b",
  "g11/bfffffeffffeg17/eg35/effffffeg41/eg17/ag40/effffeeg12/efffeg41/eg12/efffefeeg17/ef",
  "fefeffffffeg149/"]

/-- Packed bitset 39 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask39 : Nat := sunMask% [
  "g13/eg52/eeffefffffffeeg20/efffffffeg12/eg35/bg15/bg12/bg23/bbffbfffffffbbfffbbfffbbg1",
  "8/bfffffbg45/eg11/eeg12/bfffbg19/bafffffbffeebaffffbg15/bg13/bg45/eg25/efffefefffeg17/",
  "effffffeg22/eeg12/efffffffffeg176/ag31/eg11/ag26/bffbg11/bfffffeffafffffaffeffffffffef",
  "feg27/effeffffffffefffeg46/efeg21/eefffffeffffffeeg15/eg25/bffbffffbfffeg19/eeg29/bg19",
  "/effeeffefeg17/eefaffag171/affeffffffffeffeg19/eeffefeg11/ag11/beg28/bg15/eg89/bfffffb",
  "g96/eg21/eg27/eg19/efefefefeg21/efeg25/bg35/bg16/eg17/bg11/effefffffeg57/bfffbg35/bg11",
  "/bfbg15/bg96/affebfeffefffffeg19/ebffbfbfffabfffffffefffbbg12/ag10/ebffag615/effeg44/b",
  "ffbfeefbg21/eg10/eefefffefefffffbg31/bfbfffbg18/bffffffeg26/eefeffffffffeg26/eg44/efff",
  "fffffeffeg17/effffeffeffefeg16/efefffffffffeg17/eefffffffffefffefeeg32/eg11/efffeg12/e",
  "fffffbg17/eeffbffffffeg10/bg19/bfffffeffffffefffeg323/bg41/bffffffeg11/bfffffbffffbg10",
  "/bbfffffeag15/efaffffeg169/bffebfbg47/effeffbfffffffffbg42/bg305/"]

/-- Packed bitset 40 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask40 : Nat := sunMask% [
  "efffeg61/eeffefffffffefffeg17/efffffffeg18/eg45/bg37/bffbg17/bbg54/eeg14/effffffbffffe",
  "ag24/bffffaffffffbafffbabffeeg18/efffbg43/eeffeeg10/eg11/eg13/efffefeeg20/effffffeg19/",
  "efffeg13/efefefeffeg176/eg31/eg11/ag14/bg14/bg11/bffffffffeffffffffeffffffffeeg205/aeg",
  "25/bfffbg19/effeeg22/effabfabg158/eg11/effeffffffffeffeg19/eeg16/ag11/bg17/eg11/bg47/b",
  "fffbg25/bg11/bg17/bfffbg31/bg21/bg14/efeg47/eg47/eg27/efeg26/bg36/bfeffbg11/effffffbg1",
  "0/bg11/ebfeg188/effeg38/affabfeffefffffeg14/affffebffbfffffbbg11/bbg17/effffffaffabg59",
  "0/efeg21/effeg28/bg18/bg10/aag26/efefffffefffafbbg14/effeeg11/bfffffbg18/bffffffeffffb",
  "ffffbffffffafffebafffeeafffefffffeg26/efffeffffffbbfffbg12/effefeg10/eg11/eg16/eeffefe",
  "ffeffefefffffffeg10/effeefffffeg28/efefefeeeg18/eg41/efffffbfffffbg11/eeffbfafffffefff",
  "ffffffbg19/bg12/eg47/efffeg16/efffffffeffffeg48/eg10/effffeg175/bffffbg36/bffffbffffff",
  "afffafffffffbfffffbffffbg10/bbffffffag15/efaffffag161/eg11/bfffffbg30/bffffafffffffeff",
  "ffbbg53/ag104/efffffffeefffeffffffeffffffefffeg168/"]

/-- Packed bitset 41 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask41 : Nat := sunMask% [
  "fdff64feff2ffeff28fdff71fcfffafcff20fffffffcffag20/cff28fffffffeff22ffffa8fffffffcffaf",
  "ffff22ffff22fdfff1feffaffcffbfffff62fffffffcf464fa2236fa4c20fd5575fc0062f8f0f2fffffff8",
  "98effeef7cff1175fffffff88128f9f53ff81020ffaaabff8aa8fc002ffef020ff2222f840f1fe2226fc4f",
  "f4f8006af9f9b9feff74fa2f36feff64fd1f7ffe2f66f80f24fffffff80f2ffaafbcff1f75fffffff80f2c",
  "f9ff24f80f24ff8facfc8facff0f35fcfff4fd0f2ef80ff5fffffff88fbcf80f66f9ff3ffcf4e6fb3337ff",
  "0a22f91173fc0062f800f2fffffff8002ffaac3afff06ffffffff80faaf9f4f6fe222ffffffff888aaf800",
  "26fcf02ffd1333f828f3fe222ff82036f86062f9f533fdff75fbbf37ff9f31f99f71fd9ff3g13/9ff3ffbb",
  "f39ff9f71fffffff99ff9f99f37f99ff1fffffffb9fb9f99f39fdff31fdbf33f99ff1ffff33fffffff99f7",
  "3f9ff3ffffffffa2f2fff082ffd117g20/80c2ffea03ffff02ffffffffc456fff052fffffffff99bff9f8e",
  "ffd113ffcf8affc0faff910fffffffffccc7ff8006ff9f3g15/e4f64fd5f75fc4ff6fc4f6g17/7dff5f64f",
  "ffffffc4f6cfdcfecfc4f65ffcfecfccfecfc4f66ffff64fd6f66fe6ff7fe6f66fc4f74fc4f66fdfffdfcf",
  "decffaeaefa88a8f999f9fc8ceaf888acfffffffc88affaaabafffcecg13/d8eacfbaabaff88a8fc88a8fc",
  "ccecfcf8f8fc88aefcccfdfeaaaaf888bff88ceaf9f9bffcfceffffffffaf8aff999fffd8aeff888afffff",
  "fff888affae8bffff8affffffff889aff98caff888afff88aff888aff88faffefafffd88aff988ffffbbff",
  "f888bffcccefffffbffcfff4fa2feefa8fe0f91ff1fffffff80fe0fffffffccffffefffaffbfeafffffff8",
  "1ff8fb3ffff82feaff8fe8faafeaf80ff0fcffe0fc8feafffffffeafeaf88ffcfffffff9fff3fcfc74fb33",
  "37ff5c64f91175fc087ef8f024fffffffe2f2ffaa1fcff1024fffffff823acf90424fc0024fffffff88aac",
  "fffffffcf024fc2226fa22f7fe2276f8f83cf80866f9f135fcf6e4fa22a6fa88a2f913f1fc8feag13/810a",
  "ffae2bafff4e4fffffffc45ecfffffff80fa0ff88a8faaaaaf900a0fcf8a8fe10a2f80ff9fffffff848f4f",
  "888eaf9ffbffdfcfcfbaafefb88f0ff11f1fd00fff900f0g13/bbff8ff51f2fffffffd4ffcf924f4ffffff",
  "ff88f8fbaffaf9f8f8fdf4f0fd04f6f900f1ff2af3fffffffd44f6fff9f9fdf575ff3377fb1971f911f1fd",
  "1373g13/911g10/1971fffffff91179f99dfdf91171ff99f9f999f9f91171fdf171ff1f73ffffffff33f7f",
  "911fdff1173f9f171fcfcfcfbbbbfffaabaf9b9fffce8faf8a8b8fffffff8ffbffaa8bfffb8b8fffffff8a",
  "fb8f9acfcf8a8f8ffffffffb8b8f8a8bafef8b8fffffff8aafffeaabaf8a8bef8acfafdf9b9fcfc64fa222",
  "6fb0a20fb3373fd19fbf84020fffffff80f2ffab038ff1020fffffff8012cf90424ff0020fffffff88aa8f",
  "80028fcf060fe0162ff00f1fe2222fc0034f80262f9f531ffffffffaaafff88affff9ffffbbffffa8bffff",
  "fffff88afffaabfff98afffffffff8dafff9dbfff88afff88efffffffff88affff8afff8fafff88g10/ccf",
  "ffff8g11/cfffaa23efa8830f99171fc807af88f30fffffff88f3ffaa23aff91f0fffffff889baf98434ff",
  "8030ffffffffa8b8f980b0fef070fc8032fe84f3ffb333f88034fcc476fbf9bg146/cf465ff2236fb3931f",
  "93171fce8ebffafa8ffffffff3f2ffaaf38ff3030fffffff8a128f9252ff82120ffa8aaf8a8a8fffffffef",
  "1f0ff24fafa20f9fe2222f8a8bcf82062f9f531fcfcecfaaa66facf60f99171fc8062g13/9917ffaa078ff",
  "9971fffffff98168f98566f88064ffccecfefeeefaa262fcf060fc8f6ff880f1fff373fd9177faa266f9f1",
  "71fcfce6ff7777ff4c64fd57f5fc4466fc44f5fffffffcff6ffefffcff54f4fffffffc556cff446ffd4464",
  "ffccecfffffffc5465fcf564fffffffc44f5fe6666fc447ffc44effdfdfdfdf66cfb2226fe4c6cfffffffc",
  "0162f83020fffffff8206ffaa038ff1020g13/90424fc6464fff8a8fffffffc4ffffcf828fc002aff88f9f",
  "e3222f8f0f4fa2f62fbf33ffeff64fb3326fffffff91371fc3362f82320fffffff8432ffaa338ff3322fff",
  "ffff9032af91f35f91731fffffff88ba8fc2320fefba9fc0f62f8c3f1fef32ff88bbcf80b72fff3b1fff77",
  "fff7fffffdd7ffdd57ffd557fff777g21/757ffffffffd557fff557ffd557ffffdfffdddffff557ffff57f",
  "fd557ffd55fffff77ffd557fff557ffdf57ffffcecfb2227fb0a20fb337bfffffffb2222fffffffd647ffb",
  "a03aff3230fffffff9032ff90424f91131ff8fa8f9c8a8fb2223fdf024fdf022f955f1ff2262f90034f900",
  "62f9f3b5fcf474fa2276fa0870ff1171fe007afc8230fffffff8f03ffbb339ff1830fffffff90138ffffff",
  "f800f0fffffff888b8fffffffcf8b8fca8baf812f1fe2236f8f43ff8f8fafbf133fcff6ffaff26faffe8f9",
  "fff1fcff62g13/9ff6ffbff39g13/8ffa8f9ff3fffff20ffffa8fffffff9ffa8fcfff0fcff66fffffffeff",
  "aaf8ff3cfffffffdff35g288/"]

/-- Packed bitset 42 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask42 : Nat := sunMask% [
  "fcff64feff2ffeff20fdff71fcffeafcff20fffffffcffag20/cff28fffffffeff22ffffa8fffffffcff2f",
  "ffff20ffff22fcfff1feff2ffcff3fffff62fffffffcf464fa2226fa0820fd5575fc0062f8f0f0fffffff8",
  "88affeef7cff1131fffffff80128f9f53ff80020ffaaaaff88a8f8002ffcf020ff2222f800f1fe2222fc4f",
  "f4f80062f9f9b9fcff64fa2f26feff64f91f7ffe2f66f80f24fffffff80f2ffaaf3cff1f35fffffff80f2c",
  "f9ff24f80f24ff8facf88facff0f24fcfff4fc0f26f80ff5fffffff88fbcf80f66f9ff3ffcf466fb3337ff",
  "0822f91173fc0062f800f2fffffff8002ffaa03afff02ffffffff80f2af9f4f6fa222ffffffff888aaf800",
  "22fcf02ffd1133f800f3fe222ff80036f80062f9f133fdff75fbbf37ff9f31f99f71fd9ff3g13/9ff3ffbb",
  "f39ff9f31fffffff99ff9f99f35f99ff1fffffff99fb9f99f31fdff31fd9f33f99ff1ffbf33fffffff99f7",
  "3f9ff3ffffffffa2f2fff082ff9117g20/8002ffaa03ffff02ffffffffc456fff042fffffffff99bff8f8a",
  "ff9113ffcf8affc0f2ff800fffffffffc447ff8006ff9f1g15/e4f64fd5f75fc4ff6fc4f6g17/7dff5f64f",
  "ffffffc4f6cfdcfecfc4f64ffcfecfccfecfc4f64ffff64fc4f66fe6ff7fe6f66fc4f74fc4f66fdfffdfcf",
  "cecffaaaefa88a8f999f9fc88eaf888a8fffffff888affaaabaffdcecg13/98cacfaaaaaff88a8f888a8fc",
  "ccecfcf8f8fc88aafcccfdfeaaaaf888bff888eaf9f9bffcfceffffffffaf8aff999fffc88eff888afffff",
  "fff888affaa8bffff8affffffff889aff98caff888afff88aff888aff88faffefaaffc88aff888ffffbbbf",
  "f888bffcccefffffbffcffe4fa2fe6fa0fe0f91ff1fffffff80fe0fffffffc4ffffafff8ffbfeafffffff8",
  "0ff8f91ffff80fe0ff8fe8faafeaf80fe0fcffe0fc8feafffffffeafeaf88ffcfffffff9fff1fcf464fb33",
  "37ff4c64f91175fc0066f8f024fffffffa2f2ffaa0fcff1024fffffff8012cf90424f80024fffffff888ac",
  "fffffffcf024fc0026fa22f7fe2226f8f034f80066f9f135fcf4e4fa22a6fa08a0f911f1fc8feag13/800a",
  "ffaa2bafff4e4fffffffc45ecfffffff80fa0ff88a8faaaaaf800a0fcf0a0fc00a2f80ff1fffffff800f4f",
  "888eaf9ffbffdfcfcfbaafefb08f0ff11f1fd00fff900f0g13/baff8ff10f0fffffffd4ffcf904f4ffffff",
  "ff88f8fbaffaf9f8f8fdf0f0fd00f2f900f1ff22f3fffffffd44f6fff9f9fdf575ff3377fb1971f911f1fd",
  "1173g13/9117fffffffff1171fffffff91179f99dfdf91171ff99f9f999f9f91171fdf171ff1f73fffffff",
  "f33f3f911f5ff1173f9f171fcfcfcfbbbbfffaabaf9b9fffca8faf8a8b8fffffff8ffbffaa8bfffb8b8fff",
  "ffff8a9b8f9acfcf8a8b8ffffffffa8b8f8a8b8fcf8b8fffffff8a8fffeaabaf8a8bcf8a8faf9f9b9fcf46",
  "4fa2226fa0820fb3373fd1173f80020fffffff80f2ffaa038ff1020fffffff80128f90424ff0020fffffff",
  "888a8f80020fcf020fc0022ff00f1fe2222f80034f80062f9f131ffffffffaaafff88affff9ffff99ffff8",
  "8afffffffff88afffaabfff98afffffffff89afff9dbfff88afff88afffffffff88affff8afff8fafff88g",
  "10/ccfffff8eg10/cfffaa236fa8830f99171fc8072f88f30fffffff88f3ffaa23aff90f0fffffff889b8f",
  "98434ff8030ffffffff88b8f88030fcf030fc8032f880f1ffb333f88034fcc476f9f9bg146/cf464ff2226",
  "fb3931f93171fca8eaffafa8ffffffff2f2ffaaf38ff3020fffffff82128f9242ff82020ffa8a8f8a8a8ff",
  "fffffcf0f0ff20f2f820f1fe2222f8a8bcf82062f9f131fcfcecfaa266fa8f60f99171fc8062g13/9917ff",
  "aa078ff9171fffffff88168f98464f88060ffccecfefeeefaa262fcf060fc8f6ff880f1ffb373f99175faa",
  "262f9f171fcf464ff7777fe4c64fd5575fc4466fc44f4fffffffcff6ffeeffcff54f4fffffffc456cff446",
  "ffc4464ffccecfffffffc4464fcf464fffffffc44f5fe6666fc447ffc446ffdfdfdfcf464fa2226fe4c64f",
  "ffffffc0062f80020fffffff8002ffaa038ff1020g13/90424fc4464fff8a8fffffffc4ffffcf020fc0022",
  "ff88f9fe2222f8f0f4fa2f62fbf33ffcff64fa2326fffffff91371fc0362f80320fffffff8032ffaa338ff",
  "3322fffffff80328f91f35f91331fffffff88ba8f80320fcfba9fc0f22f803f1fef32ff88bbcf80362fff3",
  "31fff77fff77ffff5d7ffd557ffd557fff777g21/557ffffffffd557fff557ffd557fffddfffdddffff557",
  "ffff57ffd557ffd55ffff777ffd557ffd557ffdf57ffffcecfb2226fb0820fb3373fffffffb2222fffffff",
  "d446ffba038ff1020fffffff9012ff90424f91131ff8fa8f988a8fb2223fdf020fdf022f911f1ff2222f90",
  "034f90062f9f131fcf474fa2236fa0830ff1171fc0072f80030fffffff8f03ffbb139ff1030fffffff8013",
  "8fffffff800f0fffffff888b8fffffffcf8b8fc88baf800f1fe2232f8f03ff8f8faf9f131fcff6ffaff26f",
  "affa8f9ff71fcff62g13/8ff2ffbff39g13/8ff28f9ff3fffff20ffffa8fffffff8ffa8fcfff0fcff66fff",
  "ffffeffaaf8ff34fffffff9ff31g288/"]

/-- Packed bitset 43 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask43 : Nat := sunMask% [
  "fdffeffffffffeffabfdfff9fefffbfdffbdg10/bg23/a8fffffffeffeaffffaafffffffeffag11/aafdff",
  "f9feg23/dfffdfffffffbfffbg11/bg29/dg10/bdfffffffbfffbffffbbffffb9fdg15/bf9fff9ffffbg20",
  "/efffcg10/edfdg11/9ffbdg13/afffffffffdg10/ecf9ffaefbfffcffffacfdffffffffbdg10/aff8fffd",
  "g10/beg13/dfffeg15/dfbfffffffdf9fbfffffffff8fffffeg19/afdfffefffefffffffffdf9fbfff8feg",
  "11/bfdf8fbfffafffffffeg313/effeffdfffffefffeg29/cg10/ecfdffeefeffefffffeffffffffdg14/e",
  "efeffffffffeffffffcg13/dg11/bffbff9fffffeffffffffbffffffffeffeg26/dffag11/affdffbffdff",
  "eg14/cffffffffafffffbg158/cg11/affeg14/9g17/eg29/effeffffffffbfffffcg14/eg34/cfcg10/ef",
  "fffffffefffefff9bdfffffffeffaffefffffff9fdg10/affdffbefefceefffffffdfbbdg15/aaffefefff",
  "efafeffffbcg13/dfefcfffffffbfffffbfbfbfffffag13/bf8fffffafffffdfdg11/dfffffffbfff8ffff",
  "f8fbfffbf9f8f8fffffffffcfef9fff9g11/cg13/dfcfcfffffffbfff9fff9f9g25/bfffffffffag11/cf9",
  "fffeg11/8fbfffbf9f8fcfffffffffdfffffcfdg171/cg12/bg17/bg11/bffffafffff8g19/efffbf9ffff",
  "fffff9b9ffffbbg22/beffffbeg15/decfffffffbffag14/9f9bbfffffffaffaffafffffff8f8fffffffff",
  "9acg19/9fbb9fbf9b9fffffffff9fbfffefffefaaeffffbg446/cfcg15/dfdfffeffeg17/affafffffff8g",
  "15/9ffaffaf9fffff8affdfdg21/afafffefaafffffbg14/cffecg11/9f9fff9feffeg14/bfffffaffffff",
  "fff9g13/9ffeefaffecffffecfffffffafffag13/afff9g25/dfdg13/dfdfffdfffffffdfdfdg21/dg11/d",
  "fdfffffffffdfffffdfffffffffdfdfdg13/dfdfdg25/dg11/effedfffffffeffeag13/effeg26/dfffefe",
  "ffecffffb9g23/bfffff9feffaeg39/bfdfefffafffffdfffffffafbaffffbfffffbfafffffffffbbffbff",
  "bffbfffbfffffffffbb9fffbf9g11/afefbf9fefbafffffbcg160/ecg10/a9fffbfbfffffffffbbg10/cg1",
  "1/af9fffffffffbaffdfffefff9fdffffa8fdf9b9fffafbfffffffffceefdfdf9fffaeffffffcg157/dg11",
  "/affedf9fffdg22/eg23/eef9fffffffffcfffffcg22/eefffffffeffeefffffcg300/"]

/-- Packed bitset 44 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask44 : Nat := sunMask% [
  "ffffeffffffffeffeffffffffeg44/effffffffeffefffffeg11/eg56/bg56/bffffffffbffffffffbg71/",
  "eg14/bffbg35/effbffaefbfffeffffeeg10/bg48/eg17/bg11/bg41/eg17/bfffffeg487/bfffffbfffff",
  "eg17/effeg29/ag17/bfffffeg14/eg173/eg11/affeg14/bg17/eg29/eg98/bg22/bg12/bfffffbg16/bb",
  "g16/bg45/bfffffbfbfbfffffbg59/bfbfffffffbfbg47/efffffffbfffbfffffbg25/bfffffffffag13/b",
  "fffeg11/afbfffbfffffeg202/bg17/bg42/efffbfbfffffffffbbbffffbbg23/eg53/bg59/bfffffbffff",
  "fffffbg465/eg23/effeg17/ag10/bg18/bffafffffffbag26/efbfffeffeg20/effeeg13/bfffbg19/bff",
  "fffefffffffffbg13/bffeefeffefffffeeg11/ag215/bg13/eg35/effffffffbbg31/eg43/bfffefffeg1",
  "3/affag12/bfffffffffbfffbffbffbfffbg40/eg179/abg16/bg22/bg11/baffffffefffbffffffaafffb",
  "bffffbg24/effffffeg169/ag56/effbfffffffffefffffeg342/"]

/-- Packed bitset 45 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask45 : Nat := sunMask% [
  "g13/effeffffffbfffffbffffbg35/effffffffeffebffffeg32/eg182/eg17/bg35/effbffaefbfffefff",
  "ffeg10/bg66/bg11/bfffffffffeg31/efffeg17/efeg21/efffffffeg325/efffeg29/eg16/effeffeg32",
  "/eg15/eg25/bffbffbfffffeg20/eg29/bg23/eg23/ag176/affeg32/eg29/eg98/bg22/bg12/bfffffbg3",
  "4/bg11/bg39/bfbfffffffag15/efffffbg27/bfffag15/afafffffffffeg19/eg25/bfffbfffffbg25/bg",
  "23/bg15/afffffffffeg222/bg11/bffffbfffffag19/efffbfbg16/bbg22/beg755/bfbfffbg25/efffff",
  "ffffbg13/bffeefeffeeffffeeg25/eg185/eg11/efffag47/eg10/bbg31/effbg40/bfffefffeg16/afff",
  "fbfffffbfafffffffffbfffbffbffbfffbg17/bg19/efbaffffffeg173/bg16/bg24/bg21/bfffffffbfff",
  "ffffffafbg21/eeffffffeg169/affeg53/effbfffffffffefffffeg31/effeeg306/"]

/-- Packed bitset 46 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask46 : Nat := sunMask% [
  "g203/dg59/dg189/dfbfffffffdfdfbg35/bfffffefffefffffffffdfdfbfffcfeg11/bfffffffffefffff",
  "ffeg359/cg10/ecffffeefeffeg32/effffffffeffffffcg25/bffbffbg23/effeg29/ag17/bfffffeg14/",
  "dg185/affeg14/9g17/eg32/eg77/eg12/efffffdg23/dg10/afffffbffffefeg10/bg17/bffffeg13/cg2",
  "5/bfffffbfffbfffffbg13/bg13/dg21/bfffbfffffffbfffffffffbg13/dg49/df9g25/bg21/cf9g17/bf",
  "ffbfffcg11/dfffffdfdg202/bg11/bg10/cg25/9g16/bg23/beg757/bfff9g19/bg15/9g13/9ffeffeffe",
  "cg17/bg65/dfffffffdfdfdg21/dg11/dfdfffffffffdfffffdg11/dfdg55/eg11/efffbg16/eg35/eg30/",
  "bfffffffeffag42/dfefffafffffdfffffffeffag12/ag13/bffbffbfffbg10/bbg19/efffdfeffaffffff",
  "cg173/bfffffbg46/bg23/bbfffeg24/effffffeg169/affeg29/eg23/eef9fffffffffcg37/effeefffff",
  "cg300/"]

/-- Packed bitset 47 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask47 : Nat := sunMask% [
  "g214/bffffffffbg14/bg684/eg11/efffffffeg51/eg25/bffbffbg23/eg32/ag17/bfffffeg14/eg173/",
  "eg11/affeg14/bg17/eg99/eg10/eg12/effffbg11/bg23/afffffbeffffeeg10/bg17/bg44/bfffffbfff",
  "bfffffbg49/bfffffffffbfbfffffffffbg55/bfffbfffffbg25/bfffffffffbg13/bg17/bg230/bg48/bg",
  "10/bfffffbbg23/efffffeg25/bg17/bfffbfffffffbfffffbfffffffffbg31/bg647/bg23/bg35/effeg2",
  "18/eg11/efffbg59/bg23/bg55/efffeg13/effag12/bg13/bffbffffffbg29/bg10/effffffeg172/abff",
  "fffbg46/ag18/affffbg29/effffffeg169/affeg29/eg23/eefbfffffffffefffffeg31/effeefffffeg3",
  "00/"]

/-- Packed bitset 48 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask48 : Nat := sunMask% [
  "g10/bffeffeffffff3fffffbfcffa1g31/effa9fffffffeffe3ffffeg18/7ffffabfdfffffeg35/effe7ff",
  "fdfffefceg16/ceffefffffffdf5g19/efceffffeeg10/eeg10/efffffcf5fefeeffffff5fffffffdfffdg",
  "10/b7ffffe7fdfffffeffe6ffffa4fffffffbffbg12/5fffffffaffacf9ffaefafff6ffffeg12/dfdfff5f",
  "dffaefcfffdg19/bffbg17/bbf9f5f3fffffff9f4f2g13/bfffffffdfffffffffbffbbfbf4f6fff7g17/cf",
  "eg21/6fffffff6g10/bbg154/afffffeffff7g21/afeag10/efffffffffeffeffff7ag28/eeffeffaffff6",
  "g45/dfffffefffeg29/4fffffffeffecffffeefeffefffffeg11/eeffffecfffffffefff7ffffeffffff4f",
  "ffffffdfffdg13/bffbff9fffffefffff8fefffffffffefeag10/eg23/effffffbg10/eeffefefffffffff",
  "cfffffefeag32/bffbffffdfffffffff9fdbg10/dfffbfffffffdfffffffffbfdbff9fdbffbfdg27/dfdbf",
  "fdfdg37/efefffffffff5fffffffdfff6g13/efffffffffeg11/cfffffffeg33/efffffffefffefffffcff",
  "fffffdg15/7ffffe7fffff5fefffffcfff4fffffffeffeffafffffffff4fffffffaffacffffaffefff4g19",
  "/dfff5feffaeg17/cfffffff9ffbg10/eaeg16/eag13/afcaffafffffffcfcfffffffeffecfffffffaffe8",
  "ffffbg10/decfffcecfefcfefcfffbg11/cg21/efefffffffff5f1fff4fff9feg15/bg23/9f4g23/cfffff",
  "6f6fffffefff6f3fffef7g17/9fffffffff7f7fbfff3fdf7f5fff7f7g13/bf5g11/dfffffffffbfff9fbff",
  "fffbf5f1fffdg17/7f7g15/7f7g13/9fff9g10/bg16/dfff8ffb8fffffffaffbffefffffffcg13/9f9fcfe",
  "fafef8g15/cfffefcfcfffffffefffffefebeg13/dffbg155/afffffbg29/ag23/afffffbg23/eg11/ag33",
  "0/7fffff7fff7f3fefeebffffabg21/efbg13/bf7bffff7e3g19/ef7f7fff7fbfefffbfef6e7g13/bffbbg",
  "11/6ffffe3fbfff9ffffeg14/bg29/bffe6feffecffffeg20/effeffefff9g11/7fffffffbfffbg11/7fff",
  "feffffff7fefeeffefeg12/effefffffffef6g21/eefffffeg10/eeffffff7fffffffffefffefeeeg28/a6",
  "feg11/efffafeg11/effeg30/6ffffe7ffffag14/efffcfeffaafffffffeffa7g16/bg12/eg11/9feffeag",
  "13/affaffefffffffffag13/bffbffbfff9g17/efeffedfeffeefefff9feffaffffffcg11/dg19/df7ffff",
  "f5fffff7g23/dg17/5fffff7fffffdg11/5g15/df5fffff7g15/dg13/7affffffbfff7fbfffffffff6aaff",
  "fffffff7g13/9g13/df7fffff7fdg15/6fffffffcfdf7aefdf7fdfff6effffffcfffffffdg13/6f6fefff7",
  "fff5f7fff6fffefff4fffffffefffffff7fffffff4fffffffffdfdfffffffef6f6g19/cfcfcfdfcfefffef",
  "dfef6f6g28/e6faffebfbfffdg19/bffeg20/effeaf9fffffffff0g16/eeg10/eefffffffeffeefffffcg3",
  "00/"]

/-- Packed bitset 49 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask49 : Nat := sunMask% [
  "g13/efffffffff7fffffffcfff5g31/eg11/efff7g31/dfffffeg35/eg45/5g19/eg39/5g41/7fdfffffff",
  "ff6ffffb4g31/effbefbffbefafff6g17/dfdfffdfffffefdg23/bffbg20/bfffbfffffffff6f2g13/bg20",
  "/bffbfff6g23/eg21/6fffffffeg325/efffeg29/4g19/eg21/efffffcfffffffefff7g11/5g11/dg16/bf",
  "fffffffefffffcfeg11/ebg41/bg10/efffefefffffffffdfffffefebg324/7g13/dfff5g23/5g10/bffff",
  "fbffffff7g19/dfffdg23/dfffffffdg33/ag19/ag17/eg11/afff8g17/cfffefcfffefefdg15/cg33/7f7",
  "fffffffdfeg15/bg23/9g25/efffff6feg17/7g17/bg19/dfffdg47/bfbfffffffffdg55/bfffbg31/dffb",
  "bg10/bg10/eg15/bfffefbfff9g23/eg16/beg13/dffbg594/7fff7f7feg31/eg15/bffbffff7f3g19/ef7",
  "fffff7fbfefffffef6f7g13/bfffbg17/3fbfff9g53/6fefffcg31/efffdg11/7fffffffbfffbg23/7feff",
  "fffefeg15/efffffffef6g21/eg35/efffefeg33/eg11/efffag47/6fffff7ffffbg24/bfffffffeffb7g1",
  "6/bg323/bg80/dg185/eg53/efffefbfffffffff4g29/efffffffefffeg306/"]

/-- Packed bitset 50 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask50 : Nat := sunMask% [
  "g13/efffffffff7fffffffcg47/efff7g31/dfffffeg35/efff7fffffffeg33/7g19/eg81/7fdfffffffff",
  "7ffffbg11/bg23/bffbffbffbfff7g31/dg47/bfffbfffffffff6fag13/bg20/bbfbfff6fff7g19/eg21/6",
  "fffffffeg177/7g35/eg18/bg28/eg11/6g85/7g100/bffffffffefffffcfeg11/ebg34/effffffbg10/ef",
  "ffefefffffffffdffffffffbg35/bg14/dffbg14/bg17/bffbff9ffbffbg35/dg189/7fffff7fffffffdg1",
  "7/bfffffffff7g23/7g19/dg69/ag19/bg29/afffag17/efffffffffefefdg15/eg173/3fdf7f7fff7f7g1",
  "5/7g25/bfbfffffff7g23/7g17/7f7g75/eg15/dfffefffefeg15/eg23/efeg611/7fff7f7feffffffffbb",
  "g21/eg15/bffbffff7f3g19/ef7fffff7fbfefffffef6f7g37/bfffbg53/6fefffeg31/eg15/7g35/7fefe",
  "fffefeg15/efffffffef6g21/eg17/eg23/eg33/eg11/efffefeg45/eg35/afffffffeffbg182/df7fffff",
  "7g53/7g17/7g15/df7fffff7g54/bg38/dg41/dg185/efffffbg47/efffeg11/2g29/efffffffefffeg306",
  "/"]

/-- Packed bitset 51 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask51 : Nat := sunMask% [
  "g29/bfcfffbg31/efffbfffffffefffbg37/eg35/efffffffdg35/dg153/bfffff9fffffbg23/dg11/dg45",
  "/bfbfdfbfffffffdfcfeg13/bfffffffdg13/bfbfffeg21/cfeg21/efffffffeg319/dfffffefffeg47/ef",
  "eg21/eg13/eg47/9g11/dg11/eg59/eg11/cg49/dfffffffffdfdg15/bfffffffdfffffffffbfdfff9ffff",
  "fbfdg33/dfdg195/efffffcfffefffffffefffffag29/efffeg19/dfffffefffeg17/eg21/eg19/bg13/af",
  "cfffafffffffcfffffffffeg11/afffbg21/cfffffcfffcg37/eg11/dg11/eg65/cfffffeg11/eg45/dg25",
  "/dg11/dg29/dg87/efffefffffffeg13/cg15/dfffefefefeg19/efcfffffffffefffffefffeg619/effff",
  "fffffbg21/efbg13/bfffffffffbg19/efffffffffbfefffffefeg39/bfffbg19/bg29/bfffffefffeg25/",
  "efffffeg185/eg11/efffafeg45/eg31/efffbfffffffeg101/bg121/dg29/dg11/dg201/efffffffdg13/",
  "efffffffeg25/dfffffffffefefeg25/dfcfefffffffffefeg31/efffffbg23/bg23/efffffbfffffffffe",
  "g17/eg11/efffffffefffeg306/"]

/-- Packed bitset 52 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask52 : Nat := sunMask% [
  "g13/effeg12/bfcffa9g34/affffffffefffbg28/bffffffffeg38/eg29/eg12/dg28/eg30/dffffefffff",
  "fdg28/eg11/efffffag35/aff9ffaffbffffffffeg14/dffffffffbffcg47/bfdfbfffffff9fcfag13/bg2",
  "1/bfbfcfeg21/cfeg21/efffffffeg319/dfffffefffeg29/dg10/ecffffeefeffffffffeg11/eeffffedf",
  "ffffffeffffffffeffffffcg25/bffbff9g11/bg11/effag41/bg11/effeg11/dg332/effffffffefffffc",
  "fffcfffffffeg15/dg10/affffffffefffcg19/dfffdffffbg18/cg40/ebg13/bfcfffbfffffffdfdg10/e",
  "dfffffffbfff9g16/edfffdfdfffdfffdg15/dg33/dfdfffffffffeg41/cg23/cfffffeg216/bffffffffb",
  "ffbg10/cg21/bfff9g21/cfdg16/beg757/bfff9ffffeg14/bg29/bffeffefffcg217/eg11/efffag13/ef",
  "feg30/eg10/bg24/bfffffffeffag42/dfeffeag13/effaffefffffffffbg13/bffbffbfff9g19/effedg1",
  "1/dfeffaffffffcg179/bfffffffffeeg24/bg39/eg23/eeffffffeg169/effeg29/eg23/eef9fffffffff",
  "cg37/effeefffffcg300/"]

/-- Packed bitset 53 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask53 : Nat := sunMask% [
  "g170/dffffffcg10/ddg10/ddg12/eg10/cfffffeefffffeffffeeffffeeg10/dfffffeefffdfffffddg18",
  "/bffeffeffffffffebfefff9feg14/affffff9g10/bffaffbffaffbffffffdfag14/effffffffbffeg12/d",
  "fffffdg161/bfffffbg28/bfffffbffffffdg10/dfffff9fffffbg11/bbfffffdffffdfffffdfffffdg17/",
  "99g173/dffffefffeg40/eefdffeeffffffffdfefffffffffdfeeg13/effffffffefffdffefddg22/bffbf",
  "fbffffffdfeffd9g11/bfbg39/dfaffebfffffdfeffeg11/cffffffbfbfff9ffff99g25/bffffdffffdfff",
  "fdddfffffffffbdfbffbfdg15/dfdbff9fdfffbfdg27/dddfffdfdg36/eg20/effeg44/effffffffefffff",
  "eg57/bfffffffefffdfffffdffefffffeffffffffbg11/bg26/eg10/ag11/bfffffbg21/bg18/eafffffbf",
  "fbfffbffdfebg13/bddbffafffffffcfffffffffdfdeffffffffafffbffddbffafeabffffeffffdbbffddf",
  "ffcg12/dg23/beg10/ddffffbfffffdcg22/ddg17/cg10/bfffffbffffffcfffffefffffdfffffcg16/ddg",
  "160/bfbffffefffffffffefffaffbffafffffffbffbffaffffffbeg12/bafffffffafefaffffffffbebaff",
  "fffffefebbfffffffefefffebfbefffffeg165/eaffffebg16/cg11/dbg10/cg11/dffffffbffffcfffffc",
  "g11/ceffffcbfffffbg39/bffffffffbfbffffffbffbfebffag13/eg17/bfffffffffefffffeffffffffbf",
  "fafffffefefffbfffffffeffffffbfffffbg167/bg19/ebffbfebg13/affffffbefbg13/bfffffffffbffb",
  "fag14/efffbfffffbfefffffeffefffbffffbbffbg26/dffffe9feg14/b9g11/9g16/9ffeffefffeffffff",
  "feffeeffffeffffffffddg17/dffffbbg29/dg10/ddg23/ddfffffffffdfdg11/dffffddg11/dg52/bfag1",
  "4/ebffag19/affffffbg16/bffbffffefeffffbg16/eabffffbbfffffffffeeffffffeffbffbg25/b9ffff",
  "ebg17/dfbffeffffffbg16/9ffbg15/bfbffffffffeffaffddffffdfffffeffafffdffff9g108/dg29/dff",
  "fffdg17/beafffffffffbg55/bfffffffffbfaffffeaffffefffffeag15/beeg28/efffeffffffdfffffff",
  "fefedg23/deg21/efefefffffffefeg15/dfffffffefffffefefffffffdg23/effeg26/bfffffbg17/9ffe",
  "ef9fffffffffeffffeg11/eeg19/effeefffffeg300/"]

/-- Packed bitset 54 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask54 : Nat := sunMask% [
  "g170/dg17/dg11/ddg12/eg16/eg11/eeg16/dfffffeefffdg611/dffffefffeg40/eeffffeeg20/dfeeg1",
  "3/effffffffefffdffeg25/bffbfffffffffdfffffdg13/bg51/dfeg14/cg12/dg31/bffffdffffdffffdd",
  "dfffffffffbffbg22/dbff9fdfffffdg28/dffffdg38/eg149/efffffffffdffefffffeg58/bg17/bg40/e",
  "afffffbfffffffffdfebg14/dg12/dg12/eg12/bg10/bfffffeg14/dg12/dg35/ddg11/eg22/dg18/cg23/",
  "cg11/dfffffcg180/bg18/bg13/bffbffefffffffeg21/bfffbg31/efefffefffefffffeg166/afffffbg2",
  "9/bg29/bg23/eg11/bg483/dfffffdg16/bdg28/bffeg23/efffffffffdg17/dg35/dg10/dg24/ddg11/dg",
  "11/dfffffdg11/dg54/ag14/efffag83/bg10/eg39/dffffeg20/bffeg23/bffbg17/bg15/dg10/effag17",
  "3/bg65/bg17/bffffeg23/eeg176/effeg56/9g26/eeg19/effeefffffeg300/"]

/-- Packed bitset 55 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask55 : Nat := sunMask% [
  "g189/dg11/dg59/dfffffeg11/dg75/bfffffbfffffbg516/dffffeg72/dg16/eg12/dffffdg36/dffffdg",
  "59/effffffdffffeg11/cg12/dffff9dg35/dffffdddg15/bg19/dfff9fdfffbfdg28/dffffdfdg190/dff",
  "fffdg126/eg19/bg14/ddfffefffffffcg21/efffbfffdfffefeg11/dffffddfffcg12/dg24/eg10/dg12/",
  "eg22/dg18/cg23/cfffffeg11/eg199/bfffffag21/eg13/afffffffafefafffffffffefffffffffefefff",
  "ffffffefffffeg341/efffeg13/eg33/eg11/efffffffeg11/eg201/bfffffbg13/efffffffefbg13/bfff",
  "ffffffbg19/efffffffffbfefffffeg15/bg26/dfffffdg16/bdg11/dg16/bfffffefffefffffffeg18/dg",
  "17/dffffbg30/dg10/dg24/ddg11/dg11/dfffffdg11/dg69/efffag53/eg21/efffffffbfffffffffeg40",
  "/dffffeg18/dg58/effffffdg10/eg11/bg138/dfffffdg108/eg23/eg33/eg17/edg23/deg21/efefefff",
  "ffffefeg23/efffffefefffffffdg23/eg29/bg29/9fffffffffeg17/eg19/efffeg306/"]

/-- Packed bitset 56 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask56 : Nat := sunMask% [
  "g177/eg89/eg69/bg287/bg23/9fffffbg11/bg216/dffffeg72/dg16/eg12/dffffdg23/bg12/dg17/bg4",
  "6/ebfffffdg16/cg12/9ffff99g35/dffffdddg35/dfff9fdfffbfdg28/ddfffdg59/eg120/bg11/dfffff",
  "dg17/bg11/bg113/dffbg14/dg12/cg11/dg13/bfffdg19/bfffffffdg12/dg23/bg11/dg12/eg22/ddg41",
  "/eg17/eg16/ddg181/bffbg16/affffffbg14/afffffffbfffbffffffffbffeg11/bfffffffefefffebfff",
  "fffffeg189/cg35/dg11/dfffffcg11/cg52/bg17/bffffebffag13/eg45/eg11/bfffffffeg12/bg323/d",
  "fffff9g16/b9g11/bg16/bg17/efffeg14/dg17/dffffbg30/dg10/dg24/ddg11/dg11/dfffffdg11/dg69",
  "/ebffag19/affffffbg16/bg33/bfffffbfffffffffefffffffeffbg29/dffffebg17/dffffeffffffbg35",
  "/bg17/dg10/eg11/9g108/dg29/dfffffdg17/bg11/bg72/efffffeg23/eg49/efedg23/deg59/efffffef",
  "efffffffdg83/dg27/eg19/efffefffffeg300/"]

/-- Packed bitset 57 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask57 : Nat := sunMask% [
  "g177/cg10/dg11/ddg12/eg16/eg11/eeg16/dfffffeg10/ddg604/dffffeg44/effdffefffffffffdg11/",
  "dfeg14/effffffffefffdffffddg22/bffbfffffffffdg19/bg39/dg11/dfeg14/cg12/dffff9dg25/bfff",
  "ffffffdffffdddfffffffffbffbg22/dfff9fdfffffdg27/ddffffdg38/eg20/eg132/dfffffdg127/afff",
  "ffbfffffffffdfebg14/dfbg10/dg12/eg12/bffddffffffbg33/dg35/dg35/ddg41/cg17/eg180/bffffe",
  "fffffffffefffag19/ag29/bfffbg10/bg20/efefffefffefffffeg166/ag35/bg29/bg23/eg11/bg48/bg",
  "11/bfefffag13/eg51/eg13/eg336/dffffedg16/bdg28/dffeg32/ddg17/dffffbg30/dg10/ddg23/ddg1",
  "1/dg11/dffffddg11/dg69/efffbg19/eg23/bg39/bg50/dffffeg18/dfbffeg23/bg20/bg15/dg10/effa",
  "ffffffffbg164/bg65/bg17/bffffeg23/eg33/effffffdg10/edg23/deg59/efffffefefffffffdg23/eg",
  "35/bg23/9g26/eeg19/efffefffffeg300/"]

/-- Packed bitset 58 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask58 : Nat := sunMask% [
  "g147/cecffbffffffeefffffffffdffbfffdfbffffffff9fefffffffffddfdg10/aafffffffffdf9fffeff",
  "ffbfbbff9cefffffffffbfbfffdcfdfffefeg163/cg13/efffbddfffefffff9fdfffffffffadffffafcfff",
  "ffdg15/bg17/9ddffffddg15/dfffffefefffeg324/dffdg34/eeg10/ecfddfecfdfffdfffffffddfffffd",
  "g22/effeefedffcg13/cffefffbfaffbffbffbfff9ff9ffaff9ffdfffffffe9fag12/cg13/ddfadfbfffbf",
  "fbfffff9fffffdfeg14/cdffdfffffffa9fbg14/cfcfffffffffafeaffffdffffdfeff9ddfffffffffadfa",
  "g10/ebg10/dbff9dfaffdfdfffffdffffddg21/dfefffffffffaffbg14/efffffebfefffbfefffbg28/eff",
  "ffffffeg14/bfffffbffffffbfffffbfffffbg48/cg11/eeg12/efffdfdffffffffbfbfffbffffffdbdg10",
  "/bfffffbcfffdfdg10/bg15/bfbffffeg27/dfeedfffeaffbffaffbdff9ffdfebg13/bdfaffffefffffdfd",
  "g10/effffffff9fffbfffdfffbffbbg19/dg11/bdffdg13/dfefdfffffffbbeffff9df9ffbg22/bbffdffd",
  "dfbg11/df9g12/bffffbfffffffcg10/bdfffddcfdg169/efeffffbfbffffefffffffffefffaffbg10/bff",
  "bffabefffffebeg19/bfffbffffffffbfbbffbfbg14/efffffefffefbbfbeg13/dfdfdfffffffbg12/dfff",
  "ffddf9fffffffbdffffbffffffdffbg13/9dffdg13/9dff9ffdg11/ddfbffddfdffffffffdffdg163/ebef",
  "ffffffbfbbfffffbffbfbbffbg56/bffbffbefag13/efefffffffffebffeg307/eg11/b9ffdfe9g16/b9g1",
  "4/dg10/ecfdffeffdfffdg14/bg11/9g17/dg16/dg18/dffdfffffffddffdg17/dffddfdfffffffffdfdff",
  "fffffdfdfffffdg11/dfdg52/effeg11/effebg16/effffffdffffeg14/bfffdg35/bfffffffeffeffeg35",
  "/bbffdfebffbg13/effaffebffdffffebg10/bbf9ffbdf9fff9ffffffffbfbbg14/bffbfcfffdfeffeffbf",
  "fbdg160/eeffbfbfffbeabffbffbg27/efeffffbeg10/afffffbfffffffffbfffffffbbffbeg24/eeffbfb",
  "eg157/dffffffffbffaffeg29/effbfffdg16/acf9fffffffffdg16/acg19/effeefbffbdg300/"]

/-- Packed bitset 59 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask59 : Nat := sunMask% [
  "g177/dg23/dfdg10/bg10/dfdg10/bffffdg17/dfdg169/dg19/dfffffffffdg19/eg39/dfdfffffdg15/d",
  "fffffffeg328/dg50/cfddffcg13/ddg38/eg13/dffffffffbffbfffffbfffbffdfffffdg11/dg14/dg13/",
  "ddfadfffffbffffffffdfffffdfeg14/cdffdg169/effffffffeg38/eg23/bfffffbg93/eg27/dfdg17/cf",
  "ffdfdg33/eg27/dg11/bfffffbfffbffdffbg14/dffffffefffffdg21/bfffbfffffffbg23/dg29/dfefdg",
  "15/dfbg25/bfffffffffbg11/dfdg17/bfffffffcg11/dfffdfcfdg178/bg40/eg31/bg10/bfffffbg24/e",
  "fffffeg13/dfdfdfffffffbg12/dffffffdfbfffffffbdffffbffffffdffbg13/9dffdg13/9dffdffdg11/",
  "ddg615/eg11/bdffffeg17/bdg100/dg18/dg10/dg37/dfdfffffffffdfffffdg11/dfdg55/eg11/efffbg",
  "47/dg35/bg49/bfffffeg20/ag23/bbfbfffdg35/bfefffffeffeg173/bfffffabfffffbg35/eg10/affff",
  "fbg17/bffffeg24/eefffffeg169/effeg29/effbg20/eefbg47/effeeg306/"]

/-- Packed bitset 60 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask60 : Nat := sunMask% [
  "g170/dffffffdg10/dg11/ddfdg10/eg10/dfffffeg11/eeg15/ddfdfffeg183/bfdfffffffff9fdffffff",
  "fffbdg28/bg17/9dg30/eg328/dg49/ecfdffeefffffdfffffffddfffffdg25/efffdffcg22/effbffbffb",
  "ffffffdfffffdg13/bg29/ag15/dfffffdfeg14/cg12/dg169/efffffeg32/eg110/eg12/efffffdg23/dg",
  "10/bg12/dg10/bg17/bg40/eaffbffbffbfffbffdfebg13/bdfbg10/dfdg10/effffffffbfffbfffdfffbf",
  "fbbg19/dg12/dffdg32/ddf9g25/bffffffdffbg11/df9g17/bfffffffcg11/dfffdfcfdg178/bg14/efff",
  "eg13/bffbffefffffffeg21/bfffbg10/bbg19/efffffefffefffffeg38/dfffffdff9ffffffffdg11/dff",
  "bg32/dff9g15/dfbg14/dg611/dffdfedg16/bdg14/dg13/dffeffffffdg44/dg35/dffdfffffffdfffdg2",
  "0/ddfdfffffffffdfdfffffffffdfffffdg11/dfdg52/effeg11/effebg83/bfffffffeffeg42/dfefffbg",
  "16/bg26/bffbg17/bbg19/efffdfeffeffffffdg166/bg12/bg46/bfffffbg17/bbfffeg24/eefffffeg16",
  "9/affeg53/eef9fffffffffdg37/effeefffffdg300/"]

/-- Packed bitset 61 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask61 : Nat := sunMask% [
  "g177/dg10/dg11/ddfdg10/eg10/dfffffeg11/eeg15/ddfdfffeg179/efffbg11/bfdfffffffffbg13/dg",
  "15/bg17/bg31/eg328/dffdg47/efddffcg53/eg25/bffbffbfff9ffdg19/bg12/dg14/dfadfbfffbg14/d",
  "feg14/cdffdg40/bffffdffffdffffffdfffffffffbffbg22/dfff9fffffffdg33/dg38/eg162/eg29/dg1",
  "7/cg75/eafffffbffffffbffdfebg14/dg12/dfdg10/eg12/bfffdffffffbg69/ddg34/ddg41/cg17/cg18",
  "5/efffffffffefffeg19/eg65/efffffefffefffffeg38/dffffffff9ffffffffdg11/dffbg14/dffdg33/",
  "dfbffddfdg185/bfbfffffffffbfffffbg65/eg13/eg336/dffdfedg16/bdg65/dg53/dffdg11/dg20/ddf",
  "dfffffffffdg11/dfffffdg11/dfdg67/eg47/bg47/eg41/bfffffefffbg16/bffeg23/bfffdg16/bg18/b",
  "fefffffeffefffffbg167/bg65/bg17/bffffeg201/eg35/bg23/9g26/edg19/efffeg306/"]

/-- Packed bitset 62 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask62 : Nat := sunMask% [
  "g149/dg20/dffffffdg10/9g11/ddfdg10/bg27/bg13/bg176/eg17/bfdfffffffffbg41/bg49/efffeg32",
  "4/dg50/efddffcg13/ddg28/efffefefffeg25/bfffffbfffbff9ffbg14/9g29/dfadg14/9fffffdfeg14/",
  "cdffdfffffffabg16/cfeg22/dfeg15/dg28/dffag15/dg24/efffffffffaffbg23/eg38/eg123/eg14/bf",
  "ffffbffffffdfdg17/cg39/eg27/dfffdg14/dffbffdffbg14/dffffffefffffdfdg85/dfefdfffffffbbf",
  "ffff9dfbffbg22/bffffffdg34/bfffffffcg15/ddcfdg169/eg23/efffeg19/efeg63/efffffefffeffff",
  "feg13/dfdg22/dffffffdg10/dg11/dg16/ddffdg20/dg17/ddfdg175/eg107/eg11/efffeg307/eg12/df",
  "fffebg43/eeg26/bg11/dg34/dg18/dg11/dg36/dg17/dg11/dfdg67/efffbg43/bg39/bg13/eg35/bffff",
  "febffbg16/bffebg22/9g18/bfbg18/bfefffffeffefffffbg171/bg283/bg59/aeg28/bg24/eg306/"]

/-- Packed bitset 63 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask63 : Nat := sunMask% [
  "g150/ddb9ddd9bfbffbb99ff9bddfd9b99fd9b99ddfb9ddfffffffff9ddd9f99dffbbbfdfbf9dd9f99dffb",
  "bbffbbfbffdfdddfffbffdfb99ddfb99dg13/9f99dffffffefefeeafbbaaafafabffaaafffffffffbbbbff",
  "ffffefefeeafaafbefeaaaafaffaafaaeaafafaaaffaaafffaaabfbbbbffafabaffabaffffffafaaaaffff",
  "ffafafaaffaaaaffffffcceccc8cb9c888afa9faac8af9a9cf99fb9bccefce88a888aaaafaffffff88ef9a",
  "8caf8a8aaf8cffffffafaaaafdbf9bf8a8f8ffffff9fb99999b99befeeeeeeefeeffa898ffffffcfcfcfcc",
  "9f8fcc8faffa8f8g13/c88f8fc98fafeaafffcfcf8fc8cf8fcc8f8fc88f8fccffefcfff8ffffffff98f8fc",
  "affefffffffcc8f8ffffffffeffffff8f8g157/eebffb889ff9fe8cfbffffff999dfb9ffcf9888cfcaaaff",
  "e8fccf8ccedfdfc8cf8888ff8c8fcffcfecfc999df9ffffff88fff89f9df98f9ef8efeefeaeaffaf88cfcf",
  "fffffcccccf8d9988c89fa9fa88faf889fa9f99bf89f8f8e89888ffffff8fc8888888888c8889889f8fcaf",
  "8888fa8a89999fdf8888fc8f8a89f9999a88889effefeaaafaafaabaaffffffcccfcfaebfaac88fa9ffaf8",
  "aff8fcb99ff9b888f8a888f8affffff8fcf8ac88f889d9f998c8f88ccfffccfaf88999ffbf88f9888ffa8b",
  "fbfbbbaafabefefefaaefaag12/ccedcf8fbb8f88afaffaa98ff8ffcf99b9ffcfa9afccedcfaafbff8fe98",
  "fc8b9af8cb9cf88afcf88f99f9fb9bffffffff8a98faafbbf9ffb9f88a98g14/bbbbfffffffcfcfcc8f99f",
  "88f8fe9ffffffffcdce9ff99b9f88988f8888bfaafa9fc8988f8c888f888f8f8f88cffccc8ff8889f9bdff",
  "f888f8ff8acbfbbbb8fac88efeeeeefafaaffc888ffffffcfcccf8f998b9b8fabfbfc8bfb8fcb9b9fbbfff",
  "fffffdccfafaafb9ff88b8b8a9bcf888b8b8f8f8bf88befaaeb9b99bbfb999b8bfafbbff99bbbbf9bfffff",
  "fabafabff8c8bffffffddceccffffff898fe9fb8fcag12/999dd9ff8cc9ebaefa9fcfc8ffffff8f8ccc89f",
  "fc889fcc88facc8999dd9f98cc889fce89f9ddf899cc8efeeeeabafeaf98dc8g150/cceccc9db9998fafa9",
  "fafaabf8a9ef99bf9faca898ffffffaafafbffffffc8a8f88ca888aaafaa88fac8ffffff99bd99f8afa8f8",
  "f8a8ffffff88af88effeeeaaafaaf9b99dffffffccccfc8c99f8888ffffa88faf889fa99b9fbc8f8ff8888",
  "f8aaaafaffd9f9888af8ddddfdf88ffc8af9ffcffcfcb99ff9f898f8c8f8f89f99f98a88f9efeffeaaaffa",
  "f888f8g156/8c9bf88f8ffdfffffff889fa9999fb88f8f88a88fcffffffbfdff99888f88e88faffffffccf",
  "cfc8faaf99fb9f9fc88fa88f8f89f9df9eaaafaefeefebaaffaf888f8ffffffeccfdf8fdf8fc88fafffaf8",
  "ff88fcfffffff888f8f8a8f8faeafff8fcf8f888fff8c8fafb88f8f88ff8fafafaffffffff88fff8affff9",
  "f9f9f888f8fefefefaaafaffc8f8ffffffffccccffffffffdcfffffcccffccdcffffffffcfecffcdccffee",
  "effffcccffccccffccecfffcfcffcffffffeccffddddffccccffffcefffdddffcfecfffeeeffffffffdddd",
  "fffffffcccccc8c99c9dddffdfa88fafaaffffdfbdb8898da8888cceffefecfcccc8c88c8cc88c88c8fc88",
  "8f8cfcfeccc999dd9f888d889f8e8g12/efeeeebbbffbf888c9ffffffcdcffc8cd9e88b8fa9ff888ef8cbc",
  "f99bb9b888888f88889aaaafecffcce8c8888cc8888ffffff88f8c88fa8a8f99999fa88888af8ac9f999bb",
  "9999defeeeeaaafaff88888ffffffcdfcdffcdddfc8cfb9facc9bf9dfdbffffffccccdd88ccd9ffeeffcfc",
  "cdd88ce999ccc99cccfdd9cfcf9fffd9999ddd9f8cddf8ffcb99fdff9badc99ffffffaeefbbffdf99g13/c",
  "b9f9f8afaffaa98af8a9cafffffff8a988f8f9a8fbbbfbffe989fcedccfcab88f9af88fcf989ffaf8fffb9",
  "9dfca9f8f9f9a8ffbdf9f8a998ffffeefaafaaf8a98g157/ddb9d989afe9ffa8cafabbea9fb9ffc8a8cc9b",
  "f9d9fafafa8fe8cc8aa8c88cbac8c8afc888f8c8cfa8c899b9dbfaa8cff8f9e89fb9d999a8d8efefeeaaaf",
  "eaf8a8c8g150/ccccee8c99ae888faffa888effcdffffffff888c8eeeefeeaaaafecfccce99d99f8c888e8",
  "88f8e88f88eefeeeefbbfbff9888e88f8be9fb99f99999fefeeeeaaafaef888aeffffffcccccc8c9988cde",
  "fedfa888af889ca999bfb888888888b8faaaafaffc889ce888c8f88fa9b9f99fcf8888fafa899999ff8888",
  "888f8af9f9d99888888g24/ccccccce9f88889fa9fa898af989ca9f9f9faaaaef888888aafffa8fc888888",
  "888fc9888888f88a8f8f88fa88a9f9999f9b9998af8a8df9999988f88ffffffbeafaaf88888ffffff"]

/-- Packed bitset 64 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask64 : Nat := sunMask% [
  "g150/ddb99dd9bfbffbb99ff9b9dfd9b99fd9b99ddfb99dfffffffff99dd9f99dffbbbfdfbf9dd9f99dffb",
  "bbffbbfbffdfdddfbfbbfdfb99ddfb99dg13/9f99dffffffefefeeafbbaaafafabffaaafffffffffbbbbff",
  "ffffefefeeafaafbafeaaaafaffaafaaaaafafaaaffaaafffaaabfbbbbffafabaffabaffffffafaaaaffff",
  "ffafafaaffaaaaffffffcceccc8cb98888afa9faa88af8a9cf99b99bccefcc88a888aaaafaffffff88af98",
  "8caf8888af88ffffffafaaaaf9b999f8a8f8ffffff9fb99999b999efeeeeeeefeeffa898ffffffcfcfcfcc",
  "9f8fc88faffa8f8g13/c88f8fc88f8feaafffcfcf8fc88f8fcc8f8fc88f8fccffcfcfff8ffffffff88f8fc",
  "8ffafdfffffc88f8fffffffeeefffff8f8g157/aebffb888ff9fa8cfbffffff999dfb8ffcf9888cf8aaaff",
  "a8fccf8ccccfdfc8cf8888ff888fcffcfecfc999df9ffffff88fff89f9df98f8cf8efeefeaaaffaf88cf8f",
  "fffffcccccf8c9988888fa9fa88faf889fa9f999b88f8f8888888ffffff8fc8888888888c8889888f8f88f",
  "8888fa8889999f9f8888f88f8a89f9999888889effefeaaafaafaaaaaffffffcccfcfaebfaa888fa9ff8f8",
  "aff8fcb99ff9b888f88888f88ffffff8fcf88888f889d9f99888f88ccfffc8faf88999ff9f88f9888ffa8b",
  "fbfbbaaafabefefefaaafaag12/ccedcf8fb98f88afaffaa98ff8ffcf99b9ff8fa98fccedcfaafbff8fe98",
  "f88a98f8ca98f88af8f88f99f9fb99ffffffff8a98faafbbf9ff99f88a98g14/bbbbfffffffcfcfcc8f99f",
  "88f8fa9ffffffffcdce9ff99b8f88888f8888afaafa8fc8888f88888f888f8f8f88cffccc8ff8889f999ff",
  "f888f8ff8a8bfbbbb8f8888efeeeeafafaaff8888ffffffcfcccf8f998b8b8fabfbf88bfb8fcb9b9f9bfff",
  "fffffcccfafaafb8ff88b8b889b8f888b8b8f8b8bf88bafaaab9b999bfb999b8bf8fb9ff99b9b9f9bfffff",
  "fabafabfb888bffffffcdccccffffff898fe9fb8fcag12/999dd9ff8cc9abaefa8fcfc8ffffff8d8cc889f",
  "fc889fcc88facc8999dd9f98cc889fce89f9ddf898cc8efeeeeabafeaf98cc8g150/cceccc9db9998fafa9",
  "fafaabf8a9cf99b99f88a888ffffffaafafbffffff88a8f88ca888aaafaa88f888ffffff99b999f8af88f8",
  "f8a8ffffff88af88effeeeaaafaaf9b999ffffffccccfc8c99f8888ffffa88faf889fa9999fb88f8ff8888",
  "f8aaaafaffd9f98888f8ddddfdf88ff888f8ffcffcfc999ff9f888f888f8f89f99f98888f9efeffeaaaffa",
  "f888f8g156/8c99f88f8ff9fffffff889fa9999fb88f8f88888f8ffffff9fdff98888f88c88f8ffffffccf",
  "cfc8fa8f99f99f9f888f888f8f89f99f9aaaafaefeefeaaaffaf888f8ffffffcccfcf8f9f8f888fafff8f8",
  "ff88fcfffffff888f8f888f8faaafff8fcf8f888fff8c8f8f888f8f88ff8fafafaffffffff88fff88ffff9",
  "f9f9f888f8fefefefaaafaff88f8ffffffffccccffffffffccfeffecccffccdcffffffffcfccffccccffee",
  "effffcccffccccffccccfffcfcffcffffffeccffddddffccccffffcefffdddffcfccfffeeeffffffffdddd",
  "fffffffcccccc8c99c9dddffdfa88fafaaffff9f9db8888c88888c8eefefecfcccc8888c88c88c8888fc88",
  "8f8cfcfeccc9999d9f888d888f8e8g12/efeeeebbbffbf888c9ffffffcccffc8c9988888fa9ff888af889c",
  "f99999b888888f88889aaaafacffccc8888888c8888ffffff88f8888fa888f99999f8888888f8a89f99999",
  "99999efeeeeaaafaff88888ffffffccfcddfcdddd88cfb9facc9bf9dfdbffffffccccdd88cc99efeeffcfc",
  "cdd88cc998ccc99cccfdd88fcf9fffd9999dd99f8cc9f8ffcb99fdff988cc99ffffffaaefbbffdf99g13/c",
  "b9f9f8afaffaa98af8a9cafffffff8a988f8f988fbbbfbffe989fcedccfca988f8af88f8f989ffaf8fffb9",
  "99f8a9f8f8f9a8ffb9f9f8a998ffffeefaafaaf8a98g157/9db9d988afe9ffa8cafaabea9fb9df88a8c899",
  "b9d9fafafa8fe8c888a8c88ca8c888afc888f8c88fa8c899b9d9f8a8cff8f8e89fb9d988a8d8efeeeeaaaf",
  "eaf8a8c8g150/ccccce8c998e888faffa888effcdffffffff88888eeeefeeaaaafecfccce99999f8c888e8",
  "88f8e88f88eefeeeefbbfbff8888e88f8be9f999f99999fefeeeeaaafaef8888effffffcccccc8c9988ccc",
  "fedfa888af889ca9999fb88888888888faaaafaffc8898888888f88f8999f99f8f8888faf8899999ff8888",
  "888f8af9f9999888888g24/cccccc8c9f88888fa9fa888af889ca9f9f9baaaaaf888888aafffa8fc888888",
  "888fc8888888f8888f8f88fa8889f9999f9999988f8a89f9999888f88ffffffaaafaaf88888ffffff"]

/-- Packed bitset 65 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask65 : Nat := sunMask% [
  "g293/eafffag10/bag11/bbg21/bbbffffffbffbffefffaag12/bffbffffffabg24/afffbag17/efffffef",
  "ffffffeg21/efefffeg25/efffeg47/efefffeg18/eg12/ag16/eg33/bffaffag11/bffffffffbffag26/e",
  "g314/bg14/bffffffffbffffffffbfffeg10/aefbffafffffbffbffag20/bffag11/bg14/bffbeg162/aff",
  "faffffffffafbeffag13/bffeefffffeg11/bfbbfbffbg18/bg11/ag10/bbg20/bg44/bbfffbfffffffbff",
  "fffbfffbbbffffbg11/bbg15/bffffffbg10/bbbg36/bffffbfffffffbfffffbfffbbffffbg12/affffbbf",
  "fbfbbbfffbffffffebg16/bffbfffbfbfbfffffffffbg14/abfffbg59/bebfffbbffffbg30/bffffffbg35",
  "/bg154/effffeg15/bafffffefbfffffbffbffffffffbffffbg11/effffffefffaag12/bfffbfffffbbg18",
  "/efffffafffbag37/ag17/effffbag10/bafbg33/bfbg11/bg14/bag171/eg19/bg11/afffeg13/ag35/ef",
  "ffeg25/afffefeg298/eefffeg15/bfeg12/affbfebfffffeffffeffffffbffbfffffbg20/bffffffafffe",
  "g18/efffffbbg160/eg18/efffffbg10/efffffeeg16/bbg10/eg17/bffffffbg28/ag38/bfefefbfbg13/",
  "efbfeg10/ebfeffeeg10/eag23/eg11/bg467/eg13/bfbg19/efffffeg10/eefbffbfffffbffbffbg35/bg",
  "11/eefffffffbg16/affffafffffffffbbffefbebbfffffbffbfefefbffbffffbfffffbfffbbfbffbg18/b",
  "ffffffffeffbeg11/bg174/"]

/-- Packed bitset 66 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask66 : Nat := sunMask% [
  "g294/ag28/bg21/bfbg12/effffag216/eg12/eg16/eg36/eg53/eg598/afffaffffffffeffeffag16/eff",
  "ffffeg11/bfbbg23/bg11/eg10/bbg65/bg41/bg16/bg17/bbg56/bfffbbffffbg24/bbfffbffffffebg16",
  "/bg20/bg79/bfbfffbbffffbg30/bg202/eg15/bafffffefbg17/bg16/eg10/beg12/bfffbg36/eg37/ag2",
  "3/eg10/bag65/eg613/bfeg15/bfeg11/eg234/eg35/efffffeg17/bbg28/bg78/eg19/bfeg10/ebfefffe",
  "g10/eeg23/eg495/bg25/eg10/eefbffbffffffffbg38/bg20/bg31/bfffffffbfffffffffbfefffbg42/b",
  "g199/"]

/-- Packed bitset 67 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask67 : Nat := sunMask% [
  "g293/eafffag23/bbg21/bbbg12/efffaag22/eg48/eg13/eg27/eg25/efffeg47/eg24/eg12/eg16/eg36",
  "/ag368/bg23/bg23/afffffbg11/ag23/eg11/bg17/bg163/efffeg14/eg23/eg50/eg77/bg22/bbg17/bg",
  "16/bg17/bbg60/bfffffbg17/bfffffffbfffbfffffffbg37/bg79/bfbfffbbffffbg30/bg225/efbg17/b",
  "g16/effffffefffbag12/bfffbg31/affffag60/bbg10/bbfbg47/bg14/bbg592/effffeg15/bfeg12/aff",
  "fffbfffffeffffeffffffbg65/bbg160/eg18/eg22/eg17/bbg10/eg53/ag42/eg19/bfeg10/ebfefffeg1",
  "0/eeg23/eg479/eg15/bg36/eefbffbffffffffbffbg35/bg20/bg31/bfffffffbffffffbg11/bffffbfff",
  "ffffffbg24/bg199/"]

/-- Packed bitset 68 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask68 : Nat := sunMask% [
  "g293/effffag11/ag11/bbg21/bbbg16/eag15/bffffffabg28/bag17/efffffefffffffeg23/efffeg25/",
  "efffeg508/bg36/eg10/aeg16/eg23/ag29/beg166/eg11/eg26/eg50/eg100/bg35/bffffffbg11/bg42/",
  "bfffffffbfffffbfffbfffffbg17/bfffbfffbg37/bfbg25/bfffbg59/bfbfffbfffffbg305/ag16/bffff",
  "fbbg28/bag37/ag17/efffffag11/afbg35/bg27/ag171/eg49/eg39/eg25/efffefeg299/efffeg17/eg2",
  "9/eg47/eg25/bg179/efffffbg35/bg103/bfefeg17/efbg12/ebfeffeg11/eag503/eg15/bg25/eg16/bf",
  "ffffbg84/eg10/bffefffbg23/bfffffbg40/beg186/"]

/-- Packed bitset 69 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask69 : Nat := sunMask% [
  "g293/eag14/bg13/bg21/bfbg12/effffag229/eg53/affeg11/bg11/eg625/efffeg11/eg26/eg50/eg10",
  "7/bg28/bg18/bg37/bg18/bfffbfffffbg12/affffbbffbffbbg10/ebg16/bg100/bebfffbbffffbg30/bg",
  "197/effffeg15/bafffffefbg17/bg27/eeg12/bfffbg25/eg10/bg37/ag17/effffbag10/bafbg62/bag1",
  "91/bg11/afffeg13/eg39/eg25/efffefeg299/efffeg17/eg29/eg73/bg160/eg18/eg23/eg16/bbg64/e",
  "g38/bfefefffbg13/efbg12/ebfeffeg11/eeg519/bg25/eg16/bg47/bg12/eg24/ag15/bg25/bg39/bg19",
  "9/"]

/-- Packed bitset 70 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask70 : Nat := sunMask% [
  "g157/bg17/bffbg35/bffffffffbffffffffbg55/efffeeafffaag10/eg11/bbffffffefffeefffffffffb",
  "aaffffffbffbeaafffaafffbeafffbaabffbbfffffabg12/bffbfaffffffafffbag12/effffeaffffaafff",
  "fffefffag11/bfffffffefbfeaefffag12/aeffffaffffeffffffbffbfafffffffffbg11/bfbbffbfbffff",
  "ffeefffeg444/efffefefffafebffag13/bfffbg19/afffafffffffafffffafffafebffefffffefbbfffff",
  "fffag13/bbffffefffffbbffbg158/effefefffafeaffaffffbfffeffeffbg16/eeg16/eefbffffffffeef",
  "ffffffbbg10/bag10/bg44/bg17/bfffbfffffffbfffbg10/bbg10/bbfbfffbfffffffbffbffbffbfffffb",
  "bg10/bbfbg15/bg24/bfbfffbfbfffbfffffbfffffbg17/bg25/bfffffffbfbfbfffffffbfbfffffffffbf",
  "ffbfffbfffffffbfffbg17/effffffabfffbg29/bfbfffabffffaffffffeffffefbfffafbfffabffffabbf",
  "ffffffffag17/eg168/efffffbfffbbefffbg13/bfffbg13/eg23/affffaaffbfbffffffbfffbfffffbbg1",
  "2/bffffafffffeafffbag12/eefffeffffffaag15/bfbfffbffffffaafffeaafffafffbfbg31/bfffffffb",
  "fafffffffffbffbafbffeffffeaafffag445/effeg17/effeffeg14/effeffeg17/effefffffeffeffffff",
  "ffeg11/eg14/effffffffeg19/eeffeeffffeffffffffbfbfeg18/aafbeeeffffeg12/eefbeeafffeeaafb",
  "efffffeeg11/eg24/bbg160/eg11/ebffbg12/bg12/eeg10/eg12/effbbefffffbefffbffffbbg23/bbaff",
  "fbffffffafffbbg23/bfafffffffbaefefffeg13/afbaefbfffbffffabfffffffffbbafbffaafefbebg29/",
  "bfffbfaffffeg174/bfbffebfffbeaffffeabg11/bffbfbfbfffaaffbefffffffaffbeeebffeabffbfffff",
  "feabbfbfffffbeg10/bfbbbfbfbefffeffbfffbg157/effeebfffaebafffffafbaeg19/effeebbg16/befb",
  "aebbffbfbffbfeg27/bg38/efffeeeffffffeffbefefffbbbfffbg12/bbfffbffffabg12/bg10/bffffaaf",
  "bffbfffffaag11/bbafffeg168/"]

/-- Packed bitset 71 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask71 : Nat := sunMask% [
  "g288/effffeafffag23/bbg21/bbbffffffbffbfbefffaeg15/bffffffag25/afffbag17/eg13/eg23/eff",
  "feg29/eg508/bg23/bg23/ag17/ag23/ag26/bffbg163/efffag38/eg19/bg18/bg11/ag10/bg66/bg22/b",
  "bg17/bg16/bg17/bbg60/bfffffbg17/bg35/bfffffffffbfbfffffffffbg15/bfffbg59/bfbfffbbffffb",
  "g29/bbg10/bg192/bfffbg19/bg17/eg23/effffeg12/bfffbfffffbbg24/afffbag41/bfbfffbg12/bbff",
  "fbg47/bfffffffffbg14/bffffbg588/effffeg15/bfeg18/aafffeeffffeg15/bfffffffeg23/eg24/bbg",
  "160/eg41/eeg10/eg17/eg92/bfefeg17/afbfefbffffffffabg10/bbfbffaeg503/effffbg10/bg48/bff",
  "bffbg34/bg61/bbg17/bffffbffffabg28/bbg10/bag186/"]

/-- Packed bitset 72 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask72 : Nat := sunMask% [
  "g214/bg17/bg89/bbg23/affffffbfffebafffaeg22/abg17/effffffafffbag17/eg37/efffffeg27/eg5",
  "11/bg16/bfffbg31/afffffafffafefffefffffffbfffffffffag25/bbffbg158/eg11/affeg11/eg19/ee",
  "g16/effbffffffffeg20/beg10/bg44/bg17/bfffbfffffffbfffbg10/bg14/bfffbg13/bffbg17/bbg17/",
  "bg26/bfffbfffffbfffffbg23/bg35/bfffffffffbfbfffffffffbg15/bfffbg17/effffffbbfffbg31/bf",
  "ffbbffffaffffffeffffffbfffeffffffbffffabg197/eg15/bg13/bfffbg13/eg23/affffebffbfffffff",
  "fbfffbfffffbbg23/eafffbag24/bg16/bfffffbffffffbfffffbffffbg47/bfffffffffbg14/bffffbg47",
  "2/eg17/eg29/eg47/eg19/eeffeeg36/bbffffeffffeg12/efffefffffeeafffeffffffeg11/eg24/bg161",
  "/eg41/eeg10/eg15/bfefffffbfffffffffbg76/bfffefffeg13/afbaffbfffbfffffbfffffffffbbbfbff",
  "bg42/effffeg179/eg11/eeg24/eg11/efffefffffeeg11/eg10/eg23/eg164/efffeffffffbafffffffbg",
  "44/bffbefbbfffffffbg29/bg320/"]

/-- Packed bitset 73 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask73 : Nat := sunMask% [
  "g214/bg260/efbg53/bg27/eg461/bg44/eg17/ag14/bffffffffeg26/bffbg158/eg11/bffeffffbg27/e",
  "g19/bg17/bg11/beg77/bg11/bg10/bbg11/bfffffbg16/bg18/bg44/bfffbfbfffbfffffbg23/bg35/bfb",
  "fffffffbfbg25/bfffbg25/bfffbg31/bfffbfffffbg29/bfbg212/bg17/bg42/eg16/bfffffbbg23/efff",
  "fbag13/efffefffffffbg15/bfffffbfffffffafffffafffafffbfbg31/bg33/efefffag607/bg23/bffff",
  "fffffeg16/eeg17/eg11/eg199/bg15/bg59/bg23/bg17/bg33/bbffeg17/efbaffffffbffffabg10/bafb",
  "ffbg36/bg10/eg464/ag35/bg20/aefbg358/"]

/-- Packed bitset 74 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask74 : Nat := sunMask% [
  "g293/effffaag22/bbg21/bbbfffffffffbfbffffaeg11/afffbbfffffabg28/bag17/efffffeg31/efbfe",
  "g29/eg11/efffffffffbg27/efffeg454/bg47/ag17/ag23/ag26/bffbg167/eg38/eg50/eg77/bg22/bbg",
  "10/bffffffbg16/bffffffbg11/bg42/bfffffffbfffbfffffbg23/bg35/bfffffffffbfbg25/bfffbg61/",
  "bfffbfffffbg29/bg208/bbg65/eg16/bfffffbbg23/effffbag55/afffffag49/bg27/ag645/eg15/bg19",
  "/eg11/eg352/bffeg17/efffffbfffbffffabg10/bbfbffaeg503/eg41/eg22/bg83/eeg10/bffefffbfff",
  "ffbg17/bffffbbg29/ag10/beg186/"]

/-- Packed bitset 75 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask75 : Nat := sunMask% [
  "g172/dffffbg10/bbfdg21/bbfffffdg10/bg22/bfbg176/efffffcf9g11/dg11/bfffffffffdfbfffffbg",
  "35/afffdfffffff9g15/dfdfffffefffeg449/cdfffffffbbfffffffbfffbfe9ffbffdg10/d9ff8fffffff",
  "fdf88ffffffffdffff9df8fffffffffbffdfb9fffff9fafffffffffdfddfcdfedfffffffabfbg14/cg18/b",
  "f9fff9fcfffffdfffffffff9g11/df9fffffffffdfbffddf8fffffffffbffff99fffff9fbg17/efffffeff",
  "affbg14/effffffffeg10/ddg10/dg15/eg19/defffffcg10/dg11/deg11/dg36/cfffdfeg16/cg15/bbfe",
  "fffffefff99dfffffffffaafffff9cfffffffffbffffbbdfffbfbfffffffffbfbffffeffffffeg21/dffff",
  "ff98bfffffffbffbbffdfcbg14/dffffffafbfffddfffffffffdcg17/afbfbfbbfffd9bbg10/bbg13/bfff",
  "bg13/ddeg16/9fdbg25/bbffbffdfdbffffffffdceffdffcfffffffffbef9f99dffff9cedffffffffbffff",
  "ddcedffffeg172/bbbg20/bg18/bg25/eg14/bfbfffbfbag23/effbfbag13/dddfdfdfdg16/dffffff9fff",
  "ffffff9dffdfbffffffd9g10/ddfff9dffdg20/d9g10/dfffffddfdfffffffbg167/cfffeg14/dg20/dfff",
  "fffffdffdffffffffdcfeg26/dcfeg13/eg11/efffeg307/cfbcffffffffb9dfffebg24/efeg14/d9eeg15",
  "/cfdffddddffbafeg26/bg16/ddg17/dfdfffdfdg14/ddffdg20/ddg17/dfdfdddddfffdfdg13/dddg27/d",
  "fffffdffdg17/dbg17/9g10/ddg13/dffddg11/9f9ffddg17/9g13/efffbg31/bbf9ffebffbg13/dfffdfb",
  "bffbffffag11/bbf9ff8dg14/bf9dg14/bff9feffffffffefffffbbg163/dfdg11/ddg24/dfffffffffddd",
  "g16/ddg11/dfdfddffffdg12/ddfdfdfdg171/dffffffbg40/bg17/caeg28/ag11/dg10/eeeffffbg301/"]

/-- Packed bitset 76 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask76 : Nat := sunMask% [
  "g439/eg37/bfffffbg47/bg27/eg458/bbg17/bg17/bg10/abg16/eg23/ag197/eg38/eg50/eg48/efffff",
  "eg16/eg18/efffffefffbg19/eg15/bffffffbg11/bg11/eg30/bfffffffbfffbfffffbg21/bfbg35/bfff",
  "ffffffbfbg11/bg13/bfffbg61/bfffbfffffbg29/bg208/bbg39/bg42/bfffffbbg23/effffbag55/bfff",
  "ffbg49/bg27/bg171/eg115/efffeg307/eg45/eg47/eg215/bg59/bg23/bg17/bg31/bffbffeg23/bfffb",
  "ffffag11/bbfbffeg17/bg18/bg532/bg361/"]

/-- Packed bitset 77 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask77 : Nat := sunMask% [
  "g214/bg41/bg184/bg35/bg53/bg27/eg449/effffffffbg18/bg28/eg17/ag14/bffffffffeg14/eg11/a",
  "ffbg158/effffffffeg38/eg99/eg47/efffbg11/bafffffbeg15/bg18/bg40/bfffffffffbfffbfffffbg",
  "21/bfbg37/bg21/bg13/bg39/bg25/bfffbfffffbg31/bg205/bbg40/bg42/bfffffbg24/effffbeg55/bf",
  "ffffbfffffffbg41/bg27/bg599/effeg14/eg44/eeg29/eg215/bg83/bg13/eg35/bfffffeg27/bffffag",
  "11/bbfbg20/bg18/bg10/eg461/bg40/bg18/aeg28/bg23/eeffffbg301/"]

/-- Packed bitset 78 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask78 : Nat := sunMask% [
  "g177/bg10/bbg23/bbg16/bg22/bfbg176/eg89/dfffffffdg15/dfdfffffffffeg449/cffffffffbg15/9",
  "ffbg14/9g11/dfeg15/dfag15/9fffffffefffffffffdffdfcdffdfffffffeg17/cg20/bfffdfeg15/dg25",
  "/bffddfag15/dfffffdfbg26/ag26/eg10/dg11/dg35/dg17/dg11/dg97/efff9g11/bfffffffcg15/bg59",
  "/baffffffffbffbbffdffbg14/dffffffbfbfffdg11/dg17/bfffffbg18/bbg13/bg17/dg18/9ffbg29/bf",
  "fdg12/dg29/defffffffffbffffdddfdffffeg288/efffffeg13/dfdg29/9fffffffffbdg11/dg16/9dffd",
  "g20/dg11/dfffffddfdfffffffbg167/eg63/eg43/eg11/efffeg307/eg12/dffffebg44/eg20/dffdffbf",
  "feg26/bg16/dg18/dfffffdg17/dg24/dg17/dg11/dfdg71/bg47/dg35/9g13/eg35/bffbffeg27/bffffa",
  "g11/bbf9g20/bdg17/9feg14/bg448/dg47/bg18/aeg28/bg24/eg306/"]

/-- Packed bitset 79 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask79 : Nat := sunMask% [
  "g439/eg119/eg746/eg65/eg72/eg39/bfffffffefffbg11/bbg22/bffffffbg62/bffbbfffffbg63/bg19",
  "/bg13/bg108/bfffffffeg196/bbbg20/bg59/bfbfffffbag23/effbfbeg55/bg55/bg27/bg171/eg59/eg",
  "55/efffeg307/efbg61/eg27/bfeg26/bg188/bg83/bg13/eg35/bffbffeg32/ag11/bbfbffeg17/bg18/b",
  "g532/bg361/"]

/-- Packed bitset 80 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask80 : Nat := sunMask% [
  "g437/efefffefffffffefffffffbg19/efffbg25/eg21/bg25/efefffeg31/ag29/ebg13/efffbfbffabfe",
  "g23/ag26/effffffbg595/eg11/eg26/eg23/effeg23/eg48/efffffeg16/eg16/bfaffbffafffbffffffa",
  "fffbg20/bffbbffffffafffffffffbfbbg10/eg12/eg16/bbfffffffbffabfbffebfffffbg15/bfbfffbbf",
  "ffffbg24/bfffbfffffbbbg25/bffabfffffbg50/bffffbbffbg38/bg34/bffffffbffbg155/effffbbfff",
  "ffffffbbbffbbffffbg18/bg22/bffeg14/bfbfffffbag23/effffbag19/eg17/ag17/bfffffag13/bg35/",
  "bg27/afffffefbg163/eg19/bbg14/eg20/bg23/bffffffffeffffffffbg16/efffefebg19/eg11/affbff",
  "eg14/bg14/ag17/eg35/bg14/bffbg158/efffefeg15/eg29/efffffffffbg35/bfeg23/efbfffffeg21/b",
  "ffffffffbg23/bffbfbg18/bg23/bffffffffbg61/afffbfbfffbg59/bg23/bg23/bg25/abbbefabbfbg15",
  "/bg11/bafffffefffffbffbbfeag14/bfbg15/bffbg21/bg461/bg25/eg16/bfffffbg28/bg45/efffefef",
  "faag10/bg12/bg17/bffffbg30/bffffbg18/bg174/"]

/-- Packed bitset 81 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask81 : Nat := sunMask% [
  "g595/ag29/eg20/bffaffeg23/eg629/eg11/eg26/eg50/eg107/ag28/bffffffeg11/bg11/eg29/bfffff",
  "fffbffbffbfffbfffffbg15/bfbfffbffffffbg28/bg33/bffbbg61/bfffbg239/eg15/bbg28/bg42/bg30",
  "/eg25/eg17/ag23/ag13/bg63/ag171/eg35/eg53/eg25/efffeg301/efffefeg15/eg29/eg47/eg25/bg1",
  "79/ag145/bfffeg19/bg11/befffffeg11/ebg519/bg25/eg16/bfffffbg80/effeeg10/bg30/bg40/bg19",
  "3/"]

/-- Packed bitset 82 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask82 : Nat := sunMask% [
  "g437/efefffeg35/efffbg25/eg21/bg27/efffeg742/eg38/eg50/eg48/efffffeg35/efffffefffbffff",
  "ffag28/bffffffbg11/bg11/eg30/bfffffffbfffbfbfffbfffffbg15/bfbfffbg31/bfffbfffffbfbg25/",
  "bfffbg61/bfffbg285/bg25/eg16/bfffffbbg23/effffbag19/eg17/ag17/bfffffag13/bg35/bg27/ag1",
  "71/eg115/efffeg307/eg45/eg47/eg25/bg185/bg137/bffbffafffbg28/afffffefffffbffbffeeg16/b",
  "g528/eg22/bg80/effeeg10/bg12/bg17/bffffbg30/bffffbg193/"]

/-- Packed bitset 83 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask83 : Nat := sunMask% [
  "g1306/eg65/eg23/eg48/efffffeg33/bfbfffffefffbffffffag24/bfffbffffffag23/eg29/bbfffffff",
  "bffbbfbfffbfffffbg57/bg33/bfffbg104/bg200/eg26/bg59/bfbfffffbeg23/eg43/bg17/bg55/bg27/",
  "bg171/eg115/efffeg307/eg45/efffffffffbg35/bfeg23/eg187/bfffbg59/bg23/bg55/eg32/eg17/eg",
  "569/bg361/"]

/-- Packed bitset 84 in the quad geo8r07neg y certificate. -/
noncomputable def certificateQuadGeo8R07NegYMask84 : Nat := sunMask% [
  "g1306/eg38/eg26/eg23/eg88/bg18/ag35/eg23/eg29/bffffffffbffbbfbfffbfffffbg15/bfbg73/bg6",
  "5/bfffbg73/bg165/eg45/bg42/bffffffeg23/effffbg38/bg17/bfffffbg77/bg171/eg35/eg79/efffe",
  "g22/eg11/bfffffeg29/ag17/eg53/bg158/efffefeg45/eg47/eg23/efbg63/bfbg113/bfffbfbfffbg59",
  "/bg79/eg32/efffffeg11/eg546/eg16/bfffffbg74/efffefeffeeg10/bg30/bffffbg229/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R07NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R07NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R07NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R07NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R07NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R07NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R07NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R07NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R07NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R07NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R07NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R07NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R07NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R07NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R07NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo8R07NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo8R07NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo8R07NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo8R07NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo8R07NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo8R07NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo8R07NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo8R07NegYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo8R07NegYMask23
private noncomputable def m23 : Nat := certificateQuadGeo8R07NegYMask24
private noncomputable def m24 : Nat := certificateQuadGeo8R07NegYMask25
private noncomputable def m25 : Nat := (sunMask% ["g4320/"])
private noncomputable def m26 : Nat := certificateQuadGeo8R07NegYMask26
private noncomputable def m27 : Nat := certificateQuadGeo8R07NegYMask27
private noncomputable def m28 : Nat := certificateQuadGeo8R07NegYMask28
private noncomputable def m29 : Nat := (sunMask% ["g4320/"])
private noncomputable def m30 : Nat := (sunMask% ["g4320/"])
private noncomputable def m31 : Nat := certificateQuadGeo8R07NegYMask29
private noncomputable def m32 : Nat := certificateQuadGeo8R07NegYMask30
private noncomputable def m33 : Nat := certificateQuadGeo8R07NegYMask31
private noncomputable def m34 : Nat := certificateQuadGeo8R07NegYMask32
private noncomputable def m35 : Nat := certificateQuadGeo8R07NegYMask33
private noncomputable def m36 : Nat := certificateQuadGeo8R07NegYMask34
private noncomputable def m37 : Nat := certificateQuadGeo8R07NegYMask35
private noncomputable def m38 : Nat := certificateQuadGeo8R07NegYMask36
private noncomputable def m39 : Nat := certificateQuadGeo8R07NegYMask37
private noncomputable def m40 : Nat := certificateQuadGeo8R07NegYMask38
private noncomputable def m41 : Nat := certificateQuadGeo8R07NegYMask39
private noncomputable def m42 : Nat := certificateQuadGeo8R07NegYMask40
private noncomputable def m43 : Nat := certificateQuadGeo8R07NegYMask41
private noncomputable def m43c0 : Nat := certificateQuadGeo8R07NegYMask42
private noncomputable def m44 : Nat := certificateQuadGeo8R07NegYMask43
private noncomputable def m45 : Nat := certificateQuadGeo8R07NegYMask44
private noncomputable def m46 : Nat := certificateQuadGeo8R07NegYMask45
private noncomputable def m47 : Nat := certificateQuadGeo8R07NegYMask46
private noncomputable def m48 : Nat := certificateQuadGeo8R07NegYMask47
private noncomputable def m49 : Nat := certificateQuadGeo8R07NegYMask48
private noncomputable def m50 : Nat := certificateQuadGeo8R07NegYMask49
private noncomputable def m51 : Nat := certificateQuadGeo8R07NegYMask50
private noncomputable def m52 : Nat := certificateQuadGeo8R07NegYMask51
private noncomputable def m53 : Nat := certificateQuadGeo8R07NegYMask52
private noncomputable def m54 : Nat := certificateQuadGeo8R07NegYMask53
private noncomputable def m55 : Nat := certificateQuadGeo8R07NegYMask54
private noncomputable def m56 : Nat := certificateQuadGeo8R07NegYMask55
private noncomputable def m57 : Nat := certificateQuadGeo8R07NegYMask56
private noncomputable def m58 : Nat := certificateQuadGeo8R07NegYMask57
private noncomputable def m59 : Nat := certificateQuadGeo8R07NegYMask58
private noncomputable def m60 : Nat := certificateQuadGeo8R07NegYMask59
private noncomputable def m61 : Nat := certificateQuadGeo8R07NegYMask60
private noncomputable def m62 : Nat := certificateQuadGeo8R07NegYMask61
private noncomputable def m63 : Nat := certificateQuadGeo8R07NegYMask62
private noncomputable def m64 : Nat := certificateQuadGeo8R07NegYMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo8R07NegYMask64
private noncomputable def m65 : Nat := certificateQuadGeo8R07NegYMask65
private noncomputable def m66 : Nat := certificateQuadGeo8R07NegYMask66
private noncomputable def m67 : Nat := certificateQuadGeo8R07NegYMask67
private noncomputable def m68 : Nat := certificateQuadGeo8R07NegYMask68
private noncomputable def m69 : Nat := certificateQuadGeo8R07NegYMask69
private noncomputable def m70 : Nat := certificateQuadGeo8R07NegYMask70
private noncomputable def m71 : Nat := certificateQuadGeo8R07NegYMask71
private noncomputable def m72 : Nat := certificateQuadGeo8R07NegYMask72
private noncomputable def m73 : Nat := certificateQuadGeo8R07NegYMask73
private noncomputable def m74 : Nat := certificateQuadGeo8R07NegYMask74
private noncomputable def m75 : Nat := certificateQuadGeo8R07NegYMask75
private noncomputable def m76 : Nat := certificateQuadGeo8R07NegYMask76
private noncomputable def m77 : Nat := certificateQuadGeo8R07NegYMask77
private noncomputable def m78 : Nat := certificateQuadGeo8R07NegYMask78
private noncomputable def m79 : Nat := certificateQuadGeo8R07NegYMask79
private noncomputable def m80 : Nat := certificateQuadGeo8R07NegYMask80
private noncomputable def m81 : Nat := certificateQuadGeo8R07NegYMask81
private noncomputable def m82 : Nat := certificateQuadGeo8R07NegYMask82
private noncomputable def m83 : Nat := certificateQuadGeo8R07NegYMask83
private noncomputable def m84 : Nat := certificateQuadGeo8R07NegYMask84

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [12, 9981, 66865, 157734, 43564, 127251, 42616, 69675, 69689, 94046, 103071, 27261, 37648,
    78912, 280291, 69328, 68991, 112080, 344, 10184, 268016, 45773, 100699, 26907, 115402, 279,
    68239, 63964, 125121, 103104, 43790, 315976, 129713, 107840, 447, 26735, 48231, 42521, 34944,
    272006, 226454, 53419, 64489, 53425, 139303, 128541, 286011, 69950, 387, 94448, 161323, 94257,
    139343, 79264, 35814, 195229, 287964, 125195, 331044, 222025, 338041, 338060, 312144, 375985,
    125569, 596, 161407, 266444, 186579, 63991, 79925, 277857, 95308, 79203, 136290, 266498,
    255588, 312847, 128564, 199210, 129791, 289977, 357210, 147152, 259369, 42663, 53716, 79440,
    322461, 128557, 45346, 115805, 150404, 94767, 229047, 64716, 163068, 269964, 166784, 64692,
    199646, 210765, 272178, 79919, 369014, 108359, 35030, 95617, 11704, 12306, 150946, 321880,
    279581, 28337, 161416, 12251, 11167, 70826, 28242, 63711, 39563, 1541, 72781, 101087, 112544,
    189539, 268100, 151013, 79952, 104623, 11130, 3698, 35943, 1120, 176005, 49989, 28433, 115790,
    38111, 1610, 101062, 44094, 44753, 208766, 158143, 267666, 42877, 260853, 150796, 123210,
    281641, 127414, 158157, 189605, 340049, 200228, 151160, 95808, 129531, 140109, 12050, 407613,
    29339, 104774, 96165, 255542, 28752, 269989, 3871, 169639, 280403, 400379, 109699, 322708,
    291541, 338086, 127557, 109727, 128830, 128728, 160812, 1758, 127022, 250175, 293216, 147283,
    12659, 112930, 136961, 348734, 170131, 45448, 130396, 2543, 242003, 300311, 320602, 80758,
    12383, 301872, 29492, 211755, 80810, 163100, 177343, 68617, 167061, 96400, 206496, 52837,
    127785, 82208, 50528, 5350, 170097, 357754, 220407, 200047, 293205, 147343, 209011, 272716,
    195295, 140093, 335550, 340040, 200085, 339876, 259702, 180485, 81166, 12813, 42907, 178831,
    52959, 82140, 82148, 290139, 55678, 267022, 239801, 101414, 82989, 64184, 338230, 4036, 3022,
    117479, 108997, 127856, 378845, 226895, 142344, 181371, 205952, 259401, 72520, 72543, 343870,
    290201, 142379, 72576, 16968, 335626, 73844, 3282, 82675, 63430, 102197, 17134, 159480,
    321420, 235680, 170523, 68758, 105761, 143585, 30334, 65682, 124997, 144430, 97095, 112616,
    170715, 111363, 14766, 2561, 373828, 101153, 56272, 159073, 241231, 115012, 292369, 322575,
    164144, 294517, 189351, 248263, 218229, 170237, 153131, 273017, 273386, 236786, 45509, 229682,
    165859, 127281, 115066, 82519, 268649, 82537, 152308, 239856, 72352, 228267, 170786, 137174,
    152338, 167441, 360493, 258466, 73395, 270171, 279379, 116939, 143961, 128933, 162222, 374605,
    4289, 113188, 130847, 65485, 130873, 194193, 310251, 212548, 36513, 247133, 270943, 161610,
    50962, 181482, 170911, 132062, 132071, 200470, 65584, 229577, 181034, 158793, 50193, 36604,
    186025, 167217, 51051, 288361, 132161, 370685, 282583, 144192, 304555, 132293, 85063, 268453,
    83798, 98181, 189931, 343875, 190271, 218131, 361641, 273543, 83867, 212634, 346076, 403227,
    85241, 98250, 253997, 180034, 255985, 171246, 55446, 200628, 16040, 117261, 137619, 167619,
    194318, 141020, 50321, 338191, 284920, 17635, 74063, 220440, 131506, 143725, 62045, 50349,
    5645, 123503, 189940, 74114, 327081, 127689, 124811, 112887, 38192, 13664, 211786, 229126,
    193702, 194117, 31210, 261611, 82560, 107396, 189788, 118024, 137201, 337638, 48550, 153228,
    176133, 55766, 111647, 348680, 4141, 273091, 50791, 268367, 222981, 72464, 166035, 244048,
    181448, 55850, 4355, 236870, 267866, 4424, 152522, 73815, 144075, 338261, 151781]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [84895, 44910, 85728, 170461, 255834, 338175, 31546, 85018, 152716, 82728, 194302, 240496,
    46610, 117844, 240774, 185882, 317629, 153508, 46652, 142435, 299595, 206127, 132684, 363951,
    63472, 113540, 84187, 17733, 223076, 338208, 181202, 74082, 206179, 5246, 153591, 315067,
    74180, 112874, 170612, 305056, 290284, 196695, 287020, 212834, 181825, 282765, 348802, 305148,
    352047, 137786, 36868, 282772, 391558, 273956, 141139, 144828, 259779, 118299, 393696, 213004,
    118348, 428749, 198870, 56644, 327515, 322903, 98669, 287503, 237345, 431934, 118550, 248299,
    431912, 352243, 362623, 145089, 393560, 145144, 270446, 271000, 369067, 396605, 320492, 69279,
    293116, 319638, 295572, 310950, 305386, 344405, 313330, 365717, 251149, 267269, 251158,
    133364, 425719, 423137, 201959, 397730, 191094, 19270, 432069, 387617, 196260, 395079, 413104,
    57081, 269018, 6423, 182333, 87044, 38604, 418084, 372678, 6499, 171835, 253060, 344552,
    218925, 381348, 6528, 182400, 202165, 195540, 263047, 271707, 309549, 344645, 372693, 374467,
    320502, 182481, 87214, 351727, 401115, 274502, 318026, 376333, 344722, 133680, 394398, 330450,
    224083, 208588, 325139, 126550, 32405, 393894, 305844, 383773, 98841, 350521, 133864, 419976,
    133882, 274650, 402824, 274668, 57611, 194631, 355217, 227134, 138917, 138152, 111464, 247413,
    146171, 422587, 395944, 191382, 230824, 210058, 191495, 150024, 146277, 318052, 51264, 188115,
    426012, 374761, 283294, 338310, 341622, 350571, 338342, 291061, 191558, 182910, 87852, 320909,
    330478, 281105, 428804, 162493, 338378, 191572, 398844, 164842, 405537, 303397, 397938,
    191632, 74966, 338544, 322256, 338565, 275132, 245387, 47420, 316385, 338598, 195957, 58254,
    275168, 189212, 338682, 256873, 75643, 321517, 338703, 365954, 321523, 417720, 231366, 338723,
    405980, 154426, 287710, 58406, 426184, 88779, 270313, 338741, 245534, 423622, 21761, 192123,
    393164, 252114, 281189, 427851, 338805, 347057, 245590, 338831, 124175, 348368, 338842,
    338853, 281715, 401411, 47515, 231601, 154680, 172971, 397032, 203135, 409016, 219295, 275578,
    89204, 350587, 215213, 339125, 120411, 314021, 311376, 349365, 400520, 339171, 129040, 186243,
    332914, 155461, 330238, 168868, 420110, 314129, 238316, 177171, 173874, 23276, 287619, 402903,
    289360, 343728, 192719, 422683, 420429, 342228, 238452, 194987, 155751, 215710, 37243, 416683,
    314219, 297297, 9182, 339269, 395613, 360107, 234461, 174193, 318670, 291980, 426223, 203757,
    430223, 335059, 339285, 379827, 398384, 403554, 9453, 373167, 281894, 339321, 339340, 68106,
    349681, 411255, 399202, 324406, 370247, 174376, 365214, 339468, 207768, 60412, 280208, 381169,
    156320, 216103, 60480, 339481, 339497, 339504, 339573, 165506, 69298, 195189, 339594, 314374,
    347757, 246427, 174629, 329105, 351354, 399321, 424236, 47822, 376913, 69589]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [69612, 26593, 52540, 34393, 38765, 166773, 48450, 34414, 26642, 157771, 157750, 97, 66910,
    269859, 34366, 108717, 124482, 35177, 27243, 94067, 242103, 34786, 10361, 27013, 66348, 34528,
    10077, 127370, 340525, 100776, 199410, 27228, 27315, 142051, 241177, 108276, 53442, 79143,
    94416, 52777, 100891, 199366, 26812, 46081, 35433, 129703, 282304, 260824, 199533, 249494,
    236333, 43803, 94252, 66383, 260745, 142109, 281599, 331592, 217510, 79604, 45981, 64151,
    293466, 129758, 112155, 107798, 64031, 243521, 49407, 94168, 138731, 95100, 10961, 11923,
    38944, 280384, 330904, 11856, 361419, 157968, 103249, 260758, 49442, 100901, 70815, 101100,
    266668, 54013, 928, 50056, 94387, 49359, 142826, 35845, 150706, 242850, 290976, 45282, 68527,
    80423, 125787, 199768, 227854, 151055, 161369, 40669, 235725, 82254, 80538, 150801, 129973,
    39855, 49906, 44062, 147223, 70875, 111855, 158104, 163887, 11052, 96140, 115764, 49935,
    43745, 193876, 11412, 151037, 150758, 63315, 150624, 28581, 193922, 256040, 170121, 200850,
    180470, 286205, 198177, 50428, 222834, 82948, 113057, 279305, 108928, 81389, 130563, 83061,
    212192, 178269, 304413, 137123, 319377, 130777, 102292, 272083, 104736, 70683, 44025, 12200,
    70696, 49900, 64871, 80571, 115885, 70498, 199749, 115940, 2288, 39622, 49585, 220458, 180392,
    44117, 200774, 200807, 331684, 130306, 254893, 223122, 253903, 130133, 375283, 195677, 111893,
    81892, 111412, 12873, 255385, 291637, 28841, 54136, 50041, 81306, 198512, 14002, 44841,
    280938, 166281, 71887, 97673, 105380, 40201, 341094, 117595, 278083, 124713, 339676, 151701,
    312739, 222906, 15151, 130751, 140716, 143350, 5380, 354428, 279638, 293277, 152479, 273142,
    201259, 41075, 243181, 282130, 361661, 290234, 290038, 208543, 271593, 140957, 282257, 41253,
    226963, 380301, 206795, 30368, 291712, 85388, 126369, 139192, 229103, 3596, 16249, 143699,
    362196, 270847, 30651, 5200, 223516, 86079, 389458, 327486, 344304, 118425, 5740, 352213,
    251032, 254050, 182476, 292655, 223894, 344841, 255440, 234248, 373998, 274720, 367555,
    374782, 167734, 414173, 340458, 167995, 312099, 401549, 215598, 411594, 415192, 345623,
    371768, 339386, 91177, 290574, 187968, 319868, 216238, 365053, 180144, 44538, 9883]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -4, 3) (1, 0, 1) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat :=
  [160684, 27074, 93953, 108336, 52696, 107003, 375, 10013, 112227, 10335, 94089, 10849, 104062,
    10409, 79157, 79373, 1823, 268048, 34747, 208656, 125548, 117441, 193418, 37744, 35860, 61724,
    94737, 45996, 409986, 71143, 240426, 255723, 181662, 170048, 131532, 43742, 96115, 136414,
    39392, 158942, 130279, 354384, 147299, 136556, 140661, 247172, 143247, 179507, 107154, 49184,
    132409, 46681, 244189, 102342, 72764, 290259, 348884, 87237, 303356, 224283, 203582]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (7, -8, 7) (1, 0, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [26659, 63135, 108336, 52696, 27074, 78938, 107003, 195235, 94089, 79157, 208656, 111312, 79373,
    103162, 115529, 115458, 268048, 11234, 716, 49580, 260870, 177864, 69928, 48152, 43742, 35860,
    34863, 158942, 39069, 49144, 409986, 131590, 208642, 1360, 124580, 136414, 80461, 94737,
    317528, 147299, 136556, 40636, 97465, 294292, 200221, 147643, 168938, 163440, 281674, 143247,
    181668, 170048, 176146, 107154, 268418, 132409, 262220, 212119, 144506, 74200, 432057, 348884,
    404070, 398830, 311904, 385779, 192848, 381422, 68141]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (7, -8, 5) (1, 0, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [48103, 48815, 63135, 27074, 38822, 93953, 111312, 79157, 112227, 175719, 26879, 115458, 177864,
    69930, 39392, 61724, 61775, 39025, 49144, 136556, 163139, 107883, 34863, 124580, 136414,
    112335, 158917, 158942, 29388, 147299, 97465, 45494, 112716, 107154, 280510, 268418, 132409,
    132593, 432057, 404070, 133133, 89950, 379609, 23105, 381422, 373287]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (5, -8, 5) (1, 0, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [48103, 160684, 93953, 26924, 375, 10013, 112227, 107003, 79373, 44654, 93933, 34747, 115458,
    1822, 107883, 175719, 35860, 158034, 39392, 61724, 27953, 348774, 29388, 240426, 117441,
    181662, 131532, 124580, 112539, 112335, 130279, 45494, 179507, 43214, 280510, 132409, 46681,
    102342, 200764, 72764, 290259, 423963, 348884, 133133, 303356, 102500, 224283, 376781, 156606]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (5, -8, 7) (1, 0, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [48103, 48131, 38765, 166773, 34414, 63135, 26642, 66910, 108717, 27050, 27074, 34786, 94416,
    195235, 35177, 10067, 64681, 69797, 303684, 241177, 108278, 79157, 160767, 100731, 178913,
    79132, 205464, 94168, 330325, 236394, 79143, 27636, 26812, 100891, 69928, 66383, 260745,
    46081, 11023, 45927, 107883, 63146, 112155, 178763, 94507, 11282, 109420, 177864, 49442,
    45224, 94089, 504, 26964, 199410, 64151, 12200, 80538, 11568, 70696, 70376, 49144, 46044,
    208642, 38884, 48152, 35835, 310433, 104453, 303759, 49580, 34863, 279589, 147223, 210944,
    150624, 39069, 70583, 1360, 69442, 45286, 70498, 136608, 95541, 101253, 254893, 378829,
    210973, 136556, 54202, 1905, 142051, 64668, 53980, 2272, 64871, 129973, 70875, 95372, 96140,
    39622, 158416, 288088, 303905, 46303, 180586, 44841, 279305, 38944, 272091, 158223, 95356,
    168454, 49906, 43745, 11412, 95522, 158942, 180392, 223122, 229316, 143009, 147299, 170121,
    148765, 81080, 288158, 304372, 211743, 117954, 97465, 198512, 35350, 235725, 261202, 16423,
    142326, 190023, 304413, 101977, 126123, 107459, 384840, 17947, 152479, 273142, 201259, 243181,
    405265, 290038, 132593, 252966, 126387, 159536, 362196, 270833, 153046, 178401, 108110, 52863,
    63271, 1522, 79619, 112335, 28267, 11513, 49585, 268136, 337176, 180799, 239602, 198651,
    127052, 97410, 62244, 288176, 112462, 280938, 268542, 14928, 310882, 104956, 83061, 116477,
    17849, 168938, 117508, 217851, 406664, 378856, 163191, 281674, 83356, 56306, 407617, 249772,
    319377, 223362, 97883, 282680, 176146, 112482, 279638, 117717, 250365, 65177, 255764, 41064,
    346753, 30007, 273452, 43228, 50185, 151729, 197657, 117818, 130964, 3270, 209641, 201325,
    73912, 73935, 278029, 170978, 40353, 4771, 248647, 140866, 167574, 151967, 344259, 143547,
    403208, 179606, 98154, 152795, 17240, 131205, 201378, 131228, 290232, 102292, 236948, 380301,
    252928, 206795, 291712, 72666, 273629, 322846, 116591, 158359, 235515, 340069, 84278, 74200,
    278263, 244363, 368333, 273786, 113651, 432057, 419217, 171443, 409822, 344304, 118425, 56728,
    341391, 145131, 145180, 110450, 110470, 415074, 323038, 417767, 401067, 213408, 234118,
    402026, 242975, 6231, 182261, 41484, 362667, 222080, 6412, 315271, 344502, 107609, 432756,
    319700, 171873, 145730, 182476, 358001, 47310, 393839, 389877, 292655, 142517, 118742, 230760,
    255440, 410139, 432244, 313479, 57741, 408862, 230847, 335105, 214069, 251562, 172160, 108159,
    341946, 275961, 89950, 339946, 363285, 324283, 23105, 385779, 389665, 165295, 195777, 289399,
    215598, 411592, 415192, 375035, 381422, 91177, 342437, 68141, 373249, 365053, 24546, 259553,
    9883]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -4, 1) (1, 0, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat :=
  [26593, 26659, 157771, 284598, 269857, 27243, 242103, 63977, 34528, 111312, 340525, 270565,
    53442, 107126, 27228, 94067, 236333, 10245, 129758, 103162, 199533, 282304, 95100, 292412,
    157968, 66348, 37568, 42957, 208656, 268048, 169475, 35845, 242850, 158003, 260870, 28225,
    70815, 266645, 64031, 193922, 256040, 130133, 375283, 104649, 195677, 50056, 200221, 142826,
    104736, 49900, 80571, 12146, 39855, 140318, 44058, 68509, 63292, 115764, 115940, 68527,
    272163, 227854, 28581, 151055, 1854, 220458, 331684, 130306, 302507, 189677, 40669, 229386,
    290866, 131590, 95940, 96687, 163440, 278083, 102029, 170048, 130777, 179507, 4235, 149222,
    151809, 68746, 250522, 105119, 30368, 228400, 126369, 139192, 105839, 329665, 404058, 348884,
    352213, 270650, 191218, 394507, 395743, 329849, 91503, 310409, 216238]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (7, -8, 3) (1, 0, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [69612, 26659, 9963, 269857, 63977, 10299, 220096, 111312, 100679, 94067, 129758, 95100, 249566,
    103162, 45156, 49233, 107836, 27883, 158275, 80571, 12146, 11975, 44058, 28225, 169475, 35847,
    268234, 242860, 260870, 268048, 272519, 112351, 130422, 211852, 177394, 56334, 40256, 5028,
    138872, 44025, 158003, 49900, 140318, 68509, 1191, 272163, 304151, 229386, 200221, 290866,
    180828, 117556, 280105, 170048, 179507, 4162, 72481, 56367, 5442, 288310, 54646, 280505,
    151809, 96043, 282271, 38543, 129372, 105839, 262412, 200743, 181225, 326509, 181842, 362304,
    270236, 302699, 253013, 251110, 262805, 19821, 20015, 213827, 337246, 395743, 191431, 221769,
    238131, 343237, 400857, 395426, 225573, 91503, 310409, 77399]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (7, -8, 1) (1, 0, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [69612, 26659, 9963, 38822, 34528, 97, 10299, 241, 157880, 111312, 220096, 53442, 100679,
    129758, 94067, 107836, 39025, 142109, 217629, 330151, 49233, 282304, 45156, 27883, 28080,
    11975, 158275, 1704, 313154, 169475, 44025, 242860, 70535, 115940, 61724, 227854, 81631,
    272519, 29352, 2430, 101277, 212155, 211852, 5028, 68796, 200743, 181225, 138872, 97305,
    158003, 49900, 290976, 139352, 80390, 161328, 1191, 28581, 130098, 304151, 256040, 104649,
    180828, 338146, 374439, 273107, 288310, 54648, 151808, 282271, 131304, 129372, 348156, 164428,
    208815, 138889, 181842, 302699, 418717, 251110, 19821, 312356, 133842, 375657, 133895, 337246,
    332238, 238131, 264854, 310409]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [69612, 26593, 48815, 269859, 157750, 9963, 242103, 97, 27243, 34528, 124482, 38822, 340525,
    111312, 27228, 53442, 236333, 39025, 199533, 94067, 107836, 129758, 259575, 220096, 241,
    49233, 142109, 282304, 95100, 260758, 28080, 61724, 177394, 27013, 107798, 35845, 242850,
    115940, 1704, 104649, 195677, 50056, 200743, 70683, 80571, 290976, 39855, 260870, 44058,
    70815, 115764, 227854, 28581, 61775, 64031, 200774, 193922, 29352, 256040, 375283, 82948,
    228279, 5380, 72495, 149222, 151808, 282257, 131304, 30368, 144506, 208815, 181225, 48693,
    404058, 270236, 198391, 144902, 133133, 5740, 352213, 344841, 332238, 264854]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [48103, 69612, 9963, 166773, 34414, 48815, 93953, 63135, 26642, 157750, 93933, 97, 38822,
    108717, 27228, 64685, 10067, 139844, 34528, 111312, 94416, 241, 49233, 175719, 220096, 94067,
    100731, 53442, 107836, 69930, 39025, 49268, 10299, 94168, 236386, 115458, 70376, 107883,
    49442, 282304, 129758, 107798, 70815, 123185, 49144, 138725, 61654, 504, 303759, 330325,
    44025, 70696, 45286, 52870, 79557, 142051, 112155, 12216, 199366, 70683, 52863, 28080, 168454,
    1522, 158117, 38127, 61775, 103665, 242850, 124580, 310433, 70535, 49935, 1704, 150624, 12080,
    101253, 193922, 170121, 81080, 101277, 97465, 400887, 2250, 71871, 177394, 97305, 69442,
    95377, 109994, 193872, 193458, 1191, 53747, 112335, 28688, 12165, 29388, 148721, 378829,
    104649, 116665, 136556, 304372, 211743, 209148, 14891, 311129, 152259, 273138, 30141, 367380,
    290038, 132593, 5028, 43311, 200743, 208815, 340108, 70875, 80365, 169224, 49970, 331684,
    130098, 254893, 256040, 40669, 268161, 169261, 62244, 112462, 340892, 112716, 116477, 357157,
    117508, 176092, 127447, 406664, 143849, 143247, 196619, 228279, 163461, 198600, 17947, 105478,
    223362, 152424, 97883, 153243, 112482, 372240, 200407, 137336, 237139, 54648, 31389, 126021,
    389182, 151808, 250495, 201315, 200512, 290234, 252919, 179413, 131304, 84032, 132646, 63648,
    14680, 68780, 111620, 315133, 35798, 346821, 30626, 128964, 147591, 84278, 181842, 423088,
    430152, 230108, 196721, 432057, 32090, 262565, 404070, 344304, 352180, 133133, 404940, 107598,
    145180, 110450, 6028, 213343, 428351, 274237, 352296, 415074, 149905, 344841, 422283, 312356,
    230760, 133895, 207221, 408862, 332238, 253119, 251562, 377725, 365156, 367851, 215429,
    297245, 314118, 165278, 340281, 399899, 422360, 51714, 423353, 155785, 418008, 281484, 340313,
    400284, 264854, 343839, 297590, 388695, 259532, 348334, 340346, 329094, 373249, 102884,
    340378, 9883, 307848]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26593, 38765, 269859, 27074, 27050, 34366, 34786, 195235, 35177, 242103, 340525, 79157, 108278,
    112227, 64151, 49723, 177864, 46081, 249494, 66383, 260745, 199410, 293466, 26964, 26812,
    38884, 142109, 61724, 260758, 45224, 35845, 290976, 129973, 147223, 43745, 28581, 111571,
    50056, 362196, 293790, 79132, 38944, 80538, 158223, 49906, 70498, 112539, 96140, 115764,
    199768, 158917, 158942, 39622, 227854, 49585, 64031, 188271, 200774, 39670, 229316, 272552,
    147299, 200850, 117954, 46303, 235725, 378856, 407617, 5380, 176146, 72495, 149222, 43214,
    273452, 201259, 50185, 380301, 206795, 270847, 153046, 350483, 48693, 270236, 274720, 428199,
    89950, 363285, 389665, 91177, 340790, 365053]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -8, 3) (1, 0, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [38765, 27074, 27050, 195235, 69797, 108278, 100679, 79157, 136224, 157880, 160767, 64151,
    177864, 260745, 39094, 27636, 80539, 26964, 66383, 139352, 208642, 26812, 38884, 26979,
    199410, 70498, 81631, 43580, 158223, 129973, 61724, 95522, 39622, 28581, 49585, 109445,
    193513, 193605, 180828, 101977, 138872, 46044, 12139, 147223, 96140, 43745, 205838, 158942,
    95541, 143009, 147299, 117954, 46303, 44841, 235725, 268542, 223330, 256091, 168938, 282457,
    407617, 176146, 152479, 30007, 273452, 50185, 158773, 380301, 170564, 159536, 68796, 143668,
    270847, 153046, 278263, 138889, 310536, 341391, 220906, 19821, 313479, 57741, 87603, 335105,
    363285, 389665, 165295, 192733, 77177, 365053, 259553]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -8, 1) (1, 0, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [26593, 61563, 27074, 26694, 195235, 340515, 100679, 128488, 136224, 39094, 293869, 112227,
    34661, 142039, 26739, 27636, 80539, 28298, 45298, 43580, 157880, 160767, 45812, 39300, 312821,
    222301, 402510, 139352, 303860, 312113, 26979, 61724, 112298, 299023, 188271, 193513, 54092,
    111570, 193605, 118168, 347870, 158223, 12302, 80571, 43693, 140016, 205838, 80603, 28545,
    158917, 158942, 39622, 40557, 100933, 80942, 354395, 46736, 81389, 223340, 140374, 256091,
    82557, 84568, 407617, 140716, 176146, 241286, 101462, 294577, 243880, 149222, 273442, 50185,
    294836, 244123, 273587, 159536, 68796, 143668, 270847, 153046, 138889, 32049, 132992, 312270,
    57515, 313479, 87603, 312003, 165295, 347544, 307530, 399954, 276787]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -8, 1) (1, 0, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [26593, 38765, 34366, 26694, 10225, 242103, 340525, 260745, 199410, 64151, 112227, 136224,
    39094, 80538, 49723, 28298, 142039, 247837, 43580, 34661, 26739, 962, 303860, 66383, 157880,
    45812, 249494, 125652, 11599, 293466, 46081, 80603, 299023, 125491, 1563, 129973, 112298,
    199768, 28581, 188271, 193513, 13487, 111571, 36134, 159132, 292895, 312968, 347870, 27013,
    38944, 35845, 80571, 112539, 96140, 61724, 158917, 39622, 200774, 80942, 46736, 200850, 28783,
    46303, 211832, 201041, 81389, 117432, 272786, 223340, 140374, 137082, 186401, 82557, 140716,
    5380, 338146, 96912, 102180, 372542, 241286, 294577, 243880, 149222, 159536, 68796, 51231,
    118168, 337908, 138889, 190654, 310513, 423963, 32049, 87603, 312003, 376771, 400855, 307141,
    8956, 395465]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -8, 3) (1, 0, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [48103, 69612, 26593, 38765, 160684, 48450, 166773, 34414, 93953, 26642, 269859, 66910, 157750,
    34366, 242103, 93933, 97, 10017, 26924, 34528, 10077, 175719, 27013, 260745, 112227, 27228,
    199410, 53442, 64151, 79240, 46081, 39025, 107883, 340525, 10361, 44586, 66383, 115458,
    249494, 293466, 49723, 11599, 49268, 104325, 125652, 150643, 26964, 27315, 303759, 293790,
    138731, 290976, 228036, 199366, 38944, 107798, 61724, 49144, 504, 125491, 70815, 70498,
    113057, 108928, 142826, 35845, 242850, 129973, 45282, 49906, 1822, 199768, 280384, 227854,
    64031, 256040, 375283, 2250, 159132, 177394, 100901, 80538, 150706, 150801, 1563, 112539,
    11052, 11490, 49935, 80419, 112335, 125787, 151037, 150758, 158917, 1704, 28581, 188271,
    193922, 348774, 111571, 170121, 200850, 81080, 101277, 40669, 104785, 45494, 82169, 44221,
    140374, 127447, 188462, 190051, 290038, 237198, 132593, 51231, 362196, 208815, 102342, 104736,
    70683, 44025, 12216, 69442, 80571, 124580, 199749, 79619, 96140, 63315, 39622, 49654, 180392,
    149032, 44117, 200774, 200807, 331684, 223122, 272552, 29388, 46736, 294161, 28783, 222744,
    36134, 136648, 2546, 138774, 211832, 14891, 292895, 130563, 284824, 168581, 212192, 137082,
    152259, 186401, 124713, 140716, 5380, 354428, 97883, 372542, 43214, 273142, 260278, 126021,
    151808, 181062, 117100, 361661, 290234, 102292, 282257, 131304, 132646, 226963, 252928,
    392920, 291712, 126369, 16216, 5122, 181225, 50398, 337908, 223516, 208314, 432057, 331730,
    423963, 270236, 398646, 404070, 118425, 244533, 5740, 41468, 254050, 141265, 426422, 344841,
    102500, 253118, 263461, 309673, 352500, 224283, 251562, 186218, 167995, 99550, 389665, 400855,
    340281, 8956, 155785, 155861, 281484, 345623, 400738, 91177, 290574, 264852, 343839, 187968,
    297590, 259532, 340768, 340790, 204333, 395465, 373287]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [26694, 157771, 10013, 34393, 34747, 34786, 48831, 48124, 180161, 10245, 35177, 11923, 66348,
    108276, 299023, 142051, 115455, 331592, 35860, 123224, 124933, 129703, 79356, 49442, 108801,
    68527, 27953, 44654, 361419, 39066, 384893, 113098, 262064, 208656, 136322, 12200, 299326,
    115885, 115764, 198159, 48916, 150624, 127393, 932, 220458, 208860, 195677, 252812, 205737,
    279305, 166281, 105380, 254951, 181662, 143350, 130777, 179507, 280510, 15893, 206795, 30651,
    144585, 36921, 352213, 171688, 89905, 240598, 376781, 156606]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -8, 7) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [48815, 157771, 34393, 9963, 27074, 124482, 34786, 63135, 111312, 107836, 38822, 35177, 49233,
    11923, 69930, 108278, 49442, 299023, 142109, 243521, 361419, 66348, 142051, 43745, 136556,
    211634, 279305, 113098, 112155, 115885, 115764, 11412, 53747, 150624, 928, 97465, 50056,
    209148, 82948, 235725, 82254, 357157, 378856, 82557, 378434, 201259, 294622, 380301, 206795,
    30368, 200743, 128964, 5200, 48693, 344304, 133133, 352213, 208575, 234248, 274720, 397926,
    309726, 215598, 319868]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -8, 5) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [26694, 48815, 9963, 34747, 63135, 48124, 10344, 180161, 49233, 28298, 49442, 220096, 69930,
    299023, 303860, 247837, 103073, 142051, 26739, 108801, 123224, 268055, 193513, 320586, 112298,
    39066, 932, 54770, 208964, 128964, 35169, 49580, 28080, 198159, 80603, 1191, 70722, 48916,
    150624, 127393, 101253, 208860, 252812, 320457, 205737, 209150, 48349, 166273, 244319, 112772,
    179507, 294577, 147749, 15893, 132621, 63648, 159536, 171688, 422283, 32538, 376781, 241107,
    307141, 284170, 373249]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -8, 5) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [26694, 34393, 9963, 260654, 48831, 48124, 180161, 38879, 35177, 142109, 298996, 66348, 208123,
    115455, 331592, 299023, 27831, 248844, 35860, 123224, 80306, 268055, 193513, 94184, 108801,
    111855, 27953, 39066, 932, 143053, 384893, 103648, 299326, 115868, 320586, 115764, 198159,
    142800, 48916, 127393, 208860, 54770, 270865, 252812, 101282, 205737, 279305, 48349, 117432,
    166281, 113098, 254951, 244319, 341129, 143350, 130777, 179507, 294579, 147749, 15893, 132621,
    273263, 200683, 74249, 247236, 44918, 295366, 56688, 171688, 303358, 422283, 146178, 67732,
    32538, 129288, 89905, 376781, 241107, 307141, 60235, 284170]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -8, 7) (1, 0, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [48103, 69612, 45156, 108717, 94416, 69675, 233538, 10067, 103047, 104079, 94046, 103069,
    195235, 26924, 280291, 100679, 128486, 108740, 220096, 49233, 63964, 26964, 100731, 129742,
    94257, 61676, 94326, 128541, 160767, 126938, 10299, 26979, 34418, 38884, 69928, 195229, 45953,
    402510, 136316, 39104, 280313, 115606, 330325, 79281, 27391, 248851, 39300, 112155, 272287,
    48178, 596, 235134, 259241, 104312, 199613, 369470, 129767, 340869, 260974, 27761, 11629,
    199646, 115842, 108789, 101110, 330151, 49144, 139326, 11380, 11394, 39434, 48483, 49490,
    217629, 302157, 211530, 69378, 268216, 158942, 80539, 109994, 107044, 205670, 268226, 158003,
    70942, 11167, 95356, 158117, 28545, 79952, 94550, 38090, 97305, 139352, 45286, 279589, 63271,
    28688, 12165, 158416, 272083, 142826, 129973, 11975, 70826, 95617, 95372, 169216, 38127,
    267666, 53980, 63313, 49940, 12116, 69442, 205838, 43745, 193872, 151013, 158275, 1191, 28433,
    242860, 44738, 80637, 52863, 43693, 3698, 95489, 205850, 149115, 197465, 201024, 115008,
    30935, 261227, 5346, 180828, 206512, 61908, 140616, 46098, 211916, 36394, 277875, 105291,
    200807, 304118, 337168, 223123, 180799, 304151, 81681, 288088, 378829, 170119, 117954, 301872,
    66439, 193605, 82148, 160899, 72963, 127785, 14017, 209513, 62277, 235725, 151220, 338230,
    188432, 340892, 221397, 14149, 28987, 38346, 169767, 303179, 341087, 270813, 209581, 124963,
    348619, 160938, 140282, 13391, 161957, 35387, 331684, 148721, 14728, 147299, 81080, 54202,
    288158, 320602, 148770, 280403, 294434, 341061, 68673, 62244, 290866, 159133, 101392, 210984,
    130007, 67195, 17807, 123682, 211890, 221199, 226851, 125824, 304091, 209219, 40775, 181316,
    304413, 170263, 14445, 170786, 189788, 107431, 82577, 240579, 127608, 48546, 248277, 236817,
    143947, 249772, 319377, 152424, 282680, 112482, 340663, 273408, 48565, 30007, 43197, 107517,
    4424, 273138, 130939, 50185, 310510, 117818, 3237, 132062, 130964, 84895, 371576, 131205,
    29128, 96043, 15918, 416297, 140973, 132531, 132593, 199941, 117223, 17491, 139164, 5028,
    252966, 262243, 338187, 143668, 158873, 17668, 363970, 38065, 84219, 335691, 149097, 138872,
    72742, 321272, 124552, 130112, 228322, 236491, 3974, 209108, 299433, 359978, 169743, 243765,
    350472, 381192, 270101, 273002, 212180, 294525, 83061, 168581, 223330, 17849, 280803, 217851,
    117556, 282535, 143849, 83197, 239864, 72352, 163461, 233752, 152352, 239710, 131823, 83356,
    316146, 56306, 170047, 407617, 222916, 270171, 279379, 127339, 97904, 255911, 4220, 101462,
    376094, 113223, 273442, 36513, 407633, 144062, 137336, 290201, 161610, 112818, 15437, 31389,
    67269, 84855, 389182, 66589, 137435, 170917, 280505, 15846, 325751, 368904, 233948, 262198,
    153477, 378136, 282271, 294954, 170546, 171246, 242913, 211030, 304635, 227860, 208295,
    206127, 126369, 294987, 272970, 282592, 38515, 74028, 149372, 159536, 41303, 235515, 348156,
    340069, 131466, 35798, 131506, 63499, 364112, 147591, 45435, 112462, 13223, 131613, 36417,
    108997, 287898, 317830, 50626, 177064, 340965, 170237, 341094, 320693, 327278, 15080, 140703,
    131738, 110139, 116489, 105465, 341001, 131869, 116914, 166039, 4289, 16858, 105010, 65513,
    31302, 30051, 125916, 147499, 268200, 158773, 171184, 341145, 73935, 259419, 83905, 403227,
    14633, 55392, 211152, 200615, 61990, 325259, 370688, 51189, 5071, 170605, 55553, 278263,
    228135, 150143, 379874, 423067, 423076, 327377, 98448, 341161, 362249, 282765, 181842, 430152,
    432771, 352045, 432057, 406701]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [98514, 431940, 188617, 341261, 327486, 337726, 118326, 288481, 213077, 341301, 344304, 18590,
    407841, 352180, 258542, 335762, 341343, 253820, 337441, 191016, 86415, 341365, 341391, 341412,
    223846, 248299, 274168, 145089, 182135, 341445, 293084, 372162, 352263, 407677, 69271, 341472,
    365646, 427343, 220906, 240805, 407028, 274237, 206903, 230469, 251151, 417767, 86693, 201930,
    295602, 341551, 145730, 422126, 254060, 309587, 182476, 398739, 19821, 389877, 47317, 251322,
    394573, 393864, 150205, 57378, 218973, 224083, 20046, 87399, 288853, 336024, 325139, 213837,
    202484, 312356, 321181, 57515, 142517, 146054, 367529, 227916, 32368, 87445, 228490, 57559,
    271086, 213908, 311759, 67720, 182643, 418738, 355217, 375515, 432244, 313479, 44414, 57741,
    146224, 253119, 372745, 255158, 283266, 120319, 155128, 350587, 402577, 215122, 215138,
    297030, 275961, 89780, 286388, 352964, 215242, 306921, 367851, 173536, 194888, 414381, 339205,
    311397, 342000, 382186, 336376, 186271, 347382, 382205, 297245, 276035, 238248, 411896,
    184166, 389665, 165295, 342121, 339970, 245980, 8749, 59619, 358696, 165317, 342176, 289359,
    192719, 281839, 432788, 422338, 276236, 197336, 289456, 76907, 285881, 342272, 269279, 343623,
    342300, 418008, 395426, 33500, 342358, 184619, 187716, 215944, 184628, 176574, 324406, 232309,
    342412, 121256, 227486, 281929, 340854, 342419, 307492, 384737, 179818, 385807, 121337, 33704,
    346426, 342437, 174401, 342453, 384145, 210460, 225504, 174460, 297652, 378542, 287941,
    425448, 339508, 339581, 174583, 397291, 204268, 276778, 276787, 9754, 384194, 373249, 365053,
    174665, 77285, 184962, 363393, 77418, 310078, 9883, 156649, 259345, 254235, 279679, 389334,
    249319, 234639, 45071, 342533, 403034, 299815, 128411, 377464, 401740, 426729, 409303, 216498,
    185166, 174853, 174869, 297972, 228838, 77825, 342617, 329898, 378350, 342678, 77927, 240646,
    342714, 385444, 431630, 329211, 249365, 403777, 280059, 342746, 47909, 282026, 371252, 92261,
    51999, 403808, 279712, 407399, 308052, 321904, 363558, 47949, 301380, 324653, 138284, 432801,
    92412, 318971, 257994, 374399, 373300, 168216, 382839, 285893, 260533, 373737, 138319, 326296,
    397704, 157038, 382496, 25511, 279762, 285367, 308263, 399467, 216879, 342953, 278948, 252598,
    138574, 242705, 226096, 404792, 265980, 135601, 122482, 93210, 93230, 308635, 432821, 139795,
    61251, 26075, 122657, 337066, 343061, 227677, 334212, 124305, 125110, 319262, 210614, 252684,
    343098, 298685, 93565, 343132, 386045, 61423, 337088, 383020, 400126, 233419, 314814, 48086,
    53365, 329561, 240373, 136100, 148630, 388958, 377281, 185726, 266273, 253582, 430086, 411204,
    421910, 277802]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [12, 26659, 166773, 112226, 42616, 69689, 43600, 27074, 63135, 27050, 53425, 241177, 46044,
    27261, 103104, 69797, 100796, 94059, 37648, 78912, 150265, 107094, 247736, 94448, 63146,
    315976, 129713, 107840, 38796, 504, 94168, 272006, 108278, 139303, 268016, 104265, 287964,
    249566, 103162, 11023, 208642, 303772, 26812, 236394, 169475, 26794, 49442, 129873, 282298,
    128564, 129791, 1021, 193331, 79157, 69936, 163746, 48152, 199410, 27883, 272393, 210765,
    369014, 163068, 42521, 49269, 303759, 28528, 104453, 177864, 39069, 12200, 80390, 269964,
    63221, 45224, 52889, 123533, 291475, 139343, 70696, 52870, 49934, 53918, 357210, 80482, 64668,
    11130, 34863, 210944, 268100, 104623, 74278, 180586, 97465, 70583, 115786, 1541, 49580, 11704,
    79802, 268136, 139956, 115637, 36071, 29339, 195378, 112930, 136556, 1905, 196589, 212155,
    217789, 35030, 49900, 35943, 70875, 261052, 70498, 79619, 136608, 303700, 70625, 260853,
    147424, 12258, 105277, 2430, 239602, 148736, 148765, 269989, 97401, 45448, 2543, 242003,
    46303, 335550, 206466, 12429, 211852, 270903, 2887, 338086, 67177, 95816, 261202, 50528, 4036,
    200261, 258467, 116939, 226940, 226681, 4162, 250452, 396679, 288310, 291605, 405265, 65682,
    290232, 346076, 17385, 15969, 16040, 206819, 113496, 72666, 31887, 116591, 158359, 164428,
    143725, 181225, 178401, 150946, 38111, 168454, 128728, 1522, 70535, 123210, 49642, 168479,
    11513, 42877, 95541, 150624, 272519, 96165, 223108, 254893, 198651, 293205, 293216, 96215,
    54815, 303905, 130396, 211539, 113056, 82130, 35350, 408601, 360453, 44841, 82208, 268528,
    14928, 142326, 116477, 228234, 40201, 116859, 168617, 406664, 101977, 378845, 181371, 97789,
    386715, 143289, 170017, 137225, 131896, 56334, 3080, 273099, 74431, 181376, 176146, 50791,
    162222, 223431, 244048, 409851, 194193, 5442, 310251, 50962, 17018, 15513, 200512, 240496,
    259722, 343875, 229995, 143585, 294641, 273543, 228294, 102292, 293695, 144401, 181585,
    320728, 291712, 56206, 16083, 137619, 73949, 38543, 141020, 17635, 270833, 153046, 74579,
    244363, 290284, 368333, 273786, 362304, 409822, 365570, 141139, 5666, 428749, 256117, 327532,
    126500, 393560, 253013, 413025, 395694, 145244, 421624, 110470, 413060, 258604, 274311,
    407040, 262911, 402026, 423137, 414923, 182481, 87214, 349049, 393839, 274502, 292655, 202297,
    87258, 32302, 20015, 327697, 251370, 126550, 245044, 230760, 57611, 138152, 191346, 247413,
    146171, 207221, 172031, 210058, 335105, 414417, 120753, 347446, 283991, 90448, 276079, 314129,
    165278, 409583, 173874, 386877, 195777, 422683, 192733, 339247, 184339, 411592, 215710,
    290543, 349681, 23867, 399202, 345638, 339418, 276575, 184712, 425320, 264854, 229212, 114697,
    99925, 225573, 430581, 24546]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [49215, 43564, 34414, 277865, 94507, 226454, 161323, 10316, 161407, 115402, 299138, 313154,
    151160, 66383, 44025, 96142, 322708, 13045, 35835, 12251, 39844, 49906, 28337, 28225, 28184,
    44787, 103648, 40256, 262372, 152479, 113188, 151809, 236948, 132505, 273629, 63472, 194318,
    147880, 262412, 108110, 353036, 330238, 343237, 400857, 37243, 184605, 186634, 33654, 370249,
    264876, 340619, 339594, 370348]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [9938]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [49215, 47, 10206, 69633, 26635, 45171, 136224, 241, 53442, 123058, 107836, 43721, 97, 49289,
    157903, 161407, 158062, 101822, 66476, 103284, 28080, 193501, 28225, 193458, 169689, 13045,
    162056, 84385, 304765, 68796, 208815, 152121, 384859, 236249, 339594]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [49215, 47, 10206, 9963, 34528, 34414, 136224, 241, 53442, 107836, 43564, 97, 161407, 115402,
    157903, 66383, 49289, 96142, 322708, 82974, 12251, 28080, 28337, 1704, 313154, 152479, 113188,
    151809, 273629, 63472, 194318, 68796, 113540, 208815, 353036, 399899, 60480, 339594, 310409]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [49215, 12, 47, 26659, 69633, 34367, 27074, 27050, 26640, 26635, 78799, 241177, 37648, 69653,
    150265, 136224, 45171, 107111, 100671, 100796, 241, 94059, 169475, 27883, 272393, 26794,
    157903, 282357, 39569, 235446, 163068, 158062, 43580, 123058, 63146, 43721, 129713, 49289,
    139303, 63221, 12200, 45224, 28528, 66476, 28225, 52870, 206227, 123533, 13045, 2220, 101822,
    261202, 4036, 200261, 80482, 12283, 129960, 115786, 104540, 52807, 35930, 43916, 35943, 42643,
    150973, 52889, 300562, 11704, 70545, 80390, 66996, 104604, 206466, 2049, 108927, 169639,
    108844, 35350, 151206, 162056, 268312, 96487, 16423, 201683, 170017, 137225, 152389, 128896,
    56334, 116939, 223431, 250452, 170360, 212060, 65210, 374439, 115097, 200407, 346753, 288310,
    200438, 171174, 149968, 113496, 31887, 116591, 14694, 147880, 158359, 143725, 208815, 153046,
    181225, 178405, 152121, 187964, 314129, 165278, 409583, 173874, 432845, 417996, 8987, 203520,
    236249, 114697, 430581, 370348, 24546]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat := [9938]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [9938]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [199532, 778, 97, 69791, 94695, 312813, 877, 27306, 291473, 222298, 150296, 157864, 61577,
    150730, 163388, 292895, 223606, 69871, 61757, 37881, 38111, 12005, 147423, 400379, 261345,
    97571, 29664, 176949, 82208, 139454, 50175, 206009, 126246, 347870, 168685, 108110, 386877,
    184343]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [10206, 166773, 69689, 778, 199532, 11922, 312813, 39069, 107836, 107840, 97, 69791, 27306,
    94695, 291475, 157866, 269964, 163388, 69871, 261345, 211852, 29664, 176949, 126246, 347862,
    168685, 90448, 76706, 386877]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [53382, 285609, 100618, 26659, 69633, 97, 78799, 43580, 127251, 26635, 43854, 124, 27244,
    136215, 129713, 44573, 27050, 107094, 103112, 100796, 136224, 94059, 38847, 142037, 26794,
    241, 45171, 37627, 123102, 53442, 49269, 61577, 100748, 107836, 157864, 49289, 260753, 45805,
    11023, 160692, 79454, 107798, 10687, 45296, 104172, 39079, 42521, 111312, 94695, 157903,
    199532, 28028, 43721, 259178, 369106, 315695, 365060, 147186, 45837, 210755, 291473, 334906,
    42635, 128593, 52737, 280761, 344016, 63221, 210722, 11635, 139885, 150823, 176845, 282356,
    100933, 235446, 158371, 877, 158062, 48854, 28044, 12283, 35934, 80390, 37776, 66476, 293944,
    68488, 129960, 254485, 115940, 95004, 61757, 28059, 70696, 45224, 43906, 128705, 28225,
    108801, 196126, 123185, 147423, 52870, 49642, 28674, 80373, 44752, 158143, 11513, 95566,
    79802, 12139, 293912, 37881, 193501, 129951, 150973, 36001, 103537, 272519, 223108, 84339,
    116079, 46736, 170700, 249519, 196511, 308942, 163388, 200261, 248005, 201224, 113237, 111585,
    115786, 35943, 261016, 103513, 28080, 1613, 71093, 95141, 11704, 268100, 1822, 158271, 193458,
    104604, 49989, 80942, 180403, 267855, 12641, 250174, 116665, 81731, 149145, 208893, 206466,
    404018, 400379, 108846, 166245, 177041, 29664, 2220, 127795, 292895, 82208, 50528, 201160,
    136475, 254527, 201188, 123623, 291578, 404893, 72116, 258508, 81615, 284824, 235492, 195398,
    142327, 228234, 299528, 101977, 83225, 130751, 343681, 83313, 346058, 288205, 200407, 273115,
    54624, 43214, 273130, 252790, 31361, 132037, 16988, 200438, 17018, 41151, 17432, 149968,
    164428, 138857, 178405, 74114, 247223, 30692, 101202, 38111, 28371, 11497, 70545, 168465,
    284671, 40557, 1330, 220407, 260208, 189632, 239602, 124952, 148765, 116133, 261345, 197473,
    35350, 167081, 44841, 162056, 176949, 101822, 84385, 261202, 14056, 16423, 151469, 201683,
    301816, 54918, 247751, 13172, 221368, 304034, 167343, 142233, 153090, 46417, 143091, 39790,
    12510, 14263, 72128, 269684, 180647, 74345, 14331, 96661, 226614, 40199, 357157, 193702,
    365493, 218231, 73290, 160961, 143206, 178129, 159205, 95610, 159217, 233742, 181657, 50703,
    83200, 189771, 244319, 312737, 170804, 181664, 152342, 228378, 278147, 131825, 304765, 73388,
    211965, 84598, 236661, 338135, 84650, 74431, 181376, 223401, 96904, 226940, 65139, 5413,
    300500, 175936, 346753, 286261, 30078, 304825, 73813, 322022, 170911, 105650, 194220, 113447,
    123788, 229995, 85169, 346282, 364961, 123799, 55352, 310285, 144316, 228294, 102288, 17418,
    166439, 132552, 205760, 144401, 181585, 140520, 294353, 84051, 319360, 206819, 261454, 254666,
    141004, 209387, 56206, 16083, 113496, 56221, 38543, 85867, 30452, 363951, 31887, 72708,
    311692, 50321, 147880, 68796, 17662, 208815, 74082, 347870, 16363, 168685, 152121, 112903,
    66637, 117348, 84329, 408436, 194381, 287912, 321460, 362453, 102426, 287689, 5666, 375378,
    428310, 113796, 329953, 362496, 343519, 65811, 428330, 118537, 69095, 369418, 86518, 56860,
    253013, 370747, 413025, 417736, 413060, 255080, 87214, 401119, 292655, 333867, 202327, 263229,
    355650, 32397, 187964, 347442, 257385, 155561, 165278, 386877, 417996, 343269, 121037, 231999,
    47661, 184343, 111051, 432855, 178669, 411255, 49049, 66040, 204089, 24019, 370247, 398514,
    264854, 361155, 276666, 99880, 77145, 77189, 429497, 365230, 324507, 307898, 228831, 232694,
    134499, 260503, 156994, 185217, 238887, 363743, 411800, 239469, 240365, 37481, 175639, 371886,
    43520, 330165]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [49215, 12, 47, 27074, 10206, 241177, 37648, 69653, 166773, 504, 107840, 26640, 69797, 123058,
    206227, 1522, 123533, 2049, 211539, 408601, 311129, 137225, 139454, 142379, 316184, 105207,
    158359, 181225, 314129, 339594]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [49215, 47, 34367, 10111, 69653, 26640, 241176, 34661, 63058, 37648, 129703, 10769, 222298,
    63164, 270373, 79157, 150643, 196038, 38769, 123058, 27306, 69871, 205479, 158223, 357150,
    64668, 100900, 365505, 18141, 104540, 39844, 206227, 163887, 123533, 2049, 211539, 97571,
    311129, 167284, 223606, 4076, 81546, 12590, 29900, 278056, 273017, 124730, 128896, 139454,
    206009, 206026, 31433, 124776, 85854, 73949, 62517, 14694, 117925, 30575, 362207, 77161,
    399344, 265558, 141610, 162994]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [267828, 47, 298898, 26640, 9987, 63058, 34661, 80, 166773, 10111, 196415, 93933, 298923, 48830,
    268020, 38769, 139934, 285628, 69809, 242096, 69707, 10206, 111560, 249562, 94132, 129676,
    504, 129703, 282304, 26687, 103370, 210951, 11907, 206009, 117792, 114843, 272395, 27934,
    100900, 52807, 101062, 288035, 49606, 158111, 63711, 158291, 357213, 330339, 29416, 270865,
    223606, 71889, 4076, 317615, 217687, 29900, 278056, 212203, 101961, 53048, 139454, 248962,
    272938, 30089, 15462, 206026, 4517, 6223, 417058, 254030, 343728, 124848, 247630]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [12, 298898, 166773, 63084, 38769, 10206, 93933, 94132, 9987, 242096, 34661, 115402, 79778,
    63135, 129676, 69809, 268020, 157880, 43564, 43861, 27228, 282304, 49442, 293811, 142748,
    293728, 504, 34546, 139934, 163721, 68307, 100900, 49606, 64692, 11907, 123058, 287964,
    205479, 1522, 158291, 211516, 315595, 148736, 14891, 311129, 223606, 71889, 300357, 210951,
    123533, 95665, 1704, 2327, 13499, 209126, 408601, 4076, 236786, 53048, 139454, 248962, 30089,
    365505, 4517, 117162, 132646, 181825, 295872, 343728, 184712, 339594]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [12, 69633, 166773, 97, 42616, 43580, 27074, 199431, 10206, 127251, 63135, 241177, 37648, 78912,
    34528, 504, 136224, 103112, 100796, 268016, 241, 107094, 115402, 94448, 53442, 107840, 315976,
    43721, 107836, 272006, 157880, 39094, 193437, 282304, 104265, 287964, 45346, 79440, 10687,
    39025, 45296, 109445, 157903, 49442, 210765, 369014, 798, 269964, 193331, 138725, 259178,
    28542, 177864, 123102, 150404, 364359, 163068, 100933, 303759, 139343, 70376, 217607, 111312,
    115458, 254485, 80390, 37776, 64668, 1389, 52870, 123533, 104623, 286933, 70696, 28080,
    128728, 28674, 268100, 161328, 1704, 54092, 293205, 97465, 313154, 11130, 129951, 123185,
    95141, 158143, 71037, 187049, 193513, 80942, 223108, 180769, 193956, 116665, 136556, 196589,
    335550, 163390, 151206, 338086, 151469, 95004, 12139, 158223, 35943, 37881, 35972, 1522,
    101062, 28371, 70535, 123210, 1822, 268136, 293216, 104649, 112930, 209126, 14891, 408601,
    311129, 82208, 101822, 261202, 360444, 235492, 142326, 14331, 236786, 83225, 312737, 226681,
    128933, 267866, 200407, 334466, 111585, 30141, 65682, 55352, 117844, 17432, 254666, 31887,
    149391, 103513, 38111, 101073, 196126, 49642, 63711, 168465, 193458, 48610, 79802, 2327,
    220407, 189632, 239602, 111570, 81731, 45448, 2543, 197568, 266990, 200254, 50528, 201683,
    185930, 97673, 226614, 116477, 189351, 357157, 223350, 73290, 160961, 127447, 178129, 299528,
    273017, 147681, 152316, 53048, 196619, 228279, 180914, 137225, 304765, 311618, 102139, 152400,
    419468, 74431, 176146, 128701, 65444, 338146, 346058, 198719, 16797, 243880, 383533, 310251,
    273115, 273130, 142379, 30089, 17018, 200512, 240496, 343875, 310285, 179413, 299595, 319360,
    56185, 117261, 209387, 137619, 73951, 38543, 316184, 363951, 141020, 129372, 68796, 113540,
    302571, 208815, 282608, 16363, 170612, 138889, 290290, 321460, 181825, 132992, 113796, 428749,
    322055, 118440, 133142, 393560, 56860, 413025, 63813, 417738, 423137, 414915, 401115, 295872,
    292655, 254562, 400186, 202297, 149905, 65946, 57611, 133895, 247413, 396880, 365859, 207221,
    408862, 332238, 87603, 172031, 391456, 210058, 422598, 339196, 240075, 99478, 314118, 90448,
    165278, 386877, 345418, 422683, 347544, 281484, 342383, 333131, 345638, 292873, 184712,
    370247, 264854, 382369, 91322, 229212, 236230, 45704, 339594, 310409, 102884, 349851, 307848,
    216315]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [26659, 34414, 9963, 157734, 27261, 94168, 94059, 48815, 27228, 125121, 108278, 69797, 27050,
    69689, 43564, 129713, 115805, 142037, 26794, 11023, 136290, 277857, 69950, 49289, 199410,
    128564, 236394, 129791, 64692, 29492, 64151, 293965, 147152, 46044, 282298, 49269, 79157,
    64685, 27883, 129531, 150796, 70498, 12080, 39069, 189605, 272393, 161407, 12216, 12251,
    310433, 49935, 189539, 39622, 272178, 29339, 104774, 2430, 1905, 101277, 212155, 95816,
    226940, 396679, 288310, 405265, 116591, 164428, 200743, 53419, 1541, 49900, 261052, 52889,
    11704, 95541, 260853, 12258, 115637, 130098, 254893, 255542, 148765, 300311, 80758, 35350,
    44841, 268528, 40201, 153228, 198600, 116939, 50791, 181448, 113188, 73652, 144075, 143585,
    361641, 236948, 131304, 206819, 16083, 63472, 194318, 158359, 17635, 153046, 418717, 145180,
    319638, 407040, 351727, 32302, 395137, 327697, 126550, 57529, 146171, 335105, 414417, 276079,
    314129, 23867, 60480, 340346]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [47, 26659, 94059, 27261, 69797, 69689, 27050, 27244, 310729, 26635, 157866, 129713, 260753,
    26794, 199532, 46044, 123058, 129791, 37627, 249566, 236394, 107798, 112262, 282298, 100748,
    79157, 49289, 94695, 49269, 69950, 235446, 28225, 63221, 27883, 66476, 74278, 39069, 158062,
    148736, 161407, 80482, 49900, 35934, 70545, 53918, 29339, 272519, 195378, 29664, 2220, 116939,
    149968, 113496, 164428, 181225, 347862, 272393, 70583, 12200, 150796, 193501, 261052, 71093,
    11704, 49934, 104604, 95541, 103537, 260208, 254893, 12641, 62128, 199837, 200851, 148765,
    116133, 272569, 196511, 212155, 206466, 261345, 35350, 162056, 67177, 84385, 228234, 330182,
    153228, 338135, 226940, 288310, 132037, 85867, 74007, 30452, 105207, 304997, 72708, 139171,
    116591, 158359, 17635, 111621, 141038, 153046, 117348, 84329, 368333, 5666, 329953, 145038,
    69095, 370747, 421624, 413060, 258604, 274311, 407040, 41523, 305867, 191346, 314129, 114697]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [78799, 9963, 38769, 9987, 26642, 43854, 10219, 94059, 48815, 26635, 27228, 34546, 27050,
    129676, 310729, 129713, 61577, 157866, 43564, 43861, 79778, 199532, 361419, 142037, 26794,
    49289, 107798, 94695, 64692, 46044, 100917, 28225, 147423, 344016, 112262, 63221, 69809,
    49268, 311046, 205479, 235446, 150796, 104604, 147152, 158062, 139844, 1265, 128705, 293912,
    261052, 210951, 163897, 180256, 260208, 130098, 101277, 29664, 2220, 164428, 347870, 161407,
    12216, 35934, 150973, 71093, 70545, 1314, 12641, 46736, 148765, 116133, 196511, 108846,
    166245, 261345, 268169, 44841, 162056, 292895, 4076, 228234, 101977, 310464, 54624, 4517,
    304936, 144401, 131304, 222700, 30452, 311692, 294750, 200743, 18260, 197843, 249632, 145180,
    409678, 213720, 41523, 256565, 106519, 404496, 332882, 343728, 66040, 340346]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [9963, 157734, 26642, 27261, 43854, 157750, 10219, 93953, 48815, 26635, 27228, 94168, 27050,
    125121, 61577, 157866, 129713, 43564, 69689, 199532, 136290, 220364, 222301, 45773, 49287,
    107798, 11023, 64692, 69950, 28298, 277857, 129791, 147152, 158062, 49268, 64685, 236386,
    70683, 129531, 49721, 104604, 12080, 269979, 29664, 53419, 139844, 12216, 150796, 299069,
    80365, 196101, 49935, 112298, 272178, 180256, 29339, 101277, 35350, 212778, 315133, 200743,
    347870, 161407, 1541, 161416, 1265, 71093, 49970, 95566, 130098, 254893, 255542, 12641,
    354395, 256040, 62128, 116133, 40669, 80758, 261345, 97572, 268169, 176949, 292895, 229682,
    198600, 131896, 50791, 294577, 181440, 113188, 16832, 4335, 361641, 206745, 131304, 17635,
    111620, 43311, 84187, 18260, 262565, 137849, 56644, 249632, 145180, 344365, 319638, 335160,
    351727, 237793, 126550, 356949, 32397, 339125, 343728, 342228, 384859, 60480, 399954, 340346,
    259553, 187032]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [267824, 9981, 100618, 63084, 45156, 93933, 9987, 43564, 94132, 43854, 10077, 154, 107768,
    34705, 69707, 128488, 10268, 10206, 10219, 69809, 293728, 129676, 38822, 157866, 49287, 61577,
    111560, 103047, 136215, 45743, 104079, 111312, 443, 157832, 63964, 103112, 504, 272129, 68239,
    293782, 43721, 10361, 94346, 53442, 34944, 123102, 260824, 381643, 375985, 138725, 94925,
    287964, 287326, 298928, 94930, 70116, 107798, 10687, 44001, 178763, 335476, 49442, 39370,
    43861, 100917, 112155, 103168, 94979, 127384, 94538, 220364, 163697, 115455, 70299, 52606,
    259178, 1379, 139352, 38111, 158143, 48178, 158291, 235134, 45298, 64692, 210755, 361419,
    282356, 180256, 49606, 79811, 42788, 250120, 70376, 158062, 52920, 142784, 179061, 103145,
    111835, 168454, 63271, 101062, 129951, 196126, 12161, 104604, 158416, 115790, 95141, 72781,
    1265, 48945, 49940, 40557, 260923, 35934, 124580, 12137, 254485, 12294, 193501, 266635, 43693,
    35972, 193458, 28545, 95665, 242860, 28214, 128728, 320586, 63313, 293944, 35030, 45286,
    161509, 63711, 222179, 1120, 70535, 210951, 43745, 163897, 187049, 150934, 95004, 11674,
    70942, 168465, 158271, 70875, 101259, 189632, 206285, 320602, 242030, 80773, 39691, 45494,
    29664, 115008, 217795, 313060, 5346, 193513, 321274, 81637, 180799, 54092, 293205, 149062,
    81731, 116133, 320457, 136657, 96279, 200935, 126980, 368884, 39943, 52930, 193566, 253642,
    357790, 104867, 3974, 294434, 163390, 166826, 158535, 82959, 311129, 166268, 359710, 176949,
    292895, 38312, 4076, 54503, 236183, 13172, 67193, 317615, 49706, 72128, 217987, 256091,
    140803, 273115, 105034, 111585, 30089, 267063, 31433, 84872, 212742, 4534, 126021, 137435,
    4677, 63430, 408430, 178321, 195332, 31546, 85022, 167574, 235555, 344069, 151993, 18062,
    260836, 1822, 239602, 378829, 29416, 292459, 111570, 199837, 169852, 270865, 340042, 222775,
    195663, 152131, 310180, 71231, 13736, 151080, 82900, 280113, 268169, 109544, 209527, 282116,
    164162, 239590, 67431, 103693, 389010, 143091, 322724, 72185, 206614, 180647, 161957, 126086,
    104956, 237097, 14331, 117475, 96661, 116477, 223340, 317838, 83080, 411223, 50650, 299514,
    178129, 299528, 159205, 282535, 45509, 312968, 179088, 190085, 229913, 236817, 250349, 105465,
    152400, 288195, 48573, 164597, 130873, 85682, 229526, 107517, 377896, 179539, 230042, 229552,
    159380, 65592, 4517, 127128, 5514, 268418, 280431, 304843, 82679, 311184, 429394, 151892,
    344175, 344259, 152716, 170523, 301846, 244123, 310907, 212776, 405723, 241017, 288130,
    304936, 304957, 17393, 294693, 344207, 80942, 48324, 116665, 261130, 378301, 221484, 29604,
    344099, 310200, 188320, 71680, 72871, 294208, 198221, 325205, 261345, 288180, 201683, 351879,
    170182, 221368, 304044, 104939, 136493, 14956, 243778, 72062, 36328, 236626, 101948, 258508,
    200337, 142308, 127821, 217721, 180842, 284824, 147470, 105380, 44879, 112727, 277974, 244042,
    244319, 95986, 35718, 170017, 316146, 131861, 319379, 319472, 140732, 338246, 340659, 97923,
    218020, 50919, 16797, 143987, 61947, 130939, 31361, 84931, 132249, 321420, 132293, 218125,
    338272, 108848, 240496, 113447, 187812, 15816, 15854, 178178, 170530, 233948, 83909, 282257,
    206103, 56185, 31800, 141004, 117261, 244174, 137570, 62490, 46736, 220776, 130047, 73388,
    211965, 73395, 222916, 112482, 128933, 273408, 374605, 163569, 164639, 243907, 16858, 291667,
    344138, 233935, 17322, 312166, 102261, 278216, 102288, 17418, 117890, 144467, 252951, 56206,
    85941, 47190, 18260]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [287912, 181825, 409863, 407973, 144766, 171443, 123978, 315744, 190888, 102426, 341279, 337985,
    344304, 18590, 125321, 362530, 295432, 406983, 309356, 313238, 118552, 398685, 344330, 248996,
    237469, 393560, 344348, 106011, 409678, 56860, 335162, 404155, 230446, 344405, 86609, 230469,
    274245, 344447, 344467, 309496, 380174, 362667, 222080, 317960, 202081, 344480, 305468,
    331932, 344517, 344533, 194551, 344554, 344570, 344591, 137966, 317374, 370759, 344645,
    274498, 292655, 344681, 118609, 344698, 344719, 394366, 182550, 344723, 330412, 202297,
    141285, 344743, 274567, 333886, 57452, 20108, 65946, 141359, 312369, 255149, 32368, 32397,
    318052, 422615, 87763, 346834, 153691, 186780, 341622, 429874, 176218, 412919, 159686, 318126,
    349111, 20742, 422193, 411905, 74832, 196894, 224548, 306128, 172510, 119440, 311527, 345020,
    75368, 47410, 260075, 58193, 388513, 405016, 372887, 345029, 390339, 345050, 345059, 251809,
    345082, 318309, 172639, 345088, 312499, 115294, 424068, 21395, 58296, 188830, 51387, 259452,
    231419, 169002, 315992, 172693, 335015, 345145, 345160, 385601, 345196, 336168, 364667,
    374952, 380643, 21689, 423630, 21761, 183477, 393164, 231502, 245563, 289132, 345225, 44464,
    154588, 347057, 306521, 345274, 395326, 260243, 340710, 406740, 22024, 51467, 177702, 258888,
    306571, 421700, 395336, 416923, 173170, 154941, 76088, 183967, 225159, 406139, 369430, 418128,
    120385, 197086, 378196, 297028, 106519, 215242, 404496, 114464, 59391, 328621, 363314, 120702,
    337741, 76447, 414404, 90256, 329842, 168868, 353069, 247474, 8651, 385779, 120828, 398353,
    347459, 165295, 45020, 59613, 242619, 342171, 59658, 343715, 404527, 76764, 358696, 345418,
    120984, 343728, 345436, 155655, 197336, 345465, 155751, 207522, 384859, 184368, 278605,
    121133, 297293, 367160, 9082, 169056, 336626, 349515, 207598, 428137, 321239, 429164, 292256,
    328836, 90915, 197153, 269325, 257533, 165385, 187672, 111051, 364920, 232180, 425201, 184665,
    257589, 232301, 204062, 411131, 184697, 204089, 370247, 264852, 343839, 337313, 307530,
    232346, 307625, 91322, 77573, 174734, 278704, 324507, 307898, 409286, 91790, 216414, 363456,
    24668, 128368, 235368, 77661, 357321, 265290, 216498, 281984, 100176, 392485, 396319, 329898,
    426241, 77860, 92123, 77946, 336869, 287732, 363532, 258957, 216602, 216654, 134636, 350014,
    292037, 52046, 226014, 432801, 368199, 318965, 342804, 146541, 269444, 238869, 395662, 169117,
    160285, 188062, 345818, 204442, 134853, 37333, 204597, 337010, 106727, 345862, 285407, 277269,
    92780, 428106, 377062, 92833, 61069, 185369, 52284, 316887, 377110, 382859, 149772, 149782,
    141762, 157370, 135440, 346041, 366952, 379380]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [69612, 12, 157734, 166773, 127251, 26642, 97, 9963, 108717, 157750, 26694, 63135, 43580,
    112227, 42616, 34546, 123075, 100679, 27228, 27110, 104176, 157880, 160767, 139844, 49268,
    69930, 272006, 34661, 10299, 49233, 115402, 241, 45346, 308886, 136224, 220096, 125567, 48815,
    282304, 205523, 79454, 53419, 222025, 100933, 115804, 344016, 303860, 288022, 208522, 140016,
    80306, 298980, 11167, 160812, 27849, 163721, 94311, 101073, 208766, 369470, 147423, 71093,
    52870, 49721, 12060, 12080, 357770, 164089, 109994, 38127, 267666, 158917, 269979, 235152,
    209126, 2088, 322708, 3000, 14417, 170263, 4426, 161593, 161610, 70696, 299061, 52863, 28080,
    268100, 123533, 1704, 1314, 211580, 130098, 29388, 293216, 286901, 80718, 101277, 148770,
    2553, 97465, 111893, 42907, 2748, 196461, 340892, 151469, 131622, 226865, 147681, 250421,
    152308, 151657, 196619, 228279, 180914, 163461, 360493, 311618, 140716, 15196, 96869, 346058,
    310464, 200407, 200438, 267081, 105640, 113356, 200512, 317629, 132593, 132646, 208295,
    254666, 187548, 97305, 69442, 95617, 1191, 28688, 284667, 260208, 148721, 54247, 286824,
    48970, 400887, 82150, 2170, 290866, 178846, 82208, 50528, 294525, 50626, 181341, 320693,
    160961, 143206, 82557, 170786, 143271, 181668, 130751, 304765, 56306, 127621, 17947, 249772,
    143338, 223362, 419468, 153243, 304477, 36513, 31389, 16998, 29108, 181535, 240774, 211152,
    131304, 84032, 299595, 209387, 273760, 221513, 396701, 321460, 196721, 406701, 290305, 171462,
    322051, 352180, 105851, 404940, 247291, 251013, 249632, 396798, 145089, 244606, 148806,
    254562, 432380, 149905, 396095, 74732, 320909, 161042, 179645, 286300, 361314, 153794, 292668,
    263667, 291775, 426626, 41675, 402165, 341813, 341868, 231609, 257100, 406064, 293003, 346134,
    311005, 318478, 89782, 367851, 318507, 22868, 240075, 312003, 314118, 165278, 386877, 289359,
    353210, 155676, 51714, 234428, 358850, 345638, 184712, 33654, 184779]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -4, -1) (1, 0, 1)
  c44 = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [48103, 26593, 93953, 103071, 280291, 69675, 94046, 10017, 142039, 303759, 248851, 94695, 28298,
    312113, 27391, 79778, 39025, 69378, 205670, 268016, 129791, 161407, 115458, 150796, 79919,
    384872, 100796, 235446, 1172, 104623, 127414, 211530, 269964, 322349, 338086, 16413, 144430,
    129531, 11130, 80539, 161416, 1563, 321878, 28337, 123210, 169216, 151013, 80603, 1693, 12641,
    14728, 40669, 14891, 200254, 159133, 166334, 272786, 142326, 40775, 140374, 152259, 341094,
    72302, 143849, 198600, 128701, 101462, 229703, 113188, 267866, 4445, 144075, 117844, 206745,
    423963, 137849, 351727, 126550, 242208, 339196, 348302, 238248, 389665, 422683, 342224,
    227486]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -8, -1) (1, 0, 1)
  c45 = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [48103, 26635, 48450, 103069, 69633, 38769, 242096, 268016, 100796, 248851, 142037, 26964,
    27391, 94695, 39025, 69378, 139934, 79778, 235446, 115458, 402510, 129973, 169216, 104623,
    158942, 211530, 269964, 351569, 180577, 235701, 2220, 50075, 128834, 190351, 5391, 282680,
    376094, 15449, 205479, 80539, 1360, 28674, 151013, 70618, 1693, 79802, 220407, 223108, 109646,
    12641, 142196, 147299, 81080, 236491, 14891, 161882, 159133, 180828, 142326, 40775, 14367,
    143849, 261992, 74431, 128701, 101462, 54624, 334466, 14478, 117844, 83934, 194381, 295170,
    375325, 352045, 197843, 47317, 173524, 339196, 59486, 238248, 389665, 353136]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -8, -3) (1, 0, 1)
  c46 = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [26635, 38769, 43536, 260654, 93972, 48450, 27010, 69728, 10017, 242096, 142037, 69688, 139343,
    208, 43803, 303107, 52777, 94695, 129791, 28298, 139934, 114955, 52807, 188151, 308867,
    294017, 150706, 1563, 1172, 70569, 208245, 1693, 311099, 180577, 180485, 243588, 82974, 14367,
    190351, 376094, 43241, 158371, 70835, 27443, 220407, 223108, 13473, 142196, 310879, 54836,
    163998, 282625, 161882, 272780, 166273, 272786, 180828, 40775, 72287, 341094, 153131, 340982,
    117551, 95610, 164581, 101462, 152453, 15449, 282130, 97033, 83934, 29182, 166439, 206087,
    320723, 312710, 375325, 392695, 197830, 197843, 113842, 428330, 148060, 230392, 227101,
    421644, 22058, 173025, 402591, 377724, 242208, 389665, 401594]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -8, -3) (1, 0, 1)
  c47 = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [48103, 43536, 26593, 260654, 93972, 48450, 303759, 109188, 10017, 69688, 208, 94047, 39306,
    142039, 139343, 221078, 28298, 69675, 112108, 39025, 312113, 94695, 129791, 248844, 70505,
    128748, 70569, 104623, 208245, 127414, 42723, 150706, 1563, 1172, 321878, 1304, 70835, 80603,
    11438, 1693, 200774, 142196, 180577, 384872, 161882, 166334, 180828, 128830, 95595, 97684,
    140374, 140660, 72302, 128701, 166850, 101463, 117844, 273543, 83934, 206087, 320723, 312710,
    352045, 423963, 113842, 351727, 227101, 348468, 426981, 242208, 339196, 238248, 340472,
    401594]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -8, -1) (1, 0, 1)
  c48 = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [69612, 43536, 53382, 26635, 166773, 127251, 69633, 38769, 43580, 34546, 157880, 100679, 142037,
    27010, 38884, 160767, 106976, 266360, 78955, 107022, 242096, 34661, 69928, 42635, 43788,
    233538, 48830, 136224, 241, 34823, 125553, 52703, 44573, 108740, 282304, 308886, 348, 205523,
    303107, 157903, 317091, 279853, 69897, 79454, 79778, 104172, 94695, 49494, 1080, 222025,
    217629, 357213, 344016, 103374, 45837, 10958, 315695, 115804, 100933, 298980, 39104, 80247,
    139934, 27934, 10522, 95489, 136445, 211530, 369470, 52863, 44746, 101202, 147423, 71093,
    38127, 267670, 79802, 166231, 37776, 300357, 80637, 288035, 206237, 27849, 27443, 14417,
    83197, 340909, 94311, 142826, 100900, 70696, 158397, 37885, 28225, 150973, 70618, 284671,
    311099, 286175, 1754, 84339, 40601, 142196, 117958, 255883, 28796, 311114, 272780, 151469,
    212203, 101979, 170263, 228361, 190351, 151657, 196617, 113237, 67269, 389182, 242179, 273613,
    272083, 80539, 158371, 43906, 129973, 196101, 95372, 80390, 169216, 158275, 13444, 200823,
    109646, 12641, 193956, 29449, 272569, 148770, 180577, 180485, 211769, 14811, 81991, 2748,
    159053, 66439, 196461, 101392, 169743, 223606, 71889, 180828, 128834, 254527, 310885, 287898,
    14367, 223350, 160961, 143206, 95610, 14402, 53048, 170786, 312737, 311618, 346058, 300500,
    164581, 101462, 376094, 378435, 206011, 43197, 164274, 161593, 16988, 66585, 105640, 5529,
    123788, 55352, 282130, 131228, 334598, 117162, 171042, 378136, 132618, 171246, 55480, 254666,
    53980, 1613, 268100, 260208, 124552, 351569, 14728, 124952, 236749, 81080, 236491, 142876,
    12412, 310457, 1969, 361619, 71209, 163998, 158478, 97524, 316117, 166245, 177041, 209491,
    235701, 161882, 2220, 290866, 50528, 14056, 200272, 72006, 13234, 167343, 201188, 46417,
    217687, 14263, 284742, 73104, 244020, 117456, 209612, 360502, 40775, 29900, 72315, 50703,
    83225, 178279, 304735, 127599, 211976, 17947, 102139, 84611, 15196, 249772, 5391, 44260,
    237128, 194181, 96869, 125264, 166039, 4289, 82668, 241310, 147749, 200407, 346753, 54624,
    161610, 252790, 31389, 15449, 200438, 240725, 181535, 310285, 83934, 211152, 166439, 164722,
    17432, 132593, 220853, 84032, 299595, 17491, 208295, 212088, 209387, 421529, 194381, 321460,
    295170, 375325, 392695, 406701, 362496, 322051, 197830, 352180, 197843, 428330, 148060,
    248299, 311273, 370747, 417736, 240831, 254030, 376266, 110571, 393864, 355650, 335984,
    288853, 325139, 421644, 213837, 280863, 383124, 214160, 286300, 361314, 182956, 219170,
    191933, 75467, 408142, 402167, 355925, 75579, 251903, 281522, 341807, 415427, 390920, 214663,
    289193, 425913, 173025, 264087, 275600, 292696, 316827, 402577, 317326, 89780, 332882, 59405,
    59486, 348302, 389665, 8749, 342356, 340854, 184779, 342453, 178723, 66086, 53295, 279679,
    249319, 234639, 252255, 124848, 286565, 426729, 185166, 232702, 174853, 253446, 277016,
    247630, 397704, 238887]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -4, -3) (1, 0, 1)
  c49 = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [298898, 52540, 26642, 78799, 108717, 26687, 97, 26694, 103069, 100748, 69841, 129713, 48815,
    26964, 280291, 10299, 69336, 220096, 128593, 142748, 63135, 49233, 100796, 115402, 248851,
    293869, 402510, 11023, 128705, 44094, 303860, 64758, 97305, 28674, 70545, 28688, 1693, 12060,
    179234, 11907, 163721, 293216, 229418, 409986, 49779, 211916, 142327, 206127, 11167, 52870,
    205838, 49721, 331684, 272519, 220407, 223108, 130098, 13499, 81681, 170119, 149145, 13537,
    180436, 46333, 286947, 162056, 261202, 340892, 200261, 360436, 248005, 228234, 357157, 143849,
    130751, 189788, 343681, 170009, 310464, 407633, 4424, 84895, 395576, 55392, 303211, 227860,
    244382, 221513, 352045, 196721, 220906, 389877, 47317, 20046, 283354, 179645, 198311, 334756,
    196987, 173106, 346134, 424692, 59619, 281929, 346486]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -8, -5) (1, 0, 1)
  c50 = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [298898, 111283, 52540, 26640, 80, 108717, 9963, 78799, 26687, 103069, 26964, 129713, 27244,
    285628, 114843, 196415, 280291, 10299, 100796, 49233, 100748, 220096, 142748, 26924, 11023,
    280761, 39079, 248851, 402510, 205599, 61789, 44094, 11907, 325694, 255861, 211916, 101961,
    137175, 206127, 97305, 52807, 128705, 293912, 11167, 70545, 205838, 272519, 223108, 170119,
    170700, 149145, 46333, 286947, 199877, 162056, 268314, 261202, 340892, 304243, 248001, 291599,
    142327, 278056, 228234, 40199, 193702, 130751, 139454, 407633, 248962, 84895, 200506, 236930,
    55392, 170556, 205760, 220906, 417058, 389877, 256505, 203175, 173106, 188929, 99565, 59619,
    186634, 281929, 207715, 398514]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -8, -7) (1, 0, 1)
  c51 = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [26591, 12, 111283, 9963, 104176, 26687, 128505, 285628, 28290, 26694, 78899, 220096, 115402,
    100748, 196415, 27110, 66386, 353855, 114843, 100700, 148643, 69688, 1473, 69728, 129713,
    111296, 402510, 11023, 61789, 303860, 35912, 151057, 28674, 4426, 158216, 205838, 49721,
    205860, 53666, 247968, 325694, 272519, 196571, 308896, 130375, 13537, 179321, 46333, 261202,
    340892, 168523, 142327, 278056, 170779, 117551, 273022, 137175, 310464, 113223, 337874, 16943,
    229577, 3270, 322638, 17328, 281702, 294353, 320723, 236972, 221513, 244604, 305673, 376342,
    278346, 214683, 203175, 346134, 343890, 215153, 168002, 207715, 401594]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -8, -7) (1, 0, 1)
  c52 = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [12, 26642, 9963, 10017, 97, 108717, 48450, 104176, 157750, 26694, 26687, 10299, 79154, 123075,
    48815, 63135, 69728, 27110, 28290, 142748, 293188, 148643, 27483, 70835, 369016, 69688, 80306,
    115402, 111296, 150706, 303860, 152308, 124451, 1563, 11167, 52870, 49721, 1693, 11907,
    188279, 293216, 166273, 250421, 36474, 4426, 55433, 49233, 158216, 1172, 11975, 1304, 109994,
    208766, 12060, 54022, 247968, 163721, 2337, 220407, 223108, 29388, 375429, 286901, 130375,
    13537, 54227, 2088, 178838, 168523, 304243, 272786, 117551, 82557, 130751, 140716, 16750,
    310464, 43241, 190522, 320723, 227860, 105851, 113842, 244606, 432380, 202359, 187848, 338892,
    346134, 343890, 215153, 240075, 188929, 401594]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -8, -5) (1, 0, 1)
  c53 = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [12, 43536, 93908, 111283, 26635, 69650, 26694, 38769, 157750, 9963, 260654, 63100, 10017,
    34546, 107022, 48830, 242096, 104176, 157843, 266360, 52703, 69688, 27110, 69728, 329, 139343,
    284593, 94204, 34446, 100679, 111507, 34521, 10153, 69928, 160767, 38884, 293639, 100748,
    78955, 43788, 128505, 128538, 478, 142037, 136224, 34661, 148643, 27483, 157902, 27010,
    111544, 104325, 282318, 52777, 229271, 199456, 66956, 44586, 104081, 293188, 205523, 125567,
    100700, 115402, 308886, 79454, 308862, 111296, 104343, 94695, 104312, 100933, 115488, 158232,
    311573, 70481, 235466, 107139, 49268, 79154, 402510, 357213, 361400, 361584, 303868, 208766,
    28298, 139934, 298980, 28059, 147423, 71093, 369470, 95503, 28666, 49721, 10958, 284667,
    54022, 11523, 217619, 266663, 10437, 68488, 12306, 52863, 1473, 70835, 288035, 61789, 11438,
    267670, 1807, 39867, 286175, 188279, 29403, 95753, 222048, 340892, 180828, 294017, 299069,
    52807, 1563, 3698, 44738, 101202, 1304, 70569, 158275, 95401, 39563, 1704, 1314, 311099,
    199740, 29298, 325694, 29388, 109632, 142196, 130375, 236478, 54227, 148770, 180577, 346529,
    226570, 71209, 400379, 54376, 316117, 196461, 272780, 35590, 272786, 164114, 327366, 151657,
    105478, 226940, 3098, 43241, 161593, 301952, 31592, 244276, 55352, 171042, 171246, 30400,
    212689, 61757, 268208, 268226, 158371, 107065, 158397, 39534, 1172, 46123, 70704, 196101,
    95372, 1693, 63214, 380096, 2337, 40601, 14728, 124952, 193956, 13537, 12382, 177008, 178768,
    311114, 196525, 96309, 282625, 228346, 97524, 71720, 294233, 321397, 2748, 108846, 48970,
    2088, 241220, 161882, 64993, 62244, 71366, 239809, 210984, 200272, 304243, 101828, 72287,
    170250, 153131, 261928, 117551, 95610, 14417, 143271, 15196, 56342, 44260, 237128, 96891,
    164581, 181448, 82668, 241310, 147749, 16885, 310464, 206011, 4426, 273154, 15449, 15462,
    229577, 66585, 105640, 69046, 240725, 67539, 3360, 188531, 300696, 56043, 166400, 229800,
    261719, 159532, 242462, 374459, 322638, 279400, 181535, 131228, 190522, 117162, 97033, 178209,
    83934, 211152, 416302, 175984, 294656, 164722, 15968, 310301, 55433, 273613, 320723, 55480,
    319550, 194381, 273760, 312710, 132953, 362496, 56608, 239973, 105851, 428330, 248299, 400999,
    353920, 244606, 234039, 274181, 19181, 404180, 383688, 415261, 432380, 325139, 182618, 213837,
    254606, 306373, 45667, 88764, 251977, 58443, 220935, 183464, 263953, 426645, 425913, 119887,
    264087, 231931, 283840, 90039, 155550, 188929, 389665, 307248, 68031, 33519, 174151, 395612,
    397201, 90928, 215894, 246187, 370212, 63894, 348044, 204127, 184779, 401594, 432865, 165474]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -4, -3) (1, 0, 1)
  c54 = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [48131, 157734, 93972, 166773, 26642, 48450, 112227, 123, 42635, 127251, 43580, 208, 123075,
    49473, 291500, 52870, 27849, 48815, 38928, 308867, 158253, 61793, 38127, 80306, 166231, 37776,
    117954, 201573, 310879, 221145, 82974, 152308, 241, 157880, 70696, 150706, 151057, 208185,
    12060, 115712, 286901, 206430, 360462, 290866, 178846, 341094, 73422, 140716, 346058, 16750,
    241286, 152453, 4289, 161610, 31389, 200438, 15583, 229783, 83798, 17328, 166439, 132654,
    288830, 288853, 421644, 119515, 119530, 58561, 342453]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, -8, -5) (1, 0, 1)
  c55 = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [26591, 48131, 42635, 43580, 285628, 114843, 27785, 112126, 79058, 49473, 291500, 34823, 27849,
    38928, 27316, 39300, 26687, 224, 30692, 151057, 158253, 38127, 166231, 37776, 117958, 94311,
    241, 11023, 70696, 45224, 61696, 11683, 136445, 12321, 136608, 169216, 80603, 208185, 205860,
    130112, 253903, 109660, 255883, 177967, 290866, 67422, 35629, 262316, 142327, 163425, 190023,
    83225, 200407, 337874, 164274, 136862, 31389, 200438, 15583, 229783, 83798, 209325, 98170,
    17328, 281702, 166439, 132593, 17484, 181842, 359369, 376266, 376342, 421644, 75579, 251952,
    210102, 259882, 99399, 416616, 333096, 99789, 342453]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, -8, -7) (1, 0, 1)
  c56 = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [26591, 48450, 123, 43600, 123075, 112126, 487, 303843, 27785, 79058, 68995, 49473, 285628,
    291500, 239546, 38928, 39300, 150609, 80306, 79169, 224, 27316, 69347, 260150, 308867, 10898,
    95333, 112539, 11490, 61793, 166231, 117954, 310879, 221145, 152308, 281702, 26881, 150706,
    49899, 61696, 11683, 12321, 158253, 80603, 70722, 208185, 130112, 143018, 109660, 71804,
    13928, 378812, 35629, 262316, 163425, 262140, 186932, 15583, 153329, 229783, 83798, 189907,
    53165, 63773, 17328, 361432, 166439, 30367, 17484, 359369, 56866, 374681, 421644, 245396,
    119515, 428719, 251952, 58561, 259882, 114420, 368735, 416616, 314235, 361040, 203845, 384050]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, -8, -7) (1, 0, 1)
  c57 = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [48131, 157734, 93972, 48450, 112227, 123, 43580, 42635, 208, 123075, 27785, 49473, 68995,
    27849, 48815, 38928, 69958, 39306, 52870, 160812, 39066, 224, 27316, 308867, 30692, 112539,
    158253, 61793, 80603, 150609, 129791, 39025, 80306, 310879, 152308, 157880, 95099, 97305,
    150706, 61696, 269892, 151057, 12321, 208185, 286901, 201573, 310214, 116202, 103646, 360462,
    81391, 178846, 287807, 262316, 83225, 226920, 73422, 84675, 241286, 152453, 4303, 15583,
    229783, 295312, 221232, 253790, 374681, 245396, 119515, 119530, 258807, 58561, 432485, 281928]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, -8, -5) (1, 0, 1)
  c58 = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [12, 43536, 93908, 166773, 157734, 48450, 26642, 93972, 157750, 43580, 26694, 9963, 63135,
    260654, 94047, 157843, 112227, 10017, 123, 42614, 123075, 142037, 34521, 104176, 69675, 69728,
    69688, 48815, 49268, 10153, 27110, 293639, 27010, 139343, 94204, 34446, 157880, 160759,
    124451, 208, 109188, 220096, 26735, 34661, 115402, 104081, 303759, 282318, 187422, 308886,
    64572, 150491, 125567, 195810, 49233, 52777, 310718, 199456, 100700, 269892, 107139, 53419,
    291502, 79440, 39496, 80306, 235466, 100933, 308862, 160812, 48841, 129791, 258389, 221078,
    28298, 361400, 303860, 248844, 114955, 1172, 70569, 123251, 10959, 128748, 42663, 308867,
    52807, 1563, 61793, 123533, 208766, 39066, 42723, 12216, 97305, 150706, 52863, 46123, 140016,
    52870, 95401, 267670, 208245, 12060, 1314, 127393, 12088, 27443, 266663, 80718, 180828,
    294017, 299069, 107065, 12321, 70835, 123211, 205838, 11438, 284667, 1693, 1704, 115712,
    136523, 13473, 235152, 142196, 189659, 286901, 236478, 13537, 54227, 148770, 180577, 38193,
    201573, 2553, 310879, 250210, 209463, 282625, 228346, 2088, 196461, 3000, 128830, 50081,
    140660, 72287, 14367, 254951, 322603, 327366, 14417, 304751, 341129, 15196, 161593, 200512,
    31592, 240774, 178209, 206087, 14650, 132654, 30400, 304973, 196101, 95372, 161328, 1191,
    147424, 109646, 111393, 29403, 193956, 81051, 228322, 379412, 198177, 163998, 71720, 29616,
    108846, 236497, 241220, 161882, 64993, 360462, 35590, 81389, 178846, 239809, 272786, 40191,
    109799, 247189, 153131, 261928, 160961, 117551, 250421, 378856, 152308, 151657, 228279,
    113137, 143271, 31221, 180914, 163461, 56342, 105478, 190125, 392845, 181448, 152453, 4303,
    82668, 116977, 409851, 310464, 200407, 54624, 4426, 15449, 244090, 267081, 16998, 171184,
    240724, 113356, 118116, 195701, 201351, 3327, 168657, 67539, 153329, 188531, 3412, 102231,
    56456, 14595, 229828, 273543, 97033, 55433, 320723, 208295, 55480, 312710, 305149, 364172,
    221232, 253790, 105851, 105868, 113842, 148060, 396798, 230392, 244606, 220909, 244687,
    404180, 415114, 320282, 288830, 124082, 32588, 408587, 325955, 74782, 349133, 235041, 182931,
    119515, 256796, 258807, 254602, 306373, 346499, 398503, 88764, 306448, 58561, 33019, 426645,
    22058, 173025, 377724, 89782, 242208, 283848, 22868, 240075, 90039, 8584, 128310, 68031,
    297420, 307393, 246187, 215944, 38679, 281928, 184779, 60375, 401594, 24121]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -4, -1) (1, 0, 1)
  c59 = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [48131, 97, 127251, 27228, 100776, 45346, 34546, 272006, 136224, 10849, 94311, 69958, 39306,
    208522, 241, 205523, 94695, 344016, 281578, 27208, 49359, 39025, 312113, 112108, 70704,
    147423, 45973, 27546, 369470, 111893, 2648, 125491, 125196, 70505, 268100, 129817, 43803,
    10960, 27849, 211600, 304166, 2047, 72360, 166850, 15564, 68995, 69442, 39855, 68509, 124922,
    28390, 109994, 80603, 1214, 311099, 199730, 127414, 200774, 136648, 211638, 97465, 115959,
    185815, 346732, 2748, 384872, 44840, 166334, 210984, 304243, 97684, 143206, 17947, 113190,
    200438, 126292, 181535, 211152, 103824, 273760, 149905, 256873, 386757, 21828, 238001, 339196,
    432485, 33654]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, -8, -1) (1, 0, 1)
  c60 = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [48131, 97, 38769, 127251, 69930, 284593, 34546, 242096, 136224, 142052, 94311, 241, 222025,
    205523, 94695, 38884, 139934, 111296, 104343, 70704, 147423, 54022, 344016, 369470, 111893,
    52703, 43788, 357213, 27849, 211600, 226570, 2748, 272780, 48830, 100679, 69442, 109994,
    311099, 29298, 180485, 361619, 290866, 50528, 222048, 3022, 131622, 95610, 170786, 239883,
    30041, 200438, 300667, 83798, 181535, 211152, 29182, 299595, 273760, 197843, 400999, 234035,
    149905, 286300, 361314, 275240, 245492, 426184, 21546, 214522, 263953, 338769, 402591, 238001,
    188929, 389665, 33654, 342453, 368072]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, -8, -3) (1, 0, 1)
  c61 = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [48131, 38769, 196414, 284593, 111507, 34546, 100776, 242096, 266360, 136224, 100748, 128538,
    69958, 142052, 148643, 79456, 205523, 38884, 95099, 49473, 100679, 161221, 139934, 49438,
    39306, 369470, 43788, 27208, 111296, 79604, 268477, 39025, 211478, 104312, 52703, 70704,
    70505, 158253, 147423, 54022, 357213, 344016, 27849, 150403, 226570, 2748, 272780, 226940,
    48830, 329, 268226, 124922, 169586, 1214, 150609, 39867, 311099, 29298, 129819, 10987, 304166,
    136648, 115959, 310214, 116202, 12813, 71209, 103632, 166334, 210984, 222048, 304243, 3022,
    16558, 226920, 96891, 84675, 239883, 300667, 167554, 229783, 181535, 29168, 55446, 84094,
    319550, 273760, 132817, 295312, 234035, 275240, 296630, 245492, 21546, 263953, 238001, 349416,
    106579, 432485, 349758]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, -8, -3) (1, 0, 1)
  c62 = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [34366, 196414, 27228, 150265, 169439, 284593, 100776, 42580, 34927, 52703, 136224, 45346,
    10849, 94311, 317583, 241, 66383, 69958, 49438, 39306, 229271, 205670, 49473, 27208, 49359,
    10987, 94291, 112108, 111296, 10898, 49906, 268477, 80400, 39025, 94679, 312113, 96293, 2648,
    267994, 100748, 68995, 79604, 1585, 28337, 70505, 112539, 150609, 211600, 115959, 226570,
    272780, 222048, 15564, 84094, 139536, 329, 125491, 39855, 124922, 109994, 1214, 39867, 129817,
    200774, 304166, 136648, 211638, 310214, 250632, 185815, 346732, 2114, 3022, 179458, 83110,
    164555, 53067, 84675, 166850, 153309, 239883, 30041, 200438, 126292, 200531, 167554, 82741,
    139128, 18038, 116528, 175979, 29168, 17479, 55446, 103824, 304981, 295312, 106071, 422283,
    427287, 256873, 21546, 21828, 238001, 248754, 106579, 432485, 289310, 307248, 203845, 312584,
    340293, 186861]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, -8, -1) (1, 0, 1)
  c63 = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [12, 9963, 26642, 48815, 63135, 157750, 26694, 260654, 10017, 112227, 42614, 100776, 154, 94311,
    69675, 10077, 10225, 27228, 10184, 220096, 241, 10268, 94204, 63954, 103112, 100671, 175719,
    100731, 34528, 94326, 49268, 44586, 104081, 303759, 112108, 126938, 63146, 293790, 139343,
    128564, 49233, 53419, 34661, 139844, 38944, 64685, 28458, 291502, 39496, 52777, 199366,
    293869, 64562, 303860, 312113, 303772, 68995, 70029, 53517, 107798, 129791, 28298, 45973,
    43803, 39025, 64716, 158062, 39569, 80603, 268055, 269964, 319321, 290000, 282318, 49359,
    94930, 10849, 1563, 210765, 80306, 11207, 258389, 361400, 53716, 281578, 49144, 222301,
    250120, 49407, 108359, 80365, 196101, 140109, 220364, 109445, 80633, 320586, 281641, 11704,
    109994, 12306, 12321, 115712, 39855, 12060, 127414, 70683, 123251, 123533, 299023, 42877,
    303702, 147424, 187049, 69442, 12302, 321878, 208766, 160812, 208245, 12216, 61793, 10959,
    48610, 39563, 12080, 279581, 63313, 158917, 129917, 357754, 193913, 13473, 2461, 81080,
    180600, 166334, 242145, 35050, 1541, 242860, 80571, 266686, 193513, 29352, 354395, 357482,
    81051, 40636, 259736, 344037, 250632, 1969, 223156, 209463, 282625, 54124, 50019, 253626,
    43049, 2047, 236511, 164073, 159132, 178846, 288180, 71379, 117432, 112716, 72781, 28688,
    107308, 193922, 228322, 112430, 54227, 201573, 320457, 250210, 196525, 151437, 364385, 71231,
    211786, 346732, 400887, 52991, 68673, 268169, 266990, 64993, 82150, 360462, 52837, 180030,
    13094, 151206, 226802, 272786, 97305, 299069, 49580, 149115, 254466, 95695, 200774, 272552,
    29388, 148721, 200850, 252816, 378050, 169893, 185815, 151099, 63346, 82140, 48349, 290139,
    293253, 81389, 313060, 30921, 239809, 292371, 152232, 111881, 140374, 340965, 254951, 327278,
    72302, 147667, 143206, 95980, 250421, 196601, 249589, 249772, 116508, 131896, 126175, 281687,
    83481, 124737, 112802, 98045, 378434, 147749, 212548, 200407, 4426, 339850, 229566, 248046,
    82692, 315119, 322357, 3490, 310262, 4891, 341024, 218131, 273543, 190522, 97052, 334356,
    304639, 30402, 31800, 63806, 98379, 111620, 351954, 123466, 206172, 131506, 51238, 208964,
    40669, 206371, 81999, 169261, 117479, 170779, 50650, 247172, 153131, 73318, 53048, 151657,
    72360, 196619, 244319, 130723, 228279, 167441, 341129, 127627, 140716, 16664, 96814, 16675,
    56342, 105478, 136840, 153243, 127339, 130799, 102180, 241286, 16776, 4303, 367361, 16832,
    273115, 151720, 273138, 4445, 117001, 346771, 48995, 200422, 200438, 132062, 55871, 159403,
    139512, 4677, 268391, 55168, 159447, 118116, 15564, 15590, 45558, 41153, 267898, 41172, 3393,
    300547, 132249, 143547, 102231, 270597, 132293, 50227, 96981, 143580, 344069, 139128, 256098,
    162338, 206732, 374459, 282130, 199922, 137525, 240774, 405723, 206745, 317629, 153502,
    337896, 84032, 337406, 84049, 132646, 117208, 200655, 239931, 319360, 55480, 38501, 103824,
    327351, 170587, 144525, 159536, 346789, 85551, 63499, 51262, 163655, 112874, 248261, 82557,
    152308, 15120, 189788, 152382, 198600, 152453, 140803, 55116, 43214, 339705, 273154, 200470,
    117031, 294836, 170917, 261640, 369560, 218366, 311184, 255826, 320188, 3327, 132159, 212385,
    140936, 132593, 131304, 260632, 346821, 337908, 273722, 218573, 418658, 32026, 181833, 320201,
    341174, 416307, 391554, 432057, 423963, 410017, 379854, 422934, 86089, 352105, 409822, 291389,
    290973, 351146, 413748, 351683, 303316, 182001, 190943, 295340, 410047, 190963, 253790,
    320757, 327515, 18610, 241026]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [235748, 234018, 149550, 47233, 410757, 404114, 145162, 255048, 230392, 427343, 344368, 322985,
    313330, 413066, 341551, 149594, 115225, 86868, 413096, 427977, 182333, 367469, 19402, 331932,
    418084, 344554, 344570, 360214, 236078, 394507, 344627, 290447, 195579, 182516, 394550,
    326732, 394362, 141265, 141298, 263229, 114215, 149625, 263281, 422283, 321181, 305793,
    251361, 65946, 202521, 20162, 32368, 356949, 133842, 383791, 327739, 369783, 311759, 305877,
    191327, 251497, 333930, 354980, 141393, 408862, 359779, 20377, 87603, 358159, 57757, 323381,
    6880, 146277, 153699, 87832, 302040, 374778, 285093, 291061, 290460, 381030, 20742, 321199,
    392086, 153794, 288898, 389256, 74856, 367611, 87947, 354046, 219217, 374809, 423697, 316321,
    111481, 369809, 154033, 164921, 346902, 231028, 313623, 154179, 183049, 344953, 166517,
    417154, 374183, 191841, 318275, 340431, 404370, 275134, 432107, 346574, 178466, 388513,
    180049, 400458, 402165, 345031, 346650, 346927, 316415, 88497, 7453, 275170, 317178, 108584,
    306375, 410778, 424889, 256873, 322118, 380603, 321788, 346499, 346985, 88724, 332558, 248434,
    385601, 253399, 386757, 21828, 291127, 426645, 172810, 119755, 281715, 245617, 257065, 347098,
    368747, 224879, 318383, 203037, 406084, 340816, 173025, 418343, 356110, 99141, 383954, 203149,
    207506, 22174, 289268, 119948, 187915, 283688, 347180, 412168, 347216, 340191, 306751, 22381,
    275762, 8061, 120197, 366045, 347276, 183974, 422312, 420090, 369933, 102716, 275911, 360792,
    245812, 120460, 299724, 167923, 89880, 242208, 324231, 349365, 400520, 76313, 178587, 326098,
    347354, 114464, 311399, 242251, 240115, 47552, 347401, 416957, 155509, 347413, 429117, 353059,
    297196, 347446, 314118, 120830, 347459, 165291, 248127, 393951, 238397, 328683, 340550,
    189411, 353210, 376771, 240905, 120994, 340281, 307141, 23461, 155785, 203542, 416657, 322143,
    347590, 234418, 179991, 90660, 192992, 347679, 318677, 432475, 321261, 221809, 339340, 307418,
    318714, 166655, 328925, 215944, 49048, 365198, 121205, 184665, 176560, 312584, 66020, 340472,
    321567, 281928, 340293, 339441, 293618, 225461, 174405, 193138, 121409, 312602, 347711,
    399954, 60575, 396516, 297706, 347728, 402978, 165949, 197453, 195189, 179898, 307745, 388731,
    91513, 210477, 106659, 347757, 432888, 77235, 284170, 216238, 165534, 353403, 24461, 340376,
    347816, 77419, 317330, 307848, 307862, 432902, 43456]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [48103, 69612, 26593, 93933, 157734, 48124, 34366, 34414, 160684, 97, 43564, 93953, 61563,
    78912, 157822, 169439, 180161, 103071, 242103, 298996, 45346, 107883, 10344, 272006, 208123,
    48458, 10481, 103073, 61676, 78963, 27112, 64489, 107044, 63220, 125510, 94767, 125491, 425,
    35814, 248844, 43790, 161407, 272178, 150404, 161300, 63991, 221078, 125652, 138725, 249494,
    64031, 229033, 150594, 79556, 150551, 340525, 115458, 27013, 69998, 391, 53442, 338060, 11167,
    49935, 115805, 39066, 293466, 39306, 46081, 115790, 95617, 101092, 94184, 44025, 129531,
    112539, 112544, 198159, 48916, 49962, 63214, 48324, 136961, 303667, 335550, 109699, 294474,
    95808, 44221, 42723, 115868, 108801, 101073, 124922, 61724, 49723, 112335, 104623, 80437,
    49970, 44117, 255542, 46736, 266705, 208860, 269989, 28783, 272716, 36134, 136648, 205737,
    279601, 2250, 82208, 31258, 179507, 162265, 177418, 15250, 56100, 290038, 137556, 392920,
    102342, 206179, 304665, 127689, 150706, 45282, 70815, 1653, 199768, 12045, 127393, 28433,
    317749, 407613, 321272, 331684, 357768, 54770, 97401, 140093, 69416, 211638, 167061, 3974,
    95771, 384872, 201049, 14891, 338086, 267022, 112458, 222391, 50081, 168581, 167415, 186401,
    31214, 116884, 268649, 73408, 270175, 50793, 372542, 181448, 72543, 381019, 301948, 322022,
    132037, 144075, 126021, 4667, 15893, 140957, 253997, 206780, 255985, 14642, 209691, 299595,
    85388, 118168, 16216, 85507, 350481, 147591, 5207, 124568, 367421, 396718, 18309, 282772,
    247236, 44918, 428749, 237371, 171688, 320257, 320502, 303358, 323191, 253118, 350559, 419758,
    339100, 318478, 22823, 339155, 173612, 339171, 347342, 314071, 51662, 90311, 340733, 238372,
    241107, 210297, 400855, 194971, 419592, 51714, 8956, 155861, 281250, 192883, 264852, 321825,
    340346, 427506]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [37538, 48831, 269859, 127251, 34786, 38765, 38879, 68307, 27315, 26964, 199410, 94257, 277857,
    27831, 100699, 151001, 115402, 79507, 80538, 150796, 290976, 129973, 39622, 932, 143053,
    113057, 108928, 103648, 82989, 79203, 30692, 35845, 95246, 111855, 125787, 149032, 252812,
    2546, 29492, 299209, 64184, 14445, 142344, 190125, 222981, 294577, 73564, 3237, 260278,
    181062, 252928, 84225, 208815, 98669, 208588, 155260, 352988, 129288, 120522, 321007, 339196,
    173808, 155676, 281484, 91177, 384279]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [48831, 52703, 127251, 26739, 38765, 53425, 27315, 125195, 79024, 80538, 94046, 100699, 26907,
    94257, 45812, 69930, 49442, 277857, 115402, 142039, 79203, 79507, 35845, 11130, 150796, 44094,
    39622, 176005, 113057, 331044, 30692, 35030, 290976, 129973, 112298, 151013, 1191, 150758,
    1704, 150624, 101253, 2832, 82989, 312968, 163461, 43155, 96912, 222981, 294577, 72576,
    208815, 340108, 98669, 208588, 424313, 251562, 155260, 129288, 339196, 155676, 281484, 259532]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [267824, 52703, 43580, 142039, 45156, 70376, 411, 79024, 169474, 150265, 34927, 94118, 267994,
    1704, 115390, 79507, 11130, 150796, 158111, 210951, 45298, 208, 115402, 30692, 1172, 196126,
    111855, 112298, 1191, 1214, 294243, 108928, 319446, 223340, 163461, 189842, 222981, 101463,
    294577, 206087, 179115, 206796, 208295, 198802, 177524, 297055, 321007, 339196, 22974, 173808,
    155676, 76979, 281484]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [37538, 48831, 45156, 52703, 69650, 38879, 38765, 68307, 27315, 100699, 411, 34927, 169474,
    35845, 80538, 94118, 267994, 142039, 71013, 27335, 79505, 277857, 210951, 294273, 113057, 615,
    175755, 290976, 1172, 129973, 95246, 111855, 112298, 1191, 150758, 1214, 2546, 38256, 2832,
    108928, 43155, 362056, 260278, 252928, 206796, 248054, 47179, 212715, 198802, 429981, 325085,
    283252, 155260, 352988, 129288, 297055, 120522, 321007, 173808, 155666, 76979, 38675, 106641]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [48103, 69612, 26593, 93933, 157734, 63084, 45156, 166773, 97, 43564, 127251, 93953, 10219,
    43580, 104176, 103071, 45346, 142039, 69930, 124451, 26739, 272006, 504, 125510, 53442, 27110,
    147152, 411, 49442, 70376, 312821, 161407, 45298, 272178, 340515, 10299, 39306, 43790, 287964,
    79240, 39094, 79440, 115458, 248844, 208522, 44025, 129531, 52870, 112298, 115402, 115790,
    140016, 49962, 61775, 64692, 11167, 123185, 49935, 40557, 335550, 138725, 70942, 254485, 1172,
    95617, 1191, 1704, 12045, 101253, 198652, 54092, 111570, 136961, 209126, 82208, 319446,
    150796, 168454, 28337, 1610, 128728, 101073, 210951, 44094, 1314, 188271, 331684, 46736,
    116665, 206285, 197568, 40032, 384872, 82959, 14891, 217795, 81411, 137076, 143849, 189842,
    166850, 229703, 55850, 117844, 304938, 299595, 220440, 315133, 43311, 206179, 179120, 153591,
    127681, 52863, 124580, 196126, 104623, 49970, 80942, 104649, 14864, 311129, 50081, 294525,
    116477, 223340, 50626, 97684, 127447, 127860, 312968, 31210, 15151, 130751, 163461, 97883,
    338146, 112482, 304477, 128933, 294577, 181448, 243880, 72543, 230042, 144075, 4534, 126021,
    171087, 132482, 208295, 117261, 68780, 304650, 208815, 347870, 147591, 124568, 138889, 321460,
    392054, 262565, 171476, 322055, 404940, 5808, 320502, 312356, 126546, 326911, 419968, 424313,
    274668, 207221, 332238, 398028, 215122, 89782, 426981, 365156, 173612, 178570, 275993, 339196,
    90024, 240075, 312003, 283933, 22974, 215429, 238372, 76706, 386877, 155676, 348549, 23490,
    281484, 121267, 184712, 370247, 264852, 60412, 307530, 321825, 156421, 339481, 247579, 184871,
    340346, 91525, 373249, 102884, 24485, 374378, 384292]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [34366, 160684, 48124, 157822, 61563, 169439, 94046, 78912, 48458, 10344, 180161, 100699,
    103073, 53425, 249494, 125491, 63991, 221078, 125652, 150404, 242103, 112155, 46081, 63220,
    331044, 277857, 70696, 247837, 268016, 391, 11130, 38111, 70815, 151013, 49723, 176005, 39066,
    79556, 48324, 28783, 303667, 36134, 338086, 95808, 94184, 293466, 338060, 42723, 112539,
    61724, 150624, 44117, 38192, 136648, 109699, 268649, 223362, 50791, 372542, 301948, 209691,
    206796, 118168, 102342, 367421, 44918, 428749, 171688, 208588, 251562, 339125, 339155, 422683,
    400855, 194971, 51714, 155861, 232180, 348334]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [9987, 157822, 108717, 69689, 94046, 78912, 43854, 125121, 45773, 136224, 128488, 123075, 27391,
    195229, 205670, 61577, 42694, 61654, 125652, 150404, 160759, 112155, 63991, 277857, 70696,
    70815, 70640, 369470, 180256, 116133, 26979, 11130, 38111, 43693, 151013, 49721, 38127,
    158416, 378829, 97465, 338086, 290866, 5346, 113188, 118168, 268016, 53425, 139352, 35972,
    71093, 268100, 158291, 220407, 200047, 293205, 293216, 170119, 193605, 176949, 261227, 128830,
    44879, 165859, 223362, 50791, 161610, 244123, 209691, 206796, 143668, 400645, 196750, 352180,
    18865, 145089, 393560, 318478, 422683, 197336, 51714, 364920, 348334]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [267824, 93972, 9987, 157822, 34366, 48458, 169439, 109188, 108717, 69688, 221078, 43854,
    267994, 128488, 208, 123075, 125491, 160759, 112155, 1693, 39066, 293639, 43861, 38111, 70505,
    151013, 95665, 158416, 128748, 180256, 378829, 116133, 2553, 140660, 113190, 293466, 42723,
    43693, 35972, 49606, 158291, 40582, 28783, 29664, 44840, 176949, 190125, 101463, 164597,
    310911, 206087, 14642, 209691, 141359, 146070, 318474, 422683, 347520, 163530, 194971, 51714,
    364920, 232180, 184779, 401592]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [267824, 34366, 48124, 160684, 157822, 61563, 43854, 298996, 48458, 169439, 52703, 208, 103073,
    221078, 222587, 125491, 267994, 34927, 63991, 150404, 112155, 46081, 80400, 242103, 69896,
    63214, 387, 79507, 1693, 128748, 39066, 79556, 48324, 28783, 293466, 42723, 70505, 112539,
    193466, 49721, 158291, 127393, 158157, 44117, 136648, 205737, 109699, 338086, 190125, 50791,
    372542, 101463, 301948, 206087, 14650, 206796, 392920, 198802, 428749, 5741, 171688, 339100,
    318474, 375018, 76979, 364920, 401592]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [267824, 93908, 93933, 63084, 45156, 166773, 34366, 9987, 157734, 160684, 93953, 43564, 69688,
    48450, 93972, 43580, 10219, 157822, 43854, 142037, 150265, 27112, 104176, 169439, 124451,
    52703, 109188, 94047, 10153, 103073, 94346, 208, 94291, 123075, 69896, 125491, 157880, 443,
    267994, 34927, 272006, 253589, 193450, 272302, 308867, 94679, 26735, 27208, 221078, 150491,
    115402, 168387, 308886, 10920, 70505, 80400, 70376, 138725, 49438, 79604, 49442, 48841, 42663,
    235466, 125196, 124922, 128748, 248844, 308862, 199456, 1314, 45298, 114955, 287964, 196126,
    210951, 303843, 208522, 330334, 39306, 254487, 49906, 193466, 1693, 40557, 49962, 293639,
    43861, 293466, 112155, 115790, 42723, 1172, 49935, 150902, 158291, 1214, 95665, 1704, 127393,
    222179, 266663, 101259, 126980, 294243, 294474, 217795, 359710, 190125, 240763, 1265, 79713,
    28337, 266635, 124580, 49606, 321274, 200832, 29448, 286901, 80718, 116665, 28783, 38193,
    136648, 2553, 115959, 96279, 81171, 116202, 280903, 52930, 52975, 29604, 2648, 72906, 206457,
    116275, 82959, 105380, 189842, 181448, 16998, 151846, 200512, 31592, 116528, 206087, 17479,
    150706, 70942, 45286, 128728, 11438, 39066, 136523, 40582, 304128, 38146, 46736, 193956,
    294161, 54770, 12710, 236478, 211638, 198177, 96293, 310879, 28610, 72871, 82873, 325031,
    44840, 81411, 50081, 95595, 217817, 97684, 109799, 179458, 140660, 217987, 247189, 322603,
    277974, 131706, 163461, 211965, 112482, 50919, 164597, 116977, 310464, 36503, 153309, 230042,
    267081, 31433, 4534, 117833, 240724, 126292, 73912, 67539, 3412, 273511, 151993, 188383,
    312230, 303200, 14650, 55446, 56185, 144690, 374659, 105851, 341323, 105868, 244606, 240804,
    352296, 255149, 74782, 235041, 422193, 306128, 379085, 348393, 406467, 312495, 231120, 401271,
    345050, 312499, 115294, 425867, 51387, 306498, 22058, 59056, 318474, 318490, 238001, 321007,
    173612, 240075, 22974, 406651, 375018, 163530, 76979, 68017, 90879, 318701, 269325, 307393,
    364920, 401592, 307530]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [48103, 69612, 26593, 97, 45346, 242103, 48124, 53612, 125510, 63991, 27389, 169474, 46081,
    272178, 115390, 115458, 129531, 150796, 49970, 129817, 360427, 348524, 387, 101073, 70835,
    112539, 61724, 104623, 12045, 63214, 44117, 130123, 200047, 292459, 205737, 12957, 82208,
    50791, 72543, 244088, 126021, 392920, 317731, 85388, 321460, 118348, 320502, 339196, 173808,
    155676, 370247]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, -8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [48103, 69612, 26593, 97, 127251, 45346, 53442, 128488, 100700, 10299, 100917, 27010, 160759,
    115458, 269892, 49970, 176949, 72287, 504, 10687, 129531, 294017, 38111, 168454, 43693, 35972,
    101073, 70835, 70569, 129817, 211600, 378829, 292459, 39691, 29664, 131872, 128933, 126021,
    117844, 320723, 392920, 313238, 326911, 339196, 432485, 173808, 155676, 347520, 207522,
    370247, 184779]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, -8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [9981, 26593, 69728, 196414, 128488, 107768, 27010, 34446, 69958, 125529, 160759, 78913, 107139,
    157843, 68239, 125567, 63991, 269892, 335504, 100700, 61585, 28214, 300300, 504, 100917,
    52807, 27443, 39943, 360427, 10898, 112539, 49970, 94790, 29664, 222048, 304751, 244090,
    31546, 115437, 1585, 168454, 43693, 70835, 123211, 70569, 150609, 80454, 37981, 63214, 44117,
    81637, 211600, 378829, 292459, 39691, 205737, 222604, 176949, 72287, 164555, 53067, 131872,
    317683, 299567, 128933, 244324, 18009, 301948, 126021, 153329, 321420, 82741, 178209, 320723,
    295312, 176193, 427287, 256796, 345305, 339196, 247772, 432485, 370247]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, -8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [48103, 37538, 97, 26593, 189, 242103, 78913, 53612, 100917, 301772, 11101, 335504, 48124,
    27010, 63991, 269892, 300300, 128488, 169474, 46081, 150798, 104623, 12045, 222048, 348524,
    125529, 61585, 115458, 129531, 294017, 64794, 1585, 147223, 101087, 70835, 112539, 28110,
    70569, 63214, 94790, 44117, 205737, 12957, 277938, 131872, 317683, 18009, 244088, 144126,
    317731, 85388, 149996, 365594, 118348, 313238, 339198, 59424, 173808]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, -8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [48103, 267824, 93908, 26593, 93933, 37538, 48124, 45156, 157734, 160684, 34366, 97, 93972,
    157822, 93953, 52703, 242103, 104176, 169439, 298996, 142039, 37677, 124451, 69998, 10481,
    208, 103073, 94118, 34927, 272006, 48458, 301772, 291473, 94437, 150491, 409, 27208, 348596,
    235466, 125529, 68247, 53612, 222587, 185731, 125491, 447, 125196, 221078, 107044, 125510,
    123075, 169474, 248844, 176845, 63991, 129531, 115390, 53442, 175755, 45298, 115842, 79556,
    208522, 267994, 94291, 391, 330334, 39306, 266368, 64527, 293466, 115458, 42723, 290976,
    28110, 39066, 62256, 308862, 46081, 1172, 80400, 71013, 80439, 49962, 12045, 63214, 303667,
    321363, 293942, 68486, 150798, 1265, 294047, 147223, 70505, 101073, 112539, 196126, 198159,
    61724, 115809, 70722, 104623, 127393, 136523, 44117, 46736, 136961, 28783, 36134, 95753,
    107340, 294474, 348524, 162265, 15250, 392920, 45282, 128726, 266635, 108801, 95246, 210951,
    1214, 317749, 312868, 321274, 304128, 208860, 286901, 140093, 69416, 205737, 404018, 12957,
    38256, 217799, 108928, 2250, 329645, 169742, 50081, 262333, 95595, 167415, 179458, 229913,
    5368, 270175, 211971, 317683, 50793, 111932, 181448, 105558, 381019, 164298, 322022, 244088,
    267073, 16998, 4534, 4667, 301952, 144126, 166397, 221113, 273511, 348533, 30334, 227968,
    179115, 14650, 97095, 206796, 208295, 206134, 317731, 85388, 196682, 147905, 198802, 44918,
    237371, 5741, 171688, 320257, 320502, 295980, 357570, 318474, 352988, 321007, 173612, 366147,
    90016, 240079, 22974, 359827, 173808, 340733, 393211, 353238, 76979, 369239, 432916, 38675,
    396433, 401592, 91269, 321825]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [69612, 43564, 69650, 48831, 166779, 27315, 103179, 150404, 150594, 1021, 150551, 34414, 27013,
    142109, 79505, 338060, 615, 95617, 335550, 115790, 111855, 101092, 272173, 311060, 294273,
    255542, 95808, 72986, 303165, 44221, 168581, 355316, 16558, 43155, 179507, 97951, 260278,
    126021, 252928, 429981, 202484, 259472]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, -8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [69612, 43564, 43580, 45346, 43854, 69896, 150404, 10219, 70376, 78963, 254328, 1704, 79505,
    615, 95617, 128748, 335550, 319446, 44221, 150265, 161300, 112155, 115790, 11057, 111855,
    272173, 1693, 101259, 130123, 200832, 222391, 223340, 163461, 240763, 72543, 126021, 321460,
    177524]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, -8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [27254, 43580, 9997, 43564, 69650, 166779, 189, 10219, 43854, 150265, 94047, 311060, 284593,
    269892, 300300, 142109, 40557, 1704, 128748, 82060, 211965, 115402, 61585, 287964, 199456,
    115790, 1585, 71068, 11057, 63682, 193466, 272173, 1693, 294273, 82017, 44221, 97951, 18009,
    240763, 4504, 257385, 384040, 269325, 364920]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, -8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [69612, 27254, 69650, 43580, 48831, 27315, 166779, 43854, 94047, 103179, 79010, 1704, 142109,
    79505, 27890, 1021, 615, 1585, 71068, 111855, 272173, 1693, 311060, 294273, 236518, 82056,
    13110, 72986, 303165, 44221, 211965, 97937, 83964, 400733, 245795, 176461, 257385, 259472,
    23526, 384040]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, -8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R07.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (3,3,5) (7,-8,7) (1,0,1) R07.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (3,3,5) (7,-8,5) (1,0,1) R07.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (3,3,5) (5,-8,5) (1,0,1) R07.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (3,3,5) (5,-8,7) (1,0,1) R07.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-4,3) (1,0,1) R07.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (3,3,5) (7,-8,3) (1,0,1) R07.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (3,3,5) (7,-8,1) (1,0,1) R07.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (3,3,5) (5,-8,1) (1,0,1) R07.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (3,3,5) (5,-8,3) (1,0,1) R07.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-4,1) (1,0,1) R07.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-8,3) (1,0,1) R07.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-8,1) (1,0,1) R07.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-8,1) (1,0,1) R07.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-8,3) (1,0,1) R07.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-4,1) (1,0,1) R07.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-8,7) (1,0,1) R07.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-8,5) (1,0,1) R07.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-8,5) (1,0,1) R07.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-8,7) (1,0,1) R07.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-4,3) (1,0,1) R07.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (3,3,5) (7,-8,-1) (1,0,1) R07.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (3,3,5) (7,-8,-3) (1,0,1) R07.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (3,3,5) (5,-8,-3) (1,0,1) R07.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (3,3,5) (5,-8,-1) (1,0,1) R07.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-4,-1) (1,0,1) R07.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (3,3,5) (7,-8,-5) (1,0,1) R07.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (3,3,5) (7,-8,-7) (1,0,1) R07.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (3,3,5) (5,-8,-7) (1,0,1) R07.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (3,3,5) (5,-8,-5) (1,0,1) R07.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-4,-3) (1,0,1) R07.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-8,-5) (1,0,1) R07.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-8,-7) (1,0,1) R07.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-8,-7) (1,0,1) R07.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-8,-5) (1,0,1) R07.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-4,-3) (1,0,1) R07.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-8,-1) (1,0,1) R07.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-8,-3) (1,0,1) R07.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-8,-3) (1,0,1) R07.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-8,-1) (1,0,1) R07.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-4,-1) (1,0,1) R07.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-2,-1) (1,0,1) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-8,-1) (1,0,1) R07.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-8,-3) (1,0,1) R07.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-8,-3) (1,0,1) R07.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-8,-1) (1,0,1) R07.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-4,-1) (1,0,1) R07.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-8,-5) (1,0,1) R07.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-8,-7) (1,0,1) R07.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-8,-7) (1,0,1) R07.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-8,-5) (1,0,1) R07.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-4,-3) (1,0,1) R07.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,-8,-5) (1,0,1) R07.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,-8,-7) (1,0,1) R07.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,-8,-7) (1,0,1) R07.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,-8,-5) (1,0,1) R07.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-4,-3) (1,0,1) R07.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,-8,-1) (1,0,1) R07.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,-8,-3) (1,0,1) R07.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,-8,-3) (1,0,1) R07.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,-8,-1) (1,0,1) R07.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-4,-1) (1,0,1) R07.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-2,-1) (1,0,1) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-8,7) (1,0,1) R07.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-8,5) (1,0,1) R07.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-8,5) (1,0,1) R07.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-8,7) (1,0,1) R07.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-4,3) (1,0,1) R07.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-8,3) (1,0,1) R07.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-8,1) (1,0,1) R07.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-8,1) (1,0,1) R07.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-8,3) (1,0,1) R07.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-4,1) (1,0,1) R07.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,-8,3) (1,0,1) R07.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,-8,1) (1,0,1) R07.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,-8,1) (1,0,1) R07.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,-8,3) (1,0,1) R07.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-4,1) (1,0,1) R07.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,-8,7) (1,0,1) R07.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,-8,5) (1,0,1) R07.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,-8,5) (1,0,1) R07.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,-8,7) (1,0,1) R07.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-4,3) (1,0,1) R07.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (3,3,5) (0,-1,0) (1,0,1) R07.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (3,3,5) (0,-1,0) (1,0,1) R07.union 0 :=
  done0

end Sun273568.Quad.Geo8.R07.NegY
