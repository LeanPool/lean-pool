/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R08Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R08.PosY
/-- Packed bitset 0 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask0 : Nat := sunMask% [
  "ffffff9f999fffffffdf9999888888af8cc9ccfdce8a8888g12/afabeb88998d8f88d8888c8fffffffcfec",
  "efaabfab8a8c8f8b888888aa88eeeeeebffbbbaaeffbbbbbbbaafaaaafaaefffffffeeeefefaafaaffffff",
  "efeffeaafbaebfbbfbefeeefffffffeeefefaaaeafeaaaafeffefefbbbbbffbbfbfffffffffafaffbbfbff",
  "aafaffaafafffffeffaefag20/bbffffaafaffag11/eeffffaefffffaffffaafeffaafaaabafaff99f9f8c",
  "cf89999f988f8fc8f8cfcecfdfe88c8f8c88ff8ffffffafaffa9899fc8c88ffcccdfffffffffcccffbaaef",
  "bfa88ff8b88f888a8f8eaaaaf9ff99f88ffffd9999f88888fff88ffccfdcf898c8feaafafffffffbfbbbfa",
  "abfaffc88cf888c8fffffffcdccefaaaeaf8a88df99b99f88888feaaaaaffbbfbc8c8f8d99d99f88f89cf8",
  "8c8ccfdcec8f888c88f88ffffffffabbaeabfaedd99d9g12/ddddffeaafabda888fcbc888eaabaaafbffa9",
  "f99ff88d8fa999bfb8898fe9f99fbccfdfe8898fac89ffaffffffafbffaffffff9fdafa889cffffffffccd",
  "cffaabefb8e98fff998faffffffbaaefa9f999998c8f8999d99f88888dfccccdcfdcf988888faafaafffff",
  "fbfabaf9899feffffff999d9fffffffdcecefffffff9a888fffffffd8988aaaaaaabfffbbabeafaffffffa",
  "eaeaaafabfaeeffeeaaaaaafbffbbffffffafabaabbbbbfffffffafeebfffffffefeeffaaeeabbaaaafaba",
  "eaaababaabfebea9f9bf9aefbfaff9bdd8c8bc8af8bc8ccfffe9dfbd9g12/afabeb8c9bcc8cfbf8g13/eef",
  "efaeafef9e8bff8d8bc88e8bc8aaeafa9fd999f8cff999d9f988ca88cfcefcffffffc8f8a8c9cfa8ffffff",
  "afefaac8f9ac8cc8f988cc8fffffffccccefffffff8ac8affdcccc88f889faeafaffffffaaebfabfbbfbaa",
  "aafeafaffaeefffeaaaafaeaaffaffffffafabfaeffffeaeaafafaaeffffffffeeeeffafaefbaeeaffabfa",
  "faaafafafbfbbbbffbbbaafffaffffffaafaaaaffaefefffeeaefeaag18/aafbaeaefeeaaafeafffffffee",
  "feefaafeebeeffefffffffeefaaafeeeeedfdddddcccfcffffffdeccfcdfccfffcfdfeddcccedccfccffff",
  "ffffefefddddddfffffffccccfffffffdccceffeeeeffecfcfdfccccfeefeefafeaadffd9bfdfdffd9fd9b",
  "cbfc8acffcfafcfdceccfc8ed9ff9bffffffefffaac8fd8eccfccaecfccfffffffccfcefeafeabdbfd9ff9",
  "fc8fcafc8aeeaaaabfbbbbaeeafabfbbbbaefaafafaaeaeeffeebfbbbbg12/efefeeaebbaebffbfbaefeag",
  "13/aeaeafaeaaafafaeaaeeaaabaaafaafffbbfccccfcdddfdd8c88c98ff8f8ccfdcecccdccd88f88fffff",
  "fafabaafc998c8e8ff8cccccfffffffcccfefaaaeab8a888ff988a8888888aaabfa9f99f999d9f9999ff9f",
  "fffff8f88ffccfdffccecfcc8afffffffffafabfa98f9fc8c88f88a8cffffffffccccffaaaefbffffff898",
  "8f88c89f8eeaaaadff999d9c8f8d999d9ffffffcf88c8effdfec8cc88g12/efabaacf99ffffffffc88c8g1",
  "3/eaaeabdbbf9fefeeefc88888ebaffaffbfbbeafffafbbfbbeaafbfffbffbffffffeaafaaeaafaeg12/ea",
  "bfeeffffffeaafafffffffefefefeaafabeaafaffbbfaafaafaafffffffff9b9bafafabbbbbbg12/ccfdee",
  "8898a8c89fa8ffffffafbffacedfec8c98e8899cafffffffccdcefaabeabcedfef999aa8f89ae8ffffffbf",
  "bbfbbffbfbffffffbfbbbbffbbfbffffffbffbbbg12/bfbbbbg12/bfbfbg13/bfffbfffffffbfbbbbbfbbb",
  "baffbaa9f99f9aafbfe999999aabbaa8ffbccffffff9b9999ccdfccffffffafbbbaabbfae8cf9c8g12/ccf",
  "deffbbfbb8a998f999988g12/bf9d9bf8d8fa99999fffffff9f99dbccfdee88988bc88f8affffffafabaac",
  "cdfce8fc8ca8ffc8fffffffccfcefffffff8a888f8b888a98888baaaeaag12/b9f9b9ad888aaf88c8ecfdf",
  "eafc888e88f98ffffffefffeea8f9ceac88d8a88c8fffffffeeeeefaaaeabba888fedcccca8f888afbabaf",
  "fffffc8daf9999999f898888f98c8fcfdcf889888eabfaag12/a89f8cffffffaabfafffffffecdcefabffa",
  "b8e988f899a98ccb888eafefa9ff9ff8af8f8bff9f98afcf89ff9f9cefdfe9bf9f9cefff8ffffffbffbfaf",
  "fffff8ff8f88ag10/defcffaafefbaff8ffabfafa8af8f8bafafb9fb9f99ce8fa9b99f998aff89f8fffdcf",
  "dfe9888fad9ag11/abfab8f9fcfffffff88cfffffffffeeefffaaefb9eacffddccfc98f8f9aaaeaa9fdd99",
  "a8ccf9999fd9889cc88f8cc8ecfdce888c88c88f88ffffffafaffaf8fd9c8c8cc8898f8g19/8a8caf8b8c8",
  "88c8d88aaafba9f9f9988cffc999f99888f888fcfc8cfffce888f89cf8f88ffffffafafaf889f8c8fcfcff",
  "a8fffffffffcccfefeaafabca8f8f99df99f99fd9"]

/-- Packed bitset 1 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask1 : Nat := sunMask% [
  "ffffff9f999fffffff9f99998888888f88c9ccfdce888888g12/afabab88998d8f88d8888c8fffffffcfcc",
  "efaaaeab8a888f898888888888eeeeeebfbbbbaaeffbbbbbbbaafaaaafaaefffffffeeeefefaafaaffffff",
  "efeffeaafbaebfbbfbeeeeefffffffeeeeefaaaeabaaaaafeffefebbbbbbffbbfbffffffffeafaffbbfbff",
  "aafaffaafafffffeffaafag20/bbffffaafaffag11/eeffffaefffffaffffaafaffaafaaaaafaff99f9f8c",
  "8f89999f988f8f88f88f8ccfdfe8888f8c88ff8ffffffafaffa8899fc8c88ffccccfffffffffcccffaaaef",
  "bfa88ff8988f88888f8aaaaaf9ff99f88ffff99999f88888fff88ffccfdcf88888feaafafffffffbfbbbfa",
  "abfaffc88cf888c8fffffffccccefaaaeaf8a889f99999f88888feaaaaaffbbfbc8c8f8d99999f88f89cf8",
  "8c8ccfdcec8f888c88f88ffffffefabbaeabfaedd99d9g12/ddddffeaafabca888fc98888eaaaaaafbffa9",
  "f99fb88d8fa9999fb8898fa9f99fbccfdfe8898fac89ffaffffffafbbfaffffff8f98fa889cffffffffccd",
  "cffaabefb8a98fff998faffffffbaaafa9f999998c8f8999999f88888dfccccdcfdcf988888faafaafffff",
  "fbfabaf9899fcffffff999d9fffffffdcccefffffff9a888fffffff988888aaaaaabffbbbaaeafaffffffa",
  "aaaaaafaafaeeffeeaaaaaafbbfbbffffffafabaabbbbbfffffffafaebfffffffefeeffaaaeabaaaaafaba",
  "aaaaaaaaaaeabea9f9bd9aefbfafd9bd98c8bc88f8bc8ccfffe9dfbd9g12/afabeb8c9bcc8cfbf8g13/eef",
  "efaeafeb8e8bff8d8bc88c8bc8aaeafa9fd999f8cff999d9f988c888cfccfcffffff88f888c8cf88ffffff",
  "afebaa88d98c8cc8f988cc8fffffffccccefffffff8ac88ffdcccc88f889faaafaffffffaaeafabfbbfbaa",
  "aafaafaffaeefffeaaaafaeaaffaffffffafabfaeefffeaeaafafaaeffffffffeeeeffafaefbaaaaffabfa",
  "faaafafafbfbbbbffbbbaafffaffffffaafaaaaffaefeeffeeaafaaag18/aafbaeaefaeaaafeafffffffee",
  "feefaafeabeeffefffffffaafaaafeeeeedfdddddcccfcffffffdcccfcdfccffdcfdfedcccccdccfccffff",
  "ffffefefddddddfffffffccccfffffffdccceffeeeeffecfcfddccccfeefeefafeaadffd9bf9fdfbd9fd9b",
  "c8fc8acffcfafcfdcec8fc8ad9ff9bffffffefffaac8fd8eccfccaccfccfffffffccfcefeafeabdbfd9ff9",
  "fc8fc8fc8aaeaaaabfbbbbaeeafabfbbbbaefaafafaaeaeeffeebfbbbbg12/efefeeaebbaebffbfbaefeag",
  "13/aeaeafaeaaafafaaaaaeaaabaaafaafffbbfccccfcdddfdd8888898ff8f8ccfdceccccccc88f88fffff",
  "fafabaaf8998c8c8ff8cccccfffffffcccfefaaaeab8a888ff98888888888aaaafa9f99f999d9f9999ff9f",
  "fffff8f88ffccfdffccccfcc88fffffffffafabfa88f9fc8c88f8888cffffffffccccffaaaefbffffff898",
  "8f88889f8eaaaaadff999c8c8f8d99999ffffffcf88c8cffdfec88888g12/efabaacf99ffffffffc88c8g1",
  "3/eaaeabdb9f9fefeeefc88888eaaffaffbfbbeafffafbbfbbeaafbfffbffbffffffeaafaaeaafaag12/ea",
  "bfaeffffffeaafafffffffefefefeaafabeaafaffbafaafaafaafffffffff9b9aafafabbbbbbg12/ccfdee",
  "8898a8c89fa8ffffffafbffaccdfec8c98e8889cafffffffccdcefaabeabcedfef8998a8f898a8ffffffbf",
  "bbbbbffbfbffffffbfbbbbbfbbfbffffffbffbbbg12/bfbbbbg12/bfbfbg13/bfbfbfffffffbfbbbbbfbbb",
  "baffbaa9f99f9aafbfa999999aabbaa8ff9c8ffffff999999ccdfccffffffafbbbaaabfae8cf9c8g12/ccf",
  "deffbbfbb8a998f899988g12/9f999bf8c8fa99999bffffff9f99dbccfdce88888bc88f8affffffafabaac",
  "cdfce8f88ca8ffc8fffffffccfcefffffff8a888f89888a88888baaaaaag12/b9f999a88888af88c8ecfdf",
  "eaf8888e88f98ffffffefefeea8f98cac88d8a88c8fffffffeeeeefaaaeabaa888fedcccca8f888afbabaf",
  "fffff88d8f9999999f898888f98c8fcfdcf889888eabfaag12/889f8cffffffaabfafffffffccdcefaaffa",
  "b8a988f899898889888aafafa9ff9ff8af8f89bf9f98af8f89ff9f9cefdfe9bf9f9cafff8ffffffaffbfaf",
  "fffff8ef8f88ag10/cefcffaafefb8ff8ffabfafa8af8f8bafafb9f99f998c8f89999f9988ff89f8fffdcf",
  "dfe9888f8d88g11/abfa98f9fcfffffff88cfffffffffeeefffaaefb9a88ffddccfc98f8f9aaaeaa9f9d99",
  "88ccf9999f99888c888f8cc8ccfdce888c88c88f88ffffffafaffaf8fd9c8c8cc8888f8g19/8a8c8f898c8",
  "8888d88aaafba9f9f9988cff8999f99888f888f8fc8cfffce888f89cf8f88ffffffafafaf889f8c8f8fcff",
  "88fffffffffcccfefaaafab8a8f8f999f99f99f99"]

/-- Packed bitset 2 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask2 : Nat := sunMask% [
  "ffffffbfffbg13/eaafafafefebeeffffeaaffbg12/afafefabbfefffbffbbfffafffffffefffefeabfebg",
  "24/bffbbfbbffffbfffbfaffaafaffaefffffffeeeefffebfffffffffefeg11/bbffffeeffffffffefffef",
  "bfaeaffaabg143/9fffcfcff99f9ffaafeff8ffcffecffffccfcg14/afffff9bf9fffcf8ffdcg11/cfcffb",
  "afefffffcg143/bffcfdcfdg18/ddffdfecfcdfffdfa9ffffffffebfbebffaffdd9d9g12/ddddffeaffabd",
  "ad8g20/dfdfffc9fefb999ffbeffeff9ffbfbcdffffc99afbcd9fffffffffafbffbfffffffffafbff9efff",
  "fffffcddeffafbefbcg23/9f99dfffffff999dd9ffffffdfeecdddfdfff888e9febfebffffffbfabef9bf9",
  "ffffffffd99ddfffffffdcfcefffffffdb99g26/bg11/aebeefffffffeeffffefaaeg13/affbefbbbbg20/",
  "effeffbffeeffaaeg22/dffdfffffbffdfddfffffffffbfbg26/bbfbffbbdg33/9g21/9fd9d9f9dffdffff",
  "ffafeafbcfeeffffffffc8f8a9cddfa9ffffffafefabdfffadfdd9f999ff9fffffffdcdcefffffffcfe9g2",
  "6/aafffbbffbfbaabfffffffffeeffffeabafbg12/afbbfbeffffffebafbfabeffffffffeffefffffeffee",
  "fbg20/bffbbbg12/aafeafefffffeffffffefefbg18/abfbaffffeebbafeg14/bafefbeeg22/dfdddddccc",
  "fdfffffffeeefffffdfffdffffddefcfdcdfedffffffffefefdfddddfffffffccccfffffffdcdceffeefeg",
  "25/dffdfbffffffdbfffbffffffcffcfbfefdffcffcffdffffbg12/cbfdfffefcfffffcffffffffeffeffe",
  "ffefbdbfdg20/bffbbfffffffbfbbbbaefaafbfeeebeeffffffbbbbg14/efefafbbaffffbfbfeffag13/ae",
  "aeafeeaag23/bbffeg11/ebaebfffafbfffffffeffeffebfabffffffffbfabffffeffebffbfffeg12/effe",
  "beabfafbg20/dfb9ff9dfdff99bfffffffff8fe9ffcefdffffffffccg10/afabfffffffffdb8ff9eacffff",
  "ffffcefcffeg32/99fffccf9fb9ff9ffffffffe8cffffdfffecc89g14/efefff9dfffffffffe8ccg14/eef",
  "effbbg27/ebfffbffbfbbebafbffffffbffffffefafabefbg28/bafafffffffefffffefefeffbbg24/9f9b",
  "afefbbbbffbg18/ccfcedg25/cbce999bcefffffffcefcefaebefbceg28/bffffbg17/bfffffffffbbbg16",
  "/bbg12/bfbg15/bg29/9fb9f9aeffffddddddffffff8ffbcdffffffdf999fccdfedg12/afbfaffcf9f9g12",
  "/ccfdefffbfbbceb9g152/b9fff9afaffbefeffdecffffffcff9ec9ff9g13/bfffffc9ffdg12/eeffffaba",
  "ffbfa8g30/ef9bffbbbfffeaffff8fbfffddfcffaa9eg41/effcefbfffabcffcg146/bfffffbf9dfffffff",
  "fbffffffdfdfffd9dfffdbg11/bfffbffdfffffffffdfdg16/bfffffbg21/9fdfbbfffcff999ffbffffff8",
  "fecebeeffffddccffcc9febffffffefeffffbfdbffc9ceb9bcfag19/da8dg134/"]

/-- Packed bitset 3 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask3 : Nat := sunMask% [
  "g30/bg29/bfffffbfbfffffbfffbfffbg14/bbg39/bfffbfffffffbg19/bg23/bg28/bbg144/dfffcfcffb",
  "bfdffffffffaffcg26/efffffbbfdfffffcfffcg11/cfcffbafffffffcg146/cfdefdg22/dfffffffffdfa",
  "bg11/bffffffffdfdg13/dfdfffefffabdedeg22/dfffedffffbb9g27/ed9fffffffffag19/9g11/dfffef",
  "ffffeg26/dfffffffffb9ddg11/eg25/bfffef9bg10/df9ddg103/bg29/bfffffffaeg22/dffdffffffffd",
  "fdg47/dg33/dg21/dg10/dg12/cg21/abffffffbfffabg12/9fffdfffffffdfffefffffffcg29/eeffffbg",
  "41/affffbeffffffebffffabeg11/effffffffeeg46/eg35/afffbg26/afffbg26/dffdddccg32/dddfeg1",
  "1/eg14/dcfdffffffffddcefffefeg38/bg13/dfbfffdg13/bg13/bfdfffffdfffffdg19/bfbfdg44/bffe",
  "ebg28/efag12/eg16/afefeffeeeg49/bg14/bfag11/abffffefffbg19/efffffbbg36/bg11/ag17/eg11/",
  "eg17/bg14/effeg32/dffffddfdff9g12/ddffffdg40/bddg21/bg27/efffffffbg14/bg12/eg30/bag15/",
  "efefffffbg26/9fefffffbg53/cffffd9g10/deffffeffffbceg96/bg15/bg29/dfbdg20/dg18/ddg17/bf",
  "fffdfdg14/dffdffffffffdfbdg153/bg10/eg17/ec9g16/bfffffe9g16/effffabbffbfa8g33/bg14/dff",
  "fffddg52/dffbffffffffdg154/ddffffffffbffffffffdfffffffffdbg15/bffdfffffffffdfdg16/bg27",
  "/dffffffffcff9f9fffffffffaffeebg12/cf9febffffffeffffffffdbfff9fff9fcfbg21/ag135/"]

/-- Packed bitset 4 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask4 : Nat := sunMask% [
  "ffffff9fff9g13/bfbfbfbfffdg25/bfbfff999fddbf9fdf999f9g14/bbfbg25/bfffbfefffffbbffbfabf",
  "fefaffeeg14/bbfafffffffeg19/eeg14/baaeaffaag144/dffffffff9bfdffffffff8ffcfffcg22/affff",
  "fb9fdffacfcfffdg11/cfcffbafefffffcg136/bffbffbfffcfcefddf9f99ffffabfffffffdffdffffffff",
  "f9fa9ffffffffbffbffbffffddfdg19/efffabdeceg26/efdfffbb9fffeg23/e9bfffffffffafbffbfffff",
  "fbfffffbbbg15/efffffeg17/bfbffbbf9d9bffffffff9d9bfffffffffeeffffdfffffffffabfafffffffb",
  "fbfaf9bg10/9f9ddg19/9b9dg14/bffffbffffbbefeeffffffffafbffbaffffbfeg11/bfffbffffffeffff",
  "fbbg28/afeeabfaaeg22/dffdffffffffdfdg41/efffffcdg19/efffffeefeffecg20/b9fffbfffdffddfd",
  "ff9afffebcg17/cfdfadffffffbfffabffffffafffff9fff8g19/cg18/bfffbffffffeg11/ebbg10/eg10/",
  "eabfffffffffefbffbefffffeebffffabeg11/efffffefbeeg17/bg10/eg11/abfffbafffeg31/afffafbg",
  "23/aafefbg24/dfdddfffccg14/dffffffdg10/dedfeg11/eg14/ccfcffffffffcfcfffeeeeg147/bfbfff",
  "ffffbfbfbbffffffaffeebfeg22/efffefafffffbffffffefeag13/aeaeafbeaeg14/bfbffbffffffefeg1",
  "1/afebeffefbg14/bfabffffffafffabffbfbfafbg21/affeabag139/bffbfffd9fffccfdff9dd9fffffff",
  "ffccffffdg24/efff9dg10/ac8g15/afabffbg16/bbg19/bbffeffffffffbg12/ebffag13/efffefffffff",
  "fbag16/bafabebag24/df9ffffffbbfffbg48/acfcff99fcfffffffffefcffabfefbceg22/bffffbg12/bf",
  "bffbg30/bfffbg13/bfbfbg13/bg23/bfffff9f9dffffffffbbbfffffffffdg18/dg12/bfffbbbfffbdfdg",
  "17/dfffbbfff9bbdg134/bbbffbg12/bbffbdefafbffffffffeg10/e89g15/affffffedfdg14/effffaaaf",
  "bbfa8g264/dg10/ddg15/efdfffffffffbbg11/bffffffdfffffffffa8cg15/aaefffeeg15/bfbffbdffff",
  "fefccff9fbffbafffefeffeeg13/cf9febffffffafbffbfffdffff9fef9f8g23/bg135/"]

/-- Packed bitset 5 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask5 : Nat := sunMask% [
  "ffffff9fff9g15/bfbg33/bfffdfdfddbfbfffbfbfbg286/dg27/cg22/bffffffffdfffefeg29/eg136/bf",
  "fbffbg19/bbg20/9fb9g11/bffbg75/eg23/ebbfffffffffafbffbffffffbffffffbbg39/bfbffbff9ddbg",
  "27/dfffffffffabfefffffffbfbffffbg10/bfbg63/bg12/eg11/bfffbg12/bbg37/eg118/eg21/9fffbg1",
  "3/affffbg18/cffffdffffffbfffafffffffbg29/eg18/bg23/bbg21/eag10/efbffbg13/efeg166/ddg27",
  "/dg10/dfdg226/eg26/eg14/effeg21/ag15/bfbffbg20/ag23/bfabffffffafffabffbfffafbg170/bg75",
  "/eag39/bg23/eg21/eg53/efag24/dfbg60/aefefffbfeg398/bbbffbg18/efeg10/eg10/ecg16/bffffff",
  "eg30/ag292/efdfffffffffbg12/bffffffdg10/bg45/dg41/df9febffffffbfbffbfffdffffffffbg25/b",
  "g135/"]

/-- Packed bitset 6 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask6 : Nat := sunMask% [
  "g10/bg15/bfbfbg29/bfffffbfbfffbfbfffbfffbg286/dffffffffbbfdffffffffaffcg26/effffffffdf",
  "ffffcfffdg11/cfcg11/dg139/bffffffdfdffdg32/dfbbg11/bffffffffdfdg25/dfdg27/efffffbb9fff",
  "eg23/e9bfffffffffag11/bfffffffbg21/eg17/bfbffbff9ddbffffffff9ddg37/bfffef9bg10/df9ddg3",
  "7/bg11/efeeffffffffafbg39/bg37/eeg22/dffdffffffffdfdg41/efffffcdg32/cg21/dg10/ddfffffa",
  "ffffbcg21/afffffffbfffabffffffbfffff9fff9g19/cg41/ebbg33/effffbeffffffebffffabeg11/eff",
  "ffffffeeg40/abfffbeg35/afffbfbg55/dddfffcdg32/dfdfeg11/eg14/dcfcffffffffdfdg179/eg30/e",
  "g14/effeg20/eeeg26/eg13/bfebeffeg16/bfafffffffefffabffbfbfefbg175/bfffeeffffbg12/eg30/",
  "efffbg11/aeeg21/bg17/bg23/eg21/ebg16/eg12/bag23/bg24/df9fffffffbg52/ecfdffd9fdffffffff",
  "fefdffffffffceg27/bg12/bfbffbg34/bg13/bfffbg37/bfffffdf9dffffffffbbbfffffffffdg18/dg16",
  "/bfbfffbdfdg17/dffffffff9bbdg134/bfbffbg13/bffffffag21/e89g15/afffffffdg16/eg11/a8g264",
  "/dg29/dfffffffffbg19/dg11/dg44/dffffffffcffffbg12/eg14/df9febffffffbffffbfffdffff9fff9",
  "f8g23/bg135/"]

/-- Packed bitset 7 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask7 : Nat := sunMask% [
  "ffffffdfff9g23/dg31/dfdfddff9fdg292/dffffffffbg11/affcfffcg22/effffffdfdfffffcfffdg25/",
  "dg136/bffbffbfffdfdffddf9f9dfffffbg20/9fbbg11/bffbfffffdfdg25/dfdg27/efdfffbf9fffeg23/",
  "efbfffffffffaffffbffffffbfffffbfbg21/eg17/bfbffbff9d9bffffffff9f9g10/eg26/bfffeffbg10/",
  "dfbddg49/efeeffffffffafbfffag73/eeg22/dffdffffffffdfdg47/ddg32/cg20/bdfffbffffffddffff",
  "faffffbcg21/afffffffbfffafffffffafffffbfff8g19/cg18/bfffbg19/bg22/efbfffffffffeffffbff",
  "ffffeebffffafeg50/eg11/afffffag35/bfffbfbg56/dfffffdg32/dg33/dg177/bg12/efffeg26/eg14/",
  "efeeg21/aeg26/efeg11/affbeffeg16/bfafffffffefffabffbfffefbg179/eeg17/eg47/eag38/bbg23/",
  "eg21/eg53/efag24/df9ffffffbg53/acfdfff9fdg49/bg12/bfbffbg34/bg17/bg37/bfffffdf9dg20/dg",
  "35/bfbfffbdfdg26/9fbdg134/bfbffbg16/bfffafbg19/efbg15/bfffffffffdg27/ag335/bg39/bfbffb",
  "dffffffffcffffbfffbffffffffeg14/df9febffffffbffffbfffdffffffff9feg23/bg135/"]

/-- Packed bitset 8 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask8 : Nat := sunMask% [
  "1bffaf0b22f44f44ef4b24bdffffff0b2ff4cfccee9bf9bdffffff0f00a42bf6a6af00affb08f4fbf0af0f",
  "0fa62b6fa68b8dac2bf0a5ffffff0b62af294f8f092fff4d5fcf291f8fffffff091fcf2f1f8f6f7fef1dff",
  "8f2f2fef2bffff991f9ff90fef7d4fcfcd8f8f2b2faf890f8f2bff8fffffff6dffcf0d4f8f0926f04d44cf",
  "092f83fffffffbffee2f32a20b1188ffffff8dc8a92bf6a2bb22a2ff08e039128fff20802b2fa20901803b",
  "1191ffffff4d44c44d4feff92ff04d4fef090fa1ffffff0f0fef0f4fa24b1faf0dffa20f0fa02bffa2898f",
  "a8f91ff3390faf1d1fb13b3fb3090fa02b0fa1ffffff095fa0ffdf9fbbbbf9ffffff3b359g13/7f55d7fff",
  "fff3ff1933f11f53bf3bfbb1191fb19f1bb9f9f7f51913bbff33b1f9f3b1191ffffff7f5fd51b4faf0b22f",
  "f4f44cf2b2fafffffff0b2fc00f2f820b10980ff8821f02a02bf2a28b0f80fb08e03b008f0f00803b3fb30",
  "bf580eb8889ffffff1b51994dffcfffffff4d54cf0f04f1ffffff0f8fc00f2882ffffff0df0a20f00af2bf",
  "2bf898f80f988e0bf008f8d01802b6fa289a9886f4fc5g12/3bff9ff9f3ff6df4cf29ef89ffffff3ddfd92",
  "fef8a2bd0f92df48a2fe2fa7ffeefb9d199ffcae839c0afafc088abefaa29c1882fcf89ffffff29c098095",
  "f8f0d33f0g18/295fc08f9c8a2f32aa2df0f20d10a82bf2a2895180fff9f0f9109f0d30802b3fa219118f2",
  "f1081ffffff0bf08809cf8f19a3f04dc4ef898c89ffffff2bafe2ff80a2cfd4cc0df082g12/898880f988e",
  "039cf8f3fe2a2fbafa2ffffff3ba2affffffff9c0806fffef2b22ffff6fef2b26afffffff2b3fef2f22af3",
  "b33ffbffaafafa2af3bf2afeff6effbaaef7ff7ff2f22af2b2fff2b23af2b22bfffffff6ff6ef195fdf292",
  "3f2fdddcf89adcfffffff2b2ff28f89ca0b11caffffffcd89ea2bf3e28941f6f9f9e2f989cf0d01d23b3ff",
  "31901d2g12/0949c22f6fffffffff6f67efaf66efffffff2f6ffaffffffef76fe2ff3ef2f63ea7ff2faafe",
  "2eaff6aeaffffffafeeea2f6fea2f63fa2f62ebffffff2f63ea6b6fff2b22f26f66ef2b26b7g12/2f22a6a",
  "bffae2ff3a22f22e62bf2a6bfaafafbfae23b3aff6fa2a6abafaa2b23a22b2fa3ffffff2f63a20f4fff0ff",
  "2f04f4dff0f0ff1ffffff0f0ff00f00f24f1ffc2ff0f20f00f02ff2f2fffffffff8f03f42ff0ff0f0afeff",
  "b0f81f42f00f3ffffff0f40f84dff9fffffffdd5fffff44d5ffffff094fd00f50920b50988df0962f63f22",
  "bf2b6f94f90f959f1f940df8d50922b6fb21f4190afc89dffffff09409f0d5fcf1d32f0cf54cf8f1481fff",
  "fff9f1fc0ff11c20f10888dfa8f0df6e02ff2affffffffd3ff03d10cf0d14806f3fa20d11902f1181fffff",
  "f0df0880bdfaf1b33f14f54ff0b14a9ffffff1bffe00f10a20b11a80ff0e64f54e47ff7e6fffffffb18e07",
  "f54ef8f98ae2b3ff2fffffffb10afffffff0bf0f09dffff39f3f1ffffff19f59fffffff19ffd51ff193fbf",
  "3bb7ff3b33ff7f33bf3bf99f999f9f9f13bf19ffffffffbffb319ff913ff191ffffff5df5df494f8f492ff",
  "8cf4fcf490ff9ffffff690fc84f0f8a4b1f8f4dff8afd0fa86ffffec98fa8f9ffe8fd4fcf4d1f886baffbf",
  "fffff7b1ff9ffffff4d4ffc0b6fcf0926f0fd64cf092f81ffffff0b2fef0fa4c20b34c84df4c61d34a02bf",
  "ff2fd64c4f92ce13924bf8df480ffffff0d25802b3481ffffff096480094faf09faf05f4cff29fcf1fffff",
  "ffd5fdffffaa20b188cfdf8c28d08a0affaa2898a80ffffffb9888f0d08812bfff2090b9ffb08a1ffffff0",
  "94880abffbf2b62f36f66ff6fe6f7ffffffeffffe2f62b23b73bf2ff2b22f62bf6ffff6eb62b2fb7afa3b6",
  "3bf7f77f72bffb22b63ba3f62b3ffffff2b6ab21f5f9f3933f95d7fff191591ffffff9d1fd13f33b31b119",
  "91df1f31d11b1fbf3b3991191ffffff7d55df1d1595bbbfbb1917913f1197ffffff1951d5fb4f9f4b32f2c",
  "fcccfeb8c89ffffff4b0fe04f44c65b1288fff2f24f00a06bfab2cb1080fb89e8fb40ff4f00c0ffffff4b0",
  "1806b1081ffffff4f44c4ffffff29f3f17df5df2ff6abffffff29ffd12ff0832bf0896df0832df0a1g13/9",
  "f8f939f88fadf8892bffa339f1812bf085ffffffedfc89g120/294fcff922ff6d4ccfa9058fffffff2f0fe",
  "f6f44cf2b128f2df08f6f46efabffafa9008fffffff39008f2d408fabafff6df5cf2b208fffffff294f8f0",
  "95f8f093af0g18/091fc0af988afb588cffffff1d39b16ffef689f880f918e03b188f4d18802b3fa2899f8",
  "8fb1881ffffff2b5882f96f8f6b22ff5d55df898c89g12/0f02820b12c80df4824d00b0g13/908e4ffffff",
  "0f08802b2faf8921802b2f89ffffff094084"]

/-- Packed bitset 9 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask9 : Nat := sunMask% [
  "bffaf0b22f44f44ef0b04a5ffffff0b0ff4cfccee9bf9bdffffff0f00a42bf2a68b00affb08e4fbf0af0f0",
  "fa42b2fa68b89ac2bf0a5ffffff0b40af094f8f092fff4d4fcf090f8fffffff090fcf0f0f8f6f7fef0dff8",
  "f2f2faf2bffff991f9ff90fef7d4fcf8d8f8f2b2faf090f8f2bff8fffffff4dffcf094f8f0922f04d44cf0",
  "90f81fffffffbffe22f22a20b1088ffffff8d88a82bf2a2ab22a2ff08e039008ffd00802b2fa20901803b1",
  "191ffffff4d44c44d4feff92ff04d4fef090fa1ffffff0f0fef0f0fa20b1faf0dffa20d0fa02bffa2898fa",
  "8f91ff1390faf1d1fb13b3fb3090fa02b0fa1ffffff094fa0bbdf9fbbbbf9ffffff3b159g13/7f55d7ffff",
  "ff3ff1933f11f13bf3bfbb1191fb19f1bb9f9f3f11913b3ff33b1f9f3b1191ffffff7f5fd50b4f8f0b22ff",
  "4f44cf2b2fafffffff0b0fc00f0f820b10880ff0820f00a02bf2a28b0f80fb08e03b008f0f00803b3fb30b",
  "f180ab8889ffffff1b51914dffcfffffff4d44cf0f04f1ffffff090fc00f0082ffffff0df0820d00af2bf2",
  "af890f80f908e03f008f0d00802b2fa28989886f4fc5g12/39df9ff9f3ff6df4cf29cf89ffffff39dfd92f",
  "cf8a2bd0f82df08a2fe2fa6ff6efb9d199ffc8e839c08f2dc088abefaa29c1882bcf89ffffff29c088095f",
  "8f0932f0g18/091fc08f988a2b32aa0df0f20d10a02bf2a2891080fff8f0f9108f0d10802b3fa209118f2b",
  "1081ffffff09f08009cf8f09a2f04dc4cf898c89ffffff2bafe2ff80824fd4cc0df082g12/898080f988e0",
  "398f8f2fa2a2fbafa2ffffff2ba2affffffff9c0806fffef2b22ffff6fef2b26afffffff2b2fef2f22af3b",
  "33ffaffaaf2f22af2bf2afeff6effb2aef7ff7ff2f22af2b2fff2b23af2b22afffffff6ff6ef195fdf0923",
  "f2fdcdcf898dcbffffff2b2fe28f89ca0b11caffffff8d89ea2bf3e28901f2f9f9e2b989cf0d01c23b3ff3",
  "0901c2g12/0941c22f6fffffffff6f66ef2f66efffffff2f6feaffffff6f76fe2ff2ef2f62ea2ff2faaf62",
  "eaff6aeaffffffafeaea2f6fea2f63ea2f62ebffffff2f62ea2b6fff2b22f26f66ef2b26a3g12/2f22a22b",
  "ffaa2ff2a22f22a22bf2a2abaafafbfae23b22ff2f22a2abafaa2b23a22b2fa3ffffff2b62a20f4fff0ff2",
  "f04f44ff0f0ff1ffffff0f0ff00f00f20f1ff80ff0f20f00f02ff2f2fffffffff8f03f00ff0ff0f0afaffa",
  "0f01f02f00f1ffffff0f40f009ff9fffffff5d5ffffd44d5ffffff094fd00f40920b50980df0922f62f22b",
  "f2b2f94f90f959f1f9409f0d40902b6fb20f4190abc899ffffff09409f0d5f8f0d32f04d54cf0d1481ffff",
  "ff0d1fc0ff10820f10888df88f0df0a02ff2affffffffd1fe03d108f0d10802f3fa20d11802f1081ffffff",
  "0df0800b5faf1b33f14f54ef0b14a1ffffff0bffe00f10a20b10a80ff0a24f54e46ff6e6fffffffb18e07f",
  "54ef8f98a82b3ff2fffffffb10afffffff0bf0f099ffff19f3f1ffffff19f59fffffff19ffd11ff193fbf3",
  "bb3ff3b33ff3b33bf3b399f999f9f9f139f19ffffffffbffb319ff913bf191ffffff5df5df494f8f492ff8",
  "4d4fcf490ff9ffffff490fc84f0f8a4b1f8f4dff8afd0fa86ffffec90f88f9ffe87d4fcf4d0f886b2ffaff",
  "ffff7b1ff9ffffff4d4fcc096f8f0926f0fd64cf092f81ffffff092fcf0f24820b34884df4c60d24a02bff",
  "f2fd64c4f92ce039248f0df480ffffff0925802b2481ffffff096480094f8f09faf04d4cff09fcf1ffffff",
  "fd5fdffff8820b1888fdf8820d08a02bfaa2890880ffffffb9888f0d08802bfff209098ffb0881ffffff09",
  "48802bffbf2b62f26f66ff6f66f7ffffffeffffe2f62b23b73bf2ff2b22f62bf6ffff6ab62b2fb6af23b62",
  "bf7f77f72bffb22b63b22b62b3ffffff2b62b21f5f9f1933f15d5fdf191591ffffff191fd13f33b31b1199",
  "1df1f31d11b1fbf3b3991191ffffff7d55df1d1191bbbfbb1911913f1191ffffff195191fb4f8f4b22f0cf",
  "cccfcb8c89ffffff4b0fc04f44c64b1088fff0f24f00a06bf2a2cb0080fb88e87b00ff4f0080ffffff4b01",
  "806b0081ffffff4f44c4ffffff29f2f17df5df2bf6a3ffffff29ffc12ff0832bf0892df0832df0a1g13/9f",
  "8f139f08fadf8892bffa329f1812bf081ffffffa9f889g120/294f8ff922ff6d44cf29048fffffff2f0fcf",
  "6f44cf2b108f2df08f6d44efabffafa9008fffffff39008f2d008fabafff6df5cf2b008fffffff294f8f09",
  "5f8f093af0g18/091fc08f988afb1888ffffff1d19b16ffee689f880f918e039188f0d18802b3fa2899f88",
  "fb1881ffffff095880f94f8f2b22ff5d55df898c89g12/0f00820b10880df0820d00a0g13/908e0ffffff0",
  "d00802b2faf0901802b0f81ffffff094080"]

/-- Packed bitset 10 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask10 : Nat := sunMask% [
  "ffffff6b6fffffffff7b3fffffffff2b6ff6efffeefbffbfffffff2f2fa6abffeeafafeffb2fffffffbf3f",
  "3fb7ab7fafabafaefbg22/6b2fff5f5fdf3f1fdfffffff9b5fdf6f5fcfefffff1fffff2f3fef2bffff9f9f",
  "9ffb0fff7f4fffff9f9f2b3fafbb0faf7bg143/bffffcdffff9bg10/0fffff4fffffcfffff1dg10/2bffff",
  "fbfffdffffff3fffff3ffffd7bffff6dffff6g24/bbg10/bbddg13/7f55dfffffff3ff5bfbf9fff7bf7bfb",
  "bff9ffb9dffbfbfbf7f559f3bbfff3b1fbf7b9dg20/7bbfff4fcccg13/5b7ff54f6fc6ef9f9f4fffa67f1b",
  "fd6bfaa6cb8f8cfb7bf7ff08bfffd99d7b7fbf6bffa4eb98fdg24/4dffff1f1fffffffff0g18/dffff0f0f",
  "ff2fffff8f8g11/0fffbf1fffffffffadafff6g24/bf3ff6fffef3bg18/efdefbd9fd3df5ee2fe3ff7fffe",
  "fbffdddffeffe7fc3ffffd7ddabffeg31/7f7ff6g19/d5fcfcfddceeffaaf3df9f70d52fc3bf3b78bddfff",
  "ffdfcffffff3f31f56b3fafb911af6f98fdg18/7ffbff7df7ffffdfdfffffff3bfff7ffd7f7ffffff3ff3b",
  "7g12/bb9f9fffffff3fdfff3ff3b7g12/7bbbg21/bafffffefeg13/2bg11/bbfffbfffafefafafbbffafff",
  "fffffbbfff7fffffffbfbf3bbfffabafaf6feg22/b37f6fdffff9bfdg20/cbbdffffffffddbfff2bf7f6cf",
  "edfefbffffffafff3f35f73b3fff3d2df6g36/bg11/2f6ffeffffffeffefffff7ff3f7bg16/6aeeffffffb",
  "fffff3f7fff3f63fe6f6ag21/b2af76ff6ef3b37g14/6f7ff7ebffafafffaf6f67e72bf2afbfaffffbffff",
  "ff3aff7fbfb7abffaffb63e7g24/effaff5f5fff5fbfffffffffcfcffeff45f7cf9fff6ff8f64f02ff6ff2",
  "f6fffffffff9f77f42fffffdffefffff6f81f67f3bf7g32/77ffffffff3b6ffe6f7ff6ebfabfaff2b72f63",
  "f66bf2b6fbefbeff7bf7ff6fffbf73bf3b7fbfbf63f6efeag22/32feff5fcfff15dfffffffffdfdcff55ce",
  "ff98cdfdfaaffff6ecfff6afffffffff3ffcfff0ffff159dff3faffd13bffffdfdg18/7b33f74f54ff5b1g",
  "15/6f55feffffff4ff0fe4f56f47ff7f6g12/7f54ffff99ff6g35/7bf3f7g18/5fffdfdffdfffffbbf7ff7",
  "fffff7ff7ff7fffffffffbf9f5g13/bffbffdfff5fff9f7g18/6f7ffeef4fcf7b1fffffffff69ffecff6fc",
  "eef9f8f6dfffefd0facffffffefcffcfbffeeff4fff7fff9d6bg11/b9ffdg18/ebaffefdefdf5f3fdfffff",
  "ffcbffff5fefc6cffffd4dffe65f3fa6g13/bafef7f2fbfffff95g12/6bfff5g24/7feeff3bg20/e6fbfab",
  "ffffee6afaaa6effee6abffafffffffffaaff3fbbbf2bffff2bag147/7f33g11/5dfffffff9f5fdf7f77ff",
  "ff9b9ffff1ff1f13bffffbbf9fbfdfffffff7f55ff3f159fbfffbfffffff7f19g20/6b33ffcfcdfffb9dff",
  "ffffffcb4ff44f4ff6db9bfdfff3ff4f03f5fbfbf6cb9dfffb89fcffffff7f55ffffffffeb99fc6b19fdg1",
  "8/6bffff7ff5df3ff7ffffffff69ffff6ff5efebf88d6df4ff6df6edg13/bf8fdffffffbff99fabffaf39f",
  "1ad6ff8fdg139/b33ff7f7fffbb15dfffffff3f5ffffff5dffb9b9fffffff7f57ffbbffbfbf9dffffffff3",
  "ff3bfff519fbbbfffffffff7f7g23/7g21/cd5fefefffefffdfffffffff9dbfbfefffff8bffbffb1fefff1",
  "fbfff1fbfabffffeddfeffb1g135/"]

/-- Packed bitset 11 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask11 : Nat := sunMask% [
  "ffffff6b6fffffffff7b3fffffffff2b6ff6efffeefbffbfffffff2f2fa6abffeeafafeffb2fffffffbf3f",
  "3fb72b7fafabafaefbg22/6b2fff5f5fdf3f1fdfffffff1b5fdf6f5fcfefffff1fffff2f3fef2bffff9f9f",
  "9ffb0fff7f4fffff9f9f2b3fafbb0faf7bg143/bffffcdffff9bg10/0fffff4fffffcfffff1dg10/2bffff",
  "fbfffdffffff3fffff3ffffd7bffff6dffff6g24/bbg10/bbddg13/7f55dfffffff3ff5bfbf9fff7bf7bfb",
  "bff9ffb9dffbfbfbf7f559f3bbfff3b1fbf7b9dg20/7bbfff4fcccg13/5b7ff54f6fc6ef9f9f4fffa67f1b",
  "fd6bfaa6cb8f8cfb7bf77f08bfffd99d7b7fbf6bffa4eb98fdg24/4dffff1f1fffffffff0g18/dffff0f0f",
  "ff2fffff8f8g11/0fffbf1fffffffffadafff6g24/bf3ff6fffef3bg18/efdefbd9fd3df5ee2fe3ff7fffe",
  "fbffdddffeffe7fc3ffffd7ddabffeg31/7f7ff6g19/d5fcfcfddceeffaaf3df9f70d52fc3bf3b78bddfff",
  "ffdfcffffff3f31f56b3faf3911af6f98fdg18/7ffbff7df7ffffdfdfffffff3bfff7ffd7f7ffffff3ff3b",
  "7g12/bb9f9fffffff3fdfff3ff3b7g12/7bbbg21/bafffffefeg13/2bg11/bbfffbfffafefafaf3bffafff",
  "fffffbbfff7fffffffbfbf3bbfffabafaf6feg22/b37f6fdffff9bfdg20/cbbdffffffffddbfff2bf7f6cf",
  "edfefbffffffafff3f35f73b3fff3d2df6g36/bg11/2f6ffeffffffeffeff7ff7ff3f7bg16/6aeeffffffb",
  "fffff3f7fff3f63fe6f6ag21/b2af76ff6ef3b37g14/6f7ff7ebffafafffaf6f67e72bf2afbfaffffbffff",
  "ff3aff7fbfb7abffaffb63e7g24/effaff5f5fff5fbfffffffffcfcffeff45f7cf9fff6ff8f64f02ff6ff2",
  "f6fffffffff9f77f42fffffdffefffff6f81f67f3bf7g32/77ffffffff3b6ffe6f7ff6ebfabfaff2b72f63",
  "f66bf2b6fbefbeff7bf7ff6fffbf73bf3b7fbf3f63f6efeag22/32feff5fcfff15dfffffffffdfdcff55ce",
  "ff98cdfdfaaffff6ecfff6afffffffff3ffcfff0ffff159dff3faffd13bffffdfdg18/7b33f74f54ff5b1g",
  "15/6f55feffffff4ff0fe4f56f47ff7f6g12/7f54ffff99ff6g35/7bf3f7g18/5fffdfdffdfffffbbf7ff7",
  "fffff7ff7ff7fffffffffbf9f5g13/bffbf7dfff5fff9f7g18/6f7ffeef4fcf7b1fffffffff69ffecff6fc",
  "eef9f8f6dfffefd0facffffffefcffcfbffeeff4fff7fff9d6bg11/b9ffdg18/ebaffefdefdf5f3fdfffff",
  "ffcbffff5fefc6cffffd4dffe65f3fa6g13/bafef7f2fbfffff95g12/6bfff5g24/7feeff3bg20/e6fbfab",
  "ffffee6afaaa6effee6abffafffffffffaaff3fbbbf2bffff2bag147/7f33g11/5dfffffff9f5fdf7f77ff",
  "ff9b9ffff1ff1f13bffffbbf9fbfdfffffff7f55ff3f159fbfffbfffffff7f19g20/6b33ffcfcdfffb9dff",
  "ffffff4b4ff44f4ff6db9bfdfff3ff4f03f5fbfbf6cb9dfffb89fcffffff7f55ffffffffeb99fc6b19fdg1",
  "8/6bffff7ff5df3ff7ffffffff69ffff6ff5efebf88d6df4ff6df6edg13/bf8fdffffffbff99fabffaf39f",
  "1ad6ff8fdg139/b33ff7f7fffbb15dfffffff3f5ffffff5dffb9b9fffffff7f57ffbbffbfbf9dffffffff3",
  "ff3bfff519fbbbfffffffff7f7g23/7g21/cd5fefefffefffdfffffffff9dbfbfefffff8bffbffb1fefff1",
  "fbfff1fbfabffffeddfeffb1g135/"]

/-- Packed bitset 12 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask12 : Nat := sunMask% [
  "g19/bg10/efffffefffeefbg12/bffebfffffafbfefffbfffffffbfffffffefffefebg28/efffffffdfdfb",
  "fdfdfffffffdfdfdfffffcfeg13/bfffafffff9fff9fff8g15/efffefffefeffbg154/9bg10/efffffcfff",
  "ffdffffffdg10/affffffbfffdffffffbg23/eg149/effecg13/dffffddfffdfefffdfcfffaefffffffffe",
  "becbffacfffffffffcbg13/ebffafebfcfdg24/edffff9f9fffffffffcg18/dffffffdfffafffffcfcg11/",
  "8g15/afafffeg35/bbg21/efffdfdg16/eg15/efffffffffefffeg61/cffdfefffefffdfffffdfffcbfffb",
  "f8bddfffffffdg12/efffffbbbfbfffdcfdg32/dg45/bfbfbg79/eg21/afffffffbfffag37/eg25/bfffff",
  "ffff9ffdg20/cbbg10/dbfffffffffcffffeffffffffbg15/bfbg51/eg71/eg26/effeffeeg19/efffffef",
  "ffefefffeg11/eg16/eg12/efffefeg25/effeffffdfffdfbfffffffffcfcffefffdffcfdfffeffffeff9f",
  "fffffeg11/dffffceffffffffefffffefeg53/effefffffefbffbg18/efbefbeffffffffeg15/bfefffefe",
  "eg22/beffffdfcfffdddg12/cfffdceffbeefffffaffffffefffeafffffffffbffcfffcg18/bg34/effdbg",
  "16/effdffffffffcg32/cffffffffeg59/dfffdg11/bg28/dfdg27/dg20/effffeefffffffbfffffffffef",
  "ffeeffffefefbfafeffffeffbffeg16/eeg12/eg12/bg22/efbffeffefffdfbfdg13/dfffdfcffffdefffe",
  "effbffeg14/afefffag21/effffdg52/eefbfebfffffeefffffeeffeeebfffafffffffffaeffffffffefff",
  "ffabag149/bg12/ddfffffffdfdfdfffffffff9f9fffffffff9fffffffbfdfffdg10/dg22/ddg33/bdffff",
  "fffffcfcffccffffedf9ffdffffffffdffdfffffefbffffff8ffcg18/efbfffebdffdg18/efffffffffdfb",
  "g11/efffffeffdefeffe8feg41/efffefffffaffffdg142/bfffffffffbbbddfffffffffdffffffddfff9f",
  "9g17/bfbf9dffffffffbg71/efffefefffffffdg10/dbfffeg13/9fefff9fbfffffffeg12/bg136/"]

/-- Packed bitset 13 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask13 : Nat := sunMask% [
  "ffffffeg23/efefffefffeeg24/efefffffeg15/efffefeg29/efffffffdfffffdfffffffffdfdfffefdff",
  "feg17/eg13/dfffffcfffffffffefffffffeg159/dg17/cg65/eg39/dg15/dfdg15/dg17/dg60/ecg23/ce",
  "ffffdfffffeefffffffffefefffffefffffffffeg18/effffeg26/edffffdfdfffffffffcg23/dfdfffeff",
  "fffefeg27/efeg59/efdeg10/eeg10/eg15/cfffffffffeg65/cfdfceeffeefffffffddfffdffffffeg35/",
  "efdefdg32/dg17/dg111/eg65/efefffefeg26/effffffdg35/ddffffeffffeeffffeg123/eeg25/eg143/",
  "effeffffdfffdg11/dfeffeffdfffffdfffeffefedfdffffffefeg14/dg15/efeg53/effeg27/efeg14/eg",
  "17/efffefeeg25/effffcg15/dffcffdfcefffeeffffefffffffdg17/cfffeg12/eg40/eg20/eg11/effeg",
  "29/effffffffeg59/dfffdfdg89/effffeffeg15/efffeeffefeeefffefeffffeg23/eg48/effffeffefff",
  "dfffdg13/dfefdecffffdefffeedg19/efefffeg21/effffdg53/efffefffffeg11/efeeg13/eeffffffff",
  "efffffefeg163/dfffffffdfdfdfffffffffdfdfffffffdg25/dg23/dg45/cfcffcefeffeffdffdffffffd",
  "fdffdfffffeffffffffcffcg26/dffdg274/dfffffffffdfffffffdfffdg11/dg93/dddg11/dfffffffffd",
  "dg18/dfefffdg23/dg135/"]

/-- Packed bitset 14 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask14 : Nat := sunMask% [
  "ffffffffefffffffff7g11/7ffff6ffffeeg12/7f6fa6ffffeeffefffff6g11/7fbfff7fefffeffeg276/9",
  "g17/5g11/3g29/3fffff3g71/7ff7ffffffff3fffbfbffffffff7g14/bfffbffff7g38/7fffff5ffecg13/",
  "7ffff7dfffdg11/ee7ffffdfffee7g15/effffffff7g14/efdg24/5fffff1g11/5g23/9f0fffbfffffbfag",
  "11/2g17/ag62/effffffbg15/efffffffffeg11/dfdg157/7g23/7fffffffd7g12/bg15/bg15/3ff3bg16/",
  "bg30/eg13/7g21/afffefafffffag13/7fffffffbfbf7g13/eg23/77f6ffffff9g35/dfbg11/effeffffff",
  "ffbfff3ff7ff7f7fffff3g53/6g23/7g17/6feg15/7fffff6fffffeg144/effdf5g15/dfcffeff47ffff9f",
  "fffffff6df0ffffffaf6fffffffffbffff53g16/8bfeg50/7ffffffff7fffbffbfffbg10/ef6ffeffeff7f",
  "ffff6ffffff3bf7f7fffff63feg27/efeff7fcfffffdfffffffffdfdcff5fceff9bddffffafffffeefffea",
  "g16/affff1f9fffffefffdg36/6ff7g17/7ffffeg11/e7ffff6fff7f7g12/7ff7fffffbff7g38/7f7g18/d",
  "fffdg10/bg55/dfffbg20/7f7ffeffffcg17/eeff6fceff9f9ffffffeff0facffffffffeffeg12/7fff9g3",
  "9/effeffefdf7fffdg13/5fefe6dffffd7ffff65f7ff6g14/efff7f6fffffffdg18/dg30/bg21/e6fffbff",
  "ffffefbfaff6fffee6bg13/aaffffffff7fffffffag162/7ffffffffdfdfdf7ff7ffff9b9fffffff5fbfbf",
  "ffffffbfbg11/d7ff7ff7g16/dbg20/7fffffdfcg15/df4ff47f6ff6df9bfdffffff7f0ff5fffbf6ffffff",
  "ff9bffffffff7ff7g10/9ffcffdbfdg260/7g13/dfffffffff7fffffffdfff9f9g13/bfffbfbfbffffffff",
  "f3fffbfff5f9g271/"]

/-- Packed bitset 15 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask15 : Nat := sunMask% [
  "g35/eefffeeg12/bfffffafffefafbfefffbg15/afffafafbg279/9g11/8g11/cg28/dffffffbg93/bfbg1",
  "1/bg11/bfffbfffffffbg41/cfcfcg25/efdfdfefffeeffffffeffeeecfcfecffffffffeeg14/efffffffd",
  "efdg24/cfffff9g11/8g23/9f9fffafffffcfcg11/8g15/afag62/effdfffffffffbfffffffffefbfffdg1",
  "9/afffeg167/dg29/bg17/dfffffffbg71/ag21/ag11/ag25/bg47/9g23/cfbfffffffffdfbfffffffffef",
  "fffeffffffffbfffffffffbfbfffbfbg51/ag23/bg35/bg47/bg17/efffffefffag16/eeg15/beffffffff",
  "afffafffeg33/dfdfffdg11/efeffeffcfffffdfffeffffedf9efffffeg16/dfffffffffefffffefefffff",
  "bg45/bg11/eg17/effffeffeffeffffffffeg15/bfeg37/cfffffdg11/dcffdfceff9fcdffffaffffefeff",
  "feafffffffffbffffffeg12/bg40/effdg17/effffeffffffefffffdffefffffffeg24/eg59/dfffdg59/b",
  "g37/efffcg17/eeffefcfef9f8fefffffffbffeffffffefcffcffffffffcfffffffffeg13/9ffdg28/dfdf",
  "ffdfffffffefffffffefcecffffdefffeedfbffeg14/afefffag79/eefffeffffffeebfbefeeffeeeafffe",
  "fffffffffaeffffffffefffffafag163/dfffffffdfdfdfffffffff9f9fffffff9fbfffffffffdfffdffff",
  "fffffdfffffffffbg13/9g27/dfdg15/cfcffcefcffedf9ffdffffffdf9ffdfffffecfffffff8g21/efbff",
  "fff9g285/bfdfffffffdfff9f9g17/bfbf9fffffffffbg71/efffefefffefffdfffffffff9fbfffffffff8",
  "fffffff9fefff9fbfffffffag13/bg135/"]

/-- Packed bitset 16 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask16 : Nat := sunMask% [
  "ffffffaffef76f6fef7f7fffffffff6f6ff7efeeeg13/2f6fe7affff7ef6effff6ff7fffbbf2fefa7af7fa",
  "7ffefaffffbag19/afffffdfffffff1fffffffffdf5fff2f5fffffffff3g11/efffffff7fffff0fffff4ff",
  "fef8fffefffffff4g30/7f7dffdff7f7fdg13/7f77ffdfddddffffffdfdffdfff7f7ff7fffff5df57f57g1",
  "9/dffddddg23/affffff9f9g15/0fcfffffdfff3ffffa0f0ff8bffffbffeffeff9ffb3f3fff3ffff9bg11/",
  "afcg35/bddg13/7f55ffffffff3fffbf7f5ff5bff3bffffff7ff99f9bfbfbf7fd7d5bfbffbg30/effeff4f",
  "fccg13/7ffff74fffcfffffffeffeee7ffff5effef6effff6fffde6fffdffffffff7ffff7ffffeceffcfdg",
  "24/4fffff1f17ffffffff4ffff41ffe9g10/2ba0f0fbfbff3bfefeff6ff8bffff22bg15/abffffcfddg24/",
  "eg21/ddffefdfffffffefffeag20/cbf8ffd9ffafcbc8affffeffcdecafffebg18/bff3f2g20/dfcf8f9cc",
  "fffbaea3ff3f30f5ff8fff7f7g18/2ff4f0ffffffff19bfefd889g18/bff7f37fdfffffddg16/95bffffdf",
  "dfffbb3g17/7g12/3ff3b3g12/bffbg28/eg15/6f7fffafag15/efbg17/bfff7fffffffafff2f3g36/7f2f",
  "fffff9fffdfffffff6f6ff6g18/cf8feaaff7f2ef67feffffffff8dff2ff5d2bfbffbff1dfbg30/6fe7ffb",
  "g13/6g15/7ff7ff2f7febfff2fbffffffff6bebffffffbfeffb3fffffff6bfbaffaeg139/affaf3ff5fffd",
  "f9fffffffffdf4ff49f04ffff9fffaff2f28f8fffaffaf2fffffffff9faff53ffaffafffffffbff89fcbff",
  "bfbg26/7g15/ef6ffeff77bfffffffaffebe2f6ff6fffef6fffffffffbf3ff6ffffff2bfbfffbbff6bfaaf",
  "eabg19/bffff2ff5fcg15/5fd5ff1fcfff9faabfffbfafffe0ag16/0ffffff2f9f816f3fa2ff5g35/76ff7",
  "f3g15/6f3fffffffefeffaeeff7fe6fff7f7g12/7f77ffffbbee6f3ff2g33/3f3g18/5fffd55ffffffffbf",
  "bfff3bffffff7g17/3g16/b3ffffb9g24/effffaff4fcfdf1fffffffffefffeeff0f8fdf9f8f6ffffaff0f",
  "a8ffffffefeffefffffaffffffffdf88g14/dff9g18/effff7ffefff7f7fdg13/4fefffdffffc6fffe65f7",
  "fe6ffffffff6ff6ff6ff57f6fffffffc6g12/efffcdg30/bffdg10/7ffffffefffff8fefffeff8feff2aff",
  "af2effef6g26/efffffe8fbg24/efeg20/eff7g14/2ef6ffffffff6ef6ff6ff7ffaff6ffffffff7effff2f",
  "ffffeffeffbg18/bffffbdfffff1ff5dfffffffdfdfd57ff7ffdf9b99fff7fb3fbfb7fff3b3g14/d7ff7fd",
  "fd5bfffbbfffff9bfd9g20/eff3f2cfcdg14/cf4ff46f67ffdf9bd8fff3f24f4ff5fffbb2ff77g14/6ff5d",
  "fffffffff8fb8efd999g18/affbfbffffdfbg11/efffffeffdefffffffefffefafffa9g15/9ffbff9ffaff",
  "989afffabffffffaffb8g147/cfdfffffdfffffffff4fffffefdfff9f9fbfffbf7f4fffbfffbfff6ffffff",
  "fff3fffbfffcf9fbg11/bfef9g142/7ffffffffdfddg14/5f57ffdfdfdfffffff5f7ff7g14/5df7fffffff",
  "ffddf7f7fffff7fffffffdg13/"]

/-- Packed bitset 17 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask17 : Nat := sunMask% [
  "ffffffaffef76f6fef7f7fffffffff6f6ff7efeeeg13/2f6fe7affff7ef6effff6ff7fffbbf2fefa72f7fa",
  "7ffefaffffbag19/afffff5fffffff1fffffffff5f5fff2f1fffffffff3g11/afffffff7fffff0fffff4ff",
  "fef8fffafffffff4fffbg26/7f7dffdff7f7fdg13/7f77ffdfddddffffffdfdffdfff7f7ff7fffff5df57f",
  "57g19/dffddddg23/affffff9f9g15/0f4fffffdfff3ffffa0f0ff8bffffbffeffeff1ffb3f3fff3ffff93",
  "g11/afcg33/bfbddg13/7f55ffffffff3fffbf7f5ff5bff3bffffff7ff99f9bfbfbf7fd7d5bfbffbg30/ef",
  "feff4ffccg13/7ffff74fffcfffffffeffeee7ffff5effef6effff6fffde67ffdffffffff7ffff7ffffece",
  "ffcfdg24/4fffff1f17ffffffff4ffff41ffe9g10/2b20f0fbfbff3bfefeff6ff8bffbf22bg15/abffffcf",
  "ddg24/eg21/ddffefdfffffffafffeag20/cbf8bfd9ffafcbc8affffeffcdecafffebg18/bff3f2g20/dfc",
  "f8f9ccfffbaea3ff3f30f5ff8fff7f7g18/2ff4f0ffffffff19bfafd889g18/bff7f37fdfffffddg16/95b",
  "ffffdfdfff3b3g17/7g12/3ff3b3g12/bffbg28/6g15/6f7fffafag15/afbg17/bfff7fffffffafff2f3ff",
  "fffffffbg26/7f2ffffff9fffdfffffff6f6ff6g18/cf8feaaff7f2ef67f6ffffffff8dff2ff5d2bfbffbf",
  "f1dfbg30/6f67ffbg13/6g15/7ff7ff2f7febfff2fbffffffff6bebffffffbfeffb3f7fffff6bfbaffaeg1",
  "39/aff2f3ff5fff9f1fffffffffdf4ff49f04ffff9fffaff2f28f0fffaff2f2fffffffff9faff53ffaffaf",
  "ffffffbff89fcbffbfbg26/7g15/6f6ff6ff77bfffffffaffebe2f6ff6fff6f6ffffffff7bf3ff6ffffff2",
  "bfbfffbbff6bfaafeabg19/bffff2ff5fcg15/5fd5ff1fcfff9faabfffbf2fffe0ag16/0ffffff2f9f816f",
  "3fa2ff5g35/76ff7f37g14/6f3fffffffefeffaeeff7fe6fff7f7g12/7f77ffffbbee6f3ff2g33/3f3g18/",
  "5fffd55ffffffffbfbfff3bffffff7g17/3g16/b3ffffb9g24/effffaff4fcf5f1fffffffffefffeeff0f8",
  "fdf9f8f6ffffaff0fa8ffffffefeffefffffaffffffffdf88g14/dff9g18/effff7ff6fff7f7fdg13/4fef",
  "ffdffffc6fffe65f7fe6ffffffff6ff6ff6ff57f6fffffffc6g12/efffcdg30/3ffdg10/7ffffffefffff8",
  "fefffeff8f6ff2affaf2effef6g26/6fffffe8fbg24/ef6g20/eff7g14/2ef6ffffffff6ef6ff6ff7ffaff",
  "6ffffffff7effff2fffffeffeffbg18/bffffb5fffff1ff5dfffffffdfdfd57ff7ffdf9b99fff7f33fbfb7",
  "fff3b3g14/d7ff7fdfd5bfffbbfffff9bfd9g20/eff3f2cfcdg14/4f4ff46f67ffdf9bd8fff3f24f4ff5ff",
  "fbb2ff77g14/6ff5dfffffffff8fb8efd999g18/affbfbffffdfbg11/efffffeffdefffffffefffefafffa",
  "9g15/9ffbff9ffaff989afffabffffffaffb8g147/cfdfffffdfffffffff4fffff6fdfff9f9f3fffbf7f4f",
  "ffbfffbfff6fffffffff3fffbfffcf9fbg11/bfef9g142/7ffffffffdfddg14/5f57ffdfdfdfffffff5f7f",
  "f7g14/5df7fffffffffdd77f7fffff7fffffffdg13/"]

/-- Packed bitset 18 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask18 : Nat := sunMask% [
  "ffffffeg11/7f7fffffffff7f6fffeg17/7g11/ef6fffff6g15/ef7feg31/eg13/5fffffffffdf5fff7f5f",
  "ffffffff7g11/efffffff7fffff5fffff4fffffdfffefffffff4g152/effffffffdg15/5fffffffdfff7ff",
  "fff5fdffdg14/dfff7fffff7ffffdg12/efdg36/ddg16/5ffffffff7g14/7g11/dffffffff7ff7dg37/eff",
  "eff6fffeg13/7ffff74fffcg10/eef7ffff5fffef6effff6fffde6fffdffffffff7ffff7ffffffeffefdg2",
  "4/6fffff5f5fffffffff4ffff4g18/5f5fffffffffefefffffcffffffeg22/cffdg24/eg25/eg13/eg27/d",
  "dffffdfddeffffeffeffeg29/6g24/cfdccffffeee7ff7f77ffffdfff7f7g18/7ff5f7ffffffff5dffefde",
  "fdg23/77fffffffddg16/d5g44/7ff7f7g60/6f7g45/7g13/7g38/6ffffffdfffdfffffff6f7ff6g18/dff",
  "fffeffff6ef7ffeg12/7fffd7ffffffff7g53/7g18/7ff7g19/7feg25/effeg140/effef7ffffffdfdffff",
  "fffffdfeffcdfd5ffffdffffff6f7ffdffffffef6fffffffffdfeffd7g16/cdfcg50/6ffeff77g14/7f7ff",
  "7fffef6g11/7ff6ffffff7g10/6ffeefeeg48/d5ff7g20/5g17/dffffffffdfd5ff7ff7ff5g35/76ff7f7g",
  "15/6f7g12/eeffffff7fff7f7g24/6f7ff7g33/7f7g18/dfffdf5g14/7g25/7g23/dg32/6fffff5fffffff",
  "ffefffeeff6fcfffdfef7fffffff5ffdg17/eg10/ddg14/dffdg18/efffffffefff7f7fdg13/5fefffdfff",
  "fc7ffff75f7ff7ffffffff7ff6ffefff7f6fffffffd7g12/effffdg33/dg10/7ffffffefffffffefffefff",
  "ffff7fffef6eg31/efffffeeg152/5ff5dfffffffdfdfd57ff7ffffdfffffffff7ffffffff7f7g14/d7ff7",
  "fdfdg12/dffdg21/eff7ffefeg15/cf4ff46f6fffffdffcfff7f77f5ff5fffff6ff77g14/7ff5g10/dffcf",
  "fdffdg18/eg29/effdeg18/dg15/dg11/dddefffefffffffeg159/dfffffffff7fffffffdfffdfffffffff",
  "7f5g11/7fffffffff7fffffffdfdg271/"]

/-- Packed bitset 19 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask19 : Nat := sunMask% [
  "ffffffeg11/7f7g11/efffefeg21/efffffef6fffff7g15/ef7fefffffeg25/eg13/5fffffffffdfdfffff",
  "5g21/efffffff7fffff5fffffcfffefcfffefffffff4g39/7f7g17/7fffdfdg29/5fff7fdg59/dg15/4fdf",
  "ffffdfff7fffffdfdg17/dfff7fffff7g17/efdg103/dg37/efffff7g23/4fffcg11/eg13/eg35/eg29/7f",
  "ffff5f5fffffffffcfffff5g17/dfdfffffffffefefffffdg29/cg49/dfffeg41/dfffefcfdfefffffffcf",
  "ffeg55/dfdfffffff7g35/7g13/5g33/7g25/dg45/7g65/efffffeg41/7g59/dg11/efeg21/dfdfffeffff",
  "fef6g11/efff6fffdfffffffff5g53/eg41/7g11/eg159/eg13/dfffffffffdfefffdfdfffffdg11/dg23/",
  "dfffeg13/cg175/dg57/7fffff5g35/7fff7f7g15/6f7g13/eg37/6f7g57/dfffdf5g97/6fffdf5fffffff",
  "ffefffffff4fcfdfdfff7fffffffdg29/dfcg15/dg21/eg11/7f7g15/7fefffffffff7g19/7fffff7fff7f",
  "efffffffeg13/eg83/eg31/efffffeg29/eg51/ef6fffff7fffffeg23/eg33/5g11/dfdfff7fffffffdg35",
  "/dg23/dg29/eg15/cfcfff7f7fffffdg11/dg11/7g15/6g13/efffefdg21/eg77/efffffffffefffffffeg",
  "177/dfffdg23/7fffffffff7fffffffdfdg271/"]

/-- Packed bitset 20 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask20 : Nat := sunMask% [
  "fffffffffeffffffff7f7g17/efeg13/3feg11/efffff7g17/7fefffefffffffeg33/1g11/7fffff5g29/7",
  "fffff5fffff4g17/4g39/7f7fdg15/7fffdfdfffffffffdfdg11/7fffffffff7f5g57/bf9g15/1fffffffd",
  "fff3fffff5f4g17/dfff7f7fff3fffffbg11/bfcg144/eff7g17/7fffffdfffcg11/eg79/7fffff1f1ffff",
  "fffff5g23/1f0g11/efffffdffffffeg22/cfdg93/dfffbfcfffbfffffffcg57/9fffcfffffff7fffff3g2",
  "9/3ffeg70/bg45/3g17/bg47/7fffffbfbg39/7fffffffbfffffbg45/dg11/7f6g21/dfag11/6g11/efff3",
  "fffffbfbfffff7g35/eg59/7g11/eg18/eeg142/eg10/9fffffffffdf4fffdf1fffff9g11/8g23/5ffffff",
  "eg10/cfffbg171/dfffbfffff9g39/7f9g11/5g35/7fff7g17/7f7g13/efff7g21/7f7fffffffff7f7g57/",
  "dfffdfdg97/6fefdfbg17/2fcfdfbfff7fffffff2g11/eg65/efffff7fdg13/5fffffdfffff7fffff5f7g1",
  "1/7fffff7fff7f6g25/cg31/bg13/7g21/dg14/eg28/efffffeeg152/3g13/dfff7fffffffdfffffffff7f",
  "bg23/dfffffffffbg11/bfdg29/eg17/4fff7f7fffdf9fffffffff7f4g11/7g15/7g75/eg13/bg29/bg17/",
  "bfffeg155/dfffffffff7fffffffdfff9fffffffff7g13/7g17/dfffbg15/dg151/dfdg15/5f5fffffdfff",
  "ffffff5f7g17/5g31/dg13/"]

/-- Packed bitset 21 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask21 : Nat := sunMask% [
  "g11/7ffffff7g11/7ffff7ffffeg13/7f6fe7fffff7ff6fffff6fffffffbffffff7ff7fefffeg33/dg19/7",
  "fff7f5fffffffff3g19/7fffff0fffff4g17/4g159/9g17/5g11/3fffff5ffffdbg17/3fffff3ffffdg52/",
  "dg13/7g11/3fffff7fffffbg17/bfffff7fffdg43/5ffecg13/7ffff7dfffcg11/ee7ffffdfffef7fffff6",
  "ffffeg28/efdg24/5fffff1g11/5ffffdg17/e1f0fffbfffffffeffeff8fffff2g17/bg61/dg11/eeg20/e",
  "fffffdfffffdfddg41/6g22/cfdfffcffffbff3ffff71ffffefff7f7g18/7ff7f7fffffffffbfffffag25/",
  "7g26/dg13/b7g17/7g12/3ff3f7g15/bg28/eg15/7g43/bfff7fffffffbfff7g38/7f7ffffff9g11/7f6ff",
  "7g18/dfbg11/67g10/afff3ff7f7ffffffff3g53/6g23/7g17/6beg21/6bfffffag143/ef7g18/df4ff4ff",
  "47ffff9ffffffff69f8fffbffaf6fffffffffbffff53g16/8bfcfffbg46/6ffeff7fffffffffbfffbe3f6f",
  "f6fffef6g21/3g10/6bfeg29/6ff7fcg17/d5ff5fcfff9fbfffffbfffffe4g26/9fddffffefff5g35/76ff",
  "7g17/7f7g13/eeff7fe6fff7f7g12/7f77fffffbff7f7g36/7f7g18/dfffd75ffffffffbg13/7g74/4fcg1",
  "7/eeff4fcfff9f9f7ffffeff0facffffffffeffeg16/ddg41/7ffefff7fffdg13/5fefffdffffd7ffff65f",
  "7ff6ffffffff7ff7ffefff7f6fffffffd7g17/dg30/bg26/bffffffffbfeff6fffef6fffff7g26/eg162/7",
  "g10/dfdf7ff7ffff9b9fffffff7fbfbg21/d7ff7fffdg15/dbg26/dfcg15/df4ff47f6fffdf9bfdffffff7",
  "f4ff5fffbf6ff77g14/7ff7g10/9ffcffdbfdg274/dfffffffff7fffffffdfff9f9g13/bfffbfff7ffffff",
  "fff3fffbfffdfdg271/"]

/-- Packed bitset 22 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask22 : Nat := sunMask% [
  "ffffbffff6ffffe6efff66g13/7g20/6fe7ffffe7ff67ffff6g11/6fafff6fa7ffefffffffag257/eg54/c",
  "ffffbffffffeg10/efffffbdffffbffffffdffffag17/bg47/bg10/bg11/bffffffbffffbbg35/effff7ff",
  "fff6cg18/7g16/eeffffecfff6eg11/eg10/7ddg17/dg26/7fffff26g13/dff7fdg11/beff2fbfffffbfff",
  "affeffabffff22bg15/bbffffefddg28/cg23/dg11/eefffffefffeefffffffffcfffffdfffffeaccffeff",
  "effeffeg22/ag29/cfffffdffffbfffffff6ffffbefff7f7g21/6ceffffaffff3fffffag138/effff6ffff",
  "efefff2fefffffffff7fffff77fffffbffffffafffffaffffaaffff6ffffabfffff7ffff22afff2g36/7g2",
  "2/2ff7ffffffffbg11/ag11/67g10/ag11/3fffff27g22/6g17/66eg33/7g17/6feg15/7g11/eeeg135/6f",
  "fffffeg10/8g11/0ff4ff57ffff9ffffffff6ff8ff4fffff6fffffffffbffff53fffffaffffefffff8bfdf",
  "feag18/bfffffffff7g17/7ff6fffffffffbg10/6ff6fffafeffeffeff7bg11/2bfff7fb7ff63feg20/7fe",
  "fffffffff7fcfff1fd7g14/5fdfff9f9fffffafffffe6ffffag15/bfefff3f8fffffa6ff5g35/77ffffffe",
  "g15/7g13/eefffffffff7f7g14/77fffffbffff7ff6fffffffffbeg22/7g24/d7fffffffffbg13/7g34/b7",
  "g26/6g11/4fcg17/eeffdfdfff9f9fffffafff0facffffffffaffeg14/7f8cffag29/efeffff7ffffefdff",
  "f6fc7ffffffff6feffff7fffffffdfffff6ff7ff4fffffeff67f6ff6fffff67fffff7ceg16/cdg14/eg18/",
  "ef5g10/dfffffffffbbg10/aff4fffaf6ffbef6g15/bddffffffffag145/bg16/7g10/9fdffff7ffff9b9f",
  "ffffffffbfbg10/7g10/d7g10/bfbfffffffffdbg28/cfffff8ffdffffffff0ff4ffffffff9bfdffffffff",
  "0ff5fffbf6ff77f6g15/3g10/9bfcfffbfdg34/eg29/efffffadg15/bfffffbaffffbadfffffffffbfdfff",
  "fbg135/7g11/dfdfffffdg15/7fdfff9f9g21/3g11/3fbfff7f9g17/dg142/7g10/dfdg15/57ffffdg11/7",
  "ff7g14/5g11/7fdfffffffff77ffffffdg13/"]

/-- Packed bitset 23 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask23 : Nat := sunMask% [
  "fffffffffeg11/6g13/7g20/6ff7ffffefff67ffff6g11/7fafff7fa7ffeg349/bfffffbg77/bg10/bg11/",
  "bffffffbg53/cg18/7g16/eefffffdfffeeg11/eg30/dg26/7g37/bfff2fbfffffbfffafffffefffff2fbg",
  "15/bg61/dg23/efffffffffcfffffdffffffbcg323/afffffbfffffag21/bfafffbg36/7g22/6ff7g20/bg",
  "11/67g10/ag11/3fffff3g43/eg33/7g17/6feg27/eg144/eg22/4ff4ff57ffff9ffffffff6ff9ff6fffff",
  "6fffffffffbffff53fffffeg10/8bfdffeeg148/7fcfffffdg15/5fdfff9f9fffffaffffff6ffffag21/3f",
  "9fffffa7ffdg35/77ffffffeg15/7g13/eefffffffff7f7g14/77fffffbffff7ff7g33/7g24/d7ffffffff",
  "fbg13/7g34/bg41/cg17/eeffdfdfff9f9fffffffff0fbcffffffffeffeg16/8g45/efffffffcg24/dffff",
  "f6ff7ff6fffffeff7ff7ff6fffff6fffffffcg18/dg33/eg22/bbg10/aff6fffef6fffef6g26/ag162/7g1",
  "0/dfdffff7ffff9b9fffffffffbfbg21/d7g12/bfffffffffdbg28/cg17/4ff4ffffffff9bfdffffffff0f",
  "f5fffbf6ff77f6g15/7g10/9bfcfffbfdg266/dfdfffffdg17/dfff9f9g21/3g11/3fbfff7f9g271/"]

/-- Packed bitset 24 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask24 : Nat := sunMask% [
  "fffffffffeffffefefff7g35/6g11/efffff7g11/efffff6fafffefffffffag312/effffbg29/bg11/bg76",
  "/bg11/bg59/eeg18/7g16/eeg80/7fffff3g31/beff2fbfffffbfffeffffffbffff6eg17/bffffefdg87/d",
  "fffffdfffffebfeffeffeffeffeg52/cfffffdffffbg53/bg154/eg71/afffffag59/6ff7g20/ag11/6g11",
  "/eg11/3fffff3g77/7g17/7g30/eeg142/eg10/9g11/4ff6ff5fffff9ffffffff6fffff6fffff6ffffffff",
  "fbffff5ffffffaffffefffff8bg156/dg29/bfffffbffffff7ffffbg29/b7g38/7g23/7g13/eeg11/7g14/",
  "7ffffffbfffffffeg58/d7fffffffffbg13/7g34/b7g38/6fcg18/effffdfffbfdfffffffff2fbefffffff",
  "feg20/eg44/efffff7fdg30/6ff7ff6fffffeffffffff7fffff6ffffffffeg16/cg69/eff6fffbf6fffff7",
  "g26/eg173/dfdfffffffff9b9fffffffffbfbg21/dg13/bfffffffffdg29/cg17/4ff6ffffffff9g11/4ff",
  "7fffbf6ff7ff7g26/bbg78/bg16/bg11/bg11/bg154/dfdfffffdg17/dfff9f9g21/7g11/7g25/dg153/dg",
  "17/5fffffdg11/7ff7g14/5g23/7fffffffdg13/"]

/-- Packed bitset 25 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask25 : Nat := sunMask% [
  "g14/eeeg39/6g11/efffff6g11/efffff6fafffefffffffeg312/eg22/eg100/bg11/bg79/7g16/eeg10/e",
  "g11/eg57/7ffffffeg30/bfff2fbfffffbfffafffffebffff6eg17/bffffefdg29/cg47/efffffffffcfff",
  "ffdffffffbfeffeg61/dg10/bg53/bg149/effffefffffffeg29/afffffbffffbaffffeg16/aaffffag59/",
  "6ff7g20/bg11/7g11/eg11/3fffff3g42/eeg33/7g17/6feg27/eeg143/eg22/4ff7ffffffffdffffffff6",
  "fffff6g15/bffff5ffffffaffffefffffefffffeeg150/cffffff7g22/9fffffaffffff6ffffag17/eg51/",
  "7g37/eeg11/7g14/7g11/7ff7g10/eg47/d7fffffffffbg13/7g34/bg39/7fcg27/bfdfffffffff2ffefff",
  "fffffeg65/efffffffc7g29/eff7ff6fffffeff7ff7ff6fffff6ffffffffeg16/cg36/7g35/6fffff6ffff",
  "f7g212/9b9fffffffffbfbg21/dg11/bfbfffffffffdg29/cg17/4ff7ffffffff9g11/0ff7fffbf6ff7ff7",
  "g26/bbg274/dfdfffffdg21/9f9g21/3g11/7g25/dg177/dg11/7ff7g14/5g23/7fffffffdg13/"]

/-- Packed bitset 26 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask26 : Nat := sunMask% [
  "ffffbfffffffffeeeffff6g13/7g20/6fe7ffffeffff7ffff6g13/efff6fa7ffeg265/eg119/bg58/bg11/",
  "bffffffbg41/eg30/7g16/eefffffdfffeeg11/eg11/dg18/dg26/7g37/bfff2fbfffffbfffafffffeffff",
  "f2fbg23/dg29/eg42/efffeefffffffffcg12/eeg287/efffffeg29/ag11/ag23/ag63/2ff7ffffffffbg1",
  "1/bg23/ag11/3fffff27g22/eg19/eg33/7g17/6feg15/7g149/6g29/0ff5ffffffff9ffffffff6g21/bff",
  "ff53fffffaffffefffff8ffdffeeg18/bg40/bg10/effefffaffffeg25/bfffebfeg22/eg11/cffffff7g2",
  "2/9fffffafffffe6ffffag23/dg45/77ffffffeg29/eeg11/7g14/77fffffbffff7ff7g58/d7fffffffffb",
  "g13/7g34/bg27/eg13/cg27/dfdfffffafff0facffffffffeg19/afffag29/eg11/efdfffffc7ffffffffe",
  "feg18/eff7ff4ffffffff7ff7ff6fffff6fffffffcg90/6fffff7fffff7g172/bg27/dfdfffffffff9b9ff",
  "fffffffbfbg21/d7g10/bg11/dg29/cffffffffdffffffff0ff5ffffffff9g11/4ff5fffbf7ff77f7g15/3",
  "g10/9bfcfffffdg254/7g11/dfdfffffdg21/9f9g21/3g11/3fbfffff9g17/dg177/dg29/dg45/"]

/-- Packed bitset 27 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask27 : Nat := sunMask% [
  "ffffbfffffffffceeffffeg13/4g20/7ff7fffeaeff1eefff0g13/efff6fa7ff8ffcfffff5g134/efag29/",
  "eefffffffffbbfffffffffefafffffaeffbffffffbffffbbbg11/efffafffffbg19/eg11/eg17/eg17/bff",
  "fffeg23/bfffffbfffffbg29/bg16/7g30/bg10/7g18/bffff7g34/5fefffffffffcfcfffffefffffffff7",
  "ff7g16/eeff7ffdfffee6ff4fefff6eefff6efffffecfff7ff7ffffffffdefdg16/cg11/dg15/eg19/afff",
  "2fbfffffbfffafcfffffefff2f9fffffdfffffffffag25/bg10/7eg35/bfffeffeffffefffd7dfffcg12/7",
  "cfffefbg149/8g10/eeffffecg11/eg17/ag16/ecdfffaffffff9ffff2ag16/2g30/efffffeg29/ag11/ag",
  "11/eg11/ag33/7g29/6ff6ffffffff33g10/bg11/67f6ffffffffbbfffff3ffff3fffff23feg74/7g17/6g",
  "17/6fffff6ffeff7g29/e6effff6g24/bfffffafff7fe7fff2g16/3afffffeg10/23ffff3ff7g14/6g11/4",
  "g17/4ff4ffffffff9ffffffff6ff0ffffff2g11/bffff52fffff6ffffefffff8bfdff26f7g16/bg27/7ff7",
  "ffffffff73fffffff7fffffffffaf6ffeffeff7fffff62fffff2bfff6fb7ff63feg22/efffffffff77cfff",
  "f6cfffffffffdfccffffffff139dffffaffffffefff2afffffffff3fffffb2dffff6dfffffffff9bg34/77",
  "ffffffeg21/73ffffffeeg10/e6g14/77fffffaeffffff7ffffffff73g36/dg11/dg10/3g13/7fffbbg16/",
  "bbg11/bg10/3f5g14/cf8g11/cg15/efeeffffffff5fdfffffafff2facfffffeffcfecffffffff4fffffff",
  "8fffag29/eg11/efdfffffcg21/7fddffffe6ff7ff4fffff6ff7fd5ff6fefff6fffffffcg33/eg11/eg41/",
  "afe6ffffe6ffefe6ffffffffafbg15/ag143/df9g16/7dfffffffffdfdfffffffff939fffffffffbfbffff",
  "fffffbfdfffffffffd7dffff7ffffbg11/93g16/4g11/cefffffeg10/4ff4ffffffff13fdffffffff0ff5f",
  "ffaf6ff56f6ff9bffff42fffff2g10/9bfcfffag256/5g11/5ecffff7cg11/efffffffff1f9g11/effffff",
  "fff16cfffffffff139ffff28g10/7ffff76g254/"]

/-- Packed bitset 28 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask28 : Nat := sunMask% [
  "ffffbg16/eg13/4g27/eafff9eefff1g13/efff7fa7ff9ffcfffffdg256/eg11/eg17/eg17/bg29/bfffff",
  "bfffffbg77/bg29/bffff7g168/dg15/eg23/ag11/afcfffffefffafdfffffdfffffffffag37/eg39/efff",
  "ffffefffffdg17/cg155/cg10/eeffffecg29/ag16/ecg16/3ag47/eg35/ag11/ag11/eg11/ag75/bg11/b",
  "g23/bffffff7g10/2ffeg92/7g17/7fffff6ffeg33/7fffff6g24/bg11/effff2g16/bag16/ebffffbg17/",
  "6g11/5g17/effeffffffff9ffffffffeff8ffffff2g11/bffffdbfffffeg10/8bffffbg50/7g17/7ffffff",
  "fffbf6ffeffeffffffffeafffff2bfff7fb7ff63g24/efffffffff7fcfffffdfffffffffdfdcffffffff9b",
  "9fffffaffffffefff6afffffffff3ffffffadffff6dfffffffff9bg73/eg11/6g21/afffffff7g69/bg17/",
  "bbg29/bg12/dg14/df9g11/cg17/eeffffffffdfdfffffafffafaeffffffffcfecffffffffcfffffff8fff",
  "bg29/eg13/dfffffcg23/dfffffe6fffffcg16/efffefffffffcg33/eg11/eg41/afeeffffe6ffefeeffff",
  "ffffafbg15/ag143/df9g16/7dfffffffffdfdfffffffff9f9g11/bfffffffffbfdfffffffffdfdffff7ff",
  "ffbg29/dg11/dg17/cff4ffffffff9bg10/8ffdfffbfeffdffeff9bg22/9bfcg260/5g11/7ffffff7g22/9",
  "f9g21/9g12/bfffff3bg10/7g260/"]

/-- Packed bitset 29 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask29 : Nat := sunMask% [
  "g21/eg13/6g20/7ff7ffffeeff7fefff7g13/efff7fa7fffffeg340/bfffffbfffffbg77/bg29/bg51/cfc",
  "g15/7ff7g16/eeff7ffdfffeefff6fefff7ffffffefffffecg15/defdg64/efff2g11/afefffffefff2g17",
  "/ag77/effeffffeg23/cg167/effffecg29/eg16/eeg11/bffff3ag16/bg30/eg35/ag11/ag23/ag75/bg1",
  "1/bg11/67f6ffffffffbg11/3fffff2ffeg74/7g17/6g17/7fffff6g42/eg34/7ff7fff2g16/3ag17/bg34",
  "/5g17/4ff6ffffffff9ffffffff6ff0ffffffag11/bffff53fffffeg10/8bffffeeg46/7ff7fffffffffbg",
  "17/af6ffeffeff7g12/2bfff7fb7ff63feg32/7fcfffffdfffffffffdffeffffffff9f9fffffaffffffeff",
  "ffag23/dfffffffff9g35/77ffffffeg29/eeg11/7g14/77fffffbfffffff7g58/dg10/bg17/bbg29/bg10",
  "/bfdg28/cg17/eeffffffffdfdfffffffff2faeffffffffefeeg16/8fffbg41/efdfffffcg24/dfffff6ff",
  "7ff6ffffffff7ff7ffefffff6fffffffcg87/aff6ffffe6ffffe6ffffffffag17/ag162/7g10/dfdffffff",
  "fff9b9fffffffffbfbg21/d7g10/bg11/dbg28/cg17/4ff4ffffffff9bfdffffffff0ff5fffbf6ff77f6ff",
  "9bg11/3g10/9bfcfffbg276/dg21/9f9g21/3g13/bfffff9g271/"]

/-- Packed bitset 30 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask30 : Nat := sunMask% [
  "ffffbg10/eeffffeg13/7g28/afff7fefff7g13/efff7fa7g268/eg77/bfffffbfffffbg29/bg47/bg29/b",
  "g39/7feg30/7g16/eefffffdfffeefff4fefff6feffffeffffffdg15/dffdg16/eg11/dg15/eg19/afffaf",
  "bfffffbfffbfffffffefffaf9g15/ag77/effeffffefffffdfffdg13/cg155/eg11/effffecg29/eg29/9f",
  "fff7eg47/efffffeg29/ag11/ag11/eg11/ag66/7ffffffffbg11/bg23/bg17/27feg92/7g17/7fffff7g4",
  "2/eg41/2g16/bag16/bg23/6g11/4g17/eff7ffffffff9ffffffff6ff9g18/bffffdbfffffeffffefffff8",
  "bfdffeeg18/bg30/7g27/af7ffeg18/2bfff7fb7ff63feg22/efffffffff7fcfffffdg21/9f9fffffaffff",
  "ffeffffag15/bfdfffffdfffffffff9g35/77ffffffeg29/eeg10/e7g29/7g69/bg17/bbg29/bg27/efag1",
  "1/cg17/efffffffffdfdfffffafffafacffffffffcg11/cfffffffafffag29/eg13/dfffffcg30/efffffc",
  "ffffffff7fd7ff6fffffefffffffcg33/eg53/effefffff7ffffe7ffffffffefbg15/eg145/bg16/7g10/d",
  "g11/9b9g11/bg11/dfffffffffdfdfffffffffbg11/dg17/7g11/cg17/cff5ffffffff9bg10/cffdfffbf7",
  "ff57f7ff9bg11/3g10/9bfcg260/7g11/dfdg27/9f9g21/1g11/bf9fffffbg271/"]

/-- Packed bitset 31 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask31 : Nat := sunMask% [
  "ffffbfffffffffdeeffffeg41/eafff1fefff1g13/efff7fag12/dg256/eg11/eg17/eg17/bg29/bfffffb",
  "fffffbg77/bg29/bg173/dg15/eg35/bfdfffffefffafdg15/ag37/eg42/effffefffdfdg17/cg155/cg10",
  "/eeffffecg29/eg22/ag11/6eg47/efffffeg29/ag11/ag11/eg11/ag75/33g34/bbfffffbg10/2bfeg92/",
  "7g17/7fffff7g36/6fffff6g41/2g16/bag16/bg23/6g11/4g17/eg11/dffffffffefffffffff6g16/deff",
  "fff6ffffefffffcfffffeeg18/bg39/77g17/affffeg18/2ffff6fbfff63g24/efffffffff7fcfffffcg21",
  "/1f9fffffaffffffefff2ag16/adffff6dfffffffff9g163/dg22/3g17/bbg16/bbg11/bg12/dg14/dfcg1",
  "1/cg17/efffffffff5fdfffffefffffeeffffffffdfefffffffffdfffffffefffbg29/eg13/dfffffcg23/",
  "dfffffeffffffcffffffff7fd5ffffefffefffffffcg33/eg11/eg43/eefffff7ffefe7ffffffffafbg15/",
  "ag143/df9g39/979g11/bfffffffffbfdfffffffffdfdffff7ffffbg29/4g11/ceg16/eg11/1bg13/dfffa",
  "ffff5ef7ff9bffffcafffffag10/9bfcfffeg256/5g11/7g29/1f9g21/1fdfffffffff9fffffffbg271/"]

/-- Packed bitset 32 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask32 : Nat := sunMask% [
  "8998fdd9988f89988cffffffeffeeeaf988caf9ddc89d88d89ff8f8d98fc89fcaf8f988c8d988f8fdc8fff",
  "ffffafbeaeabbaae99bf9dffffffafbfag121/8d8ca9c88f88aaaeaf8a8c88f88c89ffffffaf9ddc888c89",
  "ffffff9d9db98afcaabfbfbb8c9c8c888e8fffffff8c8c8caaaeaa999d99ffffffefafafedfcedf8f9a898",
  "f8a88afca898f8bc89f8a9affff8c8faa9f8ffbaffffff88f8aa89f8a88ff8ad8cfcafffffffccfcfcaafa",
  "aa8ff8acffffffafffbffffffffaaaaaffffffaaaeeaaafaaaafaaaaafafffaafaafbbefabafbaaaffffff",
  "affaaaafbaaeaaafafffffffafaefeaaeaabbaaaaaffffffefafeffb88a9ca8cbf8a88888a8c88ffffff8b",
  "8988bf9fd9aac88baacf8a8e98e8eafaaa8b88a8bffbbfaaac8fffffff8fcc9caffeaa8a8888ffffffbfbf",
  "bfffffffcdcfcf89ff8f8b8f9f898fcf8b8f8fff8fdf998f8fc9cf8fcdffff89ffaf898f8f8dff8f8f8f8f",
  "ffffff8d8f8fabafafcdffcfffffffafafef8989c9f88989ababaa8a8d8889f988cdcdccaf8ff8999999ff",
  "ffff8cbba8c8f9aa99d99bffffffc88d9fffffff8c8d8cg18/efafbfffffffcfccdc8f88988f8c988f9898",
  "ffc899efddfc8ff8bf8fdffa8f98b88ff8ba8ff898ffffffcffcdfffffffef8c9eafaaffcf88f8ffffffff",
  "afbfddcecfdf9b99aaaaaa8a8e88cccecc898ef8af8fd88f8a8d88ff8fce9aaf88faea89aa88affaae888e",
  "g14/aaaaaa8c8f88ffffffefbfaf8dff89dcff8f8cff89ceffce8cff888dfffaaffff88cff89fdff8aceff",
  "ec9cffaacdffdc8cff8c8dff8fffffff9cff8cffffff8cff88ffffffafffafa98cf9c888ffc888f88f8cf8",
  "8888f8ffffffaf8df8898af988cfff9d99f988f8fa8988fc8c98fcc89cffffffff8d8efcbfaafaccccfcff",
  "ffffafafff899899d88898aaabbfffffff888c99abfbbaafaffaf88899f8ff9a9d99b9fcfcfe8988989f99",
  "9d999d9fffffff8c8c9cfaeabacccfdcg12/af8899f88898c8888aaaaeba888888ffffffaf8ff888f98988",
  "cf8accddec98f8aeg12/a88c8fffffff8dcc8caaabag15/afafc9889bc888dbcc889acaac9affa89bc988f",
  "aefcddacccddfc8cfbacc98bac9f8bfc9889afd999fe8cc9fffffffcf8efeeaeabad8889affffffffbfbfa",
  "9988bf8f88ae88f9aaa8d9aa8c88bb9888aaf8fdaa8888ba9cf8bffffffecfdeea98a8aec988ef8cc8ffff",
  "fffaeaeafbfaaaab8888affffffafafefcfcfcdcf888ccfcfcccf8d88cff88acf8888ef8dd8ef8989cfcf8",
  "fcf98aecff8aacf8888cf9ffccf8c8fffffffcf8e8eeffaaag25/9f999f8f898cafd88d8f8f8c9f8f8effd",
  "f8c8f889ccffceccf8afccfcaaffffffdff9bdc8fc8fffffffccfc9ceafaeac8f888ffffffefffaffd888b",
  "d9d99988888c8a8cc998c8888d888faf9dd98e8889ffffffeebfaadaf8aa8988fc8c988cf88c8fffffff8c",
  "8c8eeeefee999999ffffffafafaf998f89cccffc88ff888e8f88888f98f98f88ff8fd8888f8988cf8faebf",
  "aaf8ffaa8f8f8c9f9f8cc88fafffffff8c8ffdaaafaacc8f88ffffffafafaff989cbd8a9c8c8f9d8cb8dca",
  "c889c8c9f9c9ff8dd8c889c9eaffeacc99e8ffffffd99dd9cc99cdc88defffffffce8dcceaabeac88bc8ff",
  "ffffefafef8fa8bbcf88aa8f88baefccee8f88fa9f99fbaf9dfa9f88abcfcfee8f9aaf8ff8ae8f88aa9f99",
  "ffff8cafffffff8f8caeafaaeag12/afafafb999bbd9999b9999bbbbbffb9f999bddffdfbfbdfbddddff99",
  "df9b9d99fff9ffbbbfbbbb9d999f999d9fffffffddfd9fbbbbbb999b9bffffffffbfbf8f888bc888c88af8",
  "88fa8c8a8cf888cdccccbf8dd8f9999988cf8a8e98a888f8aa89af88ffffffcccccfffffff8c8cfcffffff",
  "8f888cffffffafafaf8f8c89ce88889e888ffe8ca8fe8c888f88a8efcddc8e88898ecf8f8e98a8defcfe8f",
  "98c88e988c8e8c8fffffff8fcc8eaeaaaa8e8888ffffffafffaf9ff99fdfff9f9ffb9fbffd9fbffd9ffff9",
  "9ffffddf9ffb9f9fff9f9ff9bffffdffdfffffbfff9f9ffd9fffffff9ffd9fbffbbf9ff99fffffffbfffbf",
  "89ac8fcb8c88898c889b8c88a99c9c999d99af8dd8898c8d89cf8fafbeaa89fcbaffffff8ddc8e898c8fff",
  "ffff8d8cfcefeeeeabaeaaffffffafafafb99d99fdddddbfbfbb9b9d9999bd99999dbbbf9dd9999f9999df",
  "9bddfdfd99fdbb9f9d9b9f9f9d999dffffffff9d9dfdbbbfbbg12/bfffbf8988a9ccceec8cffa9ca8ca888",
  "89afefeeeeafaffaddccfd88cfea8c98a88df8aa89c8ba8c98ac8b8fag13/eeefeffaabaaffffffafafag1",
  "21/"]

/-- Packed bitset 33 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask33 : Nat := sunMask% [
  "8998fdc9988f89988cffffffeffeee8f988caf9ddc89988d89ff8f8d98fc89f8af8f988c8d988f8f9c8fff",
  "ffffafbeaeabbaae999f9dffffffafbfag121/898c89c88f88aaaeaf8a8c88f88c89ffffffaf8dd8888c89",
  "ffffff9d9db988fcaabbbfbb8c9c8c888c8fffffff8c8c8caaaeaa999d99ffffffafafafcdfcedf8f8a888",
  "f8a88afca888f8b889f8a9affdf888f8a9f8ffbaffffff88f8aa89f8a88ff8ad88fcafffffff8cfcfcaafa",
  "aa8ff8a8ffffffafffbffffffffaaaaaffffffaaaeaaaafaaaabaaaaafafffaafaafaaefabaebaaaffffff",
  "abfaaaaebaaeaaafafffffffaeaefeaaaaabaaaaaaffffffafafaffb8889ca889f8a88888a8c88ffffff8b",
  "8988bf9fd98a88898acf8a8e98a8aafaaa8b8888bfbbbf8a8c8fffffff8e8c9caffaaa8a8888ffffffbfbf",
  "bfffffffcdcfcf89ff8f8b8f9f898f8f898f8fff8fdf898f8f89cf8fcddfff89ffaf898f8f8dff8f8f8f8f",
  "ffffff8d8f8fabafafcdffcfffffffafafaf898989f88989aaabaa8a8d8888f988cdcdccaf8df8999999ff",
  "ffff8c99a888f9aa999999ffffff888d9fffffff8c8d8cg18/afafbfffffffcfccdc8f88988f8c988f8898",
  "ff8899efcdfc8ff89f8fcffa8f98b88ff8ba8ff898ffffffcffcdfffffff8f8c9cafaabf8f88f8ffffffff",
  "afbfcdcecddf9b99aaaaaa8a8e88cccecc898af8af8fd88f8a8988ff8f8c9aaf88faaa898a88affaae888e",
  "g14/aaaaaa888f88ffffffafafaf8dff89ccff8f8cff89ceffcc8cff888dfff8affff88cff89fcff8accff",
  "ec8cffaacdffdc8cff8c8cff8fffffff8cff8cffffff8cff88ffffffafffaf8988f9c888ff8888f88f8cf8",
  "8888f8ffffffaf8df88888f988cfff9d99f988f8fa8988f88c98fc888cffffffff8c8cfcafaafaccccfcff",
  "ffffafafff898899c88898aaaabfffffff888899abfbbaafaffaf88899f8ff9a9d99b9fcfcfe8988989f99",
  "9d999d9fffffff8c8c9cfaaabacccfdcg12/8f8899f88898888888aaaeba888888ffffffaf8ff888f98988",
  "cf8accddec88f8aag12/888c8fffffff8c8c8caaabag15/afafc9889bc8889bc8889aca8c9aff889bc988f",
  "aef8ddacccddfc8cf9acc98bac8f8bfc9889add999fc88c9fffffffcf8c9eeaaabac8889affffffffafbfa",
  "9888bf8f88aa88f9aaa8c9aa8888ba9888aaf8fdaa8888ba8cf8bffffffecfdeea9888aac988ef88c8ffff",
  "fffaeaeafafaaaaa8888affffffafafafcfcfcdcf8888cfcfcccf8c88cff888cf8888ef8dd8cf8989cfcf8",
  "fcf98a8cff8aacf8888cf9ffccf8c8fffffffcf8c8ceffaaag24/d9f999f8f898cafd88c8f8f8c9f8f8eff",
  "dd8c8f889ccffceccf8afc8f8aaffffffdff99dc8fc8fffffffccfc9ceafaaac8f888ffffffefffaff9888",
  "9d999998888888a8c8988888889888faf8dd9888889ffffffaebfaa88f8aa8988f88c988cf88c8fffffff8",
  "c8c8ceeefee999999ffffffafafaf898f89cccffc88ff888a8f88888f98f98f88ff8fd8888f8988cf8faeb",
  "faaf8ffaa8f8f888f9f8c888f8fffffff8c8ffdaaafaa888f88ffffffafafaff989c9c889c8c8f9d8ca8dc",
  "8c889c8c9f9c9ef8dd8c889c9eaefeacc99e8ffffffd999d9cc99cdc88dcfffffffcc8dcceaabeac889c8f",
  "fffffefafef8f88bbcf88aa8f88bacfccee8f88fa9f99fbaf8dfa8f88abcfcfee8f98af8ff8aa8f88aa9f9",
  "9ffff8cafffffff8f8caeafaaaag12/afafaf99999bd9999b99999bbbbfbb9f999bddfddfbf9ddbdddddf9",
  "9df9b9d99bff9ffbbbfbbbb9d999f999d9fffffff9dfd9fbbbbbb99999bffffffbfbfbf8f8889c8888888f",
  "888fa8c8888f888cdccccaf8dd8f9999988cf8a8c98a888f8aa898f88ffffffcccccfffffff8c8cfcfffff",
  "f8f8888ffffffafafaf8f8889ce88888e888ffe8c88fe88888f8888efcddc8e88898ecf8f8e98a8cefcfe8",
  "f88888e988c8e8c8fffffff8e8c8caeaaaa8e8888ffffffafffaf9ff99fdfff9f9ff99f9ffd9f9ff99ffff",
  "99fbffddf9ff99f9fff9f9ff9bffffdffdfffff9fff9f9ffd9fffffff9ffd9fbffbbf9ff99fffffffbfffb",
  "f898c8fc98c88898c888b8c88898c98999d99af8dd8898c8989cf8fafbeaa89fcbaffffff8d9c8c898c8ff",
  "fffff8d8cfcefeeeeabaeaaffffffafafaf999d99fdddddbbbfbb9b9d99999d99999d99bf9dd9999d9999d",
  "f9bddddfd99fdbb9f9d999f9f9d999dffffffff9d9dfdbbbfbbg12/bfffbf8988a9ccccec88ffa98a8ca88",
  "889afefeeeeafaffaccccfd88cfaa8c98a888f8aa8988b88c98ac888fag13/eeefeffaabaaffffffafafag",
  "121/"]

/-- Packed bitset 34 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask34 : Nat := sunMask% [
  "9b9fffd9ff9g19/bfdfddg12/d9ffbfffffffbfffbf9f9fdd9f9fdg290/bfdbffffcefaafcaffdffffaffc",
  "ffag23/efffefedfceffffceffdffeffffffffcfcg11/dg136/bff9ffbfffcfcfedff8f8dffffffcfcfd9f",
  "ffffbffffffefdfabg10/bbcf9fedg10/cg19/cfcfdg25/efffcfbb9f9fefdfcfffdfdfffffdfffffffe9f",
  "fafffffffafffbfffffffafffefbfbfefffffffffdfcfffffffedffdg13/9f9fd9f99d99ffffff9b8d9fff",
  "ffffffefffbffffbg18/dfffaf99ff9g55/dffdddcfecddcfecdd8fbffdffedfdeffdffffffffcg17/8fff",
  "dg33/ecg16/dfdfffdffdfffeeffececfffffffffeeg30/effffecdg31/ccfdg13/9ffff9dfff9fffffddc",
  "fffff8ffff9cffffbbg15/afffffff9fffafffffff8fffff9fffcg12/dffffff8fffdbg13/bbffbfbg10/a",
  "fffffabbfffffffffaffffbffffffeag16/abffffaebffffafeg11/effffffffeefeg26/eg11/efefffeg1",
  "8/eg16/eg24/eeeg26/bffffffffd9dfffccfbffebg34/dffdfffeg17/eg10/ccdg148/dffffddfffcg17/",
  "aefbffffdffffffff9fffbg10/eff9fefffc9dcff8fcdffffffffeeg10/88cdg25/efefefefefefffffebe",
  "ffefffffffbffffffefffaffffeffefffabffbeafefbfffffbeg10/eeg33/bfffffffefffbfffffbg23/ef",
  "ffffffeg33/efeg146/db9fffdddffddffffddfdffdd99fffffbffbg13/bg15/bdfdffdffffffd99g23/bf",
  "fbg13/bffdbf9fdd9effdddebg52/ecfddff9fdfffffffffefdddfffffffcffdg13/bg10/bg12/bfaffbff",
  "ffffbg20/effffffbffffeffbfffffffeg11/eg27/bfffffd99dffffffffbbbfffffffffdfffffbffdffff",
  "ffffddg16/bfbfff9d9dg15/dfdffffffff99bg137/bffbg16/bdff9f9fefcffdeg11/efdfbg13/efffffe",
  "fdfdg15/cfdfffffffff8fdg255/bg17/bfbfffffffffbg31/bfffffbfffffffffbg39/bfbffbddfffffff",
  "feffaafaf999feffffeffbffffbfffffff9ffebfffcff9fffabd9fcbfffffff9b8feg20/aaffbg132/"]

/-- Packed bitset 35 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask35 : Nat := sunMask% [
  "dfdfffdfff9g23/dg29/bfffdfdfffdfdg292/dfffffcffaafcffffffffaffcffbg23/effffffdfdfffffc",
  "fffdg11/cfcg11/dg266/efffffbbdg39/ag11/bfffffbg13/dfffffffffeg143/dffddfefeeffcffcdd8f",
  "fffdfffdg14/dg17/eg37/ecg16/dfdfffdffffffeffffdfdg47/cg33/cg15/9ffffddfffbffffffdcffff",
  "f8ffff9cg21/afffffffbfffafffffff8fffff9fffeg19/cg18/bg16/afffffabg10/bg11/eg17/abffffa",
  "efffffafeg11/eg38/eg11/efffffeg35/eg53/bffffffffdfffffdffffffbg34/dffffffeg17/eg10/deg",
  "178/eg30/eg11/effffeg22/eeg26/efefffefffefffffebeffefffffffbg10/affffeffefffabffffffeg",
  "288/bffffdfffffdffffddffffddg54/9g49/dfbeffffdebg52/ecfdfff9fdfffffffffefdg26/bg10/bg1",
  "2/bfeffbg27/eg14/bfffffffeg11/eg27/bfffffdfddffffffffbbg10/dfffffbffdg26/bfffff9dddg15",
  "/dfdffffffff9g159/bfffff9g47/dg15/eg11/eg319/bg55/bfffffdg15/af9fffeffffeffbg15/ebfffc",
  "ff9ffffbffffbfffffff9feg23/eg135/"]

/-- Packed bitset 36 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask36 : Nat := sunMask% [
  "g10/bg19/bg29/bfffffbfbfffffbg300/cffaafcfffdffffaffcg26/effffffdfdfffffcfffdg11/cfcg1",
  "1/dg139/dffbfffcfcffdg32/dfag15/bg33/dfdg27/efffffbb9fffefdg21/e9g10/ag17/bfbg11/dffff",
  "fffffeg17/9f9fddffbfbfffffff9b9d9g13/bg27/af99ff9g61/cfeefdcffcdf8fbffdfffdfffffdfffff",
  "fffdg17/8fffdg33/ecg16/dfdg10/effffdfdg10/eg36/cdg31/ecg15/dffffdffffbffffffdcfffff8ff",
  "ffdcg21/afffffffbfffafffffffcfffff9fffdg19/cg19/bg15/afffffabbfffffffffbg29/efffffeebf",
  "fffafeg11/effffffffeefeg26/eg11/efffffeg35/eg68/cfffffeg35/dffffffeg28/ccg178/eg47/eg2",
  "2/eeg36/efffffeg23/affffeffffffafffbfafffbg60/efffffffffbg31/eg35/eg148/bg46/bg54/bg32",
  "/debg52/eefffff9g11/effdg25/bg23/bfafffffffffbg20/eg22/eg39/bfffffffbfffffffffbbbfffff",
  "ffffdffffffffdfffffffffdg16/bfbfffdfddg15/dfdffffffffdbbg137/bg23/9fffeffffdg12/efdg15",
  "/efffffffdg29/8g257/bg61/bg15/bg39/bfbg16/abfaf999feffffeffbg15/effffcffbfffffd9fdbfff",
  "ffff9f8g22/aag135/"]

/-- Packed bitset 37 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask37 : Nat := sunMask% [
  "ff9g32/dg16/bg11/bfff9fdfff9g300/cefaafeafffffffaffeffeg23/efffeffdfdfffffdfffdg11/cfc",
  "g11/dg266/efffffbbffffeg23/eg11/ag17/bfbg22/dg154/cffcdf8fbffdffefffeffdffffffffcg17/a",
  "g37/ecg16/dfdg10/eeffefecg10/eg30/efffffcg32/cg16/dffffdg11/dcfffff8ffffdcg21/ag11/ag1",
  "3/9g43/bg15/afffffag11/eg29/efffffefbffffefeg21/efeg38/efffffeg35/eg24/eg28/bg14/ccfbf",
  "ffbg34/dffffffeg28/cdg177/eeg42/effffeg10/eg11/eeg30/efefffefffffefeg21/affffeffefffaf",
  "ffbfafefbffffffeg11/eg292/bfffffbg207/bg23/bfag30/eg22/eg39/bg17/bbg10/dffffffffdfffff",
  "fffdg19/bfffdf9dg15/dfdg148/bg23/9fffffeffdeg29/efffffefdg17/cg11/cg257/bg19/bffffffff",
  "fbg31/bfffffbfffffffffbg39/bfbg16/affaf9f9feg23/efffffff9fffffffffbfffffff9f8g22/eeg13",
  "5/"]

/-- Packed bitset 38 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask38 : Nat := sunMask% [
  "ffdg31/dg17/bg11/bfffdfdfffdfdg298/cefaafeafffffffaffcg26/efffeffdfcfffffceffdffefffff",
  "fffdfdg11/dg266/efffefbbff9g11/dg17/bfffffffafffbfffffffbfffffbfffeg11/dfffffffedg148/",
  "efeeffcffcdf8ffffdfffdg14/cg17/eg37/ecg134/9ffffdg11/dcfffff8ffff9cg21/ag11/afffffffcf",
  "ffff9fffeg19/cg35/afffffag11/bffffbffffffeg23/affffffefeg20/eefeg26/eg11/efefffeg35/eg",
  "53/bg14/ccfffffbg41/eg17/eg10/ddg178/effffffdg26/9feffffffeff9fcdg21/eeg30/efefffeffff",
  "febeg10/bg10/afffffffefffabffffag306/dffffffffdg38/bg13/dg160/bg25/eg42/eg10/eg39/bg17",
  "/bbg10/dfffffbffdffffffffdg17/bfffff9fddg15/dfdffffffff9g159/bfffff9g47/dg17/dffffffff",
  "feg319/bg55/bg18/affaf9fdfefffffffbg15/efffffff9fffafffffbfffffff9fcg22/eeg135/"]

/-- Packed bitset 39 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask39 : Nat := sunMask% [
  "ef9ffdg18/efffefafdfcdefffdfcbff8dcfffcfff9ffdabffafaf9fcdcf9fff9fff9fffffffafbfafabbf",
  "ag13/bfbfbg241/efffedfffffffcfced8afcafddffff8ffcedefffffccfeeffdffbfffffffeeffef99fcf",
  "ddffcfd9cffbffffffffcfcffaaffafcffcfdffffffbfffbg123/cfedffbfffcecccdg12/dbddddffffdfe",
  "edccfefdf8fffbfffebfeafcb8fadffffffffac9fffffffffdd9fefffafca9cfdffffffffbfbg13/cdffff",
  "8f9fffcdcfff8fcfffffffffdd9fffcddfffffffffag11/cfffffff8fffffffffad9fffafafffcdg16/af8",
  "fcdg12/8b9fffffffffcdcdcdffffffd99ffdfffffffdbfffeaffef99fd9fffffffd88d9fffffffacbd8g2",
  "1/bfbg25/8f9f9fffcdffeffdfffffebfcfdfffff9cfdffffff8ffcdg19/efbebfbfafffdf8cfdg10/bfff",
  "cfcfffbfffeefeefcedecfcdcfcfabfeffeg11/ceffcfffffffbbffff89ae8dffffff999g22/eag11/bfff",
  "efffedfffffffdfffdcfffff8dffbf8dffffefffffdcfffdfdffaffefffdbfffafddfffdffffed9dffbfff",
  "ffffbcffbfffffffcffffdffffffbfffbfffbfffffbffffeffffafffffabbfffffffffefffffebbeg10/bf",
  "ffffffffeffeffeebefffabeffffffffafbeffbfbfffeefeffffffffbg29/abffffabffffeg12/eg16/abg",
  "22/aefffffaffffeeg16/bf8fffffbfffdccccfbabebfbbag15/d8ff8ddcdf8ffcddfdfffeeg14/abebfff",
  "ffffbddc8fbaefeg15/bfbfffcfffffbfffceffffcabfffffffffebeefffffdffcedfffeefffffe9cffebf",
  "effcb8cffff9dfffeceffffffffefdeffefefffdb9dg10/bfffefffeg14/effffabefefbbeeefefffffeef",
  "fffffffefffffffeeffffbfeeeffffffffaeeffffffffaffeefbfeffffaeeg16/dfddffbfffffdfcdffddc",
  "fffff8fffffcdfffddfff9d8dffdf8fffbefffffeafff9f8dffbffdffdcg10/bebfffffag32/cfcffcafff",
  "ff9ffffd9fcffeffdffffffffccfffffcfcffeefeg14/ddfdffffffffecfcffeag144/bfffffffffeeffef",
  "ffbfbfebafbfffefefffffffeabfafeeffaffebfffffffffefefeffffffffeefffffffffeebfffeaafafff",
  "bg23/bffffcffddcbbfcfc9afcfe9ffffffffdfc8ffcdfffffffcbffdg12/eebfeff8ag15/eeag17/bfffa",
  "feg21/afafffffffffeffffffffeafefffefffbeffeffeeg15/aebfffffffaffeefafag15/bfbfbfbfffff",
  "ffbfffddddffbbbfffffffffddffdffffdffffffffdddf9fffbg11/bfbfdf9dg15/dfddfffffffd9bg15/b",
  "f9fdfffbffffffddfffdd9f9g19/9d9fffdf9fff9dffffffbf9fff9fffffffdffddfffffffffddffffffff",
  "df9dffffffffbfbfbfff8ffdffbg10/edfffff8fff8fcffdefffffde9ffdcedfffffdffdfeffffafffffce",
  "9ffdg12/afdfffaebffffe8ffdffffffbfffffbfffdg11/dfbffdbfffffbfffffdffffddfdfff9fdfff9g1",
  "3/dg23/bffd9fbfffbfdffdg134/bf9g15/bbbfbffdffdfbfddfffffddfff9f9ffffffffdffffffffbfbf9",
  "d9fffffffb99dg32/bfffffaf8feffffffffcffefeabfaf999fffefefefeffffffddfffcfffeffcffffeff",
  "fff89ffbfee9fef9b8fbg20/aafffffffffbfbfbg121/"]

/-- Packed bitset 40 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask40 : Nat := sunMask% [
  "g30/bg29/bfffffbfbfffffbg22/bbfbg272/efcffbbfdfffdffffaffcg26/efffffbbfdfffffcfffcg11/",
  "cfcffbafffffffdg142/bfffdfdffdg32/dfbg11/bfffbg23/dfdfffffbfdf9g27/efffffbf9fffeddg21/",
  "eddfffffffffag19/9g11/dfffefffffeg17/bfbfdg13/9b9g13/eg29/ef9bffdg73/8fbfbffffdfffffdf",
  "fffffffdg17/8fffdg25/bfefffffacg16/dfdg15/dfdg47/dg66/dffffff8fffffcg21/afffffffbfffag",
  "13/9fffbg19/cg19/bg10/effffbfffffabbg39/effffffebefffabeg11/effbfffffeefeg38/efffffeg3",
  "5/eg30/eg24/dg11/cccg32/ddfeffffdffffffeg27/dccfffefeg21/dfffffbfffdfffffdfbg18/dg17/d",
  "ffffffffdb9dffff9dffffdg11/dfffffffffdb9dg38/afefefbffeeg25/eg18/efeg14/bfeffffeeeg30/",
  "eg11/eg23/affffeffffffafffbfafffbffffffeg18/ag32/efefffbg28/eefffffffeffeg30/efeffeeg1",
  "44/bg22/bbg77/bg23/bffffefffdfbbg51/eebfeff9g16/efbg21/bg23/afag21/efffeffffeffefffeg1",
  "5/afbg10/eefafeg263/bg23/8fffeffffdg12/efdg23/dg21/efbfffff8g15/bfffdg11/dfbffdg17/ddg",
  "52/ddfbffffffffdg136/9g15/bbbfbffdffffbffffffffdg24/bfbffdffffffffbdfdg51/effeffbbfbg1",
  "1/eg17/eg13/dbffbfff9fff9b8g22/aag135/"]

/-- Packed bitset 41 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask41 : Nat := sunMask% [
  "g30/afffffefffffebffffefffefffbfffafffefafbfefffbfffbfffbfffffffefffefebbfeg272/cfcff9",
  "bfdffffffff8ffcffefffffccfefffdg10/efffffbbfdfffffdffdcg11/cfffffefffffffdg146/cecceg1",
  "3/dfddddffffdfeedcdfffdf8fffbfffefffbfebbfag10/cbfffffffffdfdfefffafeb9cfdg24/cdffff9f",
  "9fffffffff8fcg15/cddfffffffffag19/8fffffffffeddfffafafffeg35/bbg23/9fffdg16/efbbfddfff",
  "ffffffefffffffffecffcg57/edffeffdfffffeg10/bfffffffff8ffddg19/efffffbfefffffacfdg32/df",
  "dg43/dfffdfffffffdfdg69/ag21/afffffffbfffag13/bg23/eg30/effffbg17/efffffebbg11/bffffff",
  "fffeffffffefffffabfffffffffefffffbfbfffeeg46/efffffeg29/bbg29/affffeeg28/dffccg25/ddff",
  "cfdcdfcffcddfdffffeg14/efefffffffffddfcffeefeg27/bffffeffffdbbfffffffffefeefffffdffced",
  "g11/9dg16/9dffffceffffffffefdfffefeffffb9dg44/bfeeffeg23/efffffffeg10/efeg14/bfefffffe",
  "eg30/cffffddg12/dfffddfffbfefffff8ffffeffffffafffffffffbffdfffcg18/bg32/efcffdbg10/dff",
  "dffeffdffffffffcffffffefcg20/dffdffffffffeeffffeeg162/bfbg20/bbfbfffffffffbg47/bg23/bf",
  "ffffffffdfbfdg19/cdffcdfffffffdbg17/bfeff9bg15/efbg66/ebfffffeffffeffefffeg15/aeffffff",
  "ffefffffafag149/bg11/dd9g21/9f9fffdfffff9dffffffbfdfff9fffffffdffdg22/9dg44/cfcffdefff",
  "ffdf9ffdcedfffffdffdg13/e9ffdg12/efdfffefbffffe8ffdg28/dfbfffbg16/ddfdfff9fdfffdg41/df",
  "bfffbffffdg152/bfbfbfffffffbfdffffffdffff9fbffffffffdffffffffbfbf9dffffffffbdg70/efffe",
  "feffffffddg10/dffffefffff8bffbfff9fff9b9fbg20/abg135/"]

/-- Packed bitset 42 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask42 : Nat := sunMask% [
  "g43/bffbfffffeffffffffbffafffbfefffbg17/bfaffbbfbg17/bg256/cefaaffafffffffafffefefffff",
  "effeefffffbfffffffeeffefbbfcfdfffdg15/cffffaaffaffffdfdg134/dfffffffffdfdfdg27/dfdg17/",
  "bfdf9fbdffffffffbg11/df9fffffbfff9ffdg10/bg13/cfffff8g11/8fcg27/ag19/8fffffffffbddfffa",
  "fag39/abg23/b9g16/effefbffddg19/acbfcg149/dfffffffeffeeffefecfffffffebg16/eeffeg13/8bf",
  "e8fffffff9g24/eg46/8fffffeg15/ag11/ag11/efdg11/beg22/bfffbg19/ag17/efffffefbg35/bfffff",
  "ffffbfbfffbfbg15/bg35/efffffeg60/eg36/eeefbafebg20/affag16/eeg15/beffffffffbfffafbaefe",
  "g21/dfffffffffcfffffceg10/efeffffffdffcedfffeefffffffcffeffeg10/9dffffceffffffffefdfff",
  "efefffffbdg44/bbffffefffffeg17/eeffffffeeg10/eeg14/bfeg23/dfdfffffffffdfcfffffcg11/cdf",
  "ffddfff9d8dffffaffffefffffeafffffffffbffffffcg10/bfffffffbg34/cffcag16/eg11/eefffffffc",
  "fffeg28/eeg200/bg39/bg11/bg31/dfefffcfffffffebffffffffdfefffcdg11/dg14/bfefffeg15/efag",
  "21/bg44/effffffeffffeffeffeeg15/afffffffffefffffafag141/bfdfdg17/bg21/9f9g10/dffffffff",
  "9fff9fffffffdffddfffffffffdg12/dg16/dg27/efcffdefffffff9ffdg11/dg14/9g15/efdfffefbffff",
  "f8g257/dg15/bbffbfffffffbfdffffffddfff9f9g17/bfbf9dffffffffbg41/bg33/efffffffffdg21/9b",
  "ffbfffffff9f9g22/abfffffffffbg125/"]

/-- Packed bitset 43 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask43 : Nat := sunMask% [
  "ff9ffdg29/dfffffffbg20/bfff9fdfff9g17/bfbg280/cefaafeafffffffafffffeffffffdg16/efffeff",
  "dfdfffffdfffcg11/cfcg11/dg266/efffffbfffffefcfffefeg10/d9fffeg11/ag11/efffffff8g11/dg1",
  "0/dg18/bfddg12/abg23/9bg19/efb9fd9g73/8fbfbfffefffeffdffffffbfeg10/dffffff8fffdg21/bg1",
  "1/ecfdg14/dfdfffffffeffeefeefecfffffffefffffeg11/eeffeg13/efffcffffffffddg22/eg21/dg11",
  "/dcfffffdfffffcg16/dffffaffffffdffffag13/9g28/dg14/bg15/afffffafbfffffffffefffffffbg21",
  "/efffffeffefffefeg21/efeg38/efffffefffffeg12/eg16/eg24/eg43/ccfbffebg23/9dfffffffffdfd",
  "ffffeg16/eg11/c8g27/dfffffffffcfffffeeg10/efeffffffdffdfdg12/cffeg13/ddffffceg10/deg10",
  "/ddg38/afefffbfefffeg23/eg20/eg22/eeg18/ddg10/cdffffcfffffcfffffdffffdffffbd9dffffafff",
  "feffffffafffbf8dffbffffffcg10/beg41/efffbg29/efffffffeg33/efeg148/bg23/bg77/bg31/ddeff",
  "fcg20/9ffddg24/eebfeff9g40/bg23/afeg19/bg13/efffeg15/ag174/ddffffdg22/9f9g19/9fff9g21/",
  "ddg11/dg16/bg23/8fffefeffdefffffff9ffdg11/dffffffefffffefdg17/dg11/8g257/9g19/bfffffdf",
  "bffffffffddfff9f9g17/bfbf9d9fffffffbf9g39/bfbg21/9f9g16/ddfffffffeg13/d9ffbfffffff9f8g",
  "22/eag135/"]

/-- Packed bitset 44 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask44 : Nat := sunMask% [
  "ffdffdfffffffffceg15/bffcfffffffbfbbfffffaffffffffbfcafff98afff9fbg15/bfaffffffffbbffd",
  "g136/bfffffffefefffaag22/bbffbfffffffbfffbfabffaebfbfbfffffafbaafbfffffffefffafaaafeff",
  "bbg30/cefaafeafffffffafffaffffffffdffffffffbfffffffecfcefb9f8fffff9bffffcbfffffffeffff",
  "fbafaeffffdg266/cfffdf9fff9f9fbfdf8fefffffffff9dbf9fffffbfcfffffadffaf9dbfdfffffaf9faf",
  "9fffffffbfff9fafafeffdg20/ddffffffffefffaaffffffff9g13/b9bb9fffffffafffeffcffefb9d99g1",
  "9/af8f8g145/dfffdfffffffeffeef8afe8fffffffeg17/aeffafcffffffffeef89fa8ffffaff9ag23/cg1",
  "6/dfffbdffffffcfffefcfffef9fffff8ffffeg11/dffffaecffffcffffaecffffdfeffafdg11/bg16/eg1",
  "2/bg13/efffafffffbg17/bfbbg29/bffffbg15/bfabfefefffeg14/dfddg20/dfdfeffffeffffffffdffd",
  "fefffefffffdffffffedcg21/efcffffeeffeg20/df9dffffffefdccfbafebfbfbg16/bff9dg10/edbaf8g",
  "15/abebfffffffafdf8faabbeg21/dfdfffffffcfcfffeefedfffffffefeffeffffffdddfdfeefffecffff",
  "feffeg10/ddfffecedfffffffefcfffefeefffeccfeg36/bfffffbbg28/eeffffffeaeffeffeffaeefffff",
  "fffafefefbfeaeg33/dfcfcfff8fffff9fcfbfcdffffffff999defffaffffffeeff8afff9f8dff9ffffffc",
  "9fffffffefbfffeffafeg260/dfddg10/dfffffffffbffffbbg10/ddfdg14/9ffffffdfddff9fffffdg11/",
  "dffffbbfffff9ffdg14/dfffffffffefffdfefffcfffdfdfedffcfffffffffdfddeeffefeffffcfffffffd",
  "dfddfeffeffecg15/eeefeeg18/bg13/efffefffffbfffffffbg20/eafffafefffeeafefafffffffffafbg",
  "13/afaffeg138/9fdf9g10/ddffbff9f9g18/b9f9fbfffff9fffbfffffff9fbf9fffffffdfdddfffffffbf",
  "9g12/dg16/dffdffffffffccg10/9fffefaffcffffffff99fdffffffeffffdfffcffeffaffff99ffffccff",
  "ffffffefcfffefbafeffacg256/dg16/bffbfbfff9fbfffbfffffffff9f9g13/bbfdbfbf9d9fffffffbb9f",
  "ffffffffbfbg27/bfffbg19/9f9fbfffefeffffffffddfffbfffef9fffbffdffff99cfbfffffff9f8fbg14",
  "/eefeffaag135/"]

/-- Packed bitset 45 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask45 : Nat := sunMask% [
  "ffdffdg26/bffdg16/bffffffffbffbfff9fbfff9g17/bfbg280/cefaafeafffffffag12/dg16/ecffeffd",
  "fcfffffdfffffeg23/dg266/efffffbfff9fffffdfefeg10/dbf9fffffbfefffffadffbg11/efbfafdg11/",
  "9ffffffffdg260/dfffffffeffeefeefecfffffffeg17/efffeg10/eeffdfecffffffffeg23/cg16/dffff",
  "dg12/cfffefbfffffcg16/dffffafcffffdffffag11/efdg41/bg17/afffffbg19/bg58/eg140/ddffffff",
  "fffccfbfffbg23/9dg10/edfffcg17/eg12/9g27/dfdfffffffcfffffeeffdfffffffefefffffffffdddfd",
  "fffffffcffffffffeg10/ddfffecedfffffffffcg11/ddg38/bfffffbbg28/effffffffefffffffffbfeg1",
  "0/eg41/dfcfffff8fffff9fffffdfffffffff9d9dffffag10/cafff9f8fff9ffffffcg10/bg293/bfffffb",
  "g10/ddg35/dg11/dg11/dffdg24/efffdfefffefffffdfedffdg11/ddg25/effeffeeg39/bg23/bg29/aff",
  "fafffffefffefefffffffffag159/9fdfdg11/dffbg23/b9f9fffffff9fffbfffffffffbf9g21/dg41/dg1",
  "1/9fffefeffdffffffff9ffdffffffeffffdg14/9g17/cg11/eg257/dg19/bfffffdfbg13/9f9g16/dbfff",
  "9d9fffffffbf9g39/bg23/bf9fffffeg10/ddfffffffef9fffbffdfffff9cfbfffffff9f8g22/eeg135/"]

/-- Packed bitset 46 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask46 : Nat := sunMask% [
  "g35/cg16/eg11/afff9fefff9g17/bfag280/cefafffefffffffafffeg17/bg16/cfffffdfffffcfffffff",
  "fefffffbffffffffdg266/cfffdf9g11/8feg21/cfffffafffffdfffdfffffef9fafdg13/afag65/bfffff",
  "ffffafffffffffefbffddg169/dfffdfffffffeffeefeffecfffffffeg17/efffag13/cffecffffeff9g41",
  "/dfffbg11/efcfffefffffff8g21/afcfffffffffag11/efdg11/bg29/bg17/ag25/bg35/bg15/bfbg119/",
  "eg33/effeefbffeg24/bg11/efbffeg16/beffffffffefffefag25/dfffffffffcfdfffeg11/efeffeffff",
  "ffdfdfffeffffecfffffeffeg10/ddffffceffffffffefdfffefeffffffdg74/efffffffeeg10/eeffffff",
  "ffefffffffeg37/cfffffcg11/cdffffffff9d9fffffaffffffefffeafffffffffbffffffcg280/dfdg11/",
  "dg27/dfdg21/dfddffffffffdg11/dfffffbfffff9ffdg28/dfefffcfffffffeg15/dfeg10/cg16/efffeg",
  "15/efeg21/bg17/eg34/eafffefefffeebfefefffffffffag15/afag141/dfdf9g39/9f9fffffffdfffbff",
  "fffffdfbfdfffffffdfdddfffffffff9g12/dg16/dg11/dg15/efeffcffffffff9g14/dffffffefffffff9",
  "g15/efdfffefbfffffag257/dg27/bg13/9f9g19/bf9ddfffffffbf9g279/"]

/-- Packed bitset 47 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask47 : Nat := sunMask% [
  "g15/eeg35/ag10/eafff9fefff9g17/bfbg149/bg41/bg17/afffbfffffffefffbfbg15/bg36/eeffffeg1",
  "2/eg17/bg16/eg11/ebg293/dg27/bf9fffffbg11/afffbfdfffffefffbf9g15/bg265/dg17/dg29/bg71/",
  "bg11/efffffeg29/ag11/ag11/eg87/bg53/bg156/eeg29/bg16/eg16/bebg15/bg35/dg29/dfdffffffef",
  "ffffffffeg10/dfffffdeg23/eg83/eg66/cfffffcg21/9f9fffffag10/eafffffffffbffffffedg279/df",
  "dg11/dg27/dfdg23/dfffffffffdg17/bfffffdg17/dg13/dfffffeg11/cfffffffffdfdfffffeg15/dfdf",
  "ffffefffdg103/efffffefffffffffbfbg15/bg143/df9g11/dg27/9f9g21/bfdg21/bg29/dg11/deg28/9",
  "g18/efffffeffffbfffffdeg16/bffffffeg256/dg41/9f9g21/9fdfffffffff9g279/"]

/-- Packed bitset 48 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask48 : Nat := sunMask% [
  "ffdg12/dg36/bffffffffbffbfff9dbfff9g17/bfbg280/cefaafeafffffffafffbg25/eefcfffffcfffff",
  "dbffffeg23/dg266/efffffbfff9fbfbfdfeg13/bf9fffffbfffffffadffbffdbfdfffffafffffdfffffff",
  "bfffbffffffffdg59/bbfbg14/cfffffbffbg173/dg13/bbff9g29/bg14/9ff9fffffffbg24/dg16/dfffb",
  "fffffffcfffefcfffefbfffffcg21/ag11/ag11/afdg11/bg29/bg17/afffffbg17/bfbg77/dg64/dg56/b",
  "g10/effffffbg23/bg16/eg17/eg50/cfffffeefeffffffffeg11/dfdfdfeg14/eg10/dffffedeg22/dg46",
  "/bg37/efffffffffbg56/cfcfff8fffff9fdfbg11/bd9fefffafffffffeffcafffbf8fffbffffffcg304/b",
  "fffffbg11/dg16/dg12/9fffffdg51/efffdfefffefffffdfedffdg11/dg20/dffdffeffeffeg40/bg17/e",
  "fffffbfffffffbg31/efffffeg169/dfdf9g11/dg26/b9f9g21/bf9g51/dg11/dcg10/9fffffbg11/9dg17",
  "/cfffffeffffbdffffdcg23/cg256/dg19/bfbfff9fbfffbfffffffff9f9g13/bffdffff9d9fffffffbg11",
  "/bg269/"]

/-- Packed bitset 49 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask49 : Nat := sunMask% [
  "fb9ffdfffffffffdddg20/ddfdg10/bffffffffbffbfff9d9fff9dbg15/bfbg280/cefaafeafffffffa9ff",
  "ffeffffffdg16/ecfeeffdfcffbffdbffdfeg11/dg11/dg266/efffefbfff9fffefcfefefdfffeffffdbf9",
  "fefffbfffffffadffbfffffffbfffbfbfag13/9ffffffffdffdg255/dfdfffffffeffeefeefecfffffffef",
  "ffffefdfffffdfffefffeg10/eeffdfecffffffffeg23/cffdg13/9dfffdg11/dcfffef8ffffdcdg14/bdf",
  "fffag11/affdfffffeffaf9dg23/cg16/bfbg15/afffffag11/efffffbfbfffeg23/afbg17/bg10/eg16/d",
  "fdffdg20/eg19/ddg19/dcg34/ddfddg12/bffdddfffffffffccfbfffbg19/bfff9dg12/bffeg14/bffeg1",
  "1/d9g26/ddfffffffffcfefffeeg10/efefffffdfffdddfffdfdg16/dcfffffdffffccg11/dg10/ddg16/d",
  "fddg19/afcfcfb9ffdfefcfdfbfdfdg20/9fefffffffff9fddg20/9dddg13/dfffdfffffffffefcfcfff8f",
  "ffff8fcfff9fefffffffbd9fcfffafffffffcffeafffaf8fffbffffffcg10/bg284/dffffffbfbfffffbg1",
  "0/ddffdg26/9ffffddg26/dg132/bfbg23/efffffffffefffffffffbfeg14/eefffeeefffffffffeg39/bf",
  "9dg14/bbg10/ddfffffffdffffffffdg12/9ffffffbfffbfbg18/dg26/9f9fdg11/ddfbg23/b9f9fcfdg17",
  "/af9g21/dg13/dg15/bg11/efdfffffbfffaf9dffeffdefefddffbfddg24/efffffffeg13/dfffffffffef",
  "dg255/9dg18/bfdfffdf9fffbfffffdfff9f9g17/bfffbfbf9fffbf9f9g39/bfbg16/affaf9f8fafffefff",
  "ffeffffddfffffffefffffff9dffafffefbfffffff9f8g22/eeg135/"]

/-- Packed bitset 50 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask50 : Nat := sunMask% [
  "ffdg49/bg11/bfffdf9fffdfbg298/cefeefeefffffffefffffeg23/effeeffdfffffffdfffdfeg11/dg11",
  "/dg266/efffefbfff9g11/dg13/efffbfffffffafffbfffffffbfffbg17/dffffffffdg376/9g16/dcfffe",
  "f8ffffddg21/ag11/ag13/9g41/bg17/afffffag11/eg11/eg23/ag30/eg18/dg64/ddg51/bffdg11/ccfb",
  "fffbg40/eg14/bg187/dfcg11/dg26/9g11/9fddg20/bg16/dfffdfffffffffefcfcfff8fffffcfcfff9fe",
  "g11/cfffafffffffcffeafffffcg10/cg295/dg61/dg160/bg62/eg16/eg39/bfddg14/bbg10/dffffffff",
  "dffffffffdg23/bg20/dg160/efdfffffbfffff9fffeffdffffddg52/dfffffffffeg277/bfffffffbg33/",
  "bfffffffbfffbfbg41/bg18/affaf9fdfafffeg19/efffffff9fffafffffbfffffff9fcg22/eeg135/"]

/-- Packed bitset 51 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask51 : Nat := sunMask% [
  "ff9g49/bg11/bfff9f9fff9fbg15/bfbg280/cefaafeafffffffa9g11/dg16/effeeffdfcfffffdbffffeg",
  "11/dg11/dg266/efffefbfff9fffefcfffffdffffffffdbf9fefffbfffffffafffbg11/bfbfag13/9fffff",
  "fffdg258/dfdfffffffeffeefeefecfffffffeg32/eeffdfecffffffffeg23/cg16/dffffdg11/dcfffff8",
  "ffffddg15/bdffffag11/ag11/afdg41/bfbg15/afffffag17/bfbfffeg23/efbg28/eg141/dfffffffffc",
  "cfbfffbg23/9dg15/eg17/eg11/d9g27/dfffffffffcfffffeeg10/efefffffffffdddfffdg18/dcfffffd",
  "ffffecg11/dg11/dg39/afefefbbg37/efffffffffbg23/bg32/cfcfff8fffffcfcfff9fffffffffbd9fcf",
  "ffafffffffcffeafffbf8fffbffffffcg10/bg293/bfffffbg207/bg25/eg19/bg21/efefffffffffeg175",
  "/dffbg23/b9f9fdfdg17/bf9g21/dg29/bg11/eg11/bfffffeffdffffffffbffdg24/eg31/eg257/9g19/b",
  "fffffdfbfffbfffffffff9f9g17/bfffbfbfffffbfbf9g39/bfbg16/affaf9f8fefffeg10/ddfffffffeff",
  "fffff9fffffffefbfffffff9f8g22/eeg135/"]

/-- Packed bitset 52 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask52 : Nat := sunMask% [
  "fb9g12/dfdg34/bffffffffbffbfff9fbfff9fbg15/bfbg280/cefabfeafffffffa9g11/dg16/ecfeg17/e",
  "g23/dg266/efffffbfff9fffffdfefffdffffffffdbf9fffffbfffffffadffbg11/bg17/bffffffffdg376",
  "/dg16/dcfffefbffffddg15/bdffffag11/ag11/afdg41/bfbg15/efffffbg17/bfbfffeg54/eg16/dfdg4",
  "4/dg75/dg11/cdfffffbg23/9dg15/eg17/eg50/cfffffeg11/eg11/dddfffdg19/dfffffdffffedg23/dg",
  "39/bfffffbbg10/bg93/cfcfff8fffff9fcg13/bd9fcfffafffffffcffeafffbf8fffbffffffcg295/dfff",
  "fffffbfffffbg10/ddg29/9fffffdg159/bfbg43/bg17/efffffeg169/df9fdg38/b9f9fdfdg17/bf9g51/",
  "bg26/dfffffdffffffffbg317/9dg18/bfffffdf9fffbfffffffff9f9g17/bfffbfbfffffbfbg281/"]

/-- Packed bitset 53 in the quad geo6r08pos y certificate. -/
noncomputable def certificateQuadGeo6R08PosYMask53 : Nat := sunMask% [
  "ffdg13/ddg34/bg11/bfffdf9fffdfbg298/cefeffeefffffffedg11/dg16/ecfeeg16/eg23/dg266/efff",
  "efbfff9fffffffefffdffffffffdff9fefffbfffffffadffbfffffffbfffbg26/dffdg373/9g16/dcfffef",
  "affffddg15/bdffffag11/ag11/afdg41/bg17/efffffag17/bfffffeg23/ag30/eg16/dfdg43/ddg20/dg",
  "54/dg11/cdfffffbg23/ddg15/eg57/ddfffffffffcfffffeg11/eg17/dfdg17/dfffffdffffedg22/dg40",
  "/afdfcfb9ffdfffffffbfdfdg20/bg13/ddg20/9dddg29/cfcfff8fffffcfcfff9g10/d9fcfffafffffffc",
  "ffeafffff8g10/cg295/dg25/ddffdg26/dg165/bg45/bg73/bfddg14/bbg10/ddg16/dg12/9g10/bg47/9",
  "g42/bff9fcg21/9g35/dg29/dfffffbfffff9dfffffdg70/dg255/ddg18/bfffffff9g13/dfdg17/bfffff",
  "ff9fffbfbg41/bg18/bffafbfdfag15/dfffffffefffffff9dffbfffffbfffffff9fdg22/eg136/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R08PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R08PosYMask1
private noncomputable def m2 : Nat := (sunMask% ["g3600/"])
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := certificateQuadGeo6R08PosYMask2
private noncomputable def m5 : Nat := (sunMask% ["g3600/"])
private noncomputable def m6 : Nat := (sunMask% ["g3600/"])
private noncomputable def m7 : Nat := (sunMask% ["g3600/"])
private noncomputable def m8 : Nat := certificateQuadGeo6R08PosYMask3
private noncomputable def m9 : Nat := certificateQuadGeo6R08PosYMask4
private noncomputable def m10 : Nat := certificateQuadGeo6R08PosYMask5
private noncomputable def m11 : Nat := (sunMask% ["g3600/"])
private noncomputable def m12 : Nat := certificateQuadGeo6R08PosYMask6
private noncomputable def m13 : Nat := certificateQuadGeo6R08PosYMask7
private noncomputable def m14 : Nat := (sunMask% ["g3600/"])
private noncomputable def m15 : Nat := certificateQuadGeo6R08PosYMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo6R08PosYMask9
private noncomputable def m16 : Nat := certificateQuadGeo6R08PosYMask10
private noncomputable def m16c0 : Nat := certificateQuadGeo6R08PosYMask11
private noncomputable def m17 : Nat := certificateQuadGeo6R08PosYMask12
private noncomputable def m18 : Nat := certificateQuadGeo6R08PosYMask13
private noncomputable def m19 : Nat := certificateQuadGeo6R08PosYMask14
private noncomputable def m20 : Nat := certificateQuadGeo6R08PosYMask15
private noncomputable def m21 : Nat := certificateQuadGeo6R08PosYMask16
private noncomputable def m21c0 : Nat := certificateQuadGeo6R08PosYMask17
private noncomputable def m22 : Nat := certificateQuadGeo6R08PosYMask18
private noncomputable def m23 : Nat := certificateQuadGeo6R08PosYMask19
private noncomputable def m24 : Nat := certificateQuadGeo6R08PosYMask20
private noncomputable def m25 : Nat := certificateQuadGeo6R08PosYMask21
private noncomputable def m26 : Nat := certificateQuadGeo6R08PosYMask22
private noncomputable def m27 : Nat := certificateQuadGeo6R08PosYMask23
private noncomputable def m28 : Nat := certificateQuadGeo6R08PosYMask24
private noncomputable def m29 : Nat := certificateQuadGeo6R08PosYMask25
private noncomputable def m30 : Nat := certificateQuadGeo6R08PosYMask26
private noncomputable def m31 : Nat := certificateQuadGeo6R08PosYMask27
private noncomputable def m32 : Nat := certificateQuadGeo6R08PosYMask28
private noncomputable def m33 : Nat := certificateQuadGeo6R08PosYMask29
private noncomputable def m34 : Nat := certificateQuadGeo6R08PosYMask30
private noncomputable def m35 : Nat := certificateQuadGeo6R08PosYMask31
private noncomputable def m36 : Nat := certificateQuadGeo6R08PosYMask32
private noncomputable def m36c0 : Nat := certificateQuadGeo6R08PosYMask33
private noncomputable def m37 : Nat := certificateQuadGeo6R08PosYMask34
private noncomputable def m38 : Nat := certificateQuadGeo6R08PosYMask35
private noncomputable def m39 : Nat := certificateQuadGeo6R08PosYMask36
private noncomputable def m40 : Nat := certificateQuadGeo6R08PosYMask37
private noncomputable def m41 : Nat := certificateQuadGeo6R08PosYMask38
private noncomputable def m42 : Nat := certificateQuadGeo6R08PosYMask39
private noncomputable def m43 : Nat := certificateQuadGeo6R08PosYMask40
private noncomputable def m44 : Nat := certificateQuadGeo6R08PosYMask41
private noncomputable def m45 : Nat := certificateQuadGeo6R08PosYMask42
private noncomputable def m46 : Nat := certificateQuadGeo6R08PosYMask43
private noncomputable def m47 : Nat := certificateQuadGeo6R08PosYMask44
private noncomputable def m48 : Nat := certificateQuadGeo6R08PosYMask45
private noncomputable def m49 : Nat := certificateQuadGeo6R08PosYMask46
private noncomputable def m50 : Nat := certificateQuadGeo6R08PosYMask47
private noncomputable def m51 : Nat := certificateQuadGeo6R08PosYMask48
private noncomputable def m52 : Nat := certificateQuadGeo6R08PosYMask49
private noncomputable def m53 : Nat := certificateQuadGeo6R08PosYMask50
private noncomputable def m54 : Nat := certificateQuadGeo6R08PosYMask51
private noncomputable def m55 : Nat := certificateQuadGeo6R08PosYMask52
private noncomputable def m56 : Nat := certificateQuadGeo6R08PosYMask53

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [7, 30943, 9099, 9171, 80345, 90938, 40807, 127055, 40301, 80230, 83529, 63254, 85351, 63216,
    52933, 89201, 54564, 9364, 9391, 203528, 34204, 232001, 33583, 201, 91476, 91435, 214845,
    232516, 34213, 85375, 80329, 55062, 85427, 83162, 89221, 99636, 33740, 34847, 375, 219485,
    35349, 31075, 85525, 86797, 146369, 9764, 86650, 34248, 170013, 146719, 282388, 120082,
    241997, 50241, 621, 31103, 33660, 120010, 131347, 321815, 77162, 51174, 64175, 55659, 120111,
    80415, 103996, 127684, 23832, 117815, 99604, 104925, 102535, 35387, 249271, 86704, 33705,
    38458, 260734, 101101, 64020, 120423, 99698, 112066, 81065, 76145, 80774, 55742, 23600, 83371,
    89311, 86962, 146762, 146810, 129494, 38304, 221778, 91738, 52962, 236606, 144452, 64413,
    170129, 10148, 31308, 86858, 89424, 146828, 247022, 146841, 265800, 91652, 127409, 83539,
    111912, 234894, 302542, 31802, 127560, 56199, 120733, 10546, 55787, 64527, 34334, 222209,
    76618, 89557, 56160, 171006, 51143, 113800, 88959, 98770, 93518, 161585, 64889, 65275, 56260,
    98671, 195281, 103983, 147098, 103837, 236747, 67630, 91988, 13064, 147189, 152113, 155919,
    104526, 129556, 49980, 155789, 137641, 65157, 188868, 146895, 81139, 146896, 146931, 31707,
    25162, 303406, 65347, 101531, 41636, 147267, 83503, 91979, 120840, 38624, 134974, 50661,
    85947, 146976, 137705, 25288, 147139, 92814, 147002, 78195, 24291, 51130, 23256, 84079, 86832,
    219569, 92026, 51720, 89594, 65095, 266936, 165240, 176381, 65173, 147036, 147045, 266046,
    152891, 57741, 83795, 65854, 220050, 147113, 121415, 165383, 57810, 137536, 137743, 65040,
    65119, 147212, 138015, 161064, 147440, 80892, 256241, 147082, 29002, 181438, 11740, 147174,
    31914, 135010, 136733, 147526, 76746, 147541, 290813, 147584, 14487, 122229, 297644, 119240,
    154349, 235826, 111688, 231819, 134272, 43871, 266836, 138956, 4133, 127671, 68189, 42884,
    24807, 316792, 93327, 89164, 32085, 13961, 32099, 262274, 162567, 143431, 220381, 24193,
    67508, 53520, 84032, 14154, 11693, 147500, 252873, 222359, 234920, 147564, 147376, 105260,
    90163, 147871, 267566, 152066, 237125, 31780, 232997, 39456, 352712, 147600, 147962, 128352,
    138528, 267569, 148278, 333735, 42501, 32356, 13444, 90177, 51992, 147983, 148010, 78368,
    232897, 90223, 32419, 54123, 58891, 119191, 85671, 138869, 206637, 25711, 148096, 42624,
    211883, 48802, 147648, 2980, 106347, 195502, 136286, 66169, 148153, 138267, 144757, 289156,
    38906, 66220, 147414, 220267, 148310, 202706, 153282, 147439, 147717, 68201, 216087, 48850,
    338088, 175810, 307512, 36464, 170837, 315155, 24799, 170860, 122677, 336170, 148204, 148213,
    92468, 24146, 290920, 202269, 87664, 67398, 145738, 84012, 66445, 210901, 207358, 67525,
    186120, 103017, 25071, 4338, 89955, 25439, 238078, 66608, 105131, 147827, 114461, 78280,
    66735, 14411, 227009, 192337, 210081, 148288, 66886, 13463, 148025, 324456, 58440, 203439,
    138617, 90264, 57463, 83942, 132438, 148044, 146009, 148092, 36089, 253235, 148137, 263393,
    53194, 290951, 144408, 81465, 177070, 131227, 118392, 4751, 173931, 177124, 138793, 43726,
    29337, 90375, 14006, 90393, 122810, 209828, 34420, 100009, 67555, 67571, 99101, 105895,
    148330, 138985, 148348, 156684, 250344, 341021, 148409, 148431, 106946, 223790, 257666,
    148457, 144586, 353928, 139203, 177755, 139219, 321979, 148467, 87723, 334362, 139295, 205752,
    267789, 309636, 148543, 5026, 238540, 139348, 118532, 189294, 84435, 69572, 276564]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [297851, 84460, 267873, 363162, 261001, 224115, 148757, 285672, 148778, 280027, 53575, 253816,
    207985, 299591, 148992, 227470, 322159, 265827, 52255, 291332, 267972, 332459, 149110, 253939,
    300855, 216803, 256507, 355708, 244496, 334616, 149225, 330536, 81706, 81718, 244553, 44561,
    149292, 149306, 352492, 157132, 149356, 178513, 174317, 161180, 90707, 16955, 220594, 149388,
    171944, 162074, 157216, 149440, 333418, 81785, 149525, 87921, 241089, 134383, 140089, 149584,
    149600, 149626, 204441, 59489, 81814, 342433, 44959, 362148, 71388, 266491, 149686, 341547,
    333620, 327745, 140277, 280275, 149765, 305398, 328462, 149823, 71674, 193614, 167842, 157641,
    157661, 283372, 280401, 157674, 134693, 193671, 39823, 149951, 84803, 314055, 140502, 347284,
    350644, 270718, 268491, 95607, 150037, 328887, 298376, 285864, 82913, 18086, 36748, 348769,
    132856, 179101, 72224, 355442, 45917, 140726, 79348, 322480, 72445, 7522, 150281, 72475,
    84943, 79430, 81849, 145225, 150326, 150340, 79472, 212811, 29560, 150355, 150377, 183437,
    150403, 338833, 150419, 150454, 152530, 150479, 18709, 60519, 352791, 150492, 79557, 145280,
    245499, 286107, 212905, 308084, 228845, 349864, 344634, 60941, 72934, 345252, 240941, 310180,
    73039, 298644, 19064, 19094, 352597, 160341, 363297, 277300, 351703, 224667, 363323, 33102,
    150647, 150671, 202996, 278282, 150681, 150700, 290546, 150713, 265588, 284380, 357582,
    325730, 150725, 322554, 225509, 292226, 292253, 150778, 19458, 239473, 130721, 317009, 73156,
    150828, 258324, 35449, 213114, 362087, 19704, 150857, 150869, 125557, 339985, 150895, 162291,
    96951, 79751, 338942, 272068, 187691, 97040, 357118, 286414, 141651, 288462, 278957, 150995,
    349812, 141711, 125888, 229224, 298951, 162500, 231912, 26929, 135836, 151008, 245970, 255181,
    151059, 180152, 126064, 54766, 224997, 73761, 303736]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9058]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 30 m2 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9058]
private theorem eq3 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, 4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [9086, 90904, 27429, 82019, 75450, 34181, 63126, 22345, 219437, 82150, 257559, 129402, 214856,
    75477, 22720, 9314, 214701, 34282, 83316, 9481, 33830, 31233, 313806, 63860, 63663, 154016,
    86773, 88723, 22656, 34747, 75661, 23105, 55028, 80260, 63647, 154040, 214926, 214998, 134617,
    23101, 317394, 10103, 215156, 152021, 164738, 100868, 64500, 63804, 31808, 243052, 89357,
    55842, 112316, 64246, 134887, 76074, 120165, 91870, 10958, 38435, 89404, 131120, 48337, 9416,
    10259, 76787, 23847, 55668, 38604, 214242, 702, 326491, 170206, 131601, 9711, 75880, 27881,
    38741, 81046, 63847, 127573, 38536, 152012, 272855, 89532, 159018, 215149, 23346, 100920,
    120616, 266020, 56020, 104507, 30333, 185864, 120796, 229988, 39212, 128108, 137513, 130477,
    185527, 145833, 203561, 80749, 91013, 37894, 215102, 236609, 28794, 238199, 36156, 252308,
    65856, 152060, 120995, 183049, 83706, 272983, 137797, 165078, 284553, 4775, 24313, 321794,
    155648, 137673, 28841, 2316, 88893, 91029, 120949, 131750, 235505, 177202, 200827, 279744,
    188967, 145813, 93633, 137788, 122924, 128261, 155929, 137856, 105319, 14464, 195451, 189144,
    143381, 339088, 159239, 14621, 211332, 67944, 252936, 43554, 152208, 29192, 13650, 29217,
    122451, 241374, 237995, 13783, 78609, 207303, 14942, 81517, 77715, 14979, 81021, 190160,
    68460, 154422, 77075, 131879, 66461, 38338, 76844, 101559, 103855, 11719, 166177, 137761,
    14295, 13247, 67666, 13265, 181720, 57292, 153626, 66097, 200941, 197023, 66800, 138118,
    154314, 145888, 13406, 133759, 176944, 161707, 203161, 128400, 131430, 145987, 128457, 326530,
    152160, 121714, 154355, 14703, 253070, 3951, 14704, 13613, 38893, 68762, 131549, 123018,
    28619, 340234, 211378, 53219, 32505, 176661, 28633, 248727, 89043, 93287, 152265, 66351,
    93334, 270354, 156511, 77751, 161847, 14087, 113021, 106836, 357332, 115991, 222762, 160979,
    357942, 206652, 339214, 320710, 345808, 267866, 69749, 107239, 278753, 5332, 337954, 320193,
    334463, 87895, 295367, 298008, 227582, 333857, 202827, 116787, 81666, 110674, 162044, 167742,
    332027, 154697, 139848, 178550, 328273, 70553, 26217, 333051, 273432, 70666, 328292, 139962,
    284228, 140105, 348352, 233524, 208421, 71397, 45279, 36727, 281863, 71626, 348415, 324356,
    225313, 230221, 71717, 280477, 343215, 290709, 349550, 152383, 140618, 268514, 46012, 268674,
    158118, 158224, 319526, 283693, 269041, 96380, 141120, 72873, 354499, 7947, 81904, 163923,
    19133, 314789, 311764, 133008, 298750, 141235, 19311, 141248, 330777, 245771, 256775, 91335,
    125663, 79779, 152665, 311339, 97008, 189697, 312534, 141593, 20025, 47148, 134549, 97253,
    234315, 152704, 274215, 61921]
private theorem eq4 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 4, 1) (1, 0, 1) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [9058]
private theorem eq5 : m4 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, 8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [9058]
private theorem eq6 : m4 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, 8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [9058]
private theorem eq7 : m4 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 20 30 m7 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [75394, 22287, 34149, 85298, 127112, 30997, 22854, 246926, 40919, 254, 22821, 27935, 158886,
    33558, 257, 52554, 137141, 129420, 83194, 31258, 31465, 27643, 111534, 9665, 41074, 31107,
    76196, 28017, 55012, 23650, 75868, 9978, 164395, 127356, 37614, 190033, 145404, 40328, 75919,
    34230, 53927, 27840, 38731, 155070, 183022, 41226, 120378, 80251, 22999, 31327, 52542, 48461,
    35613, 111506, 82251, 161255, 160635, 165342, 25196, 230695, 63346, 55204, 63875, 76408,
    315090, 120259, 120361, 120220, 64587, 51050, 215217, 93528, 65328, 153312, 266312, 130447,
    152902, 230056, 67860, 240999, 14927, 32067, 77842, 67548, 120599, 81034, 236690, 10670,
    243025, 91802, 159046, 35882, 35734, 57761, 203868, 38947, 3476, 243339, 25272, 121052,
    232793, 28528, 132261, 56520, 32294, 122121, 186036, 57453, 128429, 114619, 78416, 83957,
    87591, 265438, 85488, 226676, 33799, 13885, 15504, 310530, 39683, 15576, 115000, 14172,
    138348, 271368, 171847, 208099, 298062, 272686, 39775, 90794, 162993, 299815, 341939, 174425,
    239159, 168301, 261358, 35162, 46336, 234101, 152650, 190971, 153430, 206130, 145797]
private theorem eq8 : m4 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [75394, 9082, 90904, 82019, 34149, 75450, 34181, 27498, 63126, 102354, 127019, 22345, 48203,
    219437, 85298, 145404, 82150, 27935, 129403, 9238, 22720, 75477, 22854, 55028, 254, 52554,
    111534, 136145, 75795, 83316, 34230, 172731, 270114, 31107, 34747, 197258, 40328, 86773, 391,
    28031, 31233, 53927, 214926, 154016, 83194, 31135, 75919, 164434, 89394, 75594, 23101, 88723,
    31465, 63346, 181304, 63616, 89357, 317394, 91555, 215156, 152021, 236609, 82251, 80506,
    164395, 27840, 37614, 64500, 31808, 243052, 155070, 75880, 76787, 1163, 31604, 83574, 64246,
    9416, 55204, 23650, 37894, 64192, 48336, 11009, 64587, 51031, 35734, 176493, 266312, 48427,
    9711, 203561, 80749, 81034, 215149, 100922, 81046, 100868, 87099, 164641, 215191, 263240,
    226292, 28794, 54643, 160635, 165342, 25196, 128108, 65979, 145833, 83706, 56520, 63875,
    240893, 89534, 159018, 76447, 215102, 56044, 10093, 235949, 93528, 84108, 288957, 28204,
    65328, 144906, 153312, 48525, 30394, 219812, 279744, 28528, 145813, 152902, 132261, 137797,
    211778, 32294, 155929, 230056, 153331, 186036, 192359, 67720, 176939, 67860, 57453, 57499,
    106335, 13613, 78416, 131549, 122451, 176654, 36422, 77715, 99025, 94067, 77075, 224482,
    67548, 120599, 85891, 80812, 137673, 318952, 28841, 78012, 25134, 241549, 91029, 203868,
    81260, 197937, 235505, 164968, 3476, 121052, 232793, 137788, 24030, 92952, 67666, 128261,
    198216, 67708, 200231, 152938, 66097, 200941, 144925, 66814, 13406, 215794, 210638, 133759,
    4544, 128400, 145987, 128429, 326530, 68646, 110231, 29192, 313068, 123018, 32458, 28617,
    13670, 83957, 340234, 154377, 144554, 42793, 3074, 87591, 51594, 77610, 122538, 85488, 226676,
    33799, 14927, 32522, 177454, 171677, 270354, 105803, 68334, 160665, 13995, 81577, 68873,
    161847, 121880, 28688, 78815, 302504, 36543, 271368, 272299, 206652, 339214, 345808, 278753,
    225241, 320193, 167356, 334790, 16678, 208099, 298008, 227582, 333857, 94590, 82789, 81666,
    298062, 167742, 328273, 26217, 333051, 272686, 233441, 289125, 190765, 90794, 348415, 299815,
    225313, 230221, 174425, 280477, 231520, 7191, 341579, 323720, 349550, 239159, 288089, 232274,
    152415, 356203, 18261, 341352, 261358, 88028, 153964, 33027, 254685, 153417, 153065, 326829,
    269041, 212956, 212985, 234101, 72873, 354499, 256767, 72985, 357073, 53731, 8574, 330740,
    152650, 363850, 245771, 152665, 255067, 153430, 323969, 303113, 134549, 97356, 73705, 20211,
    175038, 143823]
private theorem eq9 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 4, 3) (1, 0, 1) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [27471, 27443, 54794, 257015, 75514, 37273, 80192, 50213, 9198, 27486, 67, 248679, 202227,
    50695, 83221, 163383, 63450, 86275, 290772, 9333, 63408, 98588, 1304, 857, 109744, 326491,
    262317, 22548, 55224, 10103, 54535, 127356, 203216, 10050, 76844, 88684, 190033, 64074,
    100788, 86038, 211795, 80903, 25255, 23777, 31899, 65920, 195451, 43412, 161720, 290424,
    214868, 27647, 55723, 51113, 55842, 10045, 76630, 76831, 170516, 257213, 85539, 206936, 41226,
    89927, 185864, 321794, 66495, 13210, 153791, 66710, 163520, 37696, 92370, 235101, 300644,
    34581, 24593, 127876, 28326, 153948, 81516, 110325, 77786, 14172, 138349, 223815, 90555,
    69757, 204132, 110661, 330777, 172318, 195896, 281083, 130819, 298978, 305887, 152704]
private theorem eq10 : m9 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, 8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9058]
private theorem eq11 : m9 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, 8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [27471, 163383, 257559, 202227, 22821, 40919, 30997, 9333, 86275, 103782, 127356, 164738,
    214701, 196946, 31258, 38731, 109744, 91870, 40890, 31327, 52542, 120616, 38435, 776, 230849,
    33830, 27647, 1304, 114095, 190033, 41226, 326491, 120378, 161255, 38338, 9978, 55842, 55668,
    49872, 112316, 183022, 24313, 247345, 31903, 87191, 13650, 237995, 32067, 77842, 114986,
    52633, 22999, 9532, 10103, 54535, 35613, 31334, 63847, 76844, 315090, 243025, 91802, 64445,
    165160, 185864, 215217, 321794, 11539, 81276, 25272, 188967, 122121, 163520, 14621, 29217,
    28326, 211378, 156383, 161720, 14940, 81517, 166946, 186065, 13885, 24970, 138844, 15576,
    14172, 69749, 342386, 331860, 193278, 59725, 162993, 153530, 141120, 81904, 144202, 190971,
    97253, 130819, 298978, 152704]
private theorem eq12 : m9 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [27471, 27590, 163383, 80192, 9226, 50213, 50695, 30997, 103782, 34270, 9333, 129867, 86275,
    9440, 10796, 91454, 214701, 196946, 127356, 109744, 91870, 290772, 31258, 776, 230849, 31327,
    27647, 9547, 229979, 63450, 51113, 203216, 38731, 857, 206936, 41226, 91470, 52542, 9522,
    9978, 261778, 202455, 153568, 114095, 64572, 183022, 91823, 31903, 262317, 87191, 237995,
    32067, 290424, 77842, 52633, 103429, 27939, 54535, 35613, 31334, 76630, 10050, 88684, 49872,
    64445, 165160, 1761, 66495, 11539, 80903, 81276, 25272, 132281, 13210, 122121, 37696, 92370,
    34581, 66975, 28326, 12729, 14940, 186065, 13885, 110325, 77786, 39683, 24970, 138844, 15576,
    14172, 110661, 331860, 26274, 193278, 162993, 245154, 179522, 343397, 330779, 144202, 19445,
    281083, 97253, 298978, 361182]
private theorem eq13 : m9 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [9058]
private theorem eq14 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 2, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [90904, 22287, 27506, 40777, 80213, 22345, 54818, 40807, 85298, 232001, 22685, 9212, 119882,
    119900, 214856, 221, 130260, 89215, 119823, 119926, 30997, 119843, 33558, 22627, 158886,
    31061, 22658, 23101, 9420, 85521, 119967, 9468, 40919, 34282, 27606, 23204, 225681, 127217,
    120010, 131351, 38387, 134075, 63860, 41038, 120021, 31233, 163282, 240157, 314609, 137183,
    9857, 29925, 285117, 120122, 33660, 120057, 197579, 307421, 9665, 9972, 321815, 224027, 86000,
    104925, 101079, 120531, 23233, 27881, 120323, 120403, 247053, 63817, 105076, 1073, 129451,
    31622, 832, 10259, 30180, 10048, 23285, 120314, 317421, 98516, 120588, 134155, 120618, 23256,
    99698, 86704, 24291, 10851, 173188, 224204, 112316, 85539, 214242, 64587, 127604, 83605,
    86352, 89423, 86941, 120470, 41354, 120361, 155169, 120165, 89094, 31370, 127483, 240219,
    120393, 31649, 41119, 130302, 10017, 222209, 109716, 219671, 76493, 29969, 120177, 163297,
    10742, 120378, 89389, 91816, 40476, 120521, 120624, 31334, 104568, 99954, 120451, 120351,
    34312, 55742, 1036, 266923, 63828, 34492, 27840, 23402, 31584, 76264, 121267, 282964, 48525,
    120715, 137587, 215259, 243310, 120774, 120949, 42104, 78120, 251725, 120825, 120697, 25237,
    121386, 145881, 23782, 85939, 3482, 120995, 144945, 243339, 262168, 188788, 170717, 28804,
    65617, 137641, 238162, 243240, 160949, 156049, 226283, 11523, 117915, 184911, 243136, 130404,
    137352, 120917, 147461, 121280, 120646, 120664, 12315, 120796, 154116, 120677, 121369, 121414,
    121017, 13068, 120873, 103563, 236877, 232791, 272855, 76973, 121093, 38991, 121466, 121481,
    38658, 121129, 121152, 121203, 165534, 121216, 12467, 12480, 121236, 32261, 105915, 238078,
    112536, 58076, 240392, 110017, 122160, 200941, 154180, 32392, 13478, 306006, 94203, 67914,
    121674, 83950, 39530, 66957, 84273, 52852, 42681, 131549, 4046, 29225, 121770, 123040, 216193,
    66236, 177054, 166632, 122825, 39114, 185415, 284641, 43791, 113025, 25071, 283165, 24313,
    185864, 98770, 1758, 102798, 147026, 215402, 159164, 54643, 34958, 188754, 12089, 78097,
    170670, 131924, 42155, 65918, 304932, 120851, 121024, 121052, 11788, 25309, 130484, 51860,
    122854, 38650, 49691, 197764, 121514, 272356, 185326, 65522, 185585, 205666, 38873, 303844,
    42375, 121583, 136955, 57933, 121609, 231470, 135131, 15180, 57261, 135028, 189059, 319149,
    25593, 13251, 257869, 25622, 87480, 118231, 210638, 101284, 312683, 122294, 58324, 54123,
    211332, 128414, 58866, 297634, 249357, 252936, 121712, 154365, 3904, 24637, 42654, 129531,
    171473, 243666, 121786, 121801, 138271, 253323, 105605, 220292, 51588, 33777, 67174, 122550,
    122588, 68334, 68861, 251154, 122810, 84415, 77828, 127950, 118456, 115000, 121904, 123312,
    93486, 1948, 51480, 121962, 82626, 11856, 203330, 11902, 29075, 12045, 122016, 105949, 122886,
    122121, 66676, 25602, 121653, 137856, 89008, 103589, 31957, 176580, 138118, 185700, 155109,
    110059, 122217, 43390, 147614, 192337, 303757, 2814, 185747, 98747, 122330, 154206, 83894,
    262699, 53165, 148034, 4641, 122383, 122387, 111688, 122400, 225789, 2976, 121734, 263393,
    23807, 121813, 3049, 122502, 4751, 24140, 265438, 14942, 326558, 183671, 30512, 25840, 122765,
    106688, 123285, 68429, 161847, 82695, 25939, 52995, 14072, 14105, 162447, 14132, 84032,
    138348, 121497, 121974, 56671, 234920, 122924, 13309, 40520, 237195, 272999, 192313, 192331,
    122956, 160641, 143381, 238107, 203255, 122310, 93174, 123018, 220267, 32485]
private theorem eq15c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [123066, 118929, 188737, 13802, 123151, 30496, 201576, 13877, 173601, 14989, 25871, 114868,
    122774, 66369, 81606, 29379, 163688, 242664, 160769, 139041, 106929, 249577, 253556, 336823,
    87706, 190378, 139235, 195561, 319324, 186329, 107085, 186408, 139291, 339141, 267789, 107112,
    186443, 111220, 148549, 222762, 304049, 160979, 32682, 139417, 340503, 360542, 15981, 276572,
    154551, 206652, 244266, 227321, 278052, 148648, 174079, 276614, 5232, 332343, 345852, 249659,
    183953, 242017, 212123, 271424, 265528, 184764, 52645, 307739, 210786, 5282, 357972, 300752,
    346557, 359032, 253839, 266167, 304104, 139619, 5486, 319388, 302271, 359779, 16486, 337954,
    299619, 304167, 233380, 334790, 5652, 32783, 174319, 332027, 113275, 139848, 178550, 84602,
    26199, 17036, 295443, 149408, 272686, 157263, 160064, 91289, 70654, 44706, 328294, 332635,
    32820, 254045, 174371, 331058, 167832, 26253, 123331, 247869, 59218, 79224, 79245, 257489,
    123404, 123440, 26295, 6035, 333999, 350604, 268215, 123532, 196407, 283265, 352568, 190742,
    289125, 266208, 45176, 123660, 59749, 301003, 327745, 6516, 123721, 309977, 45357, 95501,
    17580, 6705, 302737, 306590, 360717, 204620, 17652, 17669, 309992, 354381, 123817, 157661,
    123910, 280401, 123957, 123977, 132814, 45572, 326087, 146194, 299921, 124026, 124033, 193742,
    124063, 145113, 124074, 124086, 124105, 71951, 124127, 45700, 346948, 331581, 162174, 124165,
    140618, 343269, 153396, 124197, 340732, 124298, 360308, 228593, 187195, 280676, 124326,
    124341, 26652, 7674, 128923, 84943, 124419, 236421, 124448, 251396, 124480, 299462, 29560,
    104059, 355756, 124533, 202874, 318818, 124614, 124629, 273873, 124662, 198847, 18496, 294317,
    316722, 340589, 124771, 18611, 271900, 361783, 198866, 90804, 124794, 124803, 252034, 338833,
    295841, 190942, 124857, 202315, 254694, 153070, 271938, 124966, 349655, 325425, 125020,
    125038, 125052, 125078, 356714, 198916, 359836, 250011, 360231, 282045, 8093, 362286, 280737,
    96545, 336304, 350549, 61186, 346622, 288226, 160316, 33061, 96685, 125193, 125209, 234215,
    158471, 125263, 125321, 363571, 19391, 19404, 125376, 125392, 46804, 125417, 125436, 8537,
    125465, 19492, 350529, 357594, 125498, 125513, 125557, 125578, 125641, 125663, 266786, 158711,
    280962, 229175, 125827, 20063, 141711, 276200, 125872, 26913, 125888, 331762, 323186, 47208,
    125940, 182676, 185037, 125955, 145797, 349725, 218530, 277571, 355345, 20198, 331780, 8929,
    126064, 352366, 73761, 277591, 303740, 62011, 62018, 218626, 199236, 20298, 338966, 320075,
    352638, 110759, 189794, 20394, 20453, 126234, 274697, 246244, 269661, 327022, 288722, 242577,
    194708, 126325, 126346, 126358, 262523, 62717, 206689, 85126, 126527, 21430, 126570, 85189,
    305190, 197230, 307176, 126629, 307192, 342951, 319828, 196935, 331176, 334219, 316077,
    248619, 126764, 126799, 126815, 221336, 40208, 37136, 358296, 126867, 301644, 337474, 251489,
    195202, 126921, 321966, 40249, 195234, 30925, 103758, 133601, 49424, 256161, 209053]
private theorem eq15c450 : m15c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16c0 : List Nat :=
  [9086, 22304, 27429, 75477, 75450, 37278, 27909, 80230, 9171, 129402, 54875, 52933, 85351,
    22720, 33535, 214701, 9314, 75661, 83078, 88723, 129420, 34230, 100700, 214845, 31107, 89221,
    403, 54991, 257559, 33830, 246926, 99636, 22999, 63647, 31258, 206050, 485, 313806, 56199,
    103383, 35349, 63663, 56109, 9892, 137158, 338648, 10103, 203309, 230823, 34843, 27793,
    131587, 9877, 236690, 75868, 154040, 80300, 203560, 131120, 164593, 38459, 164395, 33705,
    33884, 129976, 131658, 37894, 1611, 215102, 309379, 219614, 10604, 83759, 282388, 160491,
    10148, 80749, 91652, 159018, 48461, 38507, 76371, 104507, 237732, 243025, 35639, 262661,
    170252, 111982, 91013, 89404, 34856, 23679, 100920, 1264, 63847, 146818, 86962, 120193, 83162,
    127356, 127396, 215149, 113800, 86870, 134931, 81067, 89357, 185141, 326491, 161255, 112033,
    131664, 56160, 63804, 164738, 23414, 131618, 129502, 31482, 93518, 287336, 197288, 104602,
    159088, 131750, 146452, 39288, 24185, 38921, 51151, 38741, 89592, 336157, 65157, 247305,
    127734, 203868, 185922, 130447, 128108, 83812, 130461, 93633, 247154, 39306, 77430, 39007,
    130034, 104871, 66046, 102685, 28581, 128286, 186057, 166328, 297739, 4636, 3951, 13613,
    29194, 53466, 13650, 131449, 28619, 128571, 253357, 248738, 159302, 102568, 210897, 127952,
    114986, 115620, 270155, 33899, 321794, 176381, 156095, 36156, 155570, 39212, 121350, 77372,
    2579, 165383, 177202, 243463, 11740, 137513, 130477, 219812, 132261, 83706, 132281, 275287,
    131504, 129631, 109816, 252849, 128211, 25518, 252360, 103577, 132373, 130509, 32294, 128261,
    29134, 152066, 176567, 51925, 251682, 138138, 195451, 189144, 184220, 224354, 49698, 25711,
    132495, 87305, 4687, 192206, 28607, 128514, 129690, 114715, 68150, 118375, 156359, 211378,
    132556, 171726, 15095, 224475, 209828, 24951, 78793, 77094, 53520, 14172, 77135, 77141, 38604,
    156019, 261467, 155648, 159176, 25134, 161609, 127624, 91029, 181438, 200827, 101170, 147331,
    206111, 206370, 31765, 131971, 84149, 202513, 87254, 105952, 191880, 185607, 284221, 90133,
    147827, 110013, 40501, 39392, 89786, 154314, 93079, 242134, 143225, 35819, 4479, 122258,
    210081, 128352, 138528, 159239, 148265, 32356, 247596, 152154, 128422, 177511, 138619, 67897,
    209320, 132440, 206454, 86110, 326530, 14704, 225137, 87325, 136286, 129667, 122451, 144410,
    138726, 220280, 166929, 43636, 13783, 32505, 138742, 132159, 156437, 165848, 156670, 159622,
    39683, 68460, 84030, 132179, 177480, 106836, 283054, 78852, 326591, 348083, 303937, 348196,
    161913, 309636, 271368, 357332, 363862, 119798, 260982, 139452, 210779, 5332, 171847, 5490,
    84528, 154636, 16500, 195643, 38236, 154697, 328273, 70553, 5865, 315441, 317585, 139962,
    326649, 183386, 94993, 335635, 134382, 284228, 338696, 348352, 132720, 270960, 238951, 249838,
    162144, 244909, 328861, 328061, 220653, 144613, 212530, 345140, 157594, 299840, 30638, 130145,
    204685, 259709, 132885, 79342, 284289, 132912, 85783, 268674, 152803, 269041, 96356, 236962,
    72873, 60941, 125069, 179566, 361522, 46471, 96634, 133008, 160393, 26747, 265960, 8492,
    318845, 265616, 8560, 133062, 245771, 282280, 91335, 187636, 272057, 336344, 133081, 312535,
    141593, 312861, 47087, 20025, 362100, 281067, 298975, 73576, 97253, 350331, 317913, 314269,
    27045, 180150, 335090, 129023, 107793, 130853, 129063, 133238, 74047, 352765, 341652, 131297,
    133264, 234650, 133286, 133305, 85159, 74649, 135951, 231150, 240990, 109020, 74744, 133468,
    126698]
private theorem eq16c0 : m15 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 4, -1) (1, 0, 1)
  c16c0 = m16c0 := by decide +kernel
private noncomputable def c16c450 : List Nat :=
  [269864, 126726, 183793, 133487, 131001, 133546, 133571, 353906, 188569]
private theorem eq16c450 : m16c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 4, -1) (1, 0,
  1) c16c450 = m16 := by decide +kernel
private theorem eq16 : m15 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 4, -1) (1, 0, 1)
  (c16c0 ++ c16c450) = m16 := (fastChain eq16c0 eq16c450)
private noncomputable def c17 : List Nat :=
  [15, 30943, 34149, 40301, 34181, 127128, 90938, 29880, 63216, 63254, 235485, 75996, 34213, 201,
    232516, 146369, 91435, 27643, 89273, 9764, 83253, 134825, 34250, 83109, 76196, 83316, 9481,
    127560, 89328, 10670, 137333, 80251, 219485, 28402, 160525, 281763, 230695, 38338, 63535,
    100713, 23346, 23041, 266020, 23600, 31808, 35734, 155637, 137673, 153312, 54535, 265800,
    101101, 30150, 103996, 23832, 76618, 10451, 112066, 1508, 134617, 185173, 134201, 25097,
    237940, 64889, 155855, 3314, 224404, 66826, 289156, 290951, 154422, 28017, 75880, 127973,
    51106, 37614, 104423, 120423, 30063, 28439, 76844, 222258, 127573, 2316, 235038, 160635,
    12234, 82273, 100594, 303406, 147252, 145548, 134974, 137705, 155083, 2081, 152107, 326456,
    185527, 147189, 161577, 14295, 102717, 147390, 66735, 32319, 52578, 339088, 235805, 133759,
    148278, 78364, 13463, 114576, 89799, 154320, 128492, 78416, 266836, 67023, 129536, 127671,
    106567, 81465, 41950, 93325, 106610, 270354, 138793, 15504, 34420, 12900, 14087, 54676,
    100009, 136791, 99050, 24208, 14154, 101892, 148457, 148502, 5026, 339177, 69526, 346798,
    161180, 157184, 26187, 32800, 149440, 298090, 178623, 333506, 59351, 195739, 281863, 344459,
    280477, 140403, 157802, 79430, 361970, 218109, 125362, 146307, 168941, 310260, 256775, 362087,
    303681, 134489, 134538, 134549, 134570]
private theorem eq17 : m16 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 20 30 m17 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [88353, 15, 40281, 164241, 54834, 27498, 127059, 126977, 90938, 63216, 439, 40818, 127113,
    75996, 63329, 9764, 109755, 83253, 127082, 119976, 55073, 219485, 266020, 23346, 23600,
    160525, 31808, 155637, 281763, 158976, 120592, 127409, 23832, 155264, 76618, 127452, 10451,
    10465, 1170, 112066, 1095, 104466, 127461, 134617, 23905, 183869, 82520, 154236, 65671,
    133637, 224900, 54197, 38338, 54535, 1650, 265800, 127973, 51106, 101101, 103948, 28439,
    76844, 185173, 134201, 117897, 161585, 112327, 315112, 2316, 235038, 120880, 82273, 226349,
    127861, 66826, 191905, 148278, 78364, 13463, 78461, 67023, 128576, 160665, 106769, 221509,
    154430, 24961, 12900, 14087, 59103, 133852, 77104, 24222, 148457, 249611, 361146, 5024,
    159935, 339177, 272512, 69522, 175913, 287541, 263811, 160000, 5699, 339356, 160137, 7086,
    146211, 174481, 206850]
private theorem eq18 : m16 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [32, 235623, 80, 27590, 40281, 126979, 27498, 9129, 9296, 75996, 40301, 83109, 201, 127059,
    22424, 22452, 127033, 343, 22854, 242813, 27561, 127113, 297367, 29880, 83150, 127292, 119937,
    225995, 55503, 103761, 34779, 104423, 50305, 9157, 134825, 120065, 104935, 86313, 40419,
    49553, 465, 1124, 23055, 10796, 40818, 80539, 158976, 1536, 51106, 101101, 1170, 127461,
    23132, 64456, 162676, 81457, 260711, 127561, 1043, 63961, 10465, 1095, 183869, 156042, 82520,
    237940, 137673, 206418, 133637, 226349, 303287, 137705, 127825, 127855, 133683, 102658, 35802,
    226775, 127861, 51982, 24657, 24684, 225054, 41879, 41907, 39126, 54535, 101412, 34270, 28402,
    109638, 202557, 112066, 11109, 91931, 23683, 23905, 185173, 164586, 35883, 65088, 155625,
    65671, 12234, 54086, 25272, 12386, 296733, 101053, 38857, 128172, 11933, 269943, 39370, 39424,
    58273, 250474, 119128, 133759, 4572, 88535, 132041, 68593, 3850, 84257, 114647, 173566,
    106385, 32458, 106488, 323588, 106769, 160672, 15117, 281492, 3144, 128613, 24976, 77842,
    224900, 54197, 136791, 128643, 52145, 25027, 24222, 12958, 183354, 249611, 204026, 361146,
    227236, 257441, 355506, 32755, 16547, 59351, 133871, 7055, 7086, 146211, 128880, 206850,
    263131, 79430, 305148, 304489, 335783, 363452, 301209, 162244, 46856, 130762, 329604, 130844,
    8918, 234414, 97841, 246443, 21224, 21301, 292899, 345562, 183819, 21983, 311019, 133557,
    133955, 22109, 118861, 85281]
private theorem eq19 : m16 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [15, 32, 30943, 34149, 40281, 27590, 80, 27498, 230802, 9296, 235485, 242813, 89273, 302050,
    119937, 90938, 22854, 27658, 27643, 80539, 9764, 34250, 222184, 201, 9504, 55204, 465, 40818,
    76196, 219485, 137333, 41226, 137673, 225995, 37614, 23041, 131768, 31808, 80848, 1536,
    127560, 240893, 39141, 104423, 38731, 82520, 65671, 206418, 81126, 3314, 131381, 82273,
    153312, 41626, 226349, 224404, 30407, 134012, 289156, 81465, 224900, 4815, 24208, 14154,
    226155, 54535, 265800, 76596, 104526, 34270, 1043, 10204, 202557, 1508, 30063, 23683, 315090,
    127573, 1717, 35883, 221534, 112327, 147010, 2316, 160635, 185233, 329754, 128046, 54086,
    247345, 90068, 25272, 152107, 215697, 102951, 14295, 13247, 286871, 76746, 102717, 147390,
    235083, 52578, 119128, 133759, 105379, 88535, 258848, 78416, 173566, 106488, 127671, 263102,
    15504, 34420, 14087, 67497, 113021, 160690, 52145, 148502, 361146, 346798, 224115, 328387,
    244392, 32800, 356900, 256542, 140089, 59351, 129784, 195739, 146211, 206850, 150306, 335783,
    218109, 146307, 303540, 134570, 130844, 33205, 299016]
private theorem eq20 : m16 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21c0 : List Nat :=
  [32, 9086, 27429, 9129, 126979, 91371, 127033, 22424, 9171, 83109, 127059, 54875, 144818,
    242813, 29880, 127082, 127148, 235640, 9314, 40818, 246926, 52935, 201528, 164310, 103761,
    33584, 127113, 127292, 257559, 63329, 129420, 75996, 31107, 33535, 127327, 119976, 99636,
    127091, 297367, 129898, 55073, 184820, 214989, 1124, 80300, 83148, 338648, 9892, 134825,
    63663, 120065, 104935, 155486, 485, 176357, 154040, 134844, 129424, 120592, 101412, 31600,
    164593, 117815, 10465, 134931, 183869, 75912, 75868, 49535, 54535, 1650, 127396, 37894,
    135068, 1068, 176316, 50305, 10399, 49553, 163059, 127536, 127973, 130274, 236690, 159018,
    53035, 127461, 104507, 326491, 261259, 33884, 158976, 64287, 321726, 89404, 34856, 98583,
    127409, 50946, 1170, 109638, 112066, 1095, 76371, 104466, 23905, 249262, 134886, 31476,
    202433, 56109, 28051, 81034, 55757, 63961, 127452, 52785, 243025, 127386, 10604, 86313, 10148,
    76596, 101101, 155264, 23679, 1611, 103948, 63804, 28439, 23132, 28094, 129502, 170252,
    133637, 48416, 147139, 25504, 132345, 192132, 130509, 13650, 127561, 51106, 100922, 1222,
    127708, 120544, 265268, 185141, 134104, 89594, 287336, 65157, 159088, 81175, 252990, 54086,
    226349, 303287, 12349, 162676, 28978, 137705, 155083, 177210, 159117, 129609, 127781, 24041,
    128172, 104891, 66046, 111612, 58728, 90133, 127861, 51925, 166328, 24657, 24684, 68150,
    128576, 224475, 24185, 78793, 136791, 51151, 202557, 160508, 91931, 23683, 185173, 100904,
    144744, 89449, 156042, 261467, 270155, 82520, 164862, 112327, 104602, 176381, 164908, 266046,
    24406, 82615, 128108, 41672, 11740, 185550, 93633, 296733, 135004, 31765, 11933, 127825,
    66025, 269943, 252849, 202513, 133683, 105952, 128211, 100046, 247191, 40501, 131392, 14313,
    128286, 176893, 138142, 195451, 184220, 128336, 128352, 78366, 88535, 132041, 93843, 135269,
    84257, 114647, 13593, 112818, 68749, 121750, 118315, 112849, 225054, 118375, 253357, 211378,
    121846, 171726, 106769, 221509, 15095, 128596, 160672, 135350, 102568, 39126, 77094, 133852,
    93469, 77104, 24222, 77135, 77141, 80422, 10451, 164738, 23279, 156019, 117897, 35883, 65088,
    173339, 155313, 321794, 155625, 65671, 156095, 36156, 12131, 161609, 131159, 120880, 38948,
    132255, 57845, 39288, 247154, 11312, 101053, 102658, 13141, 67636, 34982, 147821, 15221,
    258736, 128230, 231485, 237125, 147888, 89786, 185681, 104019, 143225, 226589, 185713, 36359,
    92411, 152154, 324457, 135257, 138619, 132438, 24616, 147629, 128492, 112768, 68624, 132495,
    2936, 24643, 136286, 129667, 111309, 128514, 129690, 147414, 128571, 166457, 266135, 15081,
    84389, 281492, 43004, 12887, 154430, 84030, 159302, 24951, 121880, 12900, 128613, 132179,
    24976, 224900, 54197, 283054, 128643, 284820, 114978, 52145, 24230, 67555, 156771, 348083,
    139143, 184743, 161913, 274921, 249611, 250377, 204026, 361146, 159935, 119798, 260982,
    178015, 340296, 167081, 213851, 192839, 295028, 174149, 310546, 198597, 160000, 86507, 178601,
    318785, 333421, 198769, 317601, 295465, 339356, 183386, 352888, 345485, 135401, 338696,
    129769, 250866, 143584, 128785, 132720, 135466, 6361, 135472, 123676, 271634, 162144, 71541,
    328061, 341260, 193449, 345140, 233733, 299840, 320932, 7086, 210676, 363079, 133879, 135573,
    85783, 179183, 305148, 304395, 135622, 262488, 233935, 72645, 60926, 363668, 249980, 335783,
    361970, 214335, 298673, 332509, 162244, 348859, 339501, 133036, 204964, 150713, 125311,
    335866, 135734, 232472, 135766, 133062, 258324]
private theorem eq21c0 : m15 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 4, -3) (1, 0, 1)
  c21c0 = m21c0 := by decide +kernel
private noncomputable def c21c450 : List Nat :=
  [363259, 33153, 317330, 135836, 187781, 97249, 130819, 8901, 314269, 290139, 262125, 180150,
    333637, 194483, 182754, 345535, 352765, 246443, 21224, 224760, 108738, 88817, 129162, 52685,
    135977, 135994, 136003, 213544, 126668, 136044, 109020, 136060, 74742, 133450, 288910, 183819,
    133487, 131005, 136096, 344351, 353906, 22109, 188569, 118861, 270928, 109502, 136134]
private theorem eq21c450 : m21c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 4, -3) (1, 0,
  1) c21c450 = m21 := by decide +kernel
private theorem eq21 : m15 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 4, -3) (1, 0, 1)
  (c21c0 ++ c21c450) = m21 := (fastChain eq21c0 eq21c450)
private noncomputable def c22 : List Nat :=
  [88353, 164241, 75477, 27909, 75450, 37278, 75535, 129402, 37848, 28351, 158934, 129930, 52919,
    34843, 343, 214701, 89251, 81065, 185083, 23832, 63847, 31685, 316186, 88723, 136687, 23346,
    266020, 32199, 31808, 10911, 219614, 2341, 130363, 75661, 113800, 38741, 56160, 1264, 120193,
    64721, 88983, 160566, 297617, 131504, 200856, 58742, 66656, 13172, 29134, 58997, 191990,
    67023, 29367, 127952, 33830, 89221, 127356, 22887, 91013, 249236, 76618, 120423, 131120,
    160538, 38604, 80812, 160525, 83574, 161585, 155637, 109915, 127616, 281763, 188923, 183629,
    258608, 77430, 136719, 104871, 102685, 249305, 267652, 92980, 248951, 66826, 134267, 236910,
    67897, 258859, 253074, 87325, 78461, 53466, 67024, 136313, 160665, 58579, 24961, 14087,
    128635, 156003, 314885, 32604, 59103, 177480, 136661, 267719, 357332, 69522, 207847, 171847,
    16356, 178213, 154636, 317585, 356900, 167778, 139962, 332612, 361255, 157387, 346898, 130145,
    26438, 174481, 263131, 46167, 18411, 133303, 40134, 246592, 313188, 240990, 266663]
private theorem eq22 : m21 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 20 30 m22 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [88353, 20, 75384, 164241, 131330, 75450, 75535, 91395, 129402, 22363, 158853, 37848, 133621,
    158934, 158945, 214701, 219464, 535, 343, 185083, 75679, 34779, 22887, 81065, 34792, 104957,
    881, 83574, 10911, 9157, 131708, 23346, 109705, 56007, 266020, 86677, 316186, 272466, 297617,
    84203, 166387, 29367, 99041, 89221, 75661, 36121, 51684, 136687, 38480, 23832, 155292, 23875,
    89557, 160538, 88692, 55454, 129974, 114199, 88983, 184677, 235038, 160566, 1853, 128046,
    281763, 188923, 128150, 130363, 51503, 134267, 236910, 78461, 191990, 67023, 127676, 32053,
    15041, 24961, 14087, 128635, 156003, 314885, 59103, 177478, 59130, 25027, 357334, 161986,
    69522, 16356, 178213, 359911, 317585, 332612, 346898, 7055, 145634, 174489, 259669, 263131,
    18409, 136556]
private theorem eq23 : m21 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20, 235623, 34155, 90922, 219405, 40281, 22363, 172, 75535, 37278, 35514, 343, 155144, 34779,
    158853, 501, 31262, 75543, 33856, 9157, 34792, 185083, 145505, 201, 282388, 146708, 136169,
    256238, 81065, 164586, 37848, 226014, 36121, 1142, 22887, 10217, 83574, 219614, 129477,
    127952, 158867, 131708, 127356, 51684, 170990, 1567, 23875, 23466, 266020, 129974, 23578,
    184677, 297617, 25181, 2111, 166397, 173566, 191990, 318962, 41879, 136313, 127676, 29367,
    314885, 99041, 80539, 33830, 35349, 103455, 38480, 23832, 38732, 1264, 221479, 64082, 272466,
    88983, 1853, 188923, 203868, 336449, 177225, 56898, 56427, 128150, 92250, 127855, 275346,
    134267, 183298, 223716, 136298, 128550, 66247, 106488, 32053, 15534, 39664, 145739, 132207,
    173666, 153972, 85716, 350759, 59130, 25958, 340029, 25027, 357334, 161986, 287473, 16146,
    16240, 171847, 16356, 178213, 171868, 346898, 7055, 263131, 46167, 18409, 169205, 187821,
    8918, 184965, 126021, 187866, 352452, 142476, 136556, 349099, 85281]
private theorem eq24 : m21 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [235623, 22304, 40281, 75477, 27498, 75450, 37278, 27909, 40301, 201, 9296, 80230, 22854,
    129402, 22720, 9157, 22452, 34230, 35514, 214845, 103383, 343, 34779, 119937, 63647, 214701,
    75661, 38358, 34843, 89221, 88723, 23714, 56199, 81067, 237732, 129473, 33830, 35349, 282388,
    160491, 1536, 1043, 113800, 23055, 127360, 219614, 55313, 10796, 55566, 260711, 1142, 83738,
    38507, 76349, 1264, 221479, 63847, 120193, 35639, 263208, 129976, 160616, 25181, 131746, 2579,
    130447, 226775, 29134, 29194, 41879, 127676, 41907, 127952, 115620, 85351, 38480, 38741,
    56160, 38604, 164586, 112033, 197288, 336157, 160566, 247305, 155570, 83795, 128089, 2111,
    243463, 131504, 127855, 161663, 92888, 250474, 134267, 4572, 68593, 3850, 177511, 67897,
    86110, 148062, 54172, 253074, 87325, 173566, 53466, 128550, 106488, 39664, 85716, 210897,
    25027, 326591, 183354, 320503, 171847, 16356, 154636, 157387, 7055, 128880, 206850, 263131,
    46471, 8918, 246113, 129063, 133303, 21983, 311019, 133955, 85281]
private theorem eq25 : m21 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [221764, 32, 22304, 9086, 40281, 75476, 9129, 22394, 126979, 37278, 27590, 40784, 83108, 22720,
    201, 119937, 75996, 22854, 22424, 127059, 80230, 9157, 75553, 127082, 54875, 127055, 164310,
    52933, 343, 33830, 35514, 201528, 33584, 127292, 242813, 144818, 127180, 22452, 127113,
    103761, 103383, 257559, 35349, 465, 158976, 338648, 485, 120065, 1124, 40818, 49535, 203309,
    155486, 33856, 50305, 127091, 170028, 134825, 176357, 164593, 80539, 160491, 130274, 183198,
    28779, 86313, 83150, 127356, 23714, 176316, 114095, 249262, 64082, 219614, 10604, 112033,
    56109, 127561, 127396, 89404, 83738, 34270, 11109, 91931, 127386, 326491, 164586, 33884,
    55566, 35298, 127536, 54535, 1536, 1401, 51106, 37894, 135068, 23679, 222232, 23683, 53035,
    63847, 52785, 127360, 144744, 263208, 35649, 155610, 128571, 91652, 34856, 80781, 236690,
    1043, 113800, 1068, 1170, 41324, 1611, 23466, 1264, 221479, 270155, 23756, 161274, 170422,
    65088, 287336, 197288, 128294, 119202, 28310, 24657, 24684, 24712, 127676, 128576, 260711,
    1648, 1567, 321726, 23055, 76349, 109638, 202557, 76371, 127461, 261467, 35883, 82520, 155625,
    112327, 307444, 155648, 159088, 2341, 54086, 226349, 162676, 128089, 128108, 48416, 39288,
    191602, 121109, 184920, 127525, 83840, 58728, 226775, 66625, 25504, 132345, 39370, 128287,
    176893, 186219, 106103, 51982, 119128, 148285, 143235, 148010, 54475, 147629, 25711, 243906,
    13593, 166397, 173566, 225054, 41879, 128550, 118375, 41907, 253357, 166457, 170990, 38480,
    127695, 127409, 51151, 1222, 131122, 1095, 164738, 23905, 23132, 114145, 159046, 1717, 114366,
    176381, 165265, 247305, 76903, 252990, 24406, 203868, 303287, 82615, 50660, 2111, 177202,
    200827, 128150, 247154, 127792, 101053, 101602, 128172, 11933, 127825, 315131, 133683, 102658,
    28581, 121593, 191354, 309705, 13141, 105952, 92888, 275844, 25459, 90129, 232806, 132375,
    127861, 176521, 14313, 39424, 143225, 92350, 270945, 58273, 250474, 250835, 134267, 138162,
    14546, 32024, 40535, 184220, 128336, 128352, 105379, 32356, 32378, 4572, 4598, 216182, 249480,
    152146, 324457, 68593, 177511, 128445, 128492, 84257, 132495, 54172, 87325, 223716, 24643,
    106385, 156578, 340120, 253469, 156771, 183354, 348083, 26024, 139143, 320503, 267702, 249611,
    204026, 361146, 156949, 330940, 216376, 177991, 139442, 171732, 287473, 16146, 16240, 171847,
    16356, 160839, 352913, 157116, 352888, 157387, 291661, 59415, 359935, 341522, 128787, 135472,
    299840, 225405, 276957, 363079, 133879, 206850, 79629, 311253, 60933, 363668, 335783, 363452,
    361970, 179792, 135766, 46856, 329604, 19559, 246162, 129063, 180282, 320154, 239789, 97841,
    129091, 47461, 130905, 213544, 109020, 288910, 74753]
private theorem eq26 : m15 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [22363, 80, 9296, 27429, 27498, 75450, 31107, 129402, 27561, 34230, 246926, 129420, 501, 154040,
    29880, 23007, 86772, 81067, 170252, 129976, 85351, 225995, 296675, 83178, 112066, 81457,
    75868, 256238, 243025, 297408, 160616, 237940, 28978, 195451, 88535, 129424, 10148, 101412,
    63961, 10465, 63804, 156042, 321794, 336157, 104602, 131904, 51431, 185922, 130447, 25272,
    12386, 129631, 35802, 138416, 78366, 3737, 138619, 258848, 29194, 136286, 129667, 53466,
    131449, 128514, 114715, 68150, 15779, 356654, 32755, 338696, 285726, 301209, 298673, 46471,
    52685]
private theorem eq27 : m26 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, 8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [219405, 88381, 22363, 172, 27429, 9171, 320, 75543, 158853, 37848, 31107, 55073, 9804, 75734,
    23333, 184820, 91371, 29880, 129930, 501, 145505, 129974, 246926, 163059, 146708, 112066,
    134104, 131469, 75868, 256238, 120592, 38732, 103948, 89594, 129990, 197445, 195451, 88535,
    129667, 119978, 10148, 36121, 63961, 51022, 10465, 63804, 243025, 55313, 156042, 161073,
    104602, 1853, 297617, 144279, 51431, 28978, 155083, 252849, 138142, 183296, 36359, 4577,
    78366, 13544, 3893, 2936, 68770, 136286, 68150, 68946, 186310, 357334, 161986, 192839, 178213,
    143584, 346898, 96330, 7980, 298673, 52685, 352452, 126668]
private theorem eq28 : m26 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, 8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 20 30 m28 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [219405, 88381, 22363, 172, 9296, 27429, 63, 27498, 75543, 129, 320, 22924, 319, 9804, 75734,
    501, 184820, 29880, 129930, 28381, 37224, 146708, 112066, 76253, 145505, 131469, 63265,
    296675, 144385, 256238, 120592, 38732, 28744, 297408, 76955, 14295, 195451, 129667, 85351,
    119826, 23007, 36121, 63961, 10465, 52979, 10656, 243025, 156042, 321794, 160616, 336157,
    104606, 1821, 28978, 138416, 232824, 226589, 181589, 138142, 36359, 4577, 78366, 3737, 13544,
    3893, 138942, 68770, 88554, 25775, 68946, 216228, 186310, 161986, 43992, 212209, 222843,
    39904, 7980, 298673, 288276, 330740, 8701, 255259, 52685, 133938, 352452]
private theorem eq29 : m26 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, 8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [80, 9296, 63, 27498, 31107, 27525, 52948, 230802, 27561, 34230, 319, 320, 27643, 9804, 129,
    22924, 91496, 9813, 242990, 85351, 37224, 28381, 76253, 63265, 23007, 86772, 129420, 225995,
    1420, 55435, 130508, 131469, 81457, 113764, 296675, 75868, 226155, 170252, 297408, 104606,
    237940, 266708, 183569, 81436, 256238, 23648, 39141, 10245, 11446, 160616, 336157, 262260,
    176493, 4377, 185922, 215697, 129631, 50640, 56647, 138416, 14295, 235083, 4577, 138619,
    29167, 3893, 29194, 68770, 15779, 161986, 139528, 5177, 16380, 131242, 274832, 304489, 60782,
    39904, 168563, 280773, 286197, 322586, 255259, 330120, 352452, 108946, 27248, 236537]
private theorem eq30 : m26 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, 8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [221764, 32, 22304, 63, 9086, 40281, 230802, 80, 75450, 9129, 9296, 37278, 27590, 27498, 27525,
    83108, 27561, 22854, 129402, 201, 119937, 22728, 9157, 246926, 242813, 63243, 52933, 31107,
    85351, 33830, 27643, 9504, 343, 9391, 225995, 86772, 34230, 23007, 22924, 485, 129420, 75868,
    465, 103383, 35349, 203309, 127113, 103761, 296675, 80539, 313806, 120065, 50305, 315090,
    33856, 40818, 54535, 219614, 28779, 112033, 56199, 39141, 91068, 170252, 202433, 34843,
    236690, 309379, 260711, 56109, 64148, 127396, 23055, 222232, 104423, 1170, 109638, 243025,
    35639, 64456, 160491, 226155, 1536, 127356, 91652, 28051, 34270, 31308, 37614, 1043, 63931,
    38741, 202557, 1611, 23466, 1264, 240186, 144744, 164586, 83759, 160616, 89955, 104606,
    147010, 159088, 54086, 127498, 39370, 130508, 81457, 38921, 48461, 23679, 38507, 76349, 91931,
    23683, 63847, 197288, 336157, 237940, 206418, 185233, 128057, 226349, 2559, 203868, 200306,
    39221, 183569, 39288, 12386, 191602, 128211, 226775, 14295, 128261, 4425, 39424, 92350, 13423,
    81436, 32378, 122967, 143235, 271185, 54475, 128445, 49716, 25711, 223716, 29194, 173566,
    28619, 318962, 41879, 24712, 220280, 41907, 1650, 321726, 98583, 113800, 10451, 38604, 219723,
    11446, 23756, 89713, 35883, 33899, 112327, 114366, 155648, 262260, 23638, 127734, 176493,
    53342, 4377, 12362, 185922, 130447, 25272, 130461, 2111, 200827, 302077, 101053, 129631,
    128172, 39007, 127839, 269943, 12013, 56647, 309705, 102951, 92888, 105131, 138416, 25459,
    147827, 286871, 40501, 14313, 235083, 39456, 143225, 203418, 270945, 58273, 250474, 143349,
    138162, 14546, 119128, 148265, 32358, 4598, 287327, 216182, 135257, 3850, 177511, 138617,
    132440, 29167, 258848, 24643, 28607, 29205, 211378, 266135, 253469, 348083, 249611, 15779,
    156931, 361146, 202759, 271368, 139318, 139452, 111378, 15940, 342052, 171734, 16064, 16240,
    225241, 5332, 171847, 263726, 257441, 355506, 16380, 320304, 263859, 139779, 167362, 134382,
    140089, 59351, 140163, 195739, 130608, 299840, 276957, 30638, 146211, 340557, 130668, 206850,
    79629, 337301, 343370, 304489, 60782, 319645, 363668, 335783, 363452, 301209, 33046, 46471,
    280773, 46856, 130741, 303540, 130780, 144071, 129063, 97841, 27118, 246443, 108760, 130905,
    21609, 240990, 74744, 133426, 133468, 27248, 352059, 219143, 236537]
private theorem eq31 : m15 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [22376, 75477, 22403, 22424, 54875, 131337, 83078, 214701, 164593, 154040, 23339, 83162, 9711,
    9653, 81067, 131139, 10604, 113764, 89394, 215102, 326491, 80848, 112241, 34856, 159018,
    215149, 1420, 100920, 131768, 164641, 146828, 89592, 65743, 131750, 25322, 166770, 52578,
    93079, 36089, 177003, 13650, 38332, 51151, 10204, 86870, 131120, 76371, 63804, 114145, 137333,
    219563, 55483, 82520, 81126, 13001, 155570, 131381, 41626, 247345, 77372, 211778, 130330,
    131183, 247154, 38846, 131504, 11936, 104871, 191354, 66608, 13247, 110013, 251682, 226923,
    192359, 203163, 224354, 3951, 132495, 131449, 53197, 122451, 198019, 128571, 263102, 342833,
    260982, 177987, 244248, 346798, 16500, 157116, 133008, 125221, 265960, 250071, 131311, 30826]
private theorem eq32 : m31 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, 8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [27429, 75477, 127059, 22424, 54875, 33584, 127292, 164593, 214701, 257559, 154040, 75785,
    338648, 89404, 83738, 215102, 131139, 10604, 83150, 134825, 51106, 55894, 81067, 86313, 55566,
    93518, 13650, 38480, 34856, 159018, 100920, 137333, 183198, 146818, 326491, 161274, 155625,
    131750, 25322, 195451, 148285, 39568, 225054, 10148, 1124, 51151, 86870, 131120, 160508, 1095,
    76371, 63804, 164738, 127461, 23905, 181481, 82520, 155570, 131381, 50660, 284854, 247154,
    131504, 11933, 25390, 133683, 275844, 154314, 51982, 32024, 184220, 4572, 88535, 93843,
    224354, 147629, 114647, 131449, 128514, 128571, 118375, 183354, 204026, 156949, 227236,
    177991, 244248, 16146, 257412, 244392, 16500, 338696, 135472, 60933, 265960, 246162, 130853,
    131311, 47461, 21224]
private theorem eq33 : m31 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, 8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 30 m33 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [75476, 22403, 22424, 131337, 54875, 33584, 127292, 127055, 129, 9813, 257559, 164593, 37224,
    155478, 75785, 9804, 9653, 22710, 1420, 76253, 137333, 10604, 113764, 83150, 89404, 83738,
    55894, 326491, 134105, 86313, 55566, 119202, 119826, 49535, 112241, 38480, 34856, 161274,
    170422, 183031, 41626, 163480, 25322, 291009, 148285, 225054, 38332, 127536, 10190, 23648,
    1124, 10245, 159018, 160508, 1095, 76371, 164738, 127461, 23905, 114145, 183198, 181481,
    261467, 82520, 85585, 13001, 247345, 50660, 284854, 130330, 247154, 127806, 11933, 25390,
    133683, 15286, 251682, 4479, 106103, 51982, 32024, 184220, 14588, 226915, 4572, 88535, 93843,
    224354, 147629, 114647, 39568, 122451, 198019, 128571, 127676, 263102, 204026, 216376, 227236,
    177987, 287473, 244248, 16146, 257412, 244392, 160839, 262401, 184779, 157116, 132646, 131242,
    262001, 225405, 96605, 125221, 322586, 246162, 255259, 47461]
private theorem eq34 : m31 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, 8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [22376, 50752, 75476, 102354, 230849, 22403, 22424, 214701, 129, 131337, 161550, 246948, 127292,
    75785, 9813, 10190, 1420, 236075, 22710, 214999, 9653, 203625, 131139, 113764, 83150, 9804,
    9711, 83738, 55483, 55566, 112241, 23648, 23903, 164641, 203583, 137333, 183031, 131750,
    163480, 25322, 88999, 52578, 93079, 148285, 4618, 36089, 225054, 38332, 1124, 10245, 100920,
    86870, 38731, 215102, 146828, 219563, 13001, 155570, 131381, 247345, 284854, 130330, 131183,
    11270, 131504, 11936, 53142, 297684, 15286, 25560, 66836, 106103, 14588, 226923, 192359,
    203163, 224354, 3951, 177003, 131448, 263102, 236925, 342833, 16146, 116315, 262401, 131242,
    262001, 131491, 19196, 96605, 125221, 229357, 131311]
private theorem eq35 : m31 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, 8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [7, 90904, 30943, 75450, 27590, 54373, 90930, 214701, 137141, 254, 80539, 232001, 201, 30997,
    40919, 98420, 48172, 48185, 35349, 76196, 27643, 22720, 22999, 85521, 31107, 34230, 38304,
    28017, 52542, 22656, 80251, 9481, 31258, 55204, 137212, 261773, 120120, 155097, 137193,
    222173, 9978, 27723, 241997, 134844, 163282, 137158, 274756, 317394, 27973, 172711, 146369,
    134073, 164395, 282388, 9711, 89273, 154016, 23013, 22932, 80749, 127356, 55668, 55787, 37614,
    31334, 23474, 35365, 315090, 10670, 127573, 161255, 31482, 776, 33705, 236609, 160491, 120733,
    38921, 1036, 31308, 23832, 104423, 30063, 114095, 54535, 215102, 137333, 120470, 86962, 41354,
    83457, 27873, 86870, 64020, 38731, 23256, 88684, 243025, 176347, 243052, 120259, 146828,
    89357, 249213, 120361, 64587, 240813, 131682, 91652, 127409, 76264, 10073, 203609, 265268,
    85905, 38536, 56199, 164641, 932, 164568, 100920, 10204, 76653, 127560, 155789, 28804, 50340,
    118033, 25134, 41555, 34371, 282964, 271121, 81220, 131750, 176792, 176493, 270280, 220050,
    146452, 39212, 137513, 56920, 219812, 215697, 121052, 137536, 183053, 130330, 48437, 64005,
    93489, 93518, 89955, 112350, 104817, 138015, 11521, 34958, 160635, 130428, 127734, 195281,
    137436, 137356, 153312, 103827, 83795, 203868, 286888, 290402, 137705, 215499, 130461, 152107,
    137386, 132261, 130484, 1707, 137663, 297340, 33899, 35734, 160616, 215259, 197288, 336157,
    138378, 38793, 131381, 100594, 137446, 25196, 48525, 121386, 146976, 121021, 92814, 137743,
    137788, 83706, 132281, 87191, 137587, 137673, 91029, 50361, 138028, 3476, 146471, 133984,
    2081, 181438, 11719, 103563, 137721, 36204, 137797, 134012, 138448, 128261, 198216, 35403,
    32319, 230056, 200941, 260779, 235083, 138118, 93079, 31780, 14489, 36017, 32358, 192359,
    110141, 138192, 297644, 138617, 42611, 122387, 83957, 121813, 138726, 220280, 137881, 137898,
    147691, 237995, 166929, 263102, 81465, 211378, 53219, 32485, 32505, 67315, 86462, 39683,
    39711, 105828, 32604, 77842, 54676, 113021, 160690, 114986, 138844, 210242, 15576, 115620,
    165970, 82494, 56330, 191707, 112536, 103577, 14295, 215755, 250951, 32294, 286871, 122121,
    138489, 67652, 14328, 128249, 102744, 36273, 152074, 58147, 128295, 31957, 40522, 31971,
    52578, 138149, 210638, 333735, 4544, 222589, 13463, 203163, 54475, 119191, 260845, 53165,
    52044, 3951, 87305, 119259, 211883, 43857, 29192, 78416, 131549, 263393, 66201, 28617, 129690,
    118356, 138973, 138281, 303821, 12739, 265438, 175810, 85488, 28633, 14940, 81517, 29280,
    32067, 138742, 32522, 13885, 156491, 106670, 138793, 118408, 123291, 115511, 132586, 211426,
    68334, 15504, 161847, 121880, 113003, 177480, 78793, 127966, 4775, 210146, 24208, 14172,
    138348, 25057, 106861, 13247, 319149, 39380, 138064, 15369, 3641, 101278, 122258, 138528,
    138179, 235805, 133759, 93140, 83894, 128400, 132429, 138869, 86110, 326530, 84277, 134272,
    138956, 3028, 220267, 24765, 177437, 93287, 225934, 186065, 132569, 132622, 123312, 78815,
    163668, 88598, 336371, 163688, 90467, 139055, 291128, 303937, 238424, 238478, 139129, 159834,
    296856, 139176, 139187, 90496, 192587, 69262, 139203, 139219, 161911, 259003, 87706, 304014,
    139270, 330810, 287393, 309636, 271368, 198376, 139318, 345786, 227267, 139350, 360372,
    139397, 139417, 204033, 139430, 139452, 360542, 139461, 32733, 139510, 189309, 139536, 357942,
    267866, 69770, 346798, 210779, 224115, 285621, 224503, 278753, 183078, 44174, 350072]
private theorem eq36c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 2, 1) (1, 0, 1)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [175899, 330444, 184754, 54696, 202791, 139594, 257441, 139619, 163757, 139642, 291266, 139667,
    139690, 302271, 70212, 320193, 16576, 139779, 360558, 227553, 227582, 278102, 267972, 332459,
    91230, 116760, 355029, 204316, 149211, 335588, 244510, 202297, 116787, 331448, 327681, 70449,
    211574, 298062, 162880, 247775, 113275, 139848, 70553, 139877, 333051, 32784, 32804, 272686,
    293741, 70670, 315441, 186706, 103101, 317585, 139962, 100179, 363367, 163827, 247826, 70736,
    52297, 117035, 228014, 157310, 333506, 117048, 87921, 29456, 333945, 140003, 140019, 254132,
    140074, 59302, 140089, 59351, 140105, 299688, 233524, 162948, 299712, 291661, 193278, 39775,
    348491, 178775, 346872, 140136, 44855, 350596, 140163, 140185, 195739, 209606, 340379, 140217,
    360398, 297203, 190742, 289125, 149684, 334036, 328110, 283304, 301003, 271623, 26327, 257519,
    279407, 45279, 341746, 45357, 206963, 140339, 95510, 17669, 281863, 344459, 34633, 162993,
    348415, 305398, 193614, 225313, 157690, 211259, 30638, 280477, 140403, 305430, 140419, 140451,
    140502, 301124, 204685, 140528, 54707, 18004, 349550, 140618, 312360, 337665, 140675, 86133,
    302850, 221710, 124298, 168251, 283522, 140783, 7522, 60078, 60094, 301805, 230244, 39883,
    168423, 268674, 150342, 79443, 344615, 326783, 124480, 79494, 158148, 124527, 236438, 18453,
    140837, 124629, 162229, 60381, 18573, 340589, 354448, 271900, 140938, 140976, 96145, 141020,
    141036, 18709, 254708, 228830, 96248, 358376, 46314, 269041, 231550, 141116, 150540, 349864,
    290352, 7933, 125069, 7947, 141155, 61060, 310180, 240664, 141168, 81903, 131491, 350549,
    141225, 26717, 96685, 194215, 141235, 363394, 19311, 160393, 357582, 343453, 218109, 316561,
    316577, 8468, 8492, 318845, 46834, 125436, 141322, 8557, 8560, 205023, 307392, 313140, 141372,
    292316, 125513, 260135, 313266, 141440, 190971, 218222, 141532, 133104, 26887, 144676, 34694,
    141593, 40608, 141631, 141638, 333470, 180033, 150999, 349812, 141711, 26913, 218389, 234247,
    162500, 141718, 356961, 237516, 317330, 174953, 281067, 298975, 61684, 125955, 97253, 141747,
    131566, 126002, 284135, 347314, 218557, 256837, 8929, 294952, 126041, 53836, 47377, 158837]
private theorem eq36c450 : m36c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 2, 1) (1, 0, 1)
  c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 2, 1) (1, 0, 1) (c36c0
  ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [75404, 82019, 27471, 63126, 34173, 22345, 127019, 75477, 34149, 34181, 9082, 85298, 54564,
    80345, 129867, 89201, 82150, 27498, 127112, 48203, 35298, 232516, 136145, 127128, 40328,
    27686, 91435, 85351, 27935, 83316, 40301, 53927, 9238, 31327, 55028, 50752, 235485, 143033,
    86773, 38300, 9440, 75919, 40864, 91476, 86275, 229979, 111534, 103782, 31241, 31439, 203230,
    9532, 86650, 221778, 83162, 88723, 172731, 146719, 321815, 64500, 31604, 35387, 31465, 270122,
    86822, 144841, 131347, 34248, 39141, 64572, 183022, 242990, 196946, 50241, 214926, 33609,
    203561, 75963, 120010, 63616, 23650, 64192, 85891, 91931, 109744, 164482, 119882, 31135,
    31274, 260734, 64175, 64063, 38458, 23101, 80260, 31141, 75880, 89394, 56044, 64527, 64378,
    747, 27939, 101101, 171006, 215149, 35613, 215156, 131768, 112066, 31808, 89311, 76145,
    120314, 165342, 9547, 120599, 37894, 34270, 1163, 100868, 81065, 76408, 64246, 91870, 86704,
    22854, 63875, 27733, 23041, 120423, 81046, 23600, 99604, 197632, 41226, 24367, 28002, 241549,
    28204, 65328, 24395, 135081, 76913, 101531, 173394, 144351, 144179, 31903, 232793, 145833,
    145843, 152113, 211778, 14620, 153282, 159018, 1508, 80812, 64816, 165160, 165220, 3314,
    11539, 2316, 84108, 288957, 54086, 120949, 65347, 83501, 143187, 134974, 197941, 30407, 25272,
    279744, 28528, 145813, 147189, 67708, 90163, 144925, 155109, 232997, 186036, 176939, 51992,
    67860, 145987, 83922, 66169, 39579, 13670, 127671, 36422, 4751, 249149, 13995, 118465, 120403,
    84079, 173187, 137641, 247249, 114366, 65663, 12067, 161064, 271294, 332942, 101518, 131808,
    144906, 92146, 29002, 57810, 152920, 102951, 13210, 234920, 306194, 114466, 145002, 200229,
    66097, 115140, 4425, 39416, 145888, 147962, 267569, 148288, 122310, 144794, 66886, 122330,
    78368, 67834, 13501, 128429, 89799, 148092, 134313, 287287, 144757, 289156, 122451, 89808,
    177070, 297678, 67174, 24799, 170850, 285229, 92468, 211414, 160667, 32099, 209828, 220381,
    24970, 224482, 131879, 28688, 4338, 204012, 111221, 341721, 279991, 300723, 148700, 148757,
    259225, 291262, 107450, 148992, 70238, 359911, 149110, 94590, 251961, 341502, 328816, 331860,
    26217, 81765, 204409, 233562, 275195, 90758, 204479, 59725, 103684, 341547, 90794, 258137,
    45413, 230221, 153383, 239085, 231520, 7191, 332392, 72009, 18065, 288089, 289685, 7631, 7838,
    273877, 33027, 336709, 152540, 286089, 212985, 234101, 72873, 245595, 72934, 345252, 239427,
    144202, 19445, 53731, 330740, 125469, 19599, 316855, 245771, 144218, 73340, 141683, 298978,
    352350, 351559, 141839, 145356]
private theorem eq37 : m36 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 4, 3) (1, 0, 1) c37 =
  m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [37195, 22378, 29852, 52935, 89221, 9226, 50213, 34213, 33583, 145404, 99636, 52554, 102354,
    230849, 170013, 145514, 391, 33850, 55224, 145497, 206936, 10796, 197601, 85847, 34204,
    214845, 129380, 129403, 83194, 89534, 49872, 83389, 117970, 41651, 170096, 99698, 104556,
    143101, 170129, 225720, 37696, 352712, 34581, 246948, 261778, 104526, 81034, 51143, 56679,
    56160, 52962, 32199, 238286, 65157, 118924, 54643, 256241, 170635, 144240, 164968, 130447,
    65979, 152902, 87436, 77519, 92370, 224107, 106291, 94215, 68646, 144554, 29384, 133835,
    48960, 302504, 339214, 204342, 162078, 333418, 26274, 186935, 123538, 262843, 261358, 79533,
    256767, 33158, 361182]
private theorem eq38 : m37 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 8, 7) (1, 0, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 20 30 m38 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [33535, 22304, 63216, 52933, 89221, 257559, 145404, 33583, 34213, 33830, 99636, 164738, 75661,
    170013, 37579, 154040, 197600, 40807, 129403, 40890, 63254, 129420, 75868, 83194, 33660,
    152021, 83389, 170129, 214845, 120616, 117970, 103983, 246926, 131587, 63647, 89534, 81034,
    99698, 236606, 111506, 120378, 93528, 65918, 165383, 65979, 152902, 352712, 122641, 219485,
    226155, 80774, 56160, 38604, 52962, 112316, 98770, 137959, 176381, 65157, 256241, 127624,
    130447, 166754, 128286, 270945, 58891, 114619, 93267, 94071, 77075, 121904, 5332, 90707,
    149388, 162074, 358557, 261358, 158374, 354499, 60941, 125454, 352746, 206130, 136444, 143823]
private theorem eq39 : m37 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 8, 5) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [230802, 22376, 29852, 9149, 22304, 63216, 52933, 89221, 9226, 9296, 27631, 27658, 33830,
    104568, 102354, 80230, 170013, 143017, 134818, 37579, 403, 75868, 83389, 40890, 214999,
    143101, 170129, 214845, 129380, 246926, 219485, 146727, 85847, 76349, 112316, 118899, 28779,
    120378, 38545, 1758, 65918, 352712, 123066, 42902, 58599, 129402, 225995, 158962, 285117,
    131587, 321726, 120616, 63828, 38604, 63847, 40350, 238286, 170635, 165383, 130447, 265384,
    128286, 203418, 270945, 203255, 68590, 114619, 36407, 131448, 12729, 93266, 25958, 24228,
    36583, 162074, 333418, 123538, 270698, 280426, 206278, 145797, 33205, 143823]
private theorem eq40 : m37 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 8, 5) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [230802, 22376, 37195, 29852, 9149, 22394, 101, 9226, 27631, 143017, 9098, 230849, 145404,
    120193, 54991, 33850, 206936, 129403, 104556, 170607, 41651, 246926, 40890, 403, 197601,
    83194, 145497, 83389, 170584, 102354, 34204, 129380, 127300, 85847, 38604, 143101, 28779,
    38547, 238286, 118924, 152007, 123066, 42902, 246948, 131587, 81034, 120433, 170300, 76349,
    56160, 11109, 82226, 40350, 105019, 12255, 170635, 131904, 25215, 144240, 65918, 267531,
    165383, 130447, 42202, 166754, 152902, 203418, 175744, 106291, 36407, 32050, 93266, 14040,
    48960, 24228, 302504, 259189, 36585, 212312, 162078, 333418, 123538, 270698, 7057, 206278,
    353948, 33158, 30788, 361182, 33205]
private theorem eq41 : m37 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 8, 7) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [22304, 82019, 34149, 34173, 22345, 75477, 33535, 34181, 85298, 80345, 54564, 63216, 89201,
    22627, 127128, 40807, 232516, 52933, 33830, 164237, 129402, 89221, 85351, 143033, 119882,
    75661, 235485, 83316, 40890, 83162, 34282, 88723, 219485, 31233, 63860, 80230, 197600, 37579,
    63663, 321815, 163220, 34248, 33558, 34213, 154040, 164738, 403, 137183, 270122, 120010,
    63616, 206050, 75868, 9665, 214926, 143062, 313806, 129420, 131351, 63647, 63817, 143093,
    214242, 214845, 98468, 260734, 38741, 99604, 76074, 120378, 246926, 226155, 10148, 120531,
    221778, 131120, 64500, 104568, 120165, 41226, 51130, 81067, 31370, 86704, 131587, 89394,
    215149, 100868, 31808, 234894, 131618, 38458, 54991, 285117, 75880, 240893, 41119, 91013,
    23041, 112316, 23101, 225995, 265800, 37894, 51143, 35613, 120403, 38507, 231691, 28739,
    23600, 98770, 137959, 130404, 12217, 120949, 143280, 25239, 38947, 145813, 93633, 80260,
    159018, 215156, 1508, 38604, 134617, 29969, 24313, 89592, 275330, 159088, 65681, 175599, 3314,
    2316, 144873, 131808, 82273, 41626, 247345, 65918, 165383, 30407, 25272, 145843, 247596,
    104925, 27840, 55742, 236690, 23847, 120616, 56020, 63847, 137633, 35882, 104602, 65743,
    12153, 127624, 120774, 120646, 76913, 132227, 43146, 131926, 171230, 185922, 120995, 130447,
    185527, 200827, 145833, 147189, 145888, 203418, 238107, 101284, 148265, 14604, 90177, 271185,
    145987, 175744, 83950, 114619, 154355, 14704, 138271, 289156, 4751, 67162, 13783, 78609,
    87653, 122641, 41950, 146053, 25840, 122761, 160667, 68460, 58599, 115000, 131879, 121904,
    93486, 105895, 4338, 99949, 24291, 113800, 104507, 243249, 155648, 155715, 1859, 90054,
    145881, 11693, 284861, 32253, 211778, 54442, 110013, 13251, 240392, 128286, 2744, 84176,
    197023, 352712, 267569, 148288, 51992, 122963, 122330, 146009, 343981, 58920, 39530, 252936,
    25711, 3904, 225137, 147648, 121734, 171473, 266836, 29225, 121770, 122451, 67041, 177037,
    144410, 3049, 127671, 106516, 177070, 240999, 29317, 77671, 77715, 305921, 67398, 209828,
    34420, 14072, 102568, 67497, 185415, 210897, 77094, 162447, 67508, 176733, 66461, 53520,
    14132, 84032, 14154, 99101, 139235, 85740, 148502, 235199, 115955, 267789, 161979, 350031,
    285490, 328387, 148757, 259225, 5332, 171847, 253839, 16500, 348659, 16820, 149121, 195682,
    238679, 341502, 174317, 161180, 178550, 331860, 162054, 26217, 162074, 328292, 317570, 298090,
    332629, 134383, 204409, 275195, 45146, 309977, 302737, 143632, 280368, 230221, 134693, 326087,
    146204, 71820, 341311, 124197, 79342, 350561, 124378, 150303, 26652, 7674, 150306, 96356,
    158354, 212985, 72873, 179529, 72934, 265960, 363571, 73146, 146307, 146323, 322589, 73182,
    310260, 194260, 245771, 91335, 73340, 352746, 125663, 347608, 303553, 19922, 134512, 150985,
    145797, 143823, 146355]
private theorem eq42 : m36 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 4, 1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [75404, 63126, 37278, 9086, 9171, 40301, 48203, 27686, 82150, 257, 9335, 9314, 127112, 257559,
    27935, 63254, 50752, 40328, 145404, 40864, 83194, 39141, 91435, 91476, 136145, 99636, 64175,
    111534, 31465, 183022, 35298, 86773, 55842, 38300, 55028, 86822, 242844, 23650, 109744, 34204,
    22685, 31327, 9547, 170013, 146719, 203561, 10103, 190033, 51050, 165342, 80774, 152021,
    56046, 1304, 89311, 131365, 164482, 35387, 170129, 120314, 103983, 22854, 9532, 63875, 104526,
    101101, 34270, 89424, 76145, 40350, 165160, 215217, 65328, 65347, 229988, 266312, 13650,
    144757, 50241, 33660, 89534, 120599, 10259, 76618, 1163, 81046, 112066, 102535, 85891, 63804,
    64527, 236606, 326491, 176381, 65157, 161064, 256241, 25162, 24406, 144351, 252308, 29002,
    28528, 152920, 232997, 186036, 148278, 14621, 78364, 58891, 67860, 83922, 119240, 313060,
    66169, 153282, 131227, 297678, 13995, 94067, 154422, 48988, 279991, 148713, 107239, 208099,
    149110, 16955, 342386, 149388, 284228, 59725, 45116, 103684, 90794, 45413, 346948, 72009,
    18053, 18065, 168301, 7631, 146556, 158374, 234101, 60941, 345252, 292226, 292253, 53717,
    53731, 46994, 36889, 134549, 352350, 73624, 145348]
private theorem eq43 : m42 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 8, 3) (1, 0, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 20 30 m43 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [22287, 27429, 37278, 9086, 9171, 40301, 27686, 119823, 257559, 119926, 9314, 63254, 40328,
    91435, 91476, 214856, 99636, 120588, 1264, 9857, 146719, 120323, 188657, 86773, 219671,
    175575, 120351, 12234, 10103, 1087, 832, 164482, 120393, 119843, 111534, 170013, 129451,
    134155, 247053, 63828, 224204, 131365, 89094, 120314, 103983, 281763, 338648, 120423, 89424,
    326491, 170206, 170129, 165160, 270159, 215217, 85590, 165240, 64889, 78093, 121350, 2814,
    339088, 148278, 13650, 39579, 156359, 14927, 154405, 67555, 38338, 33660, 104526, 10259,
    81046, 56160, 112066, 64527, 219569, 159046, 321794, 1758, 65130, 156049, 176381, 65157,
    120917, 120796, 252308, 29002, 177202, 130477, 188967, 293626, 176580, 154314, 251682, 195451,
    159239, 203255, 78364, 119240, 122383, 136286, 66169, 216193, 253323, 129536, 153282, 131227,
    118929, 89043, 93325, 156670, 154422, 84415, 14087, 39114, 77075, 284641, 186120, 5026,
    363862, 222762, 148713, 107239, 341922, 335261, 87895, 198722, 334616, 16955, 295443, 157263,
    284228, 149600, 45176, 103690, 220653, 345140, 124074, 189559, 341352, 128923, 96380, 46336,
    60941, 179566, 361970, 292253, 168941, 324635, 134549, 134570]
private theorem eq44 : m42 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 8, 1) (1, 0, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [22287, 80, 37278, 40818, 9335, 100700, 27498, 27686, 48203, 27631, 130260, 257559, 9296, 9238,
    119926, 50752, 40864, 27658, 9212, 41038, 230802, 120021, 214856, 31439, 120588, 1264, 23204,
    9504, 9547, 35298, 120057, 39141, 120323, 109744, 22685, 10103, 219671, 183022, 120314,
    119843, 38300, 9532, 1536, 203230, 247053, 832, 35320, 226349, 22854, 9845, 129451, 101079,
    131768, 1073, 1611, 224204, 188657, 89094, 326491, 183569, 104526, 27733, 109716, 63804,
    28169, 35387, 64572, 270155, 162525, 43162, 53352, 251682, 177003, 13650, 186120, 38332,
    33660, 105076, 23679, 1420, 1043, 134155, 76349, 11109, 91931, 63828, 120351, 38545, 11446,
    165160, 307458, 65617, 251054, 1758, 176381, 215402, 226283, 206418, 185233, 65330, 131829,
    143187, 90068, 23782, 262168, 102951, 110017, 132000, 132409, 176580, 4425, 155117, 2814,
    105379, 203255, 29167, 122383, 131449, 216193, 132159, 42916, 156670, 25935, 154422, 39114,
    24185, 165940, 284641, 113025, 48978, 195561, 363862, 279991, 353717, 36583, 344055, 295443,
    157263, 129784, 289444, 45176, 130608, 220653, 345140, 299840, 346948, 340732, 39899, 46371,
    19391, 53717, 152678, 133177, 73624, 33205, 299016, 277591, 324018]
private theorem eq45 : m42 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 8, 1) (1, 0, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [22376, 27471, 37278, 9082, 9157, 40818, 136145, 27498, 48203, 27686, 50752, 143017, 9238, 9296,
    27631, 127112, 40328, 40864, 27658, 39141, 9212, 161550, 9440, 229979, 1264, 91435, 23650,
    109744, 183022, 91476, 27935, 86773, 170013, 31439, 64175, 56046, 31465, 230802, 111534,
    146719, 214999, 120588, 832, 175575, 35298, 31327, 9547, 203230, 247053, 91738, 747, 22854,
    22924, 27939, 196946, 28155, 83389, 35387, 185150, 89094, 50241, 112241, 131768, 51174,
    164482, 64572, 40350, 170129, 38545, 120314, 165240, 65328, 146952, 144351, 31903, 183569,
    4567, 177003, 38332, 63875, 321726, 34270, 1043, 76349, 81046, 112066, 85891, 63828, 89424,
    118899, 165160, 249293, 1758, 247249, 51752, 271294, 332942, 144906, 143187, 56367, 29002,
    28528, 102951, 57261, 293626, 145002, 4425, 155117, 227009, 232997, 2814, 39491, 32031,
    203255, 14620, 13501, 83922, 36089, 66169, 216193, 93266, 89043, 156670, 39114, 165940, 52145,
    48988, 107450, 149110, 36583, 157263, 119026, 81765, 103167, 129784, 254304, 45116, 220653,
    6781, 45413, 345142, 270698, 183416, 346948, 18065, 288089, 268721, 198944, 345252, 239427,
    19391, 53717, 19445, 53731, 73238, 206278, 352350, 73624, 33205, 145348, 317939, 277591,
    324018]
private theorem eq46 : m42 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 8, 3) (1, 0, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [230802, 22304, 34173, 22345, 22376, 63, 102354, 80, 34181, 37278, 9082, 112, 85298, 9157,
    27498, 54564, 48203, 9391, 22627, 40818, 27686, 35298, 9296, 52933, 161550, 214856, 33830,
    85351, 103761, 27631, 83108, 129402, 27658, 9212, 246926, 143017, 50752, 9238, 143033, 119843,
    119926, 119882, 40890, 9504, 22854, 40864, 242795, 86772, 403, 31241, 163220, 296675, 40313,
    120021, 203625, 22924, 9804, 75868, 263182, 63860, 41226, 143062, 214926, 214999, 120531,
    39141, 143101, 120314, 86704, 54991, 225995, 127300, 9845, 120578, 1264, 219671, 109744,
    64572, 38332, 9547, 285117, 9743, 1536, 120165, 35387, 120193, 183022, 131587, 226155, 10190,
    321726, 1420, 1043, 23041, 131768, 91068, 89094, 120378, 131618, 103383, 129420, 41105, 34270,
    203230, 38741, 247053, 112316, 28779, 28169, 38181, 146952, 112241, 91931, 203583, 40350,
    2559, 25272, 23091, 246948, 23339, 55742, 113800, 120616, 28739, 76493, 11018, 11446, 251054,
    155223, 242013, 12217, 28204, 54086, 25239, 39279, 262168, 200827, 4425, 32378, 247596,
    128445, 175744, 27840, 38507, 56046, 89580, 63828, 38604, 63847, 309379, 23182, 86658, 29969,
    38545, 1758, 114366, 206418, 41626, 120949, 1884, 143280, 143187, 65918, 23782, 120995,
    130447, 183569, 145843, 102951, 155117, 39456, 203418, 13423, 143349, 155337, 203255, 14604,
    287327, 122967, 3850, 252936, 14704, 177003, 29205, 131448, 106594, 122761, 220381, 132207,
    165940, 24228, 24291, 76349, 56020, 11109, 219563, 165160, 221534, 156049, 147010, 155648,
    332942, 12153, 127624, 120917, 247345, 56367, 185922, 105131, 39017, 57261, 25560, 135028,
    234920, 130508, 88999, 25593, 240392, 14505, 270945, 250474, 81436, 2814, 39491, 143381,
    238107, 90177, 14620, 312683, 3712, 143235, 271185, 94203, 130081, 14687, 39530, 25731,
    216193, 318962, 24712, 42793, 12729, 13783, 78609, 93266, 320545, 30512, 13861, 32538, 29317,
    122641, 42916, 146053, 305921, 209828, 25935, 305271, 39114, 67495, 24185, 25003, 39754,
    162447, 224482, 207358, 52145, 53520, 14132, 48978, 12960, 99101, 253469, 348083, 258987,
    139136, 139235, 195561, 267789, 342833, 212054, 111378, 15940, 278052, 116315, 171847, 94590,
    36583, 345942, 16954, 162054, 162078, 157263, 355435, 268077, 254045, 256542, 32852, 103167,
    129784, 143542, 220653, 309977, 149778, 345142, 143632, 161463, 239057, 236705, 183416,
    352410, 346948, 18021, 326727, 150132, 304381, 193973, 268721, 324704, 128946, 46371, 296875,
    19391, 125417, 46856, 130741, 130780, 144071, 19578, 73238, 347608, 187698, 350315, 19936,
    339541, 73624, 33205, 277581, 54334, 143804, 299016, 277591, 143823, 324018, 73802]
private theorem eq47 : m36 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 4, 1) (1, 0, 1) c47 =
  m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [27471, 29852, 75477, 82019, 104161, 34149, 136145, 89201, 83316, 40328, 27935, 229979, 31465,
    75661, 31439, 9440, 214242, 129380, 9226, 31327, 196946, 120010, 63616, 134818, 28155, 185150,
    88723, 27939, 9915, 221778, 832, 83389, 89592, 55048, 219485, 131347, 34248, 63663, 75880,
    89394, 215149, 55633, 215156, 2316, 144351, 144240, 29039, 145813, 145833, 4567, 146009,
    121770, 158962, 240893, 159018, 120403, 51174, 85891, 1508, 31808, 99604, 10572, 81126, 3314,
    144268, 25215, 171230, 144179, 31903, 30407, 279744, 232793, 28528, 145002, 145888, 32031,
    154365, 36407, 13670, 127671, 24783, 34420, 24970, 14092, 84032, 111221, 359420, 16500, 79129,
    59735, 323645, 144044, 341311, 72934, 19445, 206278, 145478, 134512, 145348]
private theorem eq48 : m47 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, 8, 3) (1, 0, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32, 22287, 75477, 9129, 34149, 130260, 83316, 23204, 89215, 75661, 23648, 465, 485, 88723,
    9764, 131139, 119937, 313806, 120323, 10970, 22685, 34282, 9665, 154040, 31439, 1073, 214242,
    40807, 113764, 120010, 832, 89138, 89592, 112327, 131351, 63663, 75880, 240893, 127396, 89394,
    215149, 23679, 109716, 120403, 23466, 23683, 31808, 185918, 224404, 101284, 148265, 121770,
    84032, 197579, 34250, 202557, 81067, 81126, 3314, 65330, 32253, 93633, 66676, 145888, 92350,
    303757, 134268, 58324, 122330, 154365, 175807, 122383, 173566, 122451, 122502, 122588, 159302,
    34420, 114971, 121904, 111221, 16500, 139857, 26186, 26217, 160064, 289444, 45176, 130608,
    299840, 326087, 206850, 18384, 319645, 265960, 130844]
private theorem eq49 : m47 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, 8, 1) (1, 0, 1) c49 =
  m49 := by decide +kernel
private theorem sp49 : fastSparse 20 30 m49 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [221764, 32, 75412, 40281, 88381, 34149, 22287, 22521, 29842, 9129, 9317, 9098, 54818, 465, 485,
    230849, 130260, 120010, 313806, 101, 89215, 134818, 120323, 23204, 197579, 9813, 131351,
    28155, 832, 53342, 148285, 121770, 22710, 240893, 28381, 64148, 127396, 154157, 63931, 202557,
    23903, 12054, 14463, 92350, 15402, 58324, 4598, 122330, 146007, 154365, 36407, 122588, 15827,
    16146, 262001, 59735, 299840, 298265, 326087, 144044, 206850, 349655, 19445]
private theorem eq50 : m47 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, 8, 1) (1, 0, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [27471, 9098, 75477, 9129, 75412, 88381, 9317, 34149, 104161, 82029, 101, 54818, 27935, 130260,
    229979, 31465, 120057, 31439, 214242, 31327, 9434, 28159, 86896, 175575, 10970, 10505, 9226,
    27939, 196946, 134818, 23903, 83389, 185150, 89138, 55048, 9440, 9919, 23648, 215156, 23683,
    258512, 11033, 89592, 144173, 53342, 11200, 29039, 13653, 22744, 34248, 75880, 28381, 10245,
    170300, 23466, 10217, 64500, 850, 99604, 12054, 101518, 25215, 144240, 171230, 185918, 144179,
    31903, 28528, 145890, 14463, 36328, 186036, 92350, 32031, 148285, 15402, 36407, 78413, 24642,
    230125, 138712, 24783, 24970, 14092, 14117, 25958, 15811, 111221, 15827, 267948, 32820, 59735,
    304302, 323645, 298265, 144044, 209739, 341309, 225484, 144202, 19445, 323941, 145478, 134512,
    145348]
private theorem eq51 : m47 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, 8, 3) (1, 0, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [230802, 9098, 22304, 82029, 34173, 27471, 22345, 22376, 75477, 9149, 34149, 29852, 102354, 80,
    9082, 34181, 54564, 85298, 9157, 101, 27498, 48203, 104161, 9226, 9296, 143017, 85351, 31327,
    35298, 27658, 80230, 143033, 136145, 161550, 40328, 9238, 27935, 83316, 22787, 27686, 75919,
    55048, 9440, 27631, 27939, 203216, 206936, 86772, 229979, 31241, 203561, 41226, 9212, 34282,
    75868, 143101, 175575, 225995, 214926, 31439, 34248, 10245, 31465, 129380, 403, 242990,
    214999, 221778, 1043, 35387, 120193, 185150, 183022, 242795, 23091, 9399, 196946, 63616,
    134818, 51174, 85891, 219671, 118899, 109744, 38332, 31141, 31274, 28159, 28739, 91931, 31604,
    28779, 9547, 127300, 285117, 131587, 31808, 120378, 38545, 120314, 146952, 22854, 54991,
    75880, 27840, 170300, 131768, 231691, 10217, 100868, 56046, 38604, 10889, 10572, 131618,
    11589, 144175, 34270, 159018, 23041, 38507, 1508, 99604, 40350, 271270, 12054, 1758, 3314,
    93604, 91943, 120646, 247345, 101531, 143187, 144240, 11187, 25272, 183569, 28528, 145813,
    265384, 58599, 246926, 321726, 113800, 76349, 84079, 63828, 10093, 23168, 29969, 89592, 11446,
    238286, 114366, 2316, 152891, 31545, 12217, 144150, 170635, 54086, 41626, 1874, 144351, 65918,
    267531, 144179, 31903, 130447, 200827, 29039, 279744, 232793, 152007, 145833, 145843, 211778,
    4425, 186036, 13409, 14620, 4567, 175744, 177003, 131448, 134313, 13670, 127671, 123066,
    42902, 106594, 42916, 92468, 14040, 34416, 14092, 25003, 165940, 224482, 53520, 24228, 1420,
    1163, 173187, 56020, 11109, 63847, 165160, 272820, 206418, 332942, 11539, 28002, 288957,
    28204, 24395, 131904, 120949, 76913, 25215, 171230, 56367, 262155, 29002, 185922, 102951,
    114466, 155117, 145890, 14505, 203418, 39491, 66878, 110120, 122963, 14687, 252936, 42559,
    43543, 36089, 36407, 2973, 181801, 24642, 66167, 289156, 67041, 89808, 138712, 106459, 24712,
    12729, 67174, 93266, 32538, 29317, 146053, 105780, 29396, 24970, 305271, 39754, 14117, 210897,
    25958, 52145, 48988, 99101, 111221, 342833, 279991, 257281, 148964, 263812, 154674, 94590,
    36583, 332402, 341730, 79129, 323473, 227942, 247869, 32852, 223923, 299676, 44895, 254304,
    352569, 140240, 304302, 220653, 323645, 270698, 230221, 298228, 236705, 153383, 144044,
    231520, 133875, 341309, 352410, 18021, 337607, 302126, 18176, 304381, 254573, 7631, 193973,
    268721, 7838, 254723, 206262, 201895, 249980, 19391, 144202, 19445, 53731, 130770, 206278,
    50059, 145478, 134512, 141683, 33205, 145348]
private theorem eq52 : m36 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 4, 3) (1, 0, 1) c52 =
  m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [75404, 37195, 22394, 127019, 63126, 129867, 91435, 63265, 111534, 232516, 225901, 185, 22682,
    129403, 91476, 86275, 50241, 40301, 88723, 63875, 82226, 170584, 33850, 104556, 64378, 89311,
    64063, 23983, 28480, 232999, 33613, 89394, 171006, 120433, 86704, 161064, 135081, 11200,
    30407, 92317, 67708, 122330, 67862, 138825, 105895, 26236, 7057, 249938, 204910, 345252]
private theorem eq53 : m52 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, 8, 7) (1, 0, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [63, 52933, 37278, 89201, 63216, 33830, 111534, 91435, 91738, 37579, 120165, 129402, 88723,
    119882, 40890, 22627, 22924, 219485, 263182, 120423, 81067, 112316, 161064, 2545, 352712,
    103383, 112241, 89394, 171006, 38741, 86704, 23782, 30407, 67708, 115140, 51992, 122330,
    177037, 209828, 39114, 198399, 70238, 16500, 26236, 326727, 72934, 345252, 73340, 347608,
    54334, 143804, 277591, 143823]
private theorem eq54 : m52 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, 8, 5) (1, 0, 1) c54 =
  m54 := by decide +kernel
private theorem sp54 : fastSparse 20 30 m54 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [9129, 22394, 75412, 52933, 37278, 63, 54818, 214856, 112, 33830, 185, 28169, 10505, 22682,
    242013, 263182, 10096, 129402, 197616, 9919, 23598, 23948, 76493, 2545, 53342, 11200, 148285,
    13653, 22627, 103383, 22924, 1536, 28381, 112241, 63931, 850, 10970, 86704, 12284, 185918,
    23782, 32273, 25593, 143381, 106144, 128445, 216193, 230125, 177037, 78561, 238258, 24185,
    15827, 111378, 26236, 212514, 326727, 268610, 245816, 347608, 187867, 143823]
private theorem eq55 : m52 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, 8, 5) (1, 0, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [37195, 75412, 22394, 63, 54818, 63265, 111534, 185, 10505, 22682, 263182, 10096, 63875, 40301,
    214888, 197616, 9915, 34302, 82226, 88723, 104556, 12284, 2545, 103383, 22924, 33850, 33609,
    23598, 120433, 51121, 850, 221534, 23782, 11200, 34963, 106144, 122330, 67862, 13653, 34406,
    101389, 238258, 138825, 39114, 4816, 198399, 26236, 45075, 360568, 299851, 7057, 268610,
    361569, 204910, 345252, 245816, 187867]
private theorem eq56 : m52 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, 8, 7) (1, 0, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R08.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,4,3) (1,0,1) R08.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,4,1) (1,0,1) R08.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done5 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,8,3) (1,0,1) R08.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,8,1) (1,0,1) R08.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,8,1) (1,0,1) R08.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,8,3) (1,0,1) R08.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done4 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,4,1) (1,0,1) R08.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,8,7) (1,0,1) R08.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,8,5) (1,0,1) R08.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,8,5) (1,0,1) R08.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,8,7) (1,0,1) R08.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done9 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,4,3) (1,0,1) R08.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,2,1) (1,0,1) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,2,-1) (1,0,1) R08.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done17 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,8,-1) (1,0,1) R08.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq17
    sp17
private theorem done18 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,8,-3) (1,0,1) R08.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,8,-3) (1,0,1) R08.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,8,-1) (1,0,1) R08.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done16 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,4,-1) (1,0,1) R08.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,8,-5) (1,0,1) R08.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,8,-7) (1,0,1) R08.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,8,-7) (1,0,1) R08.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,8,-5) (1,0,1) R08.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done21 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,4,-3) (1,0,1) R08.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,8,-5) (1,0,1) R08.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,8,-7) (1,0,1) R08.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,8,-7) (1,0,1) R08.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,8,-5) (1,0,1) R08.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done26 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,4,-3) (1,0,1) R08.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,8,-1) (1,0,1) R08.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,8,-3) (1,0,1) R08.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,8,-3) (1,0,1) R08.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,8,-1) (1,0,1) R08.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done31 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,4,-1) (1,0,1) R08.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,2,-1) (1,0,1) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,8,7) (1,0,1) R08.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,8,5) (1,0,1) R08.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,8,5) (1,0,1) R08.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,8,7) (1,0,1) R08.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done37 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,4,3) (1,0,1) R08.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,8,3) (1,0,1) R08.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,8,1) (1,0,1) R08.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq44
    sp44
private theorem done45 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,8,1) (1,0,1) R08.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,8,3) (1,0,1) R08.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done42 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,4,1) (1,0,1) R08.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,8,3) (1,0,1) R08.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq48
    sp48
private theorem done49 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,8,1) (1,0,1) R08.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq49
    sp49
private theorem done50 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,8,1) (1,0,1) R08.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,8,3) (1,0,1) R08.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done47 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,4,1) (1,0,1) R08.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,8,7) (1,0,1) R08.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done54 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,8,5) (1,0,1) R08.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,8,5) (1,0,1) R08.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,8,7) (1,0,1) R08.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done52 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,4,3) (1,0,1) R08.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,2,1) (1,0,1) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 19 29 dirs19 dirs29 (4,0,4) (0,1,0) (1,0,1) R08.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 19 29 dirs19 dirs29 (4,0,4) (0,1,0) (1,0,1) R08.union 0 :=
  done0

end Sun273568.Quad.Geo6.R08.PosY
