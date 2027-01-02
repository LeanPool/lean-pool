/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R11Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R11.NegY
/-- Packed bitset 0 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask0 : Nat := sunMask% [
  "baaabfeaaeeffaaaaabbfbfbaaaafafaeaabfaaaebaeaefafbbffbaaaeafafaaaafffffffbbbffafaeaabb",
  "fbbbfffffffeaaabbbfbbffeffeebbfbbfaaaafa22a6fffa22f2f2f2f2g12/22f2f2a622f2ffbffb2266f7",
  "g12/e222f6222afabbg12/aafaf3f3fff2f3f222f3ffbbbbfbaaaefffaaaeaabfaeaafaaeffaaeebaaabef",
  "bfbbfbffffffeeeeefafaaefffffffeaabeeffffffbbfbfbfffffffeabeafbfbffffffffaafbeffaaaaa72",
  "aefff22bf277ff777e2a22f22a2f722aafff3af2fbbfbb732ef7g12/722e26f62a22fbfbfbfffffffeafaa",
  "f3fbb772fb22ffffffaabaaa63a76ff6e6666ff666faaff2f2a223f2b222a6a2f2fbbfbfffffff27af22ff",
  "ffff62a226ffffffbbfbfbfffffffeaaaabbf33f32f32322f32fffaaba26e67ff6223226ff322e23f2feae",
  "bbffffffa623f2ffffbb262677afaabag12/27a236g13/eaabab7f337ffffffeeffffaaaeaf22a66ffff2f",
  "f22f32f2b22fffa2f2fa2f62fe766fffbffbfaebeafaffaafffffff77777f2222ffbbfbbffffffffeaaaff",
  "3f33f3ff32f22f32feeefef6eee6ff66e6666fe666e6e7ef66e67676f66e66ef6ffffff666e676f6e66fff",
  "fffe66e66eeeeeeg13/eefeef7ff7776ff6677ff7fafaaaf2fa6ffffaaaa2ff3222f2222ff3223af2226g1",
  "2/3f2627g12/6faa26ffffffbffbbbffffffffaeaabff3373ff3222ff32faaaaff22b7fff223f2f2f3f32a",
  "22f2f223f72222f2g12/3226f7g12/e222f6a222f2fffbfbfffffffebbfaffffff3af3f222f3ffaababaff",
  "fffffa222f33f33b2f2f2af3222b2222afa622fafbffbb3f262fafafaaffffff6222ae22222abbfbbfffff",
  "fffeabaab3ffffb2f3faf6f32fffffff22f66ff2f222a2f22a2a2222f22623aafeaaf622f2fbbfbb26262g",
  "13/7af226322632bbfbfbfffffffeaaaab3f33772f32222f32feabaae62a66fffa2f662f2a66fa2aef6e66",
  "762af6ee6a2f6ffbfbf6fb62767ef6fffffff7ff226f2af26fbfbbffffffffeaaaef3f73772f32e7bf33fb",
  "aaaabbaafeffaafeabbfaaabbaaaafaaaabfaaaaafeeffefbbfbbbbaeafbfaafafffffffaabaebbeafabbf",
  "bbbfffffffeaaaafffffffeffeefafbefaabfafeaeeeffaaaafbbfbffafaaaffaaaafaaaaafaefafffffff",
  "feeeeefefeeefffffffeaafefabbaafbbfbbffffffffefaafbbfbbfbafbafaafbafeeeefe66e66fffffff6",
  "6f666eeeeeef666676666ffeeeefeffffff6776676f6e66fffffff77f77feeeeeg13/eeeeef7ff7f76ff66",
  "6fff6fafaaaf2ff6efff2affaff2af2f222fff2f2f6f666fff3fffffbfbf2f262f2f2fafffffff7f222f2f",
  "2g17/afefbff33f3ff3ff2ff32faabaeaaebeeffaaffaffffffafaafbfaaeabffffffaeaafafffffffbbfb",
  "fafaaaaffffffeaaaafaaaaaafbfbbbfffffffeaaefbbfbbfbafbaaaafbaffeeeee7ee67ffe766f7ef667e",
  "e6766fe6667ee6666fe66ffffffff6e667f6f6f76ffffff7ff7f76e6666g14/eeefffffff7ef76ffef76ff",
  "ffbbf2ff66ffb37372af226aaaaeeff6af76b622eae22f6ffffff2a26272f226fffffff6a23662ef22efbf",
  "bbffffffffeaaafbbf3b73ffb262aff2ffbbfbf62a66ff2262fe2f666fa2626ffaeaf62f66fe726f6fbbfb",
  "feaafaf773737ffffffe2262e622626g14/aeaefbffbffaffafffffffaaeaaf22a6fff2a22f22f2262aa22",
  "6faaaafffffffe6b2f2fbffbb32af27f7a222ffffff62a226a2f222g13/eaaafb3f33fb2f323fafbafaaaa",
  "aa22f6efffffff22f2b2fffffffaaaab2222a2a622f2fbbfbbb3ffbf2722a2ffffff7a22a6222aa2bbfbbf",
  "fffffffeaaaab3ffb7f2ffba22f3affffbfbabafefffaaaaeffeefabaaaafffaabbfaaaabfbbfffbbfbbaf",
  "feafbfbbbbffffffebaeaeabaaaabbfbbbfffffffffaafffffffbbfbaaabffefffffff22a67ff6f66e23f3",
  "2aaa222af2223b22222afffffffbbfbbf226g14/7b333f26222abbfbbbfffffffeaeaag13/6f32faaafef2",
  "afffffa2f2f2aff2f2a2f2ffe6f6f2a2f2fae2fffffffff2a2f2fafafafffffffeaafff2f2fafbbffbffff",
  "fffffafaffbff3fffffff2affafaeaaaa26ae6ff6fa3f66fe226eaa62f62af32e2ba2ae2af2ffffbb3e2e2",
  "7f72a62fffffff62a2e2f3a32g14/bbbbf7ff7f36fb232ffbfffeafea36f66ff6ff62f6f2623e2a6ff6a26",
  "f36226ab622f2ffbffb762667372262ffffff77337776227abffffbfffffffeaaeabg11/36ff6faaabaa22",
  "a76fffffff22f3222f2322fa2b23222322e623f2ffffff2f276f272322ffffffeaebaeg19/eabaaffffff3",
  "2f3226fff2faaabaeb2a6eff222a2a2f2a2ae22b2f2a6f3a2faa2b622f2g12/b722e2ffffffe2a2ffa222a",
  "2bbfbbbfffffffeafbab7f3f7f2ffa2e6ffff"]

/-- Packed bitset 1 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask1 : Nat := sunMask% [
  "aaaaafaaaeeffaaaaabbfbfbaaaafafaaaabfaaaabaeaafafbbffbaaaeafafaaaafffffffbbbffafaaaabb",
  "fbbbfffffffeaaabbbfbbffeffeebbfbbfaaaafa22a6fff222f2f2f2f2g12/22f2f2a622f2ffbffb2226f7",
  "g12/6222f62222f2bbfbfbffffffffaafaf3f3f7f2f3f222f3ffbbbbfbaaaeeffaaaeaaafaeaafaaeffaaa",
  "ebaaaaefbfbbfbffffffeeeeefafaaefffffffeaaaeeffffffbbfbfbfffffffeaaeafbfbffffffffaafbef",
  "faaaaa72aefff22af277ff777a2a22f22a2f722a2fff2af2fbbfbb722ef7g12/722a26722a22fbfbfbffff",
  "fffeafaaf3fb3772fb22ffffffaaaaaa22a66ff6e6666ff666faaff2f2a223f2a222a6a2f2fbbfbbffffff",
  "27af22ffffff62a226ffffffbbfbfbfffffffeaaaab3f33f32f32322f32fffaaba26a67ff6223226ff322e",
  "22f2feaabbffffffa622f2ffffbb262637afaabag12/262232g13/eaabab7f337ffffffeeffffaaaaaf22a",
  "66ffff2ff22f22f2a22fff22f2f22f22fe666fffbbfbfaaaeafaffaafffffff77777f2222ffbbfbbffffff",
  "ffeaaafb3f33f3ff32f22f32feeefef66ee6ff66e6666fe666e6e66f66e67666f66e66ef6ffffff666e676",
  "76e66ffffff666e66eeeeeeg13/eeeeef7ff7776ff6677ff7fafaaaf2fa6ffffaaaa2ff2222f2222ff2223",
  "2f2222g12/2f2627g12/6f2226ffffffbffbbbffffffffaaaabff3373ff3222ff32faaaaff22a6fff222f2",
  "f2f2f32a22f2f222f32222f2g12/2226f7g12/6222f62222f2fbfbfbfffffffeaafaffffff32f3f222f3ff",
  "aaaaaafffffff2222f33f33b2f2f2af2222b22222fa622fafbffbb2f262fafafaaffffff62222e22222abb",
  "fbbbfffffffeaaaab3ffff32f3faf2f32fffffff22f66ff2f22222f2222a2222f22223aafaaaf622f2fbbf",
  "bb222627g12/62f226222222bbfbfbfffffffeaaaab3f33732f32222f32feaaaae62a66fffa2f662f2266f",
  "a226f6e66762af26e6a2f6ffbfbf6fa62767ef6fffffff6ff22662af26fbfbbffffffffeaaaef3f33772f3",
  "2673f33fbaaaabbaaeeffaafaabafaaabaaaaafaaaabfaaaaafeeffefbbfbbbaaeafbfaafafffffffaaaae",
  "baaafabbfbbbfffffffeaaaafffffffeffeefafbafaaafafaaaeeffaaaafaafaffafaaaffaaaafaaaaafae",
  "faffffffffeeeeefefeeefffffffeaafafaaaaafbbfbbffffffffefaafbbfbbfbafbafaafbafeeeefe66e6",
  "6fffffff66f666eeeeeef666676666ffeeeefeffffff6666676f6666ffffff777f77feeeeeg13/eeeeef7f",
  "f7f76ff666ff76fafaaaf2ff66fff22ff2ff22f2f222fff2f2f6f666fff3fffffbfbf2f262f2f2f2ffffff",
  "f6f222f2f2g17/afafbff33f3ff3ff2ff32faaaaaaaaaeeffaaffaffffffafaafbfaaaabffffffaeaafaff",
  "ffffbbbfbfafaaaaffffffeaaaafaaaaaafbfbbbfffffffeaaafbbfbbfbafbaaaafbafeeeeee6ee66ffe66",
  "6f6ef6676e6666fe66676e6666fe66ffffffff6e666f6f6f66ffffff7ff7f76e6666g14/eeefffffff7ef7",
  "6ffef76fbffbbf2ff66ffb33372af226aaaaaeff22f72a2226ae22f6ffffff2a26272f222fffffff6a2226",
  "2af226fbfbbffffffffeaaafbbf3373ff3262aff2ffbbfbf62a66ff2262f62f626fa2626ffaeaf62f62fe6",
  "26f6fbbfbfeaafaf773737ffffff622626622626g14/aeaefbffbffaffafffffffaaaaaf22a66ff2a22f22",
  "f2222aa222faaaabffffffa6a2f2fbffbb22af27f7a222ffffff62a22622f222g13/eaaafb3f33f32f323f",
  "afbafaaaaaa22f6efffffff22f2a2fffffffaaaab2222a2a622f2fbbfbb33ffbf2722a2ffffff6222a6222",
  "2a2bbfbbffffffffeaaaab3ffb7f2ffa222f3afffbbbbabaeeffbaaaaeffeefabaaaafbfaabafaaaabfbbf",
  "ffbbfbbabaeafbfbbbbffffffebaaaeabaaaabbfbbbfffffffffaafffffffbbfbaaabffafffffff22a66ff",
  "6f66e22f22a2a222af2222b22222afffffffbbfbbf226g14/73333f22222abbfbbbfffffffeaaaag13/2f3",
  "2faaafaf2afffffa2f2f2aff2f2a2f2ffe6f6f2a2f2fae2fffffffff2a2f2fafafafffffffeaafff2f2f2f",
  "bbffbfffffffffafaffbff3fffffff2aff2faeaaaa26ae6ff6fa2f26fa222e2a22f62af3262a22a62af2ff",
  "ffbb262e27f72a22fffffff62a262f2a22g14/bbbbf7ff7736fb232ffbffbeafea36f66ff6ff62f6f2623e",
  "226ff6226f362262b622f2ffbffb362667372262ffffff773377362262bffffbfffffffeaaeabg11/36ff6",
  "faaabaa22a76fffffff22f3222f2322f22323222322a623f2ffffff2f272f272322ffffffeaabaeg19/eab",
  "aaffffff32f3222fff2faaaaaaa2a6eff222a2a2f2a2aa22a2f222f3a2f2a2a622f2g12/a722a2ffffffe2",
  "22ffa222a2bbfbbbfffffffeaaaab3f3f7b2ffa2e6ffff"]

/-- Packed bitset 2 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask2 : Nat := sunMask% [
  "bffabffffeeffffabffffbg20/eg11/affeefbffag23/bbg10/eaffffbbfffffeebffbffeeaaffeaaefffa",
  "aafffag17/bfbg10/bfffeaeg28/bg13/afffffbg11/bffbfbbffbbbg10/bfbg14/bfbg21/bfbbg39/bfbf",
  "fffffffbffbffffeeeffffeg12/77ffee66ffffffff7ffffffff7ffffffffeeg40/effeg18/bfbeae73af6",
  "ffeeeff7ffe66g13/3bf37feeefefbbfbg31/bbg11/eafaabfff3f3fff3ff6ffafffffff66f67ffeaabb6f",
  "ff326eeff6g12/e667f6ffffbba62677fffabg32/eaabbb7f337g12/eeefeg14/effefefeg17/effffffff",
  "feeffefffffeg32/eeg27/6eee6ffeffff7fff777f6ffeg24/e76ee77f6f67g31/eefeeffff777fff7677f",
  "f7fafaeaf2faeffffffff6fff2feffeeeffffffffb73g15/a627g28/bbffffffffeeeffff7f73ff7222ff7",
  "2fbfffff33f7fffbfbfbf3f3f37f77f7ffffff3f77f3g12/b377f7g27/bg11/bfbffffff3ff3f337f7ffbf",
  "babaffffffffaabf7ff33bg14/b3bfef66feffffbbbf263g39/abbabfffffbffffafff3ffffffffa2f66ff",
  "afefff3f22e6ef66effffffbfffbff6f6fefbffbg32/bfbg11/aaef3f33f7ff3feb6f32fffffff66e66fff",
  "fffffbfbbfefeeeeffffff73ffffe6e6feffffbfffb737ffefeg32/eabaef3f7b7fffbae7ff33fbfffabbb",
  "fffffafffffffaeag13/bffbbfefffeffffbbbffeafbffag33/efefeg10/eefffbefafffafeaeeeg13/efe",
  "eeg13/eeg10/eeeeefffeeeg19/bbfbbg22/bafaefbffeeeefe66ef6fffffff76ff6ffeeeeeg12/eeeefef",
  "ffffff776677f6e67g31/eeeeeg12/6fff6fffeeff6ff6ffffeefffff7ff6f677fffffff7f7f7fff7fffff",
  "ffffef6f7f7f6g35/effffff77f7ff7ff6fff7fffffffaefeeg31/eeeefffffffffbffbg28/bbbg13/bfbb",
  "fbffbaaaefbafffffff7fef7ffefffffeff67ee6f66g10/77fe6fffffffffee6f7f7f6f77g34/eg25/2ff6",
  "6fffbfff7bfb37g12/7bf3ffee66f6ffffffaa26273f337g22/bbffffffffeeaafbbf3b73fff262eff2fff",
  "ffff7aa6fffafebffaf66ffe66efffffff7ff77fff77fffffffffaafaf7f373g33/eeeffbffbfffffbffff",
  "fffffeaaf26a6fffaaabfeffe766ef666g12/eff7f7ffffffbfaf27ffa22g32/efbefffffffbff32ffefba",
  "faffaaa3ff7ffffffff7ff7bbg12/3ffbfbeffffeg36/bfffbg10/aaabfffbfffffba2ff3afffffffabaff",
  "fffeabbeffeefeffeeeg19/bbfbbaffeafbfbbbg20/bfbbbfffffffffaafffffffbffbbaafffefffffffaf",
  "ef7ffffeffefff2ffff77fffffffff7f7fffffffffbfbfff37g26/bffbbfffffffffeeeg16/32ffeafefea",
  "fffffaafbfeaff2fefff6ffffffffbbf3fff6g17/ag22/bffbfffffffffefag13/eeffafafffbfaffeffff",
  "febf6ffea2g12/7ffbb3effef6ffffffbffea7fffaeg34/bfbffffff3fffa33ffbffffffff77f77fffffff",
  "f7f7777fff7g14/7f7f7fffffffff7f7f7f777g48/77ff7fffffff2ba7efffffff63f7f2g14/3fb7e777f6",
  "ffffffaf27ef3727b7g32/afaaffffff3fffa26fffaffeefaeffe7fffeeffff2ffafff67f6fffffff3fbf3",
  "f667f6g13/7f3e7g31/eefbaf7fff7ffffeff6ffff"]

/-- Packed bitset 3 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask3 : Nat := sunMask% [
  "bffebg10/abg25/eg11/effeeffffag35/eaffffbbfffffeebffbfffebfffffbffffebg24/bg15/eg43/eg",
  "17/bffffbffffbbg29/bg24/bg53/bg31/7ffffffff7ffffffff7g76/aeffff7ffefeg21/7ff7ffefffefb",
  "ffbg31/bbg11/effaaffffffbffffff6ffag14/eafbfffffff6efff6g12/e6f7f6ffffbfe6e777g37/eeg7",
  "5/eeffefffffeg32/eg32/7ffeg10/7ffffeg26/7fe77fff67g34/eeffff777fff777fff7fafbfafffbg19",
  "/eeffffffffbf3g15/afag29/bbffffffffefefffffffbfffae2fff2ffffffffbf7fffbfffbg36/bb77f7g",
  "39/bfbffffff3ff3f33ff7fffffffeg33/3bffff7ffffffbbff67bg39/ebbag11/afff3fffffffffbfffff",
  "ffeg27/efffffbffbg32/bg13/aaffffbbg10/bbg25/effffeg12/effffeg11/7g47/7fffffe7fffffbfff",
  "abfbfffffag33/effffbbg58/eefffbefafffeffbg16/efffeg25/eeeeeffffeeg19/bbg26/effeffffeef",
  "ffeffff7g14/effeeg12/eefffeg16/7g32/effeeg12/6fff6g163/eeg11/bg49/bffbffffaaefbeg130/7",
  "7g25/7bf3ffeeg10/aaf6677ff37g23/bg10/aafbff3bf3fff3faeff2g10/7fffffefffffffffeg29/eeff",
  "ffff77g33/eeg23/eag10/bbffffffffeffe6g12/eff7f7ffffffbfbf27fff22g55/efffeffff7g26/3ffb",
  "ffeg41/bg14/befbg11/2ff3fffffffffbbg15/efffeeg19/bffbbaffeafbffbbg20/bfffbg10/afffffff",
  "bffbbaafffeg16/eg12/7fffffffff7f7g47/bfffffffffeeeg17/affebfefffffffffefbfffffffefffeg",
  "69/efag13/efffbfafffbg10/ebg23/bbeg11/bfffbffffeeg43/3fffaf3g14/77g13/7fff7g14/7fff7ff",
  "fffffff7f7g54/77g42/3fbff7f7f7ffffffbf37ff37f7b7g42/7fffe67fffefffffbffff7g19/6fffffff",
  "bfbfbf6f7f6g13/7f7e7g31/eeffaf7ffffffffeff6ffff"]

/-- Packed bitset 4 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask4 : Nat := sunMask% [
  "fbffbfeafeeffefabeg24/eeg10/aafeafeffaag13/affffebffbfffffffffefeaffffbbffeffeebffbfff",
  "efffe6ef6fffeg22/77f7g14/6676f7g18/eefffeg15/efefffffffef7f666f7fffbbfffbbbffffbbbfbg1",
  "9/bbbg23/bg21/bfbfbg24/bffbffffbfbfffbg19/77ffffffff7ffffffff7ffbfbbff3g25/bffffffbfff",
  "fffffbffbffffbffffb3ffffffffbbfaaefaf6ffeeeeeg19/3fb3be6eff6fbffbg31/bbfbfffffffffeaba",
  "affffff36fb6faefbaffffffffee77ffeabbaffffffefeff6g13/6e7f6ffffbfa6a777bffbbg13/b7fb37g",
  "13/eeffeg12/eeffffeaffaffbfffffffbg20/bfffbff7f7fffbffffaeffafaffbag19/bffbfffffffffef",
  "bag10/3ff37f3ffffffff7efe7ffeffeeffffff7e7ffeg13/67ff6ffffff7e7ee77g18/efffeg16/eeffff",
  "ff7fff7777ff7fefffafefeg17/efeeg28/2g29/bbffffffffefaeffffbf7fff2e6fff2fffffffbfbffffe",
  "affag36/bfaeg20/aefbfefffbg10/bbfaffffffbefbfeeeffffeffffeg18/7f7g10/777ffe66fffffffff",
  "7f67efefffeg13/6effeeg13/eefeefffffffff7fefef7g243/affabbaffeffeffeeg25/efffefbffbbbbg",
  "23/bfbg27/effeefffbffeaffffeafeeg13/efffefffffffbbffbg13/eeeeefeffeeg13/bbfbffbbfbffff",
  "fffffefafffffffffeffaffefbafeefffe7fef6g14/eeffeffffff77f7ffeeeffeg15/e6g18/eg13/effee",
  "ffffff7eff666fff6g121/efffeeaeffeg13/efeg15/eeeg11/bfffaffaeg13/affbeg22/bffbefffeaefb",
  "effeefee7fff7ffeffefffffffee6f66g10/7ffe6fffffffff7e6f7fffff77g12/6eff6g17/eg11/7g13/a",
  "ff6efffffbg20/bf3ffeef7ffffffffaaf667aff26g13/aff33ffbfbbffffffffefaafbff3ffbfff27beff",
  "2fffffff6ee6ffffeefffffffffe6ff7g24/eeefff7ff777g32/eefffffffffeg10/eafeaffabfffffbaaf",
  "fffffffeffe6g12/eff7f7fbffbf32bf27f7f22g13/e2f726g18/bff3g14/efffff3ff7g26/3ff3ffeg35/",
  "2fffffbg14/affbg11/2ff3ffffffffabffffffeeffffffffefefeeffffffbfbbbffffffffbffbbaffeafb",
  "fffbg20/bfbfbg10/efffffffbbfbaeafffefffffffffe6fffffeeeg10/7g11/7fffffffffbfffffa6g24/",
  "2fffffbfffffffffeeaag15/7afffbfff2afffffaefafffffffefffefffffff3b3f7fff7fffffffff2a7f2",
  "fafffag13/2fffag15/efag17/bfefffbeaefeeffefabfffffff6effeeg10/bbeefff6ffffffbfffbff7fe",
  "eg34/bbbffffff37ffaf2ffbfffffffbfff77ffffffbg10/7fffffffbff37ffff7f7fffffffff777fff777",
  "g15/7g17/bfbg12/bffffffbffba3ba7g14/7f6ff6fffffff33bbff777ffffffff3f37ff37f3b7g42/3fff",
  "b67g13/e7effaabaaffffffff6ff6fffffffbfbfbf667f6g13/7f7e7g13/bffbg14/eaffafffffff2ffeff",
  "6ffff"]

/-- Packed bitset 5 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask5 : Nat := sunMask% [
  "g15/afeg40/efeffaeg19/bffbg33/efffefffffffeg95/efffeeefffffbffffbbg29/bfbg23/bg53/bg10",
  "8/bg14/bffaefffffffefeeeg19/bfbbbfeeffefbffbg31/bbfbg21/effeffefbbg14/efffeg26/effffff",
  "fffefefffffffbg49/eefffffaffaffbfffffffbg33/bffffefffefaffbag19/bffbg23/bfffffbg49/eg7",
  "2/efffag53/eg29/bbg24/eg11/bffffffefffag69/bg20/bffbfeg11/eg37/eeg11/efefffffeg50/eg24",
  "5/affafbbfffffeffeeg25/effffffffbbg66/eafffffbg28/bbg16/efefefefffeg19/bbfbg21/effeffe",
  "fbg66/eg44/effeeeg131/bg36/eg16/affaeg43/befffefffbfffeeg10/effeg26/eeg81/bg30/bfffffe",
  "g10/efffefaffeeg20/bffbg13/bfffffbfffaffeg60/eg52/eg10/ebfeaffbfffffffaag32/bffbfffffe",
  "ffffabg37/bffbg20/bg29/bg47/bg17/bg11/effbg137/eeg39/eg31/bg29/bfffffffbbg28/bbg16/eff",
  "feg61/efffffbffffffffag47/eg44/bfffffeffbfffffffbg120/bbg29/bfbg20/bg47/bffffeg19/affe",
  "ag46/eg44/affefffffff"]

/-- Packed bitset 6 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask6 : Nat := sunMask% [
  "ffffbffffffffefafeg24/eeg10/eeffeffffag20/bffbg17/bbffeffeebffbfffefffefffffffeg41/eg5",
  "3/efffefffffffbbffffbbffffffbfbg20/bg24/bg53/bg10/bg20/7ffffffff7ffffffff7ffbfbbff7g32",
  "/bg16/bffffb3ffffffffbffaeffff7ffefefeg25/efffefbffbg31/bbg22/b6ffefaeffag14/eg10/efef",
  "f6g13/6e7f6ffffbfe6e777g61/affaffbg28/bfffbffffffffbffffeeffeffffbag19/bffbg23/bffbffb",
  "g15/efffeffffffff7ffeg26/7fe7g53/7ffff7fefffag24/eg28/ag29/bbg16/bfffffae6fff3g18/bg36",
  "/bg32/bg20/bffbg13/eg33/7ffff6g11/67efffffeg48/efff7g243/affabfbfffffefffeg29/effffbbb",
  "g54/effeefffbffeafffffbg16/eg29/eeefefeffeeg19/bbfbg21/effeffeffefeefffeffff7g14/eeffe",
  "ffffff77f7ffeeeffeg16/6g49/6fff6g145/efeg15/eeg12/bg48/bffbeffffaefbeffeeffeffff7ffeg1",
  "0/ee6f76g10/7fff6g10/e6f7fffff77g63/7g27/bf3ffeeg10/aaf767eff26g20/bfbbg13/bff3ffbfff3",
  "fbfff2g10/7fffffefffffffffe6ff7g25/eeffffff777g43/eg11/bfeafffbffffffbfffffffffefff6g1",
  "2/eff7f7fbffbfbabf27fff23g37/bff3g14/effffffff7g26/3ff3ffeg41/bg17/bg11/2ff3fffffffffb",
  "g16/effffeffffffbfbbbffffffffbffbbafffafbfffbg20/bfbfbg18/bbfbbfag20/eg34/bfffffbg31/b",
  "g29/afffbffffbg16/eg19/7fffffffffbbffffag59/efffbffffffffefeffffffff6g15/bbeeg10/bfffb",
  "ff7feeg43/37ffef3ffbg11/7g18/7g10/7g18/7ffff777g61/bb7g28/3fbg13/bf37ff37f7b7g42/7ffff",
  "67g14/7fffefffeffffffff6ff6fffffffbfbfbf667f6g13/7f7e7g43/3ffeff6ffff"]

/-- Packed bitset 7 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask7 : Nat := sunMask% [
  "g15/afeg36/efffefeffaeg13/effffebffbg45/eg23/7f7g15/7f7g20/eg32/7fefffffffbbg34/bbg24/",
  "bg21/bfbfbg27/bg40/7g11/bffbff7g25/bg23/bffffb3ffffffffbbfaefffffffefeeeg19/bfbbbfeeff",
  "efbffbg31/bbfbg21/effefeefbag14/efffeffffffeffffeg13/6effeffffbfefe77g22/bbg38/affag10",
  "/bg33/bffffeeffefaffbag19/bffbg23/bfffffbg15/effeefffffffefffeg13/67ffeffffffff7g26/eg",
  "34/7fffffbg24/eg28/eg29/bbg16/bfffff3feg18/efffag60/effffefffbg20/bffbfefefffffffffeg3",
  "1/777fff77g11/67efffffeg18/eg27/7fefff7g243/affabfffffffeffeeg25/efffefbffbg28/bg35/bf",
  "feag34/bbg16/eeefefeffeeg44/effeffeffeffefffeg31/7f7fffeeffeg16/6g18/eg34/6g121/efffeg",
  "19/eg18/eg16/affaeg40/bffbeffffeefbeffeefeefffffffeffeffffffffefffeg10/7fffeg19/7g17/6",
  "g74/bf3g17/77ffff37g20/bfbg14/bff7ffbfff3fffff3g26/eg29/eefffffff7g44/eg10/eafeag10/bf",
  "ffffffffeg23/bfffffeff6ff7f23g13/efff2g19/bff3g14/eg35/bff3g38/efffffbg17/bg14/3g26/ef",
  "fffeg19/bffbbefffefbfffbg20/bfbfbg18/bbfbafeg20/eeg65/afffffbg29/ag25/eg11/bb7g15/ee7f",
  "efafffeg13/efffeg37/eg12/efaffffffffeg16/bfeg17/7g46/b7ffffeffbg123/bffbag23/efffffff3",
  "7bbg19/b7ffbg175/"]

/-- Packed bitset 8 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask8 : Nat := sunMask% [
  "55f911f2fa2240ff16c8fa8c40ff1151f91140f84860ff00ccfcffceffcc55fb5ff9f889ffffff53f95f51",
  "fd1548f80f41fc30d9ffb94ffa8044f800d55b9ff1fb9ff05fffc47ecff4ff8fd15b9fc05aafc8fbcfc8fb",
  "8fcafa8fffffffd05a8fffffffc27acfd35f9fc85a8fc0da9fd9dfbfcf5acfc4fabffffffff3fb33404f30",
  "f0ea2040ff0fffffffcf4c0840cbf8eaeaafcac8897bd9ff506902g12/51fd11f84f01404818dfdfb9fffe",
  "f04fff60555931ffedc5404f11d37b3140ff01515911444f09c2cb05ffffffcfc889f3fb77d14805ffffff",
  "5f5951d9fd99c8fc894048f1dbdfb96f6aaff4ff015f5931f0eb20f44f32ffffff51ff35ffd9bdf45d6d40",
  "cbf0c8e9efcac9aaffffff50492g13/515d31595f31444930d9dfb95f4ba2fcf920577dfff0ef0a546fd7c",
  "0eaf2c0ff1a51791344680fffffffd9f99fceeece51f91750e8f2ffffff4268f3517d13486802cae9badbf",
  "fbbffffff54f8cfdf5911fff919ffffffcf6a04efff62ffffffff4808efeb00ffe88fcfc8c8ffdd55df58f",
  "0ffffffdf5f51dfff19cf4800cf48f1dfdff9cfcefcffff33777fbff0ef08404f1a406a0044ff885159114",
  "0f88cefcf88eafaafeacfc955df57504800ffffff436845715d1f49c8004048f0dfdffd4f4a9044fa00575",
  "d75fceccccfdfdf646e4454ff4c557d55ffffff66ef6eceeccfceccccffffff564cf5ffffff464c45755d7",
  "54e4c44454c5cdddffd4fffc444fd44555951f1f911f1ff51517b1151ff1151591151591dd9db99d9f9bff",
  "bfbbb53d917f15911ffffff535955517d155b59d1715d11ffffff5f5fd557f911g12/544f18f06a0e50ff1",
  "8f15999d24808d2cb09d8f88fdbc888ffffff50485fffffff526f4f555d5d58488870491afbffbb5f4f8f5",
  "4f818555915f1e8044f4f14406ef451ff1fd9d9fdccccec42cb04d9f99ffeeaae51f915515915ffffff466",
  "c45ffffff4ff80462fa36d9dffdcfca8c44f804f7fb33f1e820ff4f9ff17a00f1ff00f55dd5f1480ff1ff0",
  "0f9e88ffbc8a8f1d91ff1480ffffffff3fc41f15d11f9c8f0f54cfffbffbbff4a80f5f808555911f1f9154",
  "0ff10406a4f51ff0053791140c808ffdb19cceccfcaca88f3d935d8c888ffffff4ff841f55d55f8588040c",
  "854dfdfb94fcec44ff950g12/59df31ffffff51ff3151fd31d9ffbb53fb31d9f9ffdbd9bbffffff71dd31f",
  "fffff53dd7151fd3159d93173fb33d9dfb95ffbb155fdf5fffbbbf8fa88eaefbecaff88cbff88fbfbbbeae",
  "aeac8cb88c8ea8fffffffd9db9dd8da98ffffffcacec9d9df9be8cff8c9da98ffffffcfca88ecfaf8g122/",
  "7f33f8ec00ffffffc8ee00ccff44ff7f37f8ef88eaff62cceccfcafcf8fbffbfd86c00ffffffdf7f51dd7f",
  "13ffffffc8fc50ddfffdcffe8feefe22g120/ddf95ff8e80fc84f5f797b1f4fffff59591f4a480f6aeb2ff",
  "fffffcad8ff59d91f5c480fffffff6e6bff5d5d1f48482f68489fd9dfbf4f7affffffffdddddff8e889eae",
  "fbfcceecdcaff89d9d99bc8c889dbdb9bd9ff9fffffffd9d99dd8f88dffffffcadaf9d9ddf9c8c8a9ccccd",
  "dd9dfbfcfea9fcfff89f77b33f2ea32726f32726a22f2ff2273fbb37a6a3b72eb22ffeeefffeaaa73fbf77",
  "26a22ffffff727a73f77f7f7aea2a726b32ffffffffeaa276fa225f7f19ffe91a4fff185f7b19dfff197ff",
  "91b4f6d4c4feb08cfefffcfe9885ff91f5f690cffffff4f694f5f7d194f69084f691ffffffd4f6b88fff94",
  "8d5f991ffe88071ff9140fa8040ff8055db9140c8ff40cbfffaeaafcac8fa51d9d5f0c884ffffff53c8c15",
  "1ff914fc8b050c890d9ffff4fcaf066faa2d57959f8e848404ff8466e4c51fff951ff5948484cf0fb48f8e",
  "8cfeaeeef59d95dd8c8c8ffffff535959515ff94f58f8ffffffffdffb4f4ac844f9c8557f11f2ef00406f1",
  "0ffffff42ff00dbff99c8ef8840ef00d9ff9fcaef8873ff375f6f20ffffff537f51ffffff6a6f22c06f56f",
  "fffff4f6f80ffffffdff913ffe88fffffff517b114fff08f9d99941c808c8eba8g12/51d91fd9c88ffffff",
  "ff24841535d15c8cf88404a10f9dfb94f5a90ffffff5df911f1f91151ff1151fb1151ff1159ff5151f9995",
  "7ff55ddffdfdbf999ffffffd1f991ffffff53ff5151fd1ff9f91951f993fbffbbffffff55f911g12/515f1",
  "1df7bf351ff13ffffff595919ffffffddf9dffbd999ffffff555d5dffffffd35b51515d115f5911515911d",
  "9dfb95ffbb155f911555b11f0ea11fffffff07a10ffffff515b51f0ca1862eb72c8ea9fcacaf851fb1770e",
  "a10ffffff426a51515f51ffffff404f10d9dfb94f4a9066fa32"]

/-- Packed bitset 9 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask9 : Nat := sunMask% [
  "55f911f2fa2240ff10c8fa8840ff0051f91140f80840fb00ccfcffceffcc51f91fd8f888ffffff53f95f51",
  "fd1148f80f40f810d9ffb94ffa8044f800d55b9ff1fb9fc05fffc47ecff0ff8fd15b9fc05a8fc0db8fc8fa",
  "8fcada8fffffffd05a8fffffffc25acfd15f9fc85a8fc05a9fd9dfbfcf5a8fc4fa8ffffffff3fb33404f10",
  "f06a0040ff0fffffff4f480840cbf0eaeaafcac88851d9ff504800g12/51fd11f84f00404810dfdfb9fffa",
  "f04fff00555911ffec45404f11517b1140ff01515911404f0940cb01ffffffcfc88973fb37504801ffffff",
  "5f5951d9dd99c8f8894048f1d9dfb96f6aaff4ff015f5931f0e920f04f30ffffff51ff31dfd9b9f44d6c40",
  "cbf0c8e9afcac9a8ffffff50492g13/515d31595f31404930d9dfb94f4ba0f4f920557df7f0ef02446f564",
  "06af240ff0251791340680fffffffd9f99fceecce51f9175068f2ffffff4268f3517d13486802c8e89ad9f",
  "fbbffffff44f80fdf5911fff911ffffffcf6a00efff22ffffffff4808cfcb00ffe88fcfc888dfdd55df48f",
  "0ffffffdf5f51dffd11cf4800cf48f0dfdfb9cfcefcfffb33777b3ff0ef00404f10406a0040ff005159114",
  "0f808cfcb88eaeaafcacf8855dd55504800ffffff424841515d1f4848004048f0dddffd4f4a8044f800555",
  "d55fceccccfcfdf446e4444ff44555d55ffffff66ef66cceccfceccccffffff544cf4ffffff464c45555d5",
  "54c4c44444c54dddffd4ffec444fc44555911f1f91151ff11517b1151ff11515911515919d9db99d9f99ff",
  "bfbbb51d915f15911ffffff535951515d11595911515911ffffff5f5fd555f911g12/504f18f06a0850ff0",
  "8f1591950480850cb08d8e88fdac888ffffff50480fffffff524f4f555d5d584808504818fbffbb5f4f8f5",
  "4f808555915f0e8044f4f14406af451ff1fd9d9fdcccccc40cb04d9f99feaeaae51d915515915ffffff464",
  "c45ffffff4ff80462fa36d9dfbdcfca8c44f804f77b33f1e800ff4f1ff16a00f1ff00f55d55f1480ff1fb0",
  "0f9e88ffbc888f1d91ff1480ffffffff3f841f15d11f948f0f54cfffbffbbff4a80f5f800555911f1f9114",
  "0ff10406a0f40ff00515911404808ffdb11cceccfcac888f1d915d8c888ffffff4ff841f55d55f84800404",
  "810dfdfb94f4ec44ff800g12/51df31ffffff51ff3151d931d9dfb951db31d9f9bfdbd9b9ffffff51d931f",
  "fffff53d97151dd3159d93173fb33d9dfb95fdbb155fd75fffbbbf8ea88eaefbac8ef88c8ff88fbfbbbeae",
  "aaac8cb88c8ea8fffffffd9db9dd8ca88ffffffcacac9d9df99c8cff8c8ca98ffffffcfca88ccfaf8g122/",
  "7f33f8ec00ffffffc86e00ccff44fb7f33f86f08eaef22cceccfcaecf8fbffbfd86c00ffffffdb7d51d97d",
  "11ffffffc8fc10ddfffdcf6e8feefe22g120/5df91ff8e80f484f1f597b1f4fffff59591f48480f6aeb2ff",
  "fffffcac8ff59d91f58480fffffff6a6aff595d1f48480f48481fd9dfbf4f4affffffffddddddf8e889eae",
  "fbbcceecdc8ff89d9d999c8c889d9db99d9ff9fffffffd9d99dd8f889ffffffcac8f9d9ddf9c8c889ccccd",
  "dd9dfbfcfca8fcfff89777b33f2ea22726f32726a2272ff22737b33726a2a72eb22feeeefffeaaa73fbf77",
  "26a22ffffff726a63777f777a6a22726a32ffffff7f6aa276fa225f7f19ffe9084fff185f7b195fff195f7",
  "9194f6d4c4feb08cfefffcfe9885ff91d5f6908ffffff4f694f5f7d194f69084f691fdffffd4f6b88fff90",
  "855d991ffe88051df9140ea8040ff8051d99140c8ff40cbffeaeaafcac8f851d995f0c880ffffff42c8c15",
  "1dd914fc88040c890d9dfbf4fcaf066faa2555959f0e848404ff8446e4c51fff951ff59404848f0fb48f8e",
  "8cfeaeaef51d95dd8c8c8ffffff535959515df94f48f8ffffffdfdff94f4ac844f848557f11f0ef00406f1",
  "0ffffff40ff00d9ff99c8ef8840ef00d9ff9fcaef8873ff375f6f00ffffff537f51ffffff6a6f22406f10f",
  "fffff4f6f80ffffff5ff911ffe80fffffff517b114fff00d9d999404808c8cb88g12/51d91fd8c88ffffff",
  "ff24841515d11c8cf88404810d9dfb94f4a80ffffff55f911f1f91151ff1151fb1151ff1151ff1151f9195",
  "5ff55ddfddfdbf999ffffff51f911ffffff53ff5151fd1f59f91151f911fbffbbffffff55f911g12/515f1",
  "15f7bf151ff11ffffff515919ffffffd9f99fdbd999ffffff555d55ffffff535951515d115f5911515911d",
  "9dfb95ffb9155f911555b11f0ea10fffffff06a10ffffff515b11f04a1862eb32c8ea9fcacaf851db15504",
  "a10ffffff424a51515f11ffffff404f10d9dfb94f4a9066fa32"]

/-- Packed bitset 10 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask10 : Nat := sunMask% [
  "fdfb99fafe626aff17fbffffdbfff1f9f939fffffffbff33ddffffceffccfffbfffdfccdg12/5dfd1559fb",
  "ffeffe33d9ffbdeffaf04cf8f4fddbfffdfffffcffffeefefffcg10/ecfeffddfbffddffffcefbffffffff",
  "dddg17/dfffcffeffdcdeffffffffefdffffdfbfffffffff3ff336fff31f2fa22g30/eafbab7bd9ff5f7d4",
  "6g19/9ffffcc5d5cdfffbdfffef24ffff4g11/7666f7fff7f776eff67f77fff766f6fffff77ffffffefefe",
  "ff7fffff77f77g18/eefeffeeeeffffffff6f6eeff6fff7ffffbffaff22f6ff3g17/bff6ff7ffbfffbfbff",
  "fffaffaeffffff76ff6g13/73fff37bff3ffeff32g10/affeffa6fffdfff0ef3a746fd7efeef2e8ff1af9f",
  "d9g14/bffbfeeefde71fd97fcfcg20/79ff1feefdbbfbffbg16/99bfffd99ffffffeffb26efff6afffffff",
  "ffd4cfffb33ffff9fefffcdfffdd5fffdf4g12/dfff1ffffb7fcff9ffdfffffeffffcfffff7fffffff5ef4",
  "c656fdf7f6ee65fffdc7d5d55edfcccg12/efcfcd55dfd7fd6c54g12/7d5d5f4dfe5fdd5cf4dfffff6f4fd",
  "445fed6fffdfffcfccfffffff666e6f7eff4e7dfd5g11/7fdffffffeedceffffff5e6cf7g12/75fd775efe",
  "5fcd6c5fddffff6fffcf44fdc6fddbfbf1fff3f1fff3737ff359fff3715bf37d7ffffbfbfbf9fffffbfbfb",
  "57dbf7f77ff7g12/51fff75bfffffd5ff3ffffff7f7ff757fbf7g12/7f6f1fff6a3effffffff5999ff5c5c",
  "dffb39dfff9fffc98cffffffffcc5g13/5f5d5d5fffdfff6b3affffbfff4f8f5ff89efffffff7eff6fffff",
  "f626ef659ff5ff9dffdefceecd3ff15d9ff9fffffffd1fb95555f55g24/eefa36f9fffdffffff66fae6g10",
  "/77ffefffffffeeffff66f7fff7f7ef6ff7ff7g20/7fe6g14/7fff7fffeg17/ee6f7feeeffdd99f9ff9de8",
  "ff99efeaefd9ff99fff99feccfcdfffb99ddffdfefefeffbd9bddccccdg13/dddfdf8fabfccccdddffffdf",
  "fcfcdffffddg12/79ff3fffffff79ff31g13/bff3ffffffffbfbbfffffff7dfd75g12/59fd3159g11/dfff",
  "d7ffbb15ffdf5fffbfbf8ff89eaefbffaffaafbff8afbfbbfffffffd9fb99d9ff9fffffffd9dbbddddfddg",
  "12/dfdf9bffffffeffffag12/effffcg127/efdceffffffebeebaffffffff7fbffcefecfbfffbddffffdbf",
  "df9g26/7fbbg12/dffffdeffe8feefeaeg127/aee2fe86ffffb7b3f4ffffffb7b3f6ecc4ffbffbfffffffc",
  "bd9ff59d9df5d5d5g13/5d5d1ff8fa3fedf99fdfffbf6f7ag131/bbff6ff76f2ff37fffe66faff26f3fbbf",
  "fffe7ffffbbg11/bafffbfffffe66g19/afabffffb33fffffffffaaffefaa6ffffb9ffed1aefff3f7f7f3b",
  "dffff97ff99b6f6f6efffff9g15/99f5fed4cg18/5ffb1fcf691g10/b88fff9ccffffffffef8afbff9beef",
  "eeeeaffcaffdbbbg13/bffbfeacbfffbfbdffececeg13/bff9bfffffffffa9afbffffefcafaeefbaefdf9d",
  "ffbff7fe5efffef6e6fddffffffff5fed4f4ff1fb5ff9ffdfffffffd9d9dfddcccg14/35fffcffeg14/ef4",
  "ecffffffffdffdffeef2cef6f1fffffffceff04ffff9dffffffddff15ffffffdfff9dfffff7ff6f6g19/ee",
  "ff3fcc6ff6ffffffff6f84g10/bbffeeafffffff73fbb3fffffbffffff67efeffbffbbg13/3fbbfffeeeg1",
  "4/37fbfebffbfef6bfbffffff6fffb3g15/d5f75ff5777ff775dff57fdffddf5fdddf7ff55ffffdg13/ddf",
  "dddg12/55fd7ffdffdfdffdd7g12/55fddg13/73ffb1ff7ff35bffb3ffffff7f5dfdffffffdffffffbddf9",
  "ffffff5f5dg14/575db1ffffffffddf1ffffff7fffb157fdb5fddb9dffee11fffffff27f36ffffff71ff51",
  "fccefcf3fb73ffffffffeffa51fb97fceedcg12/515f51fffffffd5f19d9ffbd6ffadf66feb6"]

/-- Packed bitset 11 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask11 : Nat := sunMask% [
  "fdfb99fafe226aff17fbffff5bfff179f931fffffffbff33ddffffceffccfffbfffdfccdg12/59fd1559fb",
  "ffeffe33d9ffbd6ffaf04cf8f4fddbfffdfffffcffffeefefffcg10/ecfeffddfbffddffffcefbffffffff",
  "dddg17/dfffcffaffdcdaffffffffefdffffdfbfffffffff3ff336fff31f2fa22g30/eafbab7bd9ff5f7d4",
  "6g19/9ffffcc5d5cdfffbdfffef24ffff4g11/7666f7fff7f776eff67f77ff7766f6fffff77ffffffefefe",
  "ff7fffff77f77g18/eefeffeeeeffffffff6f6eeff6fff7ffffbff2ff22f6ff3g17/bff6ff7ffbfffbfbff",
  "fffaffaeffffff76ff6g13/73fff37bff3ffeff32g10/affeffa6fffdfff0ef3a746fd7efeef2e8ff1af9f",
  "d9bg13/bffbfeeefde71fd97fcfcg20/79ff1feefdbbfbffbg16/99bfffd99ffffffeffb26efff62ffffff",
  "fffd4cfffb33ffff9fefffcdfffdd5fffdf4g12/dfff1ffffb3fcff9ffdfffffeffffcfffff7fffffff5ef",
  "4c656f5f776e665fffdc755d55edfcccg12/efcfcd55dfd7f56c54g12/755d5f4dfe5fdd5cf4dfffff6f4f",
  "d445fed6fffdfffcfccfffffff666e6f7eff4e75fd57fffffff7ff7fdffffffeedceffffff566cf7g12/75",
  "fd775efe5fcd6c5fddffff6fffcf44fdc6fddbfbf1fff3f1fff3737bf359fff3715bf3757ffffbfbfbf9ff",
  "fffbfbfb53dbf7f77ff7g12/51fff75bfffffd5ff3ffffff7f7ff757fbf7g12/7f6f1bff6a3effffffff59",
  "99ff5c5cdffb39dfff9fffc98cffffffff4c5g13/5f5d5d5fffdfff6b3affffbf7f4f8f5ff89efffffff7e",
  "ff6ffffff626ef659ff1ff9dffdefceecd3fb15d9ff9fffffff51fb95555f55g24/eefa36f9fffdffffff6",
  "6faa6g10/77ffefffffffeeffff66f7fff7f7ef6ff7ff77g19/7fe6g14/7fff7fffeg17/ee6f7feeeffd99",
  "9f9ff9de8ff99efeaefd9ff99fff99beccfcdfffb99ddffdfefefeffbd9bddccccdg13/dddfdf8fabfcccc",
  "dddffffdffcfcdffffddg12/79ff3fffffff79ff31g13/bff3ffffffffbfbbfffffff7dfd75g12/59fd315",
  "9ff3ffffffffdfffd7ffbb15ffdf5fffbfbf8ff89eaefbffaffaafbff8afbfbbfffffffd9fb99d9ff9ffff",
  "fffd9dbbddddfddg12/dfdf9bffffffefffbag12/effffcg127/efdceffffffebeebaffffffff7fbffcefe",
  "cfbfffbddffffdbfdf9g26/7fbbg12/dffffdeffe8feefeaeg127/aee2fe86fff7b7b3f4fffff7b7b3f6e4",
  "c4ffbfbbfffffffcbd9ff59d99f5d5d5g13/5d5d1ff8fa3fedf99fdfffbf6f7ag131/bbff6ff76f2ff33ff",
  "fe66faff22f3fbbffffe7ffffb3g11/bafffbf7fffe66g19/afa3ffffb33fffffffffaaff6faa6ffffb9ff",
  "ed1a6fff3f7f7b3bdffff97ff91b6f6f6efffff9g15/99f5f6d4cg18/5ffb1fcf691g10/b88fff9ccfffff",
  "fffef8afbff9beefeeeeaff8affdbbbg13/bffbfeacbfffbfbdffececeg13/bff9bfffffffffa9afbffffe",
  "fcafaeefbaefdf9dffbff7fe56fffef6e6fd9ffffffff5fed4f4ff1fb5ff9ffdfffffffd9d9dfddcccg14/",
  "35fffcffag14/ef4acffffffffdff9ffeef24ef6f1fffffffceff04ffff9dffffffddff15ffffffdfff9df",
  "ffff7ff6f6g19/eeff3fcc6ff6ffffffff6f84fffffffffbbbffeeafffffff737bb3fffffbffffff67efef",
  "fbfbbbg12/73fbbfffeeeg13/737fbfebffbfef6bb3ffffff6fffb3g15/d5f75ff5777ff775dff57fdffdd",
  "f5fdddf7ff55ffffdg13/ddfdddg12/55fd7ffdffdfdffdd7g12/55fddg13/737fb1ff7ff35bffb3ffffff",
  "7f5dfdffffffdffffffbddb9ffffff575dg14/535db1ffffffff5db1ffffff7fffb157fdb5fddb99ffee11",
  "fffffff27f32ffffff71ff51fccefcf3fb73ffffffffeffa51fb97fceedcg12/515f51fffffffd5f11d9ff",
  "bd6ffa9f66fab6"]

/-- Packed bitset 12 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask12 : Nat := sunMask% [
  "fffbbffafe6ffbffbg14/bff3g19/eeffeffffbfffffeg18/bffffbffefffbffbffbffffafeeefbfefffbg",
  "14/eefeg14/eefeg15/eg61/bfffffffff3g11/3fb77g31/bffff7ffbff7f7ff7g19/bg22/7ffff7g22/77",
  "feffeff77fffff6feffffff7ffffffffeg34/effffffeg25/bfffff6g26/6ff7ffffffffbg16/7g18/bfff",
  "b7bff7fffffbag10/bffeffa6fffffff2ef7g12/3eeff7efbg17/bffbg37/7bff3fefffbbfbffbg17/bg16",
  "/bbffffffeg22/bfffffeg12/eg16/bffffbg19/eg14/ef6fffffff7ffff77ffffeffffffeffeeeg12/efe",
  "fef7ffff7g24/6ffe7g13/7f6ff76g12/eg10/66ff6ffeffeeg25/eefeeffffff7feff7g18/7eff7fefeff",
  "fffffff7fffef66ffe6fffffff3fffffbfffbf3fff37ffff7f37ff7g55/bg16/7f7ff777fff7g16/bffffa",
  "3effffffff7bbffffefeg10/bfffefbfffffffffeeg28/efbaffffbfff6ffffffbfefffffff7efffffffff",
  "e2feff7fff7ffbffffefeeeff7fffffbffbg43/efffbffbg10/66fbeg30/ef7fff7f7fffff7g25/eg23/eg",
  "17/efeg10/bffffffffbffbfeffaeg10/bbfffefeg13/efefeffffbbg28/effeg13/efeg62/bg29/bfffff",
  "bg31/bfffaffeffffffffaffaefffffffbfbbg14/bffbg10/bbg23/bg25/effffeg127/effeg44/bfffbg2",
  "8/bbg21/eafeeffaeg127/afe6ffbfffffbfb3f6g11/6ffeg14/efffff7ffbff7g29/efffbfffffbf7g135",
  "/bff6fffffbffbffffe76feff66f3fbbffffe7g17/bafffbfffffef6g19/afaffffffbbfffffffffaaffef",
  "bafffffbfffef7fffffff7fff3bffffff7ffbbb6f6f7eg21/bbf7feffeg18/7fffffefefbg10/bbafffbfe",
  "ffffffffefefffffffeffeefefffeeg19/bffbfeffffffffbffffeg16/bffbbg10/bfffffffffeafaefffa",
  "efffbfffbg10/efff6g11/7fef6f6ff7fffffbg35/bffffeffeg16/7feg14/effffffffbfffffffeeff7g3",
  "9/6g21/eeff3fefeg11/efbg11/bbffeeefffffff7ffbb3g12/6fefeg22/bffffeeg20/efffbfefeffbfff",
  "fff7fffb3g16/7g11/777fff7ffffffff7fffff7fff7g66/77g27/37ffff7ffffffff7g16/bfffbffffff7",
  "f7g32/bffffff7fffb37fffb7fffbbg14/2ff37ffffff73ff73fefffef7fff7g12/7fffb7g19/bfffbg10/",
  "bbffffff7ffbff66fff6"]

/-- Packed bitset 13 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask13 : Nat := sunMask% [
  "fffff9fbfffbfbfffffbfffffbfffffffffdg53/dg11/bfbfffdfffffdfffffdg42/dg11/dg41/dg30/3ff",
  "33fffffff3ffb3g31/bffbbffffff5fffd7g19/bg10/dfffbdffffff7ffff5g124/bffbff33g28/7ffffff",
  "ffbfffffbffbfffffff77ff7g13/73fff37bff3fffffbbg16/bffffffff3ff3bg37/bg14/bg26/bffbffff",
  "fbbfbg20/bfffffbdg10/bfffff7g11/7dfffff7g11/dfffffdfffff5g41/dfffff7g10/5g12/75fffdf7f",
  "ff57ffffdg17/dfdfffdfffffdg13/7fff7f7g11/dfffff7fffd77ffff7g10/dfffffff77ffffffffdf7ff",
  "f5g23/dfffffff5ffff7g12/77ff777fff7fdfffdfffffff7fffff57ffd7fffffbf3fff3fffffff3fff3db",
  "fff3g54/d7fff7fbg23/7g20/9fffffbg11/bfffffddg16/9g11/5g13/5fffddg10/bbffffbfffffdfffff",
  "9g36/dfffffdfffffdg22/ddg28/bffffffdg23/7g19/7fff7fffffff7g23/7g17/7fff7g25/7ffffffff9",
  "fffffdffbff9fffffffdbff9fffff9fffffdg23/bfdfffdg29/dg17/dg26/bff3g26/bffbg11/7g17/3ffb",
  "g278/dg30/dg12/dbfff9g29/bg12/dffffdg10/bg128/bffbffffffffbffbf7g11/7g27/df7fffdg13/7f",
  "ff9ffbffbfffff9fffffbg137/bffffffffbffbffffff7fbff37f7ffbfffff7g17/bbg11/7g19/bfffffff",
  "fbbg29/bg11/bg11/bg30/dffffdg24/dg16/dfffffdg11/bfbfffbfffffffbfffbg25/bg29/bfffbg37/b",
  "ff7g23/7fffff7ff7fffffbg35/3g38/dfffff3dffffbg11/1dffffddffffffdffff5g22/7g23/3fdg15/d",
  "dg10/bbg12/7fffb3fffffbffffff7g51/bfffffbffffffbffffff7ffff7g16/5fffffdf77fff75fffffff",
  "ffddf7ffdg29/ddg12/57ff7g11/dg13/57ffdg24/35ffff3ffffff7ffffdg17/bffffff5g34/9g12/7fff",
  "b5g19/3ffb7g17/df7fff7g16/9fffffddg12/77ff55g10/99ffffbdffffff77ffb7"]

/-- Packed bitset 14 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask14 : Nat := sunMask% [
  "fffffbfefefbg17/9fff9f9g51/dfdfffbfffffffbfffffdfffefcfff8fcffdbg21/eg19/bg11/bg40/dg1",
  "1/dg16/7ff77ffff7ff6fff6g33/bffffd9ffff7d46g35/dg11/eg25/eg30/eg34/efeg30/bffeff32ffff",
  "7g20/7ff7g17/bffffffff6ffeg14/7fff3ffff3g17/effeffaeg123/b9ffffd9g17/eg10/dfffffbg12/d",
  "ffffddffffdg60/5dffffdfff7ff7ffffddff5f57fffddg15/dfdfffffffff7f7g16/dg22/5fd7g13/efcc",
  "ffffffffeefeffeffceffff7g11/7g11/defffffffe6df7g13/7fff7fefe7fff6fdg14/efdcefffbfbf7ff",
  "f3fffffff7fffbfffff3g15/bfbg15/bfff7fff7g13/7fff7ffffffff5ff3ffffffff7ffffffbg18/1fff6",
  "ffeffffffff5999ffdd5ffffb7fffff9fffc99effffffffcdg16/7g11/6f3affffbfff4fdffff99eg38/df",
  "ffffff9fffffdg10/b9dg34/bg41/eeffffeef7fff7ffff7ff7ff7g20/7g17/7fff7fffeg23/eeeffdf9ff",
  "fffdfffffdfffefefffff9ffffbdfffdfdg15/effffffbbg28/abfffffdfffffffffcfffffffdg29/3g17/",
  "3g11/bg11/75g17/1g17/dfffffdg22/bfffffaeffff8efffbbg17/bfffffffffdbbfffdfddg47/cg127/e",
  "fdceg45/df9g26/7ffbg160/bfff7fffff7fbg16/ddfffffbfffffffffddffffdddfff5fdg15/7g13/9fff",
  "ffbfff7g133/bffffffff7ff37ffffe6feff26f7fbbfffff7ffffbbg12/afffbffffffeeg19/efaffffff3",
  "3g15/abeg11/bffffffff7ffbfffff9fffffbff7g24/bfffffffdg21/bg19/dfffbfdg10/8ag11/efeffca",
  "ffffbbg16/bg11/dffefffeg17/bg25/effaeffffdfffff7ff7ffffff6g13/5fffdf5ff7ff5g15/dfffffc",
  "fcg14/77ffffffeg16/cfcg11/dffeef3dff7f3ffffffffeff1cffff9g11/15g11/dffffffff6f7g27/6ff",
  "6ffffffffefdcg10/bbfffeaffffffff7fff3fffffbfffffff7ffffffffbbg16/bfffeg16/77fffffffbff",
  "feffbg11/7g15/dfff7ff5ffffff7g10/ddf7ffdg28/dg30/d7g15/dg15/7fff7fffff3fffff7g26/dff9f",
  "fffffff5dg15/77ff1g11/3g11/7ffffbdffffffffeef1fffffff6fff6g14/dffff7fbf3g19/eeffeg13/7",
  "fff5ffffffffdff9fffffdfffffffefefe"]

/-- Packed bitset 15 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask15 : Nat := sunMask% [
  "fffffbfefefbfag17/bfbfbg19/eg37/bfffffffbfbfffffffafafefafeg13/eg11/eg29/efbg73/7fffff",
  "ff3ff7g32/bfbfffbfbffff7ff7g19/bg84/eg34/effffffeg11/eeeffeffffffffbfffff62g37/bg17/6g",
  "17/bfffbfbff3fffffbag10/affeffa6fffffffefffffefffffffffafefffeg19/bfffffefffeg41/bfbg2",
  "0/bffffffbg10/bfffffeg101/7fffffffff7g11/7f77g74/7ff7g13/eg11/eef6ffeffeeg16/7ffffffff",
  "eeffefffffffeeff7g19/eff7fffeg16/6ffe6fffbfbfffff3fbfffbf37ffbfffff7f37bf7g27/bfff7fff",
  "7g13/bfffffbfffffffffbffffffff7ff7f7fbf7g14/efbfff6f3effffffff7bbg11/7fffffbfffebbefff",
  "fffffeeg28/efbaffffbfff6ffffffabeg19/bffffffff7ffbg11/7ff7ffbffbg10/bbg35/bffbg11/7g33",
  "/6f7fff7fffffff7g23/7feg41/ef6g10/bbg14/efeg10/bg22/effffbfbg29/effffeg11/eg22/bg14/7g",
  "17/7ffffffffbg29/bg37/bffffffeffbffbffbffaefffffffbfbbg14/bffbg48/eg17/eg127/effefffff",
  "fffbefbbffffffff7fbg20/bfffbg29/bg21/eaffeffag128/efeeffafffffbffbg10/bg21/bfbfffffbg3",
  "6/bfffffbg136/bbffefffffbffbfffff6efeff66f3fbbg24/afffbfffffef7g19/afaffffffbbg13/efab",
  "ffffffbfffffaffffffff7ffbg39/bffffeg29/eg12/bfafffbfeg10/eeg11/efeffeeg19/bffbffaebfff",
  "bfffffeeeg15/bfffbg10/bafbffffffeffafefbaeg14/efffff6f7g11/7g75/efeg14/eff6fffefbfffff",
  "fffeff66ffffbg11/77g20/6g22/eff3fffeffeffffffff6fa6g10/bbfffeeffffffff3ffbbg37/bffbfff",
  "eeg15/bfffffbffbfffeffbg11/3g28/7fffff77g85/7g17/bffbbff7ffbfffff7g25/bfffbffffffff7g3",
  "2/bg10/b3ffffb7g120/"]

/-- Packed bitset 16 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask16 : Nat := sunMask% [
  "fffff9fafffbfbffffeefafeeffff9fffbf9g11/9g39/dfdebfafffffffafbfffdeffefcfff8fcffdb9fff",
  "ff9fffdg13/efffff9feedeeffffbffdffffffffbg30/dfeffeafffffffffdfbfdfdfdfdeg11/3ff377fff",
  "3fffeab6efffag16/bfdg13/bd9ff5f6df6g20/6f6fffffffdfffbdg23/7f77fffff7ff7fffff7fffffff6",
  "eg28/77g22/efeffff6ff7g25/aff72ff7f3fffffff7fff77g10/7g14/bfbbfffffff766f6g13/77fff77b",
  "7f3bg17/6feffaefffffff3ff3aff7ff7ffffffefffbaf77ff7666e7ffffffffbg11/bffbf76eefeg12/73",
  "ff33fbffbfffffbafbg13/efffff99fffff1dfffffffffbffffff6effffffff4c4efffb77ffffffdfd9ddf",
  "fddddff5df5g26/5ff7ffffffcfeffcg16/1dffdfdfff7fbf5fff9d7f5f1f7ffddg15/dfdfffffff5f5d5g",
  "13/7f7d3f7ffbbfffffffdfdfffdf5fdg14/effcfffffff666ee75fffcf777f7g11/7fdfffffffffdfffff",
  "ff566cg14/777f777e6e6fff6f5fdfffffcfffe7defdcffff9f9f3fff9fffffff7fffbdffff1ffffffff7f",
  "fffffbfbg12/dff9fff7ddf5g12/d3fdf5fbfbfbff5fffffffffdf5ffdfffbg14/7fff1dff6afe7fff3fff",
  "5999ffcc5effffffdfffffffd9fbffffff5f4c5g13/5f7dddffffffff4f1affffbfff4fdfdff89effff9df",
  "ffffdg26/dffffffb9dg15/b9dffdfddg28/bfffdffdg15/bfff7ff33ff7fbfff7ba2ffffeef77ff7ff6e6",
  "ff7ff33fbg11/bfbfff7feg15/37f73ffeafafffffffbg13/eeeffdf9fffffdffbff9fefefefffff8fffff",
  "ffefcfdg13/dfdffffbffbfdfcfcg20/bffafffffdfdfdfffdfcfffffffdg15/df31g10/3ffffd31g19/bf",
  "bbbffffffffdd75g15/d31fbff3fffffffffdg12/dg20/eeffaeffff88fffbbg14/bg10/dbfbbfdefedcg1",
  "2/dfff9bg10/dbg13/efafeg127/aff88g25/eefeeg12/dbfdf9g24/dffffbg10/dadg12/efeeeg123/ddf",
  "fbff9fff5fffff7fbg15/7ddg15/ddfffbdd9fff5fdg15/7d9ffb7fbfffff9fffdfbg16/dg17/efffffffb",
  "fffffbffecfffffbg17/9fdfffcfdg13/bfffffbeafbg14/eefffffffdffffbbffffbff3ff33f6eee6ffff",
  "22f7fbb3feee7ff7fbbg11/bbfffbfffeeeeeg19/afafaffffb3ffffffffeee6fffafeg11/bffffffff7ff",
  "bdffff9fffffbff7fffffffffdfffffdffbf9fffbffdffffdg20/7ffbg12/dffffdfffbfdfffdf9fffff17",
  "3fff166fef36ffff1fffff1ffffff77fffffbfffffbfdfffbfdfdf6fcf5g12/73fff1fffefbg28/ddffff5",
  "f775ffde76efefffffd7fff5d7fdd5ff7ff5g13/dfdddddfccccg12/577ffd6f7efeffffffffdfffcf4fcc",
  "g10/9df6ff14777f3g11/1cffff9deeefde57ff15ffffffdfff9fffffff5f6f7g19/6e6f3fff6ff6ffffff",
  "ffefdcfffffffffb9bffff9fffffff77fbb3ffff9bffffff77fd5ffffffbg13/bd99fffdddg13/7ffd1ffb",
  "ffbbffdf9bffdfffffffd7g16/5977ff5f77fff35ffff9ffff5977fddg16/bfbffffffd7fdf5g12/5ffd7f",
  "ffff7bffffd3g12/dff9dg13/77dfd7ff7bf35ffff3ffffff7f5dffffffffdfffffffdfd9ffffff5f5ddg1",
  "3/577db1g10/93g15/99dfffffff2ff5ffffffff67fb6g13/ecede77fb73fbg11/bfb9fffeedcg12/77ff7",
  "5ffffffff5f1bffdfbdfffffffefebe"]

/-- Packed bitset 17 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask17 : Nat := sunMask% [
  "fffff9fafffbfbffffeefafeeffff9fff9f9g11/9g39/dfdebfafffffffafbfffdeffefcfff8fcffdb9fff",
  "ff9fffdg13/cfffdf9feedeefdffbffdfffffdffbg26/dfff9feffaafffffffffdfbfdfdfdfdeg11/3ff37",
  "7fff3fffeab6efffag16/bfdg13/bd9ff5f6df6g20/6f2fffffffdfffbdg23/7f77fffff7ff7fffff7ffff",
  "fff66g28/77g22/efeffff6ff7g25/2ff32ff7f3fffffff7fff77ffffffff7f7g14/bfbbfffffff766f6g1",
  "3/77fff77b7f3bg17/6feffaefffffff3ff3a7f7ff7ffffffefffba777ff3666e7ffffffffbg11/bffbf76",
  "eef6g12/737f33fbffbbffffbafbffbg10/efffff99fffff1dfffffffffbffffff66ffffffff4c4efffb37",
  "ffffffdfd9ddffddddff5df5g26/5ff7ffffffcfcffcffffbg11/1dffdfdfff7bbf5fff9d7f5f1f7ffddg1",
  "5/dfdfffffff5f5d5g13/7f7d3f7ffb3fffffffdfdfffdf5fdg10/dfffeffcfffffff666ee75fff4f777f7",
  "ffffffff7ff7fdfffffffffdfffffff566cg14/777f777e6e6fff6f5fdfffffcfffe7defdcfffd9f9f3fff",
  "1fffffff77ff3dffff1ffffffff5dfffffbfbg12/dbf9fff75df5g12/d3fdf5fb7bfbff5fffffffffdf5ff",
  "5fffbg14/7fff19ff6afe7fff3bff5999ff4c5effffffdfffffffd9fbffffff5f4c5g13/5f7d5dffffffff",
  "4f1affffbfdf4fdfdff89effdf9dfffffdg26/dffffffb9dg15/b9dffdfddg28/bfffdffdg15/bbbf3ff33",
  "ff7fbfff7ba2ffffeef77ff7ff6e6ff7ff33fbg11/bfbbff7feg15/37f33fbeafafffffffbffbg10/eeeff",
  "df9fffffdffbff9fefefefffff8fffffffefcfdfffffffdfffffdfdffffbffbfdfcfcg20/bffafffffdfdf",
  "dfffdfcfffffffdg15/df31g10/3ffffd31g19/bfbbbffffffffdd75g13/bfd31fbfb3bffffffffdg12/dg",
  "20/eeffaaffff88fffbbg14/bg10/dbfbbfdefedcg12/dfff9bg10/9bg13/efafeg127/aff88g25/eefeef",
  "fffffdfffffdbfdf9g24/dffffbg10/dadg12/efeeeg123/ddffbff9ffb5fffff7fbg15/5ddg15/ddfffbd",
  "d9fff5fdg15/7d9ffb7fbfffff9fffdfbg16/dg17/efffffffbfffffbffecfffffbfbg13/bf9fdfffcfdg1",
  "3/bfffffbeafbg14/eefffffffdfffbbbfbffbff3ff33f6eee6ffff22f7fbb3feee7ff7fb3g11/bbfffbff",
  "feeeeeg19/afafaffff33ffffffffeee6fffafeg11/bffffffff7bfbdffff9fffffbff7fffffffffdfffff",
  "dffbf9fffbffdffffdg20/7ffbff7fffffffffdffffdfffbfdfffdf9fffff173fff166fef36ffff17ffff1",
  "ffffff77fffffbfffffbfdfffbfdfdf6fcf5g12/73fff1fffefbg28/ddffff5f775ffd676efedffffd7fff",
  "5d7f5d5ff7ff5g13/dfdddddfccccg12/577ffd6f7efeffffffffdfffcf4fccg10/9df6ff14777f3g11/14",
  "ffff9deeefde57ff15ffffffdfff9fffffff5f6f7g19/6e6f3fff6ff6ffffffffefdcfffffffff99bffff9",
  "fffffff77fbb3ffff1bffffff77fd5ffffbfbg13/bd99fffdddg13/7ffd1ffbffbbffdf9bffdfffffffd7g",
  "16/5177ff5f77fff35ffff1ffff5177fddg16/bfbffffffd7fdf5g12/57fd7fffff7bffffd3g12/dff9dg1",
  "3/775fd7ff7bf35ffff3ffffff7f5dffffffffdfffffffdf99ffffff575ddg13/577db1g10/93g12/dff99",
  "dfffffff2ff1ffffffff67fb2g13/ecede77fb73fbg11/bfb9fffeedcg12/777f75ffffffff5f13fbdfbdf",
  "ffffffefabe"]

/-- Packed bitset 18 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask18 : Nat := sunMask% [
  "fffff9fffffbfbg21/9g11/9g41/dfbfffffffffbfbfffdfffffdg10/9g83/dfffffbg11/bg20/3ff37g10",
  "/b7g42/5ffff7g30/dfffbdg23/7g11/7fffff7g37/7g62/77ffff7fffffff7fff77g10/7g14/bffbfffff",
  "fff7ff7g13/77fff7g23/7ffffbffffffff3ffbbg19/7fff777ff7ffffffffbg14/bf77g16/73ff73fbffb",
  "fffffbbfbg20/bfffffbg17/7g11/7fffff7g83/1g11/bf5fff9f7fff1fffffdg17/dg11/7g13/7fff3fff",
  "ffbfffffffdfffffffffdg17/dfffffff77ffff7fffdf7fff7g11/7g11/dfffffff5g17/77ff77g10/5g13",
  "/dg10/bf7fffbfffffff7fffbdffff3g17/bg12/dg28/7fbfffbg36/7fff5g23/5g29/5g13/7fffddg10/7",
  "g11/dfdfffffffff9dg40/ddg22/ddg28/bffffffdg19/7ff77g10/bbfffffff7fff7ffff7ff7ff33g19/7",
  "g17/3fff3g34/dfffffdffbff9g11/9g11/dg23/bfdfffdg31/dg33/bdg10/bg26/bffbg30/dg517/bffbg",
  "11/bg41/dfffffdg17/9ffbffbfffffdfffffbg137/bffffffff3ff3ffffff7ffff33f7ffbfffff7ff7ffb",
  "g11/bbg31/bfffbffffb3g29/bg11/bg11/bg18/dffff9ffffffdffffdg23/bg17/dfffffdg11/173fff9f",
  "ffffbfffff9fffff1ffffff77g11/bfffffffffdf7fff7g12/73fff1g40/7g23/7fffff7g83/dfffff1f7f",
  "ff3g11/1fffffdfffffff5fff1g19/5fff7g19/7fff3g17/dg11/9bg12/7fffb3fffffbffffff7fff5ffff",
  "ffbg16/dfffffdg17/1fffffbbffffdbg10/d7g16/5fffffdff7fff7g10/ddf7ffdg30/dg16/7g11/d7g41",
  "/35ffff3ffffff7g29/dg17/7ffff1g10/bg17/bdg10/dg11/bg17/dffffffbg16/9fffffddg17/dg10/9b",
  "ffffbdg10/bf"]

/-- Packed bitset 19 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask19 : Nat := sunMask% [
  "fffff9fffffffbg21/9g55/bg11/bfffdfffffdg10/9g29/9g13/dg45/bg11/bfffffffdg12/7ff77g11/7",
  "g23/dg18/7ffff7g35/dg23/7g11/7fffff7g106/bfffffff7fff77g10/7g26/7ff7g42/7ffffbffffffff",
  "7fffbg24/77ff7ffffffffbg16/77g23/bg11/bg20/bfffff3g17/7g11/7g89/1fffffdfffffbf7fff9fff",
  "ff9f7fffdg29/7g23/bg17/dg25/77fff77fffdg19/dg17/77g45/7dg10/9f7fff9fffffff7fffbfffff1g",
  "17/bg43/bfffbg17/dg18/7fff5dffffff7fff7g11/5fffffffdg17/7g45/dg11/9dg40/9dg79/7fff7g10",
  "/b3g19/7ffb3g13/bfffff7g188/b9g10/bfffffbdg22/bbg562/bg17/dg20/bff9g26/bffbg11/bg42/bf",
  "ffffbg29/dg25/bfffbg23/dffffbfffffbff7ff3ff7fff7ffff77ffffbfffff7ff7ffbg11/bg72/bg11/b",
  "g24/dfffffdffff9g53/dfffffdfffff9fffff173fff9fffffb7ffff1fffff9ffffff77g11/bfffffbfffd",
  "f7fff7g53/dffff7f7g16/dfffffd7fff7g24/dg58/9ff7ff1f77ff7g11/1fffffdfffffdf57ff9g19/7ff",
  "f7g23/3g29/9bg12/7fffb3ffff9bffffff7fff5ffffffbg16/dg29/bbg16/d7g16/dfffffdff7fff7g10/",
  "ddf7ffdg102/bfffffbg18/dg69/bdg10/dg11/bg17/dffffffbg16/9g41/bdg10/bf"]

/-- Packed bitset 20 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask20 : Nat := sunMask% [
  "fffff9fffffbfffffffefffefffff9fffff9g72/effffdfffffdffff9fffff9g23/9feg57/bg11/bg20/7f",
  "f37g11/6efffag37/7ffff6g22/7g11/bdg103/eg35/efffeg12/7fff77g10/7g25/77ff6g42/7ffffbg12",
  "5/9fffff9g29/dg23/dg43/eg21/1fffffdfffffff7fff9f7fff1f7fffdg25/7fff7g23/bg17/dg14/effc",
  "ffffffff6fff77fffcf77g14/7g19/77g50/dffffff9f7fff9fffffff7fffbfffff1g17/bg19/7fff7g23/",
  "bg17/dg18/7fff5ffffffe7fff7g11/5eg24/7g45/dfffffdfffff9dfffffdg34/9g17/ddg61/7fff7g10/",
  "eag16/eff7fff3g19/7g27/ag161/9g10/bfffffb9g22/bbg544/dfffff9g29/dg23/9fffffdg23/bg11/b",
  "g137/bbg10/b3fffff7ffffa2ffffb3g10/bg12/bg10/eeg19/efffag47/bfffff9fffffbg23/9g11/dg41",
  "/dfffffdfffff9fffff177fff5ffffff6ffff1fffff1ffffff77g21/df7fff7g52/ddffff5ffffffdg11/d",
  "ffff5dffff5fffff5g23/ccg36/efffcg11/dff6ff1f77g14/1fffff9fffffff77ff3g11/bfffffff7fff7",
  "g53/9bffff9g12/3ffff9bffffff77ff5ffffffbg16/9g29/bbg16/d7g16/d9ffffdff7fff37ffff9ffff5",
  "9f7ffdg18/bg34/7bg22/dg13/77fff7fffff37ffff3g29/9g58/bdfffffff7ff5g29/df77ff7g17/9g41/",
  "bdg10/bf"]

/-- Packed bitset 21 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask21 : Nat := sunMask% [
  "fffff9fefffbfffffffefffefffff9fffbf9g57/bg13/deffefcfff8fcffdb9fffff9g34/bg11/bg36/bg1",
  "1/bfffdg16/7ff377fff3fffffb6g38/d9ff5f7df6g20/7fffffffffdfffbdg103/efeg33/efffaff7ffff",
  "fffff7fff77g10/7g17/bfffffff777feg42/6feffaeg123/b9fffff1g17/7g11/5ffffbg18/dg43/eg21/",
  "1dffdfdfff7fbf7fff9d7f5f1ffffddg15/dg11/7f5g22/bbfffffffdfffffff5fdg14/effcffffffffeef",
  "ef7fffcf77g14/7g19/5f6dg32/dg11/defdcffffbfbf7fffbfffffff7fffbfffff3ffffffff7ffffffbfb",
  "g12/dffbfff7fff7g23/bg14/7ffffffbg14/7fff1fff6ffeffffffff5999ffdd5g15/d9fbffffff5fcdg3",
  "6/bfff4fdfdff99effff9dfffffdg26/dfffffff9g16/b9dg64/bbff7fffffffaaffffefffffffff7ffff7",
  "ffbg16/bfff7g25/efeg21/efeffdf9fffffdfffff9fffefefffff8fffffffffdfdg23/bfdfcfcg23/bfff",
  "ffffdfffffffcfffffffdg15/dff1g10/3g28/bbfffffffffdd75g45/dg21/effaeffff8cfffbbg25/dffb",
  "bfdfffddg47/eg127/effceg42/dffdf9g42/dg147/bfff5fffff7fbg16/ddg15/ddffffdd9fff5fdg23/b",
  "g11/bg137/bbg10/33feffe6ffff26ffffb3ffff7ffffbbg12/bfffbffffffeeg19/efafag21/afeg11/bf",
  "fffffff7ffbfffff9fffffbff7g15/dffffdfffbffdffffdg20/7ffbg17/dfffbfdfffdfbfffffbg12/eff",
  "ffbfffffbg21/dfffffdfffffdg54/dfffff5ff7dfffff6g13/5fffdf5ff7ff5g13/dfdfffdfcfcg21/7eg",
  "14/efcfcg11/dffeff157f7f3g11/1cffff9dg10/37ffffffdg11/7f6f7g39/efdcg10/9bffff9g12/3fff",
  "ffbffffff77ff5ffffffbg14/df9fffdg25/bbg16/d7g18/77ff5ff7fff77fffffffffddf7fddg25/dffdg",
  "44/dffddg13/77dff7fffff37ffff3g26/dff9ffffff5f5dg47/dbdg10/dg27/dfdff7fb73g15/b9fffefd",
  "cg35/dfffffffefebe"]

/-- Packed bitset 22 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask22 : Nat := sunMask% [
  "fffff9fffefbg11/efffff9fff9f9g15/cg41/ag17/efcfff8f8ffdb9fffff9g17/dffffb9g10/bffffffb",
  "g41/bfffffffffdfbfffdg19/b7ff7fb4fffff6ffff8g22/eeffff9fdffd9ffffffaeg20/7fbg11/bdg17/",
  "9ffffffffcffffffffbfffff9fffffbffffffffdbg10/cbf9fffbg29/eg13/dg11/9fffb3fffffb8ff6g13",
  "/7dfffffffffd7ffffbf9ffefefffe9g12/eg42/effffacg123/b9fffff9g17/eg11/dffffbg18/dg53/bg",
  "11/19ffdfdfff7ff3ffff9dff5f13fffddg10/bbfffdg13/17g32/dffdff5fddg129/9d9fffdb1g11/bfff",
  "f91fffffffffd5ffffbfbg15/9ffffff73g21/bfbg14/7fdffffbbbg14/cffafffffeffff1dffd999fffd5",
  "fffdb5ffff9afffc9fag46/bfffcfcffff998ff7b15fffff5g32/db9ffffbbfffffbffffbbdg28/bg35/b1",
  "ff5fffffffeaffff89g16/dfffffafffffffffd9dg28/afag10/bbfffffffffcfcffff99ffffddffff9dff",
  "efefffff89g10/dfffffffffefffffefbag10/ccg22/beffffffffdffdffcffcffffdcg14/dff9g10/35g2",
  "6/dfbbg33/bbbg17/dfffdg12/ccfffffeffffeeffff8cfffbbg15/eaag10/bbfffffddg45/afeg129/c8a",
  "ffffffffefeag16/dg10/eeffffdf9g10/bbg171/ddffffd9fff5fffff7g18/ddfffffbfffffffffddffff",
  "dd9fffff9g23/bfffffffffdfbg136/bb3ffffbfffff72ffffe2ffff22ffffb3ffff7ffffb3ffffeeffffb",
  "fbfffbffffffaag21/afag21/abaff7ffbfffdfbfffff9ff7ffbfffff9fffffbfffdfffffbg11/9f9fff9f",
  "ffffffdg20/7g20/dfff9f9fffd9bfffd82g16/deffff93fffdg11/efffffdfefffddffffff6g50/7f5dff",
  "fe4cffcffcff6ffffffffdffff5dffff5fffff5fffeeefffffffffdfffffffccg20/7eg10/dfffff4fcg11",
  "/5bffff23ff6f3g11/08ffff99g10/33ffffffffefbaffffbfffff6g53/13ffff9g12/3ffff99g10/5ffff",
  "fb9g14/df9g29/bbg16/d5g15/df9ffff5ffffff3fffff9ffff51fffddg16/bfbg33/b7bg21/9d9g14/df7",
  "7fffff3ffffbbg26/dbf9g10/7g33/dffdfffff7ffffbg10/ed9g28/5ffffb73ffebbg10/b9fffff72g35/",
  "9ff6ef6fffabb"]

/-- Packed bitset 23 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask23 : Nat := sunMask% [
  "fffffbfffefbg11/efffff9fff9f9g15/dg41/bg17/efdfff8f8ffdbg41/bg58/dfffffdg19/b7ffffbfff",
  "fff6ffff8g28/9fdffd9fffffffeg20/7g13/bdg17/bg29/bfffffffffbg10/ebfbfffbg29/eg29/bbffff",
  "ffaff7g13/7g11/7g29/eg47/aeg123/b9fffff9g17/eg16/bg18/dg65/19ffdfdfff7ff3ffff9dff5f13f",
  "ffddg10/bffffdg13/7g33/dfffff5fddg129/bdbfffff3g11/bffff93g10/dffffbfbg15/bfffffff7g21",
  "/bfbg16/dffffbbbg17/bfffffeffff1dffd999fffd5ffffb5fffffffffc9fag46/bfffcfcffff99affff9",
  "dfffffdg34/9ffffbg11/bbdg64/bbff7fffffffeaffffeg34/bg29/afag10/bg147/dffbg10/3g29/bg36",
  "/bg17/dg28/eeffff8cfffbbg28/bbfffffddg45/afeg129/dcg46/df9g183/ddffffdbfffdfffff7g18/d",
  "dg15/ddffffdd9fffffdg23/bfffffffffdfbg137/bbg10/73ffffe6ffff26ffffb3ffff7ffffbg13/bg10",
  "/eeg21/afeg21/abag20/7ffbfffff9fffffbfffffffffbg13/dfffbfffffffdg20/7g20/dfffbf9fffd9b",
  "fffd8ag16/deffffbbfffdg17/dfffffddffffffeg52/dffffe4fffdfffff6g13/5fffff5fffff5g15/dff",
  "fffffcg21/7eg10/dfffffcfcg11/dbffff33ff7f3g11/18ffff9g11/33g11/bg10/7g53/bbffffbg12/3f",
  "ffffbg10/7ffffffbg16/bg29/bbg17/7g15/dffffff5ffffff3fffff9ffff51ffffdg16/bfbg34/7bg21/",
  "9g16/dff7fffff3ffffbbg26/dff9g58/bg10/efdg35/7fffbg19/eg35/dfffffffffeff"]

/-- Packed bitset 24 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask24 : Nat := sunMask% [
  "fffff9fffffbg17/9fffbf9g57/bg17/efdfffbfdffdf9fffff9g17/dfffff9g59/bfffffffffdfbfffdg1",
  "9/b7ffffbffffff6ffff8g33/dbfffffffeg34/bdg17/9ffffffffdffffffffbfffff9fffffbfffffffffb",
  "g11/bfbfffbg29/eg37/8g16/7dg10/7ffffffdfffffffffbg12/eg47/bdg123/b9fffff9g29/dffffbg18",
  "/dg65/19ffdfdffffffbffff9dffdf9bffffdg15/dg13/3g33/dffdffdfdg130/bd9ffffb9g11/bffff91g",
  "10/dffffbfbg15/bfffffff7g21/bfbg16/dffffbbg24/effff5dffdfddffffdg15/dg53/cfcfffffdffff",
  "f9dfffffdg34/9g16/bfdg64/b3g10/eag39/bg29/afag11/bg146/dff9g10/3g29/bg34/bbg47/eeffff8",
  "cfffbbg28/bbfffffddg45/bg132/8ag47/9g184/dfffff9fffdg25/dg15/dfffffdf9fffff9g23/bfffff",
  "ffffdfbg137/bbffffbfffff73ffffe2ffff22ffffb3fffffffffb3g10/bfbg10/aag21/afag21/bg25/bf",
  "ffff9fffffbfffffffffbg11/bf9fffbfffffffdg41/dfffbfdffff9bffff83g16/dfffff93g28/dffffff",
  "7g52/ddffff4cffdffdffeffffffffdffff5dffff5fffff5g15/dfffffffccg32/dfffffcfcg11/dbffff3",
  "bffff7g11/18ffff99g22/bbg10/7g53/9bffff9g12/3ffff9bg10/5ffffffbg14/dfdg29/bbg16/d7g17/",
  "9ffff5ffffff3fffff9ffff59ffffdg16/bfbg34/7bg38/dff7fffff3fffffbg26/dff9g47/dg10/bg11/d",
  "g29/dffffb77g15/b9g42/dg10/bf"]

/-- Packed bitset 25 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask25 : Nat := sunMask% [
  "fffffbfffffbg17/9fffbf9g15/eg41/bg19/dfffbfdffdf9fffff9g17/dfffff9g59/bfffffffffdfbfff",
  "dg19/b7ffffbffffff6ffff8g22/efffffffdffdffffffffeg22/bg11/bdg17/9ffffffffdg20/bg20/eff",
  "bg47/dg23/8g16/7dg10/7ffffffdffeg19/eg47/bdg123/b9g23/eg16/bg18/dg65/19ffdfdffffff3fff",
  "f9dg10/dg15/dg13/7g33/dffdffdfdg137/b1g11/bffff91g10/dffffbfbg15/bfffffff3g21/bfbg16/d",
  "ffffbbg18/bfffffeffff1dffdfddffffdffffbg10/cbfeg50/dfdfffffdfffff9dfffff5g33/bdg11/bff",
  "ffbfdg28/bg35/b9ffdfffffffebg22/dg15/dbg29/bfbg10/bbg146/dffbg10/3g27/dfbg34/bfbg17/dg",
  "29/effff9cfffbbg15/eg12/bbfffffddg45/bg132/8bg39/efffffffdg184/dfffff9fffdg25/dg15/dff",
  "fffffbfffff9g23/bfffffffffdfbg137/b3ffffbg11/e2ffff22ffffb3fffffffffb7ffffefffffbfbg10",
  "/aag21/bfbg21/bg25/bfffff9fffffbfffffffffbg13/dfffbfffffffdg41/dfffbfdffffbbffff8ag16/",
  "deffff9bg35/eg52/5dffff4cffdg14/dffff5dffff5fffffffffeg11/dfffffffccg32/dfffffdfdg11/5",
  "bffff7bg16/58ffffddg34/7g53/13ffff9g12/3ffff9g11/5ffffffbg14/dfdg29/bbg16/d7g17/9ffff5",
  "ffffff3fffff9ffff51ffffdg16/bfbg34/7bg38/df7g11/bg41/7g33/dg13/bg12/dg33/bf7g59/dg12/"]

/-- Packed bitset 26 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask26 : Nat := sunMask% [
  "fffffbfffffbg11/efffff9fff9f9g57/bg23/8f8g33/bg11/bg58/dfffffdg19/b7ffffb5fffff6ffff8g",
  "22/eeffffdfdffddffffffaeg34/bdg17/9ffffffffcg20/bfffffffffbg10/effffffbg43/dg11/9fffbb",
  "g23/7dg15/bf9ffefeffffdg12/eg47/acg123/b9fffff9g17/eg16/bg18/dg53/bg11/19ffdfdffffff3f",
  "fff9dg21/bbfffdg13/7g36/dffdfdg155/9g16/bg17/bffffff7g22/bg18/dffffbbg15/cffafffffefff",
  "f1dffd999fffffffffbffffffafffc9feg50/dfdffff99affff9ffffff7g34/9ffffbbfffffbffffbfdg64",
  "/b9ff5fffffffeaffff8g17/dfffffag10/bg29/bfbg10/bbg16/bbg16/efffffag30/eg11/eg47/eg14/d",
  "ffbg10/3g27/dfbg36/bg34/ccfffffeffffeeffff8cfffbbg15/efag10/bbfffffddg45/afeg130/cg11/",
  "ebg28/effffdf9g183/ddfffffffffdg31/bfffffffffddffffdd9fffff9g33/dfbg136/bbbg10/73ffffe",
  "6ffff26ffffb3fffffffffb7ffffeeffffffbfffbffffffaag21/bg23/abefffffbg11/bfffffbfffff9ff",
  "fffbfffffffffbg11/dfdfff9fffffffdg45/9f9fffdbbfffd8ag16/deffffbbg15/efffffdfeg11/eg52/",
  "ddffff4cffcffeg11/dffff5dg14/eg11/dfffffffccg20/7g11/dfffffdfdg11/dbfffff3ff6g13/18fff",
  "f9g29/bfffff6g53/bbffffbg12/3fffffbg17/bg16/bg30/bg17/7g15/df9ffff5ffffff7g10/51g21/bf",
  "bg33/b7bg38/dg41/dg13/7g33/dg13/bg10/efdg35/7fffbg19/eg35/dfffff7fffaff"]

/-- Packed bitset 27 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask27 : Nat := sunMask% [
  "ffffdbfffffbffffdfffffccfffff9fff9f9g10/eg17/dg22/dfdfff9fffffefbfffff9fffaf8fff8d8g14",
  "/5g17/7bg11/bg11/bg34/5ffffffeffffdfffff5g19/77ffdf75ffff6effffcg22/eefffd9ddffd9fffff",
  "f4eg15/df5ff5g14/dg15/9f9fffdffffeg18/bfbfffffffffbfdffffffffebf9fffbffffeffdg17/9fffc",
  "f9fffbfbfffffdg11/9fff93dg22/3dfff9g11/bf8ffffeffffdbg11/eg16/dfbffff79ffff7eg10/affff",
  "f28g123/b9ffffd9g11/efffffeg16/bg12/dffffddg34/bg30/5dffdfdfff7fffffffddff5f57g20/dfdf",
  "ffdfdfff7f77g15/dffffdff5ff7ff7fffffdff5fd5ffffddff7ff7fffeefffffffffef6fffffeeg16/6ef",
  "feeffffeffeffffffff6ff7g17/7ff6e76ff6eg18/66g10/5g17/9ffffb9g10/bg17/b9fffff7g23/dffff",
  "f3g11/dffffb3g15/4f1bff7ffeffffffff5999fffffffffb29fff88fffc99cffffffffcg17/7g11/7b3af",
  "fffbfff4feffff81aff7997ffff77g11/dg22/9ffff99g10/99dg27/bd5fffb37g15/d55g11/dff7ffffff",
  "fccffffccffddd5g10/4fffffcfffffffffddffffdf4g15/7ff7ffdcf4g14/dee4ffffffffdf91ffff55ff",
  "ffd5ffefcfffff8cfffbd5g14/efffffeffeffdffdg23/5ffdad0ffee76ffdfb9ffced4fffb50g14/dg13/",
  "75g16/7fffffffffdg11/dg20/1ffdff1ffff77fffffbfffff9g16/ccffefbfffff8cffff8efffbbg10/b8",
  "cffea8fffffffffdbbfffdfddg27/abeg15/afcg122/7fbbfffdcfffffffffef89ffffcdff7fbg11/effff",
  "ecffffdf9g26/7ffbfffffffffeg18/bg124/ddfffffffffdfdfff7f9fffffffff5ddg11/bfffffffffddf",
  "fffdddfff5fdg15/7g13/bfffdfbg136/bbbffff7fffff33ffff6effff26fffbb3fffffffffb6ffffeefff",
  "fffafffbffffffeeg21/afefffb33g15/a36ff7ffbfffdfbffffffff7ff9fffff9fffffbfffffffffbf9ff",
  "fffffffdfdfff9ffff7ffdg27/bg11/bf9fff9f9fffd9bfffc8eg11/effffdaffdfbbg15/aafffc9faffff",
  "ffffcfdeg17/bffffffffeabag15/aaaff7f5fffff6fffcfffff6f5g11/5g15/eg11/dfffffcfcg21/5g11",
  "/dfffffcfcfffffefffff53ffff23ff6f3bg10/08ffff9g11/11ffffbffffff9ffffbfff6f6g27/6ff6fff",
  "fffff6f80g10/b3ffffafffffffff7fbbfffffbg16/abg16/bfffeg17/7ff7ffeffbff6ff3ffffffff7ff3",
  "g10/77fffdf1ffff1fffff19fffff3ffff51g21/bbbg10/dg22/959fffbb3ffffbbfffffffff9g16/5f31f",
  "f7ffbg32/dff9ffffffff5f7dg14/7ff1ffdff9ffff73g10/b3ffff33fffbf9fffef9g11/8g11/bg11/aff",
  "ebg16/effeg17/dffffffffeffafffffdffeaf8fffafa"]

/-- Packed bitset 28 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask28 : Nat := sunMask% [
  "g134/5g30/bg11/bg34/7ffffffeffffdfffff5g19/77fffff5g38/d9ddffd9ffffffdg18/7ff7g30/9fff",
  "ffdffffeg18/bfbfffffffffbfdffffffffeffbfffbfffffffdg17/9g11/bg17/9fffbbg28/bg11/bfbg41",
  "/bffff7fffff7eg10/afffff2eg124/9ffffd9g11/efffffeg16/bg12/dffffddg34/bg150/eg11/6fffff",
  "eeg16/7fffffffffeffeffffffff6g20/7ff6f7fff6g20/eg10/5g22/bbg10/bg17/b9g35/3g11/dffffb3",
  "g15/6f3bfffffeffffffff599g11/3ffffd9fffc99cffffffffcg17/7g11/7b3affffbfff4ffffff81ag10",
  "/7g35/9fffff9g10/b9g34/b3g17/7g24/efffffefffff7g53/7g21/ef6g10/b9ffffddffffddffffeffff",
  "f9dfffbdg24/efffffdg23/dfffbfffffefeffffbdfffedffffbd9g28/75g16/7g42/5g23/9g16/cdffefb",
  "fffffaeg21/b9dffff9g15/dfddg29/eg17/cg129/dcg11/bbffffffff7fbg22/df9g58/bg124/ddg11/df",
  "ffffbg23/bg10/dfffffddfffffdg29/bfffffbg136/bbfffff7fffff3g11/2fffffbg10/bg17/bg29/bff",
  "fffb3g16/b3g10/dfbg11/bfffff9g15/bf9g20/7g30/bg11/bf9fff9f9fffffffffd8eg11/effffdeffdf",
  "bbg16/bfffc9faffffffffcfdg18/bffffffffeabag16/aaffffdfffffefffcfffffff7g11/5g33/cfdg21",
  "/7g11/dfffffcfcg11/dbfffffbff6f3g11/08ffff9g11/11g11/9ffffbfff6g29/6ff6ffffffff6fa2g10",
  "/bbffffag11/bbfffffbg16/bbg16/bfffeg17/7fffffefffff6g14/3g15/dffffff5fffff7ffffff7ffff",
  "fdg34/dg30/7g15/dg16/dfb1fffffbg32/dff9ffffffff5g17/7ff1g11/3g10/b3ffffb3g120/"]

/-- Packed bitset 29 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask29 : Nat := sunMask% [
  "fffffbfffffbg17/9fff9f9g51/dfdfffbfffffffbfffffdfffefcfff8f8g45/bg58/dfffffdg20/7fffff",
  "5fffffeg33/9fdffd9fffffffeg17/7ff7g14/dg17/bffffffffeg20/bfffffffffbg10/effbfffbg25/bf",
  "ffefffffffbg17/bfffbbg23/3g16/bfbg10/bg30/bffff7g17/efffffaeg123/b9fffff9g17/eg16/bg12",
  "/dfffffdg65/5dffdfdfff7fffffffddff5f57g20/dfdg11/77g15/dg10/7ff7ffffffff5fd5g154/9g16/",
  "bg17/bffffff7g29/3g11/dffffbbg15/cffbfffffeffffffffd999fffffffffb7fffff9fffc99eg40/3af",
  "fffbfffcfeffff89affff9ffffff7g34/9ffffb9g10/bbdg34/37g40/eeffffeffffff7g53/7fffeg28/df",
  "99ffffddffffddffefefffff8dg26/eg32/dfffag10/dffdffceddffffddg14/dg13/7g17/7g42/1g23/dg",
  "16/cdffffbfffffeeffff8efffbbg10/bbffffb9fffffffffdbbfffffddg29/eg17/cg129/dcfffffffffe",
  "ffbg33/df9g29/bg153/ddfffffffffdfffff7g25/bfffffffffddffffdddfffffdg15/7g13/bfffdfbg13",
  "6/bbbg10/73ffffeeffff26fffbb3fffffffffbg13/bfffbfffffffeg21/affffff33g15/abefffffbfffd",
  "fbffffffff7ffbfffff9fffffbfffffffffbf9fffffffffdfdfff9fffffffdg41/dfff9f9ffff9bffff8eg",
  "16/deffffbbg16/bg18/eg17/bg10/bag16/aaffffdfffff6fffcfffff6g13/5g27/dfffffffdg21/7g11/",
  "dfffffcfcg11/dbffff23ff6f3g11/08ffff9g11/33g11/bg10/7g27/6ff6ffffffff6fc4g10/bbffffbg1",
  "2/bfffffbg16/bbg16/bg36/bg11/7g15/dffffff5g12/7ffffddg65/7g15/dg16/dff7fffffbg32/dff9g",
  "26/7ff1g11/3g11/7ffffbg12/9g35/bg23/eg17/dg11/bfffffdg11/a"]

/-- Packed bitset 30 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask30 : Nat := sunMask% [
  "g134/dg18/bg11/bg58/dfffffdg20/7fffff5fffffeffffcg23/effffffdffdffffffffeg17/7g35/9fff",
  "dffffeg20/bfffffffffbfdffffffffeffdfffbg25/bg29/9fffb3g23/7dg15/bf9ffffeffffdg29/dfbg2",
  "2/bfffffacg123/b9fffff9g17/eg16/bg12/dg346/bg17/bffffff7g41/dffffbbg15/effbfffffefffff",
  "fffd999fffffffffb3fffff8fffc99cg50/dffffff89aff7d97fffff7g34/9ffff99g10/9fdg27/bg23/dd",
  "dg11/dff7ffffffffeffffdfffddd5g10/dfffffdg36/7fffff7g28/99ffffddffffddffffefffff8dg29/",
  "eg29/dg14/dffdffdfdfffffdcg14/dg13/75g16/7fffffffffdg32/1fffffbg11/bfffffbg16/ccffefff",
  "ffffeeffff8eg15/bbfffef8g17/ddg45/afcg124/bbffffcg11/ebg28/cffffdf9g183/ddfffffffffdg1",
  "7/5ddg21/ddffffdddg39/dfbg136/bbbffff7fffff73g10/26ffffb3fffffffffb7ffffeeffffffbfffbf",
  "ffffffeg21/bg23/abeff7ffffffdfbg11/bfffff9g15/bf9fffffffffdfdfff9g47/bfbfff9f9fffdbbff",
  "fceg18/effffbbg15/efffffdfeg11/eg17/bg28/aaff7f5fffffefffcg19/5g15/eg11/dfffffffdg21/7",
  "g11/dfffffdfdg11/5bfffff3ff6f3g11/3affff9g29/bfffff7g53/b3g23/bg17/bg16/bg24/7fffffbg1",
  "7/3g15/dffffff1g17/51g21/bfbg33/b7bg10/bg27/5g41/dff9g10/7g15/7ff9g22/bbffffbg12/9g39/",
  "bg19/eg17/dg17/dfffbfbfffbfb"]

/-- Packed bitset 31 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask31 : Nat := sunMask% [
  "g152/7g12/bg46/7ffffffeg10/5g20/7fffffdfffffeg28/efffffffffdg26/5ff7g36/dg23/bfbffffff",
  "fffbfdg15/bfffffffdg17/bfffffbfffffbg17/9fffb3g28/bg11/bfaffffeg36/bffff7g17/bfffffaag",
  "124/9fffffdg17/eg16/bg12/dg40/bg293/b9g10/bg17/b9g35/3g11/dg24/bfffffeffffffffd999g10/",
  "2fffff8fffcf9cg39/b3affffffffdffffff89g132/dg11/dffffffffddf5g53/7fffff7g14/dff7g10/bf",
  "ffff55ffffddffffcfffff8cffffd5g23/efffffdg23/5fffff3fffff6ffffb9ffffdfffffd8g28/75g16/",
  "7g42/1fffffbffff77fffffbfffffbg16/ccffffbfffffccffff9g16/b8cg22/ddg28/beg15/afcg124/bg",
  "17/8bffffeg17/eg12/9g183/ddg11/dfffffdg10/ddg28/ddg178/bbfffff7fffff7g11/2fffffbg10/b6",
  "fffffeg10/bg29/bfffffb3g16/bbfff7ffffffdfbg11/bfffff9g15/bfbg11/dg39/bg11/bfbfff9f9fff",
  "d9ffffccg17/deffdfbbg15/affffcffag10/dg18/bffffffffeabag15/eabff7f5fffffeg11/5g11/5g15",
  "/eg19/dg21/7g17/dfdfffffefffff5ffffff7ffff3g11/0cffff9g17/bg11/bg33/6ff6g22/bg24/bg17/",
  "bg16/bg24/7fffffbfffff7g11/3g10/7ffffdf5ffffdfffff7g12/5g34/dg30/7g15/dg19/9fffffbg32/",
  "dff9g11/dg14/7ff1fffffbffff7bg16/bbg120/"]

/-- Packed bitset 32 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask32 : Nat := sunMask% [
  "2a2232fa266222f2323733bbe66f662262223f2222aa3f22ffffff66666ff6322g14/2f222bbfbbb3333f3",
  "222222bbebaa32622226f322aababafa3672f23f3222323a667f76a23232267232ffffff26b7b2f2323222",
  "f23f6676f7fffffffafababbfbfb667f7623323a3b7332323232f2f336f33377fb37f3f33373f3f37fffff",
  "fff37373f33773f33373f3f7f3f33373f333f7f777f7g11/3fbfbfbf333f3f7777ff33373fffffff3f3733",
  "37b3ffa6e63226bf3327a2bf6ef67326a23f66e67a2fb272fefab226e2b22fa2fe76ee7fffffff3fa23bbf",
  "bfbbaeffb226ef3736ba3f26a2323fbf323f226fff66222f2222ef22effffff22f22f22f222eafbea22f6a",
  "266f666ffffff77f7f7fffffff2f232bbfbbf33f33f26f22233fb2232f22fa2f32262263ffa2e722226322",
  "3267a666f76aaaebaf266f2a2273223a6b3666676g19/bfebaffffff222632222e32333733g12/eaaeaafa",
  "beeaebaaaaeaaaaeg12/efaaaaeaabbaeaafeaeeeeefeefaabeeefeffffffffaffaaffbbbbfaaaaaeaabaa",
  "fbbbbbfaaafeeafbfafffffffe6f66666e666e666f6f6ff666666666f6e6e667666fe6ee6766e66e7f6766",
  "66f7fffffff6fee6ffffff66e6676fe666f7f7677666776ff76e2f6322ff3762ffffff22232ff66fe6aafb",
  "aa222f22a22322a2afe2faabaaffffff6667e7g12/bbfbbb666f66222f223323a2baabae22fb22ff666afa",
  "6662226262f3626a777f77226227ffffffa263a2ffffff3262222f7a2f66e6e7fffffff2f262bbfbbb226f",
  "223373333f6f2f32622222f322f3b222ff2662f32a2ffb222afffffff3222ff33222ff2723f3a6a3ff22a6",
  "f33223f7e6e7fffffff3f222g13/32322f32322f722f2f7f3222622fffa6f6f2222ff22222f666f6f22226",
  "fefeeefa2672f22afafffffff33333g14/2f22fbbbbbf2322ff2f622f33632ff6666f22f32fff6efefe6ef",
  "6fffffff77fff666ff676eef6666ef6e66ffe66fef66f6ef6eeffff666eg20/777ff7f6eff6f76ff67e7ef",
  "66efff62aff23faff632af222aff22a6eff662af2222aff23aaf33a2af6a62af2226af223g15/333ffffff",
  "2efa226ef6f63bf322faf2222ff323222266fa2ef2eaafef6f66ff666f66aafeea26ff62a2636a3fb7ff22",
  "626622ba6f6666e7fffffffbf373bbbbff333f73222262332362f2226222f362a23226fa2f662223262226",
  "2ef66f66232626232366aa2b26a6a6a6ffffff2f322f7777f7fffffff2f226fbfbbfffffff22f226ffffff",
  "baaaae2af326g120/6666e6fa27e2ffffffeaaaaa666fe62222a2ffffffa223a222a6a62232f22232a3g15",
  "/2a2ffbbbb3333b3ffffff7f2ba23232a222f3a6766766fb377332322232222f766f6632f22233f222bf2b",
  "a2b6a6f2322232f232237667e7fffffff2f22fffbbbb32f2223322227b2323ffffff32f3223bf333fbf66a",
  "2fff223bfb3bffffffaafa2f2af222aaf32a7ff7b32af2626af26b6ef6e7fffffffaf222bbfbbbffffff2a",
  "f2223bf32f3aff2a2af326fe6676fe66f6fe667fff77fffe6ff6ffeefefe6676fe6776ffeff6feeefefe76",
  "77fef6f7fffffffef676fffffffe6e7efe6e7fff677ffe6676fffffff33222fe7f6633333f6f766ef6ff66",
  "a2b22f223232af332222b7a32a326af2322b6f76e7fffffff3ff22ffffff2232222632223ff3f2fafaaf22",
  "f3236f6666ff26622f222f2f263a7fff772ff22f2f2222eff322g12/afbaaf6f66g11/622bfbbbb2f22f22",
  "fa222bf2f23ff2222fff3a2fffffffaaefeffffffeeeeeeeeffeeaaaaaaaaaaaabbbbbbaaaeaaafeaaabbb",
  "bbbeefeeffffffffbfbbbfbbbfbffffffaaaaaabbabaabaaaaaaafbaaf23623fa66f22236f2a2262a7fff7",
  "7263622666f66a26732b3a6f2223626ffffff676ee7fffffff2f622bbbfbbe666f6222622332722f22622f",
  "6f7a2f62f22fe2f632f2f2a262f2a666f66aeafaf262fffb62f222fafa2263f2626ff2bf66feffffffff7f",
  "f23bfbffbf62f22262ff63f6f2f366f2227ff226226a3fa26e362e2b37333bb766fef62aaa36222e3eebba",
  "bffffff7333b36232a36666fffffffff2f2a3fbbbbbe262a36222e37323a3736fa362f3a3766766fe67f67",
  "6e76676676e7e6f667667e6766766f6676676e7e6f66766767767g13/ef766ffffffffefee766767f77fe6",
  "ffffff76f7f6fffffffb26e233b7b3b726fa7f6fe63326aff32ea2b337a233f6a23326e23336b77766e7ff",
  "fffff3f6a2bbbfbbbfaeaaf326e2ffffff332ea27bffa262233efa2762622322622b2affffff622322eaab",
  "fae6232262a7f2ffffff62f723e667e7fffffff2f322fbbbbb622322622722776ff672b32f66f776"]

/-- Packed bitset 33 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask33 : Nat := sunMask% [
  "222222fa266222f22233333b666f662222222f2222a22f22ffffff66666ff2322g14/2f222bbfbbb3333f3",
  "222222bbabaa32222222f322aababafa3672f23f3222323a667f76223232223232ffffff22b6b2f2323222",
  "f23f6676f7fffffffafababbfbbb667f76223232333332323232f2f332f33373fb37f3f33373f3f37bffff",
  "fff33373f33373f33373f3b7f3f33373f333f3f777f7fffffffff3f3fbfbfbf333f3f7777ff33373ffffff",
  "f3f373337b3ffa6e63226af3226a2bf66f67226a23f66e67a2fb232fefa3226a2322fa2f666ee7fffffff2",
  "fa23bbfbbbaaeffb226af3336b23f26a2322fbf322f222fff66222f22222f22affffff22f22f22f222aafb",
  "aa22f6a266f666ffffff77f7f7fffffff2f222bbfbbb33f33f22f22233f32232f22f22f32222263ffa2672",
  "22263222263a666f76aaaebaf226f2a2273222a6b2666676g19/afebaffffff222632222632333733g12/e",
  "aaaaafaaeeaeaaaaaeaaaaag12/efaaaaeaabaaeaaeaaeeeeefeabaabeeeeeffffffffaffaafbbbbbfaaaa",
  "aeaaaaafbbbbbfaaafaeafbfafffffffe6f6666666666666e6f6f6666666666f666e667666fe6e66666666",
  "67f676666e7fffffff6f666ffffff6666676f666677f76776666766f7662f2322ff2762ffffff22232ff66",
  "f66aafbaa222f22a2232222a7a2faabaaffffff6667e7g12/bbfbbb666766222f22332322baabaa22f322f",
  "f6222fa6662226222f2622a777f77226222ffffffa26322ffffff2262222f722f6666e7fffffff2f222bbf",
  "bbb226f223373333f6f2f32622222f322f32222ff2662f3222ff3222afffffff3222ff32222ff2322f3a6a",
  "3ff2222f33223f766e7fffffff3f222g13/32222f32322f322f2f3f3222222fffa2f6f2222ff22222f666f",
  "6f22222fefeeefa2232f22afafffffff33333g14/2f22fbbbbbf2222ff2f222f33232ff6666f22f32fff6e",
  "f6fe6ef6ffffff777fff666ff6666ef6666ef6e66ff666fef66f6ef6eeffff666eg20/777ff7f66ef6f76f",
  "f6766ef666fff62aff22faff622af2222ff22a6eff662af2222aff22aaf3222af6a22af2222af223g15/33",
  "3ffffff2af2226ef6f63bf322faf2222ff323222262fa26f2aaafef6f66ff666f66aafaea22ff62a223623",
  "fb7ff22226222326f6666e7fffffff3f373bbbbfb333f73222262332362f2226222f362222226fa2f66222",
  "22622222ef66f66222226222226a2232622a6a6ffffff2f32277777f7fffffff2f226fbfbbfffffff22f22",
  "6ffffffbaaaae22f326g120/6666e6fa26e2ffffffaaaaaa666fe62222a2ffffffa223a222a6a22222f222",
  "32a3g15/2a2fbbbbb3333b3ffffff3f23a23222a222f3a2766666fb377332222232222f766f6632f22232f",
  "222bf232232a6f2322222f232237666e7fffffff2f22fbbbbbb32f222322222332323ffffff32f3223bf33",
  "3faf6622fff223bf33bffffff2af22f2af222aaf3223ff7b32af2222af2236ef6e7fffffffaf222bbfbbbf",
  "fffff2af2223bf32f3aff222af322fe6676fe66f6fe667fff777ffe6f76ffeefefe6676fe6776ffeff6fee",
  "efefe7677fef6f7fffffffef676fffffffe6676fe667fff677ffe6676fffffff23222fe7f6633333f6f766",
  "ef6ff6622322f223222af332222b6a3223222f232236f76e7fffffff2ff22ffffff2232222232223ff3f2f",
  "afaaf22f3236f6666ff26622f222f2f222a7f7f772ff22f2f2222aff322g12/afbaab6f66eg10/222bfbbb",
  "b2f22f22f22223f2f23ff2222fff322fffffffaaefaffffffeeeeeeeeefeeaaaaaaaaaaaabbbbbbaaaeaaa",
  "faaaabbbbbbeefeeffffffffbfbbbfbbbbbffffffaaaaaabbabaabaaaaaaafbaaf22622fa26f22226f2222",
  "62a7fff77222622666f66a2272222a6f2222622ffffff6666e7fffffff2f622bbbfbb6666f622262233272",
  "2f22622f2f722f62f22fe2f622f2f22262f2a666f66aeafaf262fffa62f222fafa2262f2226ff23f66fe7f",
  "ffffff6ff23bfbfbbf62f22262ff2372f2f362f2226ff226222a3fa26e36222a37333bb666fe76222a3622",
  "2a3eaababffffff7333b36232a36666effffffff2f2a3fbbbbb6222a36222a37323a3722fa362f3a376676",
  "6fe67f676676676676e766f66766766766766f6676676e7e6766766767767g13/6f766ffffffffefee7667",
  "67776f66ffffff76f7f6fffffffb26e23337b33326fa7f6fe63326aff326a2b327a233f6a23326a23336a3",
  "7766e7fffffff3f6a2bbbfbbbfaeaaf326a2ffffff3326a233ffa2622322fa276262232262232affffff62",
  "2322eaabfae2232262a7f2ffffff62f3236667e7fffffff2f322fbbbbb622322622322776ff672232f66f7",
  "66"]

/-- Packed bitset 34 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask34 : Nat := sunMask% [
  "fbg11/efafefffbg21/efffefffffffeffeffffaeg16/efefffbg17/bfffafbeefffbg15/abffbfabafafe",
  "fff6fffffff773f7fffffffefffaf67ff7f3faffff76f7fffffffffafag21/bfffe77f6fffffffbbbg15/b",
  "fbg15/3377bff7g10/33f7ff3f3ffff77g15/bfbfbg25/7f3g25/bfffff7ffffffff7ff7fffff7ffffbbff",
  "7g25/bbfffbfbg14/7bbfff7b3ffffffffbffaefffffffefeeefffbaeg13/bfbbbfefffef2ffa6g15/7f7g",
  "10/77fbfbg17/bbff2f3affefbag14/eaffeffaffaff6f76g13/667f6f7ffb3f66f77g22/bg38/affag10/",
  "beefeffeeg16/bffefffefbfffffeffeffffbag22/bg17/bfffafbfefefbg15/eefeeffffffff6ffeg14/6",
  "ff6ffefeef76fe7g22/eg27/6ff7ffff7fffffag15/efafffefeeg20/efffffffag30/bg16/bg11/bg18/b",
  "fffbg34/7f3g10/7f7g10/73fffbbg22/bbffff73ffffeg16/eeeeg13/777ffff6ffff7ffffff6fefffffe",
  "g18/eg20/77fff7e7fefff7fffffeg11/afffefeafffffeg14/efffffeffag10/bbg17/bg22/bbg10/bbg1",
  "22/affabfffffffafbeefffbaag16/7ffffffffafff7fffff7fff767g15/3f3g23/7fbf326fff36ffbfbg3",
  "7/bffffffffbg10/bfbg46/bbfffffffffefffefffffffeefeffefeeeg13/777fffeeffeg20/77f7ffffff",
  "fffeeeg25/eefeeffff6g122/effeg21/eg16/eg11/ebffffffaag16/aaffffbbg15/bbbffebfaffeffaff",
  "eefeefffffffabfeffeafeffe6f66g10/77ff6ffffeaff6fa2ffffbff67g16/6fffbffbg14/bg31/effbfb",
  "g15/bf37ffeg11/aff67fbf26ffffff7fffffffff2effbfbg17/3ffffff6fffff6g15/eg10/eeff7g20/ef",
  "f7feffffffff77g16/77g25/eff77fffffffbfaaffffffffbbbfffffeeefeffe6g15/7f7f2fff3fabf6ff3",
  "f23g17/22g21/3f7g16/eg23/7g10/37ffff7g35/e6g23/7fffff6ffff3g21/eeeeffeffeefffffffbbbbb",
  "fffffffaffafffffafffffbg20/bbbfbg14/bbbffaafaffeg125/ebfeg11/effffffffeff6ffffffff73ff",
  "ff7ffffffbfeff63f6fffffeg17/eg32/7ff7ffffefffffffffefefbfffffffeg11/7fff3feg17/7g43/7f",
  "ff7fffffff7g135/bfffbffbffaff6fe6fffffff33fbbfffffeg13/3f7bfff77f7g46/ag121/"]

/-- Packed bitset 35 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask35 : Nat := sunMask% [
  "g15/bg39/efffffffag17/efffffbg21/efbfffffbg39/7f7g28/77g11/eg29/7fffffffffbg35/3b7g15/",
  "bfffff3f3ffff77g15/bfbfbg25/7f3g55/bg28/bffffbfbg16/bffffb3ffffffffbffag32/bfffbfeffff",
  "f7ffbg29/7ffbfbg21/effeffefbag27/6f7g15/6fffffffbfffff7g23/bg38/affag10/bg24/bffffffff",
  "bfffffeffeffffbbg22/bg21/bfffffefbg28/7g17/7g37/eg35/7fffffbg21/eg23/efffffffeg30/bg16",
  "/bg11/bg18/bg69/bg23/bg45/7f7ffff7ffff7ffffffffefffffeg46/7fffff7g243/affabg43/bg14/eg",
  "16/bg30/effffbfffbg59/bfbg57/eg35/7f7fffeeg64/effefffff6g122/effeg38/eg11/efffffffaeg2",
  "2/bg17/bfffefffffeffeffeffeg20/e7g13/7fffeg19/6g17/6g74/bf3fffeg11/aff6ffbf26g20/bfbg1",
  "7/3ffffff6fffff6g65/7g56/bfeag10/bfffffffffeg19/7fff3fffffaff6ff3f23g17/2g22/3g53/3g41",
  "/eg35/3g51/bffbfffffafffffbg20/bfbfbg19/bffag152/eg11/7bffff7g11/effefffffeg17/eg74/7f",
  "ffbfeg17/7g43/7fff7g143/bfffbffffffff6g10/3ffbg20/3ffbffff7g48/eg121/"]

/-- Packed bitset 36 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask36 : Nat := sunMask% [
  "g13/efag27/efffefffffffefffffffag23/bg17/bfffffbfefffbg15/eg41/eg27/eg29/efffffffbbg35",
  "/3f7g14/33f7ff7f3ffff77g15/bfbfbg27/3g40/7g17/7g25/bffffbfbg15/bbfff7b3ffffffffbffaeff",
  "fffffefeg27/efffefbffbg32/bfbg21/7fbaffefbag14/eag11/6f7eg13/6f7feffffbff66f7g23/bg38/",
  "affag35/bffffffffbfffffeffeffffbag22/bg23/bfffffbg15/eg12/7ffeg26/7feg23/eg35/7fffffag",
  "24/eg28/ag30/bg16/bg11/bg18/bg69/bg23/bg46/77g16/6feg24/eg26/e7fefff7fffffeg11/ag27/ef",
  "fffffffbg29/bg22/bbg10/bbg122/affabfffffffag35/bg14/eg16/bg30/eefffbeffbg108/bg10/efff",
  "efffffffeg23/777fffefffeg20/77g13/eg34/6g147/eg16/eg37/beffffbg17/bffffbffffeffeffeefe",
  "efffffffeg11/e6f7eg10/7g14/e6fffffff6g17/6g74/bf37ffeg11/aff6ffff26g20/bfbg17/3ffffff7",
  "fffff6g65/7g56/bfeaffffffffbfbfffffffffefffeg15/7fffffffbffbf6ffff23g17/2eg21/3g18/eg3",
  "4/37g41/7g23/7fffffeffff3g31/effffffffbbbffffffffbffbfffffafffffbg20/bfbfbg19/bafag129",
  "/bg22/eg30/3fffffffeg17/eg40/efffffffffefefbg23/bfeg17/7g47/7g156/6ffeffffffff3fbbg19/",
  "7f7bfff77g48/eg121/"]

/-- Packed bitset 37 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask37 : Nat := sunMask% [
  "fbg13/bfffffbg41/bg23/bg23/bfffffbg19/bfefafafefffeg25/efffff7feffff76f7g11/eg21/bffff",
  "7ff6fffffffbfbg15/bfbg39/3f3fffff7g15/bfbg79/7ffffbg34/bfbg15/bffff7bfffffffffbffaeg16",
  "/eeg19/efffef6ffag16/7g15/bfbg17/bffffffeffefbag21/effaff6ffeg17/6g73/affag14/effeeg19",
  "/efffefbfffffeffefffffag22/bg17/bfffffffefffbg142/efefffffeeg20/eg38/bg47/bfffbg36/7g1",
  "0/7f7g10/7ffffbbg51/eefeg25/7ffffffffeg24/eg21/7fff7e7fefff7g243/affabfffffffbffffffff",
  "eag25/ag62/efffffeffbg59/bg63/eg16/eeg23/eg20/7ff7g46/6g122/effeg38/eg38/effffbbg23/af",
  "feffaffeffeefffffffbfffffeefefffefeeg19/efffffeg26/eg56/bfbg21/eg11/eff6ffbf2eg16/7g23",
  "/3ffffffefffff6g65/77g17/7g29/7fffffffbffaffffffffbffffffffeffeffeg29/6ff3g20/6g177/ee",
  "efffffeeg19/bffag11/bg20/bfbfbg19/beg130/effeg59/eg17/eg35/7g18/bg25/eg17/7g43/7fff7g1",
  "43/bfffbfffffaff6ffeg17/eg13/3f7bfff77f7g46/ag121/"]

/-- Packed bitset 38 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask38 : Nat := sunMask% [
  "g15/bfffffbg21/eg11/efffffffag17/efffffbg21/efbfffffbg21/efafbfeg23/efffbfefffffffafff",
  "f76g11/ag29/7fffffffffbfbg57/3f3fffff7g15/bfbfbg53/bg28/bbg28/bffffbfbg21/bfffffffffbf",
  "fag17/eg20/efffff6ffag16/7g12/7ffbfbg21/effeffefbag21/effbff6f7g24/bffff7g62/affag14/e",
  "ffeg20/efffffbfffffeffefffffbg22/bg17/bfffafffffefbg126/bg15/efafffeg62/bg28/bg18/bfff",
  "bg36/bg28/bg23/bbg27/efeg26/7ffffffffeg46/7fffff7fffff7g243/affabfffffffbfbfffffbabg25",
  "/ag13/77g16/3g29/76fffff6ffbfbg57/bg49/bfffffffffeg17/effeg20/eg65/effefffff6g122/effe",
  "g58/aeg22/bg21/effeffeffeffeffeffffffffbg11/e7g22/efffffeg26/6g56/bfbg21/eg11/eff6ffbf",
  "2eg40/3ffffff6fffff6g65/7g47/7ffffffffbffaffffffffbffffffffeffeg23/2ffffffff6ff3ff3g17",
  "/2g176/eeeeffeg23/affafffffafffffbg20/bfbfbg19/bffbffeg242/7g18/bg25/eg17/7g43/7fff7g1",
  "43/bfffbfffffbff7g34/3ffbfff77g170/"]

/-- Packed bitset 39 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask39 : Nat := sunMask% [
  "aafabefafeefaefabffffbffffffffbbffbfffffffeeffeeffffffeefeeffffag20/bfffbfffffffaefebf",
  "bbfbaebffafeaefbafeefafafffffffefffbf67afafe7ff6ffffffe6faf7g13/67afbf7fbffff7ff7fffff",
  "ffefffeg12/effefafffff6f77ff2f7fbfffbfbfffbg11/3fb7g15/7f7ff7ff77fffffff37b7ff77bffff7",
  "ff7g13/bg17/bfb77fffffffffbffbbfbbffefeg11/b3bfeeff7f37fbff76f67f7ff77ffffff237efbb7fb",
  "7fff6ef7g10/77bbfffbffffffaeeefb7bfba7ff6aaff7ffffbbfaaefffe6fbafabb7ffe6efffffffbfb3f",
  "76fe76fefffebbffbg13/7ffff7g12/bbg10/beffba3bfb2633faaff6fb2g13/baeebb636efa6e6f7ebbff",
  "bbffffffe6ff76bbffbf666e7g24/eg12/aeeebb3bff37g13/affag13/eeffeeg12/effbaafefffefbffff",
  "eeffefffffeg23/bfffffffeefbbffbfbbffffbfefffbfffffffffeff6feeeeff7f7f7f7f6ffeffffffeff",
  "eeeg12/676fef7f7f67ffeefffffffff6ffeg13/efeefeffffe7776ff76fff7fafefeg13/63ef6fffffeeb",
  "bfffb2bef66e7ff6ebbfffffbefebffffff7feff7g12/bbfffbffffffafefff3bffe6bbefef27ff6ffffff",
  "bfbff7fbbfbfbf37b7b7f7f77b37b37g18/337b7bff7b3ffffff7fffffff7ff77bbffbfffffffbffbbb7ff",
  "f3f37fbb337ff3g15/efbfff6a2affffffff7b3fff7a3eg10/bfff6aafffffffffeeg12/6eg14/ebbafffb",
  "2eff6ffafffbffaffefffbff6faffaff62fe2f6eff6f33fbffeffeefe6ff6fbbffbg10/b3g14/6ff6fbbg1",
  "0/effabf3bfb2fffffff26fb2g10/eg16/eff677fff766eff6e7g10/6feeg10/eeg27/eeffffffff67ffef",
  "67fffffaaffabfbffffaaffbbfffaeaffffffbbfbbffaffabfffffebbfffffffeeffffaag31/eefefebffb",
  "aefffeeefffbefbbfffffbfffffbg41/bffffbg23/bbg16/bbfffffbg10/eefafefeff6feeebbf767f2eff",
  "ffff777f37676bf6eeffeeffffbfffffff7f7a2f7f7ff7fffffff6ff66ffffbfffffffeefafeg12/6fff2g",
  "128/effefffffffeaeabaefeffebfffbbffffffeeffefffffffbbfbfbg22/eeffffbbg15/baebbfaaaaefb",
  "ag128/bfe6fafffbf7bfb3fffffffbffb7f2bfa2feeff6fffffff2afa6f7ffa6f7g12/effffffffbffffff",
  "faffabf3ffb2f3bffff2fff2g30/7ffffffff7f77ffff77g14/7f77fffff7g11/7g22/7fff7g10/bfaaffe",
  "fffffbfbbffffe6efeff66f3fb3ffffe32ffffe7ffffbfffff6bfffa6ffffef7fffffff7ff66g21/bf7fbf",
  "aeffefbafefeffeffff7faffbbf6f7f3b7fffff3ffbbf2f6b7aefff7eg18/7f6g13/7fbfffbbffffffafeb",
  "baffff7ffffbbafffbbffffffffag10/eeeeeeeeffeeg18/bbffbfaffafbbffbbg20/bfffbffffffaffaba",
  "bbffbfbbeafaaefbag122/eefeffeffffafefbfffffffee6f6fbfffbg11/6fffffffbf7fffbfffafff6g13",
  "/6fbg11/aeeg11/6fefbfff3feffebbfffeefefffbb77ffbb7effffffffbb67ffe3eeffefffffff7fffbbf",
  "7feef7ffefffffffff7fff7g12/eeg10/77ffe3g28/7f7fff77ffffff77fff7g13/7ff7g24/7g30/77g17/",
  "bffbbff6ffa7f6fe63f7fbfff6fa2ffffeebfffff336febf77fbf7f6ff7fffffff7fff7g14/effaffffff3",
  "36fa27fffag121/"]

/-- Packed bitset 40 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask40 : Nat := sunMask% [
  "ffffbffefeeffefabg26/efffefffffffeffeffffag41/bbffffbfefffbbg14/efffbg21/bg15/efffffff",
  "bg49/efffffffbfbfffbg30/7f7g14/37f7ff7fbffff7g48/bg31/7ffffffff7ff7fffff7g16/7g45/7g10",
  "/bfeaeffff6g26/7ff77fefffefbffbg18/7g13/bg20/bff3ffaff6ff2g14/eeg13/7eg13/6fff6ffffbff",
  "66f7g62/affag35/bffffffffbfffffeffefffffeg23/bg16/bfffffbfffffbfffffffffeffeffeeg14/eg",
  "25/76feg48/7f76ff7ffff7fffffeg23/eeg10/7g15/efeg12/7g17/bg17/7g19/bfffffbfffbg37/b7g14",
  "/7g39/bf7g44/7g13/bfff6fbg10/eg40/6ffefffbfffffffffbffeffffefffffffffeffeg14/efffffbff",
  "bg32/bg19/bbg10/bbg10/eg19/6g39/eg37/7g13/affabfbfffffag23/bffbbfffffefbg14/eg47/eefff",
  "beffbfffffbg47/bg29/bg35/efefeffff6ffeg24/7ffffefffeg16/7fff7ff7g46/6g128/effeg32/eg44",
  "/bg16/bbffffbaffeffag130/e6g26/bfb7ffeg11/aff6ffffa6g40/bg12/6g122/bfaaffefffffbfbbfff",
  "fffffeffe6g17/7ffffbfffff6ffffa7ffffeg35/bg19/effff7g28/b7bfffffeg40/bg17/7fffffbefffb",
  "bffffffffbg20/eeg19/bffbg11/bg20/bfffbg19/beg130/effeffeffffffffbffffffffeffeg27/7g61/",
  "3ffffebffffeefffffbbfffffffeg11/7fff3feg14/bff7ffeg44/7ffe7g34/77g25/7ff7g56/7g42/7fbb",
  "fffffeg13/7ffbfff7ff7g37/76fe6ffffag121/"]

/-- Packed bitset 41 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask41 : Nat := sunMask% [
  "bffbbffefeeffefabg37/eefeeffffbg24/bffffffffefebffffbbfbffbfebffbfffffbfffffffffefffff",
  "efag14/eefeg15/efffffffbg35/eg17/bfffffbfffbg11/3fb7g15/7f7g14/bfffffffbg41/bg36/7ffff",
  "ff7ffffffff7ff7fffff7g62/7ffff7ffffbfffbfffff6fffffff7ffe7eg13/6fe76fffffffbg16/7g17/b",
  "bg11/effbabfff3fffffaff6ffag14/eeeffeffefaeeff7eg13/7fff7fbffbfeeeeg39/eefbbbbff37g16/",
  "bg14/effeeg16/eg14/effeg29/bg10/bfffffbfffffbfefffbfffffffffeff6ffeefff7fff7f7ffffefff",
  "fffeffeeg13/efefef7fff77g32/eefefffff77f6ff76fffffbg17/6fff6fffffeeffffffffef6g15/efeb",
  "ffffff7feff7g12/bffffbffffffffefffbffff7bfffef2fffeffffffffbfffffbfbfbf3fbfb7ffff7g24/",
  "bbfffbfffbfffffff7g29/bffffff7ffff737g18/efbffffa3eg15/eg12/bfffeebfffffffffeeg28/ebba",
  "fffb3fff6ffafffbg12/6ffffeffe2fe6f6eff6fffffffeffeeff7fffffbffbg31/bbg13/abffbfb3fffff",
  "ff26fbeg10/eg19/efffffff7effef7g25/eg28/effffffff7fffff6ffffffbfffbbfbfffffafffffffaeg",
  "14/effeg16/eeffffbbg32/efefeg10/eefffbffbffffffbg47/bg28/bbg41/eff6fffffff76ff6eg36/7f",
  "ff7f7f7ff7g42/6fffeg128/effeg44/bfffbg28/bbg16/bfbfffafaeffag128/bfe6ffffffffbfb3g13/6",
  "ffe6g13/abfeff7ffb7f7g32/abfbffbbf3fffff2fffeg124/bbffefffffbfbbffffe6efeff66g17/7ffff",
  "bfffffebfffbfffffef7g39/beffefbag11/7fffffff7fff3bg12/7f7f7g25/7feg19/bfffffffffebbfff",
  "ff7ffffbbafffbbg19/effeefefffeeg19/bffbfaffefffffbbg20/bfffbfffffffffebfbbffffffebfaaf",
  "ffeg128/effffffefbfffffffeeff6g39/6g29/eg19/bfffffbbfffeefffffbb7fffbbg12/6fffeg28/eg3",
  "8/7fffe3g28/7f7fff77ffffff77fff7g72/77g27/bg14/7ff7g12/bbfffbffffff7f7g32/bffffff7f7ff",
  "77fffbg121/"]

/-- Packed bitset 42 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask42 : Nat := sunMask% [
  "fffbbffbfffffeffbg14/bffbffffffffeffeefffffffeffeffffbg24/bffffffffefebffbffbffffafefe",
  "fbag14/efffffefeg33/eg43/eg23/bfffbg11/3fbg33/bfffffffbfffffff7g34/77g43/37fbg11/77g11",
  "/bfffbffff6ef7g10/7ffbfffbfffffffeeefbfbffbfff6aaff7fffffffbbfffff6g22/b3ffffffffefffe",
  "fbg35/bg11/effbaffff77ffffaffefb2g14/eeffff3eefafffffeg13/6fff6fbfffffeeg40/eeffbfbfff",
  "7g16/bg14/effeg32/effeg29/bg10/bg17/bfffffffffeff6ffeefffff7ffffffffeg26/efefffffffffe",
  "g13/eg16/efefffff7ff6ff7g25/3ef6fffffeefbg11/7ff6ffbffffffefebffffffffeff7g13/bfffbfff",
  "fffffeffffbfff7g17/bfbff7ffbfffbfb7bfbfffff7fb7b37g27/bbffffff7g10/7ffbffbg11/bbg11/7f",
  "fff3g15/efbfff6a2effffffff7bbg17/bfffefafffffffffeeg28/ebbaffff3fff6ffffffbg12/7ffffff",
  "ff3ff7fffff7ff3g11/7ff7ffbffbg10/bbg17/7g16/bbffbffbffffffff7ff7g10/eg19/6f7fff7ffffff",
  "f7g25/eg37/7fffef7g10/bbfbfffffefffffffaeffffffffbfbg29/bg33/efefeg10/eefffbfffffffffb",
  "fffffbg41/bg29/bg37/bffffffefffefbfffffaeg10/bg11/eeffffbg29/efffffbg12/eg16/ag128/eff",
  "eg23/bffffffffeffeffffffffbfffbg22/efffffbbg21/eaffeffag128/bfe6ffffffffbfb7g10/b7ffff",
  "ffffeffeffffffffafffffffbg35/affffff7g11/6g124/bbffefffffbffbfffff6ffeff6ff3fbbg11/eff",
  "fffbfffffeffffbg18/7g34/bbg21/7ffbg23/eg20/6g29/ebg11/bfafffbg21/eeeeefeffeeg19/bffbg1",
  "1/bg20/bfffbfffffffffabefbffffffeffbfeffag128/effffffefbffffffffeff6fffffbg11/7g17/bff",
  "f6g13/7g14/eeg11/6fefffff3fffffbbfffeefffffbbf7ffbbg10/bbfffffffeffeg22/eg13/7g29/3g28",
  "/7fffff77g53/7g31/7g17/bffbbff7ffbfffff7g25/bfffbffffffff7g14/7g17/bg16/bg121/"]

/-- Packed bitset 43 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask43 : Nat := sunMask% [
  "fbffbffbfffffffbfffffbg41/bg47/bfffffbbg18/bfefafafe7ff6g25/6g12/7ff7g37/77ff6fffffffb",
  "fbfffbg11/3fbg33/37f7ffffbg21/bg31/bg48/77ffffffff7ffffffbg21/bfffbg15/bb7ff7bffffffff",
  "fbfaaefffe6g10/e7eg19/efffefbffbg18/7g13/bg19/b37f3ffaff6fb2g20/3effaff6ffeg13/6fff6fb",
  "fffff66g64/affag14/effeeg19/efffefffffffeffeg29/bg16/bfffffffefffbg126/eg14/3ef6fffffe",
  "eg13/7ff6g21/eff7g13/bfffbg17/7g19/bfffffbfffbfbfbfbg31/b7ffffffbbffffff7g10/7fffffbg1",
  "7/3g11/3g21/eafeg28/bfff6fag46/b3fff6ffffffbfffffeg11/bfffefeeffeffeg14/effefffffbg10/",
  "bbg40/bbffffffffefbag30/7g77/7g13/affabfbfffffbfffffffbeg26/bg62/effffbfffbfffffbfffff",
  "bg41/bg53/bg13/efeffff6g11/6eg22/eeg20/7ff7g46/6g128/effeg15/eg16/effeg35/efffffbg20/b",
  "fbaffeffag128/bff6ffffffffbfb7g20/eff6ffffffffafffffffbg41/bg12/6g122/bfbaffefffffbfbf",
  "fffff6ffeff6g29/6ffffbg18/7g22/bg19/effff7g11/3bg22/7eg34/7fffffbbg22/befffbbffffffffe",
  "g11/eeeeffeffeeg19/bffbg11/bg20/bfffbg19/beffffeg125/efffffeg17/eff6g17/7fffffffff7fff",
  "ffffbg17/7g35/3ffffebffffeeffffffbf7fffffeg17/effeg22/eg13/7g25/7ffe7g28/7fffff77g25/7",
  "ff7g56/7g17/bfffbfffffbff7ff7g34/bfff7g49/bg121/"]

/-- Packed bitset 44 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask44 : Nat := sunMask% [
  "g131/3f67ffafefbfff67ff6f77ff3g13/6fffff6fffafffffff67ff7fffffffffeg13/6fffefafffff3ff",
  "7ff2fffffff37b77fffff7f7fffff3fbg33/77f7ffbfbfffffff7g13/bfbffff7bfff77f7ffffb77g19/ef",
  "f67f36fffff7g10/37bb3fffffff2fb27ffefaff67f3bfbfbbff76ff7g10/77fbfffbfffffbfeeefbfbfbb",
  "3ff6aaffffff3f3fa2efffe7afffffffeff7efffffffffb7ffffffffeffeeffffaff6ff7efffffff7g17/b",
  "fbbffbfb7ff6fe7effff7fffffaffefb2aff6ffffefffff66ffef3effaf76ffefffffbfffffff2fff2f3ff",
  "fff66ffeg31/a6ff2feeffbfbfff3g13/affaafeffeafffffffafbaeg19/afbbafffffffeg32/bffafbfaf",
  "ffbbffbfbfbfffffefffbfbg122/6fe2ffffe2fffffffa6f6ff66feefbfffbfffffff2ff6ff2effffeeffa",
  "fffffffeeff7g13/bfffbff6f76ff6ffffbfff3fffffffefffag13/bff7ffbfbg11/bbffffffffbfbbg16/",
  "bbg17/7ffbfbbg10/b3fffff3g32/b6bfeffffffff7b3g11/23f3feafff6fbefffbbg18/7g13/77b32fbfb",
  "33ff6bfffffb2g150/7f7fff7g13/7g17/77g26/7f7fffffffff7ff7ff7fffffffaffa3ffff73feffeffff",
  "f6fffffeefbff77g13/afffffffffeg31/eff72fefff6ffff33ffffafffff73f3ff77fffff3fbg11/7ff77",
  "g13/3ff7bfffffff7ff7ffbfffff7g14/77fbfffffffffbf7ff77fbff73fffffbfffffffbfaf6ffff67fb6",
  "f2efb7f2eg21/ba6ffeeag15/7ff7g10/67fbfbg11/a36g15/b26g121/efeeffeffeffffffffaefbbfeefe",
  "fffffbbfffffffaffabg11/bg21/eeffffffffbfffbg15/eafffffbg122/bfb77fffffaffff6afbfb7bfff",
  "ffffbfb7ffffffffaffeafffffffefffffffbfffffff7fffffffffeg17/a76fffb7ffffffafffb6g124/b2",
  "ffeff7ff3ff3ffffffff6ff6ff3ff3g10/b6fffffafffff7ffbfbg18/7ffffffffafb7ff7fb3ffffbg11/b",
  "bfff7ffffffffbffffffff7ffbg21/bfbg20/7g18/bfbfffffffffbg11/bfbfffbfbfffffffffefeffffff",
  "feefeefeffeefffbbbfffffffbfffffafeafffeffafbffbffeg17/bfffbfffffffeeabeffffffffeffafef",
  "faag121/e6f72fefff3ff6f2afffffffe6f66ffffbg11/33ffefag11/bffeeg13/77fffffffe6f72fe6ff6",
  "ffff3fff6fa2g10/a3ffffe3f3ffbbf3ffbbf6fffff3ffb3fffffffeffabg16/bffeg15/7fbffbffafffbf",
  "ffff7g10/e3ffffffff6f76fefff6ffef7fff6f7effeff6ff7ff7g11/ef6effff67f7eg22/77ffffffffef",
  "fff66ff7g13/6fff6g13/3ffbbf77ffbff7g34/bffbff77g14/7ffffbbfffffbf77ff3g16/b3g120/"]

/-- Packed bitset 45 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask45 : Nat := sunMask% [
  "g133/77ffbfffbfff77ff7g19/efffffffffafffffff67ff7g35/7ff7ff6fffffffbfb7g14/3fbg36/7ffb",
  "fbfffffff7g13/bg20/77g58/77ffffbfffff3bfbfbffff7ff7g10/77fbfffbg15/bffff7bfffffff3fbfa",
  "2eg16/7g20/effeeffffag14/7g17/bffbg17/7fffffaffefb2ag13/77ffff3fffbf76ffeg13/7fffef3ff",
  "fffffffeg61/affag38/efffeg40/bg16/bfffffffefffbfbg139/bffffffffeg14/7ff6fffeg17/eg16/b",
  "g47/bff7ffbfbg41/bbg17/7ffbffbg17/7g33/7bg30/bfffffbeg45/b7fff6ffffffbg151/7g19/7g17/7",
  "g39/7g13/affabg16/7g26/afffffffffeg46/77ffffefffff77fbg11/bg47/bg61/efeffffffff7f7fff7",
  "f7g23/e6g20/7ff7g10/77g34/66g121/effeg14/bffbbfeg17/effeg12/bg22/eg28/eafffffbg137/7ff",
  "bfbg21/effeg16/bg41/b7g11/6g125/2ffffffff3ff7ffffffff6ff6g29/7ffbg20/7g57/7ffbg65/bg21",
  "/bfffffbfbg25/effeeg19/affaffffffafbffbffeg17/bfffbg20/effffefffag121/eff7fffffffff7f7",
  "g11/7g17/7fffffag11/bg17/7g27/7feg11/bbg11/bfffffffeg17/effeg17/bffeg15/7g29/7g10/7g11",
  "/7fffff7ffffff7g28/7g74/3fffbff7ffbff7g34/bffbff77g14/7g34/b3g120/"]

/-- Packed bitset 46 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask46 : Nat := sunMask% [
  "g133/77g10/7g41/77g30/eg10/7g20/7fffffffbg41/bfbfffffff7g13/bg12/7f7ffffff7g19/efffffb",
  "g17/bffbbfffffffbfbbg11/bbfbfbffffeg16/bfffbfffffbfeeefbffffffffeafffffffbfffbaeg27/b7",
  "ffffffffefffeffffbff7ff7ffffffff7g17/bfffffbff7ff6ff7eg10/affefb2afffffffefffff77ffff3",
  "fffaf7fffeg13/2fff2fbfffff67ffeg37/efffbfbfff7g16/affffffbg10/eg22/bfbg51/bg17/bfbg122",
  "/efeeffffeefffffffeff6ffeffeeg13/6ff6ffffffffeeffefffffffeeff7g22/76ffeffffffff7ffffff",
  "fefffeg13/bfffffbg13/bbg28/bbg20/bg14/3g42/effffffff7bbg12/bffffbfff6fbeg38/7b3affff3f",
  "ff6ffffffbg151/7f7fff7g31/7g27/7f7fffffffff7fffff7g10/abg16/effffffffbg27/eg35/afffffe",
  "ffffbg12/bg11/3fbg14/77g13/3ff7bfffffff7ff7ffffffff7g17/bfffffffffbg10/77fffffbfffffff",
  "ffafeffffeffbffbffbffaeg21/baeffffbg32/bg13/afeg16/aeg127/effeffffffffaffbbfeffefffffb",
  "ffffffffaffebg11/bg51/eafffffbg137/7ffbff7ffffffffbfb7ffffffffaffeffffffffefffffffbg35",
  "/affffff7g11/6g124/bafffff7ff3ff3ffffffff6ff6ff3ffbg10/beg11/7ffbfbg27/afbg23/bbg12/bg",
  "11/bg21/bfbg20/7g20/bfffffffffbg11/bfbfffbfbfffffffffefeg11/efefffeg13/bfffffbffbfffef",
  "fafbfffffeg17/bfffbffffffffeabeg13/effaag121/eeffafefffbff7f3bfffffffeff66ffffbg11/33f",
  "fffbg11/bfffeg22/eff76fe6ff6ffffffff6fe6g10/bbffffe3ffffbbf3ffbbg19/effabg16/bffeg23/a",
  "g21/3g17/7g10/7ffffff7g25/7ff7g38/7fff7g13/7g17/3ffbbfffffbg43/77g20/bfffffbff7ff3g16/",
  "b3g120/"]

/-- Packed bitset 47 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask47 : Nat := sunMask% [
  "g233/eg159/bbg10/bbg16/bbg45/eag11/b2eg27/b7g12/effffafffff7eg34/7g17/afffff2eg124/ag1",
  "7/eg22/bg53/bg144/e6g16/efffffeg17/6g12/eg35/7g23/eg33/bbg10/bg17/bbg35/3g52/bbg11/3ff",
  "fffbfffffbg40/b3g16/b3g156/7g59/7g17/7g10/a7g16/6fffffeefffff7g23/eg35/7fffff7g10/bfff",
  "ff77g28/77g16/7g11/7g64/efeg16/eeg22/eeg70/eeg123/eeg17/bfffefeg82/eafffffbg125/7g11/7",
  "fffff7g11/7g11/eg71/6g125/ag11/3g11/6fffff3g11/eg11/7g41/3g64/bg53/bg11/bfffffbg25/eff",
  "fffefffbbg16/eafffeffeg39/bbg17/ag137/3g11/77ffffbg11/37ffffbg11/bg29/77fffff7g10/b7g1",
  "0/a7g10/bg29/ag17/bg36/7g11/7g11/6g16/7eg11/7g22/7eg178/b7g120/"]

/-- Packed bitset 48 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask48 : Nat := sunMask% [
  "g155/7g23/eg11/7g41/6fffffffbfb7g14/bg41/bfbfffffff7g13/bfbg45/bg17/bffbffffffffafb37f",
  "fefbfffff3ffffbbffffff7g13/bg17/bffffffeafffffff7fbfa2eg16/7g10/b7ffffffffeffefffffaff",
  "fff7efffffff7g17/bfbbg23/affefb2eg13/7fffff7fffff7g17/7fffef7fffffffffeg61/affag14/bg2",
  "3/afbbeg40/bg14/bfffffffffefffbg141/bffffffffeffbg11/2ff6ffeg65/eg17/bfffffbg13/bbg28/",
  "bbg20/bfbg51/bg13/b3g14/3ffbfffffbffffbbg46/bfffffbg153/7g17/7g17/7g53/bffag17/7ffffff",
  "ffbff77g13/bfffffffffeg58/77fbg11/bg29/3g14/7ffbg61/efeg40/eeffeg67/eeg121/effeg14/bff",
  "bffeffefffffbg76/eafffffbg122/bfb7g11/7ffbg11/bff7ffffffffaffeeg15/bg49/efffb6g125/2ff",
  "ffffff3ff7ffffffff6ff6ff3ff3g23/7ffbg103/bg65/bfffffbg27/eg17/bfffffaffaffffffefffffff",
  "eg17/bg170/7g11/7fffffbg11/3fffffbg11/bg59/bg20/6fffff7ffb7fffffffeffag17/bffeg20/bg23",
  "/e7g28/7g12/7g13/7ffffffff7g74/3fffff7g41/bffbff7g20/bg29/b7g120/"]

/-- Packed bitset 49 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask49 : Nat := sunMask% [
  "g137/bfffbfbf67g22/efffffffff2f7f6fff67ff7fffffffffafag21/3f3f676f6fffffff3f37g14/3f3g",
  "21/3f3g13/3f373fffffff7g11/3fbfbfbg43/b7bfbff7g22/bfbf7ffffbffffffbfbfb7fff7ff7fffffff",
  "ffbbbfbfffbg15/bfbff7bf7fffff3f3f32eg15/77g20/efffef6ffag14/7g14/3bfbfbbg16/b7bfeffeff",
  "efbaag23/bff6g20/effeffffffff6g23/bg37/affag38/afbfefbffffffffefffffeg22/bg17/bfffafff",
  "efefbg126/bbg13/bffbffeefeg14/2fffffeefefffffbffffffffeg47/effbag13/bfbfffbf3g21/af3g1",
  "2/affffffffeg14/6ffbfbbg17/7ffefeeg26/bf3fbg25/3ffafffffaefff22g16/2fbg21/37bfff2fffff",
  "3g141/77g28/7fffffffff7fffffff77g38/7ff7g10/affabg16/3bffff7g20/afffffffff6ffff77g16/7",
  "7g22/73ffffefffff3ff3g11/bg12/7g16/3g14/7ff3ff7ff77g37/7ffbfffff7fffffff7feffffffff7f7",
  "fff7f7g24/6ffeg17/7ff7g10/77g26/eeeeffff66g121/effeg17/bbg35/bfffeag16/eabg25/efeaffff",
  "fbffeff6efffffffb7ffffb7f7ffe6f6g18/efeg32/6g24/bg10/7bfff37g11/7bfbfbfbg19/bfbfeg10/6",
  "ffff2eg16/2g23/37ffbffeefff366g16/7g30/7g14/7f77g17/7g40/2ffffffff3ff7ffffffff6ff6g29/",
  "6ff37f3fff7g13/2g182/effeg20/affaffffffafbffbffeg17/bfffbg19/bfffffffffbg134/7f7fff7f7",
  "fffff7g53/7g35/7ffff7g13/bf7f7g21/eg15/bf7fffffeg37/7fff7g11/7ff7g15/777fff7f7g20/7g31",
  "/7g37/7g13/3fffbf777fbff7g16/bg17/377bff77ff7fffffffff7f7ffffbbg28/b3g120/"]

/-- Packed bitset 50 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask50 : Nat := sunMask% [
  "g141/bfbg39/6ffff7g36/3fbfff7fffffffff3f3g57/3f3g21/bfbfbg82/bg29/bffffffbg15/bfffffbf",
  "ffffffff3ff2g38/efffff6ffag29/3ffbfbg17/b7bfeffeffffbabg23/bff6g94/affag38/efffffbffff",
  "ffffeg28/bg17/bfffafffffefbg126/bg14/bffbffeeg16/6ffffffffeg62/effbbg21/bg36/bg28/bg81",
  "/7g55/7fffff6fffff7g243/affag17/bbg25/ag14/7g42/bffffefffff3ff3g11/bg12/7g16/7g17/bfff",
  "ff77g65/7f7g65/7g28/eefffff6g122/effeg58/eeg44/effeffffffffeff6ffffffffb7g10/e7g22/eg3",
  "2/6g24/bg28/7ffffbfbg34/6ffff3eg40/3fffbffeffffb6g17/7g47/7g59/2ffffffff3ff7ffffffffeg",
  "32/6ff3ff3g17/2g182/eg23/affaffffffffbffbg20/bfffbg29/bg134/7g13/7g53/7g35/7ffff7g13/b",
  "g25/eg17/7fffffeg37/7g147/3fffbfffffbff7g34/3f7bff77g12/7g36/bbg120/"]

/-- Packed bitset 51 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask51 : Nat := sunMask% [
  "g137/bfffbfbfeg23/efffffffffbf7fffff67ff7fffffffffeg25/3ff7ff6fffffff3fb7g14/3fbg39/3f",
  "bg21/bfbg79/7ffffbffffffbg11/7g13/bfffbg15/bfbff7bfffffff3f3fb2eg16/7g20/efffef6ffag14",
  "/7g17/bfbbg16/b7fffffeffefbaag23/bff6g20/eg73/affag38/efffeg10/eg28/bg17/bfffffffefefb",
  "g141/bffffffffeg14/7ffffffeg82/bfffffbfbg60/7ffffbbg17/7g62/7ffffffffeg230/7g17/7g39/7",
  "g13/affabg16/3g26/ag15/7g41/3ffffefffff3ffbg11/bg47/bg47/bg15/effffffff7f7fffff7g24/6g",
  "20/7ff7g10/77g27/eefffff66g121/effeg17/bbg35/bg51/eafffffbffeffeefffffffbg14/eg18/efeg",
  "32/eg24/bg28/7ffbfbg36/6ffffbg17/eg23/bfffbfffffffb6g125/2ffffffff3ff7ffffffffeff6g29/",
  "6ff3g20/6g182/effeg20/affaffffffbfbffbffeg17/bfffbg19/bfffffffffbg134/7f7fffff7fffff7g",
  "53/7g35/7g18/bf7g23/eg15/bf7fffffeg41/7g14/7g17/7g96/7g13/3fffbf7fffbff7g34/3ffbff77g1",
  "4/7g34/b3g120/"]

/-- Packed bitset 52 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask52 : Nat := sunMask% [
  "g141/bffff7g32/effffffff7ff7g41/6fffffffbfb7g14/bfbg39/b7bfffffff7g13/bfbg45/b7fffff7g",
  "22/bfbf7ffffbg10/b7fff7ff7g13/bg19/bfffffbf7fffff7fbfb2eg16/7g20/effffffffag14/7g17/bf",
  "bg17/bffffffeffefbaeg26/6g94/affag38/afbfeg57/bfffffffefeg143/bffffffffeg14/2fffffeffe",
  "g62/eg17/bfffffbfbg21/afbg21/eg14/7ffbfbg81/7ffeffffffeffff7g224/7g17/77g52/affag17/3g",
  "26/afffffffffeg52/efffff3ffbg11/bg29/3g17/3ff7ff77g56/effffffff7f7fff7f7g24/6ffeg31/7g",
  "28/eefffff6g122/effeg106/eeffffffffeffeffffffffbg14/eg20/eg73/b7g11/7ffbfbg21/bfffeg15",
  "/bg41/bfffffffefffb6g125/2ffffffff3ff7ffffffff6ff6g29/7ff3g20/6g182/eg23/affaffffffeff",
  "fffffeg17/bg168/7fffff7f7fffff7g53/7g80/eg23/eg72/7f7g26/7g83/3fffff77fffff7g34/37fbff",
  "77g49/b7g120/"]

/-- Packed bitset 53 in the quad geo6r11neg y certificate. -/
noncomputable def certificateQuadGeo6R11NegYMask53 : Nat := sunMask% [
  "g141/bg46/7ff7g39/ef7fffffffbfbg57/bfbfffffff7g13/bfbg52/7g26/7g23/7g39/bf7fffff7fbff2",
  "g17/7g20/effffffffag29/7ffbfbg21/effffffffeg27/6g94/affag38/efffffbffffffffeg50/eg149/",
  "bg23/6fffffeffeg88/bg60/7ffffbg81/7ffefffffeg22/eg225/77g52/affag17/3g26/ag15/7g52/3ff",
  "bg11/bg12/7g16/7g17/bfffff77g40/bg24/7f7fff7f7g24/7g34/7g28/effffff6g122/effeg104/eg11",
  "/effeffffffffbg35/eg32/eg40/b7g11/7ffffbg36/6ffffbg53/b67g16/7g47/77g58/2ffffffff3ff7f",
  "fffffffeffeg29/6ff3g20/6g182/eg23/affaffffffffbffbg20/bg168/7fffff7f7fffff7g53/7g80/eg",
  "17/7fffffeg185/3fffff77fffff7g34/3ffbff77ff7g46/b7g120/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R11NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R11NegYMask1
private noncomputable def m2 : Nat := (sunMask% ["g3600/"])
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := certificateQuadGeo6R11NegYMask2
private noncomputable def m5 : Nat := (sunMask% ["g3600/"])
private noncomputable def m6 : Nat := (sunMask% ["g3600/"])
private noncomputable def m7 : Nat := (sunMask% ["g3600/"])
private noncomputable def m8 : Nat := certificateQuadGeo6R11NegYMask3
private noncomputable def m9 : Nat := certificateQuadGeo6R11NegYMask4
private noncomputable def m10 : Nat := certificateQuadGeo6R11NegYMask5
private noncomputable def m11 : Nat := (sunMask% ["g3600/"])
private noncomputable def m12 : Nat := certificateQuadGeo6R11NegYMask6
private noncomputable def m13 : Nat := certificateQuadGeo6R11NegYMask7
private noncomputable def m14 : Nat := (sunMask% ["g3600/"])
private noncomputable def m15 : Nat := certificateQuadGeo6R11NegYMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo6R11NegYMask9
private noncomputable def m16 : Nat := certificateQuadGeo6R11NegYMask10
private noncomputable def m16c0 : Nat := certificateQuadGeo6R11NegYMask11
private noncomputable def m17 : Nat := certificateQuadGeo6R11NegYMask12
private noncomputable def m18 : Nat := certificateQuadGeo6R11NegYMask13
private noncomputable def m19 : Nat := certificateQuadGeo6R11NegYMask14
private noncomputable def m20 : Nat := certificateQuadGeo6R11NegYMask15
private noncomputable def m21 : Nat := certificateQuadGeo6R11NegYMask16
private noncomputable def m21c0 : Nat := certificateQuadGeo6R11NegYMask17
private noncomputable def m22 : Nat := certificateQuadGeo6R11NegYMask18
private noncomputable def m23 : Nat := certificateQuadGeo6R11NegYMask19
private noncomputable def m24 : Nat := certificateQuadGeo6R11NegYMask20
private noncomputable def m25 : Nat := certificateQuadGeo6R11NegYMask21
private noncomputable def m26 : Nat := certificateQuadGeo6R11NegYMask22
private noncomputable def m27 : Nat := certificateQuadGeo6R11NegYMask23
private noncomputable def m28 : Nat := certificateQuadGeo6R11NegYMask24
private noncomputable def m29 : Nat := certificateQuadGeo6R11NegYMask25
private noncomputable def m30 : Nat := certificateQuadGeo6R11NegYMask26
private noncomputable def m31 : Nat := certificateQuadGeo6R11NegYMask27
private noncomputable def m32 : Nat := certificateQuadGeo6R11NegYMask28
private noncomputable def m33 : Nat := certificateQuadGeo6R11NegYMask29
private noncomputable def m34 : Nat := certificateQuadGeo6R11NegYMask30
private noncomputable def m35 : Nat := certificateQuadGeo6R11NegYMask31
private noncomputable def m36 : Nat := certificateQuadGeo6R11NegYMask32
private noncomputable def m36c0 : Nat := certificateQuadGeo6R11NegYMask33
private noncomputable def m37 : Nat := certificateQuadGeo6R11NegYMask34
private noncomputable def m38 : Nat := certificateQuadGeo6R11NegYMask35
private noncomputable def m39 : Nat := certificateQuadGeo6R11NegYMask36
private noncomputable def m40 : Nat := certificateQuadGeo6R11NegYMask37
private noncomputable def m41 : Nat := certificateQuadGeo6R11NegYMask38
private noncomputable def m42 : Nat := certificateQuadGeo6R11NegYMask39
private noncomputable def m43 : Nat := certificateQuadGeo6R11NegYMask40
private noncomputable def m44 : Nat := certificateQuadGeo6R11NegYMask41
private noncomputable def m45 : Nat := certificateQuadGeo6R11NegYMask42
private noncomputable def m46 : Nat := certificateQuadGeo6R11NegYMask43
private noncomputable def m47 : Nat := certificateQuadGeo6R11NegYMask44
private noncomputable def m48 : Nat := certificateQuadGeo6R11NegYMask45
private noncomputable def m49 : Nat := certificateQuadGeo6R11NegYMask46
private noncomputable def m50 : Nat := certificateQuadGeo6R11NegYMask47
private noncomputable def m51 : Nat := certificateQuadGeo6R11NegYMask48
private noncomputable def m52 : Nat := certificateQuadGeo6R11NegYMask49
private noncomputable def m53 : Nat := certificateQuadGeo6R11NegYMask50
private noncomputable def m54 : Nat := certificateQuadGeo6R11NegYMask51
private noncomputable def m55 : Nat := certificateQuadGeo6R11NegYMask52
private noncomputable def m56 : Nat := certificateQuadGeo6R11NegYMask53

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [37183, 80196, 82035, 49497, 27918, 30958, 54858, 48154, 100623, 63153, 285, 38283, 28109,
    98417, 75552, 151905, 75840, 235649, 9303, 224836, 82096, 49519, 29888, 109525, 54975, 63232,
    31020, 127026, 31049, 104149, 28030, 52543, 98432, 63336, 80254, 9403, 23000, 37212, 63321,
    50876, 119709, 37244, 114058, 85328, 37580, 206, 242701, 37225, 236153, 313289, 50833, 275239,
    170034, 170119, 109594, 232539, 52776, 188593, 137186, 75957, 111857, 77197, 27865, 56683,
    114174, 100867, 114351, 104368, 23048, 50287, 309622, 35704, 37901, 35612, 99619, 1434, 63835,
    109743, 127484, 170207, 279051, 82367, 296429, 111590, 55550, 28112, 104396, 109723, 100826,
    230894, 38738, 206304, 214371, 206087, 161256, 31499, 64474, 41173, 170209, 50323, 88924,
    37960, 64746, 114150, 82245, 35329, 35691, 55401, 24260, 64690, 35825, 35574, 83565, 109674,
    117816, 99605, 64678, 170354, 38599, 100790, 55598, 261698, 112010, 55369, 136201, 100809,
    112038, 86326, 51285, 31290, 114134, 80491, 114277, 101446, 98773, 98803, 100583, 65736,
    147451, 114323, 122872, 114259, 99648, 121204, 51708, 104928, 80821, 49670, 238274, 49615,
    92595, 114214, 51738, 112357, 114304, 114236, 78014, 237287, 190127, 172876, 50372, 30244,
    134990, 201621, 41710, 101584, 101601, 114240, 175706, 109811, 104715, 111182, 11390, 1384,
    80742, 55917, 101409, 134148, 104822, 42065, 249079, 2076, 230025, 322980, 202491, 11720,
    49934, 65957, 188966, 37920, 65473, 240283, 57882, 336785, 112393, 42368, 185368, 132296,
    104956, 98607, 41237, 41196, 120430, 76352, 23261, 213721, 83643, 80639, 232658, 197910,
    82436, 215500, 2700, 33726, 258734, 57056, 201464, 50390, 112606, 114490, 13325, 226878,
    189119, 114527, 51904, 145895, 51949, 114543, 209309, 202664, 226424, 58801, 248978, 57360,
    105423, 114544, 36055, 93863, 221825, 205680, 306221, 211857, 114620, 114627, 101331, 51562,
    4644, 57500, 219854, 216196, 111334, 66242, 68157, 114746, 114773, 156338, 13737, 211383,
    77627, 36447, 93280, 114822, 253122, 89084, 222075, 115477, 81547, 91143, 202629, 24964,
    114970, 136660, 115610, 186119, 93470, 55933, 25438, 58716, 238065, 105109, 135013, 279300,
    112441, 337511, 101642, 241298, 306205, 114467, 111676, 147549, 110022, 137848, 101667,
    106062, 86351, 112635, 114505, 207437, 115146, 32349, 110052, 223672, 237188, 13416, 243597,
    240411, 110138, 258661, 102477, 15403, 66140, 58366, 112694, 98981, 88719, 154187, 276396,
    118295, 122340, 32408, 101318, 93200, 253393, 122999, 223698, 132452, 115279, 115302, 4619,
    57513, 195476, 115321, 230098, 112825, 253255, 66158, 115333, 111317, 42743, 115385, 145713,
    232183, 223751, 144562, 110281, 230011, 24121, 131226, 297676, 171551, 42841, 93998, 114812,
    89030, 81518, 114860, 122749, 226945, 92462, 110314, 86463, 93369, 81022, 13937, 200964,
    114921, 3088, 235720, 35051, 66399, 294744, 251176, 59142, 192224, 52148, 82493, 111651,
    306167, 37389, 102973, 185629, 57210, 114426, 319138, 101253, 248950, 13292, 181572, 290602,
    115205, 66860, 232717, 3627, 36323, 279836, 57349, 112709, 93807, 3762, 114563, 161700,
    238119, 48749, 3841, 115290, 209333, 252935, 66946, 114666, 222487, 115375, 211988, 3016,
    67068, 4205, 115397, 253107, 93254, 207304, 226701, 238254, 122669, 156456, 123294, 114928,
    115526, 132577, 300250, 206405, 68377, 128603, 106819, 213774, 161848, 14110, 4283, 82729,
    324686, 100426, 319269, 262742, 249541, 156734, 295195, 115791, 115797, 69253, 115845, 115866,
    94403]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [344038, 119316, 4966, 115939, 32668, 223821, 358700, 15872, 100458, 15931, 107175, 300689,
    204094, 139499, 201024, 116086, 116096, 342059, 5156, 276602, 69669, 178052, 116121, 343067,
    116144, 116172, 343088, 116214, 116249, 116266, 107251, 270399, 116314, 116326, 278782,
    116339, 116358, 285695, 52209, 113173, 49800, 307732, 111402, 216544, 148865, 256974, 263719,
    110575, 183988, 310545, 216649, 70159, 116557, 116570, 139713, 222859, 116652, 116656, 116682,
    300817, 139780, 149028, 116703, 356879, 94572, 209504, 273313, 198717, 294125, 208178, 111413,
    116805, 110681, 268029, 91248, 116841, 116863, 320817, 309019, 44552, 116867, 359095, 81733,
    186674, 116915, 281531, 342385, 116947, 208258, 200467, 116960, 274792, 116991, 113289,
    103096, 257991, 117014, 99856, 101996, 94902, 26254, 343323, 96060, 187418, 201872, 135707,
    150435, 349067, 296706, 302943, 289856, 271943, 223044, 231549, 334992, 315750, 249934, 60822,
    179489, 60865, 274009, 125064, 360236, 179595, 274044, 72944, 360422, 342773, 250411, 314192,
    351135, 362723, 354107, 277226, 217968, 306798, 199061, 8245, 61334, 284747, 205961, 298725,
    46604, 264451, 218055, 202348, 228951, 161533, 343438, 267146, 278296, 158562, 245717, 292290,
    322594, 360444, 316611, 316637, 292358, 316854, 54509, 324634, 298917, 73335, 187559, 252139,
    189677, 308317, 343470, 218258, 141531, 317034, 330761, 230779, 158716, 248401, 172405,
    239603, 255121, 280995, 61551, 306887, 321157, 61652, 331293, 61814, 296072, 221199, 73692,
    236999, 281165, 213244, 260228, 61949, 61960, 224750, 343489, 343511, 97485, 294975, 337841,
    117098, 102489, 343524, 261185, 73954, 117152, 117183, 326194, 117225, 188059, 117247, 359759,
    205400, 188152, 99450, 20704, 356528, 326996, 117311, 142195, 310385, 97786, 343592, 117331,
    288610, 250174, 74384, 110921, 117404, 307084, 246446, 135931, 278360, 108675, 108705, 113999,
    117445, 342644, 277751, 321330, 117509, 117526, 277802, 299284, 337431, 327364, 98013, 308546,
    142701, 313339, 50615, 286785, 117587, 205995, 75105, 100569, 293044, 191263, 342965, 126846,
    151827, 299364, 209014, 359684, 117658, 142885, 117669, 339724, 117692, 339746, 310738,
    343681, 342226, 117759, 62969, 30914, 343710]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9064]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 30 m2 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9064]
private theorem eq3 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, -4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [40262, 50684, 54786, 40785, 40840, 246909, 27783, 50796, 54917, 214702, 235639, 63274, 22498,
    50803, 75823, 200153, 9323, 31410, 9539, 111529, 37326, 102399, 85374, 9442, 127196, 52752,
    109568, 518, 48302, 9819, 104211, 151941, 185089, 9415, 22599, 200163, 104485, 75714, 27952,
    29861, 75834, 1299, 10203, 55849, 10066, 98456, 235966, 23840, 1171, 41397, 164205, 109695,
    134646, 63280, 160494, 111564, 143112, 221476, 112101, 181313, 35646, 91833, 98483, 55567,
    101080, 257063, 48320, 64584, 323352, 190021, 184859, 297, 113818, 80386, 10429, 249224,
    117862, 83336, 88931, 104575, 30068, 146753, 757, 302232, 88446, 175598, 104643, 65215, 39220,
    112160, 43264, 88872, 2134, 56211, 28050, 30160, 76423, 55760, 63848, 23929, 23140, 104405,
    64290, 88453, 111928, 118006, 82395, 109929, 103552, 31738, 348186, 252850, 54634, 40413,
    160920, 63934, 215167, 102528, 76459, 117849, 265339, 11491, 197287, 226186, 89663, 117945,
    24345, 56861, 65873, 137500, 188782, 57777, 92805, 66013, 11345, 186153, 98885, 156129, 43296,
    242056, 112947, 1537, 91901, 76229, 23868, 30196, 91741, 52965, 54578, 225698, 137592, 88952,
    92095, 93573, 290941, 102846, 81271, 80479, 215485, 231214, 11399, 25409, 37366, 274509,
    58152, 99766, 85475, 101734, 226581, 122273, 106142, 156205, 38035, 32391, 106261, 58986,
    37737, 122366, 42604, 253063, 54164, 105498, 48601, 68658, 289210, 12708, 42710, 4094, 52073,
    263101, 115424, 78664, 106629, 41980, 77044, 165894, 159633, 283070, 315144, 3201, 63995,
    23908, 77219, 235750, 102435, 112543, 58060, 92944, 211314, 189096, 163103, 257607, 115177,
    185682, 235060, 118218, 235121, 243800, 99686, 103631, 105429, 93782, 202618, 15421, 138212,
    36380, 66908, 110173, 177579, 52838, 252957, 43538, 326529, 177597, 91111, 118087, 235833,
    243816, 68042, 112838, 118367, 13723, 110262, 78567, 143262, 67099, 215571, 173900, 51610,
    13805, 156609, 66299, 170905, 84340, 78685, 123233, 67352, 77737, 105718, 257405, 105775,
    115506, 202266, 77789, 106800, 165094, 128631, 118437, 99797, 59082, 14123, 82478, 105871,
    118153, 113044, 30310, 272972, 112510, 118489, 329331, 115753, 110390, 327610, 291176, 347422,
    296938, 320680, 115872, 107107, 331355, 359719, 69652, 107215, 113145, 259120, 69776, 178139,
    285630, 257709, 113946, 107369, 192919, 319399, 241012, 313421, 273252, 238686, 94634, 44528,
    36651, 263997, 101982, 113249, 44604, 113302, 5933, 329429, 293330, 135655, 163891, 135717,
    60552, 18738, 124900, 234085, 60635, 326372, 269040, 363669, 358851, 36840, 158411, 61197,
    125244, 8401, 279508, 330063, 306818, 332727, 81924, 152628, 362751, 300023, 53778, 73297,
    351536, 189683, 52364, 325132, 277500, 239616, 174927, 292528, 8863, 136430, 246026, 175050,
    199353, 107929, 107952, 249054, 62383, 99880, 108195, 208793, 108346, 287055, 62525, 108629,
    126391, 118792, 74623, 21322, 302448, 255648, 363333, 260594, 21661, 47733, 319883, 109242,
    102323, 109286, 144114, 118858, 210601, 98353]
private theorem eq4 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -4, 1) (1, 0, 1) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [9066]
private theorem eq5 : m4 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, -8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [9066]
private theorem eq6 : m4 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, -8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [9066]
private theorem eq7 : m4 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 20 30 m7 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [27443, 80338, 49457, 34164, 29919, 31006, 40854, 34764, 143032, 113753, 35301, 103766, 27708,
    31135, 49598, 104227, 164405, 40948, 351, 50880, 55706, 104422, 55167, 234878, 265796, 76440,
    31644, 48275, 118880, 50229, 10283, 76136, 144737, 37976, 55528, 34880, 374, 9999, 234817,
    50995, 22903, 56008, 209809, 933, 249275, 309695, 66500, 77347, 1655, 57646, 185204, 100953,
    81048, 41261, 76414, 112125, 35619, 109746, 10730, 82503, 64607, 66495, 272844, 92197, 10835,
    56044, 53031, 117995, 181368, 111907, 49872, 114099, 86888, 80506, 10534, 232648, 41498,
    156050, 104981, 101462, 3317, 2006, 30406, 130452, 258883, 170714, 11787, 121437, 200322,
    3748, 128397, 42635, 225794, 93443, 219473, 37261, 33850, 53949, 28714, 51695, 55727, 136962,
    100971, 173195, 104556, 164008, 76147, 170229, 182998, 64713, 325885, 290403, 51782, 56886,
    251734, 51835, 232164, 184193, 118069, 258561, 127517, 316760, 25447, 32275, 275843, 119136,
    2739, 101704, 39425, 110068, 118226, 118244, 191934, 57436, 119171, 85649, 3875, 49720,
    114642, 14738, 68055, 220220, 41865, 12700, 119276, 185378, 35020, 106712, 122769, 106742,
    12907, 3171, 100080, 81626, 103643, 188836, 14177, 43081, 250854, 341032, 4857, 296696,
    309408, 300660, 212247, 16583, 87876, 154656, 182171, 186594, 90699, 203388, 72703, 349611,
    96236, 204876, 60770, 338869, 345276, 8283, 86620, 358224, 237829, 62052, 337864, 20368,
    342600, 180401, 274354, 250121, 172482, 109062, 321942, 343826, 269848]
private theorem eq8 : m4 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [50684, 27443, 54786, 37306, 40785, 67, 40840, 49457, 246909, 27783, 104121, 31006, 129885,
    202227, 214702, 27708, 235639, 143032, 31410, 224046, 103766, 50213, 111642, 31135, 49598,
    75919, 9539, 104227, 55167, 41011, 9442, 127196, 85374, 27952, 9819, 109568, 151941, 37261,
    226087, 200163, 50880, 234878, 48285, 29861, 33850, 297, 22599, 236173, 63766, 104422, 234817,
    265796, 48394, 104967, 10203, 30160, 221476, 57646, 185204, 28157, 100971, 56069, 76399,
    86888, 109746, 76147, 144737, 302532, 183515, 91833, 119061, 41141, 27939, 55706, 101080,
    23840, 88939, 104575, 112101, 76414, 109695, 98487, 55567, 113810, 56186, 209809, 112125,
    35619, 64584, 86038, 80589, 202254, 39220, 50995, 1655, 56211, 81048, 76440, 242209, 257063,
    56044, 55760, 76136, 64290, 127592, 64607, 31534, 10316, 51751, 65226, 77347, 92205, 197980,
    54634, 2132, 136962, 202463, 23908, 181368, 48320, 49872, 195259, 225698, 64713, 265339,
    34346, 104981, 82395, 109929, 137490, 103552, 166757, 48680, 316760, 85515, 82291, 160920,
    50942, 76229, 63995, 104556, 104407, 100247, 114099, 98638, 82525, 173330, 325885, 101462,
    226186, 24345, 50339, 118034, 76904, 165364, 2642, 30406, 3560, 165435, 166203, 98716, 87244,
    105043, 184193, 43264, 197469, 186145, 263272, 257607, 119162, 231774, 209280, 235095, 110068,
    122273, 235799, 87516, 102252, 32391, 211329, 2904, 14738, 105498, 52104, 87628, 132133,
    48893, 211940, 115424, 106640, 122769, 132568, 13954, 237332, 12907, 159633, 81626, 93443,
    88582, 28729, 1537, 51695, 55727, 91901, 99697, 91741, 54578, 196383, 77249, 156050, 3511,
    137790, 127517, 200322, 37366, 12567, 25455, 32275, 105963, 25515, 119136, 136267, 92944,
    234923, 25598, 207274, 77519, 93046, 138085, 77548, 189096, 2739, 132408, 85475, 163103,
    101704, 39425, 42451, 39446, 52585, 118226, 32012, 235121, 106144, 191934, 15421, 138212,
    36380, 57436, 119171, 101775, 128397, 85649, 110173, 84237, 84241, 130083, 265394, 252957,
    93221, 114642, 132484, 42635, 48601, 309521, 101818, 68055, 220220, 41865, 12700, 119276,
    13727, 138318, 297649, 52073, 68181, 33786, 81477, 51610, 185378, 123175, 99000, 284872,
    67352, 77737, 216097, 105775, 106742, 171709, 100074, 25911, 202266, 106808, 209839, 99799,
    59082, 14123, 283070, 105871, 14177, 43081, 250854, 348557, 349874, 115753, 110390, 341032,
    4857, 300660, 320680, 263525, 204007, 287396, 99141, 341076, 209800, 359719, 113143, 335553,
    119375, 107353, 182070, 304126, 201817, 16583, 87876, 337806, 118612, 100471, 332013, 94634,
    186594, 102288, 119018, 94728, 113249, 94748, 149447, 99843, 70677, 107760, 227992, 306731,
    293330, 155155, 96124, 72703, 359565, 212868, 234085, 96236, 358381, 60639, 204876, 60672,
    18817, 314689, 60770, 311459, 338869, 282022, 158411, 61197, 362521, 61266, 204948, 218003,
    168578, 8283, 49172, 277293, 332727, 364185, 88061, 150801, 86620, 53782, 73297, 294565,
    96940, 205104, 332193, 258341, 172424, 88080, 234246, 174927, 292528, 234300, 8874, 333166,
    305887, 141814, 324782, 349742, 199289, 337864, 199353, 208739, 107952, 342600, 99882, 108195,
    250121, 208793, 108346, 108430, 111439, 324125, 119456, 113481, 301492, 108629, 62718, 265005,
    199913, 299269, 229805, 349799, 99487, 321942, 210601, 102182, 230618]
private theorem eq9 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -4, 3) (1, 0, 1) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [13, 27471, 40262, 80338, 123, 63126, 91391, 37193, 40875, 100678, 41006, 318449, 176296, 22485,
    85425, 37312, 158914, 31353, 948, 84054, 82309, 28050, 175470, 134610, 23929, 1299, 10066,
    51050, 10730, 64881, 226319, 65938, 166189, 86775, 75718, 50229, 88872, 85861, 119728, 164008,
    81087, 261630, 65827, 106712, 129412, 80318, 36120, 249240, 82348, 91786, 10095, 34464, 83442,
    88453, 30068, 231722, 80646, 99968, 65246, 30378, 238292, 92330, 128320, 32029, 183303, 88515,
    98736, 295108, 112736, 43530, 3869, 42573, 198061, 82659, 287346, 166628, 128631, 57574,
    113061, 211110, 311134, 207692, 198385, 99125, 174167, 210659, 193115, 263997, 124900, 212919,
    331365, 354521, 61168, 349241, 325132, 50065, 305964]
private theorem eq10 : m9 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, -8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9066]
private theorem eq11 : m9 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, -8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [27471, 40262, 80338, 29919, 75823, 22485, 9323, 518, 63450, 176296, 34442, 50803, 102399,
    80386, 56008, 200153, 30015, 111564, 1171, 55849, 111531, 50229, 9434, 1299, 35646, 351,
    28050, 10835, 83336, 10066, 164008, 51050, 82177, 51199, 170714, 31738, 42341, 53949, 103499,
    117995, 10095, 10730, 146753, 323352, 88952, 272844, 2084, 258883, 51782, 121437, 12405,
    231214, 112191, 226581, 78664, 106712, 166667, 98456, 374, 40413, 143112, 10283, 160526,
    10681, 170229, 77219, 3317, 2008, 31561, 118069, 258561, 203738, 222382, 177310, 237325,
    101734, 118244, 93159, 98736, 38035, 43530, 343969, 122471, 67099, 170905, 84340, 24876,
    35020, 123233, 195406, 105718, 112938, 3171, 100080, 3201, 113061, 227163, 69342, 347422,
    309408, 198399, 174167, 319399, 327277, 329143, 238686, 263997, 259357, 349611, 124900, 79580,
    46628, 279508, 135805, 325132, 277500, 237829, 62052, 180401, 210558, 255362, 110873, 172482,
    260594, 109062, 88247, 269848]
private theorem eq12 : m9 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [230804, 27471, 261383, 75451, 22299, 91391, 113751, 27686, 100695, 22485, 41006, 100643,
    100678, 242867, 85425, 176296, 63450, 100726, 30015, 37312, 34442, 200153, 50803, 1014, 80386,
    51113, 249240, 159118, 50229, 51654, 84054, 27733, 10835, 23928, 164008, 51050, 10730, 31353,
    202572, 129412, 34739, 86275, 103499, 75895, 64199, 10095, 54006, 137262, 160526, 23948,
    134904, 35867, 87126, 99968, 3317, 210059, 65827, 166189, 11794, 42341, 112191, 112736, 81001,
    106712, 63297, 53949, 40413, 10283, 34464, 10681, 64763, 80646, 165988, 2008, 30378, 293827,
    65920, 56532, 105039, 118069, 231214, 203738, 226813, 177310, 237325, 2757, 39491, 32031,
    105353, 183303, 78348, 118244, 88515, 106229, 165625, 94202, 50467, 43530, 166429, 13697,
    111347, 24876, 195406, 166628, 113061, 69342, 198385, 99125, 297966, 210659, 238686, 342551,
    124900, 212919, 198909, 61168, 295925, 46628, 294451, 237829, 305964, 210559, 111471, 109062,
    88247]
private theorem eq13 : m9 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [9066]
private theorem eq14 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -2, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [50684, 37191, 50202, 219399, 34164, 49457, 49501, 27918, 163201, 50719, 48192, 22419, 131336,
    100623, 85346, 50796, 222134, 143032, 52720, 75840, 113753, 29919, 50740, 214702, 264, 9323,
    75689, 52944, 169972, 111882, 9415, 31410, 63396, 54911, 34773, 104149, 127196, 297, 185062,
    31438, 83413, 152866, 9842, 164405, 109609, 35282, 153545, 224018, 263172, 170085, 200163,
    151941, 185103, 226008, 518, 234819, 267248, 265233, 109594, 30021, 104227, 219514, 9782,
    25078, 170991, 159328, 112080, 27865, 64690, 109640, 181387, 184576, 76113, 53031, 170377,
    88939, 184601, 181321, 979, 55688, 37960, 64111, 63781, 55643, 104430, 111129, 23477, 103518,
    111928, 104283, 102217, 29941, 112021, 160580, 104386, 1309, 170525, 1525, 10709, 161223,
    151967, 261698, 170213, 103919, 101107, 249224, 164716, 1318, 175435, 252647, 76856, 170324,
    159319, 136963, 22903, 1207, 10203, 76229, 41237, 1152, 30196, 111142, 237739, 35619, 64056,
    164553, 276305, 83396, 689, 302512, 35691, 104533, 41261, 100243, 111907, 50318, 35612, 1289,
    104253, 146788, 316189, 24262, 100826, 80491, 160920, 155867, 39194, 173730, 82413, 226233,
    173708, 35885, 155816, 206336, 251125, 25107, 184156, 41529, 175598, 42067, 102846, 196267,
    1834, 56246, 166048, 147238, 307386, 185251, 266342, 28208, 120769, 171181, 207113, 135074,
    41647, 1920, 87396, 120800, 24015, 224344, 173489, 81316, 185590, 12420, 220152, 12459, 36212,
    132300, 265339, 185853, 1738, 155322, 210608, 92095, 82395, 66488, 165257, 117937, 53071,
    109929, 42085, 171082, 100295, 170585, 25150, 90014, 231433, 121927, 34385, 303405, 90036,
    337693, 185509, 2531, 252717, 215481, 11639, 3452, 258883, 51782, 34964, 170714, 188964,
    56442, 92231, 53124, 112153, 24060, 197733, 258561, 243179, 173516, 210039, 121204, 24079,
    144972, 25488, 39016, 247204, 248950, 137848, 190267, 102743, 267565, 33988, 291013, 4489,
    144029, 58317, 203805, 98960, 165833, 123233, 195401, 225794, 12862, 177661, 160494, 77988,
    1805, 25125, 242006, 165353, 2006, 190127, 170451, 164931, 92149, 81236, 170693, 51430, 39220,
    57777, 262164, 3511, 181435, 265368, 32254, 286850, 251734, 188803, 153592, 236291, 166182,
    87409, 221576, 87211, 81335, 258652, 80957, 318881, 181455, 275843, 289235, 185641, 253007,
    251064, 58035, 247504, 92293, 231498, 230075, 3571, 43807, 118194, 185682, 235060, 147931,
    39415, 98936, 186056, 105331, 138520, 181589, 106118, 14515, 52593, 112464, 357029, 106142,
    93192, 276499, 90196, 52005, 183330, 84241, 3875, 138898, 105509, 105529, 68104, 171442,
    159267, 122438, 25748, 106489, 156356, 51610, 252474, 78637, 226668, 341683, 190312, 35020,
    165863, 42965, 112927, 222075, 24885, 136331, 165894, 290491, 200995, 310533, 186101, 251089,
    59096, 93439, 136660, 99078, 170969, 147748, 25226, 25250, 30111, 11720, 173778, 101204,
    242126, 12567, 215740, 105932, 90157, 267468, 58056, 112441, 337511, 13240, 226996, 112591,
    176861, 101680, 181574, 257607, 66811, 83863, 250322, 153799, 153336, 106099, 100407, 279836,
    93767, 300651, 92407, 58351, 67789, 38035, 234949, 13494, 112729, 24592, 226454, 253046,
    209146, 87561, 84270, 93227, 119245, 156242, 42604, 309521, 68082, 38894, 313067, 118304,
    173574, 106405, 106428, 39609, 138705, 53203, 273020, 177061, 48865, 4205, 308865, 270217,
    25789, 215592, 173295, 14956, 242056, 173604, 175828, 77756, 171705, 189957, 67409, 102558,
    155988, 332856, 127938, 24177, 202640, 313038, 127953, 347637, 271259, 3194]
private theorem eq15c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [181897, 105879, 314811, 284216, 135159, 101667, 226893, 105283, 99766, 176885, 188821, 243785,
    201670, 171315, 253028, 54159, 93841, 166803, 175769, 220201, 221845, 52838, 114664, 177006,
    106355, 4045, 112858, 42710, 114697, 3016, 219901, 115385, 138318, 220260, 170470, 226652,
    166932, 278606, 13805, 99000, 166517, 225168, 68838, 68349, 160670, 181619, 183560, 30549,
    166671, 49746, 181850, 43048, 24196, 327552, 340999, 69088, 341022, 258980, 106928, 341032,
    238449, 305044, 328745, 227163, 184724, 52165, 342767, 181938, 274543, 296938, 320680, 340631,
    186394, 214463, 271363, 361555, 285493, 267809, 296984, 341910, 139499, 339195, 276571,
    297854, 69654, 276602, 256411, 357717, 224929, 201788, 54701, 321518, 53570, 107325, 182009,
    278066, 116428, 320186, 259271, 359391, 262410, 222829, 107385, 174166, 116570, 118591,
    350083, 116584, 116592, 211558, 5679, 178320, 298003, 175945, 149099, 341095, 341112, 248831,
    227712, 347709, 216832, 113224, 99174, 91248, 225266, 341131, 341144, 178529, 214167, 331882,
    100521, 107760, 322275, 363011, 129734, 278926, 17207, 79201, 79217, 79246, 59316, 295514,
    345669, 182259, 143485, 285721, 264118, 291571, 291621, 340344, 341230, 217112, 310920,
    193271, 327730, 39788, 40593, 348399, 268134, 323074, 189466, 6092, 259388, 287178, 338707,
    341240, 244847, 44868, 351029, 186963, 309546, 213914, 327930, 268270, 186998, 268296, 304274,
    123671, 322317, 59789, 87949, 87966, 224595, 327773, 149752, 45337, 280326, 325718, 340364,
    360665, 306589, 358673, 228313, 140367, 220762, 178930, 289611, 209712, 145633, 354931,
    167904, 326079, 17848, 220826, 149908, 298314, 174473, 356693, 352586, 182421, 7292, 26477,
    268484, 310012, 45756, 343260, 270731, 225437, 172150, 272696, 283485, 18099, 307992, 337666,
    271816, 245018, 150136, 217670, 140689, 302121, 285942, 320989, 288126, 289100, 239228,
    150199, 45897, 341320, 239257, 361328, 290528, 315634, 328921, 99353, 328938, 262229, 60040,
    341329, 248052, 18248, 46060, 301155, 103240, 204759, 245263, 341371, 310999, 237462, 314125,
    146266, 259817, 347859, 168483, 206875, 338809, 338828, 158190, 293330, 124734, 314563,
    289846, 321031, 295814, 233918, 18600, 194107, 273908, 292167, 212859, 184074, 294345, 196482,
    268966, 18721, 187546, 214397, 302954, 317753, 230940, 223044, 124923, 326131, 334985, 96344,
    231549, 96363, 308123, 364429, 343378, 232049, 96439, 60942, 128958, 259999, 7948, 39904,
    359837, 141137, 60991, 274684, 274044, 260019, 204909, 141160, 36840, 331365, 96504, 310198,
    8110, 8204, 224626, 61187, 286180, 284789, 299958, 30727, 333327, 254872, 46634, 96794,
    361664, 290392, 189683, 52364, 218258, 133089, 325114, 330761, 344279, 125800, 269343, 158716,
    191500, 361225, 47152, 317223, 269438, 191097, 334163, 117077, 133204, 62098, 187999, 199378,
    113349, 343561, 107952, 107992, 188059, 180340, 255311, 262988, 341403, 260332, 342600, 62367,
    191531, 282308, 231121, 194548, 108186, 20749, 255362, 318051, 108246, 360005, 326242, 118738,
    108346, 205872, 255399, 182833, 182876, 274734, 229670, 21338, 126472, 267244, 349024, 47625,
    52682, 331137, 288857, 199769, 136031, 341437, 213555, 337618, 349101, 200728, 260640, 359858,
    242108, 353667, 169687, 109155, 113580, 319899, 47942, 341464, 312619, 246795, 175312, 281648,
    206176, 263146, 362213, 117703, 314465, 129374, 344995, 169898, 169904, 98334, 297172, 98350,
    133602, 322921, 27413, 275696, 310519, 113734]
private theorem eq15c450 : m15c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16c0 : List Nat :=
  [40262, 9142, 9166, 91368, 63153, 80225, 170067, 214834, 30958, 170263, 80530, 209100, 89214,
    75803, 35309, 63274, 54975, 200153, 28109, 98432, 111529, 49505, 63336, 98456, 206, 214948,
    75823, 37251, 55211, 275239, 91644, 176297, 63551, 313289, 99596, 100933, 111865, 158968,
    175638, 83252, 98471, 319, 91540, 181292, 27874, 351, 52776, 101080, 101423, 28050, 114174,
    63995, 103413, 31049, 104211, 188597, 80386, 91901, 136903, 127371, 23175, 127249, 164764,
    103499, 28714, 48378, 102528, 89579, 234885, 89358, 136217, 28438, 225907, 86971, 170342,
    82503, 37976, 117847, 40854, 55338, 112240, 56008, 143112, 129477, 279284, 10340, 112010,
    1468, 114150, 309380, 131783, 35646, 91833, 206327, 104485, 76423, 109695, 164502, 243095,
    146753, 31670, 88446, 10429, 1229, 117862, 55760, 10694, 164491, 170229, 98483, 104298, 51199,
    114236, 220011, 90031, 104715, 100811, 1571, 104525, 100953, 98607, 91741, 54578, 164008,
    41173, 173167, 102583, 92064, 33917, 238209, 171108, 128033, 256266, 54093, 101577, 130452,
    188959, 50372, 92805, 202586, 186153, 58373, 112938, 112947, 120728, 41196, 35574, 88952,
    137646, 282537, 243134, 51738, 197287, 235025, 231191, 28882, 100373, 82595, 146948, 258713,
    215679, 121313, 137500, 51835, 252327, 109847, 112202, 252850, 25409, 37366, 58721, 93668,
    14311, 34919, 163103, 252915, 106070, 236315, 68520, 4533, 102477, 118096, 4031, 341885,
    147743, 77040, 106768, 1638, 1648, 104928, 111564, 1171, 104575, 10066, 83565, 176340, 30068,
    2187, 102797, 89663, 211796, 232414, 120752, 343855, 101532, 137681, 197923, 28928, 2084,
    203673, 56909, 222277, 52802, 231214, 127517, 112160, 251775, 14239, 207415, 92979, 176521,
    25605, 156129, 14355, 241327, 263283, 196827, 66860, 99686, 103631, 83880, 231804, 138212,
    66908, 85651, 252957, 326529, 37737, 68686, 112825, 4146, 42841, 39627, 198079, 165818,
    309393, 170905, 190331, 115424, 78685, 41980, 257405, 106712, 171686, 132577, 35051, 165934,
    84025, 290416, 121885, 3171, 99797, 315144, 105871, 23868, 83336, 207008, 226186, 263306,
    35933, 183056, 32227, 56861, 134990, 173442, 51475, 11345, 30262, 197469, 112543, 163563,
    39371, 13225, 185983, 13340, 112608, 112633, 294977, 122203, 105302, 192301, 230914, 101734,
    226581, 210637, 235121, 110119, 57349, 98981, 112709, 67815, 271316, 106206, 15451, 52021,
    115302, 42533, 58986, 39531, 119230, 206638, 138934, 14738, 105498, 3958, 2951, 111281,
    118333, 111302, 230124, 14812, 114740, 106533, 266134, 66299, 165798, 84340, 114860, 67329,
    287367, 105718, 105731, 114895, 35029, 115506, 43737, 57526, 77789, 68369, 105813, 24171,
    210140, 42012, 39121, 25000, 43030, 283041, 30301, 329331, 295195, 294045, 159860, 291199,
    87709, 207776, 354874, 333799, 342818, 15931, 43990, 340806, 223841, 90567, 263640, 107215,
    116113, 174042, 184317, 116214, 307716, 69940, 113173, 335553, 206504, 302249, 161012, 253799,
    361519, 116652, 107475, 313421, 16733, 182171, 167395, 278121, 266773, 44513, 272619, 361861,
    270013, 328286, 353998, 182216, 184417, 356901, 113302, 5933, 247849, 70839, 241090, 95026,
    240586, 140065, 298180, 331524, 289366, 204446, 17446, 163855, 182327, 193283, 186928, 308811,
    271560, 295567, 267131, 302678, 71389, 297204, 343128, 6380, 294257, 328109, 283309, 26412,
    314039, 209743, 167931, 209909, 270717, 228466, 174501, 239202, 187167, 228584, 308027,
    172182, 95747, 158078, 245085, 262830, 160270, 72472, 289795, 310076, 153928, 60187, 286034,
    286061, 198865]
private theorem eq16c0 : m15 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -4, -1) (1, 0, 1)
  c16c0 = m16c0 := by decide +kernel
private noncomputable def c16c450 : List Nat :=
  [346309, 158250, 296706, 104069, 284305, 283694, 289856, 179415, 60635, 146285, 326372, 79603,
    150539, 335331, 60873, 274009, 358761, 89174, 199010, 314192, 330689, 150605, 345276, 61215,
    356821, 61455, 201952, 361157, 8401, 282221, 284375, 308269, 252414, 258341, 19893, 286405,
    223184, 102057, 286504, 107929, 307007, 151260, 126196, 246222, 250092, 231113, 281192,
    203101, 264823, 234610, 108415, 302375, 114009, 108852, 363333, 246613, 255669, 184979,
    361698, 169610, 342002, 52474, 209951, 172666, 316138, 336054, 278446, 109242, 201272, 342967,
    30899, 353283, 358393, 98285, 113696, 335210, 98312, 270930, 62995]
private theorem eq16c450 : m16c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -4, -1) (1, 0,
  1) c16c450 = m16 := by decide +kernel
private theorem eq16 : m15 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -4, -1) (1, 0, 1)
  (c16c0 ++ c16c450) = m16 := (fastChain eq16c0 eq16c450)
private noncomputable def c17 : List Nat :=
  [37183, 48154, 246909, 27783, 75552, 102348, 40840, 54858, 31033, 9303, 22530, 235639, 151905,
    37212, 50833, 63189, 109525, 170034, 50803, 34880, 40948, 50876, 214827, 80254, 113818,
    236153, 27837, 77947, 170354, 48275, 75714, 28413, 49598, 55097, 88872, 183530, 88920, 91851,
    48320, 296429, 76289, 303389, 64584, 10730, 35704, 130397, 146859, 293960, 136201, 99619,
    63835, 10283, 250450, 31623, 89977, 65215, 2300, 185915, 215706, 63321, 27751, 50229, 1596,
    51708, 23234, 91760, 37615, 1422, 23048, 76440, 1610, 64199, 188702, 76459, 190040, 197690,
    165194, 332941, 261726, 147303, 41671, 249090, 109943, 11901, 114259, 104892, 43264, 173812,
    138409, 77462, 58716, 145940, 122273, 36380, 87347, 106742, 243074, 56192, 219697, 104368,
    75834, 120430, 266914, 82367, 109743, 221476, 225698, 213721, 104643, 249079, 102635, 51223,
    200896, 185286, 66013, 11399, 81372, 77005, 99750, 198196, 114490, 13292, 181562, 114505,
    112645, 85475, 51904, 176588, 209309, 183296, 189167, 58801, 58366, 191934, 112694, 105449,
    3762, 145019, 43508, 197894, 262342, 122366, 130373, 111334, 110281, 77625, 171642, 15491,
    225199, 305272, 100080, 159633, 82729, 52150, 250854, 94332, 274896, 359470, 115872, 331355,
    204149, 107297, 110575, 361093, 116805, 349067, 248299, 259953, 179489, 319651, 252118, 8283,
    298797, 158562, 326182, 308317, 317034, 205185, 144084, 327958, 117311, 142193, 117331,
    260594, 277802, 109062, 293044, 336119, 324817, 343710, 109485]
private theorem eq17 : m16 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 20 30 m17 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [38261, 75378, 54782, 102200, 22357, 27783, 246909, 75908, 34759, 246941, 164287, 27751, 37653,
    22446, 54825, 54858, 151905, 131708, 63321, 54893, 31021, 170034, 63601, 55013, 99580, 30186,
    235948, 38419, 51708, 75714, 164462, 188702, 55442, 188652, 120202, 183832, 238, 64426, 10395,
    40948, 27771, 22621, 75834, 55679, 63835, 55097, 51661, 38587, 23048, 1234, 160508, 100867,
    170352, 23929, 56066, 303585, 35390, 305263, 81348, 63375, 51000, 34458, 1120, 52979, 164747,
    221476, 38936, 56092, 64643, 283016, 185915, 28967, 147303, 2735, 173802, 109943, 76981,
    43264, 198196, 57284, 3695, 1343, 31805, 51285, 80742, 91663, 56192, 51311, 127402, 76792,
    49658, 91851, 1610, 266914, 235666, 80663, 56783, 128061, 1919, 102635, 2667, 284854, 215706,
    185286, 11399, 127660, 81372, 77005, 122925, 93053, 114490, 176588, 122273, 189167, 99779,
    88534, 202618, 77625, 171642, 123212, 191783, 13986, 94101, 305272, 67507, 67547, 294223,
    186914, 274832, 187016, 124328, 235288, 174586, 217734, 254538, 295863, 335315, 323817,
    179489, 319651, 252118, 189679, 326182, 19793, 308317, 47124, 269440, 218646, 241496, 293511,
    113402, 189849, 336005, 202024, 117311, 113586, 256016, 335480]
private theorem eq18 : m16 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [221774, 102200, 52527, 22370, 40784, 75908, 172, 22530, 246941, 22446, 134808, 164329, 235933,
    23007, 37653, 34759, 27751, 91463, 102348, 30040, 170006, 170028, 164287, 214887, 63601, 245,
    27687, 31021, 501, 321822, 38587, 76289, 80354, 76592, 37615, 160508, 131714, 1234, 10055,
    155300, 35704, 183832, 54825, 214827, 50803, 22787, 31805, 91663, 56192, 127452, 30186,
    170352, 250450, 64392, 303389, 219559, 949, 9248, 1343, 88872, 51285, 1567, 1422, 99617, 1450,
    41388, 10283, 38936, 56066, 211767, 129959, 57665, 81348, 143335, 10013, 234878, 82306, 49658,
    91851, 1610, 215101, 56092, 143073, 165273, 41594, 92101, 166730, 147303, 197959, 51813,
    185286, 65550, 11399, 104007, 99750, 122925, 203693, 36274, 36342, 14497, 161691, 250523,
    32012, 3695, 58327, 3712, 93159, 130373, 99645, 136201, 1014, 34458, 77947, 127402, 76792,
    38503, 266914, 235666, 103468, 82237, 76459, 83383, 190040, 941, 165194, 1713, 283016, 207092,
    166031, 28865, 23984, 290471, 308649, 166080, 166719, 1919, 2026, 28967, 42177, 3567, 201620,
    2735, 24479, 183614, 243193, 132322, 231457, 13167, 226836, 110014, 222308, 143324, 207277,
    105205, 36269, 176588, 4442, 251690, 101279, 3660, 232866, 183296, 14639, 4572, 51991, 88719,
    145019, 106214, 13546, 110181, 147627, 173845, 42559, 166375, 163634, 2966, 153374, 88554,
    238132, 12774, 258576, 166473, 171562, 248788, 15491, 238256, 238312, 274526, 15699, 267666,
    198349, 202170, 5119, 189274, 203270, 321470, 182077, 356044, 329779, 144426, 298194, 178755,
    299764, 132684, 294223, 45297, 302721, 323303, 208607, 209683, 130148, 18688, 319633, 212994,
    271983, 8014, 8277, 298797, 241496, 333181, 180323, 293511, 246228, 20602, 310833, 108326,
    27176, 299181, 108873, 197550, 260594, 342045, 142549, 322724, 265063, 288897, 182907, 296391]
private theorem eq19 : m16 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [37183, 221774, 75451, 63, 246909, 27783, 48154, 40840, 54858, 31033, 164329, 91463, 246941,
    22530, 75908, 164287, 30040, 235639, 37653, 85828, 55293, 50833, 214968, 172, 50803, 40948,
    127083, 214827, 63321, 501, 50880, 77947, 9248, 31021, 48275, 76289, 303389, 34880, 9799,
    234878, 35704, 83325, 49598, 64011, 37615, 170300, 1234, 10283, 160526, 11084, 237902, 83383,
    10730, 183832, 185915, 147303, 215706, 3567, 22787, 1422, 219697, 230894, 64199, 87102, 76267,
    23908, 190040, 225698, 89977, 41671, 247436, 76981, 81348, 200940, 51904, 144535, 36380, 1014,
    82306, 51285, 3219, 38480, 1596, 51708, 91760, 49658, 10835, 120430, 247058, 103468, 63848,
    54006, 941, 23626, 270148, 104643, 332941, 3317, 2026, 164953, 65473, 104892, 43264, 104007,
    99750, 12598, 198196, 276489, 112645, 176588, 4442, 13423, 250523, 4572, 93159, 191934,
    112694, 105449, 197894, 223630, 147627, 166375, 2966, 77627, 24837, 171618, 226953, 15491,
    238256, 106742, 106874, 274526, 15699, 267666, 198349, 5119, 69575, 350377, 349067, 334951,
    79580, 319633, 125116, 8014, 130691, 158562, 30741, 326182, 322639, 205185, 265675, 27176,
    108873, 30875, 296391]
private theorem eq20 : m16 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21c0 : List Nat :=
  [40262, 102200, 164246, 54825, 9166, 91368, 63153, 80225, 134808, 30958, 214827, 127033, 170067,
    102348, 22530, 164287, 143009, 22446, 170263, 27579, 75908, 37653, 164329, 27751, 80530,
    89214, 63274, 98432, 238, 30040, 396, 206, 34759, 54893, 54975, 131708, 51084, 40940, 9248,
    31021, 85874, 29890, 111531, 55013, 53945, 27687, 91540, 170118, 321822, 164462, 153257, 245,
    75823, 55211, 99645, 214887, 98469, 183136, 83271, 170028, 175636, 83252, 188597, 9611, 63601,
    127082, 28050, 309622, 160476, 34458, 127402, 136903, 30184, 127371, 80386, 51311, 27874,
    109705, 160508, 164739, 76167, 40854, 22621, 113818, 38587, 170352, 10055, 250444, 64426,
    10340, 219559, 183832, 10395, 55338, 164764, 76592, 1234, 34289, 52979, 1254, 11089, 155300,
    129477, 305263, 949, 37976, 91833, 143073, 31805, 104525, 76792, 99617, 127452, 117862, 76423,
    102528, 56066, 250450, 243095, 214247, 164491, 80573, 170207, 82503, 144135, 112034, 137646,
    272472, 1343, 100811, 120728, 1120, 10850, 63995, 91851, 38936, 219661, 188659, 55352, 303389,
    127608, 38419, 332941, 27771, 134914, 10013, 51285, 10429, 136217, 164682, 103468, 28438,
    190040, 303585, 170229, 225014, 128033, 202586, 51661, 28714, 88872, 49658, 1181, 215101,
    82237, 76654, 76459, 83555, 164502, 213709, 64643, 173167, 80663, 283016, 171088, 92101,
    137469, 28984, 147303, 92805, 173802, 65550, 241207, 243193, 81348, 93668, 143335, 36269,
    122161, 176588, 4502, 67507, 41098, 243074, 1648, 91663, 56192, 112240, 104942, 111564,
    104485, 1450, 31341, 266914, 235666, 109743, 56092, 10066, 102583, 2185, 155228, 243134,
    235025, 165273, 33917, 238209, 82595, 120752, 343855, 166730, 155537, 1919, 270275, 164921,
    2026, 176410, 42144, 82438, 197923, 28967, 130452, 181488, 51813, 249090, 191850, 2735,
    185286, 183614, 127517, 11399, 171308, 127660, 81372, 184169, 122925, 176521, 241327, 286903,
    196827, 115188, 51503, 14497, 81435, 176906, 189167, 99779, 3695, 58373, 41805, 313356,
    163634, 37737, 2966, 68709, 153374, 4027, 130373, 166387, 230124, 66283, 29265, 67243, 341885,
    191783, 165882, 112938, 90359, 284617, 25014, 105871, 136201, 1384, 104773, 226152, 241192,
    38503, 98607, 64632, 1610, 104575, 104407, 89458, 165194, 164815, 51759, 284167, 308649,
    166719, 2456, 221554, 32227, 290840, 284854, 3535, 203673, 147138, 225108, 165414, 53367,
    133735, 166262, 263354, 251775, 132322, 231457, 163563, 132379, 267655, 226836, 92977, 110014,
    222308, 13250, 185983, 128287, 14355, 112608, 36274, 276489, 42477, 66860, 251690, 101734,
    43439, 51991, 58327, 103631, 154199, 145019, 48731, 37414, 43508, 191936, 13546, 110181,
    147627, 115302, 173845, 58986, 166383, 93964, 2912, 200379, 156276, 59038, 111281, 68686,
    171439, 195493, 12708, 171472, 118325, 170789, 133774, 238132, 278722, 232958, 266134, 122557,
    166473, 171562, 39627, 198079, 165818, 170905, 171642, 67285, 201590, 114860, 25834, 248788,
    106629, 147743, 177152, 175840, 114895, 251830, 284552, 238312, 171686, 132577, 68369, 24171,
    121885, 42002, 99797, 39121, 43030, 303334, 128647, 315144, 251545, 207371, 67547, 340759,
    15699, 198349, 115872, 107031, 279936, 342818, 5119, 189274, 203271, 211490, 201050, 69940,
    253799, 91205, 278121, 201826, 186615, 361861, 280222, 182216, 70839, 356044, 59225, 95026,
    140065, 140082, 232390, 144426, 293326, 298204, 178755, 26300, 294199, 193283, 294223, 186914,
    247961, 71212, 271560, 274832, 267131, 264185, 283240, 212503, 297204]
private theorem eq21c0 : m15 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -4, -3) (1, 0, 1)
  c21c0 = m21c0 := by decide +kernel
private noncomputable def c21c450 : List Nat :=
  [357393, 341275, 276873, 220732, 208607, 167887, 130148, 209909, 7244, 341960, 7327, 124328,
    143700, 160270, 60152, 217762, 26676, 184445, 168475, 33002, 154857, 179328, 158250, 334543,
    104069, 276166, 283694, 326824, 358381, 362569, 335315, 79603, 346984, 286154, 96386, 321041,
    274013, 125096, 8067, 245705, 18977, 330689, 228923, 356829, 61455, 8415, 150686, 298797,
    189679, 288374, 19793, 125701, 19893, 47124, 277500, 239616, 241496, 223184, 151149, 117197,
    180323, 293511, 246222, 246228, 182810, 341649, 188187, 113402, 189849, 203101, 97741, 108327,
    299177, 184537, 255569, 288818, 108872, 197550, 260594, 321917, 136044, 322724, 255669,
    182907, 342002, 172666, 201272, 321963, 295059, 109470, 172689]
private theorem eq21c450 : m21c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -4, -3) (1, 0,
  1) c21c450 = m21 := by decide +kernel
private theorem eq21 : m15 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -4, -3) (1, 0, 1)
  (c21c0 ++ c21c450) = m21 := (fastChain eq21c0 eq21c450)
private noncomputable def c22 : List Nat :=
  [38261, 54782, 75378, 22357, 102359, 91503, 109525, 129884, 80254, 172732, 9142, 98456, 23007,
    214948, 170034, 55442, 200153, 103413, 75934, 99580, 1671, 188652, 117847, 9540, 9901, 9645,
    89358, 257551, 75714, 23048, 75834, 100867, 23929, 41173, 50640, 54994, 120606, 75900, 48378,
    35574, 143112, 55679, 63835, 91741, 35390, 222497, 185915, 56527, 170723, 52802, 109943,
    41768, 133683, 77494, 25605, 57284, 99686, 202618, 14662, 84025, 290416, 55097, 1229, 219629,
    1468, 56008, 89579, 63848, 23908, 54578, 231191, 256266, 121317, 137681, 220061, 247372,
    41686, 51835, 222277, 51475, 252740, 112160, 112202, 252850, 197469, 25408, 14239, 114484,
    156129, 263283, 112633, 14412, 115182, 106070, 132018, 42451, 230914, 176604, 122273, 88534,
    238250, 36099, 41980, 112947, 43737, 13986, 106799, 59188, 295497, 212368, 233535, 17446,
    193353, 187016, 60187, 338279, 284305, 326372, 72821, 202207, 179489, 60873, 319651, 252118,
    314192, 294408, 308317, 362101, 189731, 180650, 328647, 74942, 52474, 142760, 353283, 62909]
private theorem eq22 : m21 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 20 30 m22 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [38261, 54768, 75388, 30942, 27460, 127059, 126979, 91395, 214872, 102359, 22357, 91503, 206205,
    80254, 129884, 127148, 55442, 200153, 109525, 172732, 214948, 214968, 136176, 136146, 9919,
    185114, 75714, 75934, 120116, 1671, 158997, 9540, 9863, 9645, 23048, 100359, 50640, 54994,
    23007, 225683, 75900, 75834, 100867, 23929, 31444, 76668, 181401, 56527, 52806, 109943,
    133683, 32270, 207277, 57284, 202618, 14662, 120592, 1229, 219629, 2153, 55679, 63835, 63848,
    76836, 54578, 35390, 185141, 89759, 31724, 137681, 220061, 222497, 247372, 170723, 51475,
    247179, 25408, 305021, 284321, 114484, 263283, 14402, 106070, 161690, 160645, 177148, 238250,
    290416, 59188, 233535, 6096, 187018, 338279, 234010, 350810, 179489, 319651, 347298, 61098,
    125689, 245880, 325195, 208830, 180650, 62909]
private theorem eq23 : m21 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [54768, 75378, 30942, 52909, 52527, 27460, 22370, 22357, 126979, 164239, 102359, 80254, 23007,
    136146, 232487, 109525, 129884, 9142, 164310, 246941, 485, 120116, 50803, 158902, 154017,
    276150, 23317, 9540, 158968, 82306, 1567, 1671, 23929, 89358, 113824, 181401, 117847, 102826,
    133683, 54994, 234878, 120592, 56008, 23466, 163075, 237111, 176357, 257202, 290471, 329758,
    56527, 52806, 50640, 32270, 207277, 161690, 88516, 1468, 41388, 63848, 10332, 111083, 89663,
    28865, 293943, 211796, 196211, 222497, 134225, 197972, 201620, 51835, 170723, 252740, 252850,
    247179, 284329, 13167, 143314, 13287, 132399, 14412, 101279, 160645, 242381, 3712, 173983,
    238256, 24901, 283041, 154472, 78904, 295497, 212368, 40582, 233535, 17446, 6096, 259415,
    193353, 187018, 338279, 319633, 331672, 314192, 241565, 325195, 208830]
private theorem eq24 : m21 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [30942, 27460, 52527, 40784, 22370, 9142, 91463, 49519, 98456, 31049, 136146, 232487, 246941,
    23007, 200153, 170006, 214948, 37261, 234885, 9919, 120592, 48378, 237111, 261611, 154017,
    120116, 99580, 234878, 1567, 103413, 134886, 131714, 1671, 41388, 23317, 158968, 82306, 1422,
    23466, 143112, 89579, 10694, 89358, 211767, 86971, 181401, 41173, 117847, 196211, 319, 52776,
    1571, 1468, 35574, 54578, 256266, 247372, 230716, 252327, 52806, 252850, 12511, 104007, 32270,
    138859, 207277, 161691, 99686, 3712, 93159, 83880, 290416, 56008, 41397, 176357, 257202,
    32192, 31458, 76289, 146753, 88952, 282537, 89663, 28865, 211796, 121313, 197972, 201620,
    51835, 51475, 263326, 112160, 112202, 13167, 143314, 13287, 156129, 263283, 58180, 14412,
    290602, 106070, 101279, 250523, 232866, 14639, 105423, 106214, 219830, 42533, 114740, 106529,
    42841, 173983, 105731, 238256, 112947, 43737, 283041, 90503, 274526, 321470, 184317, 167251,
    331524, 17446, 163855, 182327, 259415, 314039, 209743, 280574, 72472, 286034, 296706, 150539,
    319633, 314192, 221000, 309293, 361157, 332190, 281192, 310833, 241565, 325195, 27176, 108852,
    363333, 142549, 265063, 184979, 52474, 296391]
private theorem eq25 : m21 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [32, 221774, 27460, 40262, 30942, 80, 22370, 9142, 40784, 54825, 185, 80225, 249186, 22446,
    9166, 75908, 37653, 99645, 23007, 91463, 170067, 134808, 232517, 164329, 30040, 54975, 85874,
    164287, 9248, 321822, 29890, 313293, 485, 246941, 37261, 203566, 127082, 176297, 63601, 245,
    261611, 501, 9611, 160508, 214887, 319, 158968, 120116, 31805, 56066, 76289, 303389, 309622,
    164682, 30184, 234885, 219559, 183832, 40940, 27687, 31021, 86321, 80386, 51311, 28438,
    219661, 243095, 23164, 50803, 75823, 1567, 99617, 34289, 91851, 48378, 23466, 211767, 134886,
    35651, 181401, 35585, 41098, 131714, 134585, 120728, 120590, 1420, 127452, 1450, 1181, 1254,
    38936, 257202, 10694, 89358, 949, 164764, 234878, 51285, 1638, 1571, 1671, 247058, 1234,
    31341, 266914, 102528, 237111, 10283, 41397, 340971, 129974, 93668, 14355, 134914, 1014,
    10013, 1343, 28714, 1648, 127402, 1468, 215101, 235666, 32192, 33917, 80663, 12101, 120752,
    147249, 164921, 147303, 175725, 13167, 138859, 13287, 36268, 276489, 36342, 14497, 3737,
    58373, 166346, 88872, 75876, 104525, 76792, 49658, 41196, 136903, 188675, 82237, 104407,
    114098, 225014, 81111, 238209, 89985, 28865, 290471, 164208, 211796, 308649, 92101, 128033,
    256266, 196211, 1958, 2573, 2026, 42167, 197923, 32227, 284854, 203673, 222529, 51813, 133735,
    201620, 166192, 65550, 172759, 101245, 252850, 53397, 243193, 12511, 138385, 247179, 242321,
    110014, 222308, 122925, 176521, 203693, 207277, 112608, 58180, 176588, 4442, 78333, 161691,
    92373, 2810, 232866, 3695, 105423, 93159, 154199, 106214, 166375, 163634, 2966, 68709, 104773,
    111564, 41388, 56008, 63995, 1610, 213709, 282537, 3289, 51759, 165273, 284167, 166031,
    120898, 128061, 57742, 1919, 42112, 235512, 261895, 30406, 2080, 41487, 3535, 225108, 165414,
    249090, 191858, 2735, 173465, 24479, 263326, 49680, 127780, 41766, 11398, 81348, 32270,
    165562, 132322, 198180, 231457, 226755, 284329, 15221, 267655, 25558, 226836, 143324, 241327,
    294977, 14412, 290602, 251690, 101279, 81435, 160645, 222451, 135230, 3660, 4572, 51991,
    58327, 103631, 3712, 145019, 48731, 66908, 43509, 147627, 41810, 58959, 159545, 261519,
    105498, 156260, 165702, 111281, 171438, 4697, 195493, 110243, 238132, 115359, 4115, 48840,
    231829, 88782, 258576, 122561, 307556, 154472, 69145, 81632, 69233, 90503, 78904, 69282,
    15664, 274524, 15699, 267666, 198349, 115872, 177954, 5119, 189274, 203270, 16160, 113173,
    107369, 5583, 350377, 140065, 140082, 144426, 293326, 190676, 298194, 178755, 17446, 163855,
    271546, 182327, 294223, 309964, 267131, 157409, 283240, 291812, 341540, 350480, 271666,
    341563, 322336, 6995, 314039, 123912, 71973, 280574, 341960, 60299, 249899, 363977, 262489,
    338299, 266261, 233935, 18688, 312407, 334543, 189658, 18741, 249119, 273991, 217922, 130684,
    346122, 321041, 274013, 319633, 125085, 331672, 271983, 357068, 270836, 8067, 314192, 61158,
    237705, 8236, 168662, 8330, 332190, 141298, 191080, 315942, 180323, 293511, 246228, 182810,
    20485, 310833, 97741, 266731, 325195, 182857, 323283, 142549, 322724, 255669, 184979, 219175]
private theorem eq26 : m15 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [126979, 30958, 63153, 102348, 209100, 89214, 63336, 91368, 235933, 170263, 98456, 80530, 54893,
    34458, 155300, 170352, 10055, 86971, 10332, 49519, 250450, 103413, 40854, 22787, 158902,
    64011, 100811, 109743, 91833, 40490, 51199, 230716, 42177, 181488, 252327, 251774, 105205,
    143335, 36274, 263283, 90285, 34759, 9504, 188597, 136201, 51661, 112240, 104485, 64632,
    35574, 87102, 56092, 160526, 146753, 57665, 82595, 130440, 92805, 37922, 51835, 202586,
    104007, 92977, 130508, 132399, 122203, 15353, 4502, 101734, 250523, 43439, 183296, 99686,
    37414, 115302, 67969, 42559, 66283, 266134, 184317, 335553, 223901, 70839, 95026, 251326,
    299764, 132684, 297204, 343128, 193390, 296560, 296706, 346984, 46381, 201916, 245705, 330689,
    8277, 309293, 96733, 361157, 298797, 343454, 333181, 203101, 27176, 363820]
private theorem eq27 : m26 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, -8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [40281, 126979, 29817, 30958, 129884, 164239, 102348, 63153, 89214, 164246, 91540, 54893,
    164310, 183152, 1068, 170352, 10055, 10332, 27579, 40854, 9470, 200884, 163075, 250444,
    250450, 55352, 127608, 158902, 27874, 109705, 109743, 76654, 91833, 40490, 98573, 42177,
    202586, 143335, 36274, 4502, 238101, 34759, 136201, 34458, 51661, 243074, 120624, 112240,
    104485, 64632, 56092, 176316, 176357, 262661, 82595, 50451, 130440, 127517, 66025, 293967,
    122161, 132399, 286903, 101734, 43439, 99779, 161754, 37414, 41805, 265313, 59038, 66283,
    184317, 70839, 356044, 70883, 193353, 297204, 172003, 33002, 201867, 286035, 358381, 362569,
    346984, 304498, 61098, 330689, 361157, 117197, 341649, 264812]
private theorem eq28 : m26 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, -8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 20 30 m28 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [40281, 126979, 29817, 54893, 164239, 75495, 102348, 54991, 235933, 91540, 101, 51051, 1264,
    183152, 163075, 170352, 10055, 56187, 10332, 40850, 164310, 49519, 119967, 9470, 200884,
    75825, 1068, 127461, 76654, 250450, 55352, 147181, 83325, 230894, 87102, 109743, 23285, 832,
    164574, 40490, 144270, 98573, 120673, 48640, 230716, 42177, 297694, 143335, 36274, 4502,
    238101, 9296, 403, 64011, 136201, 34458, 1401, 1043, 64632, 56092, 160526, 176316, 262661,
    184658, 1817, 57665, 131904, 3491, 50451, 130440, 37922, 202586, 66025, 104007, 92977, 130508,
    215765, 132399, 286903, 15353, 112679, 43439, 161754, 37414, 67969, 58547, 265313, 59038,
    66283, 177724, 223901, 70839, 356044, 17427, 251326, 299764, 178863, 297204, 360561, 146206,
    179317, 286061, 320422, 358381, 46381, 7996, 330689, 8277, 309293, 333181, 264812, 20970]
private theorem eq29 : m26 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, -8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [63, 130256, 38332, 75495, 63153, 63336, 209100, 101, 54991, 9296, 235933, 1264, 463, 200884,
    10332, 134056, 64011, 75825, 1068, 120555, 40850, 49519, 56187, 236210, 58366, 83325, 22787,
    258497, 242894, 27874, 1043, 99697, 230894, 170498, 87102, 76267, 127708, 54002, 160526,
    203579, 86971, 164574, 98573, 230716, 130452, 2111, 252327, 105205, 143335, 181723, 238101,
    222587, 67969, 90285, 58547, 403, 9504, 1401, 3219, 3317, 1817, 57665, 3491, 197959, 152903,
    92805, 37922, 3567, 51835, 29055, 104007, 130508, 112679, 43438, 99686, 210193, 115302, 41845,
    135298, 29205, 266134, 353408, 259032, 238535, 43970, 178107, 223901, 70839, 17427, 153914,
    251326, 17466, 17517, 299764, 343128, 360561, 317704, 296560, 286061, 296706, 356926, 46381,
    61098, 201916, 8277, 309293, 96733, 361157, 343455, 20970, 27176, 363820]
private theorem eq30 : m26 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, -8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [32, 221774, 63, 40262, 22370, 9142, 90939, 185, 172, 75908, 23007, 99645, 9363, 38332, 164329,
    35309, 98456, 28109, 63336, 91463, 209100, 30040, 235933, 91368, 351, 40854, 31021, 83325,
    164287, 37261, 246941, 313289, 245, 319, 463, 27687, 9504, 49505, 22787, 176297, 501, 55293,
    51311, 234885, 76289, 303389, 31353, 170028, 35651, 127083, 261611, 80386, 111084, 31670,
    104298, 104211, 158968, 160526, 64392, 86971, 10730, 35702, 949, 183832, 50803, 64011, 234878,
    1571, 28438, 32192, 10694, 89358, 10013, 1567, 37601, 1420, 99617, 247058, 1450, 143112,
    120555, 41340, 146753, 129959, 28714, 38587, 3219, 27874, 164008, 340971, 76517, 1343, 51285,
    100811, 104525, 127402, 136217, 1043, 164682, 1234, 48378, 215101, 98483, 51991, 82306, 88872,
    1648, 49658, 230894, 1468, 235666, 10283, 76267, 56187, 54002, 33917, 1817, 57665, 128033,
    256266, 101577, 302544, 130452, 24027, 42260, 104892, 251774, 93668, 176521, 14311, 138859,
    207277, 36268, 34921, 276489, 2747, 232866, 3695, 4572, 67742, 93159, 1014, 1638, 76792,
    104485, 120430, 99697, 1181, 1254, 87102, 38936, 82237, 41397, 109695, 81076, 1713, 51199,
    51212, 89985, 28865, 28000, 28897, 41594, 128061, 196283, 147249, 146973, 1919, 176791, 1958,
    2026, 30406, 230716, 147303, 197959, 92805, 3567, 252327, 247436, 65550, 172759, 101245,
    51883, 11398, 252850, 243193, 104007, 132322, 37366, 267547, 13167, 36232, 222308, 105205,
    156146, 13340, 112608, 192301, 252915, 4442, 106070, 161691, 250523, 118226, 3660, 99686,
    222587, 154199, 66908, 106214, 42533, 166338, 166375, 2966, 104773, 111564, 100953, 103468,
    104405, 2185, 282537, 41545, 80663, 207092, 166031, 23984, 290471, 211796, 120752, 146948,
    25183, 145383, 248775, 215679, 42112, 261726, 235512, 252315, 76957, 56861, 28967, 3535,
    203673, 50372, 51835, 191858, 2735, 173442, 173465, 24479, 263326, 171308, 25386, 84168,
    231457, 226755, 112543, 226836, 130508, 110014, 99750, 143324, 105242, 156129, 122203, 196827,
    176588, 15353, 213796, 101279, 222445, 250835, 210637, 3712, 258798, 15451, 147627, 115302,
    159543, 119216, 159559, 163634, 14738, 41845, 105498, 156260, 2951, 171438, 135298, 195493,
    153374, 4031, 166387, 24661, 111302, 88554, 4115, 53247, 231829, 106895, 295195, 274524,
    291199, 267666, 159886, 198349, 202170, 216336, 177954, 5119, 107215, 184317, 16160, 345851,
    335553, 5354, 5509, 5583, 123336, 70839, 236362, 298194, 289366, 123447, 17446, 163855, 17466,
    271546, 182327, 17517, 299764, 290200, 6113, 6224, 267131, 178863, 363773, 71389, 343128,
    6380, 291840, 6405, 341751, 279422, 302721, 6582, 271666, 341563, 306024, 209683, 224246,
    123912, 341960, 317704, 296560, 286061, 18688, 346309, 296706, 312407, 356926, 334951, 124900,
    79570, 269011, 146285, 326372, 60865, 319633, 46381, 357068, 125116, 8014, 130691, 358761,
    201364, 201916, 314192, 345276, 8277, 309293, 96733, 299998, 361157, 8441, 308269, 265675,
    315942, 293511, 113969, 20505, 20602, 229495, 310833, 352768, 108314, 266731, 108326, 234610,
    210830, 323283, 108461, 191541, 351679, 27176, 339033, 299181, 322701, 307195, 108852, 130920,
    312910, 307211, 265063, 184979, 363820, 194863]
private theorem eq31 : m15 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [214792, 29852, 75451, 214834, 30958, 89214, 200153, 63153, 75636, 54825, 170067, 9166, 9296,
    54975, 48275, 80530, 9442, 40948, 235639, 34880, 41043, 158983, 183153, 104201, 64199, 91741,
    243095, 170300, 102528, 207008, 91833, 58366, 188597, 10429, 55943, 91901, 170318, 35574,
    55760, 1511, 10066, 50412, 112010, 226186, 132219, 53309, 54093, 225762, 56532, 112202, 12528,
    203693, 198196, 263283, 189096, 87490, 87273, 83880, 85651, 53162, 9799, 242894, 164764,
    101080, 112240, 104368, 98607, 23381, 89579, 10995, 243134, 238209, 161099, 98566, 290403,
    41671, 222529, 51475, 163563, 203885, 12598, 14355, 51904, 215809, 287323, 226594, 111281,
    266134, 242159, 159860, 69342, 43990, 223841, 113173, 123384, 140065, 298180, 95373, 212518,
    249899, 250996, 293682, 79603, 298607, 277244, 321086, 19254, 332190, 343454, 158562, 102057,
    250092, 203101, 328125, 255669]
private theorem eq32 : m31 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, -8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [80, 54825, 249186, 30958, 200153, 170067, 214834, 22530, 89214, 22446, 63153, 134808, 9166,
    170263, 80530, 54975, 158983, 129974, 37653, 309380, 75823, 214887, 485, 63601, 31805, 91851,
    243095, 225014, 40940, 188597, 31341, 160508, 102528, 56066, 48334, 131783, 219559, 91833,
    35585, 3737, 10429, 76592, 1610, 89579, 237111, 10066, 134886, 181401, 112010, 102583, 238209,
    283016, 53309, 308649, 92101, 196211, 195327, 51813, 112202, 186153, 92979, 203693, 143335,
    263283, 92373, 83880, 90285, 164764, 131714, 112240, 1229, 98607, 30184, 266914, 35574, 3289,
    332941, 114226, 82595, 32227, 222529, 51475, 81348, 138385, 163563, 13287, 14355, 36342,
    101734, 222451, 103631, 58373, 3762, 231804, 261519, 118096, 130373, 115359, 266134, 90503,
    159860, 43990, 189274, 113173, 350377, 95026, 140065, 232390, 144426, 178755, 350181, 309964,
    157409, 302678, 341540, 280574, 60299, 249899, 79603, 271983, 270836, 330689, 321086, 8330,
    343454, 141298, 102057, 203101, 182857, 300081, 142549, 255669]
private theorem eq33 : m31 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, -8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 30 m33 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [27460, 214792, 29848, 80, 54825, 249186, 75495, 170067, 134808, 9166, 9296, 101, 54975, 48269,
    158983, 134056, 1068, 485, 86321, 75823, 63601, 163409, 129974, 29890, 85874, 214887, 170300,
    160508, 102528, 56066, 315102, 219559, 85552, 35585, 263283, 3737, 58366, 90285, 85374,
    200884, 1671, 75825, 170318, 31341, 266914, 170498, 237111, 1189, 219661, 48334, 203579,
    134886, 181401, 102817, 308649, 236210, 195327, 1859, 2573, 32227, 2111, 51813, 203693,
    181723, 112679, 92373, 2810, 87490, 67969, 258497, 164764, 131714, 1401, 120728, 55943, 23351,
    30184, 1610, 1500, 3289, 56690, 161099, 28926, 53309, 232973, 225762, 222529, 225108, 152903,
    249090, 92209, 49680, 127780, 138385, 12553, 198180, 15221, 203885, 267655, 203763, 12598,
    13287, 14355, 118218, 160645, 222451, 135230, 43438, 58327, 287323, 210193, 103631, 58373,
    3762, 261519, 58547, 29205, 53457, 115359, 266134, 88782, 307556, 69233, 15692, 43970, 178107,
    123384, 140065, 178755, 350181, 212491, 309964, 341540, 6995, 60299, 249899, 363977, 233935,
    346320, 293682, 7980, 270836, 8330, 332190, 343455, 141298, 20485, 328125, 182857, 126590]
private theorem eq34 : m31 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, -8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [214792, 29852, 37306, 80, 75451, 54825, 249186, 22485, 200153, 75636, 75495, 22682, 40948,
    83106, 9296, 134808, 101, 9440, 80530, 48285, 86321, 76619, 1068, 158983, 85874, 48269, 85374,
    134056, 50847, 104201, 10339, 203629, 129974, 29888, 9638, 51654, 170300, 109710, 23381,
    23132, 35585, 3737, 90285, 22710, 9799, 1006, 76592, 170318, 55760, 89579, 1500, 1511, 10095,
    10995, 134886, 238040, 236210, 3408, 198165, 203693, 2810, 43438, 215809, 87490, 210193,
    58366, 85651, 53162, 131714, 1401, 101080, 55943, 23351, 104368, 75825, 1610, 170498, 1189,
    207022, 112010, 101009, 161099, 28926, 232973, 98566, 25188, 290403, 41671, 2111, 222529,
    51475, 49680, 133688, 14219, 12528, 25484, 203885, 12598, 181723, 13287, 115177, 58327,
    287323, 93966, 138977, 15692, 212226, 123384, 17280, 17380, 296551, 309964, 45120, 341540,
    212518, 45561, 245658, 270836, 298607, 277240, 19254, 332190, 158562, 99410, 328125]
private theorem eq35 : m31 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, -8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [37183, 50684, 49457, 27918, 91368, 40840, 48154, 235639, 49505, 50803, 200153, 103766, 35309,
    28109, 75848, 104121, 50908, 29919, 143032, 34880, 31410, 104149, 48275, 9442, 351, 50229,
    40948, 53949, 374, 9799, 9819, 50876, 50990, 104227, 225671, 37212, 103823, 55293, 104201,
    188617, 50880, 197259, 50833, 183153, 313289, 63724, 52778, 101080, 104521, 99619, 104422,
    88920, 76440, 88939, 104573, 1309, 76414, 83565, 257202, 40413, 23948, 82503, 55528, 64474,
    302232, 170209, 104309, 104396, 104368, 35612, 164008, 237739, 64290, 10730, 35704, 98483,
    100809, 1537, 10835, 91901, 104485, 120430, 99697, 30160, 112125, 161048, 305896, 275115,
    77947, 51311, 10203, 41276, 35619, 117816, 37289, 76289, 127592, 28179, 91833, 103499, 76229,
    48320, 109746, 146753, 323352, 104298, 1571, 37901, 23868, 10283, 91741, 104405, 170229,
    104533, 50412, 24260, 27874, 49658, 103518, 51285, 1422, 219697, 63848, 55760, 37615, 257063,
    143112, 104928, 76871, 51372, 77962, 154071, 165235, 114226, 48400, 35747, 51782, 50372,
    92805, 121080, 166203, 224445, 147325, 121437, 57085, 51475, 118069, 127517, 104876, 104892,
    104713, 53397, 48704, 55598, 101409, 27851, 104556, 270148, 226233, 282537, 104981, 76895,
    104822, 82395, 117952, 155867, 175598, 104643, 3317, 50339, 65736, 101484, 56844, 261726,
    56861, 317433, 39220, 57777, 2084, 258883, 41671, 103552, 251734, 166757, 103870, 232164,
    42262, 112151, 52802, 57919, 121204, 220152, 89579, 92049, 82525, 77249, 37349, 49615, 104806,
    77988, 185484, 105008, 249079, 137500, 105039, 105051, 11345, 99648, 258561, 231214, 109821,
    236782, 89934, 34361, 51835, 186145, 37366, 13138, 32275, 105942, 263272, 114462, 105171,
    12598, 25605, 105226, 198196, 105242, 13340, 86347, 105283, 105302, 51904, 119162, 196827,
    235060, 145940, 42439, 105353, 92407, 105429, 36063, 87273, 138212, 36380, 15451, 106229,
    93227, 326529, 176983, 42635, 68658, 12700, 43588, 127902, 110258, 138318, 220260, 105587,
    121860, 175819, 99000, 226701, 106597, 166562, 115424, 24876, 122721, 166600, 105802, 81547,
    136331, 43737, 15044, 24964, 3171, 100080, 211848, 186119, 105875, 112510, 93485, 3201,
    188836, 185454, 25409, 105932, 128200, 25484, 14288, 106005, 13225, 105152, 13240, 99750,
    202606, 105205, 257858, 156129, 226878, 101675, 34921, 189096, 2739, 122203, 257607, 290602,
    115177, 147931, 31970, 236315, 106118, 237954, 118226, 138163, 235121, 105384, 106142, 15403,
    93159, 191934, 181767, 32408, 203160, 83915, 106206, 197894, 106214, 226454, 130083, 87561,
    88765, 52836, 252957, 106291, 14711, 14738, 105498, 3958, 2951, 105509, 165720, 135298,
    106428, 42710, 51574, 106437, 67042, 13723, 106489, 226652, 106533, 105628, 51610, 177076,
    67192, 82676, 185378, 50010, 309393, 290171, 253122, 89080, 77709, 201590, 185405, 106609,
    106640, 105718, 41980, 106681, 257405, 106712, 105775, 181835, 106742, 105786, 81559, 35051,
    202266, 93406, 30531, 105813, 15505, 77794, 237332, 99799, 159633, 105852, 93443, 105871,
    103643, 303876, 105894, 105120, 251064, 203885, 39016, 37678, 106070, 232724, 105331, 15421,
    156205, 105449, 88719, 32391, 161700, 132452, 166365, 39546, 106390, 111310, 106405, 323006,
    198306, 38074, 105557, 118367, 78567, 143262, 173295, 41926, 190312, 67285, 247635, 78685,
    122749, 92462, 105690, 181819, 68840, 106752, 136754, 165934, 106800, 106819, 160683, 106874,
    242159, 250854, 347185, 222608, 278889, 106918, 161111, 78827, 294041, 118972, 320576]
private theorem eq36c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -2, 1) (1, 0, 1)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [317471, 341032, 319309, 291158, 244021, 274526, 238500, 107007, 115866, 94401, 320680, 107100,
    202170, 282559, 207776, 107107, 358700, 107125, 312017, 107145, 361555, 15931, 107175, 300689,
    341076, 118541, 342053, 107215, 276602, 259063, 148679, 253710, 342311, 207844, 201788,
    312107, 212148, 52209, 335553, 107290, 330945, 107325, 206504, 287529, 107353, 107369, 107385,
    192919, 325986, 167312, 361519, 107456, 319399, 5584, 116632, 222859, 107475, 107503, 157111,
    16583, 149028, 154656, 295341, 291314, 337806, 348999, 16763, 227581, 167415, 227617, 209508,
    94591, 44463, 227712, 238686, 241030, 242074, 119439, 107578, 107589, 326620, 311473, 266189,
    107605, 263997, 113249, 182227, 274792, 17054, 107702, 329987, 107744, 335623, 322262, 5945,
    292084, 198821, 308067, 203388, 200485, 338809, 250996, 135655, 140913, 228752, 60445, 198856,
    305825, 286034, 286061, 90811, 342551, 194107, 349067, 18721, 346082, 60552, 334947, 289856,
    259895, 124900, 234085, 146285, 326372, 60766, 231277, 282478, 96386, 200550, 60865, 274009,
    319633, 338869, 198939, 297071, 202949, 61005, 274684, 269183, 234155, 200569, 96504, 8096,
    277226, 277240, 204948, 242538, 8283, 321086, 361157, 19254, 46628, 298749, 96794, 8415,
    306806, 284375, 306818, 158562, 326385, 155005, 134440, 46697, 225508, 330728, 231289, 150743,
    292256, 8633, 322594, 46882, 290738, 73167, 8703, 130786, 292323, 363251, 224683, 316854,
    262563, 53782, 46957, 361494, 187559, 252139, 125602, 88068, 331696, 290392, 301302, 290065,
    52364, 332193, 205161, 325114, 282707, 218288, 281553, 286330, 49215, 264707, 289039, 330866,
    334326, 269386, 205185, 361030, 280995, 351265, 174927, 97183, 169229, 237829, 206672, 141785,
    29628, 315932, 262197, 237540, 299024, 107779, 62052, 357902, 229323, 107872, 337934, 286504,
    117134, 337864, 107910, 199353, 188021, 205372, 20368, 241934, 199378, 107929, 107952, 113969,
    108067, 231937, 108101, 108121, 342600, 108128, 308384, 99880, 188152, 99462, 274354, 108195,
    200665, 108234, 108246, 360098, 208793, 108326, 108346, 108355, 108368, 108505, 62525, 108538,
    108549, 324292, 108569, 62575, 225556, 364375, 108579, 194734, 288738, 21217, 265698, 133287,
    97864, 108618, 108629, 108671, 108675, 324612, 74623, 316689, 210996, 88822, 119680, 108768,
    299181, 40129, 108832, 331137, 108852, 108873, 21489, 288878, 305243, 312910, 109002, 47733,
    255669, 352252, 197553, 109029, 52462, 322742, 277802, 109062, 50576, 102132, 219211, 201512,
    325287, 252523, 142691, 88247, 219263, 21841, 109209, 47935, 109242, 169752, 175262, 109306,
    33444, 210582, 113668, 49388, 27387, 205600, 263146, 311015, 131033, 342718, 337473, 133584,
    109434, 113710, 188562, 98312, 98334, 109462, 22161, 103757, 219387]
private theorem eq36c450 : m36c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -2, 1) (1, 0,
  1) c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -2, 1) (1, 0, 1)
  (c36c0 ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [221774, 27471, 54786, 230804, 80196, 37833, 75451, 40785, 63153, 246909, 27783, 98400, 98417,
    83106, 49497, 129885, 100695, 67, 109525, 9323, 266, 151905, 214702, 100643, 38283, 31020,
    29888, 27708, 50213, 63189, 34764, 206, 80254, 31006, 52543, 63336, 109568, 31135, 85374,
    85425, 37261, 22599, 27952, 119709, 188593, 242701, 151941, 75957, 129412, 63280, 37244,
    236173, 34442, 22746, 56683, 170354, 31033, 49598, 51654, 51050, 203629, 31353, 35695, 200163,
    111857, 83367, 31644, 10928, 933, 279051, 109658, 127196, 50995, 77197, 75895, 134148, 23381,
    64199, 54006, 214371, 55706, 114174, 112101, 100247, 305252, 64584, 86038, 64607, 50243,
    86326, 234878, 51695, 1434, 160526, 38547, 302532, 31534, 225698, 50323, 200194, 1014, 82306,
    51708, 48394, 170300, 100971, 38738, 23928, 181368, 109695, 114367, 42341, 112191, 54634,
    80491, 28159, 104967, 23840, 109723, 28417, 50287, 23257, 1450, 81048, 56044, 202463, 76112,
    109743, 76136, 109674, 49872, 209809, 80589, 82245, 112038, 118924, 226186, 65215, 76904,
    67624, 202572, 68495, 241270, 30406, 92197, 51254, 201621, 48672, 57064, 109776, 114323,
    110068, 160920, 2132, 55776, 76321, 28413, 221476, 23908, 52965, 54578, 10095, 10534, 232648,
    80639, 82534, 311037, 77398, 98716, 38808, 87244, 203335, 11901, 50390, 101601, 184193, 11934,
    53382, 112393, 112160, 51883, 15255, 115081, 93690, 101642, 106062, 112633, 207437, 177310,
    203145, 110052, 209309, 39491, 3662, 235799, 276396, 122340, 54112, 84241, 94202, 262692,
    110181, 50467, 220220, 211890, 119276, 67068, 171551, 93998, 211940, 165861, 136201, 55917,
    136962, 64690, 41237, 63995, 64763, 83643, 173330, 209225, 51212, 2008, 103541, 322980,
    130452, 65449, 2121, 56532, 43215, 200322, 203738, 12567, 284204, 119136, 181701, 132365,
    209267, 109987, 101253, 14320, 102716, 306205, 13292, 200229, 85635, 114505, 112645, 85475,
    43296, 237325, 43323, 115205, 39446, 66860, 2757, 209280, 43401, 210637, 243597, 110138,
    118244, 112709, 3762, 232744, 83880, 144535, 57436, 110173, 88747, 165625, 223630, 115279,
    36397, 265394, 152195, 114642, 309521, 101818, 68055, 2966, 166429, 13697, 52073, 202704,
    237988, 42841, 221495, 25837, 110314, 43680, 200964, 192375, 225794, 115477, 171709, 78729,
    69053, 87684, 115753, 321978, 350931, 4857, 69342, 198399, 116096, 204149, 197073, 279360,
    110575, 5481, 182070, 110623, 334736, 116576, 116682, 87876, 327277, 225958, 198716, 327709,
    187418, 18661, 201872, 135707, 60491, 18738, 349611, 212868, 223044, 18817, 310631, 199007,
    158411, 8245, 168578, 264451, 361664, 8429, 84963, 360444, 348893, 347026, 86620, 73335,
    294565, 96940, 258341, 162305, 267169, 324560, 172424, 362177, 117098, 342929, 196521, 199289,
    110793, 199404, 213283, 188059, 270852, 180401, 205400, 99450, 97645, 142195, 250121, 110921,
    74494, 194768, 278338, 172482, 301492, 357883, 108787, 250750, 199913, 229805]
private theorem eq37 : m36 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -4, 3) (1, 0, 1) c37
  = m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [27443, 22299, 82019, 102343, 50752, 37306, 235649, 202227, 285, 54975, 75919, 98432, 88396,
    63450, 256852, 144737, 99556, 9532, 159118, 31049, 137240, 226087, 88415, 51113, 219454,
    37662, 55167, 27733, 86888, 296429, 190126, 65827, 22485, 224046, 1384, 1655, 155275, 100826,
    82191, 55567, 12054, 65226, 3560, 75644, 38300, 85328, 63766, 249240, 98607, 41192, 102539,
    114099, 257551, 102797, 99968, 226286, 336800, 210059, 30378, 41710, 11794, 112285, 316760,
    77519, 111676, 13325, 132408, 32031, 122273, 43812, 78348, 119171, 48730, 101318, 211329,
    101775, 112736, 48601, 43628, 81477, 48893, 111347, 195406, 122769, 300660, 111221, 99127,
    297966, 139768, 337877, 111413, 72703, 96236, 154875, 348807, 264475, 294451, 252190, 359759,
    210559, 113418, 199562, 113481, 111450, 111471]
private theorem eq38 : m37 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -8, 7) (1, 0, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 20 30 m38 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [27443, 22299, 30958, 40854, 202227, 75823, 285, 54975, 518, 86794, 98432, 63450, 104211,
    111642, 144737, 170034, 100623, 31049, 99556, 226087, 86888, 41173, 170714, 224046, 55167,
    80386, 51113, 111564, 197649, 190127, 23000, 111529, 1384, 1655, 23048, 56008, 82367, 63835,
    10066, 296429, 82177, 111590, 55567, 51199, 65226, 24422, 242056, 78664, 123233, 63321, 85328,
    63766, 27865, 249224, 100826, 98607, 41196, 1171, 100867, 111142, 114099, 265339, 102797,
    51738, 325885, 230025, 173465, 41710, 316760, 253007, 111676, 119171, 101318, 211329, 177597,
    195476, 67099, 161815, 252474, 36447, 170905, 166517, 156456, 195406, 309408, 300660, 111731,
    204007, 350375, 111413, 72703, 359565, 96236, 152628, 205104, 359759, 210558, 113481, 21378,
    321942, 286785]
private theorem eq39 : m37 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -8, 5) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [63, 102343, 37191, 29852, 37306, 75545, 222134, 54975, 37273, 50752, 27927, 22924, 40854,
    75644, 86794, 146651, 9532, 31274, 146679, 99556, 85874, 111642, 134066, 111564, 296429,
    10951, 85828, 22787, 184814, 109609, 88415, 1006, 134914, 80386, 83383, 37976, 65827, 166517,
    31049, 27865, 22841, 41173, 12054, 51199, 51420, 170451, 51223, 30244, 11794, 230075, 106099,
    138520, 219454, 111882, 38300, 184576, 1382, 249224, 98607, 102539, 111142, 170525, 786,
    303389, 35651, 265339, 51738, 210059, 30378, 249335, 25291, 316760, 12528, 189013, 156146,
    33978, 153799, 153336, 250523, 51991, 48730, 66908, 295107, 28310, 42604, 43628, 67099, 36447,
    242056, 122669, 195406, 172742, 206121, 330932, 192609, 314189, 252052, 36840, 338352, 125631,
    252190, 20757, 113418, 354685, 130920]
private theorem eq40 : m37 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -8, 5) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [63, 82019, 22299, 37193, 102343, 37306, 29852, 37273, 50752, 22924, 137137, 40854, 144737,
    235649, 99556, 224046, 9532, 63450, 226087, 31274, 134066, 51113, 37662, 88415, 134914, 27733,
    22841, 37976, 92659, 190126, 65827, 119899, 50740, 9683, 111088, 155275, 159006, 41173,
    144467, 12054, 51223, 30244, 197865, 11794, 33978, 231799, 173, 219454, 75644, 38300, 184576,
    1006, 1382, 1655, 55727, 63766, 249224, 102539, 111142, 114099, 51738, 92609, 210059, 30378,
    249335, 316760, 77548, 250523, 222452, 78348, 48730, 295107, 101775, 112736, 28310, 42604,
    48892, 111347, 242056, 195406, 206121, 111221, 330932, 139768, 96236, 154875, 239354, 125629,
    252190, 20111, 20757, 130920, 331200]
private theorem eq41 : m37 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -8, 7) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [219399, 80196, 37191, 34164, 37833, 75451, 50719, 54858, 246909, 30958, 63153, 27783, 75545,
    264, 75552, 98417, 9323, 100623, 214702, 109525, 99556, 31020, 127083, 29888, 54975, 31049,
    40854, 63189, 63336, 111882, 55338, 80254, 111529, 86794, 188597, 164405, 151941, 85374,
    226008, 111642, 275239, 48302, 63280, 242701, 37244, 52752, 170034, 222134, 184814, 111865,
    117862, 219514, 111824, 31623, 10951, 279051, 31033, 109609, 114174, 76113, 111142, 111907,
    933, 37976, 89149, 184859, 249224, 63995, 109674, 30068, 170128, 22787, 49598, 37251, 104211,
    518, 1171, 56008, 23477, 64199, 23908, 109695, 50421, 64584, 112021, 297, 200163, 184576,
    80386, 57646, 1434, 10066, 170525, 112101, 111930, 35691, 112010, 41173, 88446, 127196, 27865,
    111564, 35574, 112038, 65215, 130452, 170714, 215706, 293960, 63321, 1638, 160920, 51708,
    22903, 202463, 117995, 54578, 303389, 225698, 226186, 190127, 28714, 23840, 23381, 41397,
    1738, 51199, 51738, 93573, 42065, 51254, 76981, 12405, 112160, 112202, 12420, 85475, 209309,
    67329, 290491, 55917, 98607, 38738, 48378, 41261, 41414, 213721, 265339, 171038, 112332,
    102846, 109929, 1801, 76588, 30111, 24422, 30244, 65473, 42341, 112393, 12567, 112543, 58721,
    15255, 110022, 112633, 207437, 112645, 230075, 3571, 252915, 153336, 250523, 138520, 238098,
    243597, 118244, 58366, 2834, 112694, 98981, 112709, 38035, 66908, 115302, 195476, 111683,
    32466, 242056, 78664, 123233, 41967, 114895, 225794, 132577, 190188, 122843, 305272, 82729,
    24196, 30301, 176743, 28729, 10429, 64690, 41237, 41196, 23257, 83336, 41210, 88952, 51350,
    155816, 92064, 102797, 36140, 2006, 53347, 290403, 252327, 92231, 173465, 50390, 43264,
    252850, 242126, 14239, 215740, 275843, 207415, 90157, 253007, 92277, 58056, 337511, 138859,
    111676, 192301, 115205, 66860, 52585, 112656, 153799, 115237, 112464, 93767, 99686, 4533,
    110138, 98960, 57349, 276396, 83880, 271316, 223435, 3875, 211857, 147637, 262342, 42604,
    15483, 112825, 114740, 67099, 198328, 273020, 186276, 42841, 252474, 36447, 39627, 25789,
    14956, 170905, 171618, 84340, 122642, 166517, 35020, 226953, 225168, 110314, 93369, 112927,
    15491, 200964, 112486, 112938, 12862, 35029, 78729, 165894, 181619, 128603, 14123, 271259,
    52150, 93470, 131880, 113061, 329331, 295195, 115753, 110390, 94399, 334735, 87709, 205731,
    233132, 241807, 333799, 342818, 43990, 139499, 359719, 90567, 113145, 204145, 116214, 266328,
    198556, 113173, 70008, 287490, 110575, 212234, 70254, 116576, 16733, 182171, 90675, 116748,
    294125, 94634, 220544, 113222, 116805, 110681, 335613, 225266, 113247, 355436, 139951, 113302,
    5933, 268074, 322283, 293330, 96052, 233994, 135707, 60491, 346309, 223044, 79580, 349646,
    310617, 79613, 179489, 280709, 96439, 60942, 252052, 304535, 358851, 125116, 36840, 314192,
    158411, 287150, 306118, 345276, 61197, 264434, 150642, 361664, 343454, 286288, 125631, 189683,
    258341, 172424, 50519, 281051, 361912, 237525, 113349, 188059, 180340, 103874, 203101, 255362,
    264823, 34105, 117331, 224772, 250750, 313339, 276134, 109186, 344979, 314463, 358393, 109366,
    324817, 98350]
private theorem eq42 : m36 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -4, 1) (1, 0, 1) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [221774, 27443, 27471, 54786, 40262, 40785, 151905, 49501, 83106, 75823, 63274, 113753, 9142,
    98432, 50213, 38283, 27708, 236173, 75957, 34764, 52543, 119709, 50243, 76267, 31006, 27952,
    75895, 54006, 203629, 50995, 56683, 35646, 23000, 22599, 86326, 234878, 55706, 51695, 28417,
    55849, 63835, 296429, 10534, 76904, 82306, 80742, 23048, 82367, 109743, 76136, 160526, 83367,
    80589, 82245, 82177, 109658, 31534, 232648, 80639, 41498, 272844, 30406, 197849, 38808, 11901,
    213788, 12546, 177310, 101734, 1014, 1384, 28050, 28413, 109723, 35825, 56044, 221476, 114150,
    76459, 49872, 209809, 164534, 197287, 56532, 102435, 43215, 316760, 203738, 111651, 185629,
    119136, 306205, 211314, 114505, 32349, 110068, 3762, 232744, 144535, 122340, 101318, 50467,
    223630, 132484, 2966, 93998, 146062, 25837, 92442, 114921, 69342, 198399, 84485, 111402,
    350375, 87876, 111413, 327709, 119018, 18738, 349611, 212868, 18817, 60770, 250411, 330818,
    264451, 330063, 96817, 96940, 308317, 342929, 199404, 117152, 205400, 142195, 250121, 110873,
    302448]
private theorem eq43 : m42 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -8, 3) (1, 0, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 20 30 m43 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [54786, 40262, 9166, 48192, 131336, 127026, 80225, 63274, 49501, 82096, 50740, 27708, 9415,
    163201, 50796, 9303, 9142, 98432, 113753, 38283, 151905, 52543, 170354, 114058, 119709,
    236153, 185089, 99596, 232539, 76423, 75823, 76267, 75714, 34775, 267248, 56683, 296429,
    35646, 190021, 55097, 86326, 80742, 23048, 63835, 151967, 109658, 80639, 165194, 164909,
    272844, 170451, 166182, 23223, 160494, 28413, 101107, 50287, 63781, 55849, 102528, 109743,
    38599, 76459, 175435, 131627, 82177, 197287, 197923, 11901, 144972, 58716, 181455, 211314,
    190267, 77044, 57526, 82478, 28050, 1468, 100867, 82367, 221476, 114150, 261253, 117945,
    51223, 265368, 173442, 102435, 81316, 57129, 11399, 37389, 185629, 247204, 92979, 114467,
    13292, 114505, 163103, 176885, 243785, 207440, 185682, 101734, 106099, 181589, 103631, 3762,
    90196, 177579, 138934, 68104, 230124, 156609, 215592, 115397, 114860, 87347, 177653, 77789,
    213774, 165094, 136660, 315144, 257667, 274896, 52165, 198430, 256411, 113946, 111402, 275976,
    266773, 268966, 18738, 271943, 235573, 179415, 39908, 96482, 250411, 336311, 224626, 330063,
    308317, 321135, 292528, 61814, 187999, 85056, 326194, 205400, 117311, 142195, 114009, 260594,
    353667, 169904, 270930, 343710, 297172]
private theorem eq44 : m42 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -8, 1) (1, 0, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [221774, 63, 48192, 131336, 164287, 49501, 83106, 50740, 9415, 163201, 50796, 30040, 52944,
    113753, 75908, 54911, 52720, 100695, 75636, 85828, 185089, 170354, 9142, 203629, 75823, 83383,
    9782, 51654, 112080, 76267, 234878, 1468, 11084, 32192, 10534, 1817, 170451, 37922, 3567,
    82306, 80491, 170300, 63781, 111129, 87102, 10095, 160526, 10995, 146788, 151967, 131627,
    197776, 261734, 147303, 166182, 56532, 318881, 181455, 190267, 2757, 144535, 85651, 177661,
    1014, 80742, 103919, 28050, 101107, 1450, 82367, 54006, 175435, 185853, 164828, 51212, 164931,
    92149, 197923, 25291, 265368, 236291, 173442, 247436, 33744, 102435, 30262, 144972, 185629,
    189013, 14261, 247204, 92979, 14320, 128287, 176885, 243785, 185682, 13423, 181589, 110068,
    87490, 67742, 287323, 90196, 67815, 258798, 219830, 223630, 206638, 138934, 215592, 278010,
    12796, 173604, 114860, 175828, 195401, 24885, 258921, 240449, 52165, 69342, 274543, 256411,
    54701, 161012, 111413, 327699, 343296, 184074, 158250, 268966, 179415, 39904, 8014, 96482,
    298607, 277170, 224626, 289937, 277465, 322639, 187999, 360005, 118738, 234610, 288592,
    130920, 200732, 359858]
private theorem eq45 : m42 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -8, 1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [221774, 63, 27471, 54786, 29852, 27927, 164287, 49501, 83106, 50740, 163201, 102343, 34442,
    34764, 50213, 100695, 27708, 75636, 22710, 38283, 236173, 75957, 170354, 9142, 279716, 85828,
    9782, 119709, 51654, 54006, 50995, 83367, 83383, 203629, 38547, 10534, 22599, 234878, 82306,
    75895, 1468, 56040, 76267, 10095, 10995, 100358, 51991, 1014, 86326, 10149, 76321, 160526,
    109658, 170451, 30378, 30406, 65449, 166182, 56532, 114323, 87244, 11901, 190267, 177310,
    2757, 181589, 219454, 38296, 1382, 104773, 55706, 77197, 63781, 247058, 1450, 87102, 109743,
    49872, 164534, 185853, 12054, 82534, 51212, 155881, 202572, 25291, 200194, 109776, 43215,
    35977, 14219, 203738, 12528, 12546, 318881, 119136, 189013, 14320, 13292, 156146, 114505,
    33978, 203145, 243785, 207440, 110068, 39491, 119135, 67742, 287323, 232744, 144535, 122340,
    48730, 258798, 54112, 223630, 41845, 2966, 114697, 93998, 146062, 52165, 69342, 186394,
    330932, 198430, 107192, 189291, 182070, 327709, 268966, 18738, 212868, 60770, 96482, 199007,
    298607, 8429, 96817, 308307, 305857, 277465, 338370, 145297, 172435, 337841, 187999, 205400,
    62469, 288592, 130920, 240010]
private theorem eq46 : m42 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -8, 3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [221774, 219399, 63, 37191, 34164, 214792, 37833, 75451, 37306, 29852, 50719, 9142, 75545, 9323,
    264, 222134, 50740, 164287, 50796, 245, 163201, 22710, 29888, 75636, 49501, 127083, 83106,
    38332, 63336, 75908, 40854, 85828, 52720, 100695, 85374, 151941, 214968, 85874, 275235,
    184814, 134066, 111088, 507, 9638, 30021, 203629, 226008, 41064, 111824, 170525, 10951,
    111928, 9504, 37261, 9782, 463, 76113, 83383, 303389, 933, 151967, 10534, 22787, 49598,
    158983, 200163, 76267, 160526, 155485, 316189, 164534, 185, 319, 109609, 76136, 37976, 35651,
    41173, 38296, 158968, 184576, 80386, 23381, 1450, 23477, 64199, 87102, 37960, 10095, 1014,
    75825, 164716, 1468, 170318, 111142, 54006, 786, 134914, 51654, 234878, 1638, 1382, 111129,
    109695, 261734, 37922, 1006, 82306, 3219, 76321, 75895, 63781, 247058, 10995, 51212, 1801,
    302544, 51223, 42182, 3567, 51463, 56532, 224344, 222277, 12405, 241618, 198165, 12528,
    318881, 112543, 14320, 200940, 135191, 51991, 112709, 166517, 134685, 171709, 115526, 10149,
    55943, 1142, 215177, 27865, 111564, 170300, 23257, 48378, 1511, 41261, 197776, 81076, 265339,
    155816, 42067, 102846, 170451, 30406, 30111, 130452, 41487, 30240, 166182, 65473, 173478,
    49680, 51883, 252850, 35977, 132305, 12567, 58721, 222393, 190267, 242347, 230075, 153336,
    2757, 3660, 58366, 222587, 144535, 258798, 66908, 278010, 320256, 175828, 15491, 173992,
    118418, 25896, 64011, 104773, 164682, 41397, 56187, 2187, 90965, 185853, 1738, 92064, 51738,
    184156, 2008, 164931, 290403, 76957, 12348, 25291, 147303, 252327, 92231, 173465, 53124,
    35777, 43215, 30262, 104007, 14219, 144972, 181455, 275843, 267547, 185604, 207415, 36232,
    248950, 36268, 112608, 3571, 243785, 106099, 138520, 181589, 110068, 210637, 52595, 3695,
    99686, 87490, 67742, 4598, 287323, 226594, 276499, 93841, 166803, 166321, 223630, 53162,
    93966, 41845, 118304, 114697, 3008, 273020, 67175, 186276, 308894, 39627, 25789, 215592,
    25799, 12796, 29274, 198079, 24817, 341885, 173942, 24837, 29326, 242056, 84340, 122642,
    41941, 42926, 225168, 51642, 93369, 114895, 12862, 177661, 329331, 296452, 69282, 159860,
    52165, 69342, 186394, 43990, 198430, 139499, 203270, 189291, 16005, 16107, 309205, 54701,
    5354, 183981, 212226, 5509, 116576, 116682, 298003, 44431, 294081, 91252, 327709, 263937,
    273372, 343296, 295779, 158176, 346309, 268966, 234054, 223044, 79580, 212941, 46381, 8014,
    130691, 36840, 314192, 298607, 287150, 345276, 362514, 299998, 201952, 289937, 332190, 30741,
    351529, 252414, 158716, 19936, 322639, 347377, 229301, 354645, 117096, 187999, 319744, 107992,
    180336, 191531, 20602, 108186, 62469, 205442, 108314, 34105, 210830, 102066, 108461, 351679,
    52682, 264932, 339080, 130920, 21621, 361429, 200732, 194863, 199913, 359858, 300098, 265106,
    52474, 49344, 319899, 296391]
private theorem eq47 : m36 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -4, 1) (1, 0, 1) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [27471, 80196, 54786, 230804, 246909, 9170, 102343, 40864, 109525, 75734, 38283, 80254, 219454,
    50752, 214702, 27708, 111882, 188593, 50213, 236173, 31274, 206978, 50421, 22924, 34442,
    164405, 1500, 83367, 206, 111529, 111642, 23908, 54578, 35691, 51254, 85475, 206998, 51708,
    55917, 249224, 1434, 112010, 225698, 100358, 114367, 51416, 226186, 336811, 112645, 177310,
    39501, 119135, 238098, 112487, 297, 50995, 160920, 55706, 10165, 23928, 82163, 12054, 311037,
    210059, 76588, 155881, 202572, 215373, 53382, 43264, 51896, 251774, 203738, 12546, 33978,
    52585, 110138, 276396, 38035, 101818, 67099, 198328, 165833, 93305, 112927, 274543, 359719,
    44348, 60300, 314189, 96439, 145297, 362177, 337841, 188045, 202047, 240010, 47768, 229826]
private theorem eq48 : m47 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, -8, 3) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [63153, 246941, 30958, 9415, 40262, 214702, 102343, 169972, 52944, 54975, 111882, 63396, 9296,
    113753, 75803, 100623, 54911, 91463, 188597, 185103, 11084, 172, 164405, 38480, 1254, 111529,
    57646, 120555, 22986, 297, 10005, 10429, 38738, 112080, 10066, 91682, 237902, 190040, 35691,
    215706, 85475, 238098, 160920, 80491, 159328, 101107, 249224, 109710, 35574, 146788, 112010,
    89977, 226186, 76588, 235512, 164953, 66328, 195401, 112486, 1648, 55917, 1207, 1152, 103468,
    54578, 1525, 225698, 102797, 93573, 336811, 109929, 190127, 243429, 265368, 2735, 112202,
    43264, 133688, 183646, 258644, 251774, 112645, 33978, 185682, 176588, 39491, 232866, 112464,
    4572, 276396, 83880, 38035, 112729, 183330, 92421, 165833, 173604, 86449, 112927, 238256,
    200444, 274543, 198349, 177954, 359719, 16733, 158167, 184074, 158250, 79603, 232049, 96439,
    141137, 201364, 224626, 150642, 290060, 102057, 250092, 218792, 282308, 203101, 360005,
    118738]
private theorem eq49 : m47 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, -8, 1) (1, 0, 1) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 20 30 m49 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [32, 22304, 29817, 230804, 40262, 22521, 22419, 137137, 22378, 38283, 102343, 82084, 52944,
    22924, 35514, 949, 246941, 48269, 172, 111882, 23007, 297, 31274, 86920, 91463, 54911, 296675,
    164405, 76619, 1152, 35585, 9296, 242894, 10005, 10428, 249224, 131127, 1254, 170498, 91682,
    35691, 42426, 166297, 251774, 39501, 249186, 50995, 101107, 1043, 1234, 1610, 1500, 38936,
    1525, 146788, 3232, 336811, 164953, 2111, 25330, 11398, 51896, 66039, 133688, 115070, 33978,
    185682, 176588, 232866, 112465, 4572, 210193, 171323, 154199, 38035, 112729, 138977, 207633,
    341821, 198349, 177954, 357068, 201364, 224626, 99410, 20318, 282308, 231121, 20636, 203097,
    352768, 118738, 292804, 323283]
private theorem eq50 : m47 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, -8, 1) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [22304, 27471, 29817, 80196, 230804, 9170, 40262, 102343, 22419, 40864, 137137, 38283, 91412,
    214702, 206978, 242685, 82084, 54911, 91463, 52944, 35514, 31274, 242801, 75734, 22924, 34442,
    131127, 279051, 100358, 206998, 38738, 91682, 237902, 206, 80254, 10005, 1043, 1500, 190042,
    22986, 215706, 177310, 85475, 39501, 119135, 238098, 249186, 50752, 50995, 1401, 23351,
    120590, 109710, 91787, 82163, 35695, 226186, 210059, 76588, 81276, 202572, 128093, 215373,
    43264, 51900, 183646, 42426, 166297, 251774, 12546, 112645, 33978, 248913, 14556, 201330,
    58327, 110173, 138653, 101818, 86449, 112487, 138977, 261953, 198345, 177954, 359719, 44348,
    267917, 36604, 84561, 314189, 150642, 290060, 19904, 145297, 188045, 361068, 151260, 251471,
    202047, 292804, 47768]
private theorem eq51 : m47 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, -8, 3) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [221774, 27471, 54786, 63, 230804, 80196, 37193, 37833, 214792, 75451, 37306, 37273, 29852,
    9170, 102343, 222134, 83106, 151905, 40864, 49501, 100695, 91412, 266, 29888, 50752, 40854,
    185, 219454, 50213, 137137, 38283, 206, 38332, 214702, 50740, 99556, 27708, 63336, 85874,
    75636, 22924, 109568, 22710, 85425, 80254, 22787, 151941, 9532, 152848, 111088, 31274, 9638,
    206978, 49598, 63319, 85828, 170525, 236173, 34442, 9590, 22841, 100358, 85374, 158983, 9683,
    109609, 51050, 933, 151967, 35695, 41173, 27647, 9504, 37244, 200161, 1006, 203629, 64619,
    50323, 134914, 1014, 82306, 64199, 23928, 160526, 305252, 279051, 37976, 10534, 38300, 184576,
    50995, 51654, 51695, 22899, 170300, 109715, 23381, 76267, 83383, 10928, 31388, 35651, 164534,
    144467, 234878, 48394, 76136, 10095, 54006, 48336, 80589, 64607, 37261, 28159, 1434, 134148,
    1450, 102539, 56187, 197795, 12054, 170451, 65827, 51223, 128093, 51254, 48672, 42341, 12405,
    51896, 35977, 144516, 222393, 85475, 2757, 110068, 94202, 262692, 166517, 50243, 1382, 55706,
    75895, 23257, 10437, 1511, 91787, 111142, 81076, 1742, 118924, 226186, 210059, 78148, 68495,
    221809, 51238, 30406, 30111, 42182, 30240, 3567, 56532, 41701, 11794, 87244, 215350, 43264,
    56635, 156570, 198165, 12528, 284204, 101253, 114442, 177310, 153336, 138520, 209309, 39501,
    3660, 51991, 4598, 112709, 48730, 50467, 29326, 171709, 25896, 64011, 160920, 76321, 75825,
    56044, 87102, 41210, 30196, 52965, 173330, 92609, 67624, 81276, 249335, 202572, 25291, 130452,
    65449, 185293, 200194, 57882, 57064, 86410, 43215, 203335, 50390, 184193, 215373, 53382,
    30262, 109878, 42426, 200322, 12546, 318881, 109987, 15286, 92277, 14320, 156146, 106062,
    144917, 99766, 230075, 33978, 43323, 52585, 153799, 51945, 43401, 222452, 14556, 67742,
    287323, 110156, 87516, 83880, 144535, 258798, 93841, 166321, 223630, 28310, 42604, 115326,
    83953, 119276, 43628, 161815, 263098, 48892, 32466, 24804, 341885, 146062, 86449, 93369,
    15491, 114895, 112487, 114928, 138977, 207553, 69026, 69053, 211132, 52165, 69342, 198385,
    206121, 330932, 267917, 225958, 263923, 85768, 292141, 158176, 349611, 212868, 314189, 343362,
    96439, 298607, 351445, 362514, 8429, 338352, 252414, 145478, 145297, 252190, 362177, 337841,
    199289, 239654, 188045, 343561, 20757, 62469, 251471, 202047, 102319, 210830, 108461, 351679,
    266889, 301492, 21348, 130920, 240010, 250750, 361429, 200732, 47768, 199913, 47785, 265106,
    52474, 229826]
private theorem eq52 : m36 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -4, 3) (1, 0, 1) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [22299, 98400, 82019, 129885, 246909, 119831, 242685, 9317, 63115, 226087, 75957, 67, 31006,
    63450, 249224, 23908, 173, 235649, 119899, 224046, 51113, 50287, 54578, 302532, 145497, 54634,
    27733, 30150, 197865, 250814, 112285, 84241, 220220, 27952, 111857, 136201, 10013, 2132,
    51708, 243057, 155275, 91041, 85891, 48476, 237265, 31534, 112038, 311037, 51465, 11901,
    105963, 317386, 77548, 203145, 110052, 78348, 88515, 211075, 57436, 114642, 68055, 202704,
    200419, 165048, 166554, 111221, 198410, 201050, 198668, 36604, 154875, 168578, 96940, 333466,
    324560, 205400, 250121, 214570]
private theorem eq53 : m52 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, -8, 7) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [219399, 75545, 246909, 129885, 109525, 163201, 146651, 9323, 9142, 111882, 279716, 242701,
    184814, 50421, 86794, 23908, 10951, 31006, 75734, 50287, 111857, 51708, 27733, 215177, 54578,
    303389, 109658, 31534, 112002, 106099, 297, 319, 9782, 54634, 27865, 247058, 1468, 114367,
    311037, 147303, 51883, 252850, 78241, 12567, 190267, 3571, 203145, 163610, 13423, 210637,
    3695, 66908, 84241, 78397, 43605, 67068, 67099, 202704, 36447, 111347, 93305, 172742, 118418,
    16005, 139768, 335289, 287150, 96817, 308307, 324560, 187999, 205400]
private theorem eq54 : m52 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, -8, 5) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 20 30 m54 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [22304, 219399, 50796, 129885, 22419, 163201, 146651, 75545, 9142, 242685, 507, 184814, 235649,
    119831, 9625, 206998, 10951, 173, 1468, 52720, 75698, 319, 35514, 11046, 27733, 30150, 155275,
    1043, 170498, 250786, 22986, 252850, 132305, 105909, 106099, 134685, 75734, 215177, 27865,
    91041, 247058, 164716, 1500, 261453, 48476, 237265, 164837, 184156, 146604, 147303, 51465,
    51883, 251774, 78241, 135191, 3571, 13423, 181589, 66908, 166803, 4165, 173942, 172742,
    261953, 177954, 16005, 16107, 36604, 84561, 287150, 201952, 19904, 324560, 187999, 318006,
    20970, 292804]
private theorem eq55 : m52 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, -8, 5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [22304, 219399, 82019, 35272, 246909, 129885, 63115, 163201, 146651, 242685, 9317, 119831,
    31188, 9625, 184814, 235649, 31006, 48189, 10951, 22986, 173, 119899, 99645, 27952, 302532,
    247291, 34226, 31438, 23113, 206998, 51113, 27733, 30150, 155275, 30063, 120817, 197865,
    250814, 106099, 134685, 319, 111857, 10013, 215177, 243057, 50287, 91041, 100971, 85891, 1500,
    23908, 237265, 31534, 65806, 164931, 147303, 11231, 270301, 105909, 135191, 13423, 78348,
    88515, 211075, 57436, 220220, 43613, 202704, 165048, 172742, 177954, 16005, 36604, 168578,
    333466, 324560, 250121]
private theorem eq56 : m52 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, -8, 7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R11.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,-4,3) (1,0,1) R11.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,-4,1) (1,0,1) R11.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done5 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,-8,3) (1,0,1) R11.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,-8,1) (1,0,1) R11.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,-8,1) (1,0,1) R11.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,-8,3) (1,0,1) R11.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done4 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,-4,1) (1,0,1) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,-8,7) (1,0,1) R11.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,-8,5) (1,0,1) R11.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,-8,5) (1,0,1) R11.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,-8,7) (1,0,1) R11.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done9 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,-4,3) (1,0,1) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,-2,1) (1,0,1) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,-2,-1) (1,0,1) R11.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done17 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-8,-1) (1,0,1) R11.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq17
    sp17
private theorem done18 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-8,-3) (1,0,1) R11.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-8,-3) (1,0,1) R11.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-8,-1) (1,0,1) R11.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done16 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-4,-1) (1,0,1) R11.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-8,-5) (1,0,1) R11.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-8,-7) (1,0,1) R11.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-8,-7) (1,0,1) R11.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-8,-5) (1,0,1) R11.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done21 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-4,-3) (1,0,1) R11.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,-8,-5) (1,0,1) R11.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,-8,-7) (1,0,1) R11.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,-8,-7) (1,0,1) R11.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,-8,-5) (1,0,1) R11.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done26 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-4,-3) (1,0,1) R11.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,-8,-1) (1,0,1) R11.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,-8,-3) (1,0,1) R11.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,-8,-3) (1,0,1) R11.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,-8,-1) (1,0,1) R11.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done31 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-4,-1) (1,0,1) R11.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-2,-1) (1,0,1) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-8,7) (1,0,1) R11.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-8,5) (1,0,1) R11.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-8,5) (1,0,1) R11.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-8,7) (1,0,1) R11.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done37 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-4,3) (1,0,1) R11.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-8,3) (1,0,1) R11.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-8,1) (1,0,1) R11.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq44
    sp44
private theorem done45 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-8,1) (1,0,1) R11.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-8,3) (1,0,1) R11.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done42 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-4,1) (1,0,1) R11.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,-8,3) (1,0,1) R11.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done49 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,-8,1) (1,0,1) R11.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq49
    sp49
private theorem done50 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,-8,1) (1,0,1) R11.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,-8,3) (1,0,1) R11.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done47 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-4,1) (1,0,1) R11.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,-8,7) (1,0,1) R11.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done54 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,-8,5) (1,0,1) R11.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,-8,5) (1,0,1) R11.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,-8,7) (1,0,1) R11.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done52 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-4,3) (1,0,1) R11.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-2,1) (1,0,1) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 19 29 dirs19 dirs29 (5,3,3) (0,-1,0) (1,0,1) R11.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 19 29 dirs19 dirs29 (5,3,3) (0,-1,0) (1,0,1) R11.union 0 :=
  done0

end Sun273568.Quad.Geo6.R11.NegY
