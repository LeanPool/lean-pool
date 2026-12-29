/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R08Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R08.NegY
/-- Packed bitset 0 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask0 : Nat := sunMask% [
  "aaaaaffffffffafababbbbfbbbbbbbaaeffbfeeeefeeeeeefbbffbaabeafafafaafffffffbbbffefeeeeaa",
  "fbaaabfaaaffffffbbffbbfeeefefbfbbb22222233b73ffa6332a22222g13/6f666f76666faeeba227626g",
  "12/e22222222a2aaaefaea2f322fffffff3f3bbf2227222f322baabaabbbfbffaaefaaaaaaaaaaaaaeaaaf",
  "bfeefeffffffffaaeaaeefeeeefefefffffffeaabaaeaaeaaaaebabaefaaafffffffbfbfbfffffffafbeb3",
  "22e3233bffffa2e32766e7ffeaebbbaaefff66ef6ff7e76faeeba323e36g12/722e32b22e32baffbab6fef",
  "2ffffffbfffbb322effffffff22b2f633b7fff6e6f622a2f6faaffe22a2f7f6f6f666eef6faaffeffffff2",
  "3aff6ffffff6fa2f6ffffffaaebfeb2f2f6ffffff33f3f7f6aaf722f3f62f222237f73ff73333262222aea",
  "bfa2622f3f66666666766fefeaa26b6f6afafaag12/27a226ffffffa6f222ffffff37f3bbffffff66f7662",
  "2f22233f73ffff2f262f322abfaaa22fffff6f66f67f666fefeeeaaffaeabffaaffffff66f66e22f222aaf",
  "baaa2f272ffffff73f3b33ff23222f3222f6f2233b73ff3223223222fabaaaa2322f3ffeefe676766ffaee",
  "aabbfae232f22ffffffe32223abaeaaabefaaa7f222ffffff77f7f7776676ffffffffaafaffbfffffaafaf",
  "fabfaffeefeffaag10/eefefffffffffefeg14/bafaffaafafffbfafffag11/bfbffaafafffffa2232ff3b",
  "b7fff233f22222f3aaaafe2f23f3ff66f66666f6faaffa2636f6232ff2ffffffe222f22222faaeebfaaff2",
  "f2ffffff3ff3f332f2f233f7f332623233b73ff222ff333733aaafaa3333f3fffeef777f77faaeaa3f3626",
  "272f22ffffff6f22a2222222aaebaaa2f222ffffff33ffb3b22ff233f333ffffff33f7fff2f2f23333fbaa",
  "aefa6666f7f666f6666ff6faaefa2636ff23fffaffffff6222f23226f2aaebfag12/33f3f33222f2a2f3f2",
  "e3a32f3fb73ff3a3ff33b32fafabaf7ff7fff7e76f67e76ffbafaf23b72f67ef6fffffff6ff32fa3a32fab",
  "ebafe7f76fffffff33f3bf33a33f3bf33fbafaafbbbfbffaaabafeeeeebbaaaabaaafbfeeeeefeeeeefbbf",
  "bbbabeaeg13/aabaabbeaaabafbaabafaaag13/eeeffbafbafaaaaaffbbfbffafabfbaabafefeeefaaafff",
  "feeeeg13/aabeag19/bbaaafaaebbfbbffbfffffffbbfbbfbaabbfaafbafb733f33fb7fff7f3f377b333bf",
  "bbbb3733f3f77777g10/bb777777373f33fffffff73333bfbfbbbffbbbbfff33ffffff37f3b3ffffff3ff3",
  "33222a23fffffff33bf32322afaaaafb2f6ff3f666676666f7faafab2336af632fa3ffffff7f333322622f",
  "ffffffa2f2a3ffffff33f3b33262f322f323aabafabbbffffaaffaaaaafaafaafbaaaefbfffffffeeefefa",
  "aefafbbfffabaffaffffffeaaaffaaaafffaebfabafafbffffffbbfbfbbaaafaaffbfa7aa2223bb7fffa22",
  "32fa2223aaabaag12/6e66effbbfbf2ab63f2b2f62ffffff7b33332a222faaebaaaef222ffffffbbfbbb3a",
  "22722af3222f22263ff73ff22236222226faaaee236af7ffffff666666ffffff2a3f26abafaeffffff622a",
  "6633222eeaefafb2f226ffffff3bf3b7ffffffaaffaeaaaeaefffffff23e3fe66666faaeafaabefff666f6",
  "666666faaeeeeabfae333f37ffffff662626ffffffefefeea2f626ffffff33f7bf32263g13/33b7bff6e67",
  "622e226ffffff2fa2f7fee76666f666faaeaa33bf3723af22ffffffe2a22226e222ffffffa2f222ffffff3",
  "3f3bff2a233f2f32fffffff33b7bfffffff2222a6ffffffaeaaffff66efeeeeeefaaffeb33fb7232fa6fff",
  "fff662aa62f2ab6aaebaeb3ffb7ffffff33f3b73222b662f3a6feeeeeffffffffeefefeeeeffffffffeeef",
  "ffeeefefffffffeeeeeg19/eeeeefeeeeefeffeg26/effeefffffffbb7fff32232232323bbaaaa6722f3f7",
  "666f676676fbaeaaf3f6f6g13/bfbbb232222abebaae7ff6eg18/23f322abffeaffffffffeffeabafaaeba",
  "ffaabafffffefeeefefeeffffffabbfbeabbfaaffffffefafaeafafaaabefaaabffaafffffffbffbbfffff",
  "fabffaa222f22f3bf3ff22f33226f22aaafea223ff3f66f66666f66faffaa223f26f32f22ffffff666f676",
  "f6f76abefaaa3ff22ffffff33ffb3f2ff33affff2262ffa37b7fff6fff226a2f2aeeaff36a2fbf666fee66",
  "6f6ffaefa2e36ff67fffaffffff7733f32662ffafebfab6f3faffffffbffbfbffffff2ff3f22223363bb73",
  "ff22332222322aaabaa2a63f3f66767666f76faaffa2f376f232f22ffffffe22322322722ffffffa2f3a2g",
  "12/32233262ff22a223ffb3b7fff666ffe666ffababffa222fff6f6fffe66fffeaeffffffffb32ffffffff",
  "feaaaffa222ffaaebfffaf2ffffffffb7f3fff222ffa2ffff"]

/-- Packed bitset 1 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask1 : Nat := sunMask% [
  "aaaaaffffffffafababbbbfbbbbbbbaaaffbfeeeefeeeeeefbbffbaabeafafafaafffffffbbbffeeeeeeaa",
  "ebaaaafaaaffffffbbfbbbfeeefebbfbbb22222233b73ff22232222222g13/6f666f66666faaeba223626g",
  "12/622222222222aaebaaa2f322fffffff3f3b3f2223222f322aaaaaabbbfbffaaafaaaaaaaaaaaaaaaaaf",
  "bfeeeeffffffffaaeaaeefeeeefefefffffffeaaaaaaaaaaaaaebabaafaaafffffffbfbfbfffffffafbab3",
  "22e3233bffff22e32766e7fbaaebbbaaefff66e767f6e76faaeba323e36g12/722e32322e32baefbab2fef",
  "2ffffffbfffbb322effffffff22a2f633b7fff6e6f622a2f6faaffe22a2f7f6e6f666e6f6faaefeffffff2",
  "3aff6ffffff6fa2f6ffffffaaebfea2f2f6ffffff33f3f7f2a2f722f3f62f222237b73ff73333262222aea",
  "afa2622f3f66666666666fefeaa2636f6afafaag12/262222ffffffa6f222ffffff37f3b3ffffff66f7662",
  "2f22233f73ffff2f222f222aafaaa22fffff6f66f66f666fefeeeaaffaeabffaaffffff66f66622f222aaf",
  "baaa2f232ffffff33f3b33ff23222f3222f2f2233b73ff3223223222fabaaaa2322f3ffeefe676666fbaea",
  "aabbfae232f22ffffff632223abaaaaabefaaa3f222ffffff77f7f7776676ffffffffaafaffbfffffaafaf",
  "faafaffeefeffaafbffffffffeefefffffffffefeg14/aafaffaafafffbfafffag11/bfbffaafafffffa22",
  "22ff33b7fff222f22222f3aaaafa2f22f3ff66f66666f6faaffa2236f6232ff2ffffff6222f22222f2aaeb",
  "faaff2f2ffffff3ff3f332f2f233f3f322223233b73ff222ff333333aaafaa3333f3fffeef777f77faaeaa",
  "2f3626232f22ffffff6f2222222222aaebaaa2f222ffffff33ffb3322ff233f333ffffff33f7fff2f2f233",
  "33f3aaaafa6666f7f666f6666ff6faaefa2236ff23fff2ffffff6222f22222f2aaebfag12/33f3f33222f2",
  "22f3f223a32f3fb73ff3a3ff23a32fafabaf6fe7fff7e76f67e76ffbafaf23b72f67ef6fffffff6ff32f23",
  "a32fabebafe7f76fffffff33f3bf33a33f33f33fbafaafbbbfbffaaabafeeeeebaaaaabaaafbfeeeeefeee",
  "eefbbfbbbabeaeg13/aabaabaaaaabafbaabafaaag13/eeeffbafbafaaaaafbbbfbffafabfaaaaafefeeef",
  "aaaffffeeeeg13/aabeag19/aaaaafaaebbfbbffbfffffffbbfbbfbaabbfaafbaf3733f337b7fff7f3f337",
  "3333bfbbbb3733f3f77777g10/bb777777373f33ffffff773333bfbbbbbffbbbbfff33ffffff37f3b3ffff",
  "ff3ff333222223fffffff333f322222faaaafb2f2ff3f666676666f7faaeab223627232f23ffffff7f3333",
  "22222fffffffa2f223ffffff33f3b33222f322f323aaaafabbbffffaaffaaaaafaafaafbaaaafbfffffffe",
  "eefefaaefabbbfffabaffaffffffeaaaffaaaafffaebfaaafafbffffffbbfbfbbaaafaaffbfa2a22223bb7",
  "fffa2232fa2223aaaaaag12/6e666ffbbfbb2a363f2b2f22ffffff7b33332a222faaebaaaaf222ffffffbb",
  "fbbb3a22322af3222f22263ff73ff22236222226faaaae2222f7ffffff666666ffffff223f26abafaeffff",
  "ff622226222226aaefafa2f226ffffff33f3b7ffffffaaffaeaaaeaefffffff2263f666666faaeafaaaeff",
  "f666f6666666faaeaeaabfae333f37ffffff622626ffffffefefeea2f626ffffff33f7bf32263g13/33b73",
  "ff6e67622a222ffffff2fa2f3f6e66666e666faaeaa33bf3723af22ffffff62a22222a222ffffffa2f222f",
  "fffff33f3bff2a233f2f32fffffff33b7bfffffff2222a6ffffffaaaaffff66efeeeeeefaaffe333fb7232",
  "fa6ffffff6222a62f22b6aaebaeb3ffb7ffffff33f3b73222b622f3a6feeeeefffffffeeefefeeeeffffff",
  "ffeeefffeeefefffffffeeeeeg19/eeeeefeeeeefeffeg26/effeefffffff3b7fff32232232223abaaaa23",
  "22f3f7666f676676fbaeaaf3f6f6g13/bfbbb232222abebaae7ff66g18/23f322abffaaffffffffeffeaba",
  "faaabaffaabafffffefeeefefeeffffffabbfbeabafaaffffffefafaaafafaaabefaaabffaafffffffbffb",
  "bffffffabffaa222f22f3bf3ff22f33222f22aaafaa222ff3f66f66666f66faffaa223f26f32f22ffffff6",
  "66f676f6f76aaefaaa2ff22ffffff33ffb3f2ff332ffff2262ff237b7fff6fff22622f2aeaaff2622f3f66",
  "6f66666f6ffaefa2636ff27fff2ffffff7733f32622ffafebfaa6f3f2ffffffbffbfbffffff2ff3f222233",
  "233b73ff22332222322aaabaa2223f3f66767666f76faaffa2f372f232f22ffffff622322222322ffffffa",
  "2f322g12/32233222ff22a222ffb3b7fff666ffe666ffaaaaffa222fff6f6ffe666fffaaeffffffffa32ff",
  "fffffffeaaaffa222ffaaebfff2f2ffffffffb3f3ffb222ffa2ffff"]

/-- Packed bitset 2 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask2 : Nat := sunMask% [
  "fafaaffffffffafabfbbfbfbffffffeefffffefeeffeffeffbfffbffffffbffffeg19/efbaaaffefafffff",
  "ffbffbffffefefffbfbabffaabbfffffaefbbabeffag13/effeffffffffaffbaeaffbeg24/abefbeg13/bf",
  "fbfffeffefeffafbafbbebbg11/bfabafffffffeg17/afebfeefefeg25/efbbfaffbfafffffffbfbg28/ee",
  "g16/efffff7ff7ff7f77ffeefefffe7eg35/6g25/bfbff73fffff6eeff63eaf6ffffff63ebfff7fff766ef",
  "f6faeffeffffff73fff6g19/aebfef3g10/73fbf7ffeafffffbf6ffffff77f7fff77b3b2f62b2g13/6f676",
  "666776fefebae6f6ffbfefbeg24/e7f6f6ffffff37f3bfffffff67f776g126/77ff7fffffff3bf37ffffff",
  "ff373f7fffeg10/eefbebffafff6fa7g18/abefafa7f2f7ffffff77f7f77f6677g126/aafbff3bfffff2f3",
  "ff33f3ffffffff3ff3fffff6ff66f6fffaffffe6f6g26/aefbfffff3ffffffff3ff3ff3ff2ff37ffffbfea",
  "beffffffffeaffbfffbfffffffbffffffffeefffffffffefaeffffbfbfefaeg18/bfebaeaffeg12/bfbfef",
  "fefffbffffffffb3f7fff2f6fbg12/76f7fff7f6fe66fffefafefaffffff33g23/bg16/b3f3ff7ff2feb6f",
  "3faffffffbff7fff3e3fff3f3g15/7e7ffe7efffffffffe3f7fff7eg22/bebffe7f7fffffffffbfbffbff3",
  "fffff3ffbafaafbbfffffeebbbffeeeeg13/efeeffeeeeeffffbbfafeaeg24/bafbaabbfafag14/eeffbff",
  "fafaafbaffbfffffbffffbfebg15/eeeeg13/eafeag25/aeebffbbg18/ebbfaefbffbffbfb7ffffffff7ff",
  "77ff3bffffff3773f3f77777g10/bbf77777377fb7g18/bfffbbg12/37f3b7ffffff3ff333faeafbffffff",
  "f3fbfb2362afffffff6f7ff7f66677fffffffaefabf77faf736fa7g25/3f6fbffffff37f3b77f66f766ff6",
  "faafffebbg10/abeafeffffffaaeg10/eeefffaeefefbg31/bffbbfefffffffffbfbffbfeafeaffbfefaef",
  "fa3bfffffb7ffbff6ff3g18/6e6fffffffffefffff3b6ff6g18/eaeffaaffff2ffffffbbffff3f7ff6ffff",
  "fffffbaffff77fffe2fff36aafffffffff6bfffffffffeeeeg14/bg23/eefaff3f3fffffffffbf3bg26/27",
  "e3ff7f666ffffffbafffff666fe777777fffffffaffae337fb7g20/efeeb3f6feffffff33f7bf3f66g146/",
  "3373bfffffffaeebffff66ffeeeffeg36/baebfeb3g10/b3f3bf3f63be66f3beg14/efffffeeeffffffffe",
  "eg17/efeg32/eg29/efffefffffffff7fffff23bbf6323ffffffff63f3fff66fef6ff6ffffbbfff7f6g24/",
  "bfffbbeffffeg18/bff332ebffeaffffffffeffffbefaaffffffebeg11/efeeg13/bfffeg19/bffbbeffff",
  "efffffffbg10/efffaag126/7ff7fffeffff7ff7f6fffffffeg11/ef7f6fffffefef7ff7ffffeg23/effff",
  "feg18/7ff7ffffffffbbfffff2e3bb77f3f3fffffffff3fff6efe766eff6fbfffbeff7ef33efb6g24/a7f7",
  "f2g12/3fe3b6e6ffa3g120/"]

/-- Packed bitset 3 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask3 : Nat := sunMask% [
  "g13/eg29/effeg18/eg24/effffeg17/eg19/eg35/efffffefffeg24/effffeg23/efeffeg56/eg29/efff",
  "ffffbfag62/7ff7ffff77g10/7g36/7g54/7bfffffffff7eefff6fag10/7bfff6g19/bfffffbg15/7g11/6",
  "g16/bg22/7ffeff776feffbfe6g59/7f776g130/7g20/37bf7g14/eg11/efa7g19/befafb7fbf7fffffff7",
  "fff7ffff77g139/af3g14/3ff3fffff7ffeef7fffbffffeef7g26/aefffffff3ffffffff3ff3fffff3ff3g",
  "19/eg35/efafffffbfffffaeg20/efeg17/bffffffeg19/ag29/efffffbg11/bg23/bg19/bfffffffffeg1",
  "3/7ffffe7g26/eg11/eff7ffffeg23/efffeff7g17/7fffff7g15/eebbg35/bffag29/affbbbffbfbg18/b",
  "g18/bg41/affeg25/afeg63/77f3f3ff7ff7g10/bfffffff77ffb7g22/bbg12/7ff3b7ffffff7fff73g13/",
  "3g18/7ffff7g11/eefafffffffffefag26/3g11/7ffbffffffff6ff7g31/bbg11/efffffaeffffbg34/bbg",
  "13/bffbffffeaffbfeg13/bg28/eg11/efffff3bfff6g18/eaeffeaffff2ffffffbfffffbffff6g15/77ff",
  "ff7g27/eg41/efffffff7g11/7g27/7g23/7f7feg17/e7ffff7g25/7f7fefffffff7f7ff7ff7g158/bffff",
  "fff6fffeg42/befffb3g10/b7ffff3fffff67g89/eg33/efffffffff7fffff77g15/77f7fff7fffffff6g4",
  "7/eg21/77eg14/eg16/bg15/eg13/bg23/bfffbfffffeg18/effffag129/7fffeg31/7f7fffffffef7ff7f",
  "fffeg23/eg24/7ff7g15/aebbg16/3fff7fffff6fff6fbfffffff7eff3efb6g29/ag17/6f6ffe3g120/"]

/-- Packed bitset 4 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask4 : Nat := sunMask% [
  "eaffbffffffffafbbg14/bfffffeffefeeffeffbg10/efffaeg18/aefbaaaffffag21/bfbfeffeefffffff",
  "eff7g20/6ff6ffffffffefffe667f76g24/efffeeg19/eff7666ff66faeffebffffffaeg10/eeffffbfbfb",
  "ffefeffffffffbffffeeffffefeg22/aebabaffbfag62/7ff7ffff77ffffbfff7f3g25/bfffbbbffff3fff",
  "fffbg18/bg29/bfff7ffffffeefff6faeffeffffff6bfffeg19/bfffffbg17/effffeefffefffffffff7ff",
  "fffbbffffffffeeffefffffffee766ffe766feffaee6ffffafffaeg24/e6f7f6g19/6f776g122/efaf7fff",
  "7g15/effef37bf3fffffef76f66ffeffefffffeff6fa6g19/befafb7fbf3g12/7fff77g132/3ffffff2f3g",
  "23/7ffe6f7fffaffff6ef7g26/aefbfffff3ffffffff3ff3ff3af3ff7fffffffefbafffffffbebffffffff",
  "feeffefbfffbg13/aefafffffeeffefaeg19/aebaffag17/afffeg252/bffffffaebbg23/eefeefeefbffb",
  "ffag28/bafbaabefbfag13/effffbffbafeaeg10/affbfffffffeffffffbg23/affag25/aaebg21/eg16/7",
  "ffffff7g19/3f3f7f777g10/bfffffffb7ffb7g18/bffbbbg12/3ff3ffffffff3fff33faefbffffffff3g1",
  "2/efffff7ff7f6ffeff76ff7feefaffffffff37fa7g25/3g17/afffff6ff2febfffebg17/efeffffbg17/b",
  "effefbffffabfffeg20/ebffbbg13/bffbbfffeaffbfefbffeabg17/eeeffeg12/ee7feffffffffaffff2b",
  "fff6g18/aaefeaaffff2ffffffbfffffbfff77g139/7g11/eg11/6f7f6eefffefffffeeefffe7g23/effff",
  "ee6f7fefffffffff7ff7ef7g166/67ffeeeg39/eaebffb3g10/bff3ff3af3ff66f3fffeeffeg31/eeg10/e",
  "ffeg32/eg29/effeefffffffff7fffff33fffffffffeffeff73f3fff76fff6776ffffbffff7f6g26/efaaf",
  "ffffeg21/32afffffbffffffffefffffffffeffffeg14/efeffffffffbffbfebffag19/efefaaebfffag18",
  "/effffag126/bff7g29/7fffff7f7fffffefff7ffeffffeg18/affbfabffffbg18/aff3f2faffbffffffff",
  "bfbbffffffffeeffefbf3f3f7fffff6effefaeffefff7fff3efb6g29/eg16/b6f6fff2g120/"]

/-- Packed bitset 5 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask5 : Nat := sunMask% [
  "g124/eeg31/6ff6g12/ef77f77g49/efffefeffeefeffffbg47/eeffffefeg30/bg121/bg25/bg47/aeffe",
  "ffffffebfffeg43/effffeffffefffffffff7g15/eeffeffffffffe776fffffffefffeefffffafffbeg49/",
  "efffeg122/efeg21/effeg11/effffffffeffffffffeff6fe6g180/3g32/7fffffffffefffffff7g35/bg1",
  "4/bffbg13/ag19/eeffeg19/aefaffffffeffefaeg43/afffeg252/bg45/bg42/ag18/bfffbg127/7g32/7",
  "f7g19/7fff7g55/aeg34/6ffeffffffffeffaffffffff37g28/bg17/eg10/effffeg18/eg24/beffefffff",
  "fabg52/bffbfffbfffbbg17/eeeffeg25/effff3bg33/ag12/bg409/e7g68/bafbffeffbg148/eg90/baff",
  "ffffbg23/eg31/bg29/bfffag150/bff7g43/efff7ffeg58/eg37/7g11/eeffefff7fff7efb6g29/eg19/e",
  "g124/"]

/-- Packed bitset 6 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask6 : Nat := sunMask% [
  "g124/eefffffffeg26/effffffffefffffefffeg49/efffefeffeffafffeg19/efffffbfbfbg19/eg37/bf",
  "bg62/7ff7ffff77ffffbfff7f3g36/3g25/bg29/bg10/eefff6fag10/6bfffeg25/bg17/efffffffffeg25",
  "/eeffeffffffffe776fff776feffbfe6g59/7f776g146/effff77ff7g14/eg11/efe7g25/7fff7g16/77g1",
  "39/af3g23/7ffeef7fffbfffffff7g35/7ffffffff3ff3fffff3ff7fffffffefbefffffffbfbg15/bg17/b",
  "efafffffeeffffaeg43/bfffeg261/bg36/bg37/bffbfbg18/bfffbfeaeg10/bg41/affeg50/eg43/7f3ff",
  "f777g10/bffffffff7ffb7g36/7ff7ffffffff7fff33faeg10/3g18/7ffff7fffff7fffffeefag11/ag26/",
  "3g17/efffff6ff6febfffeg43/beffffbg34/bbg13/bffbffffeaffbfefffffag19/eeffeg12/eg12/afff",
  "f2bfff6g24/affff2ffffffbg10/7g139/7g11/eg11/7f7f6eefffefffffffefffe7g29/e6f7feffffffff",
  "f7ff7ef7g166/67ffeg47/b3g10/bff7ff3bf7ff67f7fffeeffeg32/eg13/eg62/effeg16/bg17/bfbffff",
  "effffffeffffbffffffeg35/eg21/bbafffffbg23/eg25/bffffebg33/eg18/effffag129/7g29/7g17/7f",
  "feg56/7g17/bg17/3fff7fffffffffefeeffffff7fff7efb6g29/eg17/6f6fff2g120/"]

/-- Packed bitset 7 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask7 : Nat := sunMask% [
  "g136/7g20/7ff6g14/77f77g52/76fffffffafffefffffffag17/bfbfbg57/bfbg62/7ff7ffff77fffffff",
  "f7f7g36/3g25/bg29/bfff7fffffffefff6faeg10/bfffeg25/bg17/efffffefffeg15/bfffffffffeeffe",
  "ffffffffe766ffff66feffbfeg60/7f77eg122/eg23/effef77ff7fffffef77f66ffeffffffffeffefe6g2",
  "5/7fff7g16/77g132/3ffffffaf3g23/7fffefffffbffff7ff7g35/7g17/3ff7fffffffeffafffffffbfbg",
  "15/bfffbg13/befaffffffeffffaeg43/bfffeg252/bffffffffbg31/effffbg40/bfag18/bffbbffag11/",
  "ag17/bg23/effeg50/eg43/7fffff7g21/7g56/7ffaeg10/3g12/efffff7ffff7ffeff7fffffeffag11/ag",
  "26/3g17/afffffeff2feg23/efeg22/beg10/bfffeg42/bbfffeaffbffffffeag19/eeffeg16/effffffff",
  "efffffbfffeg29/ag16/7g140/7g11/eg11/7f7f6g13/efffeg31/6f7feg12/7ef7g166/67fffeg64/3af7",
  "ff6ff7fffeeffeg32/eg13/eg65/eg16/bg17/bfbg81/baffffffbg18/effffeg31/bg29/bfffag263/efe",
  "g13/bfffffffffeeffefff3fff7fffffffffefeeffffff7fff7efb6g29/eg19/6fffbg120/"]

/-- Packed bitset 8 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask8 : Nat := sunMask% [
  "fffffff8ff2460ff34f9ffbd68ff2171ff3560fff868ff24e8ffff66ff6474ff2ff8ffb8ffffff79ff3f62",
  "ff20e8ff2f73ff22e8ffa86fffb07dff31fffffff3b3b3e01ff8e676efe4ffaff1f1b1e018f8e171e8e899",
  "affaf0a0fffffff010a0ffffffe0f8a9e237a2e850aff09fa0e89fa9ef12f0eff0affffffff2a326680f35",
  "f8a8ac60ff25ffffff700cfcffffffe888af6204257880ff7020a4ffffffe0202f64f424f8402470002ce8",
  "8facff06ff6ff064ffffffff80a2e88fbaf3313760ff2371f1b3640cfa626322ffffff62022270802g13/6",
  "f0023ffffffecf8aafc88abef8faa6f02b26cff23fffffff08228f00f32ffffff71ff3f71f135fffffff04",
  "1f0e8f8ef620f227080aff0f0a0g12/62262af95f31720420e88fa96f02b2fef020fffffff8af2b7c6f77e",
  "860f7ecff6f79f13f6ffcff686f2bfdfbbf6e646778a12ff8a8fbffffff682063682423f86f23fa2023eaa",
  "fabff2ab36cf0a3fffffffdd575g16/67ffffffee6efeecf56cecfcefee4464fcc46ffc54f4fffffffd5f7",
  "5ecff64ec4464fd4465eccffeef46f4eeff66fffffff08f28e00f38e02064e4ffa1f1f131e0f8f8e8ffa8e",
  "888afe20f20f0822ff408a0ffffffe46465e0052feb6222f00020eccfecef02b0ecf020fffffff888acefb",
  "fbfe0242470ff2171f1316009f860cf28e889afee88a8ffffff7262a3ffffff711131600420ec4464ff002",
  "8e88fa8ff02b06cf824fffffff08fa1f0ffb0e1ffa471ffb171ffb16f0ff8604fa0e88faf622fa2708faff",
  "00fa0ffffff600fa5600fa0e84fa0744fe4eccfec6fcff46cffa0ffffffff8434f60f34f0202470ff35f3f",
  "1357408fcf24124f8f8afffffff72fa2f7009bfffffff70202f700464f84424700124f98fac7f0ffc7cf03",
  "4fffffff080a4e40fbfe024a4e0ffa7f1f1f5e44cfce061a4fd9dbffffffff090bff111b5ffffffe000fff",
  "fffffeff0a4f2b2a6e88ffcef02b4fdf1b5fffffff080f0f00ff0f13ff4f0fff1f1f7f1f008fff04ff0f88",
  "8fffffffff880fff000f0fffffff020f1f014f2f8c0f0f000fffaeffbff02fffcf8f1fffffff08065600f7",
  "1e0206571ff6f77fff5ffffffff5171e898ef6f0f6172906ff88cf9ffffff60f061f40461fa7263728065e",
  "88fe96f46f56ff071g13/8aff9fbb9fdf8fff9f9fdb9fffffffaf9b9fda8fffaa8bbf8fcbff8acb9ffffff",
  "f8acb9f8acf9f8e8b9faabbbf8afb9ffaab9g13/898a8ffffffeabfafe9fff9f9f9b9e888f8e8d9e8e898a",
  "ffeaafaf88caff898b8fffffff88ca9e88ca8e8cfa8f998aaeaafaaef8abfecfafcfffffff8f8a8e8ffbce",
  "cfcfcf9ffbfffffb9e8f8f8e8f9a8ecf8affbf9bffefaaffaf8aafffffff9f9bfe8fca8e8f8e8f8f8a8e8f",
  "ff8effabafdfdfffffffff2a632e88ff8e0a43464ff757ff737688cf862f73ae88cbf6294f1ffffff73a6b",
  "2ffffff608631648470ffffff708470eccffc6f86bf6ff632fffffff19131e10fb0e52824efff61f3f333e",
  "188fceb6322e98aefe30024ff88fff100a0fffffff11131e10420e94024f10030ffffffef26b2eff0f1fff",
  "ffff8c02f684f7fe8602fffffff7df57f684cfff8e9ag13/79c02f7840afffffff7b632f6c442fe8502f7a",
  "622fe8cfaf6f62ff6cf22ffffffff888e9fbbfffecfcedeaffeff9f9f9e8c8f9f9d9fbf99fffeb88e9f888",
  "eff8f8e9ffffffe88ae9e8ace9fcc8e9fdddfde88fefefaafdecfce9fffffffcccec764f74e46464f4ff65",
  "75fffd6c6cfc644564efccef66446474c4ff7444e4ffffff645475644d64fcd464745564eeefeeffffff7d",
  "f575fffffff0813ae0ffb8e0213ce0ff397ff1396009f8604f28e88fff7f113971913f7401acffffff6001",
  "29700528e8412c72012fffffff6f43b86cf1e8ffffffff8aaf7fff75e0322460ffa1f5f3f1600aff6843ff",
  "fa8aaf620a227f823f7202a0ffffff60022160fe60ef42a0704220e88fffffffff6ef222fffffff4c46f64",
  "5f7fefecef76g10/6c4cff64f56fecfcef66666ffdcceffccdffffffff75f57f644f6ffc446fffffffefcf",
  "ef6f46ffecf46ffffffff1af20692f30e1ff2461ff21f3ff31612ff8616ff0f9bfff632fa271af2f7f2fa0",
  "ffffff713ff1ffffffed6ff4712f24e9effa6f2fbf7fff31fffffff08820ffffffe028346fff2975f575e9",
  "f8f8626322g12/70812f7100e0ffffff601021620428e86f28f00220e8ffa86f12b0g13/9f131f8ffb0e8f",
  "82468ff3179f3316ff8f86af520eaffaf6af02078f02ff9f9b1ffffff68ff2179f53fe8f02878f021eafff",
  "affffff6cf020fffffffaa226600f34ef322560ff25ffffff600afcfffffff99bff62022fffffff7446ecf",
  "fffffe88225622f26ef4224710224e88fac6f02b4ecf224g120/"]

/-- Packed bitset 9 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask9 : Nat := sunMask% [
  "fffffff0ff2060ff30f9ffbd60ff2171ff3160fff860ff20e8ffff66ff6470ff2ff8ffa8ffffff71ff3f60",
  "ff20e8ff2f72ff22e8ffa86fffb07dff31fffffff3b3b3e01ff0e676efe0ffaff1f1b1e018f8e051a0e898",
  "afe2f0a0fffffff010a0ffffffe0f0a1e236a2e850aff01fa0e89fa8ef12b0eff0affffffff2a226600f34",
  "e8a8ac60ff25ffffff6008fcffffffe888af6200247080ff7000a4ffffff60002f60f424e84024700024e8",
  "8facff02ff6ff024ffffffff8022e88fbaf1313760ff2371f1336008fa626322ffffff62002270802g13/6",
  "f0023ffffffe8f8aaf888aaef8faa6f02b26cff22fffffff08020600f30ffffff71ff3f71f131fffffff04",
  "1f0e8f8af620f2070802f70f0a0g12/622622f95f31700020e88fa86f02b0fcf020fffffff8af236c6f77e",
  "820f76cff6779f13f6ffcff686f23f9f9bf6e646778a02ff8a8fbffffff682023682423e86f23782023eaa",
  "fabff22b36cf023fffffffdd575g12/eeff67ffffffee6efeecf564ecfcefee4464fcc46ffc44f4fffffff",
  "d5f75ecff64ec4464fc4464eccffcef46f4eeff66fffffff08f20e00f30e02024e0ff21f1f131e0f8f8e8f",
  "fa8e888afe20f20f0802ff000a0ffffffe44465e0042fea6222f00020eccfecef02b0ecf020fffffff888a",
  "8ef8fbfe0202460ff2171f1316008f8604f20e888afea88a8ffffff7222a2ffffff711131600420ec44647",
  "f0020e88fa8ff02b06cf020fffffff08fa0f0ffb0e0ffa471ffb171ffb16f0ff8604fa0e88faf622fa2708",
  "faf700fa0ffffff600fa1600fa0e84fa0744fe4eccfec6f4ff46cffa0ffffffff8024700f34f0202470ff2",
  "571f1357008fc704124f8f8afffffff72f22f7000afffffff70002f700424f84024700024f88fac7f0fb47",
  "cf024fffffff080a4e00fbfe020a4e0ffa5f1f1b5e44cfce041a4f999bffffffff080aff111b5ffffffe00",
  "0ffffffffeff0a4f222a6e88ffcef02b4fdf1b5fffffff080f0f00ff0f02ff4f0fff1f1f1f1f008fff04ff",
  "0f888fffffffff080fff000f0fffffff000f1f004f0f840f0f000fffaaffaff02fffcf0f0fffffff080616",
  "00f71e0206560ff6f75fff5ffffff7f5171e888ef6f0f6170806ff888f9ffffff60f061f00461ea6263700",
  "061e88fe96f46f56ff061g13/8afb9f9b9fdf8fff9f9f9b9fffffff8f9b9f8a8fffaa8b9f8f8bff8a8b9ff",
  "fffff8a8b9f8acb9f8e8b9faaabbf8afb9ffaab9g13/888a8ffffffe8afafe8fff9f9f9b9e888f8e8c9a8e",
  "888afeaaafaf888aff888a8ffffffe888a9e88ca8e8cfa8f888a8eaafaaef8abfecf8f8fffffff8f8a8e8f",
  "fb8ecfcfcf9ffbfffffb9e8f8f8e8f9a8e8f8affbf9bffafaaff8f8a8fffffff9f9bfe8fca8e8f8a8f8f8a",
  "8e8fff8effab8fdfdfffffffff2a632e88fb8e0a43464ff757ff733608cf862e732e88cbf6284f0ffffff7",
  "2a6b2ffffff608431608430ffffff708430eccffc6f86bf6ef632fffffff19131e10f30e12024efff21f3f",
  "333e108f8e36322e988afe30020ff80fff100a0fffffff11131e10420e94020f10020ffffffef22b2edf0f",
  "0fffffff8c02f684f3fe8602fffffff7df57f6848ffe8c9ag13/78c02f7840afffffff6a622f68442fe840",
  "2f7a622fe8cfaf6f42ff6cf02ffffffff888e9fbbfffecfcede8ffeff9f9f9e888f9f9d9f9f99fffea88e9",
  "f888eff8f8e9ffffffe888e9e88ce9e8c8e9fdddfde88fefef8af9ecf8e9fffffffcccec644f74e46464f4",
  "ff6575ff75644cfc644564efccef66446474c4ff7444e4ffffff644465644464ec4464744464eeefeeffff",
  "ff7df575fffffff0812860ff38e0212c60ff297ff1396009f8604f28e88fff7f113971913f7001a8ffffff",
  "600129600528e8412870012fffffff6f03b86cf128ffffffff822f7fff75e0222460ff2171f3f1600aff60",
  "43ffe88aaf6202207f822f7002a0ffffff60022160f620ef4220700220e88fffffffff6ef222fffffff4c4",
  "6f644f7fefecef66g10/644cff64f56fecccef66666ffccceffcccefffffff75f57f644f6fec446fffffff",
  "efcfef6f46ff6cf46ffffffff1af20612f30e1ff2461ff2171ff31612ff8616ff0f9bfff632f2071af2f7f",
  "2fa0ffffff713f31ffffffed6ff4712f20e9aff86f2fbf7fff31fffffff08020ffffffe020246fff2175f5",
  "75e8f8f8626322g12/70802f7000a0ffffff600021600420e84f20700020e8ffa86f02b0g13/9f131f8ff3",
  "0e8f02468ff2179f1316ff8f868f120eaffaf6af02078f02f79f1b1ffffff68ff2179f53fe8f02078f020e",
  "afffaffffff6cf020fffffff2a226600f34ef222460ff25ffffff600afcfffffff99bbf62022fffffff744",
  "6e4ffffff600225622f26ef4224700224e88fac6f02b46cf224g120/"]

/-- Packed bitset 10 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask10 : Nat := sunMask% [
  "fffffff9ff35e6ff75fbg11/5ff75e9fff8fcff74e8fffff6ff66f4fffff8ffbcg12/eeffa0edffffffff6",
  "6e8ffaceffff0fdfff1fffffffbbfbfe89ff9efffeg13/e9fff9edfffceabfbffaffbafffffff89fa8g12/",
  "eabfaaeffffffcdfeceaffadeffff8ffffeffffffff3b7377fff35fbfaag14/d9ffdffffffecdcefe2f7f7",
  "7cd6ff7038f5g12/6ef4a4f972f6fc54fce9ffacff37g16/ddf7ecdg15/7dfdfffdfeffffff77ffffffeef",
  "f66fcdceg25/edfefefcdceg14/cfff7g13/0g16/71g11/4fff4f8fffff2fff27ffffff0fff0g12/7afffa",
  "f9fffffefff4g17/0ffffffffbf7bffffffef76f7fffffff9ffbfeffcffecfffffdffbffe777f7cb5bff8f",
  "cfbg26/7d77eaffbfffbffbfdfcf3fffffffdf575g24/effffeeff77eedfdefeeff6ffcf5effefff6g12/e",
  "cffe4edf7f6fdf565ecfffeeff7f6feffeefffffff19f39e55ffdfbff66fffffff1f333edfffeffffffe99",
  "aafe33f22f19faffd7ef4g12/e91fafeb72f6ff7667edffedefdefdfff2e0g127/1fffff0fffff3g10/73f",
  "fffefffffe6ffffe8ffffef7fff74g22/79fffff9fffffc7fffedg11/cg12/b535ff3f77ff7236g10/35ff",
  "b8fcfff574fff9afffffff7ffaafff39bg13/7ffce4ff77ffff7564ffffacff3ffcfff0fffffffff9b5f5g",
  "19/1f1f5eddcfce5fff4fd9dfffffffff1b0fff119f5g27/6f6f9g11/df1f5ffffffffd5f1f3bff3f3fff6",
  "fffffff5fff5fbfafff5fffef998fffffffff992fff1f8f0g13/994f2fddefcfff7fffbffffffd6fffdf8f",
  "1fffffff99ffdecbff9ebfaeg22/dfde998efefbfebfad8eff89cf9g13/e9cf9fbfafbfefcedecffedffde",
  "fdfffff9g13/8bff9fbfbg21/eg19/dfffcfefdg13/cbcf9f9faf9fefffffcfffdffbab9g13/9dffdfffff",
  "febffaffffffff9f9bfefdaf8ecfdfce8f8affefffafaffaff9ddb9g12/efdcb9fffffffddfeeeaffafeff",
  "ffffffafcg12/e8ffffeffffeg10/bbeffffaffffffeeffaffffffffeffaffbffaag12/eaffaaf9fffbfff",
  "feeecfffeeffffefdg22/e3f7feffffff7fffffef9dfce6f7ffe89dfff3b7fbffffff77fffeg12/7c97f8f",
  "ffffffcd5fcecfffceg10/afffffff19ff1e31ff1e77ef6fffffff3f7f3e9fcfceff7f6ef9effe3f7f6fff",
  "cfff15cf0g12/eb36f6e976f4fdf5f5ffffffef36f2g13/9f5bf69ffffeb722ffffffffdf57fe9fffffcfd",
  "g14/79f1ff7979bg13/6c74aff972fffef66feaffafef72g135/dfdfdf6ff75fffe66g13/dfcfcfff57fff",
  "feeff6ff7efff4fff4fce4g19/df6f4fcf564feffeffffffffdf5f5fffffff59f3be3fffff37fffffffff7",
  "fff7bebbffaf5ff7cg12/719fbff59facg18/e95fffff5f6fffffffefffbafdffe8ffffffff9fbfffffffe",
  "ffaeffffffffdfbfbffffffecfffffb9bbfeaffafff9bbffa9aaag12/e8fffafffffffcfeeee8g13/afaff",
  "fffff7f7fff5ff7ffffeeg13/eddcfffffffffdfdfffffffffdfdfffffdg14/7f5fffffd6ffffffffefffe",
  "fef56g16/bf39693fbffbff26fffffffbff31f9bffdedfff4fffffffb3ff379bfff7f3fa0g18/ef7ff6fd7",
  "f6fe9ffffefbfbffffff1g129/57ffcfff5effe66fffffffdfffdeffcfceef574eeffeffef7f6fffffffdf",
  "df5g19/dfffdfff465eefffefffffffcfceffffffffbffbf73ffb5fffff7g17/dfffffffbffffe2ffeffff",
  "fff76ffeeg12/7bffb7effff4ffffe4eaffffefffb4ffffe4g120/"]

/-- Packed bitset 11 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask11 : Nat := sunMask% [
  "fffffff9ff35e6ff75fbg11/5ff75e9fff8fcff74e8fffff6ff66f4fffff8ffbcg12/eeffa0edffffffff6",
  "6e8ffaceffff0fdfff1fffffffbbfbfe89ff9efffeg13/e9fff9edfffceabfbffaffbafffffff89fa8g12/",
  "eabfaaeffffffcdfeceaffadeffff8ffffeffffffff3b7377fff35fbfaag14/d9ffdffffffecdcefe2f7f7",
  "7cd6ff7038f5g12/6ef4a4f972f6fc54fce9ffacff37g16/ddf7ecdg15/7dfdfffdfeffffff77ffffffee7",
  "f667cdceg25/edfefefcdceg14/cfff7g13/0g16/71g11/4fff4f8fffff2fff27ffffff0fff0g12/7afffa",
  "f9fffffefff4g17/0ffffffffbf7bffffffef76f7ffffff79ffbfeffcffecfffffdffbffe777f7cb5bff8f",
  "cfbg26/7d77eaffbfffbffbfdfcf3fffffffdf575g24/effffeeff77eedfdefeeff6ffcf5effefff6g12/e",
  "cffe4edf7f6fdf565ecfffeeff7f6feffeefffffff19f39e55ffdf3ff66fffffff1f333edfffeffffffe99",
  "aafe33f22f19faff57ef4g12/e91fafeb72f6ff7667edffedefdefdfff2e0g127/1fffff0fffff3g10/73f",
  "fffefffffe6ffffe8ffffef7fff74g22/79fffff9fffffc7fffedg11/cg12/b535ff3f77ff7236g10/35ff",
  "b8fcfff574fff9afffffff7ffaafff39bg13/7ffce4ff77ffff7564ffffacff3ffcfff0fffffffff1b5f5g",
  "19/1f1f5eddcfce5fff4fd9dfffffffff1b0fff119f5g27/6f6f9g11/df1f5ffffffffd5f1f3bff3f3fff6",
  "fffffff5fff5fbfafff5fffef998fffffffff992fff1f8f0g13/994f2fddefcfff7fffbffffffd6fffdf8f",
  "1fffffff99ffdecbff9ebfaeg22/dfde998efefbfebfad8eff89cf9g13/e9cf9fbfafbfefcedecffedffde",
  "fdfffff9g13/8bff9fbfbg21/eg19/dfffcfefdg13/cbcf9f9faf9fefffffcfffdffbab9g13/9dffdfffff",
  "febffaffffffff9f9bfefdaf8ecfdfce8f8affefffafaffaff9ddb9g12/efdcb9fffffffddfeeeaffafeff",
  "ffffffafcg12/e8ffffeffffeg10/bbeffffaffffffeeffaffffffffeffaffbffaag12/eaffaaf9fffbfff",
  "feeecfffeeffffefdg22/e3f7feffffff7fffffef9dfce6f7ffe89dfff3b7fbffffff77fffeg12/7c97f8f",
  "ffffffcd5fcecfffceg10/afffffff19ff1e31ff1e77ef6fffffff3f7f3e9fcfceff7f6ef9effe3f7f6fff",
  "cfff15cf0g12/eb36f6e976f4fdf5f5ffffffef36f2g13/9f5bf697fffeb722fffffff7df57fe9fffffcfd",
  "g14/79f1ff7979bg13/6c74aff972fffef66feaffafef72g135/dfdfdf6ff75fffe66g13/dfcfcfff57fff",
  "feeff6ff7efff4fff4fce4g19/df6f4fcf564feffeffffffffdf5f5fffffff59f3be3fffff37fffffffff7",
  "fff7bebbffaf5ff7cg12/719fbf759facg18/e95fffff5f6fffffffefffbafdffe8ffffffff9fbfffffffe",
  "ffaeffffffffdfbfbffffffecfffffb9bbfeaffafff9bbffa9aaag12/e8fffafffffffcfeeee8g13/afaff",
  "fffff7f7fff5ff7ffffeeg13/eddcfffffffffdfdfffffffffdfdfffffdg14/7f5fffffd6ffffffffefffe",
  "fef56g16/bf39693fbffbff26fffffffbff31f9bffdedfff4fffffffb3ff379bfff7f3fa0g18/ef7ff6fd7",
  "f6fe9ffffefbfbffffff1g129/57ffcfff5effe66fffffffdfffdeffcfceef574eeffeffef7f6fffffffdf",
  "df5g19/dfffdfff465eefffefffffffcfceffffffffbffbf73ffb5fffff7g17/dfffffffbffffe2ffeffff",
  "fff76ffeeg12/7bffb7effff4ffffe4eaffffefffb4ffffe4g120/"]

/-- Packed bitset 12 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask12 : Nat := sunMask% [
  "g10/3ff7ff77fbg14/77fbfffffeff77fafffff6ff6g12/eg16/bbeg12/bffbffffff2g13/bbfbffbffffe",
  "g23/effffffefffffaffbeffffffffbffeg12/ebg17/bffbffffffeffffeffffffff3b7g11/bg27/effefe",
  "2f7f77fffff7f3g15/eeffeeff73f7fffffffbffffff7g56/7fffffffeffeeg73/3g16/7bg11/6fff6faff",
  "fff3fff37g10/7g13/afffafbg27/2ffffffffbg11/77g20/eeffffffffbg50/bffbg12/bg127/7ff7ff77",
  "ffffbff7ffffffffbfb3g15/bbefe33faff3bfag19/ebffafeb73g23/3eg128/3fffffbfffff7g22/e6fff",
  "ffaffffef7fff7g30/bg23/eg12/b73fff3ffffffbbeg10/37fffbfefff777fffbag11/afffbg19/eg21/3",
  "ffefff3fffffffffbf7g23/bffffffffe7g17/3g41/bg13/3g11/7fff3bff3f3fff7g11/7fbfbfff7fffef",
  "ffbfffffffffbbffffffff6g13/bfffbg13/bfffffff7fffffbf3ffffffffbfffffbffbefffeg27/bfffef",
  "bfebg25/efffbfbfbfbg23/bg13/bg77/bg35/bg11/bffbffffffffbfbbffffbg12/bffffffffbffbg23/b",
  "bg16/bg10/bg15/bg35/effag11/ag26/bg46/e3fffeg17/ef6f7fffffffff3bfffffffff7ffffeg13/eff",
  "feg29/efffffff3bffff33ff3f77ff6g18/effff7ffbfffeg13/7ff7g13/bfffeeb7ff7g14/3ff2g13/bf7",
  "bffbfffffbfb2g11/7ffbfffffeg17/bg26/affff7fffffffffbffbg146/7ff77ffff66g17/efff77fffff",
  "eff7ff7g12/6g21/7f7g21/7fffffffff7ff7ffffffff37g14/bfbbffef7ff7eg13/bbfbfffbffeg19/b7g",
  "19/bafffffaffffffffbfbfffffffeffbeg26/bbbbffeffafffbfbfffbg15/eafffag13/bg13/bfag13/7f",
  "f7fffffeg70/7g16/77g18/bffbbfbffbffaefffffffbfffffbbffffffffeg13/bbfffffbffeg18/eg12/b",
  "ffffffbfbg136/77ffffff7ffff66g17/eeef77effffeffef7f6g55/eg11/bfffffbffbffffff7g25/bg16",
  "/7ffffeg18/eg12/bffffffffb6ffffe6g120/"]

/-- Packed bitset 13 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask13 : Nat := sunMask% [
  "fffffffbfff7f7fff7fbg15/7fbfffffffff7fbg39/bg13/bfffffffff7fffff3fffffffbbfbffbfffbg19",
  "/bg17/bfffbg25/bg17/bffbffffffbg13/3bf37fffffffbfbbg32/bg10/777g22/b7bf7g35/7g35/7g85/",
  "3g16/7bg11/7fff7fbfffffbfffbfffffff7fff7g13/bfffbg38/bf7bg40/bfffffffffbfbg38/bg15/3g1",
  "0/77g34/7g24/7g41/7g14/bf3g11/7g10/b3g15/bbffffbfffffbfbg23/bffffbg23/bg129/3g35/7g47/",
  "bg36/bf37ff3ff7fffbbg11/3fffbg24/bffff7g37/bfff3ffffffbfffffffffbg25/bg27/bfbg39/bg13/",
  "bg13/7f7bffbfffff7g11/7fbfbfff7ffffffbbfffffffffbbbfff7fff7g13/bfffbg29/7g14/bffbg32/b",
  "bg37/bfbfbfbg23/bg91/bg19/bbg140/bg71/bfffbfbfffbg62/bffff7fffffbbffffbbfffffffff77g59",
  "/bbffbf33ff3ff7ff7g26/bg16/77ff7g20/7ff7g14/3ff3g259/7ff77ffff77g22/7g20/7g27/7g23/7ff",
  "fffff7bf7bfffffff37g14/bfbbffff7ff7g14/bbfbff7g23/b7g19/bbfffffbffffffffbg12/bg28/bbff",
  "fbfffffffbg21/bfffbg13/bg13/bfbfffffff7fffff7ff7g111/bfbbfbbfbffbffbg12/bfbbg22/bbg47/",
  "bg139/7ffffff7fffff7g22/7g24/7g60/77fff7fffff7g42/77g27/7g16/b7fffff7g120/"]

/-- Packed bitset 14 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask14 : Nat := sunMask% [
  "g128/bfbffd9g26/bfdffffffbfbffffffbfffffffd9fa9g14/bffbg10/edffffbdfffff9g135/df7fdg23",
  "/dg21/effffeg28/efffcfceg32/5g17/5g11/4fffffefffffefffafffffff6fff0g17/ag29/8ffffffffb",
  "g43/bffffffffeg38/77g11/bg13/dfdg41/dfffffffffcffeffeg31/dg15/effeffffffff7ff7ffddg16/",
  "5fb3ffdg12/dbbfffffffffbfbffd7g23/7bfffffffffdg13/bg129/5g35/6g17/cg35/cg17/cg12/bf35f",
  "f3f77ff7e76g10/3dffbbffffff7ffffbag11/afffbfbg18/7g10/64ffffbg10/afffffffffdbg24/9ffff",
  "fffffdffffffddg10/bffffd9g30/efffdg11/dfdg11/df1f7bff3fffff6fffffff7fff5fffbg10/9ag10/",
  "9ffff7fff0g14/bef2g21/efffffcf5ffffffffdffffffffdfffeg28/9bffffbffbfeffeg21/bcf9ffffff",
  "fffceffdfffdfffffdfffff9g17/9g53/dg17/9fffffbg11/dffffb9g139/dg20/bg17/ag11/afffffabg2",
  "3/bffffeefdg11/dg42/9dfdf6g12/bffbfffffff7fffeg17/cfffffffcfdfffdfffdg11/efffffffd9ff9",
  "f71ff1f77ef6fffffff7fff3fdg12/9eg15/d5ff0g14/3ff6ff7ef7fdfdg11/ef6g253/dfdfff7ff77fffe",
  "66g21/dfffffffffefffefffffff5ffeeg21/ef7fdfdg17/df7fffffff59fbbfffffff77g13/7bffbffbfd",
  "ff7g14/d9ffff59ffdg20/7fffffff7g12/bfdfff9ffffffff9fbg10/eg21/effffff9bbffeffffffffbff",
  "e9ffag17/ag13/dg13/afag13/7ff7ffffeg16/ddg46/7ffffffeg34/bf39ffbfbfffff66g10/3ffdbffdg",
  "14/bffbffbfffff3fa0g25/dff6g149/7ffffffdffff66g17/dffff7ffeffeffefffeg40/65g13/cffeg24",
  "1/"]

/-- Packed bitset 15 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask15 : Nat := sunMask% [
  "g127/bbfbfffbg34/affbffaffbefffffffeg17/afffeg13/affaffffffeg172/7g11/7fffffeg50/eg17/",
  "2g17/3g11/6fffffafffff3fff3fffffff6fff6g13/afffag29/2ffffffffbg14/7g28/bffeff7ffffffff",
  "eg35/affbg68/effffffffeffeg35/eg11/effeg20/bff77fffffff3ff33g13/bbbbff33fb3fbbfbg20/bf",
  "fffff7bf7g21/bfbg133/2fffff3g23/6g12/7g58/eg12/bf37ff3f7fff7f36g10/3g11/7ffffbag11/aff",
  "fbbg36/effffffefffbfffffffffbbg24/bfffffffff7ffffffbg10/bfffff7fbg33/bg27/3fbbffbfffff",
  "7fffffff7fff7fffffff7fffffffbfffffffffbbffff7fbf6g13/bfffbfffffefffffffbg15/7g13/effff",
  "fbg29/bbfffffbffbg25/efffbg29/bg13/ag53/eg35/eg23/bg11/bffag20/efffffffbbg36/bg13/affa",
  "g10/bfeg13/ag38/ag11/ag38/eg35/3fffeg19/6g11/bbg10/7fffeg13/efffeg13/efffeg11/efffffff",
  "bbff3f33ff3f77ff6fffffff7fff7g14/bffff3g11/77ff6g13/bfffefffff6g17/2g259/7ff77ffff66g2",
  "2/7ffffffff7ff7ffffffff6fffeg23/6fffffffeg15/7ffffffffbf3bfbfffff37g13/7ffffffff7ff7g1",
  "4/bbfbff7bffeg40/bafffffaffffffffbfbg10/bg27/bbbbffaffbfffbfbffebbfeg13/afffag13/bg13/",
  "bfag13/7ff7g89/eg23/3bffbfbffbff26fffffffbff3g20/b3ff3fbffffffbffeg20/7ff6fffffffbg15/",
  "3g130/7ffefff7ffff66g28/effefff6g55/eg11/bffbffbffbffffff7g31/2g11/6fffeg23/efffffffaf",
  "fffffffb6ffffe6g120/"]

/-- Packed bitset 16 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask16 : Nat := sunMask% [
  "fffffff8fff5f7fff5g13/7fffffafffffffff4fbfffffffffdfcg27/1fffffffbfff2fbfffffffff0ffff",
  "f1fffffffbfbbbf9dff9g13/9ffb9fadbfffdfffdfadffffbfbf9fffffff8dfb9g16/abfffeaff8dfabfad",
  "fadffdff9fffeeffffffff2f336ffff37ffaabeg13/e8cg10/ddfffffffffcccfff02ff5g15/6e4fb6227f",
  "801g29/5e6ffffffff77fffffffffdfff7fecdfffff7f7ffffffffdfffffceeg26/efefffccceg26/4fb6f",
  "f11g16/1g11/4fdf4fefceffb9ffbffa8eff0ffe0g15/efaff7f73g15/ef2fff8e8g10/7bff7f7g14/bg29",
  "/bafbg21/37b3faefbffa2e33fabfffff2ef3fff6f7fffffffdf5f5g33/77efefcefffdffffcffeffd5ff5",
  "g25/d5d77feeffeff66f6feffeefffffff1ff3ffddg16/1f33ffbfbfffffffffb9bfffb9ffffbbbbffd5g1",
  "7/3fbffb73fffffffffddfffff97bffff7fffffffffdfdfdfffffff77777fffffff7f7ffffddfffdff7dff",
  "ddfffffffdfffffff77ff7g14/7fffff7777g14/57f5fdfdf5fffffff0fff3g11/7g14/affff6fff6feeff",
  "fffbffbfcaffff02ff0g19/afff3fc6ffffeffffffeff6fcfffcg10/34ff5f75ffafa6g10/35fe8g10/ag1",
  "1/effeffa0fbg18/5fffffff84f26f98facff0g16/9fffcg10/bg10/9fdfffffffdfffcffddfffffffffbb",
  "abfff9fbdg26/bebef98ffcfffffffdfdfdfffffff6f1f0f71ff1fffff6g11/5facafff7fff6fa8affffff",
  "fffa88fff2fff2g14/36f2feeefffafaffffefffffa6fffffcf5fffffffffdedfbbff9g17/dg14/9bfffff",
  "ffffabbeff89ff9g14/aef9fafaebfff8effeefefffcefffffff9g17/9g13/9fdfbfffffffeffffffe8fff",
  "ffffffdfdfff8efbdg14/eef9fafabffeeffbfcffffffeeb9g133/afffaf9fffdg17/bg31/bfffeg29/af8",
  "fffcfffffefdg17/99ff9g20/8dfff6ff7ffa8dfffbbdf9fffffff3afb2g14/e7f4fffffff8857ffeeffef",
  "ffffffff7f2fffffff9fdf9f31ff1f72e76fffffff3f7f3fb8cg10/8eeffffdfdff8cfff15ff1g14/2fe2f",
  "b6667f9f57g26/bf7bffbg20/7ffaeefffeg17/bffbffa6fag20/afe2ffa662ffaefaffff6fffef6g13/df",
  "fbg16/bfffbg14/9ffffb9ff9ff8ffffbfff9g14/bfffffeffbffdffffb8fffffaffdfffff9fffffffdfdf",
  "ff75f77f76e66fffffff7fffffeeffff4f57fffccefffffffffedfffcdfeeg14/6ffffef6f7fd5f77feefe",
  "g10/df7fffffff1fffbfffffff73g14/bfbdffffdff7dffffffff9ff9f99fbff59fbdg19/b7f3fff9f3fff",
  "ffffff5ff9fdfff9fffffffffbfffffffdffb2g21/ef7fffa8afffb9bfffffbfff28ffbg17/bffe2fbg31/",
  "5fffff55f7fffeeg16/ccg23/cefffdg17/6feg15/cfefffcg19/20fbbfbff7ff26g10/31fbaffff7fff4f",
  "ffffffbbffbf9afffff2fa0g20/6ff7ff2f27ffffffffag16/5fdf5fffffff7ff77g15/dfff7f7f7g19/5d",
  "ffdg17/dffff7ffff77ffdfffdffd7f5g16/7bfffff1ffff66g10/73g10/7ffeffeffffff9feffeffdfff1",
  "g19/eff6bffff63feg11/cffeg241/"]

/-- Packed bitset 17 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask17 : Nat := sunMask% [
  "fffffff8fff5f7fff5g13/7fffffafffffffff4fbfffffffffdfcg27/1fffffffbfff2fbfffffffff0ffff",
  "f1fffffffbfbbbf9dff9g13/9ffb9fadbfffdfffdfadffffbfbf9fffffff8dfb9g16/abfffeaff8dfabfad",
  "fadffdff9fffeeffffffff2f336ffff37ffaabeg13/a8cg10/ddfffffffffcccfff02ff5g15/6e4fb6227f",
  "801g29/5e6ffffffff77fffffffffdfff7fecdfffff7f7ffffffffdfffffceeg26/efefffccceg26/0fb6f",
  "f11f7g14/1ff7ffffffff4fdf4fefceffb9ffbffa8eff0ffe0g15/efafb7f73g15/ef2fff8e0g10/7bff7f",
  "77g13/bg29/bafbg21/37b3faefbffa2633fabfffff2ef3fff6f7fffffffdf575g33/77efefcefffdffffc",
  "ffeffd5ff5g25/d5577feeffeff66f6feffeefffffff1ff3ffddg16/1f33ffbfbfffffffffb9bfffb9ffff",
  "bbbbff55g17/3fbffb737ffffffffddfffff17bffff7fffffffffdfdfdfffffff77777fffffff7f77fffdd",
  "fff5ff7dffddfffffffdfffffff77ff7g14/7fffff7777g14/57f5fdfdf5fffffff0fff3g11/7g14/affff",
  "6fff6feefffffbffbf8affff02ff0g19/afff3fc6ffffeffffffeff6fcfff4g10/34ff1f75ff2f26g10/35",
  "fe8g10/ag11/affeffa0fbg18/5fffffff80f26f98facff0g16/9fffcg10/bg10/9fdfffffffdfffcffddf",
  "ffffffffbbabfff9fbdg25/bbebef98ffcfffffffdfdfdfffffff2f1f0f31ff1fffff6fffffffff7f5fa8a",
  "fff7fff6fa8afffffffffa88fff2fff2g14/36f2fee6f7faf2ffffefffff26fffffcf5fffffffffdedfbbf",
  "f9g17/dg14/9bfffffffffabbeff89ff9g14/aef9fafaebfff8effeefefffcefffffff9g17/9g13/9fdfbf",
  "ffffffeffffffe8fffffffffdfdfff8efbdg14/eef9fafabffaeffbfcffffffeeb9g133/afffaf9fffdg17",
  "/bg31/bfffeg29/af8fffcfffffefdg17/99ff9g20/8dfff6ff7ffa8dfffbbdf9fffffff3afb2g14/e7f4f",
  "ffffff8857ffeeffefffffffff7f2fffffff9fdf9f31ff1f72e76fffffff3f7f3fb8cg10/8eeffffdfdff8",
  "cfff11ff1g14/2fe2fb6667f9f57g26/bf73ffbg20/7ffaeefffeg17/bffbffa6fag20/af62ffa662ffaef",
  "affff6fffef6g13/dffbg16/bfffbg14/9ffffb9ff9fb8ffffbfff9g14/bfffffeffbffdffffb8fffffaff",
  "dfffff9fffffffdfdfff75f77f76666fffffff7fffffeeffff4f57fffccefffffffffedfffcdfeeg14/6ff",
  "ffef6f7fd5f77feefeg10/5f7fffffff1fffbfffffff73g14/bfb9ffff5ff7dffffffff9ff9f99fbff51fb",
  "dg19/b7f3fff1f3fffffffff5ff9fdfff9fffffffffbfffffffdf7b2g21/ef7fffa8afffb9bfffffbfff28",
  "ffbg17/bffe2fbg31/5fffff55f7fffeeg16/ccg23/cefffdg17/6feg15/cfefffcg19/20fbbfbff7ff26g",
  "10/31fbaffff7fff4fffffffbbffbf9afffff2fa0g20/6ff7ff2f27ffffffffag16/5fd75fffffff7ff77g",
  "15/dfff7f7f7g19/5dff5g17/dffff7ffff777fdfffdffd7f5g16/73fffff1ffff66g10/73g10/7ffeffef",
  "fffff9feffeffdfff1g19/eff6bffff63feg11/cffeg241/"]

/-- Packed bitset 18 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask18 : Nat := sunMask% [
  "fffffffdfff5f7fff5g19/bfffffffff5fbfffffffffdfdg27/1g11/7fbfffffffff5fffff1fffffffbfff",
  "ffdfff9g19/bfffffdfffdfffffffbfff9fffffffdg35/bffbdfffff9g13/3f337ffffffffbbbg15/9g11/",
  "ddfffffffffdddfffd7g18/7f5fb7bf7fdd5g29/5f7g19/dffffffdffffff7f7g49/dddg33/11g16/9g11/",
  "5fff5fffffffbfffbfffffff5fff5g20/7ff3g17/3fffbg13/bg19/bg32/bg21/bffbffffffff7f77fbbg1",
  "2/7f7fffffffff5g35/77ffffdfffffffffdg35/dfd7g10/7g15/1ff3ffddg16/9ffbffbfbg10/9bfffb9f",
  "fffffbbffd5g22/b7bfffffffffddfffff97bffff7g129/5g15/7g14/bffffffff7g13/dfffff57ff7g19/",
  "bfff7fd7g14/7fdg15/dff5f7g51/5g20/5ffffffff5f77ffdffdff7g16/9fffdg21/9fdfffffffdfffdff",
  "ddg11/bbfffdg34/9dffdg19/7f5f7f73ffbfffff7g13/bdbfff7fff7ff9bg10/d9fffffff7g14/37f3g20",
  "/b7fffffdf7fffffffffdfdffbff9g32/9bg15/ddffdg14/bff9fbfbfbfffdg10/dffffffff9g17/dg45/d",
  "fffdg23/bfbg18/bdg139/9fffdg89/dfffffffdg17/99ffdg20/9ffff7ff7ffb9ffffbbffdfffffff7g21",
  "/dfffffffddf7g26/9fff9f31ff1ff3ff7fffffffbfffbfbfdg10/9ffffffdfdffddfffd5ff5g14/3ff7ff",
  "7ff7fdf5g27/bf7bg26/bg30/7g22/bffffff777ffbffbffff7g135/dfdfff75f77fffff7g19/5f57fffdd",
  "g15/dg18/7ffffffff7fdff77g15/df7fffffff5fffbfffffff73g14/bfbfffffdff7dffffffff9ffdfddf",
  "fff5dffdg19/b7fffffdf7g12/bfdfff9fffffffffbfffffffdffbg24/7ffff9bfffbfffffffbffffdg20/",
  "bfffbfbg31/5fffff7ff7g21/ddg23/dg22/7g23/dg19/39fbbfbfffffb7g11/9g11/5g13/dffffff7ff5g",
  "20/7ff7ff7f7fffffffffbg139/7ffffffdfffff7g22/7g12/dfffffffdfff5g28/77g13/dg244/"]

/-- Packed bitset 19 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask19 : Nat := sunMask% [
  "g11/5f7fff7g19/bfffffffff5fbfffffffffdg29/1fffffffbfff3fbfffffffff5fffff3fffffffbfffbf",
  "ffffbg19/bfffffdfffdfbfffffbfff9g28/bg14/bffbdfffffdg16/77g49/dg27/5fffffffdg33/7g19/d",
  "g65/dg29/5fffff3g17/dg11/5fff5fffffffbfffbfffffff7fff7g23/3g17/7g17/bffff7g72/3fbfffff",
  "bff73fbg15/7g100/7g26/1ff3g20/dfffffbg17/bffffffffbg26/bg39/dfffffff7fff7g19/dfffdg65/",
  "5fdfff7fffffff1fff7g11/7g23/7g13/dfffff7fff7g19/bfff7fdg15/7fdg20/7g72/5g17/dg19/9fffd",
  "g23/dfffffffdfffdg16/bg38/9fffdg19/7fff7f7fffbfffff7g13/bfffffffff7g23/7g17/3fffffffbg",
  "21/7g137/bg83/bg11/dg133/bfffffbg101/dg17/bfffbg25/7fffffbfffffbfff9fffffff7fff7g17/5f",
  "ffffff9ff7g18/bfffffffdfffdf3fff3fffff7g11/bg23/dg11/7g17/bfbfff7f9g59/bg53/bfffffbfff",
  "fffffbg48/bg19/bfff9g35/bg17/dfffffbfffffffdfffff7fff7fffff7g19/5g51/7g23/7fffffffdfff",
  "bg25/bfffffdfffdg11/dfdg29/bffffffffbg12/dfdfffbg55/bg33/bfffffbg31/5fffff7ff7g113/31f",
  "bfffff7fff7g11/9fffffff7fff5g13/dfffffffff7g23/7ffff37g148/7g12/7g35/dg40/77g13/dg244/"]

/-- Packed bitset 20 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask20 : Nat := sunMask% [
  "g11/5fffffdg29/4g11/dg29/1g23/5fffff1g10/bbg27/bfffdfffdg11/bfffffffcfffbg17/bffffbg11",
  "/bdfffffdg13/6ff3g50/dfffffcg29/cfbg31/eg79/efffffcg35/5g17/dg11/4fff4g11/bfffffff4fff",
  "0g22/73g17/7fffbg91/3fffffffefff3feg15/7g127/7ff3ffdg17/dfffffffbg24/bg66/dfffffff7fff",
  "7g19/dff7dg11/dfffffff7fff7g43/dfff5fffffff4g15/7g19/efff6g13/cfffff5fff1g19/efff3fcff",
  "fffefffffffff7fdfffdg11/effff7ffffff6g65/5fffffffdfff6g25/dfffdg23/dfffffffdg20/bfffff",
  "fdg31/dfffdfffffffdfffdfffffff7fff4f7fff1fffff6g15/bfffffff6g23/2g17/3fefffffffbg19/5g",
  "155/bg57/bbffffffbg11/dg133/efffefdg87/efffffefffffffdg17/dfff9g25/7g15/9fffffff7fffag",
  "17/dfffffffcfffffefffeg11/bfffffffdfffdfffff1f7fff6g11/bg23/dfffffffdfff1g25/dg32/bg56",
  "/eg23/effbffeg149/dfffffffff7fffff7g19/cg23/dfffeg19/efff7fffffffeg15/7fffffff5g11/7g1",
  "5/bg10/7dg11/dfdfffff5fffdg22/3g18/dfdfff9g17/dg25/eg13/bfffffffff7g21/bfffbfbg31/7fff",
  "ff7ff7g113/38fffffff7fffeg10/b9fffffff7fffeg11/bfdfffffffff8g55/5fff5g11/7g19/7fff7g19",
  "/5fffdg22/7g18/5g16/7ffffffdfffff6g22/7g12/dfffffffdg26/7ffffff7feg256/"]

/-- Packed bitset 21 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask21 : Nat := sunMask% [
  "fffffffdfff5fffffdg13/7g27/dfcg27/1g23/0fffff1g10/bffddg23/dffffdffffffdffffffff9fffff",
  "ffddfb9g17/bffffffffdfffffffbdfffff9ffffeffffffff7ff3fffff3ffffeg16/9g11/ddfffffffffcd",
  "ffff4bg18/efffffafffdddg31/7g26/dg17/dfffffdfeg28/efffcdcg33/57g16/5g11/4fffffeffffffb",
  "ffbffbffff4fff0g17/eg23/2fffff8g10/7g51/bfbg33/7f77g11/bfffff7fffffffdg38/7ffeg11/cfff",
  "ffdg29/dff7g14/eg11/7ff3ffddg16/5fb3g15/dbffff9fffffbfbffd7g23/7bg18/bg134/5g35/6fffff",
  "eg11/cfffff57g28/c7g16/cg14/35ff5f7fffffe6g10/3dff9g25/efff1fbg18/5ffffffff7f76ffffbg2",
  "0/dfffdg21/9fdfffffffdffffffddg10/bfbfff9fbdg27/efffdfffdfffffffdfdfdfffffffffdf1f71ff",
  "1fffff6g14/dbfffffffffe9ag10/9ffff6fff2g14/3ef2fffeg17/efffffcf5g11/dffbff9g32/9bfffff",
  "ffffebfeffc9ff9g14/bef9fffffffffcg37/9g53/dg15/ef9fffag17/eb9g139/dg21/bg65/efdfffffff",
  "ffefdg17/ddff9g20/ddfff6g13/df9fffffff7fffeg17/cfffffffcddg19/afffffffdfff9f71ff1f77ef",
  "6fffffff7fff3g14/9efffffdfdfffffffd5ff1g14/3ff6ff7ef7fdfdg267/dfdffffff77fffe66g21/dg2",
  "1/dffeeg21/ef7fdff7g16/df7fffffff5fffbfffffff77g14/bffdffffdff7fffffffffdffdfd9ffff59f",
  "fdg20/7fffffdf7g12/bfdfff9g21/eg21/effffff9bffffdg10/e9ffbg17/bg37/5fffff7df7ffffeg16/",
  "ddg28/dg61/31ffbfbfffff66g10/31g20/bffbfdbfffff3fa0g26/7f7g149/7ffffffdffff66g22/7ffef",
  "feffffffdg40/77g13/cffeg241/"]

/-- Packed bitset 22 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask22 : Nat := sunMask% [
  "g134/dg13/effff9bbfff9fffff9f9ffdfbffffdf9ffffffffdfb9g17/bffffafffffa9ffdfa9fffff9g16",
  "/7fffff3ffffeffffffag21/ddg10/9fffffbfeg16/cfffffaffffb93fffffag143/7dff7g20/dffffffff",
  "f9f8ffffefffbffaffbfefffffe8g15/efeff7f7bg15/efafff8e8g10/7g23/3g16/bbfffffffffbfbfffb",
  "g17/bffbffffffff3a3bffbffbfffff3fffff7g28/eg22/eg12/eg34/eeg10/effffffeg15/dg13/bffff9",
  "3ffffdg11/9bfffffffffbfbfff3fbg21/7fffff7d7g11/bg155/bg23/efffbg11/3g17/7fffffffafff7f",
  "efffffeg11/bg11/75g10/66ffffbdffff3dffffffffdf74ffffag11/afff9fbg18/5g10/2cff9fag11/be",
  "g11/dg21/dfdg10/bfffddg10/bfbg28/ebffffeffff9ffdfffffffffdfdfffffffffdf5ff1ff0fffff6ff",
  "fff9fffffffffbfffffff2ff9g11/9fffff1ff2g14/7ef2fffafbfffafffffffbfffefffffcf5g14/9ffdf",
  "ffeffffffeffffffdg14/baffffbffbffffffff9ff9g14/bcf9fffffffff8efffdfedfffefdg35/9g15/9b",
  "9g23/dg21/bbbg11/dffffb9g135/dfdfffffdfffeffffffbfffffbbfff9ffffffb8fffaaffff9ffffffaf",
  "ffffag28/8a8fffff8fffefafffdg16/dff8fffffeg15/dg17/df9g11/ag15/df8g17/cg11/ag14/1ff0ff",
  "7ef6g11/3ffffffff7ff2ff9effff9dfdffffffff5ff0g14/3ef6ff7efffffcg66/bg17/bfff7fag15/7ef",
  "fffffefff7eag10/efffffeag130/dffffff76fffe66ffffeg16/dg11/dg12/eeg21/ef7g10/eeffffffff",
  "fdf7fffffffffdffffffb9ff7fffffffbbffff7bfffdffffdf39ffbfffff9df9ff9fffff1ffdg20/7f3fff",
  "bd3g12/9fffdf9g16/7ffffefefffffbg14/5bffff9affff9bfeffffffff1ffag17/affffffff7e7g33/df",
  "7ffffeg17/dg28/dg35/dfeg23/77ffbfbfffff66fffff9ffff31g20/bffaffffafff3fa0g26/3f2dfffff",
  "ag21/df5g11/7g15/dffffff77g20/dffdg15/dfdffff7fffff7dg11/5g16/7dg10/66fffffdffff77g10/",
  "7g12/cg34/7fffff6dg16/ecg240/"]

/-- Packed bitset 23 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask23 : Nat := sunMask% [
  "g134/dg24/bfffff9ffffffbffffdf9ffffffffdff9g17/bg10/adffdfadfffff9g281/dg16/effffffaff",
  "ffefffffe8g17/eg23/bffffe8g10/7g41/bg46/e3g12/3fffff7g51/eg12/eg46/effffffeg15/dg19/3g",
  "16/bbfffffffffbfbfff7g23/7g19/bg227/efffffeg23/75g10/66g10/3dg10/7fffffag11/afff9g20/7",
  "g10/6cffdfag24/dg21/dfdg10/bfffddg10/bfbg34/effffdffdfffffffffdfdfffffffffdf5ff1ff1fff",
  "ff6g15/bg10/9g11/9fffff9ff6g14/7ef2fffbfbfffbg11/efffffcf5g166/bg24/dg23/bg16/b9g178/a",
  "g11/afffffeg29/aefffffeg26/dff9g21/dg17/df9g11/eg17/cg17/cg11/ag14/1ff1ff7ef6g11/3g14/",
  "9effff9dfdffffffff5ff0g14/3ef6ff7efffffdg269/dffffff77fffe66g21/dg24/eeg21/ef7g10/eg10",
  "/df7g20/7g14/bg10/3fffbfffffdffdff9fffff9ffdg20/7fffffff3g12/9fffff9g21/efeg21/bffff9b",
  "ffff9bg10/9ffag17/ag44/df7ffffeg17/dg28/dg37/eg23/77ffbfbfffff66g10/3g21/bffbffffffff3",
  "fe0g28/2g149/7g11/66g10/77g10/7g12/cg40/6dg16/ecg240/"]

/-- Packed bitset 24 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask24 : Nat := sunMask% [
  "g154/bbfffbfffffffdg11/bg11/9g17/bffffaffffffbffffa9fffffdg16/7fffff3ffffeg65/eg187/dg",
  "11/cffffeffffffbffbfefffffe8g15/effffff7bg15/efffffbf9g86/bffbffffffffbefbffbffbfffff7",
  "fffff7g51/eg59/eg22/dg18/bbg27/bfbg227/eg15/bg25/eg11/eg35/eg11/7g17/eg11/efffdg35/dfe",
  "g24/dg23/dg14/dg11/bfbg34/effffbg14/dg11/5ff9ff1fffff6g15/bfffffff6ff9g11/9fffff9g18/e",
  "f2fffffffffafffffffbfffefffffff5g191/dg21/bbg18/dg161/bg65/afffffag26/dff9g41/9g11/ag1",
  "7/cg17/cg11/bg14/9ff1fffff6g11/3g14/9effffdffdffffffffdff1g15/efeg100/eg16/eg11/eg11/e",
  "g144/77fffe66g46/eeg23/7g10/eg12/7g35/bg10/7dffbg11/9fffff9ffdg22/3fffbg14/dfffff9g50/",
  "9effffdg11/9ffbg17/bg44/df7ffffeg46/dg35/dfeg23/7fffbfffffff7eg10/39g23/bffffffffbfe8g",
  "26/bg32/5g11/7g23/7g20/dffdg17/dffff7g18/5g16/7g11/66g10/77g10/7g12/dg34/7g24/dg240/"]

/-- Packed bitset 25 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask25 : Nat := sunMask% [
  "g153/bbbg23/bg11/9g17/bffffbffffffbffffa9fffff9g22/7ffffeg65/eg187/dfffffffffbffffffef",
  "fffffaffffefffffe8g15/effffff7bg15/efbfffbf9g34/3g17/bg45/befffffffbfffff3fffff7g51/eg",
  "59/eg22/dg37/bfffffffffbfbg47/bg195/bg49/bg23/6g11/3fffffffffdfffffffag11/afff9g49/bg3",
  "6/dg14/dg11/bfbg29/bfffffffffdffdg11/dg14/dff1fffff7g15/bg22/9fffff9g20/bfffbfbfffafff",
  "ffffbfffefffffff5g165/bbg24/dg21/bfbg16/b9g161/bfffbffffffbffffeaffffbffffffafffffeg28",
  "/afafffffag26/dff9g41/dg11/eg17/cg17/cg11/bg14/dff1fffff6g11/3g14/9effffdffdffffffffdf",
  "f0g15/efeg291/e66g46/eeg23/7g10/eeg11/7g35/bffffffffdf3fffbfffffdffdffbfffff9ffdg22/3f",
  "ffbg14/9fffff9g44/dfffff9fffffdg11/9g65/df7ffffeg46/dg37/eg35/7eg10/3dg23/bffffffffbff",
  "8g71/7g44/dffdg17/dffff7g18/5g28/66g10/77g10/7g12/cg34/7g24/dg240/"]

/-- Packed bitset 26 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask26 : Nat := sunMask% [
  "g134/dg13/effffbbbfffffffff9ffffffbffffdg10/dfb9g17/bg10/bfffdfa9fffff9g281/dg16/effff",
  "ffaffffefffffe8g22/7g18/bffffe8g34/bg16/bbg15/bg30/bbg12/3g34/eg22/eg59/effffffeg15/dg",
  "13/bg22/bbfffffffffbfbfff7g23/7fffffff7g11/bg155/bg113/6fffffbfffff3fffffffffdfffffffa",
  "g11/afff9fbg29/7g52/dfdg10/bfffdg11/bfbg34/effffdffdfffffffffdfdg14/5ff0fffff6fffff9g3",
  "2/9g23/7ff2fffbfbfffafffffffbfffefffffcf5g21/effffffeg22/afffffffbffffffffbffbg14/befb",
  "g16/eg42/bg16/bg24/dg35/dffffb9g160/bg11/bfffffag11/ag35/ag33/dff8fffffeg47/eg15/df8g1",
  "7/cg11/ag14/5ff0fffff6g11/3ffffffff7fffffdeffffddfdffffffff5ff1g14/3ef6ff7ffffffcg276/",
  "77fffe66ffffeg41/eeg23/7g11/efffffffffdf7g16/bbg11/bffff7bffffffffdf3fffffffffdffdffbf",
  "ffff1ffdg28/3g12/9fffff9g50/dfffffdg11/9g65/df7ffffeg46/dg37/eg35/77fffffbffff3g24/bff",
  "ffafff3fa0g28/affffffag35/7g89/7g28/66fffffdffff77g10/7g12/cg34/7fffff6g17/ecg240/"]

/-- Packed bitset 27 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask27 : Nat := sunMask% [
  "g134/1g13/effffbb3fffffffffbffffbbaffffbb4ffffffffdffdg14/3ff2ff5fffffffbfffdfa9fffff0",
  "g142/bg11/2ffffbbg10/b3fffffffff7b3fffffag28/8fffff8ag10/affffff6g18/bg10/3fffff7g17/e",
  "fffff3affffafffffe8g17/ag10/7g11/bfffff68g28/effffdbg17/bffffd77ffffefffbffbg27/d3ffff",
  "febfffff3g34/eg16/dfffffdg12/eg34/dg18/eg15/dffdg10/b5ffff33g10/bfff9bbfffffb1ffbfbfff",
  "7ffdg20/7bf7fffb3fffdffdfffbb9fffbf9g14/bfbffffeefffffabg20/bfaffffffeg10/abg17/afffff",
  "eg10/bffffefffffeeeg16/bg11/bfffffbg29/efffffbg29/efffffeg11/eg15/3f37ff7c64ffffbffffd",
  "3dfffffffff93ffff8ag11/afffbg18/ef6fffffffff97g12/cfff87eg21/cfdfffffffffdfdg10/bfff9f",
  "bfffffffffbfbg28/cfdfffabfffdg12/dfdg14/1ff1fffff6fffff9fffff1g15/8g10/9ffffffff0g14/7",
  "ef2ffd9f8fff9fffffffbfffefffff8f5g14/dffdfffcfdffffeg21/9affffbffbffdg23/bcf9fffffffff",
  "8efffdfe9fffffdfff8f9g71/dg14/bff9fffffdg11/9fffff9g28/eg10/9bbfffffffff9fffff8g12/aff",
  "fdfbdg15/cf8ffdffcfffbg17/afcg34/bg11/bfffffag11/ag35/ag11/bg21/9ff9fffcfcfffffdg26/9d",
  "f9g11/eg14/bcf8fffffffffcfffffffcfffffffffefeg14/1ff1ff7cf4fffff1fffbf3fffffffffbffff9",
  "affff99f5ffffffff5ff0g14/3ef6fffafffff8g11/ef6fff8f1g256/77fffc66ffff67g15/d7g11/7eg10",
  "/eeg21/cf6fffdfffffffefffffffffd77g20/7f7dfffffbffff7bg10/3fff9fffff5f7dff9fbfff1ffdg2",
  "8/3g11/b9fffff9g29/bfffffbg14/9fbfff9fbbffffffff9fbag17/ag28/eag16/7ffffcg24/7ffffeeg1",
  "5/dg23/5cg12/eg10/eeg15/bfbbffff75ffff23ffff3g15/bfffff3fb3ffffafff3fa8g28/2ffffffag11",
  "/1g136/bfffff64fffff5fffb35fffffffffd3g10/934g10/bg16/dfffff9fdfff82g16/c64g240/"]

/-- Packed bitset 28 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask28 : Nat := sunMask% [
  "g134/1g13/eg16/bfffffbaffffbb6g26/3ff6ff7fffffffbfffdfadfffff4g154/3ffffbbg10/b3g10/b3",
  "fffffag34/cag36/bg16/7g23/3ag11/ag17/ag10/7g11/bfffff7ag34/bg17/bfffff7g12/bg28/3g83/e",
  "g34/dg18/eg257/bg11/bfffffbg29/eg35/efffffeg11/eg15/3f77fffe66ffffbfffff3dg10/7ffff9ag",
  "11/afffbg18/ef6fffffffff97g12/cfffa7g51/9g11/bg36/affffdg29/bffbfffff6fffff9fffff5g15/",
  "8g10/bffffffff2g15/ef2fffffefffbg11/efffffef7g14/dg35/9effffbffbffdg24/cf9fffffffff8ef",
  "ffdfedfffffffffafbg86/bff9g17/dfffffdg28/eg10/dg11/9fffff8g18/bg16/efbfffffeg21/afeg34",
  "/bg17/ag11/ag35/ag11/bg30/eg47/eg14/bff8fffffffffdg19/eg14/1ff3fffef6fffff7fffff7g14/b",
  "effffbff7ffffffff7ff2g14/3ef6g21/ef6g262/77ffff66ffff67g15/d7g11/7eg10/eg28/dfffffffeg",
  "10/77g22/7ffffffbffff7g11/3g15/9fbfff3g31/3g11/bffffffbg29/bfffffbg14/9fbfffbfbbffffff",
  "ffbfbag17/ag28/eag21/eg29/eeg39/7g13/eg27/bfbfffff77ffff67ffff3g21/3fb3ffffafffbfaag28",
  "/2ffffffeg11/3g142/66fffff5fffffdfffffffffdg13/6g27/dg11/ceg16/eg242/"]

/-- Packed bitset 29 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask29 : Nat := sunMask% [
  "g134/9g30/bffffbfbfffffbdffffffffdffdg14/bg13/bfffdfadfffffdg160/bg10/b3g10/bbfffffbg2",
  "8/efffffcag17/eg59/baffffbffffff8g17/ag22/bffffff8g52/bg15/bffbg28/3g83/eg53/eg15/dffd",
  "g16/33g15/bbfffffb9ffbfbfff7ffdg20/7bf7fffb3g12/dfffbg222/efffffeg11/eg15/bff7ffff66g1",
  "0/3dg10/7fffffag11/afffbg20/6g10/7g52/dfdg10/bfffdg11/bfbg34/effffdg12/dfdg14/9ff1ffff",
  "f6g11/5g15/ag10/9ffffffff0g15/ef2fffbfbfffbg11/efffffcf5g14/dffdfffeg28/9affffbffbg26/",
  "bcf9fffffffff8efffdfedfffffdg77/dg17/9g17/dfffff9g51/bfffff8g16/dffdg15/eg29/afcg34/bg",
  "17/ag11/ag35/ag42/eg32/9df9g11/eg14/bff8g17/cg11/eg14/1ff1ff7ef6g11/3g14/9effff9dfdfff",
  "fffff5ff0g14/3ef6fffefffffcg11/ef6g262/77fffe66g21/dg24/eeg21/ef7g11/efffffffffdf7g20/",
  "7g13/7bg10/3fffffffffdffdff9fffff9ffdg28/3g12/bfffff9g50/9fbfff9fbfffffffff9ffag17/ag2",
  "9/ag16/7ffffeg29/eeg39/7eg12/eg27/bfbfffff77g10/3g21/bfbbffffffffbfa8g28/2ffffffeg154/",
  "66g22/7g12/cg40/6g17/eg241/"]

/-- Packed bitset 30 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask30 : Nat := sunMask% [
  "g134/dg13/effffbbg10/bffffffafffffbdg40/bfffdfadfffffdg154/bfffffbg10/b3g17/bg34/dbg17",
  "/6g18/bg10/bfffff7g17/effffffeffffafffffeag17/ag22/bfffff6ag52/bfffff7fffffffffbffbg28",
  "/3g12/7g34/eg35/eg53/eg15/dg13/bdg21/bbfffffb1ffbfbfff7g23/7ff7ffff7g11/b9fffbg150/bg7",
  "1/efffffeg11/eg23/66ffffbfffff3dg10/7fffffag11/afffbg20/6g10/7g17/7eg33/dfdg10/bfffdfb",
  "fffffffffbfbg39/dg29/dffbfffff6fffff9fffff1g26/9ffffffff6g14/7ef2fffbfbfffbfffffffbfff",
  "efffffef7g14/dg13/eg21/dafffffffbg26/bcf9fffffffff8efffdfedg101/dg17/dfffffdg51/bfffff",
  "8g37/eg27/afeg34/bg11/bfffffag11/ag35/ag11/bg21/dffffffffeg47/eg14/bdf8g29/eg14/5ff3ff",
  "fef6fffffdfffff3g14/deffffddf5ffffffff7ff3g14/3ef6fffffffffcg11/ef6g263/7fffe66ffffeg1",
  "6/dg12/7g11/eg24/7g11/eg10/77g29/bffff7g11/3fffffffffdf7dffbfffff3g31/3g12/9fffffbg29/",
  "bg20/dfffffdfbfffffffffbffbg17/bg28/ebg21/eg29/eeg53/eg29/bfffff77ffffabffff3g24/3ffff",
  "afff3faag28/affffffag11/3g142/66fffffdffff77g23/4g40/eg17/6eg240/"]

/-- Packed bitset 31 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask31 : Nat := sunMask% [
  "g148/effffbb7fffffffffbfffffbafffffb4g32/7fffffffbfffffadfffff4g154/3ffffbbg10/b3g17/b",
  "g34/9bg10/ag25/bg16/7g23/7eg29/ag22/bfffff7ag34/bg17/bfffff77ffffffffbg31/3g83/eg53/eg",
  "257/bg11/bfffffbg29/eg35/efffffeg11/eg23/64ffffbfffff3dg10/3ffff8ag11/afffbg20/6ffffff",
  "fff97g16/a7g138/bfffff7fffff9fffff1g15/9g10/bg26/3fffbfbfff9fffffffbfffffffffbf7g21/df",
  "dffffeg22/afffffffbg27/cf9fffffffff8ffffffe9g101/dg17/dfffffdg39/9g11/9fffff8g37/eg27/",
  "afeg34/bg11/bfffffag11/ag35/ag11/bg28/cfcg62/bef8fffffffffeg17/efeg17/bfffef4fffff1fff",
  "bf3g15/affffdbf5ffffffff7g17/3ef6fffbfffffag11/ef6fffaf3g261/d66ffff67g28/7eg10/eg28/d",
  "fffffffeg10/77g22/7ffffffbffff7g11/3fffffffff5f7dffffbfff3g31/3g11/bffffffbg29/bfffffb",
  "g14/dfffffdfbbffffffffbfbg18/ag28/eag21/cg24/7ffffeeg39/7g13/eg10/eeg17/bfffff75ffff37",
  "ffff3g23/b7ffffbfffbfbg29/bffffffeg11/7g142/64fffff5fffffdg22/74g40/eg18/6g240/"]

/-- Packed bitset 32 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask32 : Nat := sunMask% [
  "g121/bbbbffa3776fa32266272276272f662322667f226ffffff62f3aff2322662ff2f7232f6fffffffaff",
  "aeeabaae667f6efffffffabbae72f226f2f327f22266fb37f7ff6263f2f2effffffff22262f33373f22362",
  "f2a2eff2226ff2aff7f222e6g10/eafafafaf322f2fffffffbb362fffffff3f37f333b33fa2f72622bf2f2",
  "7a2277fb33aaaaaaf76e66a22b2222aabf622a2a22ff2fb3faa6fffffffbffaeaaaaaa322f22g13/abaaf2",
  "2fbf262ff32ffff72e2ff2266ff22ffffff62ff2f73ff33e2ff6262ffaf62ff2263ff2373g11/affbaeaff",
  "aa73ff3fffffff72ff2272ff2ff2ff2262262ffa2ff2733733666666626632eaaeaa2f6622a2272223a6af",
  "66e667ffffff322eaefffffffbffeag18/323722ffffff23f762aaaaaffafffafaaaaaaafaag13/afaaaaa",
  "aabbafffffffaaaafeeefabfaaaaefffffffbffbaaaeaabaeaaaafffffffabbfafabaaeaaffaafffffffe6",
  "f76e22622aae223ef62a2a22222a3f3e2a22322abaaafe222a2aaaf23b222b6fffffffeffeefaabafa2222",
  "2fffffff23363fefeefaaf32a2f6322fa3776ffffff2263227263a2aafbaa232f22a22322a2a3affeefeef",
  "fffff7667e6fffffffbffaaaaabaa666766ffffff32332232332622fb222632effa2fff6262af236aaf7b7",
  "3bf2622af2f26afa223af22a2af6222af2fafeg14/affefaaaaaff232afffffff3333fff272af32f3aff3a",
  "22ffb2772f32222fb6622f37f33f33f33f33222f32722f3a2aff32222f3ff23f3b2a6g13/baaag14/3bb22",
  "f33ff6f3f3222722fffb27ff6322ff23622fffffff2f226f6f666fa3272f33a3afffffff33bf3f33f2afff",
  "fffffbffafabaabf23222fffffff33336ff776ef23f32fffe26afba77363a2f233f77363e26233a26223e2",
  "72a3a36a63f2ef63a26223afe333a2e6g10/eeabaaeb27a262fffffff3bbf27ff6662bf3632ae223faaf72",
  "6ea2222ae2226ae2262baf622fa22faaa7623bb7bf6aaa226aef23g13/affbafeaaaa2ea222ffffffbafba",
  "a3bb2262ff323226362faaffaeaaeef2f6262626266aafeea272262ffffff3fb3ff6222622faf6f7666e6g",
  "12/afaaeb333f73ffffff323362f6766666f766222222fa2ff2ffffff22662ffa626223a2222f2262aaabe",
  "a26b2afffffff22af233337b7g10/aaaafeaag12/723323ffffff2af322322f2ffa2fff72afff326f2f726",
  "f2f326f2f37ff2fb3bf3f36afaf733f7f7faf2fb33fbffffffffaffafffffff322f2fffffff363f2f323f2",
  "f72ff2f2222f2fa27f2ffffff626af26a63f22322f223f2f2f223f222a2ff6232f222fff37666f6fffffff",
  "afffafeaafa3333f3ffffff723bf23232f623f3f6bf2322fb3773f222a2b26222f26322b6f222b32222bf2",
  "3a2b7b3fff22236b2ff23b222a6fffffffaffafbaaaaab22222fffffff2b323b23226b2f322fef76ffff77",
  "ffff66ff6fe6ff6f66ff6fe6ff7ff6ffef76ffff7fff7fffff6ff6ff6f6effffffffeffeffefeeff6f66ff",
  "ffffff6f76ffeff6ff6f76ff6e666fee7fe77ff7f77f7f76ee6e666e6e667e666eeeffe6fefeffeeeee66e",
  "f6776f6f6g10/eeeeeeee66ee66ffffff77f76f76f66666f76632222ffe27727333336f6666f2e222a2222",
  "f232232afa32222a2af622f2a22af23b222a6fffffffaffaafffffff23222ffffff3233f2ffffff33f3332",
  "32632ff277263663f2366326fe63223267f27263ae3a732ffffff676776abafbf3326b6fffffffbffbaaba",
  "eba232e32ffffffb3373233763623f7b2f2a2f2faa7f6f6e6f6f6e2a2f2e2eaf2a2e2f3a2a2fbb3b3f2b2a",
  "ff2a2a2f3bfb3f2faa6fffffffaffaafaaabag13/2b3a2f6f6f6fff3a2262223fa677672f222b262227fe2",
  "22223222676667a26332a7a2af6232f2ffffffbbafaefffffffaffaabbbfbb666666ffffff32b322323226",
  "2ff322222f62ff2f726f2f22226f22666f22222f2f333ff3b22f222fafaff23f2222ff23baafaefffffffa",
  "ffaaaaafaa332f22ffffff327ff2f63f2623ffa2g120/66676efe677666e7e6666f666e6766feefee7f777",
  "7e6676666e7eff6e76666ef677777fffffffffeffefeeefeeg12/7677f6f67f6666f7f622f6a2faaffafbb",
  "bbb7773f36262a2326faf333bb3a323a272a2af62a2e322afb33222a6fffffffaffaabbffbbafaeaag12/3",
  "232a6e2ffa26a3366fa277266676662732262f32a622322e32322e6232262a3efffffff62ff23faabaefff",
  "ffffaffaafbbbbbeaabaaffffff7233f272b32762f322"]

/-- Packed bitset 33 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask33 : Nat := sunMask% [
  "g121/bbbbffa3776f232266272276272f662322663f226ffffff62f3aff2322662ff2f7232f6fffffffaff",
  "aeeabaae667f66fffffffabbae72f226f2f327f22262fb37f3ff2263f2f26ffffffff22262f33373f22362",
  "f2a2eff2226ff2aff3f222e6g10/eafafafaf222f2fffffff23362fffffff3f37f333b33fa2f72622bf2f2",
  "6a22737b33aaaaaaf76e66a22b2222aabf622a2222ff2f32faa6fffffffaffaaaaaaaa222f22g13/abaaf2",
  "2fbf262ff32ffff7262ff2262ff22ffffff62ff2f73ff33e2ff2262ffaf62ff2262ff2373ffb7fffffffaf",
  "fbaeaffaa73ff3fffffff72ff2272ff2ff2ff2222262ffa27f2733733666666626632aaaeaa2f2622a2272",
  "222a6af666667ffffff3226a6fffffffaffaag18/323722ffffff22f722aaaaaffafffaeaaaaaaafaag13/",
  "afaaaaaaabbaffffffeaaaafaaafabbaaaaefffffffaffbaaaaaabaaaaaaffffffbabbfababaaeaafbaaff",
  "fffffe6f76e22222a26223ef6222a22222a3f322a22322aaaaafe22222a2af23b222b6fffffffeffeefaab",
  "afa22222ffffffb23323fefeefa2f3222f2322fa2772ffffff226322626322aafbaa232f22a2232222a3af",
  "eeefeeffffff7667e6fffffffaffaaaaabaa666766ffffff32332232332622f3222222affa27ff6222af22",
  "62af7373bf2222af2f22afa223af22a2af6222af2fafag14/affafaaaaaff232afffffff3233fff232af22",
  "f3aff3222ffb2772f32222f36222f37f33f33f33f32222f32322f3a2aff32222f3ff23f332a6g13/baaag1",
  "4/33322f33ff6f3f3222322fffb277f6322ff23622fffffff2f222f67666fa3232f23a3afffffff33bf3f3",
  "3f2affffffffbffafabaabf23222fffffff33332ff7766f23f32fffa262fba77363a2f233f37363e26223a",
  "26223a272a3a36223f2ef63a26223af6333a2e6g10/eaabaaeb23a262fffffff3b37277f66623f3632aa22",
  "3faaf726aa2222ae2226ae2222aaf222fa22faaa3223bb3bf6aa2222aaf23g13/affbafaaaaa2aa222ffff",
  "ffbabbaa3ab2262ff323222362faaffaeaaaef2f6262626262aafaea232262ffffff3fb3ff6222622faf6f",
  "7666e6g12/afaaeb333f73ffffff323362f6766666f766222222fa2ff2ffffff22622ff262222222222f22",
  "22aaabaa22a2afffffff22af233333b7g10/aaaafaaag12/323323ffffff22f322322f2ffa2fff722fff32",
  "6f2f726f2f322f2f33ff2fb33f3f32afaf733f3f3faf2f333fbffffffffaffafffffff322f2fffffff323f",
  "2f323f2f32ff2f2222f2fa27f2ffffff2262f26263f22222f223f2f2f223f222a2ff6232f222fff37666f6",
  "fffffffafffafaaafa3333f3ffffff3233f23232f622f3f2bf2322fb3773f22222b26222f26322b2f222b3",
  "2222bf2322b3b3fff22232b2ff23b222a6fffffffaffafbaaaaab22222ffffffb23323b23226b2f322f6f7",
  "6ffef77ffff66ff6f66ff6f66ff6f66ff7ff6ff6f76ffff7fff7fffff6ff6ff6f6effffffffeffeffefeef",
  "f6f66ffffffff6f76ff6ff6ff6f76ff6e666fee77677f77f77f77766e66666e66667e666eeeffe6fefeffe",
  "eeee66ef6776f6f6fffffffeffeeeeeeee66e666ffffff76f76f76f66666f76622222ffa27727333336f66",
  "66f2622222222f232232af232222a2af622f2222af233222a6fffffffaffaafffffff23222ffffff3233f2",
  "ffffff33f333232632fb277263263f2366326f663223263f232632a32732ffffff676776abafbb3326b6ff",
  "fffffbffbaabaeba232632ffffff33373233363623f732f2a2f2faa7f2f6e6f6f2e2a2f2e2a2f2a2a2f3a2",
  "a2f3b3b3f2b2aff2a2a2f3bfb3f2f2a6fffffffaffaafaaabag13/2b3a2f6f6f6fff3a2222223fa277262f",
  "2222262226f6222222222676667a2233222a2af6232f2ffffffbaafaefffffffaffaabbbfbb666666fffff",
  "f3233223232262ff322222f22ff2f726f2f22226f22626f22222f2f333ff3a22f222fafaff23f2222ff23b",
  "aafaefffffffaffaaaaafaa222f22ffffff323ff2f23f2622ff22g120/666766fe67766667666667666667",
  "66eeefee7f7777e6676666e7eff6676666ef677777f7fffffffeffefeeefeeg12/7677f6f67f6666f7f622",
  "f2a2faaffafbbbbb3373f36262a2222faf3333b3a223a222a2af6222a322afb33222a6fffffffaffaabbbf",
  "bbafaaaag12/3232a622ffa2622322fa277266676662632262f322622322632322e2232262a3afffffff62",
  "ff23faabaefffffffaffaafbbbbbeaabaaffffff7233f272332762f322"]

/-- Packed bitset 34 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask34 : Nat := sunMask% [
  "g133/e7f77ffffffe6fff6ffffff67ff6ffffffffeffeff67f7667ffeg44/6ff76fffffff27ffefbf7ffff",
  "77fbg13/3737bf7777ff3737bfffffff2ff7ff3g31/3fbg39/bfbg10/77fffbbfff7ff7bffb33ffffbfff7",
  "b3g31/3fff73g25/bff37ffff7fffff77g13/bff3fffffffeeff66faffefffffff6bffag25/7bff7g11/37",
  "faffbffeffbefffffffeeffffffffbfffffff66f76ffffff6f6766e6f762f7ffaf66ff6g189/effff36f73",
  "ffffffff6ffef37fb3fffffeff7f22ffefeff37fb6fbefa7g25/3ff73g22/3g121/7ffffffafffffaf3g17",
  "/3bfeff7efaaf3affbffbf7bf3bg34/7ffffffff3ff3fffff3bf7fffbfffefbfffeffffbfbg15/bffbbfff",
  "ffffbffbbfbefaffffbaefbffaffffbg35/bfbfbfffefffbfeeg32/bffefffffeg17/bffffffffbg32/bff",
  "bg144/7fffebfag10/7ffffff3fff77g11/bf6ffbff6feg27/2ff372ffffffbffffb3ff7362ff37ffbfffb",
  "fffffffbg17/bg23/bffffbg41/bffbfbg37/efffffff33fff776ffefbeff7ffbg16/7g34/733g11/bff26",
  "ffffefffff3eg10/66fffff7f7ff7ff6ff3fffff6ffag11/ag26/2ef7fffffffff7ffff2fffff6ff3feaff",
  "fefaeg15/efeffeffffffeffffffag10/eaffffabg28/bbfbg11/bffbafffeaffbffffff66fbfffffb7ff3",
  "ffffffffeffeg14/7feffffffffbfffffbffe7g28/72g10/73fbff77g133/ef7fff7g11/eg10/67f7f6eef",
  "ffefffffffefffe77g28/66fffeffffff7ff7ff76f7f6g150/efef7ffb777f6f677febg46/3fff7fffffff",
  "bf777f3bf77f6ff7fffeeffafeg17/eg12/eg13/effffbg11/bg37/bfefffffffffbg120/67fff6fffffff",
  "feffeffffffe7fff6f77fff777ff7f77ff7ffeffff77ff7eg31/effeg18/67fff6g137/eg11/eg16/eefff",
  "fefffffeg60/e66ffb6feeffffffbfffffffffeeffeffffbf77ffffafffaaf6efaf67f3ef6fefbffff3g20",
  "/afeffag18/e6ffb2g120/"]

/-- Packed bitset 35 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask35 : Nat := sunMask% [
  "g136/7ffffffff7fff7fffffff7ff6g11/efffff77g52/77fffffff27g12/7g15/bfbfbf7f77ff3737ffff",
  "ffffbfffff7g31/3fbg52/77fffbfffffff7ffff77g10/3g36/3g55/bg10/eefff7fag41/bg15/7fefffff",
  "eg491/efffffaf3g17/3fffff7ffaaf3fffbffff7ff7g35/7ffffffff3ff3fffff3ff7fffffffefbfffeff",
  "ffbfbg15/bfffbfffffffbffbffbefag11/affffbg39/bg265/bg36/bg40/bfbg16/bffffbfffbg11/bg17",
  "/bg23/bg89/efffffff7fffff7ffffffefffffbg16/7g35/7bg11/bff26g10/3g11/67fffff7ffff7ffeff",
  "3fffffeffag11/ag26/3g17/2fffff6ffbfeafffffeg16/eg18/ag10/eafffffbg43/bffbaffffaffbffff",
  "ff6g41/eg48/bg11/bffff7g134/ef7fff7g11/eg11/7f7f7eeg11/eg35/6g10/7ff7ff76f7f7g157/b7ff",
  "fffe7ffebg58/bff7ff3bf7ff6ff7fffeeffbg19/eg12/eg30/bg37/bfefffffffffbg121/7g22/effffff",
  "77ffff7fffff77g69/6g177/eg68/6ffbffefffffffbfffffffffeg11/7ffffffffaff6efffffffefffefb",
  "ffff3g25/bg19/6fffbg120/"]

/-- Packed bitset 36 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask36 : Nat := sunMask% [
  "g133/eg26/effffffffefffffefffeg53/efffffff27ffefff7fffff7g15/37bfbfffffff3f37ffffffff2",
  "ff7ff7g31/3fbg39/bg12/77fffbg12/77ffffffff7f3g31/bffff3g25/bfff7g25/bg10/eefff6fag10/6",
  "bg29/bg15/7fffffffefffefffffffeg17/67f76g10/eee6f766ffffaf66ff6g207/7ffff37ff3fffffeg1",
  "7/effffa7g25/7fff7g144/7g12/af3g17/3ffffffffaaf3fffbffff7ff7g35/7ffffffff3ff3fffff3ff7",
  "fffffffffbg41/bfffffafffffaeffffaffffbg43/effffffeg32/bg35/bg35/bg149/bg77/bfbg21/bfff",
  "bg11/bg17/bg23/bg97/3g11/bffffffbg16/7g35/33g14/27g10/3g11/77fffff7fffffffeff3fffffeff",
  "ag11/ag26/3g17/3fffff6ff7feafffefeg21/eg13/ag11/bg34/bbfbg11/bffbbfffeaffbfffffff6ffff",
  "fffb7g14/eg25/bfffffbfff7g29/2g17/7g135/7fff7g11/eg15/eeefffefffffffefffe7g29/e7fffeff",
  "ffff7ff7fff7f7f7g158/7fffffffffebg58/bfff7fbbffff6ffffffefffafeg17/eg43/bg49/bg149/eg3",
  "0/eg34/eg173/eg22/eg66/e66ffb6fefffffffbfffffffffefffeg12/afffaefeffff67f7efffffbffff3",
  "g20/affffag19/6fff2g120/"]

/-- Packed bitset 37 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask37 : Nat := sunMask% [
  "g134/7g14/6g22/efffff76ffffeg48/6fffffff27ffefbf7fffffffbg25/3f37ffffffffafffff3g31/3f",
  "bg39/bg12/77fffbbfffffffbffb3fffffbfffff3g31/3g30/bg29/bg10/eefffffag11/bg28/7g24/efff",
  "eg487/bfffffafbg17/3bfffffffaafbaffbffbf7ff7g35/7ffffffff3ff3fffff7ff7fffffffffbffffff",
  "ffbg20/bffffffffbffbffbffafffffaeffffaffffbg35/bfffbfffefffbg257/bfbg75/bfbg11/bffffbf",
  "fffbfffbg11/bg41/bg46/bg42/efffffff33ffffffffeffefffffbg16/7g35/37g14/27g10/3g11/77fff",
  "ff7g10/3ffffffffag11/ag50/6fffffafffffbg21/eg13/ag11/bg34/bffbg15/bfffebffbfffffff6fbf",
  "fffff7ffbg11/eg25/bg39/3g11/3fbfff7g135/7fff7g11/eg16/eeg15/ef7g40/7ff7fff7f7f6g247/ef",
  "ffag19/eg43/bg49/bg125/eg11/eg239/eg11/eg16/efffffefffffeg60/ef6ffb6g19/efffeg12/afffa",
  "ff6ffffffffefffffbg25/bffffbg19/6fff2g120/"]

/-- Packed bitset 38 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask38 : Nat := sunMask% [
  "g136/7g12/7g22/efffff77ffffeg47/77fffffff27g12/7g15/bfbfbfffffff3f37ffffffffbfffff3g31",
  "/3fbg160/7g14/bffbfffffffeeff6ffaffeg11/eg25/7bg14/7ffefffffeffbg494/af3g17/3bfffffffa",
  "afbaffbffbf7ff3g35/7ffffffff7ff7fffff3bf7fffbfffefbfffeffffbg20/bffffffffbffbffbefafff",
  "ffafffffag305/7ffffbg38/6ffbg35/bfbg16/bf6ff37ffbfffbfffffffbg17/bg23/bg89/efffffff33g",
  "11/efffffbg52/77g11/bff26g10/3g11/67fffff7g10/3ffffffffag11/ag26/3g17/3fffff6ffbffafff",
  "ffeeg34/ag17/bg28/bbfbg15/affffbffbffffff6g41/eg48/bg10/7fffff7g134/ef7fff7g11/eg16/ee",
  "g11/efffff7g29/6g10/7ff7fff6f7f7g251/bg19/eg31/bg61/bg125/7g26/7g17/eg63/7g177/eg68/6f",
  "fb7feg17/eg16/afffaff6ffafffffefffffbg25/bffffbg19/6fff3g120/"]

/-- Packed bitset 39 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask39 : Nat := sunMask% [
  "g121/bffbffbff7ffa7f37e37f2ffb7ff6g18/eaffaffa7f36f3ff3fff7ff6fffffffeffeeeaffaeg13/af",
  "faef3fff6f6ff6ff2ff66fbf7fffff7f3fffbeg32/2f37ff3fff7ff73f6g10/effefffaf773f2fffffffbf",
  "beeg12/73ff33fbffffeafbg12/33bbfbbffffffeb3fb37eeffff627b2ab3ff3g18/effffffbffffag18/6",
  "6fff673fff3fffffff2fff377fff6ffffff73g11/2fff6fag10/73fff7g19/afffa73g10/7afff6f3fffff",
  "ffff2g12/737733677ff6fa7f32g12/e2fff6abffbf66f76fffffff7ffffeg10/eeg18/3af72effffff27f",
  "762g130/7fe77777bbf337ff7fb3b37333fffffeffffffebfbafe37fa2fbff27fffffeg10/eefbffafa373",
  "f6fffffffff767fffffffff36ag120/77fffffbfffff273bf33fbbffb7fbf3f73bfffffffa2f3afbbffbf6",
  "673ff7fffeg14/effefaaffaff373ffffffff3ff3fff773ff36ffefffff2ffff77fff7f3fff7726ff7f77f",
  "f7f37fffffefff737fffbafff7f26ffff27fffbfeg16/ag16/beeff7ffefff3f76ffffffbf7ff67f3g14/3",
  "ff3ffffffffa3ffffbbfbffffffff33ffff3ff3g14/abg16/3bf3ffffffff77f7g11/7ffebfbfbb3fff7ff",
  "fff3b3fffffffffea3fffeebfbffe3f3f2bbffffbff3f6g11/efbfffbe7f7f6fffffffbfbf7fff7f6bffbf",
  "3eaffbbfbffffeefbbbbbfffffbffbg13/bfffffbbfffffefbbbffffbg20/efffbaffbfbfffffffafbbfff",
  "ffffaffbfbeafffffbffffeag40/eaffffbg23/afffffbbg10/bag16/eefffag12/277f2ffefff237f333f",
  "ffffeaefbeefffbbfffffff37ff273f77f7g10/eeaeffbbg12/7ef327ffffffaffbee72ffeffbffff72fff",
  "f377ffffb7fbf7f7g10/3fffffeffaf777fff7fffafbf7g10/effeffffffff37fffffffff3effefff7fbf7",
  "6ffefeafffefbg10/ebfbfefffffebg10/efag11/bfbg13/efffffffefffffefffebbfbfffffffffafbfeb",
  "bfbfeaffbfefffff2fbfffff27ff3b77ff6ff7ff2g11/ebffff7bffffffaffffb3fff7ff7ff7fffffffeff",
  "ffbafffebf7ff2fffffffafff7b37ff6g10/effff77fffff7ff7ff6ffeff7fffff7ffffffffef7efffffff",
  "f7fffff7ff6g20/effeff7f7fffffffffef76g22/7ff77ff7ffffffffeffff77f7f7fffffeeefffeg10/ee",
  "77ff67fffffeg18/67fffeffffff7ff77ff7f7f6fffffff6g19/766feff76fff77ffffffefff767ffffeff",
  "6ff6fffff67fff7f6fffffffeffeefffffff7f7f6fffffffff7f7fffffff7f77f63ff3affff7f6bffff237",
  "f3fffffff3f7f7ffffffee3ff3eg18/3f7ffeg11/ebbfffag18/bbffbe2ffffafafffafbg13/baffafffbg",
  "19/bfbbffffffffbffbffffbfefffffffeffeefafffag13/afbbg10/beag120/ebffeag10/bbabffaeffff",
  "febbffbg11/eefffffffbffbbbbffafbffffeg12/abffaafffffeffffffbbfffeffffffbffffbg120/7fff",
  "7ffff77ffef7f7ffff66fefff6g12/eeffeeffffeffef766ffffff7g12/eg34/6ef7f666fff6fbfffffbff",
  "bb7ffff7faffb23fffbfffffffabffaefbffff62ffeff3ffbf3g12/effeeffffffaffffag12/bbffb6e6ff",
  "e2g120/"]

/-- Packed bitset 40 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask40 : Nat := sunMask% [
  "g133/eg35/efffffefffeg24/efffeeg23/efffffff2ffeefff7fffff7g39/2ff7ff7g23/efffbfff3fag5",
  "2/77g16/77g10/7g61/7bfff7g25/bg11/efff6fag10/7bfff7g19/bfffffbg15/7g11/6g16/bffffffffe",
  "ff7eg12/e6fff6ffffbfe6ff7g212/77ff7fffffeg10/effffffeffffe7g22/eff7fff6g10/77g132/7g12",
  "/af3g14/bff3ffffffffeef7fffbffffeef7g26/aefffffff7ffffffff3ff3fffff3ff3fffffffffbg29/b",
  "g17/afffffaeffffaffffbg18/ag24/efffbg32/bffbffffffffeffffffbg10/bbfffffffbg14/bbg16/bf",
  "fbg23/7g19/7f7fffffffffef7fffeffffffe7f7f6fffffffff7g20/e7f7f6g11/7fff7f6fffff7faffbbf",
  "ffffffefbbg32/bg35/efffbbffbfbg18/bffbfffbg11/bg41/bg28/bg64/7fff333g16/bfffffff7fffb7",
  "fff7g18/bbg15/337g13/2g11/3g18/7g16/effag11/ag26/3g23/6ffefeafffeg23/ebg12/eg11/bg29/e",
  "ffffbbfbg11/bffbffbfeaffbfefffff2fffffffb7g14/eg31/bfff7g19/bfffefffff2g17/7g15/77g14/",
  "eff7fffff7ffffffffef7g39/efffffff7g11/77g283/bf7ffffffffeeffffeg37/bfffeg18/bbffbe6fff",
  "fffafffag19/eg23/bffbffffffffbffbffffbg15/afffbg15/bbg11/eag120/effffeg23/eg65/eg144/7",
  "ffffffff7fffeg15/6g12/eeffeeffffeffef7g56/7ef7g18/bg13/bfffbfffffffefffeeffffffe7ffeff",
  "fffbg25/affffag17/6e6fff2g120/"]

/-- Packed bitset 41 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask41 : Nat := sunMask% [
  "g127/bfffffaffffebg29/affbffaffbefbffbffffffeg12/ebffbeg13/bffbffffffefeffeffffffffbf7",
  "fffff7fbfffbg33/2f77g12/eg13/efffbff73fafffffffbg62/77fffffff7ff7g56/7fff7g13/2fff3g12",
  "/73g11/6fff6fag10/73fff7g19/afffafbg10/7bfff7g11/2g18/6f7g21/eeffffffffbfeef77g43/3bff",
  "3g12/bg130/7ff77777bbf377ffffffb3f3b3g13/bffefebffaeffff27fffffeg13/bffafeb73f6g10/77f",
  "ffffffff3eg128/bfffff2f3ff33fbffffffff3ff3ffffffffe6f7fffbffffeef7ff7g23/bffffffff7fff",
  "fffff3ffffffff7ff37g13/77fff7fffffffbeg10/3g10/77fffffag11/2ffffbg18/eg21/7ffefff3ffff",
  "fffffbf7fff7f7g14/bff3ffffffffe7g17/3ffffbff3g14/bbg16/bbg11/7f7g11/7fffbfbfbb3fff7fff",
  "fffbg10/ee7fffeg21/7f6g13/bfffbeff7f6fffffffbfff7fff7f6fffbf3fffffffbfffffefbfbg31/bff",
  "fffffffbg25/efffbfffbfbg18/bffbfffffffffbfffffbg40/eeg28/afffffbbg46/77ff3ffffffff7f33",
  "g17/bfffffff37ff373f77f7g12/bfffbbg12/7fff37ffffffbffbg15/ag35/effag11/ag26/bg23/eg11/",
  "bg10/ebfffeffffffbg12/eg11/bg15/eg13/efffebbg11/bffffbfffffaffffefffffffbfffff37ff3f77",
  "ff6g36/b3fff7ff7ff7g13/bfffebf7ff2fffffffbfff7bf7ff6g15/77ffffffff7ff6g11/7ffffffffeff",
  "eg14/7ff7g20/effeffff7g12/7g155/66g17/efff767ffffeff7ff6ffffff7fff7f6g21/7f6g19/7f7g20",
  "/737f3g18/ef7ff7eg18/7ffffeg13/bfffeg22/be6ffffeg21/beg26/bffbg11/bffffbg15/afffag13/b",
  "g13/bfag138/efffeeg22/eeg23/eg23/eg153/7fffefff7ffffe6g19/effeeffffeffef7f6ffffff7g47/",
  "7eg11/bfffffbffbf7ffff7g25/bffffe2ffefffffff7g23/affffeg17/6e6ffe6g120/"]

/-- Packed bitset 42 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask42 : Nat := sunMask% [
  "g138/efffeg25/efffafffffbeffffbg17/efefffeeg16/aefffffeg138/ebg14/7ffbfbbfffffffbffb3f",
  "ffffffe2fb2fbbffbg25/bg24/6g17/2fff3g13/3g11/2fffffag35/afffag12/7efff7g11/2g18/effff6",
  "g18/eaffffbfffbffef77g43/3aff3eg154/77fffff7f7ff77g16/eff77fe6g22/efffffefff7ff6g10/67",
  "g11/eg127/bfffffaffbffbfbbg10/3bfffffffaaffafbbffbfee73ffffffeg19/aaffafff77ffffffff3f",
  "fffffff7g17/77fff7f3fff7726ffff77ffff37g10/3ffffbag11/affffbg18/eg18/efffffefff3ffffff",
  "fffbg25/3ffffffffa3ffffbg11/bbfffffff3g32/bbg25/7fffbfffbb3fff7fffff7f3g10/b3fffffbfbf",
  "fffffffbbfffffff3g15/bfffbfff7fefffffffbfff7fff7f6fffbf3fffffffbffffeefffffbg28/bbffff",
  "fffbfbg25/efffbg27/bfbfffffffbfffffbg70/bg53/afffag10/bbbffffffaefbeffffbbg31/aeffbbg1",
  "3/effag10/bfefffffffbfffff2g38/ag11/ag14/effeg19/beffffffffbff7g11/bg11/bfffeg19/ag35/",
  "efffffefffeg13/efffeg11/efffffffbfffffb7ff3ff7ff6fffff7g38/7g16/bfffefffff2fffffffbfff",
  "7fffff6g268/66feff77g16/effffffff6ff6g10/7g23/7g13/7fffffff7f77g11/7febfffffb7f3g11/7f",
  "fffffffbff3g21/7g16/bfffag22/befffffbg21/bfffeg23/bfbbg11/bffffbg15/afffag13/bg15/ag18",
  "4/eg30/eg11/eg141/77ffefff7ffff66fffff7g12/eeffefffffeffef7f6g55/eg20/bffffff7feg28/e6",
  "ffeg20/eg10/affffeg19/6fff6g120/"]

/-- Packed bitset 43 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask43 : Nat := sunMask% [
  "g134/7fffefffffff7ff6g22/efffff76g46/eefffff6fffffff2ffeefbf7fffffffbffffeg32/2ff7ffbf",
  "fffff7g23/73fbg11/eg19/bfffffbg14/77fbfbbfffffffbbfb3ffffffffbff3fbbffbg25/bg23/7ffff7",
  "fbfff3fffffffbfffb7ffff6fffffffbg11/efffffag11/bg28/7g16/7fbfffffffff2g18/6ffffeff7f7e",
  "g12/eaffffffffbf6ef76g428/bfffffaffff7g14/3bfffffffaafbaffbffbf7ff7g35/7ffffffff3ff3ff",
  "fff7ff3fffffffff3ffff7ffffff7fff776eff7f7fff7f3g11/3fffffafff7f2effffaffffbg35/bfeffff",
  "fefff3g35/bffffffffeg17/bffffffffbg32/bffbg23/7fffbfffbf7fff7fffff7f3g10/bbfffffbg19/3",
  "g23/7f7fffffffffbf7fff7f7fffbf3fafffbfbfffffefffbg31/bg43/bfbg21/bfffbfffffbfffffbg41/",
  "bffffbg41/bg37/7f6g10/33ffffffffefbefffffbg15/77g35/32g10/bfff7g11/3ffffff7fffff7fffff",
  "7g10/3ffffffffag11/afff7g23/7g22/6fffffafffefbg15/efffffeg13/ag11/bg34/bffbg15/bfbffbf",
  "fbfffffff2fbfffffb7ffbff7ff6fffffeg25/bg12/7g26/2g11/7fbfff7g268/66fffffffff77g10/7fff",
  "ffffff6ff6g34/7g11/7f7g30/6f7f7fffffffff7f7ffffffffbff3g61/bbffbe6ffffffafffbg16/effeg",
  "23/bffbg66/ag125/eg23/eg65/eg148/7ffff77ffeffffffff66fffff6g16/efffffeffef766g55/efff6",
  "f6fff6g12/7ffff7fefffeg24/67ffefffffbg25/bffffag19/6fff2g120/"]

/-- Packed bitset 44 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask44 : Nat := sunMask% [
  "g134/3ffeeffeefff7ff7fff3bg13/eff3affff2a6ffffag25/ef7ffeg10/aeffffe6g139/bg11/7ff7ffb",
  "fbbfffffffa2fb2ffffbbf62fa2fbaffaff3g22/3g20/affa6fffff6ff7efffffff2fffb76ff6efffffff3",
  "ff7ffffffff6ff6f7affaf76ff7effffeff3g17/affba7g12/eff6fffffaff6ff6affff6g13/6efe6eff7f",
  "7ffffffbffffffaaffff3fffbf6ef667fffffffaffbg32/aff22g270/eeffefffffeffbfffbffffffaafff",
  "feabfaffeffeefffffffeffeg13/aaffbaeffffefffffffbffafffffafaeffeag13/affaf7g14/3bffffff",
  "faafbaf3bf3bf6ef2ffffffeg19/aefabffff7fffffffffbfffffff6effff3efffff6ffffffff37f3eff76",
  "66g10/37fffffff3ff2ffbf2afff7f26fbffafffbg16/bbag15/bfffefffff6fff36g134/bbffb77ff77ff",
  "ff77f3fff3ffffffbbfb7ffbfbffffffffbbbffff3g17/bfbfbbfb3f3fffffffbfff3fff7f7bffb73feg10",
  "/eeg34/bbfffffffabbg25/efabbg13/affbbbfffbfaffbfbffff77fffffffbbfffff7ff7ff7f77g24/7bf",
  "ff3bfbfffff7g15/bfbffbg13/bfff3g13/efffeg12/ef7f6fff7f67fbf337ffffffaefbefaef2g16/7fbg",
  "13/aafebeg13/aff27ffffffaffbeef6g11/2bfffff7ffff77feff3ffbffffffff3ffbfffbfaff37fffffb",
  "faff33g23/bg10/effffbfffaff7fffffeg17/efefefefffffffffbfffffffag41/ebefabfbg18/effffff",
  "fefffff6fffffffb3ffaff76f6ff7ff7fff3f3g15/3fffbfafffffffffb7g16/bbafefff3fafffffffbfff",
  "3fff6f6fff3f3g241/6g16/efff66f6ff67fff77fffffffefff6ffffffff6ff6efefffff6ffeg22/7fffff",
  "ffffefff6fffffff7f777ffff77ffffff7bff3fff7f77fffff7fbff7ffffffffbff3fffffff7f7f77bbffb",
  "ffb3g15/bbbfbbg18/bfffbfbffff3feg15/efffffffefffffffffbfffffffbfffffbbfbffaffabffbffff",
  "affag14/abffag28/eag125/effffffeffffe7fff77ff7f77ffff7g13/6fffffff7f77g24/effffeff7ff6",
  "g11/7fffff6fffff7g121/eff6ffffffffeffefffff66fffff7g12/efffefeef7effef766g43/efffeffff",
  "ffeefff6f6ffe6g10/bb7ffff7feffeg19/7fffff66ffe3feffbff6ffeg13/bfffbbaffffag19/6ffe2g12",
  "0/"]

/-- Packed bitset 45 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask45 : Nat := sunMask% [
  "g134/7ffeffffffff7ff7g18/efffefffffe6ffffeg41/eefffff6g139/bg14/7ffbfbbfffffffbbfb3fff",
  "fbbf7ffb3ffbffbg25/3g23/bfffffffff7ffffffffbfffb7fff6efffffffbg11/eff6f7affeg11/effbg2",
  "2/7g15/6fffffbffeff7ag493/affff7g14/3bfffffffaafbaf3bffbf7ff3g35/7g17/7fffffbffffff6g1",
  "1/7fff7766g10/37g10/2ffff3afffff26ffffag42/efffff6fff3g135/bfffb77ff77ffff77f3g10/bbff",
  "7ffffbg15/3g25/7f7g11/3fff7f7bffb73feg10/eeg35/bfffffffbg49/bffffffeffbg142/7f6fff7f7f",
  "fff33ffffffffeffeffff3g16/7fbg35/6g10/bfffeg11/3ffffff7ffff77g16/3ffbfffffag11/aff37g4",
  "3/bff7fffffeg21/efeg17/ag46/bg34/6fffffffb7ffbff7ff6g11/7g31/b7g26/bg11/3fffff6g264/ef",
  "ff66f6ff77ffff7fffffffeg15/6efffffff6ffeg36/7g16/7fffffff7bff7fff7f7ffffffffbff7ffffff",
  "ffbffbg61/bfffbfbffffbfeg23/eg26/bfffffbbfffffffaffag48/ag125/eg11/e7ffff7g68/7ff7g11/",
  "7g11/7g124/7ffffffffeffffffff66fffff7g16/effff7effff766g55/efff6fefff6g11/b7ffff7feg22",
  "/7fffff6fffe3ffffbff6ffeg19/bffffbg19/6fff2g120/"]

/-- Packed bitset 46 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask46 : Nat := sunMask% [
  "g134/3g37/afffffb6ffffbg41/aefffff6g139/bg11/7ff7ffbfbbffffffffbfb3ffffffff3fb3ffbffag",
  "46/bfff6g17/2fffbg13/3ff7ffffffff6fffffafffff7ff7ffffffff3g17/afffag22/bff6ff7ag23/eg2",
  "8/bffef77ffffffffag425/affbg16/3bffffffffaffbg10/3ffffffeg20/efffffff7fffffffffbffffff",
  "f7fffff3g16/7f3ffff766g10/3g11/3ffffbag11/afffbg44/efff3g135/bbffbf7fff7fffff7f3fff7ff",
  "fffffbfffffbfbfffffffffbbffff3g17/bfffbfff7fffffffffbfff7fff7f7fffbf3g49/bfffffffbfbg2",
  "9/bg13/bg13/bfbg89/bg52/effffffffbfbbffffffffefbfffefbg18/bg14/ag17/bffbg10/bfeg13/2g1",
  "1/7ffefffffbffffffff3ffbfffffag11/aff3g35/effffffffbff7g27/efeg17/ag41/efffeg29/eg13/b",
  "3ffbfffff6fffff7fffff7g19/bg12/7g16/bfffefffffafffffffbfff7fffff6g268/66f7ff67g25/7ff7",
  "efffffff7ffeg22/7g13/6fffffff7f777g13/bffffffff7g11/7ffffffffbff3g14/bffffff3g16/bfffb",
  "g22/bffffffbg25/eg17/bfffffbbfbffeffbbffbffffaffbg14/afffag29/ag142/77ffff77ffff7g21/7",
  "f77g29/eff7ff6g11/7g11/7g133/effffffff66fffff7g25/ef776g55/efff6g240/"]

/-- Packed bitset 47 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask47 : Nat := sunMask% [
  "g153/bbg16/bafffffb6ffffag41/eefffff6g154/7g17/7g17/eg77/6eg10/7g17/afffff7effffeg24/e",
  "g22/bfffff6eg382/efffffeg23/affffffeg29/eg22/bfffffeeg16/bg16/bbg10/bg11/bffffffeg52/b",
  "eg23/66g10/3g11/3ffffbag11/ag48/efffb7g143/77g11/7g15/bg10/bg30/bg19/7fffbf7g57/bg204/",
  "eg10/bbg16/bg37/eg27/beeg28/efffffbg11/bfffffag11/ag47/bg30/eg65/eg53/6fffff7fffbf7g15",
  "/bfffffbg31/efffbg19/efffbf7g262/66ffff67ffff7g23/7eg47/eg28/3fffff77fffff7ffff7g11/bg",
  "11/77ffffbg47/bffffff7g52/bfffffbg30/eg28/eeg142/77ffff77ffff7g23/7g30/efffff7g23/7g14",
  "2/66fffff7g28/76g59/6g240/"]

/-- Packed bitset 48 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask48 : Nat := sunMask% [
  "g149/7fff7g14/efffeffff7e6ffffeg41/eefffff6g154/7g13/eeff6fffffff6fff6fffffeg25/7g24/e",
  "fffffeff7efffffffbffffffff6efffffffbg11/eff6f7affef7fff7effffeg25/7g12/effefffffafffff",
  "7g19/efffeeg24/3fffffefffeg434/affeg16/3bfffffffaafbafbbf3fffff3g35/7g17/7effffbffffff",
  "6ffffffff7fffefff76eg10/3ffffffff3ff2ffbf3afffff2efbffag48/efff3g135/bfffff7ff77ffffff",
  "f3g10/bbfbfffffbfffffffffbg33/7g17/7bffbf7g12/eg44/bg56/eg34/7g24/7g87/efffffeffffbg12",
  "/effffbg65/bfffeg11/3g11/7ffeff3ffbffffffff3ffbfffffag11/ag38/effffffffaff7fffffeg17/e",
  "fffefeg17/ag81/6g11/efff7f6fffff7fff3f7g15/3fffffbg35/3g17/7fefff3f7g258/efff66f7ff67f",
  "fff7g23/6eg64/7fffffff7bff7fffff7ffffffffbff7ffffffffbffbfffffff7fff7g49/bfffbfbffffff",
  "eg15/efffffffeg17/bffffffffbfffffbg186/eg11/efffff7g24/7g64/6fffff7g121/eff6ffffffffef",
  "fefffff66fffff7g16/effef7fffff766g43/eg11/eg244/"]

/-- Packed bitset 49 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask49 : Nat := sunMask% [
  "g128/77f7g12/ef7ff6ff777g13/efffeffff766ffffeg41/eefff7e6g133/bfff7fbfffffffff7ffff77f",
  "bfbbfffffffbbfb3ffffbbf7ffb3ffbffbg25/3fff7g19/bfffffffff3bfffffbfbff7b7fff6efffffffbf",
  "fbffffffffeff6f7affeffffffffbffeg25/7fff7g11/6ffeffeffefffag487/bffff6affff7g14/3bffff",
  "fffaafbaf3bfbbf7ff3g35/7g11/7fffef7ef7ffbffffff2ffbfffff3ff6ffff76ef7ff7fffff3bfffffff",
  "3ff2ff3fbafffff2af3ffag42/efffffefff3g133/7fbfffb77fff77ffff7f3fffbffffffbbg10/7ffff3f",
  "7fff7g24/7ffff7g11/7fffff73ffff3faff33fbff736eff7ffeff777ff77g25/6ffbg32/6ff777g18/6ff",
  "77ffffffbg14/7f7ff77ff7g24/7ffff3g30/7f7f77g43/e7f6ffe777ffff33ffffffffeffeffefbg53/76",
  "ffffffffefbfff27fffffffff73ffffff7fef767fffff7g10/3ffbfffffaf7fffffffffag25/3g17/bfffa",
  "f76fffffafffffbg11/efffefefffeg13/ag17/bg28/bg16/efafffeffffffff7f6afb7f7bff7ffbff7f7e",
  "fffffeffff7bg10/eg47/7bg10/7ffbfffffffffbg129/7ff77g11/ef7f6g12/eeffff6g10/ef7g43/7fff",
  "efffeg24/efff66f6ff76ff7f7fffffffeg15/6af3fff7g28/7g12/7g137/bfbg14/effefffeg21/bbffff",
  "bbbfbg57/bg121/efffeg11/e7f7ff7ffffffff7g59/7g20/67ffff7g121/7ff7fffff7ff6ffefffff66ff",
  "f7f6g16/efffffefffffeeg49/6ffeff6fff6f6ffa2fffffbfffffb7ffff7fefffeg12/afffaf76ffaffff",
  "febffffbg25/bffffbg19/6fff2g120/"]

/-- Packed bitset 50 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask50 : Nat := sunMask% [
  "g149/7g22/efffff67ffffeg47/e7g262/7g14/bffbffffffffeff6ffaffeffffffffbffeg25/7g15/7ffe",
  "ffeg494/bfffffbg19/3bfffffffbbfbbffbfbbf7g38/7g11/7fffff7ff7ffbffffff3ffbfffff3ff6ffff",
  "ffff7ff7fffff3bfffffff3ff2ff3fbafffff3ff3ffag52/3g246/37ffff7g43/6g35/eg23/6ff77g30/7g",
  "24/7ffff7g85/ef7fffff33ffffffffeffeffffbg63/efffff27g10/7g11/6ffffff7g10/3ffbfffffag11",
  "/ag50/6fffffafffffbg17/eg17/ag17/bg28/bg18/ag14/6fff7f7fff7ffbg16/7bg10/eg48/bg10/7g14",
  "2/7fff7g11/ef7f7g12/eeg17/7g43/7fffeg275/eg25/bg67/bg152/7g81/7g138/eg32/efffffeg56/ef",
  "feffefffff6ffa7g11/bfffffffeg16/afffaff6ffafffffefffffbg25/bffffbg19/6fff3g120/"]

/-- Packed bitset 51 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask51 : Nat := sunMask% [
  "g149/6g22/efffff66ffffeg41/eeffffe6g139/bg14/77fbfbbfffffffbbfb3ffffbbf7ffb3g31/3g23/b",
  "fffffffff3bg10/7f7fff6efffffffbffbffffffffeff6ffaffeffffffffbffeg25/7g15/6fffffeffefff",
  "ag492/6affff7g14/3bfffffffaafbaffbfbbf7ff3g35/7g11/7fffff7effffbffffff3ffffffff3ff6fff",
  "f76eg10/3ffffffff3ff2ff3fbafffff2ef3ffag42/efffffefff3g135/bfffb77fff7fffff7f3g10/bbg1",
  "0/7ffff3f7g33/7g11/7fffff7bffff3faffbbffffffeeg43/bg32/eg23/eg145/7f6fff7ffffff33fffff",
  "fffeffeffffbg53/76g10/bfff27g10/7ffffff7feff77fffff7g10/3ffffffffag11/ag47/aff7fffffag",
  "17/efffefefffeg13/ag17/bg28/bg18/bfffeg11/effffffff7ffbff7ffefffffefffffbg59/bg13/bg26",
  "8/efff66g10/7fffffffeg15/6ef7fff7g41/7g137/bg16/effeg32/bbg59/bg125/eg11/eg226/7ffffff",
  "ffeffefffff66fffff6g16/efffffefffffeeg52/effefff6f6ffb2g11/b7ffff7fefffeg12/afffaff6ff",
  "ffffffebffffbg25/bffffbg19/6fff2g120/"]

/-- Packed bitset 52 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask52 : Nat := sunMask% [
  "g144/effff6ff77g14/efffefffffe6ffffeg41/eeffffe6g250/7ffffffffbff7f7fff6efffffffbg11/e",
  "ff6f7affeg11/eg25/7g15/efffffeg499/6affff7g14/3bfffffffeafbaf3bfbg41/7g23/bffffff6ffff",
  "ffff3fffffff76eg10/3ffffffff3ff2ff3fbafffff2ef3ffag48/efff3g135/bffff77fff7fffffff3g11",
  "/bg15/7f7g33/7g17/7bffff7feg10/eefffffeg120/7ffff7fff7g110/7f6ffff7fffff37g11/effffbg6",
  "5/bfffe7g10/7ffffff7feff7ffffff7g10/3ffbfffffag11/ag47/aff7fffffeg17/efffefefffeg13/bg",
  "17/bg28/bg31/7g11/7ffffffffefffffeg348/efff66f7ff76g28/6ef7fff7g196/effefffeg22/bfffff",
  "bg186/eg11/e7ffff7ffffffff7g80/6fffff7g124/7ffffffff6ffefffff66fff7f6g16/efffffefffffe",
  "eg52/effeg244/"]

/-- Packed bitset 53 in the quad geo6r08neg y certificate. -/
noncomputable def certificateQuadGeo6R08NegYMask53 : Nat := sunMask% [
  "g149/7ff7f7g17/efffff67ffffeg47/e7g259/bff7f7fff6ffffffffbffbffffffffeff6f7affefffffff",
  "fbffeg25/7fff7g14/effeg499/7bffff7g14/3bffffffffbfbbf3bfbbg40/7g23/bffffff3ffffffff3ff",
  "6ffff76g11/3ffffffff3ff2ff3fbafffff2ff3ffag52/3g135/bg10/7ffff7f3g11/bg15/7f7fff7g24/7",
  "g22/7bffff7faff37ffffff6eff7ffeff77g30/eg35/6ff777g21/77g21/7f7ff7fff7g29/7g80/7f7ffff",
  "7fffff37g11/effffbg69/a7g10/7ffffff7feff6ffffff7g10/3ffbfffffag11/ag47/aff7fffffag17/e",
  "fffffeg17/bg17/bg28/bg18/ag12/7f6fffffffff7g19/7g11/eg47/7g157/77g11/ef7f7g12/eeffff6g",
  "12/7g47/eg28/efff6ff6g32/6ff3g32/7g167/effeg232/7f7ff7ffffffff7g80/7g139/6ffffffff77ff",
  "f7f7g16/efffffeg56/6ffeffefffffeffa7g17/7feg16/efffaf76ffefffffefffffbg25/bg24/6fff7g1",
  "20/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R08NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R08NegYMask1
private noncomputable def m2 : Nat := (sunMask% ["g3600/"])
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := certificateQuadGeo6R08NegYMask2
private noncomputable def m5 : Nat := (sunMask% ["g3600/"])
private noncomputable def m6 : Nat := (sunMask% ["g3600/"])
private noncomputable def m7 : Nat := (sunMask% ["g3600/"])
private noncomputable def m8 : Nat := certificateQuadGeo6R08NegYMask3
private noncomputable def m9 : Nat := certificateQuadGeo6R08NegYMask4
private noncomputable def m10 : Nat := certificateQuadGeo6R08NegYMask5
private noncomputable def m11 : Nat := (sunMask% ["g3600/"])
private noncomputable def m12 : Nat := certificateQuadGeo6R08NegYMask6
private noncomputable def m13 : Nat := certificateQuadGeo6R08NegYMask7
private noncomputable def m14 : Nat := (sunMask% ["g3600/"])
private noncomputable def m15 : Nat := certificateQuadGeo6R08NegYMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo6R08NegYMask9
private noncomputable def m16 : Nat := certificateQuadGeo6R08NegYMask10
private noncomputable def m16c0 : Nat := certificateQuadGeo6R08NegYMask11
private noncomputable def m17 : Nat := certificateQuadGeo6R08NegYMask12
private noncomputable def m18 : Nat := certificateQuadGeo6R08NegYMask13
private noncomputable def m19 : Nat := certificateQuadGeo6R08NegYMask14
private noncomputable def m20 : Nat := certificateQuadGeo6R08NegYMask15
private noncomputable def m21 : Nat := certificateQuadGeo6R08NegYMask16
private noncomputable def m21c0 : Nat := certificateQuadGeo6R08NegYMask17
private noncomputable def m22 : Nat := certificateQuadGeo6R08NegYMask18
private noncomputable def m23 : Nat := certificateQuadGeo6R08NegYMask19
private noncomputable def m24 : Nat := certificateQuadGeo6R08NegYMask20
private noncomputable def m25 : Nat := certificateQuadGeo6R08NegYMask21
private noncomputable def m26 : Nat := certificateQuadGeo6R08NegYMask22
private noncomputable def m27 : Nat := certificateQuadGeo6R08NegYMask23
private noncomputable def m28 : Nat := certificateQuadGeo6R08NegYMask24
private noncomputable def m29 : Nat := certificateQuadGeo6R08NegYMask25
private noncomputable def m30 : Nat := certificateQuadGeo6R08NegYMask26
private noncomputable def m31 : Nat := certificateQuadGeo6R08NegYMask27
private noncomputable def m32 : Nat := certificateQuadGeo6R08NegYMask28
private noncomputable def m33 : Nat := certificateQuadGeo6R08NegYMask29
private noncomputable def m34 : Nat := certificateQuadGeo6R08NegYMask30
private noncomputable def m35 : Nat := certificateQuadGeo6R08NegYMask31
private noncomputable def m36 : Nat := certificateQuadGeo6R08NegYMask32
private noncomputable def m36c0 : Nat := certificateQuadGeo6R08NegYMask33
private noncomputable def m37 : Nat := certificateQuadGeo6R08NegYMask34
private noncomputable def m38 : Nat := certificateQuadGeo6R08NegYMask35
private noncomputable def m39 : Nat := certificateQuadGeo6R08NegYMask36
private noncomputable def m40 : Nat := certificateQuadGeo6R08NegYMask37
private noncomputable def m41 : Nat := certificateQuadGeo6R08NegYMask38
private noncomputable def m42 : Nat := certificateQuadGeo6R08NegYMask39
private noncomputable def m43 : Nat := certificateQuadGeo6R08NegYMask40
private noncomputable def m44 : Nat := certificateQuadGeo6R08NegYMask41
private noncomputable def m45 : Nat := certificateQuadGeo6R08NegYMask42
private noncomputable def m46 : Nat := certificateQuadGeo6R08NegYMask43
private noncomputable def m47 : Nat := certificateQuadGeo6R08NegYMask44
private noncomputable def m48 : Nat := certificateQuadGeo6R08NegYMask45
private noncomputable def m49 : Nat := certificateQuadGeo6R08NegYMask46
private noncomputable def m50 : Nat := certificateQuadGeo6R08NegYMask47
private noncomputable def m51 : Nat := certificateQuadGeo6R08NegYMask48
private noncomputable def m52 : Nat := certificateQuadGeo6R08NegYMask49
private noncomputable def m53 : Nat := certificateQuadGeo6R08NegYMask50
private noncomputable def m54 : Nat := certificateQuadGeo6R08NegYMask51
private noncomputable def m55 : Nat := certificateQuadGeo6R08NegYMask52
private noncomputable def m56 : Nat := certificateQuadGeo6R08NegYMask53

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [37183, 27463, 82035, 49497, 80350, 246907, 80237, 48154, 100623, 63143, 75630, 22653, 127092,
    49519, 29888, 109525, 54961, 35495, 63232, 31020, 127239, 219421, 75840, 75793, 82096, 114058,
    75552, 31049, 251505, 33639, 103437, 235931, 55070, 35346, 98432, 75745, 261608, 37255, 52543,
    63321, 83153, 130027, 104149, 37212, 37580, 89266, 37244, 85328, 50876, 111274, 236153,
    183159, 313289, 37225, 75957, 111543, 31191, 514, 281736, 109594, 63762, 64746, 56094, 145527,
    104183, 114351, 28112, 38568, 104396, 170207, 170128, 27865, 114150, 76575, 50964, 175437,
    225906, 50323, 55590, 136201, 104368, 50287, 100826, 35572, 109743, 82245, 134590, 24262,
    1485, 109674, 219522, 164510, 214371, 191335, 64474, 103396, 1434, 100867, 219931, 82367,
    99605, 206304, 55369, 80392, 112240, 91693, 120212, 54594, 64678, 112008, 51285, 51708,
    104928, 84078, 100790, 127484, 112038, 100809, 31290, 104956, 101423, 251602, 99619, 136914,
    114142, 40450, 41237, 64040, 80813, 86326, 98607, 41196, 101446, 98803, 215393, 112357, 89655,
    114304, 114236, 190127, 131939, 172876, 103543, 102925, 114323, 101584, 11863, 99648, 137822,
    112393, 309698, 80742, 76352, 114198, 49670, 114277, 219757, 114222, 3288, 93556, 138365,
    207036, 104822, 101458, 102603, 77291, 170701, 317433, 2600, 241569, 290795, 223409, 37920,
    131106, 104846, 260823, 114259, 175706, 165515, 66030, 112162, 42368, 109811, 10011, 35612,
    51058, 88924, 83538, 28765, 160605, 80639, 114182, 77962, 92595, 51738, 170546, 184676,
    197910, 247362, 92770, 2076, 230025, 215500, 2700, 188966, 260801, 56440, 12376, 57882,
    114240, 241211, 80610, 49615, 93549, 242226, 4366, 92173, 261863, 54621, 163537, 31730,
    201621, 57056, 102443, 24504, 138409, 12561, 14241, 263278, 121633, 86351, 114505, 189105,
    114543, 80721, 38045, 114620, 114627, 57500, 115321, 114666, 111283, 68700, 105543, 166411,
    114773, 13737, 171551, 36447, 67218, 339816, 24776, 215924, 114822, 89084, 156468, 25860,
    123250, 115477, 114928, 3088, 202629, 114970, 118151, 213721, 156564, 242116, 111651, 66630,
    132353, 115045, 57210, 114426, 222372, 101253, 122907, 101642, 159133, 188721, 115103, 115127,
    114490, 77528, 156158, 101667, 238302, 115146, 114513, 51904, 33972, 31972, 115237, 14525,
    93756, 128343, 81442, 243604, 258661, 57360, 122305, 105423, 3742, 114544, 191924, 15426,
    138564, 98981, 112709, 93807, 88719, 101318, 166798, 43506, 13494, 51528, 215879, 138660,
    262340, 101331, 51562, 57513, 115333, 275133, 115375, 67068, 111334, 114746, 135320, 35412,
    121864, 231835, 88775, 122599, 77633, 82686, 114812, 166973, 93280, 114860, 122717, 106631,
    110314, 114921, 35025, 211409, 115526, 90340, 236792, 68846, 57522, 66385, 68377, 4252,
    106819, 271240, 192224, 4817, 115610, 58673, 24242, 165019, 12535, 105932, 250493, 103570,
    99750, 114467, 111676, 105213, 110022, 263367, 13292, 207440, 36323, 279836, 133758, 57349,
    226596, 276396, 195463, 106202, 222472, 87545, 115290, 115300, 209333, 3883, 42539, 209144,
    58957, 58504, 106285, 106355, 209373, 111302, 123026, 89819, 293911, 24121, 297676, 42841,
    32498, 114790, 183662, 84317, 89030, 156420, 34408, 93305, 251819, 215947, 86463, 93369,
    300250, 206405, 129709, 106887, 100426, 319269, 249541, 360116, 115658, 115689, 99809, 148370,
    111701, 106978, 115791, 115797, 328724, 78909, 69253, 115845, 349332, 115888, 69433, 115939,
    111741, 94482, 358700, 115968, 115996, 107125, 148578, 113118, 116096, 322052, 148638, 363153,
    116144]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [116172, 359072, 309205, 343917, 343096, 238596, 116249, 116266, 320401, 107251, 270399, 116314,
    116326, 116339, 116358, 285695, 167159, 216548, 207890, 159981, 116473, 204251, 148955, 70159,
    116559, 116570, 159992, 359729, 291284, 116592, 216718, 154651, 116682, 214001, 116703,
    116704, 278125, 212260, 244468, 356879, 94572, 209504, 116748, 116778, 111413, 253997, 116822,
    100500, 91248, 116841, 79056, 263963, 178574, 116890, 363706, 116899, 5745, 358705, 79095,
    81733, 116947, 116960, 113289, 107739, 107744, 154750, 117014, 244628, 94902, 329435, 117062,
    96060, 187418, 96079, 18661, 150435, 136402, 245451, 302943, 124884, 326135, 79596, 334985,
    335339, 315750, 60881, 274009, 214311, 346346, 72944, 360422, 314192, 158413, 352594, 199061,
    348834, 284789, 8245, 158445, 242538, 202348, 153218, 19330, 344641, 323900, 225527, 144196,
    73137, 245717, 360444, 206893, 347031, 141390, 292358, 218206, 316854, 292379, 294511, 264563,
    229133, 324634, 302327, 260165, 205112, 189679, 347093, 150939, 351529, 49192, 308307, 162465,
    47009, 278929, 125714, 330761, 324763, 125732, 280948, 330868, 158728, 172405, 280995, 218398,
    152699, 61551, 321157, 304592, 37799, 350856, 245988, 213214, 61814, 347341, 358869, 8952,
    187842, 292629, 293780, 213244, 354187, 277607, 182721, 294975, 117077, 255218, 117098, 99437,
    102489, 246157, 180231, 260251, 239671, 117152, 117189, 117247, 341415, 143870, 117269, 20704,
    356528, 308423, 200667, 142195, 97784, 117331, 286577, 110921, 117404, 281307, 354209, 74546,
    108675, 346455, 113999, 355831, 117445, 219111, 111805, 117517, 126676, 354260, 353259,
    277802, 117577, 118820, 319885, 270099, 34129, 113580, 117587, 213643, 100569, 102327, 341470,
    47965, 240141, 235470, 109288, 342965, 151827, 209014, 117642, 301992, 117658, 142885, 117669,
    339724, 117692, 48055, 117701, 62969, 75332, 219385, 63066]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9066]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 30 m2 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9066]
private theorem eq3 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, -4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [40262, 50684, 22276, 37195, 22338, 75457, 27486, 75453, 63161, 49486, 75823, 75595, 50796, 81,
    38324, 63274, 200153, 40946, 109568, 51085, 104142, 151941, 104211, 197618, 52752, 90957,
    111876, 9467, 9505, 9539, 111529, 117797, 27952, 63280, 51102, 188597, 200163, 9639, 152020,
    297, 50847, 102399, 23840, 1171, 134616, 219597, 52965, 112101, 85380, 38152, 91833, 1299,
    104363, 918, 10694, 55304, 55567, 41166, 10625, 175410, 54632, 188673, 190021, 127196, 104459,
    241195, 215167, 31329, 104405, 83555, 117814, 88453, 111930, 118006, 236167, 1596, 104493,
    48378, 37588, 127707, 31617, 41276, 92095, 237293, 88866, 2136, 111564, 75834, 91897, 23868,
    117862, 23929, 41397, 117849, 2197, 276269, 311880, 173357, 117945, 65215, 261832, 314745,
    30264, 181293, 159313, 134926, 104521, 30160, 88931, 161265, 11173, 51377, 102427, 211298,
    294849, 112143, 101480, 231442, 287103, 144296, 105775, 284590, 135373, 77237, 11491, 93573,
    164888, 117971, 155700, 266047, 165284, 82431, 243437, 39268, 131528, 249092, 56989, 118048,
    112206, 87249, 243201, 251775, 284188, 25484, 106018, 205711, 105171, 99766, 243540, 101734,
    226581, 15393, 92388, 103631, 118281, 112729, 106261, 3892, 42604, 101818, 114733, 106500,
    232952, 223745, 177633, 327538, 170919, 41967, 226953, 165894, 43737, 15535, 112976, 165094,
    94126, 170971, 118489, 49012, 113818, 136897, 160958, 104806, 118028, 117916, 348186, 243863,
    37366, 89673, 66649, 185641, 195426, 115083, 253019, 105242, 177307, 85473, 163103, 66775,
    250498, 42461, 176596, 66887, 175739, 37414, 197892, 54145, 88743, 162429, 58986, 220203,
    51543, 52838, 215892, 165655, 122372, 105498, 118339, 118367, 213815, 86437, 106489, 42754,
    4197, 173900, 266984, 51610, 238250, 106681, 77040, 92491, 91151, 202266, 136760, 115540,
    122813, 132196, 59082, 25959, 118463, 25975, 77150, 154436, 110390, 327610, 94399, 311972,
    107061, 275928, 107107, 275949, 69502, 212045, 287444, 181979, 69721, 69776, 178113, 49782,
    236139, 207879, 70068, 297908, 206510, 26089, 91201, 211697, 167507, 110661, 174287, 345956,
    91277, 44604, 186647, 351659, 118659, 198765, 44733, 149480, 44766, 118717, 262489, 335298,
    302954, 234085, 60873, 240934, 252091, 358219, 354513, 199051, 279459, 228907, 154961, 289005,
    232450, 201973, 330063, 313012, 330840, 326182, 189683, 52364, 19805, 360814, 258341, 266568,
    282707, 325132, 334322, 324560, 282882, 306883, 174927, 292528, 169231, 8863, 234300, 126046,
    9034, 175050, 229321, 73809, 199353, 103313, 151271, 202033, 142241, 287055, 118759, 108629,
    74623, 328133, 74654, 213467, 302448, 354285, 363812, 266656, 255752, 109242, 336075, 229874,
    210582, 206583, 98355]
private theorem eq4 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -4, 1) (1, 0, 1) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [9066]
private theorem eq5 : m4 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, -8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [9066]
private theorem eq6 : m4 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, -8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [9066]
private theorem eq7 : m4 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 20 30 m7 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [27443, 27438, 22321, 50719, 34764, 222132, 235655, 40854, 29919, 103766, 202231, 231393, 9262,
    63182, 35301, 164290, 9281, 127320, 214971, 276146, 252461, 9395, 75654, 164405, 9999, 34880,
    33595, 118880, 50229, 55706, 230664, 267250, 52778, 38488, 104422, 89141, 119848, 27708,
    31135, 391, 242830, 83300, 10835, 309378, 850, 55542, 10534, 109559, 48275, 351, 374, 100953,
    23257, 76287, 76147, 80506, 2214, 42262, 53144, 109878, 33850, 50880, 164667, 818, 89432,
    35619, 31644, 10730, 223579, 82269, 48505, 184663, 51406, 272844, 306092, 112369, 214036,
    112591, 83872, 106460, 30275, 287352, 200983, 202734, 224306, 28714, 51695, 35702, 170229,
    49906, 156552, 184626, 105001, 25107, 2268, 112257, 88988, 53069, 53080, 11556, 2027, 65819,
    57787, 213788, 122052, 240836, 77519, 110064, 102252, 57436, 111683, 119767, 147400, 282510,
    118938, 78644, 24876, 35020, 243736, 211624, 110325, 118950, 67423, 113905, 100080, 235138,
    212004, 99121, 361099, 70401, 273382, 354078, 204362, 124719, 125029, 301302, 301366, 187803,
    231597, 119666, 133323, 113510, 119680, 356423, 37129, 111494, 318191]
private theorem eq8 : m4 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [27443, 40258, 50684, 37195, 22321, 22338, 75457, 37554, 27486, 37306, 67, 75453, 40842, 63161,
    50719, 119848, 49486, 202231, 75594, 224846, 38324, 81, 235655, 27952, 103766, 164290, 75654,
    50213, 34206, 109568, 242830, 27939, 41011, 33595, 9539, 262242, 27708, 75919, 9505, 50231,
    151941, 31135, 200163, 214971, 90957, 391, 53927, 55167, 54634, 129403, 9467, 297, 252461,
    33850, 63444, 86812, 91833, 50847, 63755, 23840, 30160, 134616, 111506, 76147, 52778, 83300,
    104422, 112101, 85380, 38152, 55542, 1596, 109715, 241195, 247038, 10932, 41166, 127196,
    50880, 134926, 55706, 82369, 76399, 35619, 190020, 119061, 48505, 119107, 65819, 104713,
    236167, 181293, 224306, 104521, 91897, 23858, 55760, 127707, 52965, 56186, 196383, 10316,
    311880, 211298, 88988, 65226, 261832, 51760, 231442, 191675, 42262, 53144, 109878, 88866,
    28729, 2134, 164667, 56044, 88931, 109970, 10093, 64713, 87122, 226233, 51406, 112257, 294849,
    226186, 105008, 155700, 11556, 165284, 306092, 161640, 48672, 236013, 112369, 214036, 87458,
    89677, 122052, 185641, 106018, 98878, 181574, 135186, 110064, 36063, 87516, 211075, 83872,
    102252, 119235, 94215, 119767, 114733, 106460, 132133, 38091, 327538, 287352, 100074, 94126,
    51695, 56161, 82226, 156552, 225720, 77237, 77973, 43093, 105001, 164888, 92646, 53069, 53080,
    258728, 56469, 249092, 56989, 98716, 51475, 243201, 243863, 144503, 37364, 336479, 25484,
    119144, 290999, 240836, 115083, 89688, 207274, 77519, 247506, 67682, 137842, 163586, 12653,
    163103, 42451, 105331, 122255, 66887, 131412, 175739, 57436, 54145, 166382, 105498, 118339,
    119276, 138274, 13727, 86437, 106489, 52073, 223745, 87628, 156376, 51610, 173295, 106584,
    29274, 211693, 28653, 67285, 275367, 221620, 200983, 110325, 118950, 113905, 262727, 59082,
    210243, 88582, 43081, 243931, 250854, 235138, 110352, 238439, 110390, 177832, 107061, 223815,
    99121, 240493, 275949, 69502, 358621, 342053, 329384, 16395, 208025, 299613, 174173, 201817,
    211697, 44510, 110694, 238734, 167656, 167677, 198765, 99843, 354078, 70677, 212360, 277137,
    295867, 234085, 96236, 125029, 351762, 8214, 279459, 154961, 289005, 302029, 201973, 301302,
    326182, 258341, 266568, 282707, 301366, 88080, 234246, 174927, 292528, 169191, 187803, 234300,
    305873, 9034, 231597, 229321, 107892, 110783, 199353, 208739, 246204, 197193, 102305, 119666,
    108629, 113510, 74654, 334241, 111494, 347948, 246760, 318191, 210582, 221354, 310861, 102510,
    230618]
private theorem eq9 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -4, 3) (1, 0, 1) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [30935, 75394, 257015, 54794, 134807, 9149, 35268, 136145, 75615, 63126, 127019, 75578, 27931,
    91391, 91537, 30015, 63618, 229979, 34464, 28097, 86260, 1336, 55849, 83555, 41229, 64644,
    99968, 37312, 88396, 102399, 51652, 51311, 38488, 98543, 136897, 89581, 34910, 302528, 246978,
    89141, 81087, 64773, 1761, 80646, 285186, 65615, 101734, 92361, 81001, 48924, 169984, 9399,
    160589, 63939, 119728, 41323, 241170, 64181, 1299, 850, 303387, 31353, 31388, 314745, 82431,
    28959, 166199, 144976, 243534, 163576, 81428, 128320, 32031, 243585, 98736, 154181, 258866,
    200404, 24135, 209214, 226676, 222059, 243736, 211625, 43736, 154436, 100111, 207692, 238659,
    198667, 210659, 82791, 345956, 256767, 354521, 61168, 326854, 61921]
private theorem eq10 : m9 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, -8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9066]
private theorem eq11 : m9 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, -8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [30935, 30015, 75823, 27931, 231393, 29919, 222132, 28097, 229979, 137182, 38488, 1171, 200153,
    276146, 34442, 10835, 10694, 64644, 50770, 109559, 374, 111564, 104363, 23948, 22485, 9399,
    104142, 55849, 309378, 850, 83555, 76287, 222199, 89141, 113818, 267250, 1299, 104405, 55304,
    964, 10534, 80646, 51759, 243437, 12405, 251775, 105171, 30275, 101389, 112938, 202734, 351,
    9432, 102399, 51311, 23257, 136897, 48378, 38603, 10681, 10730, 170229, 49906, 197000, 2268,
    266047, 314745, 272844, 82431, 12348, 151995, 284188, 243534, 105242, 67703, 118281, 147400,
    200404, 123207, 24876, 243736, 93384, 48924, 165896, 43737, 25919, 67468, 100088, 138983,
    311972, 212045, 149010, 91201, 198667, 210659, 345956, 273382, 354513, 335882, 286288, 110873,
    119680, 108915]
private theorem eq12 : m9 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [30935, 214798, 30015, 35268, 153143, 136145, 91391, 222132, 137182, 1014, 28097, 100643,
    229979, 246948, 309304, 100678, 200153, 34442, 38488, 34464, 10694, 64644, 276146, 23948,
    22485, 9399, 109559, 34739, 86275, 63618, 160589, 51652, 10835, 850, 41229, 31388, 100726,
    9434, 374, 63578, 267250, 100961, 54006, 23511, 222199, 10648, 10534, 80646, 99968, 51759,
    105171, 30275, 81001, 101389, 202734, 80321, 172731, 51311, 23257, 41323, 98543, 89581, 38603,
    10681, 964, 197000, 2268, 271165, 12348, 65920, 151995, 166199, 65615, 131986, 243534, 176557,
    81428, 32031, 243585, 147400, 258866, 282510, 226676, 222059, 123207, 24876, 243736, 93384,
    165896, 67468, 100088, 154438, 138983, 305032, 202287, 82769, 238659, 91201, 210659, 350118,
    286288, 61921, 119680, 111471, 108915, 88234]
private theorem eq13 : m9 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [9066]
private theorem eq14 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -2, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [50684, 27438, 9117, 52897, 50202, 75453, 50719, 22419, 100623, 100664, 143026, 52728, 75840,
    113753, 50796, 75689, 82215, 52944, 109527, 222132, 54911, 63182, 145403, 9262, 9275, 54913,
    111882, 104149, 38375, 88728, 297, 127196, 29919, 40946, 98462, 320, 34773, 170085, 31191,
    518, 270203, 219514, 52752, 9782, 240168, 104227, 83413, 153545, 151941, 103783, 170177,
    30021, 109609, 104203, 281736, 252573, 164405, 170147, 129916, 234819, 267248, 109594, 184132,
    103919, 87371, 27865, 63781, 104493, 111579, 23371, 164716, 1464, 159328, 112080, 136963,
    127582, 232548, 104459, 98541, 55832, 170377, 91714, 184601, 184576, 101107, 111554, 35612,
    100826, 164680, 50964, 10011, 117874, 1289, 35619, 34500, 131777, 302512, 275096, 55304,
    303387, 111930, 83330, 100243, 250797, 35362, 111907, 10709, 181321, 40494, 10625, 215134,
    23570, 82269, 29941, 104775, 25078, 76229, 41237, 1152, 309378, 196366, 23516, 164553, 340973,
    207016, 151967, 102217, 170213, 29989, 112021, 127540, 23477, 38603, 23500, 41306, 55419,
    103479, 24262, 234872, 111129, 111142, 40424, 83300, 257067, 32189, 104533, 226233, 42075,
    222283, 118069, 197778, 64782, 232653, 3268, 173708, 261816, 1736, 206336, 114222, 104999,
    102427, 251125, 25107, 184156, 109929, 243451, 258883, 185590, 173516, 325559, 132300, 87249,
    80638, 89460, 164837, 35892, 34365, 92095, 41529, 114232, 53071, 206221, 50339, 1801, 39194,
    23972, 303630, 172850, 183261, 164216, 77297, 53314, 121281, 185509, 131905, 209198, 2531,
    103533, 92149, 102890, 170701, 215481, 103844, 48400, 3452, 235044, 188951, 236291, 197982,
    166182, 112153, 24060, 109841, 11912, 30264, 12481, 166771, 81358, 258652, 284180, 13127,
    144972, 12557, 275843, 66061, 25488, 185641, 248950, 237784, 276499, 266951, 52005, 165611,
    24592, 121703, 3883, 260903, 106306, 105509, 105529, 106355, 106405, 122438, 129693, 278724,
    106489, 273020, 177061, 68264, 14956, 191771, 106631, 195401, 112927, 177653, 181815, 24885,
    41414, 185845, 155322, 154210, 210608, 189928, 117952, 165257, 103892, 53080, 56246, 171082,
    136647, 170585, 242006, 323026, 166048, 211982, 231433, 170634, 243301, 128078, 165315,
    207113, 121309, 41647, 272905, 314745, 190127, 170451, 243437, 51782, 251734, 134632, 191675,
    188803, 316216, 56442, 147186, 197733, 24079, 78247, 237300, 215740, 181455, 289235, 253007,
    58035, 114430, 247504, 92293, 106046, 164062, 295128, 163329, 101680, 235017, 4522, 105331,
    235118, 52595, 112464, 98960, 38035, 13494, 112729, 54159, 166803, 175769, 58980, 220201,
    112761, 4628, 42604, 156312, 159267, 173574, 165764, 106428, 114697, 3008, 166923, 39609,
    249438, 67117, 67131, 32498, 173295, 226668, 341683, 165833, 43679, 84350, 35020, 92436,
    13924, 172742, 77756, 1834, 98660, 25125, 171106, 128011, 307386, 266342, 165353, 42353,
    105932, 115041, 135137, 267468, 15271, 185966, 14350, 263367, 153784, 274497, 242349, 231498,
    247556, 66775, 176885, 37684, 188821, 147908, 66113, 4489, 106099, 106118, 122957, 14515,
    279836, 14587, 300643, 247570, 171315, 220183, 226454, 209146, 87561, 221845, 152167, 114620,
    93947, 118304, 130557, 293973, 147400, 90302, 129537, 106500, 166938, 51610, 252474, 297726,
    270217, 166482, 166517, 211624, 225168, 25860, 105741, 300151, 165894, 78749, 15002, 200995,
    67423, 198132, 93441, 323268, 181901, 65300, 57707, 173751, 243863, 101667, 3571, 43807,
    243785, 122216, 291013, 135220, 201670, 42510, 226446, 4579, 15393, 58351, 67068, 115385,
    232952, 81486]
private theorem eq15c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [122619, 14020, 185799, 39649, 248802, 310533, 110338, 186101, 155984, 118437, 100088, 202640,
    203838, 347637, 170969, 84039, 207540, 159665, 273028, 343051, 192423, 330360, 106916, 327552,
    291044, 69088, 69149, 106928, 306283, 353412, 177794, 52165, 342767, 285422, 186394, 36513,
    214449, 271363, 309611, 338146, 190416, 308905, 244150, 285493, 285512, 107171, 341910,
    237644, 69662, 257256, 276602, 355652, 69729, 300714, 357717, 329133, 314909, 315279, 266863,
    353028, 201788, 85748, 70023, 321514, 319351, 182009, 16340, 315320, 279067, 116428, 184382,
    256962, 320186, 359391, 262410, 349106, 263760, 107385, 167294, 16449, 349134, 174166, 107406,
    334738, 350083, 116576, 116592, 116628, 211558, 5679, 149051, 171907, 331996, 178320, 275968,
    175945, 149091, 244468, 248831, 294110, 282958, 345925, 70401, 227769, 253997, 113222, 99174,
    91248, 116845, 331017, 326620, 154708, 186647, 358705, 273394, 331882, 362299, 363630, 154750,
    100521, 107760, 227937, 254038, 322275, 190598, 70859, 363011, 79182, 240578, 254113, 195726,
    217072, 232388, 143481, 285721, 264118, 291571, 17372, 39788, 348399, 214716, 289081, 224595,
    45337, 280326, 325718, 271672, 276834, 358750, 272256, 279447, 228313, 140367, 220762, 283378,
    134715, 217434, 354931, 167904, 53674, 220826, 7167, 280481, 330658, 356701, 140473, 214555,
    239117, 18039, 82935, 343260, 124148, 172150, 332129, 348107, 331608, 18099, 362796, 245018,
    217670, 302121, 289100, 239228, 288157, 45897, 361328, 245059, 290536, 189951, 228616, 228711,
    250991, 315004, 338809, 338828, 182525, 304441, 314563, 295814, 314171, 346066, 268885,
    184074, 294345, 295867, 337246, 302954, 317757, 351630, 350802, 230940, 326131, 269009,
    334985, 231545, 242187, 231275, 323821, 217912, 359149, 18863, 96402, 345217, 7948, 295875,
    39904, 363453, 60991, 269183, 271993, 252091, 331365, 346738, 358219, 223101, 179664, 8204,
    306114, 154961, 284797, 299958, 333327, 201924, 355149, 239354, 351159, 96718, 266381, 287073,
    46611, 46634, 96792, 343420, 361664, 36848, 279542, 332709, 46697, 26729, 298821, 19493,
    329616, 179844, 252146, 347079, 351527, 189683, 52364, 309507, 360814, 176084, 19869, 182662,
    325114, 153862, 277469, 301366, 296020, 319707, 125767, 286366, 269343, 158716, 191500,
    361225, 324574, 333715, 47152, 299071, 191097, 334163, 117077, 319118, 255240, 300212, 102489,
    187999, 223245, 113357, 341598, 188034, 231351, 229406, 107952, 180336, 255311, 230958,
    262988, 260332, 230471, 108136, 62367, 242567, 99442, 234495, 210552, 360005, 34097, 180564,
    108346, 348510, 246372, 102305, 270885, 182876, 175069, 108505, 281241, 21144, 308469, 117404,
    267212, 113452, 172467, 47513, 201448, 270088, 118769, 113488, 172556, 223500, 151496, 224776,
    267244, 346185, 349024, 47625, 52682, 213515, 342685, 265007, 142615, 75012, 277890, 353667,
    296360, 286753, 172645, 21847, 109155, 113580, 281432, 339672, 88296, 265229, 102327, 21883,
    229874, 126705, 181256, 281648, 188515, 206176, 62897, 362213, 48080, 344995, 169904, 62993,
    343719]
private theorem eq15c450 : m15c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16c0 : List Nat :=
  [40262, 75412, 22276, 81, 22338, 9142, 148, 80350, 246907, 75595, 170067, 54961, 49519, 38324,
    100626, 200153, 63274, 111529, 144238, 9467, 127320, 242830, 232088, 31049, 33595, 75745, 411,
    76087, 75823, 104142, 40854, 98432, 351, 51102, 276146, 55338, 104211, 252596, 101423, 83153,
    319, 197618, 136217, 100933, 176297, 63551, 206923, 99596, 102399, 37251, 252292, 83275,
    91644, 28714, 188597, 230664, 100833, 181292, 188673, 225907, 10357, 52778, 175437, 183196,
    303368, 146743, 134926, 88931, 28438, 83432, 33687, 120379, 31670, 313289, 88866, 1571,
    104521, 112240, 104928, 22899, 100953, 230882, 117862, 109695, 680, 145505, 170342, 170229,
    323344, 164764, 159313, 54632, 91047, 23868, 48378, 76253, 64474, 112010, 41173, 35346, 1648,
    38488, 76222, 91897, 41196, 35574, 23134, 83555, 76287, 234885, 91833, 100353, 50932, 219597,
    1171, 80813, 164510, 64210, 30074, 197694, 3253, 209244, 131939, 50437, 3495, 203673, 133741,
    112206, 172840, 225853, 98607, 37588, 156552, 92064, 282537, 51199, 311880, 184663, 93573,
    313370, 2338, 258423, 252807, 343855, 258713, 137441, 176799, 215679, 247372, 48640, 241569,
    302589, 29047, 251775, 198164, 37366, 93655, 89673, 25474, 176521, 14355, 222461, 231804,
    130083, 165655, 3912, 266134, 165818, 170905, 256375, 115424, 112938, 35029, 106740, 137601,
    137630, 276269, 159079, 53046, 11491, 93549, 51738, 112257, 211298, 271165, 173357, 117945,
    105008, 101156, 90006, 66530, 183056, 101532, 82431, 224870, 197923, 230025, 144296, 226194,
    56547, 98851, 305010, 284327, 92979, 58075, 185983, 105242, 241327, 263283, 156174, 98918,
    68504, 4498, 101734, 226581, 118218, 240296, 114563, 85651, 215879, 173869, 196839, 279785,
    253240, 112838, 257646, 230124, 119767, 115345, 110262, 114746, 223745, 42841, 165798, 348538,
    198079, 166538, 323399, 93329, 243736, 156468, 122797, 106734, 77896, 31329, 49615, 117971,
    166039, 131889, 263306, 24366, 285178, 57652, 241262, 120752, 120958, 32227, 171243, 39268,
    171260, 43188, 173465, 51475, 243201, 13150, 111651, 106018, 25605, 13282, 232638, 13340,
    177307, 105302, 248974, 252909, 252915, 42471, 250519, 251624, 106138, 57349, 67773, 103631,
    57360, 191924, 138564, 57431, 101750, 93851, 43534, 138244, 115302, 177557, 42533, 177593,
    147637, 215892, 105498, 3958, 112825, 4031, 130369, 110253, 118325, 14812, 249396, 89819,
    293988, 282510, 177633, 78631, 220334, 165855, 41980, 77040, 171686, 106768, 15535, 122813,
    84025, 173659, 173666, 57576, 43030, 250852, 156712, 278889, 156740, 336186, 328668, 291143,
    110390, 243996, 94399, 107061, 113088, 207776, 354874, 275949, 115976, 340806, 69643, 107215,
    174042, 178113, 348228, 360284, 91201, 216782, 16698, 167440, 355715, 238717, 111419, 342113,
    361861, 167700, 204349, 86496, 44733, 356901, 44767, 118717, 247849, 203502, 244678, 340935,
    351384, 128727, 340348, 298200, 17446, 327765, 306564, 311559, 225291, 363510, 348408, 6957,
    334074, 140375, 196421, 130641, 209743, 149918, 161481, 86588, 329527, 270036, 172135, 174501,
    283451, 244972, 174530, 356482, 168259, 172184, 262489, 124719, 35146, 279194, 348797, 277161,
    311585, 269005, 60873, 274009, 125029, 158397, 350519, 361598, 231867, 154979, 360795, 283888,
    322606, 290725, 362749, 351536, 313012, 19805, 258341, 134509, 317207, 158744, 169109, 282882,
    172784, 195956, 107910, 107929, 151260, 250092, 201171, 20964, 108415, 111428, 266889, 126257,
    324554, 108569, 34116, 352668, 325212, 118784, 175179, 357867, 255557, 114009, 219110]
private theorem eq16c0 : m15 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -4, -1) (1, 0, 1)
  c16c0 = m16c0 := by decide +kernel
private noncomputable def c16c450 : List Nat :=
  [302448, 363812, 209951, 109242, 313211, 48017, 109366, 113696, 295057]
private theorem eq16c450 : m16c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -4, -1) (1, 0,
  1) c16c450 = m16 := by decide +kernel
private theorem eq16 : m15 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -4, -1) (1, 0, 1)
  (c16c0 ++ c16c450) = m16 := (fastChain eq16c0 eq16c450)
private noncomputable def c17 : List Nat :=
  [37183, 27463, 22321, 49497, 75457, 63189, 48154, 102348, 75630, 127092, 31033, 55000, 251505,
    75552, 219421, 37212, 114058, 9395, 86653, 296680, 37234, 85328, 278673, 184, 34880, 109568,
    51085, 104956, 75892, 258177, 35702, 63321, 48275, 183530, 196745, 2214, 12018, 113818,
    242942, 318932, 75834, 23381, 1485, 23929, 85380, 65819, 56884, 56989, 214036, 136201, 252686,
    38568, 104396, 51311, 51708, 40450, 10437, 152020, 30194, 109743, 100337, 10397, 89977, 56365,
    200896, 215706, 102925, 247415, 101253, 99750, 58215, 170919, 50229, 160586, 1596, 101393,
    37615, 50287, 104422, 34302, 136897, 1610, 31617, 23626, 114198, 92579, 37349, 138365, 215393,
    247277, 104643, 65215, 2300, 77398, 131528, 240279, 42262, 76981, 57919, 114259, 278024,
    183632, 138409, 122052, 128231, 210175, 105213, 121652, 86351, 2739, 13432, 92388, 3742,
    66887, 105449, 42513, 106202, 101802, 67972, 54168, 118367, 207511, 293911, 35414, 110281,
    78644, 106597, 34408, 93309, 272489, 238250, 42948, 123250, 225199, 24898, 59082, 129709,
    52150, 118153, 58666, 115673, 183914, 94332, 354987, 263513, 327610, 115791, 189274, 16770,
    211697, 334626, 5717, 361213, 337278, 346346, 319655, 61124, 46550, 260064, 229133, 353949,
    49192, 317034, 218292, 280948, 289039, 249159, 73490, 355918, 199353, 141970, 108195, 74623,
    108739, 108854, 341470]
private theorem eq17 : m16 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 20 30 m17 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [38261, 37175, 219405, 91372, 54858, 37554, 131330, 22357, 48146, 127092, 63375, 164287, 34765,
    55000, 37653, 85328, 64643, 278673, 144818, 63321, 131708, 102517, 23929, 75834, 1485, 85380,
    196745, 56884, 12018, 50829, 104396, 51285, 51684, 40450, 55796, 52979, 28744, 160508, 152020,
    170352, 30194, 55885, 164739, 109743, 38938, 243113, 164921, 129597, 2735, 130049, 175840,
    186081, 113818, 160586, 136201, 51311, 127402, 51708, 101393, 223597, 136897, 1610, 100337,
    10397, 172876, 162724, 284854, 77398, 131528, 51813, 340977, 76981, 243193, 102457, 128231,
    145924, 58215, 13432, 118261, 3742, 106202, 293860, 43637, 177089, 106584, 170927, 123212,
    272489, 238250, 331892, 42950, 138775, 251832, 249889, 205778, 85794, 335315, 152962, 346340,
    319651, 61124, 245693, 96781, 229133, 305652, 290075, 293480, 218646, 342942, 363875, 62272,
    331149]
private theorem eq18 : m16 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [221764, 52527, 75476, 214798, 219405, 22363, 37554, 9133, 113764, 55000, 49497, 184, 219421,
    54825, 131330, 40784, 48237, 23007, 235655, 164329, 222157, 34765, 164367, 102348, 230,
    127288, 172, 22787, 153991, 245, 225683, 37615, 265269, 126993, 296680, 170028, 91663, 184877,
    34491, 173173, 501, 76592, 23383, 309304, 164287, 50803, 50829, 160586, 136201, 64148, 134929,
    28744, 164739, 41340, 2185, 105205, 1567, 104957, 219709, 63931, 170352, 38938, 243113,
    165206, 138365, 92101, 133658, 299538, 188923, 209250, 164921, 78151, 200896, 3567, 56989,
    243193, 130049, 318883, 92892, 105109, 13167, 77547, 36342, 88554, 293860, 24855, 1014, 56192,
    51311, 183530, 1060, 1450, 109634, 160508, 23687, 103468, 109743, 23714, 100337, 2268, 171088,
    41594, 121933, 308649, 159208, 166080, 1919, 2026, 197905, 57832, 2735, 240279, 100334,
    144503, 226755, 191708, 305280, 200940, 93725, 243554, 32012, 119128, 189167, 4572, 66887,
    3781, 67819, 13528, 261519, 2949, 156578, 166473, 43637, 80977, 12796, 171601, 30275, 166505,
    230744, 41941, 146059, 253366, 42950, 175840, 186081, 173995, 225199, 262763, 275884, 285349,
    244061, 5119, 139416, 44037, 244237, 202187, 294120, 276007, 361739, 362901, 309075, 340220,
    319028, 206950, 354019, 228503, 313763, 268497, 172169, 45884, 95698, 86604, 198821, 339466,
    233970, 351950, 85794, 144370, 335315, 150569, 290034, 218654, 218658, 342942, 363875, 352161,
    229559, 108854, 169635, 188397, 341470]
private theorem eq19 : m16 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [37183, 221764, 27463, 22321, 219405, 214798, 75476, 37554, 63, 113764, 31033, 164329, 86653,
    170170, 172, 48154, 235655, 242795, 9395, 50803, 37234, 85328, 11084, 219421, 86772, 501,
    50880, 164287, 63321, 34880, 850, 258177, 56989, 22787, 170300, 104422, 23381, 85380, 147156,
    103489, 28729, 64148, 104956, 37615, 10835, 89977, 114367, 164921, 215706, 163502, 3567, 2735,
    43201, 76981, 214036, 36002, 243193, 101253, 105213, 145581, 42948, 123250, 175840, 48631,
    1014, 80742, 3219, 51311, 51708, 1120, 63931, 247064, 10437, 34302, 109634, 103468, 31617,
    10730, 183200, 2268, 104643, 3317, 2026, 163480, 13055, 41487, 284854, 131528, 247436, 42262,
    52806, 171291, 12405, 100334, 226755, 122052, 12598, 86351, 200940, 2739, 119162, 189167,
    4572, 257899, 66887, 163636, 43594, 51574, 166411, 118367, 213815, 35414, 110281, 78644,
    38136, 93305, 238250, 41941, 106681, 106714, 115673, 319189, 354987, 5119, 334626, 294120,
    335569, 273372, 60332, 85794, 337278, 46550, 324738, 19330, 218292, 322639, 362101, 342942,
    363875, 108195, 108854, 111805, 200732, 75071]
private theorem eq20 : m16 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21c0 : List Nat :=
  [221764, 40262, 22276, 9133, 22363, 164246, 48237, 54825, 246907, 184, 131330, 170067, 127082,
    164329, 102348, 144818, 219464, 169980, 63274, 164287, 40854, 40940, 54975, 85326, 245, 31108,
    34765, 127288, 75823, 37653, 55000, 127320, 33595, 100626, 129415, 131708, 98432, 63227,
    164367, 164379, 102517, 183136, 153257, 76592, 100833, 232, 296680, 197618, 99596, 100933,
    170028, 91663, 309630, 252596, 55313, 183240, 83284, 188597, 51684, 56192, 10932, 10357,
    170207, 170352, 23134, 243113, 396, 230664, 309319, 134926, 40408, 1648, 51311, 127402, 11117,
    265269, 134199, 173173, 256872, 76011, 41098, 28714, 88866, 120628, 101393, 117862, 1254,
    28744, 83555, 188659, 303368, 50829, 164764, 54632, 1343, 51285, 1382, 28135, 49658, 230882,
    52979, 160508, 23687, 164739, 109743, 38938, 64208, 252645, 55566, 225014, 224306, 77179,
    136217, 219709, 109705, 55885, 184877, 83432, 949, 170229, 38610, 136201, 112240, 1120, 91047,
    55796, 223597, 219597, 134929, 1610, 28438, 164510, 680, 119526, 119108, 77291, 130049,
    251775, 68709, 112836, 166397, 230124, 160586, 104957, 49582, 23858, 81041, 144861, 250444,
    50304, 100353, 165161, 2185, 164815, 165206, 92579, 11499, 138365, 165273, 3352, 210100,
    299524, 159208, 343855, 166728, 270275, 247362, 241569, 203673, 133741, 173802, 65542, 100334,
    243193, 92892, 105105, 145924, 156174, 68504, 231804, 130373, 170789, 293860, 348538, 172840,
    122797, 225199, 98607, 1450, 109634, 103468, 23905, 876, 100337, 55484, 170422, 155228, 93549,
    311880, 93573, 160566, 131889, 171088, 293937, 308649, 92101, 183056, 120752, 188923, 1919,
    147268, 164921, 197923, 32227, 90093, 78151, 3495, 230025, 284854, 3535, 188966, 191848,
    260878, 318883, 105942, 81372, 284218, 184169, 58766, 176521, 105242, 189086, 241327, 176588,
    4502, 101734, 13430, 189167, 240296, 191924, 147972, 152146, 13528, 28305, 148077, 261519,
    2949, 171439, 110253, 257646, 249396, 111313, 78543, 122493, 266134, 43637, 177089, 165798,
    115397, 80977, 198079, 256955, 170905, 24855, 165065, 323399, 93329, 331892, 42950, 251832,
    106734, 111966, 1171, 114162, 30194, 184629, 89639, 290929, 56692, 313370, 209244, 166080,
    133658, 2026, 176410, 197905, 42144, 82431, 171243, 162724, 57832, 144296, 226194, 2735,
    43188, 185286, 340977, 54459, 198190, 13150, 111651, 105120, 92979, 58075, 231485, 128287,
    156158, 14363, 92322, 252909, 31972, 84221, 42471, 66860, 189136, 43439, 226915, 58373, 93851,
    13544, 87544, 115302, 173845, 42539, 159545, 68004, 138644, 196839, 93964, 54168, 171456,
    287278, 181793, 4697, 129672, 136292, 67022, 166457, 166473, 152225, 171562, 278008, 175620,
    220334, 171601, 170927, 165855, 256375, 67285, 166538, 230744, 272489, 41941, 215947, 320270,
    175840, 186081, 173995, 192368, 112938, 171686, 326572, 279134, 258942, 291143, 115845, 15699,
    339833, 5043, 5119, 308920, 189274, 116094, 44037, 201050, 166997, 116121, 346216, 171785,
    238576, 238596, 266322, 69895, 5333, 250587, 160839, 263745, 91205, 198667, 16708, 174224,
    167395, 278125, 167440, 195683, 94609, 220544, 111419, 149556, 81799, 59225, 271483, 295499,
    336540, 351384, 340350, 341224, 95142, 355090, 274584, 309912, 143621, 309075, 340220, 344458,
    322336, 17784, 167946, 357415, 45630, 86588, 270032, 354019, 172135, 150084, 162190, 220900,
    172169, 327315, 272747, 168259, 86604, 172184, 306705, 33002, 154857, 86193, 258282, 85794,
    144370, 335315, 363901, 249000, 152962, 363438, 361598, 231867, 168563, 324381, 356821]
private theorem eq21c0 : m15 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -4, -3) (1, 0, 1)
  c21c0 = m21c0 := by decide +kernel
private noncomputable def c21c450 : List Nat :=
  [274107, 360795, 293455, 362749, 128975, 73389, 187635, 305652, 125701, 125721, 19893, 317207,
    293480, 239616, 162328, 269440, 218654, 102057, 195956, 347514, 117252, 182810, 113402,
    241553, 342989, 142228, 325197, 182837, 111428, 230530, 246413, 129089, 357144, 108569,
    363802, 34116, 347896, 118784, 339033, 21389, 299177, 114009, 341677, 209951, 188397, 172666,
    297159]
private theorem eq21c450 : m21c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -4, -3) (1, 0,
  1) c21c450 = m21 := by decide +kernel
private theorem eq21 : m15 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -4, -3) (1, 0, 1)
  (c21c0 ++ c21c450) = m21 := (fastChain eq21c0 eq21c450)
private noncomputable def c22 : List Nat :=
  [38261, 91372, 81, 148, 22338, 9142, 91399, 75595, 129884, 35566, 170046, 431, 63298, 23007,
    37251, 200153, 252555, 35572, 63603, 104396, 48378, 145698, 308609, 9467, 56231, 75834, 23929,
    85380, 257551, 181335, 31670, 238211, 39297, 111529, 41196, 37588, 76253, 80813, 103413,
    41173, 101156, 31724, 185550, 56527, 29109, 242315, 128231, 267505, 289214, 198020, 238224,
    110262, 173231, 106740, 104142, 75745, 159313, 56143, 38488, 91760, 40450, 50287, 56161,
    31329, 188673, 10871, 247038, 196745, 152036, 101008, 258423, 256919, 258713, 176799, 172876,
    56884, 170731, 173457, 12018, 133683, 93655, 102457, 206436, 241341, 58215, 106086, 14662,
    138244, 138906, 177593, 163635, 128517, 343888, 222605, 177055, 14875, 106584, 13870, 283144,
    32541, 123212, 238250, 185398, 41980, 138775, 285233, 326007, 212368, 312228, 233535, 17446,
    6959, 124719, 135648, 187457, 269005, 202207, 60873, 319651, 363734, 282882, 47168, 172784,
    362101, 189731, 62272, 108039, 250092, 180650, 354246, 184979, 169635, 313327, 188410]
private theorem eq22 : m21 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 20 30 m22 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [38261, 54768, 75388, 91372, 127059, 22338, 75531, 91399, 75595, 126979, 22440, 129884, 229953,
    170046, 164448, 200153, 127148, 185114, 23007, 63603, 31575, 225683, 56143, 35572, 63404,
    127561, 247038, 181335, 158997, 126993, 119976, 55757, 75834, 23929, 31450, 145698, 22977,
    56506, 29109, 132347, 186230, 173231, 24901, 75745, 111529, 104396, 127348, 120592, 154157,
    56231, 230683, 51160, 2153, 10871, 64040, 183198, 102406, 238211, 39182, 134975, 185550,
    77398, 137537, 56527, 78217, 52806, 12018, 133683, 242315, 102457, 128231, 198193, 86344,
    4402, 106086, 14662, 39621, 13870, 283144, 123212, 238250, 185398, 146059, 41982, 138775,
    181826, 145624, 135648, 187457, 234010, 60875, 319651, 61098, 47168, 172784, 300170, 218658,
    308353, 62280, 180650, 169635, 188408]
private theorem eq23 : m21 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [54768, 52527, 22323, 246882, 40281, 219405, 126979, 119937, 91399, 9142, 23007, 63378, 30956,
    225683, 22440, 276150, 465, 164239, 252628, 126993, 63404, 63603, 262661, 219421, 313289,
    158902, 119725, 183152, 35572, 23714, 129884, 38358, 56143, 10190, 154157, 252580, 247038,
    31670, 23317, 106740, 246939, 119976, 1638, 260711, 120592, 38488, 230683, 221479, 23929,
    183198, 41346, 183031, 137537, 56649, 29109, 242315, 14239, 226755, 132345, 13167, 86344,
    241341, 173231, 283144, 24901, 50803, 104142, 83153, 104396, 127348, 55911, 10840, 23466,
    76253, 183834, 156552, 170432, 225064, 171043, 102826, 39182, 240315, 196211, 209250, 56506,
    56527, 78217, 133683, 138416, 258738, 144718, 198193, 132399, 200940, 106086, 161754, 122598,
    13782, 105649, 152258, 132159, 105669, 13893, 14969, 146059, 173983, 156510, 181826, 330484,
    311145, 193048, 202187, 52279, 342904, 340040, 182293, 336547, 145624, 45884, 124719, 135648,
    187457, 319576, 60875, 61098, 8236, 8330, 228948, 218658, 180650, 169635, 313327, 188408]
private theorem eq24 : m21 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [52527, 75412, 219405, 81, 37554, 22338, 9142, 148, 49497, 219421, 113764, 80350, 75595, 235655,
    38324, 40784, 126993, 63378, 242830, 31049, 23007, 319, 225683, 172, 51102, 200153, 111529,
    226014, 75745, 9467, 37251, 164586, 101423, 35574, 323344, 23317, 104142, 83153, 313289, 1571,
    64148, 63931, 23383, 41196, 176357, 309304, 134886, 31670, 265252, 224962, 10190, 1567, 22899,
    22841, 48378, 23466, 76253, 109695, 183196, 23164, 41173, 137630, 184663, 230716, 112202,
    56649, 25474, 13167, 86344, 77547, 88554, 110262, 115424, 106740, 49519, 127348, 31329, 37588,
    80813, 23714, 234885, 243220, 183031, 53046, 101156, 209250, 48640, 50437, 185550, 302589,
    56547, 241211, 226755, 93655, 144718, 200940, 243554, 106086, 119128, 3781, 67819, 101750,
    138244, 128488, 138906, 177593, 3958, 165702, 161314, 24661, 105649, 13893, 146059, 35029,
    107215, 202187, 6959, 39804, 209743, 228503, 313763, 45884, 95698, 124719, 135648, 269005,
    322606, 290034, 19679, 218658, 363875, 352161, 184979, 169635]
private theorem eq25 : m21 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [32, 221764, 75412, 40262, 219405, 80, 9133, 54802, 22363, 9142, 214798, 22452, 185, 38324,
    219421, 172, 55000, 235655, 54825, 80350, 131330, 126993, 232517, 144818, 170067, 63143,
    85326, 54961, 23007, 63378, 104142, 40940, 31108, 127288, 164329, 127082, 144385, 40784, 245,
    34765, 319, 75823, 83153, 501, 252596, 170028, 50829, 99596, 76592, 164287, 176297, 309319,
    265269, 252628, 309630, 63227, 296680, 120065, 55313, 10357, 50803, 41098, 1571, 184877,
    35651, 129974, 230, 38488, 83432, 234885, 222199, 164586, 256872, 31670, 183834, 225014,
    54632, 224962, 1014, 1648, 136217, 104957, 1060, 1450, 23714, 83555, 134886, 303368, 38610,
    266, 160586, 134926, 40408, 120628, 28381, 64148, 51311, 1420, 91047, 109634, 1254, 48378,
    876, 28773, 23164, 949, 265252, 76955, 14363, 164764, 134585, 28714, 104928, 63931, 41196,
    23466, 11117, 164739, 221479, 28438, 76253, 76625, 197905, 197923, 165373, 65867, 82615,
    50437, 203673, 92892, 105109, 145924, 36268, 86344, 106071, 166346, 135278, 1382, 260711,
    1567, 127396, 22841, 23383, 230882, 28744, 23687, 103468, 2185, 243220, 311880, 119108,
    209244, 256266, 90017, 100389, 92740, 121336, 164921, 2026, 32227, 53104, 39268, 57832,
    284854, 133741, 39297, 100334, 243193, 318883, 226755, 132345, 13167, 144718, 176521, 231485,
    241327, 77547, 176588, 4442, 36342, 2810, 81442, 14603, 4572, 3737, 106214, 159545, 4618,
    215879, 148077, 195493, 112836, 166397, 88554, 170789, 156578, 266135, 28119, 51285, 1638,
    127348, 49582, 98599, 1171, 134929, 160508, 102528, 188675, 38938, 156552, 165206, 170422,
    183031, 11491, 3289, 117971, 39182, 313370, 308649, 159208, 92101, 166080, 153309, 166111,
    133658, 137441, 188923, 90989, 147101, 183266, 1958, 57787, 163480, 230025, 30406, 159109,
    302589, 165414, 65542, 260878, 198190, 191708, 138416, 39370, 143324, 252909, 93725, 243554,
    92350, 101279, 106086, 13423, 92373, 250835, 3660, 32012, 119128, 66878, 58798, 14639, 240296,
    57360, 113858, 191924, 147972, 257899, 3781, 101750, 66908, 30469, 93843, 87544, 128492,
    177593, 196839, 54168, 2949, 129659, 130373, 129672, 110253, 24661, 4041, 293860, 67006,
    115359, 253357, 122493, 279134, 333556, 275884, 285349, 177786, 197057, 4953, 339833, 115976,
    5119, 139416, 189274, 70845, 336540, 351384, 95142, 339397, 95476, 71547, 362901, 209743,
    172018, 7178, 314073, 212667, 124719, 135648, 233935, 258296, 18741, 85794, 144370, 124929,
    335315, 356791, 130684, 204888, 271983, 158387, 237705, 8236, 8330, 228948, 274107, 351977,
    360795, 46873, 290034, 128975, 19679, 61993, 292665, 195956, 347514, 363875, 182810, 342989,
    182843, 299177, 108896, 151738, 180927, 224802, 184979]
private theorem eq26 : m15 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [126979, 75476, 113764, 22276, 37554, 22338, 33595, 75595, 222157, 242830, 40854, 127320,
    188597, 465, 102348, 9504, 343, 35574, 183196, 680, 49519, 22787, 55250, 134818, 109743,
    105205, 158902, 230664, 170229, 164815, 166157, 200896, 230716, 101734, 189167, 83284, 56192,
    112240, 219709, 219597, 170352, 164794, 51199, 184663, 2268, 41594, 66530, 299538, 82431,
    78151, 48640, 3495, 32260, 198164, 13150, 111651, 93655, 25474, 92979, 263283, 156174, 13430,
    148285, 115302, 163636, 223716, 166997, 107215, 244237, 59225, 18582, 351950, 81883, 114009,
    307199]
private theorem eq27 : m26 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, -8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [40281, 29817, 126979, 119937, 22276, 246907, 23204, 164239, 22440, 129884, 33595, 102517,
    241981, 89246, 41041, 183136, 164246, 102348, 63298, 465, 183198, 262661, 40854, 76011,
    183152, 109743, 250444, 39017, 158902, 230664, 51684, 10840, 223597, 28875, 131809, 247362,
    13150, 101734, 189167, 131698, 112240, 154157, 219709, 219597, 23903, 170352, 176357, 170229,
    164794, 164815, 92579, 183056, 78151, 3495, 164997, 78217, 293967, 29109, 111651, 136266,
    156174, 4502, 43439, 238101, 13430, 161748, 135257, 93964, 152209, 308658, 296520, 166997,
    59225, 182293, 274584, 33002, 187457, 308119, 60875, 61098, 26794, 142228, 180650]
private theorem eq28 : m26 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, -8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 20 30 m28 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [40281, 29817, 126979, 119937, 113764, 22276, 230802, 37554, 164239, 101, 23204, 103383, 55048,
    241981, 89246, 183136, 465, 102348, 63298, 1401, 183152, 620, 1264, 109743, 262661, 39017,
    9317, 158902, 134818, 127180, 51684, 10840, 127461, 155610, 166157, 13150, 101734, 118367,
    30042, 49519, 343, 154157, 219709, 170352, 104466, 35700, 170229, 164815, 82431, 78151, 48640,
    3491, 230716, 78169, 226775, 136266, 290871, 15353, 3633, 4502, 189136, 43439, 238101, 13430,
    148285, 135257, 165638, 152209, 223716, 110352, 177724, 111220, 296520, 263109, 166997,
    123370, 59225, 182293, 197363, 179317, 320422, 308119, 7996, 61098, 332720, 26794]
private theorem eq29 : m26 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, -8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [75476, 113764, 230802, 37554, 33595, 22808, 130256, 63, 222157, 103383, 9395, 23204, 242830,
    241981, 101, 55048, 209100, 463, 27969, 49519, 620, 1401, 1264, 9317, 127320, 22787, 9504,
    343, 222232, 98483, 39017, 105205, 230125, 9296, 230664, 134818, 3219, 680, 99721, 1781,
    166157, 3495, 200896, 37704, 158902, 103489, 84049, 55700, 164020, 51199, 3317, 66530, 127745,
    25183, 222510, 48640, 230716, 235685, 104713, 25474, 136266, 119162, 238101, 115302, 88759,
    152209, 223716, 118367, 326603, 244061, 107046, 111220, 259057, 256401, 213851, 182293,
    140113, 212440, 153914, 197363, 298332, 360632, 81883, 18956, 61098, 96605, 304754, 40004]
private theorem eq30 : m26 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, -8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [32, 221764, 75412, 230802, 40262, 219405, 63, 75476, 9133, 22338, 113764, 9142, 214798, 37554,
    22808, 185, 222157, 75595, 235655, 219421, 172, 38332, 126993, 40854, 164329, 9363, 54961,
    33595, 49519, 9395, 23007, 86772, 104142, 35495, 22787, 242830, 9504, 55048, 351, 252596,
    127320, 501, 230664, 319, 83153, 176297, 245, 34765, 134818, 50803, 104211, 170028, 265269,
    252628, 10730, 164287, 51311, 234885, 31670, 35651, 103489, 101423, 680, 252645, 134648,
    37251, 28714, 120379, 1536, 1648, 1567, 136217, 37615, 1420, 23383, 23687, 164739, 109695,
    41340, 170229, 1014, 80392, 77179, 1571, 3219, 64148, 38488, 104928, 1043, 104422, 63931,
    37588, 103468, 221479, 28438, 76253, 23714, 876, 33687, 161042, 215979, 3495, 13055, 230716,
    165019, 133741, 100334, 105205, 230125, 156578, 225853, 22899, 22841, 100953, 91047, 1450,
    109634, 48378, 190074, 165192, 156552, 1781, 209244, 41594, 256266, 48640, 50437, 200896,
    3567, 247436, 57149, 42391, 243193, 14239, 37366, 226755, 138416, 25474, 13167, 36268, 13340,
    77547, 32344, 93725, 37704, 250835, 14546, 3695, 14603, 4533, 113858, 66908, 106214, 215879,
    2912, 257646, 88554, 118367, 223745, 1343, 1382, 127402, 41196, 31329, 30194, 92514, 164020,
    282537, 183031, 51199, 184663, 2268, 117971, 41545, 252807, 159208, 92103, 166080, 66530,
    12284, 25183, 147101, 1919, 2026, 224870, 165373, 302544, 316195, 222510, 30406, 39268,
    284854, 235685, 215515, 29047, 104713, 11398, 198190, 305010, 118168, 128287, 105242, 252909,
    33972, 119162, 243554, 161681, 101279, 13423, 155330, 3660, 32012, 66878, 93111, 58798, 4572,
    67773, 57374, 67819, 101750, 13544, 115300, 42533, 88759, 163636, 223716, 129659, 43594,
    24661, 111302, 51574, 249396, 89819, 122493, 319189, 238385, 275884, 311949, 118502, 4953,
    244061, 340241, 148482, 107046, 216336, 339833, 5119, 139416, 107215, 256401, 244237, 306318,
    70845, 340348, 347754, 298200, 140113, 289366, 212440, 354858, 233540, 17446, 312991, 362901,
    309075, 206841, 209743, 198821, 179222, 339466, 262489, 124719, 305812, 360632, 351963,
    312411, 189658, 85794, 349263, 335315, 79611, 81883, 346126, 125029, 158397, 344325, 130691,
    357072, 312452, 237707, 228948, 302029, 351977, 360795, 292665, 195956, 107872, 342942,
    333169, 107910, 363875, 359755, 108195, 311793, 108854, 219110, 111805]
private theorem eq31 : m15 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [29852, 81, 54379, 54825, 170067, 127064, 144238, 200153, 10357, 188597, 41043, 35346, 214929,
    236167, 35574, 907, 83432, 9296, 54634, 88931, 83555, 147156, 164764, 88866, 10149, 170300,
    91897, 222232, 23868, 55760, 112008, 247314, 12314, 247372, 153182, 112206, 251775, 15187,
    2739, 105302, 106285, 22728, 76222, 98607, 247064, 230882, 219597, 102528, 188673, 10995,
    100899, 258177, 137601, 226186, 176391, 309554, 101156, 313370, 185222, 236212, 183266,
    176799, 164921, 163502, 56547, 247149, 43201, 12405, 36002, 198164, 12528, 66667, 106018,
    12598, 14355, 118218, 92403, 36063, 85651, 197894, 165655, 196839, 209373, 14812, 213815,
    328668, 178113, 271448, 327767, 335362, 301103, 277161, 258296, 46364, 271979, 361598, 277244,
    46550]
private theorem eq32 : m31 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, -8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [22276, 81, 54825, 170067, 131330, 31108, 127288, 10357, 200153, 75823, 188597, 252541, 99596,
    54632, 224962, 88931, 907, 83432, 230, 296680, 160586, 170315, 35574, 184877, 134886, 131939,
    251775, 164764, 88866, 127348, 23868, 83555, 258177, 112010, 129974, 247314, 65867, 57832,
    112206, 77469, 318883, 101734, 3737, 76592, 112240, 76222, 98607, 230882, 219597, 1171, 28744,
    160508, 188673, 38938, 23905, 112327, 3289, 101156, 313370, 308649, 195327, 188923, 164921,
    198157, 56547, 43201, 198164, 92979, 14363, 241327, 177307, 36342, 92373, 119128, 189167,
    240296, 152146, 85651, 159545, 261519, 4041, 328668, 115976, 95476, 327767, 340220, 130641,
    7178, 60332, 362256, 277161, 144370, 124929, 150569, 271983, 277244, 8330, 290034, 342989,
    114009]
private theorem eq33 : m31 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, -8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 30 m33 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [80, 54379, 54825, 127064, 170067, 31108, 127288, 63143, 101, 27969, 75823, 10357, 620, 309630,
    252541, 214929, 241981, 161550, 222232, 1264, 83432, 258177, 9296, 230, 54632, 224962, 170315,
    250445, 184877, 83555, 134886, 166346, 30042, 309319, 164764, 10149, 127348, 1717, 247314,
    65867, 82615, 2111, 36002, 318883, 160645, 3737, 22728, 84049, 88866, 55700, 76592, 120628,
    1142, 230882, 1171, 28744, 160508, 102528, 38938, 23905, 129974, 112327, 3289, 309554, 313370,
    308649, 153299, 195327, 188923, 164921, 32227, 198157, 173436, 247149, 12405, 77469, 66667,
    106018, 12598, 14363, 86344, 36342, 92373, 118218, 250519, 2810, 119128, 189167, 240296,
    92411, 185752, 152146, 85651, 159545, 261519, 122478, 326603, 5177, 271448, 95476, 197363,
    7178, 60332, 362256, 233935, 198869, 258296, 292211, 144370, 130684, 150569, 271979, 277244,
    8236, 8330, 61993, 304754, 252229, 335470]
private theorem eq34 : m31 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, -8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [29852, 129380, 80, 37306, 22485, 54379, 54825, 200153, 101, 127064, 22710, 127288, 9440,
    252541, 27969, 1142, 222232, 10339, 161550, 214929, 9638, 250461, 907, 9296, 230, 236167,
    241981, 224962, 100899, 134886, 10149, 55700, 51022, 55760, 76295, 258177, 1717, 247314, 2111,
    112206, 318883, 2739, 105302, 3737, 106285, 243906, 243686, 22728, 84049, 76592, 76222, 10835,
    23868, 88931, 10995, 112008, 112327, 176391, 309554, 101156, 81198, 236212, 3408, 25198,
    56547, 247149, 43201, 12405, 198165, 15187, 12598, 115177, 2810, 92403, 185752, 36063, 85651,
    197894, 165655, 122478, 43628, 267819, 5177, 16056, 271448, 327767, 45561, 198869, 46364,
    324720, 8330, 351702, 304754, 252229]
private theorem eq35 : m31 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, -8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [37183, 27463, 50684, 22338, 214798, 48154, 22401, 200153, 103766, 9281, 50803, 222132, 219421,
    75840, 29919, 119912, 104121, 50908, 83153, 9395, 34880, 38324, 104149, 33595, 242830, 351,
    103396, 50229, 374, 111876, 48275, 51085, 276146, 63469, 50880, 63501, 163396, 104201, 188617,
    50876, 50982, 104227, 183240, 267250, 63724, 9809, 37212, 103823, 219512, 50847, 257328,
    206923, 52778, 236167, 86653, 313289, 90957, 215024, 257825, 104521, 38488, 104405, 99619,
    104422, 38603, 104575, 31617, 76287, 175437, 64210, 23948, 10730, 31361, 35702, 30160, 234872,
    80392, 104396, 100809, 225853, 1571, 37615, 34302, 222199, 51311, 88931, 258177, 40494, 64474,
    104309, 23570, 76222, 104368, 35612, 10835, 104485, 89581, 35619, 37289, 54026, 170229, 28179,
    38152, 91833, 104281, 223579, 112008, 82269, 51285, 104928, 104533, 235672, 41276, 184861,
    50304, 76517, 101423, 55760, 48320, 50412, 23868, 247064, 104556, 104956, 77962, 3253, 276269,
    309554, 173357, 185484, 105008, 3317, 53080, 184676, 101484, 317433, 48400, 103552, 166757,
    109778, 28558, 51475, 118069, 112206, 104876, 104892, 104713, 53397, 48704, 32161, 55969,
    156552, 51372, 105091, 282537, 165235, 138365, 112257, 117952, 104643, 87179, 56844, 131939,
    37907, 165019, 251734, 92805, 31730, 197980, 29047, 236237, 42262, 202584, 24056, 99648,
    112395, 241211, 214036, 197778, 226233, 34361, 93556, 104822, 164888, 211298, 271165, 170546,
    51759, 2014, 2033, 65819, 224870, 35747, 48640, 50437, 230716, 258883, 236674, 64968, 43201,
    57919, 53144, 28590, 275325, 89476, 37349, 49615, 104806, 65137, 105001, 76895, 232664,
    294849, 50339, 196269, 243451, 56989, 243201, 240836, 253019, 105171, 105213, 12598, 25605,
    105242, 274497, 232638, 13340, 112637, 316770, 105283, 105302, 51904, 290602, 66775, 119162,
    114541, 185732, 57374, 105429, 36063, 87273, 38045, 115300, 93931, 93947, 145581, 43601,
    207511, 106460, 106489, 105587, 223745, 87628, 81490, 282510, 30275, 32541, 106597, 77705,
    115424, 24876, 105690, 105718, 106681, 106714, 112930, 93384, 105802, 39649, 122813, 201739,
    105894, 88466, 138036, 37364, 105932, 25484, 122052, 185641, 263264, 14288, 13225, 58075,
    152941, 34921, 112651, 2739, 247556, 237122, 243787, 106070, 135201, 105331, 105353, 105423,
    131412, 88719, 36380, 106202, 197894, 106214, 181777, 87561, 173869, 106291, 165655, 101331,
    253240, 106390, 106405, 38074, 42710, 51574, 119767, 24104, 147400, 105557, 118367, 114738,
    226652, 106533, 232939, 105628, 68813, 51610, 173295, 78644, 211826, 50010, 67285, 201590,
    243736, 106629, 211624, 42948, 106665, 41980, 105775, 122797, 106742, 105786, 165896, 43737,
    90365, 202734, 136760, 106819, 67423, 113905, 173659, 262727, 100080, 129709, 105852, 93443,
    105871, 105875, 106854, 12561, 14241, 105152, 101667, 230077, 181597, 138163, 106138, 106144,
    251803, 138564, 66887, 105449, 106172, 220183, 54145, 51528, 105498, 3966, 105509, 106428,
    106437, 213815, 114756, 51629, 247635, 92436, 275367, 106640, 52128, 202266, 106752, 30531,
    67468, 242159, 159665, 227031, 26009, 250852, 222608, 156712, 278889, 307285, 115673, 238373,
    223767, 344020, 162820, 244021, 294909, 353412, 303960, 107007, 115866, 349357, 107061,
    107078, 244104, 209404, 267762, 107100, 338128, 207776, 107107, 358700, 345789, 107125,
    236021, 107145, 361565, 323442, 267819, 190491, 69729, 356013, 16204, 201788, 348228, 107251,
    69904, 52223, 236139, 107290, 207879, 315320, 356328, 162002, 107353, 107369, 107385, 5517]
private theorem eq36c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -2, 1) (1, 0, 1)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [16449, 361519, 107456, 118577, 5584, 107485, 227496, 214001, 154656, 149051, 91201, 225954,
    79000, 216782, 16698, 321549, 167395, 149105, 107541, 320798, 209504, 94591, 44463, 227712,
    336865, 241030, 209551, 242074, 116788, 193137, 107589, 336232, 326620, 107605, 220561,
    273382, 182227, 116991, 160084, 214624, 17086, 107702, 107717, 107743, 107744, 154750, 107760,
    118717, 70737, 186734, 217006, 198821, 296582, 309483, 228752, 60439, 314171, 312411, 356916,
    334930, 334947, 351630, 234043, 289856, 234085, 124917, 346110, 330322, 200550, 96402, 346126,
    290359, 274009, 125029, 205820, 363453, 361569, 202949, 274684, 317767, 315031, 158397, 8004,
    269183, 358761, 245636, 236667, 314206, 8096, 8114, 199051, 232450, 154979, 46550, 35185,
    361165, 19262, 125244, 96794, 306806, 353524, 19330, 201973, 125278, 96851, 332711, 174732,
    46697, 355154, 46734, 134763, 283888, 8633, 73167, 362751, 292323, 141390, 218206, 39965,
    358252, 347586, 53782, 294573, 8741, 26862, 361494, 353185, 313012, 301302, 288372, 310295,
    52364, 309507, 205161, 125748, 282707, 301366, 218292, 286330, 332774, 264691, 264707, 289039,
    40609, 19944, 248860, 172405, 334326, 169109, 269386, 282882, 172784, 277500, 287154, 361030,
    331106, 280995, 218406, 8828, 351279, 174927, 274176, 169175, 321157, 90883, 245990, 206672,
    34093, 141761, 310328, 29628, 97374, 126046, 262197, 299024, 107779, 230450, 355918, 151147,
    62190, 107910, 199353, 107933, 292708, 340619, 107968, 255326, 341415, 108101, 359755, 108128,
    231085, 62383, 62462, 108195, 200665, 108246, 108297, 208793, 108326, 108346, 108355, 20941,
    348510, 102305, 108422, 252251, 108505, 108538, 118759, 269671, 151303, 62575, 255486, 328987,
    239947, 108629, 108675, 118769, 74623, 108739, 329325, 346455, 74654, 119680, 108768, 246573,
    21396, 255547, 231035, 108854, 234722, 129198, 111805, 108896, 304861, 108915, 356423, 108981,
    109002, 52438, 47741, 354285, 352252, 266656, 109029, 322742, 277802, 109062, 109081, 50576,
    229815, 142699, 286753, 29694, 360030, 109209, 229842, 275672, 248603, 353688, 47935, 109242,
    100571, 270270, 109274, 229874, 210582, 322891, 75217, 263146, 131033, 133584, 109402, 109434,
    109462, 343719]
private theorem eq36c450 : m36c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -2, 1) (1, 0,
  1) c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -2, 1) (1, 0, 1)
  (c36c0 ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [27453, 37195, 30935, 27486, 37833, 75453, 67, 81, 22321, 75457, 40258, 50719, 29888, 80237,
    100643, 109525, 49486, 37554, 34764, 40842, 266, 75552, 50213, 63189, 27708, 127166, 114058,
    49519, 202231, 109568, 49497, 31135, 224846, 109559, 27952, 129380, 31033, 119885, 246948,
    22744, 9505, 391, 104161, 82096, 229979, 75654, 86275, 137182, 318455, 151949, 51654, 9432,
    89266, 1434, 35346, 9467, 27939, 183159, 109594, 112101, 10928, 50323, 252461, 514, 37244,
    41019, 37863, 242957, 103489, 10648, 10534, 31191, 63444, 50243, 200163, 75957, 463, 34442,
    181293, 63693, 55706, 1450, 82226, 82369, 64644, 109658, 143026, 53927, 158962, 55590, 56094,
    225906, 120231, 297, 63280, 134872, 54634, 1596, 136914, 10093, 120498, 38547, 172731, 136201,
    86326, 23840, 170300, 91897, 23257, 109743, 91714, 85380, 191335, 82245, 109878, 34739,
    134926, 1014, 51695, 109715, 35572, 52965, 10694, 50964, 31644, 41166, 235655, 76753, 164667,
    50287, 23381, 1485, 127707, 850, 91076, 170128, 137982, 80646, 112357, 226186, 53069, 314642,
    261832, 109827, 98716, 147330, 50390, 236013, 112369, 42341, 112191, 109811, 101063, 109869,
    101642, 118280, 88866, 10437, 56161, 114198, 77973, 114367, 2268, 215393, 155700, 11556,
    165284, 219780, 12348, 83685, 215706, 151995, 131528, 161640, 48672, 165515, 112160, 101243,
    100334, 87249, 156564, 77462, 290999, 98878, 263367, 86351, 114513, 37684, 110064, 93756,
    211075, 83872, 175739, 41839, 52073, 231835, 156376, 29274, 165861, 82729, 23371, 83538, 1294,
    80610, 65626, 92595, 51212, 170701, 29020, 30406, 41686, 42182, 137758, 201621, 51847, 197444,
    53382, 87458, 152996, 203738, 147828, 222372, 101253, 106018, 78278, 110022, 106046, 85473,
    203145, 32344, 357026, 133758, 42510, 243604, 247570, 226596, 15426, 98981, 57436, 223431,
    54112, 101802, 58504, 43594, 258866, 67068, 13713, 86437, 202704, 66274, 131226, 86378, 42841,
    106586, 67218, 89084, 123207, 41967, 221620, 110314, 100074, 57522, 66399, 192224, 67534,
    14185, 138983, 305032, 243931, 340994, 110352, 69145, 110390, 115762, 345745, 81650, 321978,
    110451, 99121, 240493, 275949, 113118, 116096, 116428, 16395, 319405, 192964, 116680, 210659,
    113958, 348008, 119018, 50482, 94882, 258166, 234010, 319618, 124884, 262054, 223048, 39905,
    338893, 298607, 19051, 168664, 280820, 344641, 286288, 325076, 266568, 20036, 218398, 234246,
    205853, 284147, 229321, 196521, 107892, 110783, 199311, 199404, 188061, 246270, 180407,
    142195, 110841, 110873, 74484, 302040, 119666, 142461, 224791, 113526, 255863, 113622, 21941,
    310861, 182977]
private theorem eq37 : m36 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -4, 3) (1, 0, 1) c37
  = m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [82019, 29842, 22376, 54975, 75745, 153143, 136145, 251505, 127239, 119848, 98432, 164290,
    37306, 22485, 236153, 262658, 75919, 63346, 225901, 88396, 309304, 31388, 152848, 88415,
    75594, 31049, 75793, 50752, 214971, 2134, 964, 10505, 200826, 143307, 302004, 100826, 76653,
    99605, 234857, 81260, 81428, 115237, 243585, 9440, 63578, 224306, 80742, 98607, 100867, 37626,
    80813, 257551, 43093, 184663, 51406, 336808, 65226, 65827, 154296, 241569, 191675, 57056,
    205667, 316756, 163586, 32031, 41798, 166382, 106335, 119259, 87591, 81477, 111347, 42916,
    223815, 116652, 174231, 350118, 96236, 279459, 272062, 125714, 324767, 206559, 113418, 111471,
    111494, 191222]
private theorem eq38 : m37 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -8, 7) (1, 0, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 20 30 m38 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [100626, 75412, 127092, 54961, 75745, 75823, 119848, 127239, 251505, 104142, 98432, 1171,
    111529, 86794, 236153, 188597, 152849, 100623, 75595, 50770, 75630, 127320, 230664, 214971,
    281736, 134616, 99605, 10505, 31049, 111564, 200826, 137822, 40854, 51102, 83275, 224306,
    2134, 100826, 82367, 309378, 80506, 41414, 51738, 51406, 65226, 306092, 115237, 190188, 63321,
    134590, 3219, 31329, 100867, 80813, 55304, 184663, 118042, 190127, 230025, 241569, 24422,
    173465, 57056, 3660, 101318, 111683, 266134, 38095, 327538, 13924, 43707, 262742, 251207,
    362990, 69502, 115968, 238734, 315393, 204362, 262489, 205112, 150939, 324763, 219024, 111494]
private theorem eq39 : m37 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -8, 5) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [63, 29852, 22376, 37273, 75412, 127092, 54961, 75745, 153143, 113764, 242679, 242795, 104142,
    23477, 37306, 80350, 236153, 258493, 296675, 86794, 411, 230664, 10505, 50770, 9638, 99605,
    234857, 31049, 50752, 40854, 63321, 9590, 88415, 22841, 309378, 741, 55304, 185131, 35651,
    41414, 170451, 115237, 316415, 248802, 85995, 75595, 22787, 31274, 109609, 83275, 1382,
    111564, 111129, 48378, 31329, 164534, 51738, 184663, 51420, 65827, 205667, 198165, 176557,
    155330, 3660, 58351, 295107, 14687, 111683, 266134, 320256, 156510, 43706, 70401, 335569,
    238734, 190555, 125714, 324763, 218447, 345330, 113418, 151362]
private theorem eq40 : m37 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -8, 5) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [63, 29852, 82019, 22376, 37273, 54802, 129, 153143, 242679, 258493, 82034, 119848, 22485,
    41173, 76087, 63346, 31388, 75595, 76653, 30446, 143307, 40854, 50770, 411, 225901, 152848,
    214971, 10505, 197765, 37306, 75793, 50752, 111088, 88415, 31329, 747, 35651, 234857, 237286,
    65827, 154296, 248802, 85995, 9440, 83275, 224306, 22841, 51317, 131768, 1060, 85891, 80813,
    164534, 41414, 144467, 51738, 184663, 51406, 31842, 118042, 219811, 56622, 205667, 36215,
    316756, 32260, 198202, 155330, 128477, 14687, 119259, 48892, 42916, 320256, 43706, 227509,
    174231, 350118, 335569, 190555, 157185, 96236, 308225, 125714, 305865, 324767, 218445, 199221,
    113418, 151362]
private theorem eq41 : m37 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -8, 7) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [75412, 37195, 22321, 37833, 75453, 81, 100626, 75457, 50719, 80237, 29888, 127092, 109525,
    9275, 63189, 100623, 75552, 54961, 104142, 75545, 75595, 75745, 49519, 119885, 143026, 111529,
    31033, 109568, 50770, 35346, 40946, 9467, 63321, 52752, 151941, 80350, 86794, 197618, 152849,
    37244, 109594, 111824, 63182, 251505, 188597, 1171, 411, 31191, 63444, 103783, 41019, 55338,
    104211, 200163, 230664, 164405, 312647, 127320, 518, 51102, 1464, 111930, 234849, 31049,
    111865, 55590, 37588, 309378, 170128, 175410, 40854, 3219, 112240, 87371, 1434, 23477, 188673,
    112101, 850, 10625, 51058, 35574, 35362, 50964, 83275, 54634, 91897, 52965, 225906, 30074,
    85380, 112038, 76087, 109609, 159313, 28729, 104775, 1596, 23381, 55304, 22787, 297, 134926,
    51708, 23371, 22899, 98607, 23257, 1485, 41210, 127470, 3270, 184626, 93573, 165284, 190127,
    24422, 87060, 112153, 87249, 112052, 63280, 88866, 23840, 10437, 31329, 152020, 112021, 41414,
    51738, 114367, 2268, 314642, 53347, 243437, 247372, 196807, 215706, 131528, 133741, 220085,
    134952, 197444, 76981, 12405, 36002, 251624, 83300, 24262, 28714, 27865, 111564, 215167,
    48378, 41397, 51350, 185847, 2235, 335218, 51199, 102427, 184663, 215393, 117971, 65215,
    261832, 2027, 170693, 3495, 153182, 173465, 136232, 42341, 325559, 81358, 114430, 101253,
    152130, 263367, 85473, 155330, 4533, 4579, 98960, 67773, 143240, 112709, 175739, 128477, 3875,
    220203, 215892, 111683, 177633, 316415, 106586, 35020, 41967, 13924, 172742, 110314, 86463,
    133793, 15535, 112976, 190188, 52150, 25025, 323268, 181901, 10011, 215177, 41196, 117862,
    213721, 232653, 160558, 112332, 36140, 226186, 104626, 76588, 39268, 165394, 53435, 138409,
    284188, 13127, 215740, 132353, 15271, 92277, 112441, 106018, 112591, 110022, 13282, 242349,
    86351, 112608, 250498, 52585, 226561, 115237, 93756, 3691, 247570, 226596, 98981, 106240,
    110181, 58957, 215879, 4628, 147637, 42604, 106306, 14812, 67131, 273020, 266134, 42841,
    82686, 170905, 38136, 93309, 166517, 156468, 226953, 225168, 25860, 123250, 93369, 112927,
    300151, 35029, 106734, 114928, 78729, 297558, 94126, 276452, 4277, 156679, 343051, 328668,
    222658, 326604, 354987, 115753, 263513, 110390, 94399, 345745, 251207, 334735, 205731, 113088,
    240493, 275949, 202276, 113118, 70401, 238734, 322194, 186647, 355436, 94757, 139949, 268074,
    52881, 228711, 262489, 124719, 277161, 96299, 334985, 269031, 337278, 231275, 133000, 304531,
    36846, 280746, 280820, 324738, 344641, 286288, 351529, 49192, 360814, 266568, 190983, 324763,
    324560, 269370, 73490, 333713, 61568, 206530, 169247, 256821, 290138, 284147, 299071, 182721,
    229321, 187985, 33281, 361070, 97703, 175069, 113452, 269764, 213441, 219111, 142461, 113526,
    255701, 286658, 277890, 345447, 296360, 75071, 62897, 109366]
private theorem eq42 : m36 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -4, 1) (1, 0, 1) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [27453, 27486, 9142, 40262, 49497, 246907, 40842, 127166, 49486, 35301, 28111, 63274, 34764,
    75823, 75630, 202231, 129380, 27708, 119848, 104161, 214971, 103489, 50213, 114058, 82100,
    98432, 56094, 75654, 10534, 252461, 266, 9505, 1299, 22744, 27952, 37863, 31181, 55706, 64644,
    75793, 113753, 109559, 34739, 236153, 183159, 181293, 102399, 818, 89141, 109878, 134590,
    55849, 134616, 10095, 91714, 99605, 191335, 109658, 104257, 50323, 137822, 235655, 9432,
    136201, 1014, 80742, 164667, 120212, 82245, 164534, 2197, 48505, 272844, 12348, 112369,
    165515, 251775, 222372, 75957, 281736, 2134, 51695, 40450, 109715, 104459, 219597, 136914,
    82367, 109743, 127707, 82226, 114150, 83555, 80610, 11173, 51212, 11556, 230025, 241569,
    201621, 57056, 260823, 101063, 260878, 156564, 119136, 101642, 78278, 114467, 114513, 110064,
    13432, 3742, 118281, 83872, 101318, 41839, 57500, 38091, 29274, 170919, 51640, 192408, 243931,
    115658, 115689, 156904, 362990, 99121, 115968, 116096, 211697, 113958, 198716, 348000, 107631,
    94845, 298607, 206525, 330063, 335882, 205112, 308307, 218398, 187803, 188061, 180336, 110841,
    110873, 274737, 302040, 119666, 302448, 37129, 255863, 185041, 21941]
private theorem eq43 : m42 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -8, 3) (1, 0, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 20 30 m43 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [27438, 22276, 9142, 40262, 49497, 246907, 127166, 82215, 75823, 54907, 63274, 75630, 27708,
    50796, 114058, 82096, 98432, 164680, 76253, 30021, 183159, 111579, 261253, 9505, 151967,
    35695, 103479, 240279, 102399, 112094, 250797, 232548, 109658, 145403, 75654, 236153, 136963,
    101107, 164716, 111129, 91714, 275096, 104257, 215134, 137822, 12018, 99596, 50287, 83555,
    117814, 99605, 120212, 159079, 272844, 197927, 12348, 173435, 215500, 102925, 57129, 251775,
    77462, 185983, 106099, 92388, 3742, 215947, 200983, 185825, 113818, 281736, 80742, 104459,
    136914, 88924, 109743, 127707, 80813, 80610, 11173, 11491, 117945, 266047, 82431, 170451,
    57787, 3452, 230025, 241569, 322978, 109841, 30264, 156564, 144972, 111651, 58035, 101642,
    114467, 121652, 177307, 176885, 101734, 118218, 13432, 103631, 58351, 152167, 57500, 133771,
    191771, 327538, 170919, 84350, 238250, 114860, 177653, 92491, 310533, 43030, 118153, 115689,
    94332, 257667, 212004, 275928, 115976, 340806, 189274, 211697, 334626, 350874, 346346, 350519,
    252091, 206525, 330063, 308307, 319707, 125767, 255148, 169231, 191050, 292629, 188034,
    360005, 110839, 266889, 118784, 302448, 354260, 353667, 347948, 111046]
private theorem eq44 : m42 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -8, 1) (1, 0, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [27438, 75476, 9142, 164287, 28111, 232088, 37554, 127166, 40842, 242679, 52944, 75823, 113764,
    224846, 129380, 54911, 242795, 104161, 52728, 9782, 63, 240168, 50796, 318455, 164680, 76253,
    86772, 320, 34739, 266, 252573, 103489, 111579, 64644, 113753, 102399, 91714, 151967, 10534,
    145403, 22744, 9432, 51654, 64148, 164716, 10572, 232548, 243193, 235655, 9569, 136963,
    103919, 170300, 112080, 28438, 83555, 275096, 261253, 215134, 1781, 76753, 80742, 1152,
    219597, 10648, 50323, 154013, 92059, 164828, 275337, 197923, 251775, 15187, 118218, 114860,
    22728, 281736, 159328, 101107, 22841, 222232, 91047, 63931, 1060, 1450, 111129, 741, 103479,
    64782, 183200, 184156, 170451, 92149, 261734, 222510, 12348, 68495, 230025, 147186, 236291,
    3567, 247436, 112371, 101243, 58689, 198164, 144972, 176885, 37692, 32344, 115217, 295160,
    106099, 58351, 257899, 88759, 152167, 43594, 177061, 82658, 191771, 172840, 170919, 51642,
    25872, 177653, 24885, 173666, 43030, 48960, 192408, 192423, 15811, 352859, 287613, 198716,
    335569, 99174, 327699, 273372, 332382, 359149, 350519, 298607, 284536, 319707, 125767, 218447,
    246058, 195956, 180336, 203097, 360005, 311793, 266889, 118784, 200732, 62993]
private theorem eq45 : m42 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -8, 1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [29852, 30935, 9142, 40258, 126993, 164287, 50213, 37554, 40842, 127166, 129380, 258493, 224846,
    113764, 242679, 27708, 34764, 242795, 104161, 103489, 52728, 22710, 246948, 86275, 76253,
    114058, 55706, 64644, 10534, 82096, 202231, 9505, 318455, 236153, 56094, 10095, 252461, 63,
    75654, 183159, 9638, 164680, 232548, 35695, 266, 109559, 34739, 51654, 164716, 219931, 38547,
    235655, 55048, 172731, 34442, 50995, 10505, 50323, 215134, 100358, 75957, 10149, 170300,
    145527, 91714, 741, 99605, 109658, 10648, 164534, 80642, 1781, 215500, 112369, 101063, 35977,
    15187, 119135, 22728, 1014, 1382, 164667, 22841, 63931, 111129, 109743, 127707, 82226, 120212,
    185131, 80610, 25095, 11556, 170451, 155881, 12348, 29020, 41686, 42182, 87196, 101243, 87458,
    156564, 144972, 114513, 37692, 32344, 207440, 200270, 106099, 92370, 58351, 118280, 54112,
    41839, 106285, 43594, 133771, 114697, 66274, 191771, 41941, 51640, 25872, 43706, 92491, 43030,
    192408, 305032, 243931, 192423, 340994, 285390, 330404, 116096, 113958, 198716, 335569, 99174,
    327699, 348000, 82827, 190555, 319618, 125767, 172435, 20036, 218398, 218447, 180336, 199420,
    74372, 274737, 266889, 194772, 302040, 151362, 118798, 255646, 200732, 49344, 21941, 310861]
private theorem eq46 : m42 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -8, 3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [63, 75412, 37833, 75453, 29852, 230802, 37306, 75476, 75457, 9142, 40258, 169956, 50719,
    126993, 37554, 29888, 40842, 35495, 9275, 164287, 127166, 266, 113764, 54961, 22710, 50796,
    104142, 49519, 245, 242679, 185, 75595, 242795, 52728, 40854, 258493, 129380, 224846, 119885,
    54907, 145403, 143026, 50770, 86772, 235655, 104161, 27658, 411, 9504, 151949, 111824, 240168,
    134818, 143044, 250461, 55048, 52752, 230664, 241981, 40982, 850, 312647, 200163, 9638,
    103489, 87371, 50964, 91714, 234857, 22787, 76087, 9569, 111088, 164682, 76253, 151967, 64644,
    10648, 22728, 34739, 257047, 109609, 64148, 10625, 41173, 50323, 10534, 83275, 1382, 3219,
    1142, 170300, 222232, 63931, 23381, 309378, 30074, 134648, 215134, 127320, 319, 1014, 51654,
    104773, 164716, 37588, 55304, 35651, 173153, 154013, 35977, 10149, 1450, 76295, 164534, 2268,
    42391, 299, 9440, 41043, 24262, 111564, 41196, 127470, 102217, 119058, 3270, 184156, 155655,
    117971, 261734, 222510, 41679, 87060, 49680, 236013, 100334, 32344, 251624, 113858, 66908,
    128477, 83300, 22899, 111129, 48378, 31329, 88685, 10095, 741, 120379, 23078, 64346, 112021,
    41414, 64782, 102427, 184663, 1781, 314642, 170451, 30406, 3567, 101243, 36002, 87249, 42424,
    112052, 198165, 118168, 15187, 33972, 37692, 161681, 203421, 155330, 14546, 93111, 3695,
    58351, 143240, 67819, 215892, 42604, 43594, 152258, 89084, 320256, 25872, 54675, 181901,
    10011, 22841, 1060, 41397, 10995, 25095, 51199, 12348, 3452, 13055, 39268, 41487, 42182,
    173465, 136232, 109841, 12405, 144972, 14239, 176843, 36268, 12653, 176557, 243554, 37704,
    200270, 106099, 143373, 3660, 52603, 34564, 14603, 4533, 4579, 15393, 118280, 112709, 276499,
    297733, 36407, 106306, 111302, 230125, 243686, 131469, 114697, 43628, 3008, 67068, 67117,
    273020, 42841, 82658, 191771, 38134, 172840, 166570, 41941, 156468, 225168, 51642, 12836,
    93369, 15491, 238258, 300151, 100074, 115526, 43706, 4213, 78749, 15535, 112976, 190188,
    156008, 276452, 32603, 4277, 25025, 48960, 207540, 192423, 238385, 275884, 311949, 118502,
    297831, 285390, 260975, 156980, 352859, 32714, 79012, 294096, 198716, 335569, 238734, 99174,
    84571, 327699, 355041, 309011, 273372, 355436, 5898, 113322, 52289, 124719, 334985, 231275,
    359149, 46364, 344325, 352391, 130691, 179664, 351702, 351977, 360795, 303059, 128964, 308306,
    347603, 190983, 324767, 125767, 19929, 158716, 322639, 234246, 218447, 360766, 229301, 354645,
    319743, 336747, 180336, 199420, 33342, 266889, 175069, 205919, 118798, 269764, 47632, 255646,
    200732, 199913, 49344, 265185, 50161, 113695, 246848]
private theorem eq47 : m36 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -4, 1) (1, 0, 1) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [30935, 22376, 81, 37195, 40864, 22321, 50213, 109525, 109568, 27708, 202231, 86275, 252461,
    111529, 318455, 246948, 111930, 50752, 153143, 109559, 296675, 31191, 63444, 34442, 50995,
    100358, 9467, 172731, 206998, 1434, 232548, 10505, 247372, 63321, 22924, 514, 37244, 197618,
    54634, 1596, 10165, 23840, 91897, 98823, 165284, 261832, 131528, 316756, 101063, 13127,
    119135, 58957, 31274, 88866, 28729, 23371, 10437, 145527, 82226, 85380, 170128, 35320, 51350,
    137982, 80642, 114367, 53069, 155700, 11556, 215706, 163502, 42328, 36215, 290999, 86351,
    85473, 92370, 14687, 220201, 66274, 93309, 123207, 238241, 25860, 32082, 305032, 113118,
    348000, 190555, 70638, 52881, 60300, 277161, 39905, 245837, 276056, 361070, 339018, 199593]
private theorem eq48 : m47 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, -8, 3) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [221764, 27438, 81, 9133, 22321, 52944, 109568, 320, 109527, 111529, 55700, 501, 252596, 9467,
    85328, 907, 172, 104211, 111579, 64306, 113753, 40946, 318455, 188597, 164405, 112080, 111930,
    100623, 9296, 31191, 190042, 232548, 247372, 284854, 518, 197618, 54634, 28729, 1648, 1596,
    23371, 91897, 91047, 1152, 109634, 221479, 85380, 271270, 89977, 13127, 98960, 67773, 25860,
    37234, 170147, 35574, 103468, 36140, 93573, 215706, 163502, 112371, 226755, 106018, 14350,
    295128, 85473, 4489, 106081, 250835, 112464, 247570, 220201, 215559, 152167, 293973, 24806,
    256375, 93309, 13924, 328668, 216336, 294120, 277161, 39905, 290060, 176084, 317035, 266568,
    299071, 195956, 363875, 203097, 360005, 311793, 33425]
private theorem eq49 : m47 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, -8, 1) (1, 0, 1) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 20 30 m49 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [32, 221764, 22304, 219405, 29817, 22321, 27438, 221444, 22378, 9133, 63265, 82034, 22419, 501,
    252596, 22485, 52944, 104211, 31191, 129, 109527, 296675, 111579, 320, 518, 170147, 27969,
    50995, 232548, 11398, 13127, 3737, 161550, 28729, 1536, 1401, 36121, 1648, 1043, 51022,
    103468, 92135, 295128, 58190, 250835, 143378, 66878, 112464, 247570, 58959, 14687, 220201,
    305032, 342767, 217947, 8330, 329085, 299071, 195956, 276056, 363875, 252229, 339018]
private theorem eq50 : m47 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, -8, 1) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [30935, 82034, 81, 9133, 22304, 29817, 63265, 22321, 40864, 37193, 129, 22419, 202231, 52944,
    86275, 252461, 318455, 252573, 111930, 109559, 9522, 50999, 64306, 83389, 35695, 109764,
    153143, 172731, 296675, 34442, 51022, 190042, 10505, 100358, 246948, 22924, 206998, 55700,
    23840, 109634, 55524, 38429, 65028, 98823, 247372, 11398, 166297, 251768, 38300, 37244, 84049,
    1401, 1596, 131768, 221479, 252580, 112101, 41226, 170128, 51350, 271270, 137982, 80642,
    11556, 92135, 53382, 36215, 316756, 198191, 112553, 130508, 37676, 58190, 85475, 14412, 92370,
    110064, 250835, 143378, 3737, 14687, 123207, 238241, 200961, 156510, 32082, 138983, 305032,
    348000, 291432, 70638, 52881, 217947, 39899, 39905, 47152, 8845, 329085, 276056, 129059,
    361068, 339018, 251471, 199593, 136120]
private theorem eq51 : m47 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, -8, 3) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [63, 82034, 75412, 37193, 37833, 30935, 75453, 29852, 81, 37273, 22321, 22376, 37306, 75476,
    40258, 75457, 29888, 50719, 126993, 129, 37554, 40842, 40864, 153143, 113764, 258493, 49519,
    109559, 266, 242795, 80350, 119885, 50213, 22710, 27708, 224846, 202231, 109568, 225995,
    127166, 391, 22924, 246948, 242679, 172731, 51652, 31388, 9504, 86275, 151949, 181293, 850,
    52728, 40946, 230664, 35695, 234857, 22787, 318455, 37244, 200163, 84049, 252461, 50752, 411,
    463, 9638, 1434, 63931, 41173, 50323, 10534, 100358, 27658, 299, 27647, 296675, 63444, 34442,
    145527, 82226, 185131, 151967, 64644, 22728, 158962, 134872, 50999, 1450, 127470, 10928,
    35651, 34739, 109609, 111088, 83275, 309378, 91714, 741, 85380, 35977, 235655, 76087, 83300,
    1596, 170300, 131768, 31329, 41210, 252580, 52965, 10095, 30074, 144013, 35320, 87048, 166295,
    1014, 88866, 22899, 23381, 10437, 170128, 164534, 80603, 2268, 51420, 1781, 11556, 165284,
    92135, 170451, 185918, 215706, 41701, 215350, 12405, 109811, 101243, 316756, 81358, 316415,
    40854, 1382, 22841, 41196, 111129, 56044, 83538, 23076, 112021, 41414, 144467, 137982, 80642,
    184663, 226186, 117971, 98823, 53069, 155700, 237286, 314642, 261832, 65827, 222510, 247372,
    30406, 131528, 87060, 197707, 57882, 98696, 205667, 101063, 100334, 36002, 42426, 198165,
    152996, 15187, 290999, 86351, 32344, 110064, 14556, 119135, 118280, 128477, 48892, 93309,
    238241, 156468, 320256, 15491, 25872, 100074, 248802, 85995, 54675, 192224, 48960, 109715,
    222232, 1060, 48378, 1294, 41397, 197795, 80610, 25095, 51350, 51199, 12348, 42182, 151995,
    3567, 34544, 48672, 109827, 50390, 236013, 42341, 36215, 87249, 32260, 156570, 198191, 15229,
    92277, 147828, 101253, 106046, 37676, 36268, 230051, 176557, 85475, 37692, 200270, 143373,
    155330, 3691, 4598, 110156, 14687, 106285, 202537, 42604, 36407, 202695, 12687, 43594, 131226,
    87632, 123207, 166570, 41941, 51640, 93369, 238258, 200961, 156510, 35029, 43706, 276452,
    32603, 210144, 25025, 138983, 305032, 243931, 192423, 311939, 267007, 94450, 198399, 308920,
    335569, 348000, 190555, 200467, 70638, 94882, 52881, 249909, 205781, 46364, 39905, 298607,
    351445, 245837, 229200, 125879, 306074, 234246, 218447, 221199, 351823, 229301, 110720,
    229321, 107892, 199311, 276056, 361068, 336747, 182814, 269591, 251471, 74372, 182877, 188308,
    266889, 199593, 151362, 47625, 47632, 313563, 153889, 199913, 47785, 255863, 49344, 113622,
    265185, 50161, 200118, 293124, 30918]
private theorem eq52 : m36 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -4, 3) (1, 0, 1) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [27453, 82019, 54802, 67, 27486, 100643, 114058, 9317, 75654, 75552, 145497, 83108, 75595,
    113746, 82096, 229979, 75957, 49497, 9467, 164667, 85891, 197765, 63346, 76653, 191335,
    120498, 120231, 121102, 122004, 114527, 63693, 54634, 86326, 51317, 50964, 65028, 114367,
    201621, 109869, 247570, 83886, 24729, 156376, 86463, 271261, 198410, 110495, 116096, 125848,
    199221]
private theorem eq53 : m52 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, -8, 7) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [230802, 54961, 9142, 109525, 127092, 104142, 75654, 114058, 219931, 86794, 10625, 75595, 9467,
    143026, 50770, 9275, 63321, 55048, 40982, 50287, 35574, 55304, 201621, 42389, 115237, 319,
    54634, 86326, 10149, 37588, 50964, 64782, 114367, 112441, 93756, 247570, 202704, 156376,
    42841, 191771, 345745, 113118, 116096, 238734, 99174, 355041, 309011, 355436, 277161, 262054,
    201895, 125848, 113695]
private theorem eq54 : m52 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, -8, 5) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 20 30 m54 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [9133, 54802, 22304, 54961, 9142, 230802, 22419, 50796, 169956, 104142, 83108, 83389, 154013,
    113746, 49680, 40982, 102388, 75595, 63661, 206998, 11046, 776, 102217, 65028, 11398, 42389,
    251768, 3737, 9275, 55048, 319, 10149, 1401, 64148, 1043, 50964, 64306, 41226, 64782, 271270,
    12013, 144972, 112441, 130508, 13349, 93140, 15393, 66908, 42700, 67117, 172840, 39754, 52278,
    238734, 44581, 355436, 217947, 130691, 125848, 297507, 47770, 113695]
private theorem eq55 : m52 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, -8, 5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [82019, 22304, 54802, 230802, 22419, 9317, 75654, 83108, 83389, 113746, 40982, 102388, 164667,
    49497, 75644, 63661, 206998, 85891, 30063, 9467, 76653, 42389, 12013, 55048, 319, 63346,
    63693, 11046, 51317, 51061, 41226, 64782, 65028, 42043, 41487, 251768, 93140, 247570, 83886,
    191771, 148212, 100007, 39754, 271261, 52633, 139397, 110495, 116096, 52278, 44581, 201895,
    125848, 199221, 195955, 250121, 292814, 47770]
private theorem eq56 : m52 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, -8, 7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R08.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,-4,3) (1,0,1) R08.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,-4,1) (1,0,1) R08.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done5 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,-8,3) (1,0,1) R08.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,-8,1) (1,0,1) R08.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-8,1) (1,0,1) R08.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-8,3) (1,0,1) R08.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done4 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-4,1) (1,0,1) R08.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,-8,7) (1,0,1) R08.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,-8,5) (1,0,1) R08.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-8,5) (1,0,1) R08.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-8,7) (1,0,1) R08.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done9 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-4,3) (1,0,1) R08.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-2,1) (1,0,1) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-2,-1) (1,0,1) R08.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done17 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-8,-1) (1,0,1) R08.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq17
    sp17
private theorem done18 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-8,-3) (1,0,1) R08.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-8,-3) (1,0,1) R08.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-8,-1) (1,0,1) R08.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done16 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-4,-1) (1,0,1) R08.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-8,-5) (1,0,1) R08.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-8,-7) (1,0,1) R08.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-8,-7) (1,0,1) R08.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-8,-5) (1,0,1) R08.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done21 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-4,-3) (1,0,1) R08.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,-8,-5) (1,0,1) R08.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,-8,-7) (1,0,1) R08.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,-8,-7) (1,0,1) R08.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,-8,-5) (1,0,1) R08.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done26 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-4,-3) (1,0,1) R08.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,-8,-1) (1,0,1) R08.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,-8,-3) (1,0,1) R08.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,-8,-3) (1,0,1) R08.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,-8,-1) (1,0,1) R08.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done31 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-4,-1) (1,0,1) R08.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-2,-1) (1,0,1) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-8,7) (1,0,1) R08.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-8,5) (1,0,1) R08.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-8,5) (1,0,1) R08.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-8,7) (1,0,1) R08.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done37 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-4,3) (1,0,1) R08.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-8,3) (1,0,1) R08.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-8,1) (1,0,1) R08.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq44
    sp44
private theorem done45 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-8,1) (1,0,1) R08.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-8,3) (1,0,1) R08.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done42 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-4,1) (1,0,1) R08.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,-8,3) (1,0,1) R08.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq48
    sp48
private theorem done49 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,-8,1) (1,0,1) R08.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq49
    sp49
private theorem done50 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,-8,1) (1,0,1) R08.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,-8,3) (1,0,1) R08.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done47 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-4,1) (1,0,1) R08.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,-8,7) (1,0,1) R08.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done54 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,-8,5) (1,0,1) R08.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,-8,5) (1,0,1) R08.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,-8,7) (1,0,1) R08.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done52 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-4,3) (1,0,1) R08.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-2,1) (1,0,1) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 19 29 dirs19 dirs29 (4,0,4) (0,-1,0) (1,0,1) R08.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 19 29 dirs19 dirs29 (4,0,4) (0,-1,0) (1,0,1) R08.union 0 :=
  done0

end Sun273568.Quad.Geo6.R08.NegY
